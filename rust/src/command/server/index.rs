use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};

use actix_cors::Cors;
use actix_web::{get, http::header, post, web, App, HttpRequest, HttpResponse, HttpServer};
use fmrs_core::{
    piece::Color,
    position::position::PositionAux,
    saizen::{pv_to_movements, FmrsPos, SearchConfig, Solver as SaizenSolver},
    validate::{decode_and_validate_position, decode_and_validate_saizen_position},
};
use futures::StreamExt;
use serde::Serialize;

use crate::solver::{Algorithm, ProgressReceiverDropped};

pub async fn server(port: u16) -> anyhow::Result<()> {
    let bind_host = std::env::var("HOST").unwrap_or_else(|_| "0.0.0.0".to_string());
    let bind_port = std::env::var("PORT")
        .ok()
        .and_then(|x| x.parse::<u16>().ok())
        .unwrap_or(port);
    let address = format!("{}:{}", bind_host, bind_port);
    eprintln!("Serving fmrs api on http://{}", address);

    HttpServer::new(|| {
        App::new()
            .wrap(build_cors())
            .service(fmrs_alive)
            .service(index)
            .service(solve)
            .service(solve_saizen)
    })
    .bind(address)?
    .run()
    .await?;
    Ok(())
}

fn build_cors() -> Cors {
    let origins = allowed_origins();
    let mut cors = Cors::default()
        .allowed_methods(["GET", "POST", "OPTIONS"])
        .allowed_header(header::CONTENT_TYPE)
        .max_age(3600);
    if origins.is_empty() {
        cors = cors.allow_any_origin();
    } else {
        for origin in origins {
            cors = cors.allowed_origin(&origin);
        }
    }
    cors
}

fn allowed_origins() -> Vec<String> {
    std::env::var("FMRS_ALLOWED_ORIGINS")
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|x| !x.is_empty())
        .map(ToOwned::to_owned)
        .collect()
}

#[get("/")]
async fn index(req: HttpRequest) -> HttpResponse {
    let host = req.connection_info().host().to_string();
    HttpResponse::Ok().json(serde_json::json!({
        "service": "fmrs-api",
        "status": "ok",
        "host": host,
        "endpoints": ["/fmrs_alive", "/solve", "/solve_saizen"],
        "note": "GitHub Pages から /solve を POST してください。"
    }))
}

#[derive(Serialize)]
#[serde(tag = "ty", rename_all = "snake_case")]
enum SolveResponse {
    Error { message: String },
    Progress { step: usize },
    NoSolution,
    Solved { response: ClientSolveResponse },
}

#[derive(Serialize)]
struct ClientSolveResponse {
    redundant: bool,
    solutions: usize,
    kif: String,
    sfen: String,
    from_white: bool,
}

#[derive(serde::Deserialize)]
struct SolveQuery {
    solutions_upto: Option<usize>,
}

fn helpmate_server_time_limit() -> Option<std::time::Duration> {
    match std::env::var("FMRS_SOLVE_TIME_LIMIT_SECS")
        .ok()
        .and_then(|s| s.parse::<f64>().ok())
    {
        Some(secs) if secs <= 0.0 => None,
        Some(secs) => Some(std::time::Duration::from_secs_f64(secs)),
        None => Some(std::time::Duration::from_secs(300)),
    }
}

// Returns line delimited json stream
#[post("/solve")]
async fn solve(query: web::Query<SolveQuery>, body_sfen: String) -> HttpResponse {
    let problem = match decode_and_validate_position(&body_sfen) {
        Ok(problem) => problem,
        Err(message) => return HttpResponse::BadRequest().body(message),
    };
    let solutions_upto = query.solutions_upto.unwrap_or(10);
    let time_limit = helpmate_server_time_limit();

    let (step_tx, step_rx) = futures::channel::mpsc::unbounded::<usize>();
    let (res_tx, res_rx) = futures::channel::mpsc::unbounded::<SolveResponse>();

    std::thread::spawn(move || {
        let mut problem = problem;
        let res = match crate::solver::solve_with_progress_and_timeout(
            step_tx,
            problem.clone(),
            Some(solutions_upto),
            Algorithm::Standard,
            None,
            time_limit,
        ) {
            Ok(solutions) => {
                if solutions.is_empty() {
                    SolveResponse::NoSolution
                } else {
                    SolveResponse::Solved {
                        response: ClientSolveResponse {
                            redundant: is_redundant(&problem, &solutions),
                            solutions: solutions.len(),
                            kif: fmrs_core::converter::convert_to_kif(&mut problem, &solutions),
                            sfen: body_sfen.clone(),
                            from_white: problem.turn() == Color::WHITE,
                        },
                    }
                }
            }
            Err(e) if e.is::<ProgressReceiverDropped>() => {
                // クライアントが切断した (キャンセル・タブを閉じた等)。返す先はない。
                eprintln!("solve aborted: client disconnected");
                return;
            }
            Err(e) => SolveResponse::Error {
                message: e.to_string(),
            },
        };
        // 最後の手の直後に切断された場合は受け手がいないが、それで構わない。
        let _ = res_tx.unbounded_send(res);
    });

    let stream = step_rx
        .map(|step| SolveResponse::Progress { step })
        .chain(res_rx);

    HttpResponse::Ok()
        .content_type("application/x-ndjson; charset=utf-8")
        .insert_header(("Cache-Control", "no-cache, no-transform"))
        .insert_header(("X-Accel-Buffering", "no"))
        .streaming::<_, String>(
            stream.map(|x| Ok((serde_json::to_string(&x).unwrap() + "\n").into())),
        )
}

#[get("/fmrs_alive")]
async fn fmrs_alive() -> &'static str {
    "OK"
}

#[derive(Serialize)]
#[serde(tag = "ty", rename_all = "snake_case")]
enum SaizenSolveResponse {
    Error { message: String },
    Progress { nodes: u64 },
    NoSolution { nodes: u64 },
    Suspended { nodes: u64 },
    Solved { response: SaizenClientSolveResponse },
}

#[derive(Serialize)]
struct SaizenClientSolveResponse {
    steps: u16,
    nodes: u64,
    kif: String,
    sfen: String,
}

fn saizen_server_config() -> SearchConfig {
    let hash_mb = std::env::var("FMRS_SAIZEN_HASH_MB")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(2048)
        .clamp(32, 4096);
    let default_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(8);
    let threads = std::env::var("FMRS_SAIZEN_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(default_threads)
        .max(1);
    let time_limit_secs = match std::env::var("FMRS_SAIZEN_TIME_LIMIT_SECS")
        .ok()
        .and_then(|s| s.parse::<f64>().ok())
    {
        Some(secs) if secs <= 0.0 => None,
        Some(secs) => Some(secs),
        None => Some(600.0),
    };
    SearchConfig {
        hash_mb,
        threads,
        time_limit_secs,
        use_ml_ordering: true,
        ..Default::default()
    }
}

#[post("/solve_saizen")]
async fn solve_saizen(body_sfen: String) -> HttpResponse {
    let problem = match decode_and_validate_saizen_position(&body_sfen) {
        Ok(problem) => problem,
        Err(message) => return HttpResponse::BadRequest().body(message),
    };

    let (prog_tx, prog_rx) = futures::channel::mpsc::unbounded::<u64>();
    let (res_tx, res_rx) = futures::channel::mpsc::unbounded::<SaizenSolveResponse>();

    let abort_flag = Arc::new(AtomicBool::new(false));
    let abort_for_cb = Arc::clone(&abort_flag);

    std::thread::spawn(move || {
        let mut problem = problem;
        let root = FmrsPos::from_pos_aux_root(problem.clone());
        let srv_cfg = saizen_server_config();
        let mut solver = SaizenSolver::new(srv_cfg);
        solver.set_abort_flag(Some(Arc::clone(&abort_flag)));
        let progress_cb: Arc<dyn Fn(u64) + Send + Sync> = Arc::new(move |nodes: u64| {
            if prog_tx.unbounded_send(nodes).is_err() {
                abort_for_cb.store(true, Ordering::Relaxed);
            }
        });
        solver.set_progress_callback(Some(progress_cb));

        let res = solver.solve(&root);
        let event = if res.error {
            SaizenSolveResponse::Error {
                message: "内部エラーにより探索を継続できませんでした。".to_string(),
            }
        } else {
            match res.mate {
                Some(true) => {
                    let movements = pv_to_movements(&res.pv);
                    let kif = fmrs_core::converter::convert_to_kif(
                        &mut problem,
                        std::slice::from_ref(&movements),
                    );
                    SaizenSolveResponse::Solved {
                        response: SaizenClientSolveResponse {
                            steps: res.mate_steps,
                            nodes: res.nodes,
                            kif,
                            sfen: problem.sfen(),
                        },
                    }
                }
                Some(false) => SaizenSolveResponse::NoSolution { nodes: res.nodes },
                None => SaizenSolveResponse::Suspended { nodes: res.nodes },
            }
        };
        let _ = res_tx.unbounded_send(event);
    });

    let stream = prog_rx
        .map(|nodes| SaizenSolveResponse::Progress { nodes })
        .chain(res_rx);

    HttpResponse::Ok()
        .content_type("application/x-ndjson; charset=utf-8")
        .insert_header(("Cache-Control", "no-cache, no-transform"))
        .insert_header(("X-Accel-Buffering", "no"))
        .streaming::<_, String>(
            stream.map(|x| Ok((serde_json::to_string(&x).unwrap() + "\n").into())),
        )
}

fn is_redundant(problem: &PositionAux, solutions: &[fmrs_core::solve::Solution]) -> bool {
    let Some(first) = solutions.first() else {
        return false;
    };
    let mut position = problem.clone();
    for movement in first {
        position.do_move(movement);
    }
    !position.hands().is_empty(Color::BLACK)
}
