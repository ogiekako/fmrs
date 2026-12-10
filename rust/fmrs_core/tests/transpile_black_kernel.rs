//! AST-to-Lean 4 transpiler and synchronization test for `black_kernel.rs` and `evasion_kernel.rs`.
//!
//! Parses the production Rust AST of `src/position/advance/black_kernel.rs` and
//! `src/position/advance/evasion_kernel.rs` using `syn` and translates every function
//! 1-to-1 into Lean 4 definitions in `lean/Fmrs/Generated/BlackKernel.lean` and
//! `lean/Fmrs/Generated/EvasionKernel.lean`.
//!
//! Any edit to either Rust kernel that gets out of sync with the generated Lean
//! files fails `cargo test`. Run with `UPDATE_LEAN_KERNEL=1` to regenerate.

use quote::ToTokens;
use std::fs;
use std::path::PathBuf;
use syn::{
    BinOp, Block, Expr, FnArg, GenericArgument, Item, ItemFn, Lit, Pat, PathArguments, ReturnType,
    Stmt, Type, UnOp,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn black_kernel_rust_and_lean_are_in_sync() {
    let root = repo_root();
    let primitives = fs::read_to_string(root.join("lean/Fmrs/FutsuuPrimitives.lean"))
        .expect("failed to read lean/Fmrs/FutsuuPrimitives.lean");
    let expected_inf = format!(
        "def INFINATE : Nat := {}",
        fmrs_core::futsuu::types::INFINATE
    );
    assert!(
        primitives.contains(&expected_inf),
        "lean/Fmrs/FutsuuPrimitives.lean must define `{expected_inf}` to match Rust `futsuu::types::INFINATE`"
    );
    check_or_update_kernel(
        &root.join("rust/fmrs_core/src/position/advance/black_kernel.rs"),
        &root.join("lean/Fmrs/Generated/BlackKernel.lean"),
        "rust/fmrs_core/src/position/advance/black_kernel.rs",
        &["Fmrs.Primitives"],
    );
    check_or_update_kernel(
        &root.join("rust/fmrs_core/src/position/advance/evasion_kernel.rs"),
        &root.join("lean/Fmrs/Generated/EvasionKernel.lean"),
        "rust/fmrs_core/src/position/advance/evasion_kernel.rs",
        &["Fmrs.Primitives", "Fmrs.Generated.BlackKernel"],
    );
    check_or_update_kernel(
        &root.join("rust/fmrs_core/src/futsuu/futsuu_kernel.rs"),
        &root.join("lean/Fmrs/Generated/FutsuuKernel.lean"),
        "rust/fmrs_core/src/futsuu/futsuu_kernel.rs",
        &[
            "Fmrs.Primitives",
            "Fmrs.Generated.BlackKernel",
            "Fmrs.Generated.EvasionKernel",
            "Fmrs.FutsuuPrimitives",
        ],
    );
}

fn check_or_update_kernel(
    rust_path: &std::path::Path,
    lean_path: &std::path::Path,
    display_rel: &str,
    imports: &[&str],
) {
    let src = fs::read_to_string(rust_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", rust_path.display(), e));
    let generated = transpile_file(&src, display_rel, imports);

    if std::env::var("UPDATE_LEAN_KERNEL").as_deref() == Ok("1") {
        if let Some(parent) = lean_path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(lean_path, &generated).unwrap();
    }

    let on_disk = fs::read_to_string(lean_path).unwrap_or_else(|_| {
        panic!(
            "Generated Lean file {} does not exist. Run:\n  UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel",
            lean_path.display()
        )
    });

    pretty_assertions::assert_eq!(
        on_disk,
        generated,
        "{} and {} are out of sync! Regenerate with:\n  UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel\nand re-verify proofs with `cd lean && lake build`.",
        display_rel,
        lean_path.display()
    );
}

#[test]
fn lean_proofs_have_no_sorry_and_typecheck() {
    let lean_dir = repo_root().join("lean");
    let fmrs_lean_dir = lean_dir.join("Fmrs");

    // 1. Scan all `.lean` files under `lean/Fmrs` for forbidden `sorry` or custom `axiom` declarations.
    fn collect_lean_files(dir: &std::path::Path, acc: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).expect("failed to read lean/Fmrs directory") {
            let path = entry.unwrap().path();
            if path.is_dir() {
                collect_lean_files(&path, acc);
            } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
                acc.push(path);
            }
        }
    }

    let mut files = Vec::new();
    collect_lean_files(&fmrs_lean_dir, &mut files);
    assert!(!files.is_empty(), "No Lean files found under lean/Fmrs");

    for file in &files {
        let content = fs::read_to_string(file).unwrap();
        let stripped = strip_lean_comments(&content);
        for (line_no, line) in stripped.lines().enumerate() {
            let tokens: Vec<&str> = line
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .filter(|s| !s.is_empty())
                .collect();
            assert!(
                !tokens.contains(&"sorry"),
                "Forbidden `sorry` found in {}:{}",
                file.display(),
                line_no + 1
            );
            assert!(
                !tokens.contains(&"axiom"),
                "Forbidden custom `axiom` found in {}:{}",
                file.display(),
                line_no + 1
            );
        }
    }

    // 2. If `lake` is installed on PATH (or ~/.elan/bin/lake), run `lake build` to verify all proofs.
    let lake_cmd = if std::process::Command::new("lake")
        .arg("--version")
        .output()
        .is_ok()
    {
        Some(PathBuf::from("lake"))
    } else {
        std::env::var_os("HOME")
            .map(PathBuf::from)
            .map(|h| h.join(".elan/bin/lake"))
            .filter(|p| p.exists())
    };

    if let Some(lake) = lake_cmd {
        let out = std::process::Command::new(lake)
            .arg("build")
            .current_dir(&lean_dir)
            .output()
            .expect("failed to invoke `lake build`");
        assert!(
            out.status.success(),
            "`lake build` failed! Lean proofs did not typecheck:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Strips Lean `--` line comments and nested `/- ... -/` block comments while preserving newlines.
fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth += 1;
            i += 2;
        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn transpile_file(src: &str, display_rel: &str, imports: &[&str]) -> String {
    let file = syn::parse_file(src).expect("failed to parse kernel source");
    let mut out = String::new();
    out.push_str(&format!("-- AUTO-GENERATED FROM `{}`.\n", display_rel));
    out.push_str("-- DO NOT EDIT MANUALLY. Regenerate via:\n");
    out.push_str(
        "--   UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel\n\n",
    );
    for imp in imports {
        out.push_str(&format!("import {}\n", imp));
    }
    out.push_str("\nnamespace Fmrs.Generated\n\n");

    for item in &file.items {
        match item {
            Item::Use(_) | Item::Trait(_) => {}
            Item::Fn(func) => {
                out.push_str(&transpile_fn(func));
                out.push('\n');
            }
            other => panic!(
                "Unsupported top-level item in black_kernel.rs: {}",
                other.to_token_stream()
            ),
        }
    }

    out.push_str("end Fmrs.Generated\n");
    out
}

fn is_generator_return(ret: &ReturnType) -> bool {
    match ret {
        ReturnType::Type(_, ty) => type_to_ident_name(ty).as_deref() == Some("AdvanceResult"),
        ReturnType::Default => false,
    }
}

fn type_to_ident_name(ty: &Type) -> Option<String> {
    if let Type::Path(tp) = ty {
        tp.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

fn transpile_type(ty: &Type) -> String {
    match ty {
        Type::Reference(r) => transpile_type(&r.elem),
        Type::Path(tp) => {
            let seg = tp.path.segments.last().unwrap();
            let name = seg.ident.to_string();
            match name.as_str() {
                "BitBoard" | "Square" | "Color" | "Kind" | "PositionAux" | "Attacker" | "MKey"
                | "Verdict" => name,
                "bool" => "Bool".to_string(),
                "u8" | "u16" | "u32" | "u64" | "u128" => "Nat".to_string(),
                "Option" => {
                    if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                        if let Some(GenericArgument::Type(inner)) = ab.args.first() {
                            return format!("Option {}", transpile_type(inner));
                        }
                    }
                    panic!("Unsupported Option type: {}", ty.to_token_stream())
                }
                _ => panic!("Unsupported parameter/return type in kernel: {}", name),
            }
        }
        _ => panic!(
            "Unsupported type syntax in kernel: {}",
            ty.to_token_stream()
        ),
    }
}

fn pat_ident(pat: &Pat) -> String {
    match pat {
        Pat::Ident(pi) => pi.ident.to_string(),
        Pat::Wild(_) => "_".to_string(),
        _ => panic!("Unsupported pattern in kernel: {}", pat.to_token_stream()),
    }
}

fn transpile_fn(func: &ItemFn) -> String {
    let fn_name = func.sig.ident.to_string();
    let is_gen = is_generator_return(&func.sig.output);

    let mut params = Vec::new();
    let mut pos_param_name: Option<String> = None;

    for arg in &func.sig.inputs {
        let FnArg::Typed(pt) = arg else {
            panic!("Method receiver `self` not supported in kernel functions");
        };
        let name = pat_ident(&pt.pat);
        if is_gen && name == "sink" {
            continue;
        }
        let lean_ty = transpile_type(&pt.ty);
        if lean_ty == "PositionAux" && pos_param_name.is_none() {
            pos_param_name = Some(name.clone());
        }
        params.push(format!("({} : {})", name, lean_ty));
    }

    let ret_ty = if is_gen {
        "List HintedMovement".to_string()
    } else {
        match &func.sig.output {
            ReturnType::Type(_, ty) => transpile_type(ty),
            ReturnType::Default => "Unit".to_string(),
        }
    };

    let body = if is_gen {
        let pos_name = pos_param_name.as_deref().unwrap_or("pos");
        transpile_gen_block(&func.block, pos_name, 1)
    } else {
        transpile_pure_block(&func.block, 1)
    };

    format!(
        "def {} {} : {} :=\n{}\n",
        fn_name,
        params.join(" "),
        ret_ty,
        body
    )
}

fn indent_str(level: usize) -> String {
    "  ".repeat(level)
}

fn transpile_pure_block(block: &Block, indent: usize) -> String {
    let pad = indent_str(indent);
    let mut lines = Vec::new();
    for (i, stmt) in block.stmts.iter().enumerate() {
        let is_last = i + 1 == block.stmts.len();
        match stmt {
            Stmt::Local(loc) => {
                let name = pat_ident(&loc.pat);
                let init = &loc
                    .init
                    .as_ref()
                    .expect("`let` without initializer in kernel")
                    .expr;
                lines.push(format!(
                    "{}let {} := {}",
                    pad,
                    name,
                    transpile_expr(init, indent)
                ));
            }
            Stmt::Expr(expr, None) if is_last => {
                lines.push(format!("{}{}", pad, transpile_expr(expr, indent)));
            }
            other => panic!(
                "Unsupported statement in pure block: {}",
                other.to_token_stream()
            ),
        }
    }
    lines.join("\n")
}

fn is_early_return_ok_if(expr: &Expr) -> Option<&Expr> {
    let Expr::If(if_expr) = expr else {
        return None;
    };
    if if_expr.else_branch.is_some() || if_expr.then_branch.stmts.len() != 1 {
        return None;
    }
    match &if_expr.then_branch.stmts[0] {
        Stmt::Expr(Expr::Return(_), _) => Some(&if_expr.cond),
        _ => None,
    }
}

fn is_ok_unit_expr(expr: &Expr) -> bool {
    if let Expr::Call(call) = expr {
        if let Expr::Path(ep) = &*call.func {
            if ep
                .path
                .segments
                .last()
                .map(|s| s.ident == "Ok")
                .unwrap_or(false)
            {
                return true;
            }
        }
    }
    false
}

fn transpile_gen_block(block: &Block, pos_name: &str, indent: usize) -> String {
    transpile_gen_stmts(&block.stmts, pos_name, indent)
}

fn transpile_gen_stmts(stmts: &[Stmt], pos_name: &str, indent: usize) -> String {
    let pad = indent_str(indent);
    // Strip trailing `Ok(())`.
    let stmts = match stmts.last() {
        Some(Stmt::Expr(e, None)) if is_ok_unit_expr(e) => &stmts[..stmts.len() - 1],
        _ => stmts,
    };

    if stmts.is_empty() {
        return format!("{}[]", pad);
    }

    let first = &stmts[0];
    let rest = &stmts[1..];

    match first {
        Stmt::Local(loc) => {
            let name = pat_ident(&loc.pat);
            let init = &loc
                .init
                .as_ref()
                .expect("`let` without initializer in generator")
                .expr;
            let head = format!("{}let {} := {}", pad, name, transpile_expr(init, indent));
            let tail = transpile_gen_stmts(rest, pos_name, indent);
            format!("{}\n{}", head, tail)
        }
        Stmt::Expr(expr, _) => {
            if let Some(cond) = is_early_return_ok_if(expr) {
                let cond_s = transpile_expr(cond, indent);
                let else_s = transpile_gen_stmts(rest, pos_name, indent + 1);
                return format!(
                    "{}if {} then\n{}  []\n{}else\n{}",
                    pad, cond_s, pad, pad, else_s
                );
            }

            let cur = transpile_gen_expr(expr, pos_name, indent);
            if rest.is_empty() {
                cur
            } else {
                let tail = transpile_gen_stmts(rest, pos_name, indent);
                format!("{}(\n{}\n{}) ++\n(\n{}\n{})", pad, cur, pad, tail, pad)
            }
        }
        other => panic!(
            "Unsupported statement in generator block: {}",
            other.to_token_stream()
        ),
    }
}

fn transpile_gen_expr(expr: &Expr, pos_name: &str, indent: usize) -> String {
    let pad = indent_str(indent);
    match expr {
        Expr::Try(t) => transpile_gen_try_inner(&t.expr, pos_name, indent),
        Expr::ForLoop(fl) => {
            let var = pat_ident(&fl.pat);
            let iter_s = transpile_expr(&fl.expr, indent);
            let body_s = transpile_gen_block(&fl.body, pos_name, indent + 1);
            format!(
                "{}(IntoList.toIterList ({})).flatMap (fun {} =>\n{})",
                pad, iter_s, var, body_s
            )
        }
        Expr::If(if_expr) => {
            let cond_s = transpile_expr(&if_expr.cond, indent);
            let then_s = transpile_gen_block(&if_expr.then_branch, pos_name, indent + 1);
            let else_s = match &if_expr.else_branch {
                Some((_, eb)) => match &**eb {
                    Expr::Block(b) => transpile_gen_block(&b.block, pos_name, indent + 1),
                    other => transpile_gen_expr(other, pos_name, indent + 1),
                },
                None => format!("{}  []", pad),
            };
            format!(
                "{}if {} then\n{}\n{}else\n{}",
                pad, cond_s, then_s, pad, else_s
            )
        }
        Expr::Match(m) => {
            let scrut = transpile_expr(&m.expr, indent);
            let mut arms = Vec::new();
            for arm in &m.arms {
                let pat_s = transpile_pat(&arm.pat);
                let body_s = match &*arm.body {
                    Expr::Block(b) => transpile_gen_block(&b.block, pos_name, indent + 2),
                    other => transpile_gen_expr(other, pos_name, indent + 2),
                };
                arms.push(format!("{}  | {} =>\n{}", pad, pat_s, body_s));
            }
            format!("{}match {} with\n{}", pad, scrut, arms.join("\n"))
        }
        Expr::Block(b) => transpile_gen_block(&b.block, pos_name, indent),
        other => panic!(
            "Unsupported generator expression: {}",
            other.to_token_stream()
        ),
    }
}

fn transpile_gen_try_inner(expr: &Expr, pos_name: &str, indent: usize) -> String {
    let pad = indent_str(indent);
    match expr {
        Expr::MethodCall(mc) => {
            let method = mc.method.to_string();
            let args: Vec<String> = mc.args.iter().map(|a| transpile_expr(a, indent)).collect();
            match method.as_str() {
                "emit_drop" => {
                    assert_eq!(args.len(), 2);
                    format!("{}emit_drop {} ({}) ({})", pad, pos_name, args[0], args[1])
                }
                "emit_drops" => {
                    assert_eq!(args.len(), 2);
                    format!("{}emit_drops {} ({}) ({})", pad, pos_name, args[0], args[1])
                }
                "emit_drops_at" => {
                    assert_eq!(args.len(), 2);
                    format!(
                        "{}emit_drops_at {} ({}) ({})",
                        pad, pos_name, args[0], args[1]
                    )
                }
                "emit_move" => {
                    assert_eq!(args.len(), 4);
                    format!(
                        "{}emit_move {} ({}) ({}) ({}) ({})",
                        pad, pos_name, args[0], args[1], args[2], args[3]
                    )
                }
                "emit_moves_from" => {
                    assert_eq!(args.len(), 4);
                    format!(
                        "{}emit_moves_from {} ({}) ({}) ({}) ({})",
                        pad, pos_name, args[0], args[1], args[2], args[3]
                    )
                }
                _ => panic!("Unsupported sink method call: {}", method),
            }
        }
        Expr::Call(call) => {
            let func_s = transpile_expr(&call.func, indent);
            // Drop trailing `sink` argument.
            let n = call.args.len();
            assert!(n >= 1, "Generator call expected trailing sink arg");
            let args: Vec<String> = call
                .args
                .iter()
                .take(n - 1)
                .map(|a| format!("({})", transpile_expr(a, indent)))
                .collect();
            format!("{}{} {}", pad, func_s, args.join(" "))
        }
        other => panic!(
            "Unsupported `?` target in generator: {}",
            other.to_token_stream()
        ),
    }
}

fn transpile_pat(pat: &Pat) -> String {
    match pat {
        Pat::Wild(_) => "_".to_string(),
        Pat::Ident(pi) => {
            let s = pi.ident.to_string();
            if s == "None" {
                "none".to_string()
            } else {
                s
            }
        }
        Pat::Path(pp) => transpile_path(&pp.path),
        Pat::TupleStruct(ts) => {
            let head = transpile_path(&ts.path);
            let elems: Vec<String> = ts.elems.iter().map(transpile_pat).collect();
            format!("{} {}", head, elems.join(" "))
        }
        Pat::Or(po) => {
            let cases: Vec<String> = po.cases.iter().map(transpile_pat).collect();
            cases.join(" | ")
        }
        other => panic!(
            "Unsupported match pattern in kernel: {}",
            other.to_token_stream()
        ),
    }
}

fn transpile_path(path: &syn::Path) -> String {
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    match segs.as_slice() {
        [single] => match single.as_str() {
            "None" => "none".to_string(),
            "Some" => "some".to_string(),
            _ => single.clone(),
        },
        [ty, item] => match (ty.as_str(), item.as_str()) {
            ("Color", "BLACK") => "Color.black".to_string(),
            ("Color", "WHITE") => "Color.white".to_string(),
            ("Kind", k) => {
                let mut chars = k.chars();
                let first = chars.next().unwrap().to_ascii_lowercase();
                format!("Kind.{}{}", first, chars.as_str())
            }
            ("BitBoard", "ray_from") => "BitBoard.rayFrom".to_string(),
            ("BitBoard", c) => format!("BitBoard.{}", c),
            ("Attacker", m) => format!("Attacker.{}", m),
            ("MKey", c) => format!("MKey.{}", c),
            ("Verdict", "Unknown") => "Verdict.unknown".to_string(),
            ("Verdict", "Mate") => "Verdict.mate".to_string(),
            ("Verdict", "NoMate") => "Verdict.noMate".to_string(),
            ("u16", "MAX") => "65535".to_string(),
            ("u64", "from") => "u64_from".to_string(),
            ("u128", "from") => "u128_from".to_string(),
            _ => panic!("Unsupported 2-segment path: {}::{}", ty, item),
        },
        _ => panic!("Unsupported path: {:?}", segs),
    }
}

fn transpile_expr(expr: &Expr, indent: usize) -> String {
    match expr {
        Expr::Paren(p) => format!("({})", transpile_expr(&p.expr, indent)),
        Expr::Path(ep) => transpile_path(&ep.path),
        Expr::Lit(el) => match &el.lit {
            Lit::Bool(b) => b.value.to_string(),
            Lit::Int(i) => i.base10_digits().to_string(),
            other => panic!("Unsupported literal in kernel: {}", other.to_token_stream()),
        },
        Expr::Unary(u) => match u.op {
            UnOp::Not(_) => format!("(!({}))", transpile_expr(&u.expr, indent)),
            UnOp::Deref(_) => transpile_expr(&u.expr, indent),
            other => panic!("Unsupported unary op: {}", other.to_token_stream()),
        },
        Expr::Reference(r) => transpile_expr(&r.expr, indent),
        Expr::Binary(b) => {
            let lhs = transpile_expr(&b.left, indent);
            let rhs = transpile_expr(&b.right, indent);
            match b.op {
                BinOp::Lt(_) => return format!("(decide ({} < {}))", lhs, rhs),
                BinOp::Le(_) => return format!("(decide ({} ≤ {}))", lhs, rhs),
                BinOp::Gt(_) => return format!("(decide ({} > {}))", lhs, rhs),
                BinOp::Ge(_) => return format!("(decide ({} ≥ {}))", lhs, rhs),
                _ => {}
            }
            let op = match b.op {
                BinOp::BitAnd(_) => "&&&",
                BinOp::BitOr(_) => "|||",
                BinOp::BitXor(_) => "^^^",
                BinOp::Shl(_) => "<<<",
                BinOp::And(_) => "&&",
                BinOp::Or(_) => "||",
                BinOp::Eq(_) => "==",
                BinOp::Ne(_) => "!=",
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                other => panic!("Unsupported binary op: {}", other.to_token_stream()),
            };
            format!("({} {} {})", lhs, op, rhs)
        }
        Expr::MethodCall(mc) => {
            let recv = transpile_expr(&mc.receiver, indent);
            let method = mc.method.to_string();
            if method == "saturating_sub" {
                assert_eq!(mc.args.len(), 1);
                return format!("(({}) - ({}))", recv, transpile_expr(&mc.args[0], indent));
            }
            let lean_method = match method.as_str() {
                "with" => "withSq",
                "and_not" => "andNot",
                "is_empty" => "isEmpty",
                "is_singleton" => "isSingleton",
                "first_sq" => "firstSq",
                "col_mask_bb" => "colMaskBb",
                "count_ones" => "countOnes",
                "fold_squares" => "foldSquares",
                "is_some" => "isSome",
                "is_none" => "isNone",
                "is_line_piece" => "isLinePiece",
                "kind_count" => "kindCount",
                "with_kind_count" => "withKindCount",
                "inc_kind" => "incKind",
                "dec_kind" => "decKind",
                "ge_all" => "geAll",
                other => other,
            };
            if mc.args.is_empty() {
                format!("({}).{}", recv, lean_method)
            } else {
                let args: Vec<String> = mc
                    .args
                    .iter()
                    .map(|a| format!("({})", transpile_expr(a, indent)))
                    .collect();
                format!("({}).{} {}", recv, lean_method, args.join(" "))
            }
        }
        Expr::Call(call) => {
            let func = transpile_expr(&call.func, indent);
            let args: Vec<String> = call
                .args
                .iter()
                .map(|a| format!("({})", transpile_expr(a, indent)))
                .collect();
            format!("{} {}", func, args.join(" "))
        }
        Expr::Closure(cl) => {
            let params: Vec<String> = cl.inputs.iter().map(pat_ident).collect();
            let body = match &*cl.body {
                Expr::Block(b) => format!("\n{}", transpile_pure_block(&b.block, indent + 1)),
                other => transpile_expr(other, indent),
            };
            format!("fun {} => {}", params.join(" "), body)
        }
        Expr::If(if_expr) => {
            let cond = transpile_expr(&if_expr.cond, indent);
            let then_s = transpile_pure_block(&if_expr.then_branch, indent + 1);
            let else_expr = &if_expr
                .else_branch
                .as_ref()
                .expect("Pure `if` must have `else`")
                .1;
            let else_s = match &**else_expr {
                Expr::Block(b) => transpile_pure_block(&b.block, indent + 1),
                other => format!(
                    "{}{}",
                    indent_str(indent + 1),
                    transpile_expr(other, indent + 1)
                ),
            };
            let pad = indent_str(indent);
            format!("if {} then\n{}\n{}else\n{}", cond, then_s, pad, else_s)
        }
        Expr::Match(m) => {
            let scrut = transpile_expr(&m.expr, indent);
            let pad = indent_str(indent);
            let mut arms = Vec::new();
            for arm in &m.arms {
                let pat_s = transpile_pat(&arm.pat);
                let body_s = match &*arm.body {
                    Expr::Block(b) => transpile_pure_block(&b.block, indent + 2),
                    other => format!(
                        "{}{}",
                        indent_str(indent + 2),
                        transpile_expr(other, indent + 2)
                    ),
                };
                arms.push(format!("{}  | {} =>\n{}", pad, pat_s, body_s));
            }
            format!("match {} with\n{}", scrut, arms.join("\n"))
        }
        Expr::Block(b) => transpile_pure_block(&b.block, indent),
        other => panic!(
            "Unsupported expression in kernel: {}",
            other.to_token_stream()
        ),
    }
}
