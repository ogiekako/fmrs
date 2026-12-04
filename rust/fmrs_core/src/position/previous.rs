use crate::piece::Kind;

use super::{
    bitboard::{self, BitBoard},
    position::PositionAux,
    rule,
    zobrist::zobrist,
    UndoMove,
};

pub fn previous(position: &mut PositionAux, allow_drop_pawn: bool, movements: &mut Vec<UndoMove>) {
    previous_impl::<false, _>(position, allow_drop_pawn, |movement, _digest| {
        movements.push(movement);
    });
}

pub fn previous_with_digest<F: FnMut(UndoMove, u64)>(
    position: &mut PositionAux,
    allow_drop_pawn: bool,
    f: F,
) {
    previous_impl::<true, F>(position, allow_drop_pawn, f);
}

#[inline]
fn previous_impl<const WITH_DIGEST: bool, F: FnMut(UndoMove, u64)>(
    position: &mut PositionAux,
    allow_drop_pawn: bool,
    mut f: F,
) {
    let turn = position.turn();
    let opp = turn.opposite();
    let board_xor = if WITH_DIGEST {
        position.board_digest()
    } else {
        0
    };

    if position.pawn_drop() {
        if !allow_drop_pawn {
            return;
        }
        let dests = position.bitboard(opp, Kind::Pawn);
        if dests.is_empty() {
            return;
        }
        let (xor0, xor1) = if WITH_DIGEST {
            let mut h = position.hands();
            h.add(opp, Kind::Pawn);
            h.toggle_turn();
            let mut h0 = h;
            h0.set_pawn_drop(false);
            let mut h1 = h;
            h1.set_pawn_drop(true);
            (h0.fold() ^ board_xor, h1.fold() ^ board_xor)
        } else {
            (0, 0)
        };
        for dest in dests {
            let z = if WITH_DIGEST {
                zobrist(opp, dest, Kind::Pawn)
            } else {
                0
            };
            f(UndoMove::UnDrop(dest, false), xor0 ^ z);
            f(UndoMove::UnDrop(dest, true), xor1 ^ z);
        }
        return;
    }

    let occ = position.occupied_bb();
    let turn_no_pawn_cols = position.no_pawn_cols_mask(turn);
    let opp_has_pawn_cols = position.bitboard(opp, Kind::Pawn).col_mask_bb();
    let opp_promo_mask = rule::promotable_mask(opp);

    let mut h_toggled = position.hands();
    h_toggled.toggle_turn();
    let mut h_nocap0 = h_toggled;
    h_nocap0.set_pawn_drop(false);
    let mut h_nocap1 = h_toggled;
    h_nocap1.set_pawn_drop(true);
    let nocap_xor = if WITH_DIGEST {
        [h_nocap0.fold() ^ board_xor, h_nocap1.fold() ^ board_xor]
    } else {
        [0, 0]
    };

    let mut hand_caps = [(Kind::Pawn, None, 0u64, 0u64); 7];
    let mut n_hand_caps = 0usize;
    for hk in position.hands().kinds(opp) {
        let (cx0, cx1) = if WITH_DIGEST {
            let mut hc0 = h_nocap0;
            hc0.remove(opp, hk);
            let mut hc1 = h_nocap1;
            hc1.remove(opp, hk);
            (hc0.fold() ^ board_xor, hc1.fold() ^ board_xor)
        } else {
            (0, 0)
        };
        hand_caps[n_hand_caps] = (hk, hk.promote(), cx0, cx1);
        n_hand_caps += 1;
    }

    for kind in Kind::iter() {
        let dests = position.bitboard(opp, kind);
        if dests.is_empty() {
            continue;
        }

        let is_non_pawn_hand = kind.is_hand_piece() && kind != Kind::Pawn;
        let undrop_xors = if is_non_pawn_hand {
            if WITH_DIGEST {
                let mut u0 = h_nocap0;
                u0.add(opp, kind);
                let mut u1 = h_nocap1;
                u1.add(opp, kind);
                Some([u0.fold() ^ board_xor, u1.fold() ^ board_xor])
            } else {
                Some([0, 0])
            }
        } else {
            None
        };

        let unprom_opt = kind.unpromote();

        for dest in dests {
            let z_dest = if WITH_DIGEST {
                zobrist(opp, dest, kind)
            } else {
                0
            };

            let mut dest_caps = [(Kind::Pawn, [0u64; 2]); 14];
            let mut n_dest_caps = 0usize;
            if n_hand_caps != 0 {
                let allow_turn_pawn = turn_no_pawn_cols.contains(dest);
                for &(hk, hk_prom, cx0, cx1) in &hand_caps[..n_hand_caps] {
                    if (hk != Kind::Pawn || allow_turn_pawn) && rule::is_movable(turn, dest, hk) {
                        let zc = if WITH_DIGEST {
                            zobrist(turn, dest, hk)
                        } else {
                            0
                        };
                        dest_caps[n_dest_caps] = (hk, [cx0 ^ zc, cx1 ^ zc]);
                        n_dest_caps += 1;
                    }
                    if let Some(pk) = hk_prom {
                        let zc = if WITH_DIGEST {
                            zobrist(turn, dest, pk)
                        } else {
                            0
                        };
                        dest_caps[n_dest_caps] = (pk, [cx0 ^ zc, cx1 ^ zc]);
                        n_dest_caps += 1;
                    }
                }
            }

            let promo_srcs = match unprom_opt {
                Some(unprom) if !(unprom == Kind::Pawn && opp_has_pawn_cols.contains(dest)) => {
                    let raw = bitboard::reachable_core(occ, turn, dest, unprom).and_not(occ);
                    let legal = if rule::promotable(dest, opp) {
                        raw
                    } else {
                        raw & opp_promo_mask
                    };
                    Some((unprom, legal))
                }
                _ => None,
            };

            let unpromo_srcs = if rule::is_movable(opp, dest, kind) {
                bitboard::reachable_core(occ, turn, dest, kind).and_not(occ)
            } else {
                BitBoard::EMPTY
            };

            for (pd_idx, was_pd) in [(0usize, false), (1usize, true)] {
                if let Some(ux) = undrop_xors {
                    f(UndoMove::UnDrop(dest, was_pd), ux[pd_idx] ^ z_dest);
                }

                if let Some((unprom, srcs)) = promo_srcs {
                    for source in srcs {
                        let z_move = if WITH_DIGEST {
                            z_dest ^ zobrist(opp, source, unprom)
                        } else {
                            0
                        };
                        f(
                            UndoMove::UnMove {
                                source,
                                dest,
                                promote: true,
                                capture: None,
                                pawn_drop: was_pd,
                            },
                            nocap_xor[pd_idx] ^ z_move,
                        );
                        for &(cap_k, cx) in &dest_caps[..n_dest_caps] {
                            f(
                                UndoMove::UnMove {
                                    source,
                                    dest,
                                    promote: true,
                                    capture: Some(cap_k),
                                    pawn_drop: was_pd,
                                },
                                cx[pd_idx] ^ z_move,
                            );
                        }
                    }
                }

                for source in unpromo_srcs {
                    let z_move = if WITH_DIGEST {
                        z_dest ^ zobrist(opp, source, kind)
                    } else {
                        0
                    };
                    f(
                        UndoMove::UnMove {
                            source,
                            dest,
                            promote: false,
                            capture: None,
                            pawn_drop: was_pd,
                        },
                        nocap_xor[pd_idx] ^ z_move,
                    );
                    for &(cap_k, cx) in &dest_caps[..n_dest_caps] {
                        f(
                            UndoMove::UnMove {
                                source,
                                dest,
                                promote: false,
                                capture: Some(cap_k),
                                pawn_drop: was_pd,
                            },
                            cx[pd_idx] ^ z_move,
                        );
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::piece::Color;
    use crate::position::{Position, Square};
    use rand::{rngs::StdRng, Rng, SeedableRng};

    fn previous_reference_slow<F: FnMut(UndoMove, u64)>(
        position: &mut PositionAux,
        allow_drop_pawn: bool,
        mut f: F,
    ) {
        let turn = position.turn();
        let mut pawn_mask = 0;
        for pos in position.bitboard(turn, Kind::Pawn) {
            pawn_mask |= 1 << pos.col();
        }
        for kind in Kind::iter() {
            let dests = position.bitboard(turn.opposite(), kind);
            for dest in dests {
                for was_pawn_drop in [false, true] {
                    if position.pawn_drop() {
                        if kind != Kind::Pawn || !allow_drop_pawn {
                            continue;
                        }
                        let mv = UndoMove::UnDrop(dest, was_pawn_drop);
                        let d = position.undo_digest(&mv);
                        f(mv, d);
                        continue;
                    }
                    if kind.is_hand_piece() && kind != Kind::Pawn {
                        let mv = UndoMove::UnDrop(dest, was_pawn_drop);
                        let d = position.undo_digest(&mv);
                        f(mv, d);
                    }
                    let prev_kinds = [(kind.unpromote(), true), (Some(kind), false)]
                        .into_iter()
                        .filter_map(|x| x.0.map(|k| (k, x.1)));
                    for (prev_kind, promote) in prev_kinds {
                        let sources = bitboard::reachable(position, turn, dest, prev_kind, false)
                            .and_not(position.occupied_bb());
                        for source in sources {
                            let mut try_emit = |capture: Option<Kind>| {
                                if let Some(cap) = capture {
                                    if !rule::is_legal_drop(turn, dest, cap, pawn_mask) {
                                        return;
                                    }
                                }
                                let mut k = position.get(dest).unwrap().1;
                                if promote {
                                    k = k.unpromote().unwrap();
                                    if k == Kind::Pawn
                                        && position.col_has_pawn(turn.opposite(), dest.col())
                                    {
                                        return;
                                    }
                                }
                                if !rule::is_legal_move(turn.opposite(), source, dest, k, promote) {
                                    return;
                                }
                                let mv = UndoMove::UnMove {
                                    source,
                                    dest,
                                    promote,
                                    capture,
                                    pawn_drop: was_pawn_drop,
                                };
                                let d = position.undo_digest(&mv);
                                f(mv, d);
                            };
                            try_emit(None);
                            for cap in position.hands().kinds(turn.opposite()) {
                                try_emit(Some(cap));
                                if let Some(prom) = cap.promote() {
                                    try_emit(Some(prom));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn test_previous_matches_reference_exact_order_and_digest() {
        let mut rng = StdRng::seed_from_u64(20261205);
        for _ in 0..200 {
            let mut core = Position::default();
            let mut pieces = [18usize, 4, 4, 4, 4, 2, 2, 2];
            let mut rem = rng.gen_range(5..=35);
            let mut has_wk = false;
            let mut has_bk = false;
            while rem > 0 {
                let i = rng.gen_range(0..8);
                if pieces[i] == 0 {
                    continue;
                }
                let c: Color = rng.gen();
                let k = Kind::from_index(i);
                if k == Kind::King {
                    if (c.is_white() && has_wk) || (c.is_black() && has_bk) {
                        continue;
                    }
                    let sq = Square::from_index(rng.gen_range(0..81));
                    if core.get(sq).is_some() {
                        continue;
                    }
                    core.set(sq, c, k);
                    if c.is_white() {
                        has_wk = true;
                    } else {
                        has_bk = true;
                    }
                    pieces[i] -= 1;
                    rem -= 1;
                    continue;
                }
                if rng.gen_bool(0.35) && k.is_hand_piece() {
                    core.hands_mut().add(c, k);
                    pieces[i] -= 1;
                    rem -= 1;
                    continue;
                }
                let sq = Square::from_index(rng.gen_range(0..81));
                if core.get(sq).is_some() {
                    continue;
                }
                let placed = if rng.gen_bool(0.3) && k.can_promote() {
                    k.promote().unwrap()
                } else {
                    k
                };
                core.set(sq, c, placed);
                pieces[i] -= 1;
                rem -= 1;
            }
            core.set_turn(rng.gen());
            let mut pos = PositionAux::new(core, None);
            for pawn_drop in [false, true] {
                pos.set_pawn_drop(pawn_drop);
                for allow in [false, true] {
                    let mut fast_out = Vec::new();
                    let mut slow_out = Vec::new();
                    previous_with_digest(&mut pos, allow, |m, d| fast_out.push((m, d)));
                    previous_reference_slow(&mut pos, allow, |m, d| slow_out.push((m, d)));
                    assert_eq!(fast_out, slow_out);
                }
            }
        }
    }

    #[test]
    fn test_previous_no_double_pawn() {
        let mut position = PositionAux::from_sfen("8p/8O/9/9/9/7O1/7O+p/7OO/9 b - 1").unwrap();
        let mut movements = vec![];
        previous(&mut position, false, &mut movements);
        assert_eq!(movements.len(), 2);
    }

    #[test]
    fn previous_is_deterministic_2ply() {
        let sfens = [
            "4k4/4+N4/9/9/9/4L4/9/9/9 w 2r2b4g4s3n3l18p 1",
            "8p/8O/9/9/9/7O1/7O+p/7OO/9 b RBGS 1",
            "4k4/9/9/9/9/9/9/9/4K4 b 2r2b4g4s4n4l18p 1",
        ];

        for sfen in sfens {
            let p0 = PositionAux::from_sfen(sfen).unwrap();

            let mut p0a = p0.clone();
            let mut undo1_a = vec![];
            previous(&mut p0a, true, &mut undo1_a);

            let mut p0b = p0.clone();
            let mut undo1_b = vec![];
            previous(&mut p0b, true, &mut undo1_b);
            assert_eq!(
                undo1_a, undo1_b,
                "previous(1st ply) not deterministic for sfen={}",
                sfen
            );

            for (i1, m1) in undo1_a.iter().enumerate() {
                let mut q1a = p0.clone();
                q1a.undo_move(m1);
                let mut undo2_a = vec![];
                previous(&mut q1a, true, &mut undo2_a);

                let mut q1b = p0.clone();
                q1b.undo_move(m1);
                let mut undo2_b = vec![];
                previous(&mut q1b, true, &mut undo2_b);

                assert_eq!(q1a.digest(), q1b.digest(), "q1 digest differs i1={}", i1);
                assert_eq!(
                    undo2_a, undo2_b,
                    "previous(2nd ply) not deterministic sfen={} i1={}",
                    sfen, i1
                );

                for (i2, m2) in undo2_a.iter().enumerate() {
                    let mut q2a = q1a.clone();
                    q2a.undo_move(m2);
                    let mut q2b = q1b.clone();
                    q2b.undo_move(m2);
                    assert_eq!(
                        q2a.digest(),
                        q2b.digest(),
                        "q2 digest differs sfen={} i1={} i2={}",
                        sfen,
                        i1,
                        i2
                    );
                }
            }
        }
    }
}
