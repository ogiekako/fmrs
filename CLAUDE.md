# Instructions

- Use `cargo t` instead of `cargo test` (runs `--all` by default).

# Domain

This repository contains two distinct shogi problem solvers sharing `fmrs_core` board/move-generation primitives:

- **Helpmate-tsume (協力詰)** (`fmrs_core::search`, `fmrs_core::solve`, `command/one_way_mate`):
  Both sides cooperate toward mate, so the search has no AND/OR minimax structure.
  Consequently adversarial-search techniques like **df-pn / proof-number search do NOT apply** to helpmate.
  "Uniqueness" of a helpmate position means there is exactly **one** cooperative move sequence to mate — i.e. a **solution-path-count == 1** problem over the DAG of positions, framed via BFS / topological path-count DP.
- **Ordinary tsume (普通詰将棋)** (`fmrs_core::futsuu`, `bin/futsuu_bench`, `lean/`):
  Adversarial AND/OR game where the attacker forces mate against all legal defender evasions (with no `無駄合` exception in the formal specification).
  This subsystem uses single-threaded and parallel df-pn search with hand-dominance transposition tables (`TBase` / `SharedTBase`), `NiCache`, cycle skipping, and Lean 4 formal verification (`lean/Fmrs/Proofs/FutsuuTheorems.lean`, `FutsuuCert.lean`).
