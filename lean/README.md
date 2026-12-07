# fmrs Lean 4 形式検証スイート

`fmrs_core` の王手生成・王手検出・王手逃れ（および逆王手逃れ）生成ロジックと、普通詰将棋ソルバー（`futsuu`）の探索核・証明書検査に対する Lean 4 形式証明プロジェクトです（外部ライブラリ依存なし、Lean `v4.36.0` 標準ライブラリのみを使用）。

## ディレクトリ構成

- `Fmrs/Basic.lean`: `Color`, `Kind`, `Square` (`Fin 81`), `Movement`, `HintedMovement` の定義
- `Fmrs/Spec.lean`: 座標ベースの素朴な将棋ルール仕様（王手生成 `Spec.IsLegalCheck` / `Spec.ValidBlackPos` / `Spec.allLegalChecks`、および手番汎用の王手逃れ・逆王手逃れ `Spec.IsLegalEvasion` / `Spec.ValidEvasionPos` / `Spec.allLegalEvasions`）
- `Fmrs/BitBoard.lean`: 81bit ビットボード (`BitVec 81`) とメンバーシップ・単元集合・半直線 `rayFrom` の基本補題
- `Fmrs/Primitives.lean`: Layer 1 プリミティブ関数群（Rust 側の実装は `exhaustive_primitive_tests.rs` で全入力パターン網羅検証済み）
- `Fmrs/FutsuuSpec.lean`: 普通詰将棋のゲーム理論的仕様（`FutsuuPos`, 詰み述語 `IsMateOr` / `IsMateAnd`, 攻方戦略 `StrategyForcesOr` / `StrategyForcesAnd`, 最長応手手順 `IsSigmaLongestPv`、無駄合の概念を含まない全合法応手定義）
- `Fmrs/FutsuuPrimitives.lean`: `MKey`（7駒種持駒パック）・`TData`・`MKeyCmp` のプリミティブ定義と基本補題
- `Fmrs/Generated/`:
  - `BlackKernel.lean`: `rust/fmrs_core/src/position/advance/black_kernel.rs` の AST から `syn` トランスパイラによって機械的に生成される王手生成コア定義（手動編集禁止）
  - `EvasionKernel.lean`: `rust/fmrs_core/src/position/advance/evasion_kernel.rs` の AST から機械的に生成される王手検出・王手逃れ生成コア定義（手動編集禁止）
  - `FutsuuKernel.lean`: `rust/fmrs_core/src/futsuu/futsuu_kernel.rs` の AST から機械的に生成される `MKey` 証明駒・反証駒・優越判定コア定義（手動編集禁止）
- `Fmrs/Proofs/`:
  - `Geometry.lean`: `Spec.attacks` の普遍特徴付け、利きの色反転対称性、行き所のない駒の自動除外、ピン半直線・非共線補題、着手前後の直接王手不変補題
  - `BoardLemmas.lean`: `PositionAux` クエリ特徴付け、`compute_pinned_bb` の完全特徴付け、先手王手生成における着手後の王手・自玉安全性の必要十分条件
  - `Phases.lean`: 王手生成 4 フェーズ（`gen_drops`, `gen_non_leap_direct`, `gen_leap_direct`, `gen_discovered`）の出力特徴付けと `Nodup` 証明
  - `Theorems.lean`: 王手生成の主定理（健全性 `gen_black_checks_sound`、完全性 `gen_black_checks_complete`、無重複性 `gen_black_checks_nodup` / `gen_black_checks_hinted_nodup`）および `#print axioms` 検査
  - `EvasionDefs.lean`: 手番汎用盤面遷移 `moveTurnBoard`、王手駒不変条件 `ValidAttacker`、玉一意性・事前非王手補題
  - `EvasionBoardLemmas.lean`: `find_attacker` の完全特徴付け（`find_attacker_none_iff`, `find_attacker_valid`）、逆王手判定（`does_drop_check_opponent_eq`, `does_move_check_opponent_eq`）、両王手の静的分離補題（`distinct_attackers_disjoint_intercept`）、および `Spec.IsLegalEvasion` の必要十分条件
  - `EvasionPhases.lean`: `ordered_between` / `king_then_king_or_night_power` 補題、`gen_king_evasions` / `gen_evasions_to` / `gen_evasions` の各フェーズ出力特徴付けと `Nodup` 証明
  - `EvasionTheorems.lean`: 王手逃れ生成の主定理（健全性 `gen_evasions_sound`、完全性 `gen_evasions_complete`、無重複性 `gen_evasions_nodup` / `gen_evasions_hinted_nodup`、詰み特徴付け `gen_evasions_nil_iff_no_legal_evasion`）および通常王手生成と逆王手逃れを統合した `black::advance` 全体の正当性定理 `black_advance_full_correct`
  - `FutsuuLemmas.lean`: 持駒単調性（`isMateOr_mono`）・`MKey` 優越・盤面遷移の補助定理
  - `FutsuuTheorems.lean`: `FutsuuKernel` 各関数の正当性（証明駒・反証駒・優越・`NiCache`・内部 `futile_drop` 枝刈り・循環閉包反証）および探索状態機械全体の健全性定理 `futsuu_solver_e2e_sound`
  - `FutsuuCert.lean`: 攻方戦略 `σ` の性質と実行可能な証明書検証器 `verifySigmaLongestCertB`、および健全性定理 `verifySigmaLongestCertB_sound`（`ValidFutsuuBlackPos`, `IsMateOr`, `IsSigmaLongestPv`, 非循環詰み手順を保証）
- `Main.lean`: Rust 統合テストから呼び出されるストリーム照合・証明書検証用実行器（`--batch-verify` / `--batch-verify-evasion` / `--batch-verify-futsuu` / `--verify-futsuu-pv` / `--verify-futsuu-cert`）

## ビルド・検証コマンド

```bash
# Lean 側の全証明ビルド（sorry / 独自公理ゼロ検証を含む）
cd lean && lake build

# Rust 側 black_kernel.rs / evasion_kernel.rs / futsuu_kernel.rs を変更した際の Lean 定義再生成
cd rust && UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel

# Layer 1 全数網羅テスト + AST 同期 & Lean 証明検査 + E2E 照合・証明書検証テストの一括実行
cd rust && cargo test --release -p fmrs_core
```
