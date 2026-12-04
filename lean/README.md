# fmrs Lean 4 形式検証スイート

`fmrs_core` の指し手生成ロジックに対する Lean 4 形式証明プロジェクトです（外部ライブラリ依存なし、Lean `v4.36.0` 標準ライブラリのみを使用）。

## ディレクトリ構成

- `Fmrs/Basic.lean`: `Color`, `Kind`, `Square` (`Fin 81`), `Movement`, `HintedMovement` の定義
- `Fmrs/Spec.lean`: 座標ベースの素朴な将棋ルール仕様 `Spec.IsLegalCheck` / `Spec.ValidBlackPos` / `Spec.allLegalChecks`
- `Fmrs/BitBoard.lean`: 81bit ビットボード (`BitVec 81`) とメンバーシップ・単元集合・半直線 `rayFrom` の基本補題
- `Fmrs/Primitives.lean`: Layer 1 プリミティブ関数群（Rust 側の実装は `exhaustive_primitive_tests.rs` で全入力パターン網羅検証済み）
- `Fmrs/Generated/BlackKernel.lean`: `rust/fmrs_core/src/position/advance/black_kernel.rs` の AST から `syn` トランスパイラによって機械的に生成される王手生成コア定義（手動編集禁止）
- `Fmrs/Proofs/`:
  - `Geometry.lean`: `Spec.attacks` の普遍特徴付け、利きの色反転対称性、行き所のない駒の自動除外、ピン半直線・非共線補題、着手前後の直接王手不変補題
  - `BoardLemmas.lean`: `PositionAux` クエリ特徴付け、`compute_pinned_bb` の完全特徴付け、着手後の王手・自玉安全性の必要十分条件
  - `Phases.lean`: 4 フェーズ（`gen_drops`, `gen_non_leap_direct`, `gen_leap_direct`, `gen_discovered`）それぞれの出力特徴付けと `Nodup` 証明
  - `Theorems.lean`: 主定理（健全性 `gen_black_checks_sound`、完全性 `gen_black_checks_complete`、無重複性 `gen_black_checks_nodup` / `gen_black_checks_hinted_nodup`）および `#print axioms` による公理検査
- `Main.lean`: Rust 統合テスト（`lean_check_gen_parity.rs`）から呼び出されるストリーム照合用実行器（`--batch-verify`）

## ビルド・検証コマンド

```bash
# Lean 側の全証明ビルド（sorry / 独自公理ゼロ検証を含む）
cd lean && lake build

# Rust 側 black_kernel.rs を変更した際の BlackKernel.lean 再生成
cd rust && UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel

# Layer 1 全数網羅テスト + AST 同期 & Lean 証明検査 + 1500局面 E2E 照合テストの一括実行
cd rust && cargo test -p fmrs_core
```
