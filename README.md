# fmrs::futsuu — Benchmark History

- **Latest Commit**: [`e81a873`](https://github.com/ogiekako/fmrs/commit/e81a8730e3c928633ed4a14b9059aef122c2ada5) (2026-12-05T00:45:02Z)
- **Recorded Runs**: 13
- **Struct Sizes**: `ShtsumePos` = 680 B, `FmrsPos` = 304 B
- **1T Deterministic (`std`, 11 problems, hash=256MB)**: `FmrsPos` **5.061s** (8,794,584 nodes, 1737.7 kNPS) vs `ShtsumePos` 5.913s (9,210,231 nodes, 1557.7 kNPS) — `SH / FMRS` = **1.17x**
- **Long-Mate Parallel (`long`, 4 problems, 4T, hash=1024MB)**: `FmrsPos` **10.709s** (37,103,506 nodes, 3464.8 kNPS)

## Long-Mate Parallel Trends (Independent Y-Axis per Problem)

![Long-Mate Parallel Solve Time](./charts/long_mt_time_grid.svg)

![Long-Mate Parallel Search Nodes](./charts/long_mt_nodes_grid.svg)

## 1T Deterministic Trends (0% Thread-Scheduling Noise)

![1T Total Search Nodes](./charts/std_1t_nodes.svg)

![1T Total Solve Time](./charts/std_1t_time.svg)

![1T Aggregate Throughput](./charts/std_1t_knps.svg)

![1T Long Problems per Problem](./charts/std_1t_long_grid.svg)

## Latest Long-Mate Parallel Suite (`e81a873`, 4T, hash=1024MB)

| Problem | Note | Result | Nodes | Time | kNPS | GC |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `zuko_01_69` | 69手 (将棋図巧 第1番) | M71 | 4,820,976 (-1.5%) | 1.349s (-19.2%) | 3572.4 | 0 |
| `zuko_99_kemuri_117` | 117手 (将棋図巧 第99番 煙詰) | M117 | 2,180,789 (-2.0%) | 0.625s (-21.4%) | 3491.6 | 0 |
| `zuko_100_kotobuki_611` | 611手 (将棋図巧 第100番 寿) | M611 | 573,765 (-2.6%) | 0.164s (-24.4%) | 3497.2 | 0 |
| `microcosmos_1525` | 1525手 (橋本孝治 ミクロコスモス) | M1541 | 29,527,976 (+31.4%) | 8.570s (+3.7%) | 3445.3 | 0 |

## Latest 1T Deterministic Suite (`e81a873`, 1T, hash=256MB)

| Problem | Note | SH Res | SH Nodes | SH Time | SH kNPS | FMRS Res | FMRS Nodes | FMRS Time | FMRS kNPS | SH/FMRS |
| --- | --- | --- | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| `sample_classic_3` | 3手 (shtsume sample) | M3 | 254 | 0.000s (-50.0%) | 2019.5 | M3 | 223 | 0.000s (+33.3%) | 610.0 | 0.25x |
| `yane_2_5` | 5手 (YaneuraOu test) | M5 | 376 | 0.000s (-33.3%) | 1724.1 | M5 | 244 | 0.000s (+33.3%) | 689.2 | 0.50x |
| `lances_11` | 11手 (shtsume wiki / YaneuraOu) | M11 | 1,079 | 0.001s (-25.0%) | 1961.7 | M11 | 1,447 | 0.001s (-25.0%) | 2288.5 | 1.00x |
| `zuko_05_21` | 21手 (将棋図巧 第5番) | M21 | 3,996 | 0.002s (-31.2%) | 1777.5 | M21 | 3,634 | 0.002s (-33.3%) | 1997.6 | 1.22x |
| `yane_5_fg` | 実戦詰 (YaneuraOu Floodgate #5) | M29(余) | 396,519 | 0.262s (-20.8%) | 1512.7 | M39(余) | 172,988 | 0.095s (-17.7%) | 1812.6 | 2.75x |
| `yane_7_fg` | 実戦詰 (YaneuraOu Floodgate #7) | M27(余) | 625,505 | 0.440s (-20.9%) | 1422.8 | M33(余) | 447,314 | 0.262s (-16.4%) | 1708.0 | 1.68x |
| `yane_10_fg_23` | 23手 (YaneuraOu Floodgate #10) | M25 | 810,600 | 0.541s (-18.2%) | 1498.8 | M25 | 1,161,667 | 0.650s (-16.2%) | 1786.3 | 0.83x |
| `yane_13_fg` | 実戦詰 (YaneuraOu Floodgate #13) | M19 | 894,186 | 0.605s (-19.8%) | 1477.2 | M29(余) | 856,150 | 0.492s (-15.0%) | 1740.5 | 1.23x |
| `zuko_01_69` | 69手 (将棋図巧 第1番) | M71 | 4,971,383 | 3.082s (-19.5%) | 1612.9 | M71 | 4,000,137 | 2.265s (-13.8%) | 1765.7 | 1.36x |
| `zuko_99_kemuri_117` | 117手 (将棋図巧 第99番 煙詰) | M117 | 673,985 | 0.440s (-20.8%) | 1532.6 | M117 | 1,742,380 | 1.068s (-15.4%) | 1631.6 | 0.41x |
| `zuko_100_kotobuki_611` | 611手 (将棋図巧 第100番 寿) | M611 | 832,348 | 0.540s (-21.2%) | 1542.2 | M611 | 408,400 | 0.225s (-16.6%) | 1815.7 | 2.40x |

## Recorded Runs

| Commit | Date (UTC) | 1T FMRS Nodes | 1T FMRS Time | 1T SH/FMRS | Long MT Time (T) | Microcosmos | Reasons / Note |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`e81a873`](https://github.com/ogiekako/fmrs/commit/e81a8730e3c928633ed4a14b9059aef122c2ada5) | 2026-12-05 00:45:02 | 8,794,584 | 5.061s | 1.17x | 10.71s (4T) | 8.57s | test(futsuu): Type III周期検出の発火検証を1T決定的探索に分離し並列フレークを解消 (`1T SH time -19.85%, 1T FMRS time -14.94%, 1T SH kNPS +24.77%, 1T FMRS kNPS +17.56%, long:zuko_01_69 verdict changed, long:microcosmos_1525 verdict changed, Long MT nodes +22.94%, Long MT kNPS +25.69%`) |
| [`d108477`](https://github.com/ogiekako/fmrs/commit/d108477380a7a387e532bbd9a5e4f91834bdc865) | 2026-12-04 23:05:05 | 8,794,584 | 5.950s | 1.24x | 10.95s (4T) | 8.27s | perf: PEXT1段利き・ロックフリー並列置換表・差分巻き戻し等でソルバ全体を高速化 (`1T SH time -5.02%, 1T FMRS time -10.07%, 1T SH kNPS +5.29%, 1T FMRS kNPS +11.19%, long:zuko_01_69 verdict changed, long:microcosmos_1525 verdict changed, Long MT time -25.60%, Long MT nodes -13.64%, Long MT kNPS +16.08%`) |
| [`c806a12`](https://github.com/ogiekako/fmrs/commit/c806a128bbf1de899f389860f5d019ab729ae8c6) | 2026-12-04 20:29:31 | 8,794,584 | 6.616s | 1.17x | 14.72s (4T) | 11.61s | perf(fmrs_core): Movementのu32パック化と一括マスクカーネル化により王手生成・王手逃れ生成をさらに高速化 (`std:zuko_99_kemuri_117/fmrs verdict changed, 1T FMRS nodes +0.85%, 1T SH time +3.26%, 1T SH kNPS -3.15%, long:microcosmos_1525 verdict changed, Long MT time +11.73%, Long MT nodes +9.29%`) |
| [`07cdbee`](https://github.com/ogiekako/fmrs/commit/07cdbee37955b5c92740e669ff43c39fa347b603) | 2026-12-04 06:18:56 | 8,720,331 | 6.526s | 1.15x | 13.17s (4T) | 9.56s | futsuu: ConventionalVerifier の既定を緩いモードに戻し、厳密モードは明示指定にする (`long:zuko_01_69 verdict changed, long:microcosmos_1525 verdict changed, Long MT time -5.99%, Long MT nodes -7.71%`) |
| [`1a0b169`](https://github.com/ogiekako/fmrs/commit/1a0b169298a4f62230ec6d294379affd0515564e) | 2026-12-04 04:59:44 | 8,720,331 | 6.519s | 1.15x | 14.01s (4T) | 10.78s | fix(futsuu): generate evasions after PV extraction only when the defender is to move (`1T SH time +29.63%, 1T FMRS time +19.30%, 1T SH kNPS -22.86%, 1T FMRS kNPS -16.17%, long:microcosmos_1525 verdict changed, Long MT time +30.64%, Long MT kNPS -25.11%`) |
| [`000389c`](https://github.com/ogiekako/fmrs/commit/000389c2bf347532ff0a41ff8fdce88dbb6d7f6c) | 2026-12-04 04:02:40 | 8,720,331 | 5.464s | 1.06x | 10.72s (4T) | 8.32s | fix(futsuu): enforce sound disproof by default in ConventionalVerifier and avoid hiding shortcuts behind undecided checks (`1T SH time -15.32%, 1T FMRS time -14.50%, 1T SH kNPS +18.09%, 1T FMRS kNPS +16.95%, long:zuko_01_69 verdict changed, Long MT nodes +19.86%, Long MT kNPS +15.14%`) |
| [`9b9b7d9`](https://github.com/ogiekako/fmrs/commit/9b9b7d9dffd20b93abb8a8d329b0886cff7b6e2b) | 2026-11-29 01:41:00 | 8,720,331 | 6.391s | 1.07x | 10.30s (4T) | 7.77s | fix(futsuu): re-solve short PV when futile interposition has non-futile sibling evasions (`1T FMRS time +4.68%, 1T FMRS kNPS -4.47%, long:zuko_01_69 verdict changed, long:microcosmos_1525 verdict changed, Long MT time -27.37%, Long MT nodes -17.30%, Long MT kNPS +13.86%`) |
| [`2331b31`](https://github.com/ogiekako/fmrs/commit/2331b31bb7ce7a3552c820415dd5f67e43dc5a7f) | 2026-11-27 12:33:36 | 8,720,331 | 6.105s | 1.15x | 14.18s (4T) | 11.41s | fix(futsuu): harden tsume futile-interposition, PV stabilization, perfection verification, and test suite (`1T FMRS nodes -0.01%, 1T SH time -4.39%, 1T FMRS time -5.58%, 1T SH kNPS +4.59%, 1T FMRS kNPS +5.91%, long:microcosmos_1525 verdict changed, Long MT time +10.45%, Long MT nodes +10.40%`) |
| [`db0e90a`](https://github.com/ogiekako/fmrs/commit/db0e90a6aef1ce633a1aeabcca849037e4345ee4) | 2026-11-27 08:50:49 | 8,721,230 | 6.466s | 1.13x | 12.84s (4T) | 9.84s | Cherry-pick validated futsuu soundness fixes and safety guards from tsumegen/fmrs (`std:zuko_01_69/shtsume verdict changed, std:zuko_99_kemuri_117/fmrs verdict changed, 1T SH nodes +0.70%, 1T FMRS nodes +5.39%, 1T FMRS time +4.41%, long:microcosmos_1525 verdict changed`) |
| [`5c7d270`](https://github.com/ogiekako/fmrs/commit/5c7d27038a3eba53ea71fef805b1304a041b91ad) | 2026-11-27 08:25:44 | 8,275,216 | 6.192s | 1.18x | 13.23s (4T) | 10.38s | fix(futsuu): parallelize solve_unbounded_pn and optimize perfection verification (`1T SH time +15.92%, 1T FMRS time +10.91%, 1T SH kNPS -13.73%, 1T FMRS kNPS -9.84%, Long MT time +21.87%, Long MT kNPS -19.66%`) |
| [`70d03a2`](https://github.com/ogiekako/fmrs/commit/70d03a206fcc736fc91862292ed67635b35df48d) | 2026-11-27 03:58:46 | 8,275,216 | 5.583s | 1.13x | 10.85s (4T) | 8.56s | Add perfection check option and KIF shortcut branch display for futsuu solver (`1T SH time -14.64%, 1T FMRS time -17.41%, 1T SH kNPS +17.16%, 1T FMRS kNPS +21.08%, long:zuko_01_69 verdict changed, Long MT time -22.29%, Long MT kNPS +26.87%`) |
| [`2324f1e`](https://github.com/ogiekako/fmrs/commit/2324f1e0e7b6b40768464b9bad1ec769d1951d42) | 2026-11-27 01:51:02 | 8,275,216 | 6.760s | 1.09x | 13.97s (4T) | 10.62s | feat(futsuu): add solve_unbounded_pn and without_attacker_hand_piece for sound perfection verification (`1T SH time +19.09%, 1T FMRS time +21.05%, 1T SH kNPS -16.03%, 1T FMRS kNPS -17.39%, long:zuko_01_69 verdict changed, long:microcosmos_1525 verdict changed, Long MT time +6.88%, Long MT nodes -24.85%, Long MT kNPS -29.69%`) |
| [`a6831d6`](https://github.com/ogiekako/fmrs/commit/a6831d6ddbc8b4d249f5f27ee721bdb25b5ad1b9) | 2026-11-26 04:45:07 | 8,275,216 | 5.585s | 1.11x | 13.07s (4T) | 10.83s | Rename fmrs_core::shtsume to futsuu and add 1T/long-mate futsuu benchmark suite (`initial baseline`) |
