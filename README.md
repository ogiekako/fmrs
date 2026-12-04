# fmrs::futsuu — Benchmark History

- **Latest Commit**: [`07cdbee`](https://github.com/ogiekako/fmrs/commit/07cdbee37955b5c92740e669ff43c39fa347b603) (2026-12-04T06:18:56Z)
- **Recorded Runs**: 10
- **Struct Sizes**: `ShtsumePos` = 680 B, `FmrsPos` = 272 B
- **1T Deterministic (`std`, 11 problems, hash=256MB)**: `FmrsPos` **6.526s** (8,720,331 nodes, 1336.2 kNPS) vs `ShtsumePos` 7.522s (9,210,231 nodes, 1224.4 kNPS) — `SH / FMRS` = **1.15x**
- **Long-Mate Parallel (`long`, 4 problems, 4T, hash=1024MB)**: `FmrsPos` **13.171s** (31,974,548 nodes, 2427.6 kNPS)

## Long-Mate Parallel Trends (Independent Y-Axis per Problem)

![Long-Mate Parallel Solve Time](./charts/long_mt_time_grid.svg)

![Long-Mate Parallel Search Nodes](./charts/long_mt_nodes_grid.svg)

## 1T Deterministic Trends (0% Thread-Scheduling Noise)

![1T Total Search Nodes](./charts/std_1t_nodes.svg)

![1T Total Solve Time](./charts/std_1t_time.svg)

![1T Aggregate Throughput](./charts/std_1t_knps.svg)

![1T Long Problems per Problem](./charts/std_1t_long_grid.svg)

## Latest Long-Mate Parallel Suite (`07cdbee`, 4T, hash=1024MB)

| Problem | Note | Result | Nodes | Time | kNPS | GC |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `zuko_01_69` | 69手 (将棋図巧 第1番) | M71 | 5,705,400 (+5.4%) | 2.132s (+4.6%) | 2676.6 | 0 |
| `zuko_99_kemuri_117` | 117手 (将棋図巧 第99番 煙詰) | M117 | 2,466,262 (+3.1%) | 1.189s (+24.4%) | 2073.9 | 0 |
| `zuko_100_kotobuki_611` | 611手 (将棋図巧 第100番 寿) | M611 | 588,046 (-3.4%) | 0.289s (+21.5%) | 2032.2 | 0 |
| `microcosmos_1525` | 1525手 (橋本孝治 ミクロコスモス) | M1529 | 23,214,840 (-11.5%) | 9.561s (-11.3%) | 2428.1 | 0 |

## Latest 1T Deterministic Suite (`07cdbee`, 1T, hash=256MB)

| Problem | Note | SH Res | SH Nodes | SH Time | SH kNPS | FMRS Res | FMRS Nodes | FMRS Time | FMRS kNPS | SH/FMRS |
| --- | --- | --- | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| `sample_classic_3` | 3手 (shtsume sample) | M3 | 254 | 0.000s (-33.3%) | 1214.1 | M3 | 223 | 0.000s (-25.0%) | 754.8 | 0.67x |
| `yane_2_5` | 5手 (YaneuraOu test) | M5 | 376 | 0.000s (-25.0%) | 1172.8 | M5 | 244 | 0.000s (+0.0%) | 758.2 | 1.00x |
| `lances_11` | 11手 (shtsume wiki / YaneuraOu) | M11 | 1,079 | 0.001s (-20.0%) | 1366.6 | M11 | 1,447 | 0.001s (-30.8%) | 1564.2 | 0.89x |
| `zuko_05_21` | 21手 (将棋図巧 第5番) | M21 | 3,996 | 0.003s (-31.1%) | 1283.0 | M21 | 3,634 | 0.003s (-23.7%) | 1257.6 | 1.07x |
| `yane_5_fg` | 実戦詰 (YaneuraOu Floodgate #5) | M29(余) | 396,519 | 0.335s (-4.9%) | 1183.8 | M39(余) | 173,002 | 0.126s (-0.9%) | 1373.3 | 2.66x |
| `yane_7_fg` | 実戦詰 (YaneuraOu Floodgate #7) | M27(余) | 625,505 | 0.565s (-1.1%) | 1106.7 | M33(余) | 447,576 | 0.362s (-0.3%) | 1236.1 | 1.56x |
| `yane_10_fg_23` | 23手 (YaneuraOu Floodgate #10) | M25 | 810,600 | 0.691s (+0.1%) | 1173.7 | M25 | 1,162,769 | 0.875s (-1.1%) | 1329.6 | 0.79x |
| `yane_13_fg` | 実戦詰 (YaneuraOu Floodgate #13) | M19 | 894,186 | 0.784s (+1.2%) | 1140.2 | M29(余) | 856,012 | 0.655s (-1.7%) | 1306.2 | 1.20x |
| `zuko_01_69` | 69手 (将棋図巧 第1番) | M71 | 4,971,383 | 3.882s (+0.3%) | 1280.8 | M71 | 4,001,947 | 2.883s (-0.2%) | 1388.2 | 1.35x |
| `zuko_99_kemuri_117` | 117手 (将棋図巧 第99番 煙詰) | M117 | 673,985 | 0.562s (-0.1%) | 1198.4 | M119 | 1,664,848 | 1.316s (+2.3%) | 1265.4 | 0.43x |
| `zuko_100_kotobuki_611` | 611手 (将棋図巧 第100番 寿) | M611 | 832,348 | 0.699s (+2.7%) | 1191.5 | M611 | 408,629 | 0.305s (+3.3%) | 1337.9 | 2.29x |

## Recorded Runs

| Commit | Date (UTC) | 1T FMRS Nodes | 1T FMRS Time | 1T SH/FMRS | Long MT Time (T) | Microcosmos | Reasons / Note |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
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
