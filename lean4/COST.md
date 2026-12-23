# Resources and measurement · 计算资源与计量

[Combined job ledger](evidence/jobs.csv) · [78 individual processes](evidence/supplement.jsonl) · [Supplemental checks](evidence/checks.csv) · [Audit](AUDIT.en.md)

## Supplemental acceptance · 本次追加验收

The independent allowance for this batch was **12,000 CPU seconds**. The cut-off for this report is the end of the post-run identity check at 2026-12-23 03:37:46.780931 UTC. The earlier budget is separate. There were no additional paid models or external compute services.

| Work / 作业 | Jobs / 项 | CPU seconds / 秒 | Peak RSS per job / GiB |
|---|---:|---:|---:|
| 78 replays / 方格块重放 | 78 | 8777.019459 | 1.7858 |
| preflight | 1 | 6.873831 | 0.1228 |
| prepare | 1 | 0.109604 | 0.0376 |
| readiness | 1 | 1.659694 | 0.0803 |
| postflight | 1 | 6.949139 | 0.1224 |
| Total to cut-off / 截止时点合计 | 82 | 8792.611727 | 1.7858 |

* New replay interval · 新增重放区间 **2026-12-23 02:47:19.459198 to 2026-12-23 03:37:33.166674 UTC**, 3013.707476 seconds from first start to last completion. At most three workers, each with `LEAN_NUM_THREADS=1`.
* New replay CPU · 新增重放 **8777.019459 s**, including 8688.070553 s user time and 88.948906 s system time. Median CPU per target 112.810461 s. Maximum 137.498827 s for `SquareBlock041`. Per-process CPU limit 300 s, elapsed limit 600 s. No failed or repeated target.
* The largest reported resident set for a new Lean process was 1.7858 GiB for `SquareBlock059`. It measures one job, not the maximum of concurrent jobs or the whole machine.
* Added measured work through the cut-off · 截至上述时点本批已计量 **8792.611727 / 12,000 CPU s**. Across both budgets to that point · 两批至该时点合计 **56167.410757 CPU s**.

The supplemental ledger includes the Lean workers and the named auxiliary checks through the postflight comparison. It freezes before report assembly, archive creation and final validation of that archive. This avoids referring to an archive's own future verification costs. Editing, interaction, scheduler overhead and time inside the language model are outside these job measurements. Preparation and delivery commands after this cut-off are tracked in the local handoff. No monetary cost is inferred.

本批单独结算。首项单独运行，通过后至多三项并行。各项 CPU 是本机报告的用户态与内核态之和。单项经过时间使用单调时钟，重放区间由 UTC 起止时间给出。各作业存在重叠，不能把经过时间求和当作总时长。RSS 原始单位是 macOS 字节。明细逐项保留小数，分组值由未进行展示舍入的数据汇总。表中截止到运行后环境比对完成，后续封包与最终解包检查另记本地交付记录。编辑、交互、调度及模型内部资源不在子进程计量内。

## Original acceptance · 前次验收

The original 2,160 job records are preserved as the exact byte prefix of [jobs.csv](evidence/jobs.csv). The earlier allowance was 48,000 CPU seconds, including development attempts and expected negative controls. No earlier job was rerun for this supplement. The machine used for the measurements was an Apple arm64 Mac with 15 logical cores and 24 GiB memory.

| Earlier phase / 前次阶段 | Jobs / 项 | CPU seconds / 秒 | Peak RSS per job / GiB |
|---|---:|---:|---:|
| env | 7 | 59.515950 | 0.8108 |
| dev | 1400 | 23746.056620 | 13.7873 |
| clean | 265 | 16034.068200 | 9.7890 |
| replay | 477 | 7381.238740 | 9.8998 |
| audit | 11 | 153.919520 | 3.3183 |

The original `replay` phase included four tool trials in addition to 473 named target jobs. Only the 473 named jobs contribute to the earlier module coverage. The original `clean` phase was a project rebuild in an isolated directory with shared, pinned upstream packages. The recorded work, including failed development attempts, totaled 47374.79903 CPU seconds. It gives an indication of local cost, with no guarantee about other hardware.

前次从 2026-12-22 02:51 UTC 到 22:33:55 UTC，期间有交互、休眠或计时空档。原阶段的测量包括开发、失败及预期拒绝用例。已有非零退出不混入本次新处理的 78 项。前次构建复用固定的上游缓存。隔离重建的 `clean` 及原 `replay` 均包含在前次总额中，没有从本次预算再次扣除。计算量只用于报告实际成本。
