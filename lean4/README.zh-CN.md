# 广播支配的 Lean 4 形式化补充

[English](README.md) · [内核审计](AUDIT.md) · [复验方法](VERIFY.md) · [资源](COST.md)

本工程以 [v2.0.0 的 55 页英文研究预印本](https://raw.githubusercontent.com/fly-ctrl/broadcast-domination/a280e2711d772384579a3c5173f4306f740f7dcb/full/broadcast-domination-full.pdf) 为准。数学结果按该版 §1 的 A–I 编号。全库入口为 [Broadcast.lean](Broadcast.lean)，使用 Lean 4.33.1、Lake 和指定提交的 Mathlib。

**551/551 个项目模块均已从源码构建并完成额外重放。** 前次 473 个，新增 78 个，两个批次无重叠。所有 41 个检查入口的项目内部依赖均已覆盖。16 × 16 方格最小值所需的 80 个分块全部完成。报告分别记录独立进程的重放结果与公理检查，使用的是同一版 Lean 内核。详见[逐命题表](evidence/claim-coverage.csv)和[逐模块记录](evidence/replay-records.csv)。

在本目录可先离线运行 `python3 -B check_evidence.py` 核对记录。数学复验请依[源码复验说明](VERIFY.md)运行 Lean。论文仍是未经同行评议的预印本。

## 从哪里开始

| 要解决的问题 | 建议入口 |
|---|---|
| 九个主定理各自说了什么，哪些条件容易误读 | [THEOREMS.md](THEOREMS.md) · [Results.lean](Broadcast/Results.lean) · [ResultC.lean](Broadcast/ResultC.lean) |
| 原始接收和密度定义如何表述 | [Original.lean](Broadcast/Original.lean) · [实际打印的签名和定义](evidence/statements.txt) |
| 哪些是完整证明，哪些属于原文中的其他工作 | [REVIEW.md](REVIEW.md) · [CERTIFICATES.md](CERTIFICATES.md) |
| 如何独立复验 | [VERIFY.md](VERIFY.md) · [verify.py](verify.py) |
| 编译、信任边界、运行成本 | [AUDIT.md](AUDIT.md) · [COST.md](COST.md) · [额外重放范围](evidence/modules.csv) |
| 以后如何作为公开补充提供 | [RELEASE.md](RELEASE.md) |

第一次检查建议从有限方格开始。下列命令只需要相应 Lean 发行版，在项目根目录运行。

```sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p .verification/quick/Broadcast
lean -o .verification/quick/Broadcast/Square.olean Broadcast/Square.lean
LEAN_PATH=.verification/quick lean scripts/Quick.lean
```

这一步可以核对 53 塔构造和旧公式的严格反例。证明**不存在更小的解**还需完成四角下界。完整复验请依 [构建说明](VERIFY.md) 准备固定依赖，再运行以下命令。长证书需要以小时计的本地计算。

```sh
python3 -B verify.py build
python3 -B verify.py audit
python3 -B verify.py replay
```

## 两种读法

1. [Paper](Broadcast/Results.lean) 与 [Paper.C](Broadcast/ResultC.lean) 是主验收入口。从 `Broadcast.Paper.A` 到 `Broadcast.Paper.I` 按原参数域陈述最优性、分类、稳定性或相应的比较。特别注意 A 的周期限制只用于分类，E 和 G 的最优性只在单格子范围内，I 只在标准图案范围内。
2. [Text](Broadcast/Original.lean) 用塔的集合、对塔子类型求实信号总和、对半开窗取实际基数和上极限来写同一批优化问题。它只导入 Mathlib。其他文件证明该写法与主证明采用的有限支撑、计数及密度定义的关系。`IsLeast` 同时要求有实例和对所有竞争者成立的下界。此入口着重核对定义、数值和达到性，完整分类仍应读 `Paper`。两个入口共享已证明的定理。

小型核验例子可直接打开 [Square](Broadcast/Square.lean)、[ProbeRegression](Broadcast/ProbeRegression.lean) 或 [QuarterRegression](Broadcast/QuarterRegression.lean)。对计算量较大的结果，可从 [实际证明依赖](evidence/claims.csv) 反查各项使用了哪些模块。独立的整数格枚举校验从 [Hermite](Broadcast/Hermite.lean) 开始。没有把原论文程序的输出作为 Lean 假设。

## 论文版本

| 对象 | 固定值 |
|---|---|
| Git 提交 | `a280e2711d772384579a3c5173f4306f740f7dcb` |
| [v2.0.0](https://github.com/fly-ctrl/broadcast-domination/releases/tag/v2.0.0) 完整证据包 SHA-256 | `06d55ebb8da55c79a982d6176c53e0d41f4b8174ede9b80dab7989a49ba56e8a` |
| 英文 PDF SHA-256 | `4080b10a372a93ff35ee0a15649bfa7ec620358a0b6427f53ba0dae89630ef3a` |
| 对应 TeX SHA-256 | `b87a3eec6ca94839cd4d0697c567708cdbd3133e681c6973a450fd6df13a4940` |

本工程为独立的本地补充。英文论文仍为研究预印本。本包不含论文原件、上游工具链或缓存。形式化结论限于经检查的数学命题和指定定义，无法判定文献优先权。对于用替代路线证明的结果，不能由此推断原文每个中间论证或配套程序都正确。
