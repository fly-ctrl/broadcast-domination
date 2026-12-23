# 从源码复验

[English verification guide](VERIFY.en.md) · [审计报告](AUDIT.md)

以下命令在解压后的项目根目录运行。使用 UTF-8 的 POSIX 终端、Lean 4.33.1 及其 Lake、Git 和 Python 3.9 以上的标准库。源码包不含工具链、编译缓存或上游包。准备固定依赖时可能需要联网，已有相同依赖时可离线执行。数学证明不读取外部数据文件，不需要重跑原论文的软件。

## 1. 验证文件并做最短复验

在压缩包所在目录核对旁附的校验文件，再在解压后的项目内核对逐项清单。macOS 可用以下命令，在有 `sha256sum` 的环境中用 `sha256sum -c` 即可。

```sh
shasum -a 256 -c broadcast-domination-lean-v1.0.0.zip.sha256
unzip broadcast-domination-lean-v1.0.0.zip
cd lean4
shasum -a 256 -c SHA256SUMS
python3 -B check_evidence.py
lean --version
lake --version
```

`lean-toolchain` 指定 `leanprover/lean4:v4.33.1`。也可以直接将对应发行版的 `bin` 目录放在 `PATH` 前面。先清除指向其他工程的搜索路径。在首次运行前不要将其他工程的 `Broadcast` 编译结果放入本工程。

```sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p .verification/quick/Broadcast
lean -o .verification/quick/Broadcast/Square.olean Broadcast/Square.lean
LEAN_PATH=.verification/quick lean scripts/Quick.lean
LEAN_PATH=.verification/quick lean scripts/Mutation.lean
```

这个短命令只用 Lean 发行版。输出应包含 `Board.witness`、`histogram`、`violates`。可见 53 个塔、四项计数 141、95、16、4 以及信号总量 907。它只检查构造、直方图和对旧式的反例。精确下界请检查 `Board.square_minimum`。

最后一行执行[反向核验](scripts/Mutation.lean)。把首塔从 $(1,0)$ 移至 $(2,0)$ 时基数和互异性保持，但原点只收到 2。若改到 $(6,0)$ 则与第二座塔重合。两种修改都被证明不满足 `Valid`，只有这个否定命题才应通过。该命令属于用例检查，不参与数学库的任何证明。

## 2. 固定依赖

`lakefile.toml` 指定 Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`，`lake-manifest.json` 锁定完整依赖。保留清单，避免更新至其他版本。可先用以下方式取得本工程所需的 Mathlib 模块及其传递依赖的缓存。

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -B verify.py cache-inputs
lake exe cache get $(python3 -B verify.py cache-inputs)
```

最后一行使用 Mathlib 自带的缓存工具。若已经准备了同版本、同平台的依赖和编译结果，可跳过缓存下载。`evidence/pins.json` 给出本次使用的九个依赖提交。对完全独立的第三方复验，建议从固定提交自行准备上游，并检查依赖来源和校验值。上游缓存同样属于需要信任的环境输入。

## 3. 分段构建并验收

```sh
python3 -B verify.py plan
python3 -B verify.py build
python3 -B verify.py audit
```

1. `plan` 读取显式导入，检查文件可达性并列出顺序。`build` 调用 Lake，以两线程环境单独处理较大的证书块。所有分段都完成后再运行默认 `lake build`。长时间无终端新输出时请查看 `.verification/build-Broadcast.*.log`。计算型证书比普通定理耗时长，完整源码重建按小时计。资源记录见 [COST.md](COST.md)。
2. 若中断，在同一目录重复执行 `build`，Lake 会复用最新结果。也可从 `plan` 列出的目标恢复，例如 `python3 -B verify.py build --from-module Broadcast.SquareBlock049`。最后仍须完整执行 `audit`。利用已有缓存的恢复不能替代从空项目构建目录开始的检查。
3. `audit` 依次用 `lake env lean` 执行 [Audit.lean](Audit.lean)、[Inventory.lean](scripts/Inventory.lean)、[Statements.lean](Statements.lean)。程序检查每个列名定理的公理集合、所有库模块的声明与逻辑依赖、所列主结果对预期证书的实际使用。成功以 `AUDIT OK` 结束。`.verification/axioms.txt`、`inventory.txt`、`statements.txt` 分别是本次公理输出、环境检查和实际签名。
4. 对照 [THEOREMS.md](THEOREMS.md) 和英文原文读签名。特别检查 `Paper.A` 到 `Paper.I`、`Text` 下的重述、`Class3`、`Class4`、`Index.Orbit`、`Text.choices` 及 `Text.predicted`。仅看到绿色编译结果不能判定形式化陈述与英文完全一致。

如果只想检查一条链，可以先跑以下命令。`--only` 使用不带 `Broadcast.` 前缀的文件名并包含其传递依赖。只验一个目标时不要把它报告为全工程通过。

```sh
python3 -B verify.py build --only Exact33
python3 -B verify.py build --only ExactD
python3 -B verify.py build --only ResultC
```

`Exact33` 包括 $3/17$ 匹配下界，`ExactD` 包括任意塔集的自动周期性，`ResultC` 包括矩形和方格。全部九条需要总索引 `Broadcast.lean`。不建议在空缓存下直接以系统默认并发编译全部重型块。

## 4. 额外重放

已编译的单个模块可独立执行下列命令。这里的单个模块模式重放本模块新增声明，以它的原有导入为起点。

```sh
BROADCAST_MODULE=Broadcast.Results lake env lean scripts/Replay.lean
BROADCAST_MODULE=Broadcast.ResultC lake env lean scripts/Replay.lean
```

完整重放和含传递依赖的单目标重放分别使用以下命令，按需选择一种。

```sh
python3 -B verify.py replay
python3 -B verify.py replay --only Exact33
```

`python3 -B verify.py all` 串联完整构建、审计和全部模块重放。重放会再次归约长证书，耗时可能接近另一次重建。每个模块开独立进程，看到 `REPLAY OK` 代表相应选择范围完成。可用 `--from-module` 从某个模块续跑。该功能调用 Lean 自带的 `LeanChecker` 模块里的 `replayFromImports`。没有使用另一种内核实现，也不从空环境再检查所有上游包。本次实际完成的重放范围见 [AUDIT.md](AUDIT.md) 和 [逐模块记录](evidence/modules.csv)。

### 只复现本次 78 个目标

以下可选命令适用于已有受核实的完整编译结果及固定依赖的副本。只选此前缺失的 78 块，不重复重放导入项，顺序执行，每项新开一个 Lean 进程。该命令保留每项的输出和退出码，在发现已有同名日志目录时停止。这里不用 `--only`，该选项还包含依赖闭包。仅完成此段不能替代其余 473 项。

```sh
unset LEAN_PATH LEAN_SRC_PATH
LEAN_NUM_THREADS=1 lake env python3 -B - <<'PY'
import os
from pathlib import Path
import subprocess

out = Path(".verification/supplement")
out.mkdir(parents=True, exist_ok=False)
for k in [*range(1, 49), *range(50, 80)]:
    module = f"Broadcast.SquareBlock{k:03d}"
    env = dict(os.environ, BROADCAST_MODULE=module, LEAN_NUM_THREADS="1")
    proc = subprocess.run(["lean", "scripts/Replay.lean"], env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / (module + ".log")).write_bytes(proc.stdout)
    (out / (module + ".exit")).write_text(str(proc.returncode) + "\n")
    if proc.returncode or proc.stdout.splitlines() != [("REPLAY OK " + module).encode()]:
        raise SystemExit("Check failed for " + module)
    print(module, "OK", flush=True)
print("Supplement complete, 78 of 78")
PY
```

## 5. 可独立检查的证据

证据文件用于比较本地结果。`verify.py` 和数学库不读取这些既有检查输出作为验收依据。Python 只安排进程并核对清单、文本和返回值。若自行更改证明或模块，须审查新的声明范围，并用 `python3 -B scripts/audit.py` 重新生成 `Audit.lean`。原样复验时无需重新生成。全部命令都留在本地，不含发布操作。


### 核对已交付的验收记录

在项目根目录执行 `python3 -B check_evidence.py` 可以离线核对本包的清单、562 份固定输入、原始报告摘要、473 与 78 的拆分、逐项退出码和标记、资源记录以及 41 个入口的全部可达集合。该命令不调用 Lean。若已在自己的副本中成功运行完整的 `verify.py replay`，再执行 `python3 -B check_evidence.py --replay-dir .verification` 检查每份自行生成的重放日志。务必另保留上一条命令的真实退出状态，成功行不能还原进程状态。

另有两个可选参数，`--baseline` 接受前次本地 Lean ZIP，`--compiled` 接受原隔离构建的 `.lake/build/lib/lean` 目录。二者用于原工件直接比对，普通复验无需提供。跨平台以原始源码、实际签名和检查结果为准。遇到导入缺失、版本或摘要不符时先排查环境。超时、内存不足等单列为资源问题。若环境相符且内核拒绝指定声明，保留原始输出并核查证明。缺少成功行或异常退出时不得计作通过。
