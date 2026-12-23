# 论文陈述与 Lean 证明逐项对照

依据为 *Broadcast Domination on the Square Grid and in the Plane. Exact densities, constant signal and optimal lattices* 的 v2.0.0 英文预印本，55 页。这里的编号按该版 §1 及正文节号。所有 Lean 名字都在 `Broadcast` 下。论文中的 $D=2t-r$ 与格子计算中的 $C=4t-r$ 是不同的量。个别模块在自己的命名空间内另外使用字母 D。

## 九个主定理

| §1 | 主验收入口 | 数学范围与结论 | 关键依赖和复核点 |
|---|---|---|---|
| A | [Paper.A](Broadcast/Results.lean) | 整数 $t\ge r\ge2$、实数 $t\ge r>0$ 的上界，$D\ge80r$ 的两域精确值。周期最优集分类在网格另需 $r\ge4$ | [LongGrid](Broadcast/LongGrid.lean)、[LongPlane](Broadcast/LongPlane.lean) 没有周期前提。[GridClassA](Broadcast/GridClassA.lean)、[PlaneClassA](Broadcast/PlaneClassA.lean) 是双向分类 |
| B | [Paper.B](Broadcast/Results.lean) | $t=1$ 两需求均不可行。对所有整数 $t\ge2$，需求 3、4 的数值、全部双周期极小者、两种自由序列族，以及 $(3,3)$ 任意覆盖的稳定性 | [exact_B](Broadcast/ExactB.lean)、[ClassTwo](Broadcast/ClassTwo.lean)、[ClassLong](Broadcast/ClassLong.lean)、[Stability](Broadcast/Stability.lean)、[FreeClass](Broadcast/FreeClass.lean) |
| C | [Paper.C](Broadcast/ResultC.lean) | 矩形 $m,n\ge8$ 的下界，$m,n\ge16$ 的上下界与严格反例，$\gamma_{3,3}(G_{16,16})=53$，旧式给 60 | [RealBounds](Broadcast/RealBounds.lean) 对实数商做整数取整。[Square](Broadcast/Square.lean) 与 [ExactC](Broadcast/ExactC.lean) 分别承担构造与精确最小值 |
| D | [Paper.D](Broadcast/Results.lean) | $t\ge3$，任意 $T\subseteq\mathbb Z^2$ 的原始信号常数性当且仅当两轴 $2t$ 周期且四方向的线计数相等 | [ExactD](Broadcast/ExactD.lean) 的 `exact_D_common`，输入不要求已知周期。`Spectrum.zero_set` 只是在导出双向命题前的一个环节 |
| E | [Paper.E](Broadcast/Results.lean) | 一切实数 $0<r\le t$ 及平移满秩平面格子。全局最优单格子值、两族取等、交点两个不同轨道、$(1,1)$ 的 $128/81$ | [ExactE](Broadcast/ExactE.lean)、[Single](Broadcast/Single.lean)、[Switch](Broadcast/Switch.lean)。范围限于单格子 |
| F | [Paper.F](Broadcast/Results.lean) | 所有整数 $t\ge4$ 的对角双陪集，含 $t=6$ 特例、平面任意接收点、两域密度、指定奇偶段的严格改进及 $16\mid t$ 的非格子和基准值 | [DiagonalPair](Broadcast/DiagonalPair.lean)、[ExactF](Broadcast/ExactF.lean)。证明行列式非零及陪集不交。没有加入无限制最优性判断 |
| G | [Paper.G](Broadcast/Results.lean) | 整数 $t\ge3,\,2\le r\le t$ 的任意平移满秩整数格。最优密度、达到性和全体取等者 | [ExactG](Broadcast/ExactG.lean)、[Winners](Broadcast/Winners.lean)、[GridOrbit](Broadcast/GridOrbit.lean)。另含 $t\ge64$ 的近极值分类 `separation_G` |
| H | [Paper.H](Broadcast/Results.lean) | 同 G 参数，$H_3>\max(H_1,H_2)$ 且 $(t,r)\ne(6,6)$ 时，双陪集取得 $2/H_3$ 并严格优于每个覆盖单格子。固定差 23/32 类，对角线从 7 起 | [ExactH](Broadcast/ExactH.lean)、[Double](Broadcast/Double.lean)、[Residues](Broadcast/Residues.lean)。固定差 $f\ge0$ 给出充分起点 $100(f+1)$，不要求反命题 |
| I | [Paper.I](Broadcast/Results.lean) | 同 G 参数，标准图案精确公式、两处例外、任意并列选择以及最优正模数和实际斜率 | [ExactI](Broadcast/ExactI.lean)、[Scores](Broadcast/Scores.lean)、[Slope](Broadcast/Slope.lean)。另有 [ClassesI](Broadcast/ClassesI.lean) 和 [SplitClasses](Broadcast/SplitClasses.lean) 的剩余类判据 |

## 数学对象与参数边界

* [Grid](Broadcast/Grid.lean) 以整数点对为位置，`dist` 取两坐标差的绝对值之和。自然数减法 `t - dist` 恰为正部。网格强度和需求为自然数，论文每项给出本身的下限。`feasible_iff` 把存在覆盖精确刻画为 $r\le M(t)$。不可行时不把实数下确界的默认值解释成密度。
* [Plane](Broadcast/Plane.lean) 以实数点对为位置，信号用实数最大值。`Local` 要求每个有界半开正方窗内只有有限多个塔。`Plane.delta` 在局部有限塔集上取扩展非负实数下确界，可处理无穷上密度。[Ambient](Broadcast/Ambient.lean) 也证明了对无穷计数赋 $+\infty$ 时排除非局部有限集不影响问题。
* 两个 `Covers` 都逐点量化，允许接收点自身设塔。见证是一组有限的不同供应塔。正信号有界支撑，[Signals](Broadcast/Signals.lean) 给出了与全体塔的可求和无穷和条件 `covers_iff_tsum` 的等价证明。网格的 `rawSignal` 与这个总和相等。
* 网格取自然数 $n\to\infty$，平面取实数 $n\to\infty$，窗口均为 $[-n,n)^2$，以 $4n^2$ 归一化后取上极限。`Grid.periodic_reduction` 和 `Plane.periodic_reduction` 给出周期逼近。`Grid.DoublyPeriodic.limit` 与 `Plane.periodic_limit` 证明周期集合的普通极限。原始集合无须具有普通密度。`Grid.hierarchy` 对可行需求给出 $\delta\le\delta_{\rm lat}\le\delta_{\rm std}$。
* 两个 `DoublyPeriodic` 都要求有两条行列式非零的平移。`Single` 可平移，标准集合严格为 $x-ay\equiv0\pmod l$，$l>0$，并非多余数类的并。旋转坐标 $(u,v)=(x+y,x-y)$ 的反变换带 $1/2$，`dist_uv` 证明曼哈顿距离化为最大范数。`xy_det`、`lattice_density`、`coset_density` 把密度统一回原面积，`twist` 的像满足同奇偶条件。

## A 与 B 的强度和取等范围

A 的两个分母分别为 $D^2+F(r)$ 和 $D^2+r^2/4$，分子均为 2。令 $m=\lfloor r/2\rfloor$，$F=m^2$ 或 $m^2-1$，按 $m,r$ 是否同奇偶选取。`Paper.A` 直接写有符号的长程判据，内部自然数判据在正需求下与它等价。长程网格等号分类要求 $r\ge4$，得到平移和方形对称下的两向量 $(D,b),(-a,D)$ 在原格上的逆像，$a,b$ 同 $D$ 奇偶，$a+b\le r,\ ab=F$。平面没有整数性要求且 $a=b=r/2$。这里分类的对象限于双周期最优集合。

| B 的参数 | 无限网格最优密度 | 周期极小者的定义或分类 |
|---|---|---|
| $(2,3)$ | $1/2$ | `classify23`，四个相位的条带及其转置 |
| $(2,4)$ | $2/3$ | `classify24`，两个方向、三个相位 |
| $(3,3)$ | $3/17$ | `classify33`，$x-4y\bmod17\in\{0,3,10\}$ 的平移和方形对称像 |
| $(3,4)$ | $2/9$ | `classify34`，固定六周期图案及自由配对层族 |
| $(4,3)$ | $1/13$ | `classify43`，$(3,2),(-2,3)$ 的格子及其像 |
| $(4,4)$ | $1/10$ | `classify44`，$(3,1),(-1,3)$ 的格子及其像，另有链族 |
| $t\ge5,r=3$ | $1/(2t^2-6t+5)$ | `classify_three_long`，$(t-1,t-2)$ 及其四分之一转，含交换和任意平移 |
| $t\ge5,r=4$ | $1/(2(t-2)^2+2)$ | `classify_four_long`，相应向量为 $(t-1,t-3)$ |

`Paper.B` 的两条通式均从 $t=4$ 起。`chain` 和 `pairs` 的参数是整个 $\mathbb Z$ 上的布尔串。配对层相位可选任意初值，满足递推，并证明存在性。每条串都覆盖且有目标密度，双周期性与串周期性等价。[Count33](Broadcast/Count33.lean) 证明 $(3,3)$ 的极小周期集合总计 68 个，含原点的有 12 个且半径 4 的星形各异。对任意实际覆盖 $T$ 和每个 $s\ge0$，`stability33` 给出局部不匹配中心的上密度界 $|B_{s+28}|\cdot29952(17d/3-1)$，$d$ 为 $T$ 的上密度。它容许零密度的例外。

## C 与 D 的语义桥梁

[FiniteGrid](Broadcast/FiniteGrid.lean) 在 `Fin m × Fin n` 上不重复的塔表与零起点整数矩形的塔集间双向转换，保留基数和信号。`realized` 保证最小值取到。`lower_ceil` 与 `upper_floor` 分别使用 $\lceil(30mn+27m+27n+24)/170\rceil$ 及 $\lfloor(3mn+6m+6n)/17\rfloor-2$。`Board.old` 专指文献中的比较式。`Board.histogram` 覆盖全部 256 个接收点，信号 $3,4,5,6$ 的个数为 $141,95,16,4$。从一个有效图案只能得到上界，下界另依赖四角拼接。详见[证书说明](CERTIFICATES.md)。

D 中 `AxisPeriods` 是两条长度 $2t$ 的轴平移，未要求为最小周期。`FourLines` 对任意起点和四个方向 $(1,0),(0,1),(1,-1),(1,1)$ 各求连续 $2t$ 项的塔数，要求同一个计数。这些恰为 $y,x,x+y,x-y$ 的模 $2t$ 直线。`Paper.D` 左侧直接写全体塔的原始信号之和，任意塔集含空集均在量词中。


## E 至 I 的分母、坐标和例外

**E 的两种格子。** 在旋转坐标中，第一基为 $(D,r/2),(-r/2,D)$，第二基为 $(5,2)C/16,(-3,6)C/16$。参见 [Rigid](Broadcast/Rigid.lean)。原坐标单格子密度为
$$
  \delta'_{\rm lat}(t,r)=2/\max\{D^2+r^2/4,\ 9C^2/64\}.
$$
`classify_E` 的两个非严格比值条件在 $r/t=(92-16\sqrt2)/71$ 同时成立。`distinct_E` 排除两个轨道重合。`Plane.Orbit.original` 把旋转坐标中的方形对称换回原坐标。`Single.local_finite` 自动给出局部有限性。

**F 的独立见证。** 取 $k=\lfloor t/2\rfloor,\ e=t\bmod2,\ d=\lfloor(k+4-4e)/8\rfloor$，仅 $t=6$ 改为 1。所得密度是 $2/((5k-4d)(k+d+e))$。`Grid.Diagonal.P,Q,W` 是原坐标中的两条基和位移。`Paper.F` 给出的正是同一个整数点集及其嵌入，证明适用于任意实接收点，包含非极限小参数。比较对象为 A 的网格构造，奇数 $t\ge5$ 与偶数 $t\ge10$ 严格改进。$16\mid t$ 对应的是 E 的单格子基准。

**G、H 的整数算术。** [Indices](Broadcast/Indices.lean) 计算 $C=2M+e$，$e\in\{0,1\}$，$N=M+2e$，$d=\lfloor(3N+8)/16\rfloor$，$J=\lfloor(3M+e+4)/8\rfloor$。$d,e$ 在 F 中有各自的定义。三个整数为
$$
 H_1=D^2+F(r),\qquad
 H_2=6Nd-16d^2-2e(M+1),\qquad
 H_3=J(3M+e-4J).
$$
G 的答案为 $2/\max(H_1,H_2)$。`Grid.Index.Orbit` 含任意平移和方形对称。`Normal` 仅描述规范基 $(p,q),(-z,w)$ 及其奇偶约束，`Maximal` 描述具体的取等族。需求 2 要求 $p=w=D,\ qz=0$。需求至少 3 的第一族取 $p=w=D,\ qz=F(r)$ 及合法宽度，第二族取
$$
(p,q,z,w)=(M+e-2j,\ M+e-4j,\ 2j-e,\ 4j-e)
$$
且 $|3N-16j|\le8$，包括舍入并列。只保留相应分母为最大的族。`Extra` 还包含对角强度 3、4、5、15、16 的六个额外元组。`separation_G` 使用旋转坐标行列式 $2|\det(u,v)|>D^2$，且该值不低于最大值减 $t/16$。它给出的是族约束，未把近最优说成取等。

H 的 `Beats` 提供两个无交的完整陪集、广播条件、精确密度、与单格子下确界的严格关系及对每个单格子覆盖的比较。`Index.Class` 等价于 $C$ 为奇数或 $3C\bmod32\in\{10,12,14,16,18,20,22\}$。另外，`score_win` 对 $C>20$ 刻画 $H_3>H_2$。这只比较分母。`comparison_range` 证明比例极限超过 E 的切换点时的主项比较，并保留余数测试。

**I 的自由舍入与两处特殊值。** `Nearest A b m x` 意指 $\gcd(x,m)=1$ 且在所有这样的整数中最小化 $|A-bx|$。分母 $b>0$，与论文在实数轴上的最近选择等价。取 $m=\lfloor r/2\rfloor$，$x$ 对应 $(A,b,m)=(D-m,2,m)$。第一项为 $D^2+m^2-(D-m-2x)^2$，当 $r=12,\ 6\mid t$ 改用 $D^2+24$。若 $C$ 奇，则另外两项为 $H_2,0$，`Paper.I` 对无关的 $j,i$ 不加条件。若 $C$ 偶，则 $j$ 对应 $(3M,16,M)$，$i$ 对应 $(3M+5,16,1)$，模数 1 的互素条件恒成立。两项为
$$
  6Mj-16j^2,\qquad (M+1-2i)(4i-2)+(M+1-4i)2i.
$$
将 2 除以三者最大值，唯独 $(8,8)$ 单列为 $1/39$。`Grid.Index.optimalPattern_correct` 对所有参数证明实际输出 $(l,h)$ 满足 $l>0,\ 0\le h<l$、覆盖、密度取到及最大模数性质，不承担枚举所有最佳斜率的任务。`slope_eight`、`slope_nine` 用内核归约分别验证 $(39,16)$ 和 $(49,18)$。不需要执行原 `standard.py`。

## 正文其余主要结论

| 正文 | Lean 入口或文件 | 已核对的结论 |
|---|---|---|
| §§2–4 | [Partition](Broadcast/Partition.lean)、[PlaneLimit](Broadcast/PlaneLimit.lean)、[Scaling](Broadcast/Scaling.lean) | 非对称矩形孔铺砌、半开块唯一、闭块内部不交、零宽情形，面积界、小需求极限、平面严格反例与任意正尺度缩放 |
| §4 | [Comparison](Broadcast/Comparison.lean)、[Comparisons](Broadcast/Comparisons.lean)、[DemandOne](Broadcast/DemandOne.lean) | 七条上界，固定 $r\ge2$ 的最终严格比较，七个需求全指定范围的严格比较，需求 1 与 3 的等式边界，含 $(3,3)$ 严格反例 |
| §§5–7 | `Long.Params.sharp`、`Grid.long_window`、`Plane.long_window` | 有限窗的量化损失和两域下界，至取等分类的桥梁 |
| §15 | [PeriodBoard](Broadcast/PeriodBoard.lean)、[Perimeter](Broadcast/Perimeter.lean) | 任意尺寸 $17\gamma\ge3mn$。$17\mid n,\ n\ge137$ 的简单反例，独立于复杂边角表 |
| §16 | [StandardLong](Broadcast/StandardLong.lean)、[StandardSmall](Broadcast/StandardSmall.lean) | 长程 $r\ge4$ 的标准最优投影判据，需求 3、4 分别恰在 $t\ge4$ 与偶数 $t\ge4$ 可达无限制最优 |
| §§16–18 | [BoxDifference](Broadcast/BoxDifference.lean)、[InverseStrength](Broadcast/InverseStrength.lean)、[PeriodicAlgorithm](Broadcast/PeriodicAlgorithm.lean) | 通用两块仿射恢复、任意非空周期图案的最小强度、标准图案的分壳建表及已证最小值搜索。零点分类另见 `Spectrum.zero_set` |
| §19 | [RawCriterion](Broadcast/RawCriterion.lean)、[FixedPattern](Broadcast/FixedPattern.lean)、[StrictCap](Broadcast/StrictCap.lean) | 常数信号的整除充要条件覆盖 $t\ge3,1\le r\le M(t)$。标准图案判据 $\gcd(l,h(h-1)(h+1))=1$，强度 2 反例。$t\ge r\ge3$ 上截顶计数严格 |
| §§20、24、25、29、31 | `Plane.box_G`、`Plane.box_I`、[DiagonalPair](Broadcast/DiagonalPair.lean)、[Double](Broadcast/Double.lean) | 连续参数族覆盖，经确切的参数代换得到纸面构造 |
| §§28–31 | [Leading](Broadcast/Leading.lean)、[ClassesI](Broadcast/ClassesI.lean)、[SplitClasses](Broadcast/SplitClasses.lean) | 若 $3\mid f$ 则 56 类，否则 52 类排除标准图案。固定差从 $100(f+1)$ 起，对角线从 17 起。其余可达单格子最优。对角幸存类为 $4,14,18,24,40,46,50,60\bmod64$ |

`Statements.lean` 会从实际环境打印关键定义和定理签名，便于逐字核对。编号对应的是数学陈述。文中的历史归属、旧程序的运行时间和旧搜索树的具体节点数不由这些命题判定。


## 从原始定义再读一次

[Original](Broadcast/Original.lean) 只引入 Mathlib。在 `Broadcast.Text` 里，塔集直接给出求和指标，每个接收点用实数曼哈顿距离。对方格与平面，半开方窗的分子都是集合的基数。平面另以所有有界闭方窗内有限为约束。`Text.boardCosts` 强制塔与接收点都在矩形内。`IsLeast S d` 要求 $d\in S$ 并且 $d\le x$ 对一切 $x\in S$ 成立，因而不会把空集的下确界当作可行最优值。

[OriginalModels](Broadcast/OriginalModels.lean) 证明信号可求和、两个模型中覆盖与上密度的等价性，以及有限板上约束的等价性。下列接口按这些定义重述数值结论或见证。它们共享上面的数学证明。双周期分类、稳定性、剩余类等结论仍须读 `Paper` 及其引理。

| 对应 | 第二入口 | 重点核对 |
|---|---|---|
| A、B | [Text.A_grid、A_plane、B](Broadcast/OriginalValues.lean) | 有符号算术的 $F$，两模型上界确实可达。长程和小需求的精确值都是最小值 |
| C | [Text.C](Broadcast/OriginalC.lean) | 以集合基数给出板上最小成本。旧比较式直接写作 $\lfloor(m+2)(n+2)/5\rfloor-4$ |
| D | [Text.D](Broadcast/TorusLines.lean) | 左侧实常数。右侧直接计算模方格四类水平集与塔集的交的基数。`param_count` 给出一一对应，`four_iff` 处理各方向各自相等和所有方向共用同一个数的等价性 |
| E、G、H | [Text.E、G、H](Broadcast/OriginalLattices.lean) | 由两个独立向量的全部整数线性组合再平移。H 明确对所有单格子可行密度做严格比较 |
| F、I | [Text.F、I](Broadcast/OriginalStandard.lean) | F 用原整数集的实平面嵌入。I 用任意正整数模数、整数斜率、`IsCoprime` 和实轴上的最近距离，证明合法选择存在并处理全部并列 |
| §§4、12、15 | [Text.three_residues、grid_strict、plane_strict、rectangles](Broadcast/OriginalComparisons.lean) | 三个余数类的真实集合、严格不等式、扩展非负实数的右极限、所有矩形的取整比较 |

## 其余经过核对的命题

* [ReadBits](Broadcast/ReadBits.lean) 的两个 `optimal_limit` 由 §2 的上下极限夹逼，给出一切达到无限制下确界的覆盖的通常极限。平面在扩展非负实数中陈述。`Grid.free_sequences` 给出 §14 两个从全部 $\mathbb Z\to\mathrm{Bool}$ 到最优塔集的单射。配对层把初值选为零，`pairs_read` 对任意初值恢复全部位和相位剩余类。这里区分的是平面中不同的实际集合，未对平移或旋转取商。
* [SmallSignals](Broadcast/SmallSignals.lean) 检查 §§12、14 模 17、11、9 的逐相位原始信号和模 11 的严格反例。[OneMore](Broadcast/OneMore.lean) 在模 17 例中添加 $(1,0)$，证明仍有密度 $3/17$，每个非零平移都不再是周期，任意固定半径的不匹配中心集密度为零。
* [RawTwo](Broadcast/RawTwo.lean) 也分类强度二的所有恒定原始信号。可能值恰为 $0,2,3,4,6$，相应为空集、对角类、条带、对角类的补集、全体。[LineCounts](Broadcast/LineCounts.lean) 的 `HasCounts.relation` 给出 $6r=(2t^2+1)k$。[FiniteLines](Broadcast/FiniteLines.lean) 的 `Text.prescribed` 直接在 $2t$ 阶模方格上证明四族线计数 $k$ 可达当且仅当 $k\le2t$ 且 $\gcd(6,2t)\mid k$，$t\ge3$，包括两个端点。
* [SmallComparison](Broadcast/SmallComparison.lean) 的 `compare_standard` 和 `ten` 对 §24 的 $3\le t=r\le15$ 逐项比较。13 例中严格优于最佳标准密度的有 10 例，另三例为 $4,6,14$。[ListedCount](Broadcast/ListedCount.lean) 与 [SmallCensus](Broadcast/SmallCensus.lean) 按 §§26、28 的 $3\le r\le t<64,\ p\le t$，在满足规范基、覆盖、行列式达到最优的元组集合上得到基数 97。它统计参数与基的元组，保留同一格子的不同描述。
* [StandardCensus](Broadcast/StandardCensus.lean) 的 `mem_beyondFirst` 将公式检验化为存在真实可行标准图案且 $2l>S_1$。在 §31 的 $3\le r\le t<64$ 范围，这样的参数对共有 69 个。另证三项最大值确实只在 $(8,8)$ 需要最终的特殊值。
* [SearchTrace](Broadcast/SearchTrace.lean) 和 [InverseCost](Broadcast/InverseCost.lean) 给出 §16 的离散工作量。设模数 $d>0$，斜率任意，目标 $r\in\mathbb N$。两块表有 $2d^2$ 个表项。初始行填充、扫描列、壳上增量、逐项相加合计 $14d^2-16d+6$ 次。倍增及二分至多测试 $2\lceil\log_2(r+d)\rceil+2$ 个强度，每次按全扫 $d$ 个相位计。带计数的执行与原函数返回同一结果。此计量不涉及整数位长、数组内存策略、编译器或论文中 Python 程序的实际耗时。


## §32 原始坐标中的独立核对

`Broadcast.Grid.Hermite` 给出第二条可执行的检验路径。下表中所有断言都用原始整数格而不在旋转后的格上定义。代码中 $s$ 为 `true` 表示限制在标准类，`false` 表示所有单格子。

| 断言 | 范围及含义 |
|---|---|
| [encode_spec、canonical、standard](Broadcast/Hermite.lean) | 任意整数独立生成元的原点格子恰有一组三元组 $a,g>0,\ 0\le b<a$，生成元为 $(a,0),(b,g)$。$ag$ 为原行列式的绝对值，$g=1$ 等价于标准性 |
| [representative、cell_size](Broadcast/HermiteQuotient.lean) | 每点恰有一个商类代表，代表集大小为 $ag$ |
| [check_iff、test_generators](Broadcast/HermiteTest.lean) | 仅对商类代表作有限接收判断，当且仅当全格覆盖。传来的强度、需求可为任意自然数 |
| [row_zero、row_bound、spacing](Broadcast/HermiteSpacing.lean) | 水平行、正高度各行的最短非零向量长度，及检查全格最小间距的有限充要条件 |
| [catalogue_iff、one_entry](Broadcast/HermiteRange.lean) | $1\le r\le t$ 时编录恰好所有实际覆盖的规范格子，每个原点格子出现一次 |
| [represent、winning](Broadcast/HermiteOpt.lean) | 同一范围内，每个可行格子及其平移都有等密度的原点代表。筛出的恰是相应类的最优规范形，比较对象包含任意平移 |
| [confirm](Broadcast/HermiteValues.lean)、[exampleEight](Broadcast/HermiteEight.lean)、[exampleNine](Broadcast/HermiteNine.lean) | 独立核对 §1、§24 的四个参数。$(3,3)$、$(4,4)$、$(8,8)$、$(9,9)$ 的单格子和标准密度依次为 $(1/5,1/5)$、$(1/10,1/10)$、$(1/40,1/39)$、$(1/49,1/49)$ |

该路径的独立性限于候选生成、搜索、接收测试与最优性推导。仍使用相同的基本定义、通用上密度和截顶质量引理。其验收可从证明项追溯，无须相信旧程序的枚举统计。完整的 $3\le t\le63,\ 2\le r\le t$ 范围由 G、I 的全参数证明覆盖。这里的第二条计算路径只运行了表中四组参数。

