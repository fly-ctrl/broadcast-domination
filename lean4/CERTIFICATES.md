# 证明路线和计算证书

这里只讨论到数学结论的证据。生成程序的输出与论文现有程序的历史运行结果均不作为前提。数据表、切分点、价格、候选乘子和有限反例都写入可独立编译的 Lean 源文件。内核必须同时接受表的性质以及表与原问题之间的逻辑桥梁。

## 为什么相同结论可以有不同的证明

**长程公式与分类。** 见 [LongGrid](Broadcast/LongGrid.lean)、[LongPlane](Broadcast/LongPlane.lean)。保留有限观测窗及周边供应区，给每个塔的重叠和每个空隙的收费做有限计数。`Long.Params.sharp` 留下非负损失，故能同时用于下界和取等分析。网格奇偶误差由两色计数处理。平面下界固定窗口，缩放、离散化、证明网格误差界，再令网格变细，最后才让窗口长大。平面取等时用周期复制、定量损失逼近和局部有限性提取真实邻居。没有假定实周期能精确落在整数网格，也没有由浮点近似推出取等。

**常数信号。** 见 [FirstPeriod](Broadcast/FirstPeriod.lean)、[Moments](Broadcast/Moments.lean)、[ExactD](Broadcast/ExactD.lean)。先以有限取值、模素数的膨胀恒等式、有限差分与条带延拓给出周期，随后在有限环面证明傅里叶反演。核的非平凡单位根零点由 `Spectrum.zero_set` 刻画，轴与对角方向另证，尤其处理分母可能为零的情形。最后才推出共同的 $2t$ 轴周期及四方向线计数。没有把论文引用的外部周期性定理设为 Lean 公理。

**逆强度。** [StripDifference](Broadcast/StripDifference.lean) 和 [BoxDifference](Broadcast/BoxDifference.lean) 改在空间坐标上取两次步长 $L$ 的差分。第一次留下条带，第二次留下半开方箱。配对等周期偏移得到质量差分，扣除密度乘总质量后，每个剩余类上的误差是仿射函数。两块可恢复所有强度。`Grid.Inverse.inverse_strength` 的标准图案实现包括分壳、数组行更新、恢复、倍增和二分。覆盖测试由定理证明准确。`optimalPattern_correct` 使用正向分壳求值找一个斜率，无需把标准密度的精确公式交给外部脚本计算。

**从下确界到可实现性。** [ZeroExcess](Broadcast/ZeroExcess.lean) 用偏离精确值的整数正余量与布尔配置空间的紧性得到处处精确的配置。该步骤排除了下确界只可逼近引起的逻辑缺口。原始计数等号再由周期、整除和显式构造闭合。截顶等号则在 $t>r$ 时由壳上延伸及相邻伙伴约束排除，$t=r$ 用原始计数。

## 强度 3、4 的有限检查

| 任务 | 主要入口 | 如何排除漏验 |
|---|---|---|
| $(3,3),(3,4)$ 局部不等式 | [Branches](Broadcast/Branches.lean)、[Stamped](Broadcast/Stamped.lean)、[Stamp33](Broadcast/Stamp33.lean)、[Stamp34](Broadcast/Stamp34.lean) | 明确状态表示哪些完整布尔排列。分支须覆盖该状态，提前结束也须给出排除或已证界。抵达根结论才可使用 |
| 从局部到任意塔集 | [Bridge](Broadcast/Bridge.lean)、[Dual](Broadcast/Dual.lean)、[Exact33](Broadcast/Exact33.lean)、[Exact34](Broadcast/Exact34.lean) | 检查实际接收额、塔与接收点相对位置、收费方向及平移守恒。对周期铺砌求和，带边界的有限窗再推广到无穷上密度 |
| $(4,3),(4,4)$ | [Review4](Broadcast/Review4.lean)、[Sites4](Broadcast/Sites4.lean)、[Settle4](Broadcast/Settle4.lean)、[Exact4](Broadcast/Exact4.lean) | 打包的位运算与接收点条件对齐。`Batch43_*` 和 `Batch44_*` 验证分批不等式，再组合成完整约束 |
| 极值分类与稳定性 | [Gallery33](Broadcast/Gallery33.lean)、[Stability](Broadcast/Stability.lean)、[FreeClass](Broadcast/FreeClass.lean)、[Count33](Broadcast/Count33.lean) | 紧性候选经过交叠相容、邻接或几何传播，检查反方向覆盖和密度。另以两个有限行的读取区分 68 个实际模型，以半径 4 区分含原点的 12 个模型 |
| 一般矩形 | [RectUpper](Broadcast/RectUpper.lean)、[RectLower](Broadcast/RectLower.lean) | 上界证书在每个尺寸剩余类中给出参数，证明延伸 17 行或列保持规则与计数。下界从收费、反射和边角表推出一般框架，再按真实塔位置求和。边界不是环面 |

分批证明使用 `decide +kernel` 等内核归约方法。有限树本身不蕴含无穷结论。`Grid.exact_B` 另导入强度 1、2 及所有长程强度的解析论证。使用任意二元序列时也先逐点证明覆盖，再独立讨论其双周期性。

## 精确方格的另一条最小性证明

设 $S$ 是 $16\times16$ 棋盘上的任一可行塔集。`Board.witness` 由内核核验 53 塔的不同性和每个点的需求，给出上界。要得到相反方向，以下步骤构成一条独立于一般矩形下界的证明。

1. [QuarterBoard](Broadcast/QuarterBoard.lean) 取一个 $8\times8$ 接收区域，编码附近 $9\times9$ 内塔及再向外的两排有效供应。`from_board` 从原始有限覆盖推出局部可行性。四次旋转恢复原板。
2. 每一角有费用、支出和收入。价格是 [PortData](Broadcast/PortData.lean) 中的确定整数数据。它们可以由非可信程序猜测，验收只要求证明实际使用的不等式。编码为自然数，位段的加减、顺序、读数和边界在 `Lane`、`LaneSet` 等模块中分别证明。
3. [QuarterSound](Broadcast/QuarterSound.lean) 的 `dfs_sound` 对假设存在的违反者归纳。删去一个选择、裁剪开支、更新剩余需求、决定缺口的供应塔时，都要保留对违反者的完备性。经过分支的某个选择必须仍能容纳这个违反者，否则给出数学矛盾。`local_bill` 从根测试成功推出
   $$7905+\mathrm{charged}\ \le\ 32\,\mathrm{cost}+\mathrm{earned}.$$
4. [QuarterPath](Broadcast/QuarterPath.lean) 定义二叉分支路径。叶节点需要单独处理最少外塔数 $j$。[QuarterRefine](Broadcast/QuarterRefine.lean) 的 `byCount` 在第 $i$ 组里采用 $\max(i,j)$。[Settlement](Broadcast/Settlement.lean) 证明实际接入的那组必有 $j\le i$，故实际不等式不变。前 49 块已通过更苛刻的 `Claim`，定理 `promote` 直接推出 `Counted`。其余 31 块直接证明 `Counted`。每片由内核归约，合并时验证父节点的条件及两个子节点。80 个 `SquareBlock000` 到 `SquareBlock079` 的定理经 [QuarterChecked](Broadcast/QuarterChecked.lean) 合并。`Counted 0 0` 定义展开即 `dfsAt 82 0 board allKeys = true`。搜索深度 82 是此布尔程序的一部分，正确性证明没有假设外部搜索恰好足够深。
5. [QuarterJoin](Broadcast/QuarterJoin.lean) 检查同一物理接口的支出恰等于下一角的收入。[QuarterCost](Broadcast/QuarterCost.lean) 对所有可能的塔位证明，四个方向的费用总计为 $19|S|$。于是
   $$31620=4\cdot7905\le32\cdot19|S|=608|S|.$$
   若 $|S|\le52$，右侧至多为 31616。`required16` 单独看仍有根测试的前提。[ExactC](Broadcast/ExactC.lean) 用 `checked16` 消去此前提并调用最小值实现定理。因此应检查最终的 `Board.square_minimum` 和 `Paper.C`。

原论文中另一套整板程序的节点数、剪枝策略与运行日志均不参与这条推导。新证明的判据可独立于原始搜索程序复验。

## 实数连续族与无限整数族

* **E 的必要性。** 对满秩实格子平移，先用半开基本域和体积换元得到密度。在旋转坐标取最短向量，化约格基。见 [Covolume](Broadcast/Covolume.lean)、[Reduction](Broadcast/Reduction.lean)。重叠面积与测试点给出投影限制，分支优化行列式并追踪等号。落在同一参数值的两个不同最优轨道由分离不等式区分。
* **E、F、G、H、I 的若干充分性证明。** [DualCone](Broadcast/DualCone.lean)、[Charts](Broadcast/Charts.lean)、[Realize](Broadcast/Realize.lean) 对实数参数及接收坐标使用齐次线性不等式。一座塔的贡献是四个线性式最小值的正部。分支覆盖所有可能的最小方向，每座塔只能使用一次。每个叶给出正分母和非负整数乘子，检查分量恒等式、非负性及每项权重上界，继而证明整个闭区域上的不等式。候选乘子来自局部程序，归约验证在 Lean 中。退化边界也在量词中，非有限采样外推。
* **G、I 的必要性。** [Projections](Broadcast/Projections.lean) 对整数基和探测点直接证明哪些塔可能供给，包括大参数情形。所用条件与原文的分箱、逐点程序不同。再由 [CloseG](Broadcast/CloseG.lean)、[SmallI](Broadcast/SmallI.lean)、[TallI](Broadcast/TallI.lean) 等处理规范基、严格损失、短参数例外和互素投影。最后回到任意原格子的平移、行列式及对称类。
* **H 和 I 的余数结论。** 先证明只能取决于有限模数，再用内核核验完整剩余类。还证明了充分起点以及在适用的对角线范围内更小的起点。没有从一批有限强度数值猜测无限尾部。

进一步复验见 [VERIFY.md](VERIFY.md)，证明过程中出现的问题见 [REVIEW.md](REVIEW.md)。


## §32 原坐标的交叉核对

[Hermite](Broadcast/Hermite.lean) 用 Bézout 恒等式计算规范基，证明集合相等和参数唯一。[HermiteQuotient](Broadcast/HermiteQuotient.lean) 对每个点 $(x,y)$ 取
$$
  j=\lfloor y/g\rfloor,\qquad ((x-bj)\bmod a,\ y\bmod g).
$$
两点代表相同恰好说明其差属于格子。覆盖检验按每个实际偏移逐项收费，不能在求和前删掉商类重复的点。`collisions` 检查一个极端情形。单位格子中所有偏移只剩一个商类，强度二的信号为 6，需求 6 通过而 7 失败。第 $j>0$ 行的最短长度为 $jg+\min(r_0,a-r_0)$，其中 $r_0=jb\bmod a$。第零行的非零最短长度是 $a$，故只需检查 $jg<a$ 的正行。

[HermiteRange](Broadcast/HermiteRange.lean) 由截顶计数推出 $ag\le\lfloor M_{t,r}/r\rfloor$。[HermiteOpt](Broadcast/HermiteOpt.lean) 可从 1 起枚举。首次两例的所有获胜规范形见 [HermiteCases](Broadcast/HermiteCases.lean)。$t=r=3$ 有四个，都是标准的。$t=r=4$ 有六个，其中四个标准。保留方向，不计平移。`winning` 还处理任意满秩格子的平移。

另两例采取等价的局部排除。给出一个达到待验指标的格子后，只需对严格更大指标逐个排除。[HermiteFailures](Broadcast/HermiteFailures.lean) 先在 Lean 内生成可能打破任一候选最优值的所有规范基，再要求每个基对应一个位于代表集内的接收不足点。长度不符、位置越界、欠额不成立都会被拒。程序建议的点没有逻辑特权。整个有限表经 `decide +kernel` 验证。

| $t=r$ | 指标上界 | 单格子达到者 $(a,b,g)$ | 标准达到者 | 实际排除的规范基 |
|---|---:|---|---|---:|
| 8 | 43 | $(20,6,2)$ | $(39,16,1)$ | 222 |
| 9 | 54 | $(49,18,1)$ | $(49,18,1)$ | 437 |

[HermiteSize](Broadcast/HermiteSize.lean) 证明列表中无重复，且待验格子与排除点数量相符。`confirm_band` 从可行性和排除推出下确界。四个例子的计算没有调用大参数优化通式。依赖图中可直接查询 `Grid.Hermite.confirm`、`exampleEight`、`exampleNine`。这项计算不把标准或单格子的最优结论外推到所有塔集。

