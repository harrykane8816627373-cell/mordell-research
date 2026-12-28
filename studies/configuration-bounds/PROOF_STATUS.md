# 当前证明状态与统一入口

蒋丰灿（Fengcan Jiang）研究项目，推导与代码包含 AI 协作。更新于 **2026-12-26**。

## Lean 形式化进度

当前 `formalization/` 共包含 **91 个模块**与 **364 条公理审计定理**（零 `sorry`，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）：

|范围|已由 Lean 核验|
|---|---|
|八、九点|**完整全局解析桥接、必要域归约与唯一正多边形轨道分类（`EightNineGlobal`）**：一般中心正多边形距离积与 Newton 幂和轨道唯一性；八点必要域 `D₈`（`d > 4/7, u < 81/49`）、`M₈ = 8²⁸/7²¹` 及质量 7 非零二三阶矩剩余系统为空（`eight_residual_system_empty`）；九点完整二阶 Hessian 算子范数界 `‖A‖ ≤ 4`（`nine_hessian_opNorm_le_four`）、质量 8 矩与四次恒等式、联合两点必要域 `D₉` 与 `M₉ = 9³⁶/8²⁸` 唯一轨道（保留 Ji–Xu–Yu 署名；仅 `D₈, D₉` 上的连续三变量核不等式为 `EightKernelData`/`NineKernelData` 显式前提）。|
|十点|五变量候选的唯一根、可达下界与等号轨道恢复；质量九极大构型的最小点距（> 2/5）、最大平方半径（< 81/50）及 **二阶 Schwarz 删 1/2 点锐必要域（`SecondOrderSchwarz`：精确整数见证下界、`u < 1.5403`、`q > 5.68`、`9(u+v)+2t < 664/25`）**；**径向双层内点人口 `= 2` 的完整核内证明（`TenRadial`：6×6 径向 Gram 核内正定认证 + 度 6 一维 Bernstein 分片下界排除 `m ∈ {0, 1, 3, 4, 5, 6..10}`）**；**八外点径向离散完整解析证明（`TenRadialDispersion`：`L¹ > 1/25`、最大偏差 `> 1/200`、`L² > 1/5000`、跨度 `> 1/100`）**；**八外点精确恢复两内点（`TenOuterRecovery`：`B > 77/5`、开方扰动界、`O(2)` 对称延拓及六外力 + 四全局矩 Vandermonde 等价性）**；四类外角余弦区间与八外点循环步的等价性及纯几何角度零和修正；**六类点对必要域桥接与 `(1, 16, 8, 8, 8, 4)` 精确点对计数（`TenDomainBridge`）**；**44×44 接触修正线性系统核内认证（`TenContactCert`：非奇异、2⁻¹¹² 解包络及全部 12 块修正 Gram + 2 块径向变分块正定）**；**全部 15 个局部接触盒（`0..14`）的精确区间 LDLᵀ 与 `G_t > 0` 核内认证（`TenLocalBoxes`）**；**无自由参数具体锐核组装（`TenSharpKernel.sharpKernel`）** 与升级后的无参端到端总装（`SharpMaster.ten_sharp_master`）。|
|十二点|23 坐标驻点的唯一根、候选对称性、可达下界与等号轨道恢复；质量十一极大构型的最小点距（> 1/3）、最大平方半径（< 121/72）、**二阶 Schwarz 删 1/2 点锐必要域（`SecondOrderSchwarz`：精确整数见证下界、`u < 81/50`、`q > 7.573`、`11(u+v)+2t < 3427/100`）** 及 6 签根盒桥接（`TwelveDomainBridge`）；**Ward 核全部 12 块 Gram 正定、精确 4×4 径向对偶解与由 Ward 能量推出精确内层 3 点（`TwelveWardCert`）**；**44×44 接触修正线性系统核内认证（`TwelveContactCert`：全部 12 块修正谐波 Gram 严格正定）**；**无自由参数具体锐核 `TwelveInnerBridge.sharpKernel` 核内端到端消去全部两个内层根盒（共 7,634 节点 + 接触盒 13 `n`）：`1.txt` 正夹角内层根盒 1（39 节点，`TwelveInnerBridge`）与 `0.txt` 负夹角内层根盒 0（全部 7,595 个 SWAR 节点 + 接触盒 13 `n` 的 20 片 Taylor/Hessian 区间包络及自动 `u ↔ v` 对称闭合，`TwelveInnerNegInit` / `Cover0..3` / `Local13Shift` / `Local13` / `Bridge`）**；12 块正定谐波 Gram 核与四个 Ward 修正块的具体锐核组装（`TwelveRootBox.isolated_sharp_of_kernel_bound`）与无自由参数端到端总装（`SharpMaster.twelve_sharp_master`，自动消去 `idx = 0, 1` 两座内层根盒）；**全部 14 个局部接触盒（`a..n`）的精确区间 LDLᵀ 正定性与局部非负性核内认证（`TwelveLocalBoxes`）**。|
|一般 n 与共同|紧性、极大点无碰撞、完整驻点方程、离散 Parseval 严格真子集矩界与 **一般二阶 Schwarz 交互多项式不等式（`SecondOrderSchwarz`）**；**锐化微观与边缘覆盖及圆盘人口界（`GeneralNCovering`：Lagrange–Fekete 高斯插值、新相干采样 `√(n(n-1)/2)·√τ` 与新对径 `cosh` 圆盘均值高斯尾界，单位盘覆盖锐化至 `(17/5)/√(n-1)`（`n ≥ 55`）、全闭背景盘覆盖全参数加强至 `18/5` / `2n` / `n ≥ 14`，微观单位圆盘人口密度下界提升超 3.11 倍）**；**指数级更强 Carathéodory 子集矩裕度与有效径向 CDF / 厚环排除（`GeneralNSubsetMargin`：有限移位单位根 Carathéodory 系数界导出对全部 `2 ≤ m < n` 严格超越原 Parseval 裕度的指数级正裕度 `caratheodorySubsetMargin n m`，并完整形式化立方径向 CDF 能量界、全尺度修正经验平方半径 CDF 界、四次中心空洞 `O(n⁻¹ᐟ⁴)` 界与 `n ≥ 100` 厚环排除）**；**中心正多边形完整二阶稳定谱、全 `n ≥ 10` 全局次优构造与共线 Hermite 精确极大值（`GeneralNCenteredPolygon`：精确 `Cₙ` 与驻定性、全空间正交 Fourier–平方和二阶变分对角化、`n ∈ {5..9}` 模旋转严格负定（含全局次优 `n=5`）、`n=10` 精确零模与 `2+8` 两环反例 `>(113/100)C₁₀`、全 `n ≥ 11` 无搜索显式余项改善及全 `n ≥ 10` 非全局极大，以及全 `n ≥ 2` 共线子类 Hermite 精确最大 `Rₙ` 与 `R₆/C₆ = 2/729`）**；**一般 `n` 递推与新最优方差折扣（`GeneralNRecurrence`：`M₂=4, M₃=27`、平面四次边和恒等式、子集质量均值与通用方差下界、经 4 点平面 Gram 不可等距证得标准化最大值严格递减 `Dₙ < Dₙ₋₁`、新最优二次对数常数 `sharpLogQuadConst R = (R-1-log R)/(R-1)² > 1/(2R)` 与封闭形式方差折扣上界）**；**复 Hadamard、截断指数与精确库仑–Mordell 桥（`GeneralNBounds`：复 Gram Schur 降阶 Hadamard 不等式、截断指数严格对数凹与唯一最优参数 `αₙ*`、`Eₙ = Aₙ - log Mₙ` 精确等价与有限 `n` 桥接常数双边挟逼）**；**复稳定矩阵与双加强薄条带谱容量（`GeneralNSpectralStrip`：平移核 `B·1=0` 与全复算子范数界、局部极大最小平方距 `2n/(n-1)²`、新边界修剪奇跳望远镜界与新 `1^⊥` 投影二部稳定界、双加强薄条带谱容量定理、无 `n` 微观条带界、共线极限 `aₘ/m³ → π²/8` 及 `n=200, m=20, W=1/100` 三条具体排除：原 `L=2.70` 与突破旧上限的新局部 `L=2.80` / 全局 `L=2.85`）**；**多环人口刚性与完整 Hessian 旋转阶界（`RingRigidity`：三环必等人口、四环唯一最大且严格小于其余和、`(a,s,s,2s)` 排除、`(s,s,s,m)` 倍增律、子集和障碍、`⌊m²/4⌋ ≤ 2(n-1+h)` 及 Gueron–Shafrir `m ≥ 10` 不稳定性）**；**连续多环 2-进相位取等完整分类、不相容三角形对数缺额分数打包界、12 点三正方形环精确见证，以及无对称假设的全 `n` 通用层数下界 `K > n/(π√(n-1)) > √n/π` 与 `n ≥ 4096` 相容多环全局最优排除（`ContinuousPhaseCompatibility`）**；Gram 求和、三角合同与 2×2/3×3 精确区间 LDLᵀ 正定性验收；**通用位打包 SWAR 三维张量 Bernstein 高速回放引擎（`PackedSWAR`）** 与五类动作扩展 Bernstein 回放（`ExtendedReplay`）；预条件 ℓ∞ 区间线性系统与 O(m³) 列表快速核内认证（`IntervalLinear`）；双案无参端到端总装（`SharpMaster`）。|

两案的无自由参数端到端总装定理（`SharpMaster.twelve_sharp_master` 与 `SharpMaster.ten_sharp_master`）及八/九点全局解析桥接（`EightNineGlobal`）已闭合全部 44×44 接触线性系统、38 块 Gram/变分矩阵正定性（双案接触核 26 块 + 十二点 Ward 核 12 块）、**十二点全部两个内层根盒端到端桥接（`0.txt` 全 7,595 个 SWAR 节点 + 接触盒 13 `n` 与 `1.txt` 39 节点，共 7,634 节点）**、**十点无自由参数具体锐核 `TenSharpKernel.sharpKernel`**、**全部 29/29 个局部接触盒（十点 15 个 + 十二点 14 个）**、双案精确内层人口（十点 `= 2`、十二点 `= 3`）、二阶 Schwarz 删点锐必要域、十点八外点径向离散与外层恢复、八/九点必要域（含九点 `‖A‖ ≤ 4`）与唯一正多边形轨道、一般 `n` 严格递减/最优方差折扣/复 Hadamard–库仑桥/双加强薄条带谱容量/锐化微观与边缘覆盖/指数级 Carathéodory 子集矩裕度/径向 CDF 与厚环排除/中心正多边形完整稳定谱与全 `n ≥ 10` 全局次优/共线 Hermite 精确极大值（`GeneralNRecurrence`、`GeneralNBounds`、`GeneralNSpectralStrip`、`GeneralNCovering`、`GeneralNSubsetMargin`、`GeneralNCenteredPolygon`）及一般 `n` 多环刚性与连续相位/层数界，目前仅保留以下显式前提：十二点 728,050 节点完整覆盖树中除已消去的全部 7,634 内层节点（根盒 `0, 1` + 接触盒 13）外的其余 4 个有符号根盒（`2..5`）及接触盒 13 的三条精确接触方程，十点 50,267 节点中除全 15 局部接触盒外的其余非接触数值叶子，大规模径向分带禁区覆盖树，以及八/九点在 `D₈, D₉` 上的连续三变量核覆盖。下方的全局锐界由论文与现有的 Python 标准库精确证书给出。 [Lean 构建与公理审计](../../formalization/README.md) · [在线门户](../../docs/index.html)

## 二十四点的全局最优性与唯一性

[二十四点专题](../twenty-four-point/README.md)给出 $M_{24}\approx4.700526336238726\cdot10^{44}$。极值构型分为 $2+8+14$ 三组，有十二对对径点、八个半径和两条镜轴。在整体旋转和重排下唯一。

[计算机辅助证明稿](../twenty-four-point/SEPARATION.md)不预设对称性。若存在另一条最大轨道，傅里叶平方和与位移平方的加权和 $J$ 必须小于 $.00703$。同一条短边的转向与伸缩限制结合 Ward 恒等式却给出 $J>.00710$。[整数重放](../twenty-four-point/separation_report.json)覆盖 57,304 个情形，零未决。待独立复核，尚未在 Lean 中形式化。

[证书与误差控制](../twenty-four-point/CERTIFICATES.md) · [重放报告](../twenty-four-point/verification_report.json) · [复核命令](../../docs/REPRODUCING.md#二十四点的全局最优性与唯一性)

## 二十三点全局锐值与等号

[计算机辅助证明稿](../twenty-three-point/README.md)给出 $M_{23}\approx4.145946837804975\times10^{41}$。等号构型在整体旋转和重排下唯一。原点以外的十一对对径点分成八内十四外，恰有两条垂直镜轴。两轮循环步长证书与相位转矩、四个 1081 阶四次型共同确定唯一轨道。[重放报告](../twenty-three-point/verification_report.json)覆盖 310 个初始区域、4,811,532 个细分节点，零未决。待独立复核，未在 Lean 中形式化。

## 二十五点的全局点数分布

[分组证明](../twenty-five-point/README.md)说明所有全局最大点均为 $`3+8+14`$ 分布，三组凸包严格嵌套且内三角形严格包含原点。[短边向量证明](../twenty-five-point/VECTORS.md)得到 $`1\le M_{25}/\Delta(Z_*)\lt 1.00866`$。不同的最大轨道到其模板的距离须在 $`(.160,.449)`$ 内，并有一条长度小于 1.044 的模板边的向量变化超过 .1025。[转角检验](../twenty-five-point/DIRECTIONS.md)还证明，至少一条长度小于 .804 的模板边转过的角度超过 .100 弧度。[方向报告](../twenty-five-point/direction_report.json)待独立复核。候选的全局最优性和唯一性仍开放，未在 Lean 中形式化。

## $n=3k+1$ 的旋转对称分类

[证明稿和图示](../three-k-plus-one/README.md)给出所有 $k\ge2$ 的 $k$ 重旋转对称类唯一最大轨道。$k=6,7,8$ 的三个交错正多边形都是完整空间的严格局部极大点，但二十五点有更高的自由构型。$k\ge9$ 时不存在保持 $k$ 重旋转对称的全空间局部极大点。[精确重放](../three-k-plus-one/verification_report.json)还验证了二十五点和四十六点两条自由局部极大轨道的镜轴与半径分组。两点数的全局锐值仍开放。待独立复核，未在 Lean 中形式化。

## 二十二点全局锐值与等号

[计算机辅助证明稿](../twenty-two-point-global/README.md)给出 M₂₂ ≈ 4.892425249789677481 × 10³⁸。极值轨道由原点和三个同心正七边形组成，在旋转与重排下唯一。内外两圈同向，中圈转过 π/7。十五个点对上界、九条固定步长角偏差恒等式和两个 990 阶矩阵控制全部最大点。[本地重放](../twenty-two-point-global/verification_report.json)覆盖 161 个根域、1,847,629 个节点，零未决。待独立复核，未在 Lean 中形式化。

## 二十一点全局锐值与等号

[计算机辅助证明稿](../twenty-one-point-global/README.md)给出 M₂₁ ≈ 7.146962623758515413 × 10³⁵。唯一极值轨道有一个近心点、七个中间点和十三个外点。十二个点对上界控制分组、半径和角偏差，四次型与相位转矩将全局最大点锁定在同一驻点盒中。[本地重放](../twenty-one-point-global/verification_report.json)覆盖 145 个根域、1,584,509 个节点，零未决。待独立复核，未在 Lean 中形式化。

## 二十点全局锐值与等号

[计算机辅助证明稿](../twenty-point-global/README.md)给出 M₂₀ ≈ 1.186728754179649719 × 10³³。唯一极值轨道有一个近心点、六个中间点和十三个外点。第八小半径的排除区间分开两类候选，十七个点对上界和两条投影平衡曲线共同控制全局。[本地重放](../twenty-point-global/verification_report.json)覆盖 236 个根域、2,551,058 个节点，零未决。待独立复核，未在 Lean 中形式化。

## 十九点全局锐值与等号

[计算机辅助证明稿](../nineteen-point-global/README.md)给出 M₁₉ ≈ 2.607292971257129080 × 10³⁰。唯一极值轨道由原点和三个正六边形组成。六个点对证书给出三组点及角度标号。相位转矩和两个 741 阶四次型证书排除 208 段相位，将其余 48 段归入同一个唯一性邻域。[本地重放](../nineteen-point-global/verification_report.json)覆盖 26 个根域、960,212 个节点，零未决。待独立复核，未在 Lean 中形式化。

## 十八点全局锐值与等号

[计算机辅助证明稿](../eighteen-point-global/README.md)给出 M₁₈ ≈ 6.458758177121349859 × 10²⁷。旋转与重排下只有一个极值轨道。一近心、六中、十一外共十一种半径，唯一镜轴上有四点。外组排序方差恒等式和固定步长的零和约束给出角度控制。三次消去后用 666 阶矩阵估计四次余项，再用相位转矩和唯一根盒确定等号。[本地重放](../eighteen-point-global/verification_report.json)覆盖 93 个根域、1,221,253 个节点，零未决。待独立复核，未在 Lean 中形式化。

## 十七点全局锐值与等号

[计算机辅助证明稿](../seventeen-point-global/README.md)给出 M₁₇ ≈ 2.065764737911370782 × 10²⁵。极值构型在旋转与重排下唯一，十种半径分为一近心、五中、十一外，唯一的镜轴上有三个点。近心点半径严格大于零。固定步长的角偏差零和约束、三次消去和相位转矩界区分了两个相近的驻点。[本地复核报告](../seventeen-point-global/verification_report.json)覆盖 50 个点对定义域、1,050,702 个节点、192 个曲率区间和 1,000 个转矩区间。待独立复核，尚未完成 Lean 形式化。

## 十六点全局锐值与等号

[计算机辅助证明稿](../sixteen-point-global/README.md)给出 M₁₆ ≈ 9.084490513916778 × 10²²。旋转与重排下唯一的五内十一外构型有九种半径和一条镜轴。镜轴上两点分居原点两侧，另一同侧驻点有上升方向。[本地复核报告](../sixteen-point-global/verification_report.json)覆盖 507,762 个节点、192 个曲率区间和 1,000 个转矩区间。英文预印本第 1 版已由 Zenodo 归档：[DOI 10.5281/zenodo.25393491](https://doi.org/10.5281/zenodo.25393491) · [英文 PDF](../sixteen-point-global/manuscript/mordell-n16-proof.pdf) · [引用与验证包](../sixteen-point-global/manuscript/README.md)。待独立复核，尚未完成 Lean 形式化。

## 十五点全局锐值与等号

[计算机辅助证明稿](../fifteen-point-global/README.md)给出 M₁₅ ≈ 4.620677150028792 × 10²⁰。新的四内十一外驻点有九种半径和一条镜轴，旋转与重排下唯一。旧档案中的十五点驻点仍为不稳定分支。[本地复核报告](../fifteen-point-global/verification_report.json)覆盖 563,213 个节点、192 个曲率区间和 1,000 个转矩区间。英文预印本第 1 版已由 Zenodo 归档：[DOI 10.5281/zenodo.25393453](https://doi.org/10.5281/zenodo.25393453) · [英文 PDF](../fifteen-point-global/manuscript/mordell-n15-proof.pdf) · [引用与验证包](../fifteen-point-global/manuscript/README.md)。待独立复核，尚未完成 Lean 形式化。

## 十四点全局锐值与等号

[计算机辅助证明稿](../fourteen-point-global/README.md)给出 M₁₄ ≈ 3.163671705335223848 × 10¹⁸。四内十外构型有五种半径和两条镜轴，旋转与重排下唯一。[本地复核报告](../fourteen-point-global/verification_report.json)覆盖 349,800 个节点、256 个曲率区间和 1,000 个转矩区间。英文预印本第 1 版已由 Zenodo 归档：[DOI 10.5281/zenodo.25393356](https://doi.org/10.5281/zenodo.25393356) · [英文 PDF](../fourteen-point-global/manuscript/mordell-n14-proof.pdf) · [引用与验证包](../fourteen-point-global/manuscript/README.md)。待独立复核，尚未完成 Lean 形式化。

## 十三点全局锐值与等号

[计算机辅助证明稿](../thirteen-point-global/README.md)给出 M₁₃ ≈ 2.457338543553704 × 10¹⁶。最大构型四内九外，具有七个不同半径和唯一镜轴，在旋转与重排下唯一。[本地复核](../thirteen-point-global/verification_report.json)通过 332,727 个节点、128 个曲率区间和 1,000 个转矩区间。待独立复核，尚未经同行评审或 Lean 形式化。

## 十一点全局锐值与等号

[计算机辅助证明稿](../eleven-point-global/README.md)给出 M₁₁ ≈ 3.188832084931504 × 10¹²，三内八外、七个半径的镜面对称构型在旋转与重排下唯一。Python 与 C++20 [复核报告](../eleven-point-global/verification_report.json)包括 216,889 个点对覆盖节点和 128 个相位区间。待独立复核，未纳入 Lean。

## 十二点全局锐值与等号

**M₁₂ = C₁₂**。真实 D₃ 候选是旋转和重排下唯一的全局最大构型，三层人口为 **3、3、6**。十四个接触盒与其补集共同给出 728,050 节点的完整覆盖，补偿为零，未决为零。等号由正定基核的径向矩和逐层谐波恢复。 [英文论文 PDF](../twelve-point-sharp-global/manuscript/mordell-n12-proof.pdf) · [LaTeX](../twelve-point-sharp-global/manuscript/mordell-n12-proof.tex) · [复核报告](../twelve-point-sharp-global/verification_report.json)

|证明环节|结论与入口|
|---|---|
|删点与初始核|删一点给严格半径上端，Ward 核用 268,239 个节点控制全局缺额。 [删点域](../twelve-point-removal-domain/README.md) · [Ward 上界](../twelve-point-ward-upper/README.md)|
|全局分带|任意最大构型在质量 11 下有三个平方半径落在 (0.12, 0.24)，其余九个落在 (0.94, 1.42)。 [99,603 节点复核](../twelve-point-ward-radii/README.md)|
|精确取等与连续覆盖|接触矩阵秩为 44，十二个基础 Gram 块严格正定，所有必要点对域均获零补偿覆盖。 [完整证明](../twelve-point-sharp-global/README.md) · [复现顺序](../../docs/REPRODUCING.md)|

先前的 15%、3%、301/300、379/378 和 15000/14999 上界作为阶段证书归入[研究索引](../../docs/RESEARCH_INDEX.md)。现行十二点结论由零补偿锐界给出。

## 十点全局锐值与等号

**已证 M₁₀ = C₁₀。** 总平方半径为 10 时，锐值位于 [53823025895.656995698750, 53823025895.656995698751]。最大构型由一对内层对径点和两个同心矩形组成，三层点数为 **2、4、4**，在旋转和点重排下唯一。 [五变量代数定义与精确值](../ten-point-contact-geometry/README.md) · [全局证明](../ten-point-sharp-contacts/README.md)

同一个分角类精确核在 15 类候选点对上取等，并用 50,267 个节点覆盖全部六类必要点对域。精确证书返回零补偿、零未决。等号由径向罚项和低阶谐波矩恢复。 [全域复核报告](../ten-point-sharp-contacts/global_verification_report.json) · [依赖与复现命令](../../docs/REPRODUCING.md#十点全局锐界的最终证书)

英文预印本第 1 版已由 Zenodo 归档。 [DOI 10.5281/zenodo.24537890](https://doi.org/10.5281/zenodo.24537890) · [英文 PDF](../ten-point-sharp-contacts/manuscript/mordell-n10-proof.pdf) · [LaTeX 与引用格式](../ten-point-sharp-contacts/manuscript/README.md)

### 十点必要域与阶段证书

质量 9 下，任一最大构型恰有两个平方半径在 (0.084, 0.159) 内的点，其余八个平方半径在 (0.89, 1.271) 内。两内点中点模小于 0.087，平方距离在 (0.43, 0.53) 内，夹角余弦小于 −0.87。外点平方半径跨度严格大于 1/100。 [逐点径向范围](../ten-point-angular-radii/README.md) · [内点对证书](../ten-point-inner-edge/README.md) · [径向离散](../ten-point-radial-dispersion/README.md)

相邻外角的余弦严格落在 (0.59, 0.78)。仅用相邻间隙构成的凸角域已给出固定平均外角的负 Hessian 下界 161/50。相隔四位的配对夹角余弦小于 −31/32。 [相邻外角](../ten-point-outer-gap/README.md) · [外角曲率](../ten-point-inner-midpoint/README.md) · [近对径配对](../ten-point-tight-pairing/README.md)

若全局最大构型的半差向量误差不超过 7/250，四次项证书能够消去全部配对中点并恢复候选轨道。联合凹性将一般搜索降至十参数，996 个相位单元覆盖两组允许完整内边区间的径向邻域。Ward 恒等式还能只用八个外点恢复内点。 [半差判据](../ten-point-quartic-midpoints/README.md) · [联合凹性与相位覆盖](../ten-point-joint-angular-inner/README.md) · [外层恢复](../ten-point-outer-recovery/README.md)

具有半转对称的任一全局最大构型都属于两矩形候选轨道。四角完整覆盖访问 90,880 个节点，未决为零。对任意全局最大构型，对径投影的对数距离积损失至多为五个中点联合范数四次方的 134 倍。一般构型另已在 566,046 个角度节点和 26,722 个径向子覆盖节点上证明联合中点范数至多 1/18 时，最大点也只能是候选。这些结论记录全局锐界完成前的独立阶段证书。 [半转分类、中点邻域与投影误差](../ten-point-half-turn-four-angle/README.md)

先前的 0.22% 全局上界和分角类部分覆盖是阶段证书。现行精确核在 15 类候选点对取等，全部六类必要域均实现零补偿。 [早期角序分区上界](../ten-point-angular-upper/README.md) · [现行全域覆盖](../ten-point-sharp-contacts/README.md)

## 八、九点的来源与重放

八点的固定三变量核证书与本仓库的严格子集界接合，得到 M₈ = 8²⁸/7²¹ 及全部等号。在质量 7 下，目标不小于 7⁷ 且二、三次矩均非零的联合系统为空。 [全域证书复现](../eight-point-global/README.md) · [解析桥接](../eight-point-global/PROOF_BRIDGE.md)

九点得到 M₉ = 9³⁶/8²⁸，等号为原点加半径 √(9/8) 的正八边形。完整初始域遍历 31,613 个盒，未决为零。八、九点全局核与计算机辅助证明归于 Ji、Xu、Yu。 [九点解析证明](../nine-point-global/PROOF.md) · [上游预印本](https://arxiv.org/abs/2611.03088v1)

一般 n 的当前最强结论集中在下方表格；各次推进与较弱历史常数见[研究索引](../../docs/RESEARCH_INDEX.md)。六、七点的外部分类依赖、有限层数与渐近层数的不同前提继续保留。

```math
M_n=\max_{\sum_i|z_i|^2=n}\prod_{i\lt j}|z_i-z_j|^2,\qquad N=\frac{n(n-1)}2.
```

## 候选全局最优与核函数路线

[历史研究记录](../../docs/CANDIDATE_KERNEL_RESEARCH.md)优先推进12点，其次10点和19点。以下结果记录候选结构接入上界方法的阶段。

|结果|严格结论与范围|
|---|---|
|[十二点非锐全局上界](../twelve-point-kernel-upper/README.md)|V₁₂≤M₁₂<23V₁₂/20；增加21/10000点对余量，37053节点、16237正性叶、2290域排除叶、未决0；原始无余量核仍有失败点对|
|[候选筛选与精确对称](../candidate-global-screen/README.md)|10—19点1000次有限多起点记录；真实10、12、19点候选分别精确D₂/D₃/D₆，15、14、22类点对；不预设全局最大点对称|
|[十点全局必要两点域](../maximizer-domain/README.md)|质量9下每个全局最大点平方半径<1.5403、点距平方>0.4、八点补集中心化质量>5.68，另有非线性Schwarz点对约束；不是任意驻点条件|
|[整区域候选值上界](../candidate-basin/README.md)|质量n下10、12点到候选轨道距离≤2⁻¹⁸、19点≤2⁻²⁰时，Δ不超过对应候选真实值；完整区间Hessian证明，补集尚未覆盖|
|[候选适配正定核](../candidate-kernel/README.md)|严格矩罚项与两点求和接口；10、12点已尝试数值核均保留精确失败点对，离散目标差为零不构成连续全局上界|

## 11月8日继续研究

完整接口见[本轮研究记录](../../docs/NOV8_RESEARCH.md)。旧定理与冻结证据保持原字节。

|新增结论|范围与证据|
|---|---|
|[四环人口约束](../four-ring-rigidity/README.md)|不等人口四环有唯一最大值且严格小于其余人口之和；低次数需要加法共振；三同一异只能保留加倍比例，不认证存在|
|[非线性角向缺额](../phase-deficit-sharp/README.md)|四正方形环缺额2.36195→5.97446865，整个半径盒5.97277165；固定家族全部相位，不是无约束上界|
|[完整候选族排除](../family-exclusion-nov8/README.md)|指定16点四正方形环及半径±1/10000整盒，所有相位的值均小于旧可达见证的5%，因此不能全局最优|
|[高点数真实局部极大](../validated-maxima-nov8/README.md)|25、35、42、46点各有实际区间和完整Hessian证书；结合前轮共12个不同点数的严格局部极大轨道，另有15点不稳定轨道|

## 0. 11月5日一般点数研究

当前新增四条主线，完整接口见[本轮研究记录](../../docs/NOV5_RESEARCH.md)：

|结果|严格结论与范围|
|---|---|
|[三环人口刚性与旋转阶](../ring-rigidity/README.md)|三条互异半径正规环驻点必须等人口；阶m旋转对称局部最大者满足floor(m²/4)≤2(n−1+h)，来自完整逐点力与Hessian|
|[连续相位循环预算](../phase-packing/README.md)|原始/对偶精确分数预算、一般奇加权循环、整个半径盒；指定四正方形环有理上界较旧贪心降低超过33.1%，不是无约束上界|
|[自由构型整数下界](../finite-search-nov5/README.md)|16项严格改善旧保存见证；46点增益约4.93168%，没有认证一般最优值|
|[真实驻点与完整稳定性](../validated-maxima/README.md)|10、11、12、13、14、17、18、19点共8个严格局部极大轨道；15点有真实不稳定驻点；均有整数区间证据，不穷尽分支|

## 1. 小点数、构型与未解决问题

|范围|已取得的结果|证明入口与适用边界|
|---|---|---|
|五点|$`M_5=3125`$，等号单位正五边形，允许旋转、重排|[作者方法](../earlier-results/five_point_method.md)、[PDF](../earlier-results/five_point_proof.pdf)、[TeX](../earlier-results/five_point_proof.tex)；主线为二阶条件、径向矩、投影及四次对数上界|
|六、七点|$`M_6=6^{15}/5^{10}`$、$`M_7=7^{21}/6^{15}`$，等号原点加相应正多边形|[主稿](../earlier-results/six_seven_proof.tex)、[复核](../earlier-results/six_seven_verification.md)、[覆盖审计](../earlier-results/six_seven_coverage_audit.md)；全局证明依赖 Faugère–Svartz 完整物理驻点分类，七点356次枝的物理排空为论文输入，未在本地独立重建|
|六、七点含原点类|不调用上述分类的锐界与方差惩罚|[独立证明](../earlier-results/six_seven_origin_proof.tex)；结论仅适用于含原点类|
|八点|M₈=8²⁸/7²¹，等号恰为原点加半径√(8/7)的正七边形，允许旋转与重排；质量7下非零二三阶矩挑战者系统为空|[Ji–Xu–Yu证书复现](../eight-point-global/README.md)、[既有严格子集定理接合](../eight-point-global/PROOF_BRIDGE.md)；固定外部代码、原作者署名及软件依赖明确保留，未声称外部同行评审或形式化证明|
|九点|M₉=9³⁶/8²⁸；唯一等号形状为中心正八边形|[Ji–Xu–Yu证书复现及完整证明](../nine-point-global/README.md)；8个上游检查、完整初始域31613个盒、未决0；[实际执行记录](../nine-point-global/reports/replay.json)|
|十点|M₁₀=C₁₀，三层点数 2、4、4；一对内层对径点与两个同心矩形给出唯一等号轨道|[六类点对全域证明](../ten-point-sharp-contacts/README.md) · [英文预印本](https://doi.org/10.5281/zenodo.24537890)|
|十一点|三内八外，全局锐值与唯一等号轨道|[证明稿](../eleven-point-global/README.md) · [独立复核方法](../eleven-point-global/CERTIFICATES.md)|
|十二点|M₁₂=C₁₂，三层人口3、3、6的D₃构型|[零补偿覆盖及唯一性](../twelve-point-sharp-global/README.md)|
|十三点|四内九外，全局锐值与唯一等号轨道|[证明稿](../thirteen-point-global/README.md) · [独立复核方法](../thirteen-point-global/CERTIFICATES.md)|
|十四点|四内十外，五种半径，两条镜轴|[证明稿](../fourteen-point-global/README.md) · [英文预印本](https://doi.org/10.5281/zenodo.25393356) · [复核](../fourteen-point-global/CERTIFICATES.md)|
|十五点|四内十一外，九种半径，一条镜轴|[证明稿](../fifteen-point-global/README.md) · [英文预印本](https://doi.org/10.5281/zenodo.25393453) · [复核](../fifteen-point-global/CERTIFICATES.md)|
|十六点|五内十一外，九种半径，一条镜轴|[证明稿](../sixteen-point-global/README.md) · [英文预印本](https://doi.org/10.5281/zenodo.25393491) · [复核](../sixteen-point-global/CERTIFICATES.md)|
|十七点|一近心、五中、十一外，十种半径，一条镜轴|[证明稿](../seventeen-point-global/README.md) · [复核](../seventeen-point-global/CERTIFICATES.md) · [根盒](../seventeen-point-global/roots.json)|
|十八点|一近心、六中、十一外，十一种半径，一条镜轴|[证明稿](../eighteen-point-global/README.md) · [复核](../eighteen-point-global/CERTIFICATES.md) · [根盒](../eighteen-point-global/roots.json)|
|十九点|原点与三个正六边形，六条镜轴|[证明稿](../nineteen-point-global/README.md) · [证书](../nineteen-point-global/CERTIFICATES.md) · [半径](../nineteen-point-global/radii.json)|
|二十点|一近心、六中、十三外，唯一镜轴上有两点|[证明稿](../twenty-point-global/README.md) · [证书](../twenty-point-global/CERTIFICATES.md) · [根盒](../twenty-point-global/roots.json)|
|二十一点|一近心、七中、十三外，十二种半径，唯一镜轴上有三点|[证明稿](../twenty-one-point-global/README.md) · [证书](../twenty-one-point-global/CERTIFICATES.md) · [根盒](../twenty-one-point-global/roots.json)|
|二十二点|原点与三个正七边形，七条镜轴|[证明稿](../twenty-two-point-global/README.md) · [证书](../twenty-two-point-global/CERTIFICATES.md) · [三个半径](../twenty-two-point-global/radii.json)|
|n≥10|中心正 (n−1) 边形严格全局次优|[十点整数比较与转换证明](../../docs/TEN_POINT_TRANSITION.md)、[Ji–Xu–Yu §5](https://arxiv.org/pdf/2611.03088v1)；n≥11 使用 Gueron–Shafrir 不稳定性定理；十点实际最优者见本页全局锐界|
|中心正多边形类|5≤n≤10模旋转严格局部最大；n=10使用四阶项，n≥11有显式增益扰动|[一般 n 审核第6、7节](../earlier-results/general_n_proof.md)；五点中心正方形、十点中心正九边形仍全局次优|
|一般 n|已有有限上下界、全局网格包围、结构与渐近定理|没有得到所有有限 n 的简洁锐值公式；有限代数刻画不代表已执行巨大消元或枚举|

八点已证的 $`p_2=0`$、$`p_3=0`$ 分类保留真实驻点及相应稳定约束；七点共任意圆、六共圆且两例外等距、两直线等类别各有假设。旧路线中的连续核只连接部分远端带，当时尚有过渡区域未覆盖。这些旧分类继续保留各自条件；新的八点全局结果由上述核证书与子集域桥接承担。

## 2. 既有一般 n 方法与后续联合

新增[一般点数结构专题](../general-structure/README.md)研究连续相位相容性与环对缺额；受限环族中的极值与无约束全局最优须区分。

|结论|当前状态与范围|证明、数据或代码入口|
|---|---|---|
|连续多环相位相容性与严格缺额|所有环对同时取最大，当且仅当人口二进赋值的最小值最多重复两次、其余互异；不相容奇循环有显式正缺额|[完整证明与精确见证](../general-structure/README.md)；固定人口和半径的相位家族上界，不是无约束 Mₙ 上界；十二点连续相位超过同一家族符号最优两倍|
|高斯平均、截断指数上界及唯一最优参数|已证；唯一性针对上界参数，不是构型唯一性|[一般 n 审核第2节](../earlier-results/general_n_proof.md)|
|格点、有理多环和保存整数构型|每个 n 有可计算可达下界；格点在二次指数尺度渐近最优|[原始主稿](../source-review/original_main.tex)、[修订主稿](../source-review/revised_main.tex)、[来源核对](../source-review/SOURCE_REVIEW.md)|
|三角整数格与加权矩|已证有限有理下界；前三阶矩实际计算到n=7，格点比较至n=30|[有限 n 专题](../finite-n/README.md)、[矩证明](../finite-n/MOMENT_METHOD.md)、[格点数据](../finite-n/triangular_lattice_values.json)|
|严格真子集内部矩约束|对全局最优构型及2≤m<n严格成立；已加强为显式正有理余量|[完整证明](../finite-n/SUBSET_PROOF.md)；单点两边为零，全体点为等式，不推广到所有驻点|
|标准化最大值相邻严格下降|原稿已有完整证明；后续加入随机子集四阶方差折扣|[来源核对](../source-review/SOURCE_REVIEW.md)、[全局方法专题](../global-n/README.md)|
|完整有效网格|原稿已有定义与误差证明；后续联合稳定矩阵、点距与较小整数箱改善|[原审核第9节](../earlier-results/general_n_proof.md)、[混合网格](../source-review/HYBRID_GRID.md)；上界要求完整覆盖，抽样只给下界|
|不同半径层数|有效K>0.51√n适用于所有n≥10¹⁴；仅初等预算的渐近系数>0.513，保留此前外部渐近输入时>0.556|[最新环带与可变平滑证明](../annular-layer/README.md)；任意角度，区分有效有限式与外部输入的渐近式；仍不确定真实层数|
|环带人口与层数共同对偶|有限式保留Σα_j(n_j−K_j)、统一层价格、同一h的Dirichlet能量和一次平滑修正；2048个固定环带认证新渐近系数|[环带对偶证明](../annular-layer/ANNULAR_DUAL.md)；固定分区，不是微观人口分类；受限支撑线不能用于任意实际点距|
|层半径自身的分布|q=R/√n尺度，每个固定窗口(a,b)有liminf K_n((a,b))/√n≥(b−a)/2；有限弱极限的额外层有正半径加权质量|[层分布证明](../layer-circumference/LAYER_THEOREM.md)；固定窗口，不扩大到缩小的微观窗口或晶格分类|
|共同变分预算|一般n的移位Gram对偶；百点四层二阶幂和模<47/20，指定中心空洞下<17/10|[主变分证明](../joint-variational/FRAMEWORK.md)、[最新百点证书](../annular-layer/FINITE_JOINT.md)；只给条件必要式，未执行全部构型盒穷尽|
|高斯局部角向密度|任意相似尺度/旋转的平滑加权对比≤√(487E/2000)/n；百点四层对比<0.375，指定低阶能量下<0.073、指定空洞下<0.27|[全尺度证明](../gaussian-angular/DISTRIBUTION.md)、[最新百点加强](../annular-layer/FINITE_JOINT.md)；与旧k=4测试需保留交叉项，非独立相加或硬人口误差改善|
|内盘微观覆盖|所有全局最优者：n≥64、任意原尺度圆心平方半径≤1，最近点距<6/√(n−1)；更大固定内盘有明确起点|[全局插值证明](../distribution-geometry/MICROSCOPIC_COVERING.md)；不声称背景边界的同阶覆盖|
|整个闭背景盘覆盖|所有全局最优者、n≥64：原z尺度覆盖半径O(√(log n/n))，有明确公式|[扩张内盘证明](../stationary-screening/EDGE_COVERING.md)；包括背景边界，仍保留√log n损失|
|驻点混合矩与空洞联合|一般k的卷积闭合、带残差接口、高阶矩消元四次罚项；空洞与守恒矩的完整Schur能量|[驻点与矩校正专题](../stationary-screening/README.md)；保留支撑、驻点和真实测量条件，不独立重复相加|
|完整二维分布与局部人口|W₁有效O(n⁻¹ᐟ²)，百点W₁<0.111199952674；任意中心有界半径圆盘人口质量误差O(n⁻¹ᐟ³)|[二维分布专题](../distribution-geometry/README.md)；窄渐近常数另需已注明外部输入；含边界覆盖为较粗阶|
|平移旋转薄矩形人口|局部最大稳定性的奇跳谱容量；200点局部最大者的任意长2.7宽0.01矩形不能容纳20点|[条带证明与完整非空见证](../distribution-geometry/SUBSET_GEOMETRY.md)；必要几何条件，非锐值证明|
|确定的线性渐近项|沿用已注明展开，最新γ上端为3/4−log(2)/2−37·2⁻²⁴|[渐近专题](../asymptotics/README.md)、[最新参数接口](../overlap-budget/PARAMETER_THEOREM.md)；[近期文献与本地认证边界](../local-defect/LITERATURE_SCOPE.md)另列，未在本地认证精确γ|
|全 n 圆盘上界及最新严格修正|旧Newton保持；线性缺额提高为37·2⁻²⁴(n−11√n)₊|[新参数证明](../overlap-budget/PARAMETER_THEOREM.md)、[旧Newton证明](../joint-bounds/ANGULAR_PROOF.md)；两证书取较强者，允许相加的项另见正文，不声称最优常数|
|短边图人口与共同预算|力为1尺度8/5截止：八点全局≤12对、百点≤101对；八点指定矩条件下≤2对，四阶矩门槛降至101/10|[精确积分与新联合门槛](../layer-circumference/LAYER_THEOREM.md)；点对代价可与一个完整Dirichlet下端相加，禁止重复计数|
|径向矩与角向共同预算|匹配二阶矩的径向Gram；八点四阶矩≥52/5且二阶幂和模≥9/10的整类排除|[联合证明](../local-defect/RADIAL_HIERARCHY.md)；同一径向能量不能再次重复相加，非空输入的旧高阶失败明确保留|

## 3. 有限构型与上下界

|结果|证明与实现|核验范围及含义|
|---|---|---|
|全部正负相位精确分解|[证明](phase_graph.md)、[实现](phase_graph.py)、[比较](phase_graph_comparison.json)|2≤n≤100的99个家族，与完整旧包络相比提高13项；只优化固定人口、半径的正负相位家族，组过大时预算会拒绝计算|
|残差驱动的明确有理上升|[证明](ascent_audit.md)、[实现](rational_ascent.py)、[见证](ascent_envelope_comparison.json)、[独立审阅](ascent_independent_audit.md)|38个测试形状；指定种子在n≤30各做一步，相位之外另提高13项；n=26至少提高98.30%，n=10、11、12仅微小严格增益|
|有效径向CDF与中心空洞限制|[证明](radial_audit.md)、[实现](radial_distribution.py)、[核验](radial_distribution_verification.json)|任意归一化无碰撞构型由缺额控制；输入可达下界后，全局最优者CDF误差为O(n⁻¹ᐟ³)，至少一点距重心O(n⁻¹ᐟ⁴)；不推出精确原点|
|有宽度径向带及构型类上界|[径向证明](radial_audit.md)与有理单元证书|带宽定理要求库仑尺度平方半径落在[0,2]；一般单元证书不要求所有半径≤2。n=100厚环例有δ≥1225/6，而全局最优δ≤1657/12，故该整类无全局最优者|

设 $`\delta(z)=\log(U_n/\Delta_n(z))`$，径向CDF结论为

```math
\sup_{s\ge0}\left|
\frac{\#\{i:|z_i|^2\le s\}}n-\min\{s/2,1\}
\right|
\le\left(\frac{6\delta(z)}{n^2}\right)^{1/3}+\frac2{\sqrt n}+\frac1n.
```

有理上升的严格增益证书给出目标差额的下界，不能误读成对最优差额的上界。残差零、相位家族内最优、满足径向人口限制，均不构成全局最优认证。

## 4. 已直接纠正的历史状态

旧页基于不完整补充附件所列的待补状态现已撤回。下列证明属于恢复的用户既有成果，不登记为本轮首次发现：

|旧条目|现有证据与判断|
|---|---|
|十点四阶项−510及严格局部最大|完整参数规范、横向消元、旋转切片及余项在原始/修订主稿；原入口已精确核验，仍为全局次优构型|
|完整网格定义及误差证明|原稿量词与证明齐全；历史实际全枚举1874376集合，一般 n 大型网格未执行|
|十点超过121/100的保存整数构型|坐标、中心化、二阶矩、全部距离乘积已完整复算；给出当时的严格可达下界；现行锐值和唯一性见[十点全局证明](../ten-point-sharp-contacts/README.md)|
|六点特定Hermite majorant障碍|原节点、插值及最大修正齐全；本轮重放verify_hermite.py通过，修正后缺口仍大于3/100；仅限制该方法|

以上状态已同步到[原一般 n 审核](../earlier-results/general_n_proof.md)及[既有成果首页](../earlier-results/README.md)，不是只增设本页链接。[状态记录](STATUS_UPDATE.md)列出当前变更；原始主稿、历史ZIP和旧SHA保留原字节，当前网页及来源索引单独更新。

## 5. 如何复核

当前幂和与八点证书统一入口，在仓库根目录运行：

```bash
python -B -S -O scripts/verify_current.py
```

仅重放所列当前证书；完整原有层数累计验证另见[复现指南](../../docs/REPRODUCING.md)。本目录下述命令只验证构型专题。

从[本专题首页](README.md)取得离线包，在根目录运行：

```bash
python -B -S -O verify_all.py
```

入口核对公开字节并重放本专题代码、完整旧下界基线及原Hermite入口。执行范围以[verification_report.json](verification_report.json)为准；不追溯改写历史报告的执行计数，没有冒充运行更大的网格、更多上升步或全部驻点消元。

完整八点材料另见[研究Release](https://github.com/harrykane8816627373-cell/mordell-research/releases/tag/research-2026-10-27)。解析、几何及外部分类输入仍须阅读证明；标准库检查、哈希通过和AI交叉审阅不等于外部同行评审或整篇形式化证明。一般n锐值、精确γ及真实边界修正继续开放；八点全局锐界与本页指定的非零矩剩余系统由新全域证书接合解决。
