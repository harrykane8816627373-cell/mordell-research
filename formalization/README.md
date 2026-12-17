# Mordell 问题的 Lean 4 形式化

`lean-toolchain` 固定 **Lean 4.28.0**，`lake-manifest.json` 锁定 Mathlib 及传递依赖。当前形式化库包含 **91 个 `Mordell.*` 模块**，[AxiomAudit.lean](AxiomAudit.lean) 对 **364 条核心定理**执行公理依赖审计：全量构建零错误、零警告、零 `sorry`，全部定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

从本目录运行构建与公理检查：

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

Windows 上若 Mathlib 的 ProofWidgets 缓存解包遇到 `tar` 的非 UTF-8 输出错误，可在当前 PowerShell 会话切换代码页并把 Git for Windows 自带的 GNU `tar` 放到 `PATH` 前面，再运行缓存命令：

```powershell
chcp 65001
$env:Path = "C:\Program Files\Git\usr\bin;$env:Path"
$env:LC_ALL = 'C'
$env:LANG = 'C'
lake exe cache get
```

---

## 已在 Lean 4 中机器核验的内容

| 范围 | 核心模块 | 形式化结论 |
| --- | --- | --- |
| 共同解析框架 | `Basic`, `Normalization`, `Stationarity`, `PairGeometry`, `Variational`, `Kernel`, `HarmonicKernel`, `LogBounds` | 质量约束的紧性和极大值存在性，平方距离积缩放与重排，质量惩罚无约束比较，极大点无碰撞；复驻点方程、质量 $`n-1`$ 下乘子 $`\lambda = n/2`$ 与 Ward 恒等式；二阶变分非正性；两点 Gram 核对角修正、加权行求和及角谐波多项式递推。 |
| 严格真子集与二阶 Schwarz 锐必要域 **（新增）** | `SubsetDomain`, `SecondOrderSchwarz` | `SubsetDomain` 经单位圆离散 Parseval 恒等式推出严格真子集内部质量界与基础必要域（十点 $`d > 2/5, u \lt 81/50`$；十二点 $`d > 1/3, u \lt 121/72`$）；`SecondOrderSchwarz` 证明一般二阶 Schwarz 交互多项式不等式 `second_order_schwarz_of_maximizer`、十点/十二点精确整数见证下界 `ten_witness_lower_bound` / `twelve_witness_lower_bound`，并导出删 1/2 点锐必要域（十点 $`u \lt 1.5403, q > 5.68, 9(u+v)+2t \lt 664/25`$；十二点 $`u \lt 81/50, q > 7.573, 11(u+v)+2t \lt 3427/100`$）。 |
| 十点候选与等号唯一 | `Candidate`, `RootData`, `RootBox`, `Rigidity`, `TenEquality`, `TenVariation`, `TenWard`, `TenPoint` | 五条代数方程在有理盒中恰有一根，核内验收预条件压缩并给出可达下界；径向罚项与有限整数检查锁定 $`2,4,4`$ 人口，Chebyshev 特征恢复全部层矩并推出唯一轨道；两个二阶变分块给出非负预算，Ward、径向力、质量、人口和循环角类修正总和为零。 |
| 十点外角循环、径向离散与外层恢复 **（新增）** | `TenOuterCycle`, `TenRadialDispersion`, `TenOuterRecovery` | `TenOuterCycle` 证明四类外角余弦区间互斥性、与 `ZMod 8` 循环步等价性及纯几何角度零和修正；`TenRadialDispersion` 通过八次外层交互多项式插值、向下系数递推（$`j = 7 \to 3`$）与倒数和矛盾，端到端证明十点八外点径向离散（$`L^1 > 1/25`$、最大偏差 $`> 1/200`$、$`L^2 > 1/5000`$ 及跨度 $`> 1/100`$）；`TenOuterRecovery` 证明由八外点精确恢复两内点（含 $`B > 77/5`$ 非退化与开方扰动界）、$`O(2)`$ 对称延拓及六外力 + 四全局矩与完整十点驻定的 Vandermonde 等价性。 |
| 一般 $`n`$ 微观/边缘覆盖、Carathéodory 子集矩裕度、径向 CDF 与中心正多边形/共线 Hermite 基准 **（新增）** | `GeneralNCovering`, `GeneralNSubsetMargin`, `GeneralNCenteredPolygon` | 形式化 `MICROSCOPIC_COVERING.md`、`EDGE_COVERING.md`、`SUBSET_PROOF.md`、`radial_audit.md` 与 `general_n_proof.md` §§5–8 核心一般 $`n`$ 定理，并证得 **三项严格加强的有限 $`n`$ 新结果**：（1）`GeneralNCovering` 完整证明 Lagrange–Fekete 高斯插值与 Poisson 尾部界，并引入 **新相干采样 $`\sqrt{n(n-1)/2}\cdot\sqrt{\tau}`$ 省 $`\sqrt{2}`$ 因子** 与 **新对径 $`\cosh`$ 精确圆盘均值高斯尾界**（$`R=3`$ 处比旧界强超 100 倍），将单位盘覆盖从 $`6/\sqrt{n-1}`$（$`n\ge 64`$）锐化至 **$`(17/5)/\sqrt{n-1}`$（全部 $`n\ge 55`$，降 43.3%）** 与 $`4/\sqrt{n-1}`$（$`n\ge 39`$），将全闭背景盘覆盖同时在三项参数上压倒旧界（$`6\to 18/5, 8n\to 2n, n\ge 64\to n\ge 14`$），并给出超 3.11 倍更强的微观圆盘人口下界；（2）`GeneralNSubsetMargin` 通过有限移位单位根给出纯初等 Carathéodory 系数界 $`\|c_k\|\le 4\operatorname{Re}f'(1)`$，导出 **指数级更强的通用子集矩正裕度** `caratheodorySubsetMargin n m`（对**每一对** $`2\le m\lt n`$ 严格大于原 Parseval 裕度 `parsevalSubsetMargin n m`，一般大 $`\sim B^{m(n-m)/2}`$ 倍），同时完整形式化 `radial_audit.md` 立方径向 CDF 能量界、全尺度修正经验平方半径 CDF 界、四次中心空洞 $`O(n^{-1/4})`$ 最近点半径界与 $`n\ge 100`$ 厚环排除；（3）`GeneralNCenteredPolygon` 完整证明中心正 $`m`$ 边形精确值 $`C_n`$、驻定性、全空间正交 Fourier–中心平移平方和二阶变分对角化、$`n\in\{5,6,7,8,9\}`$ 模旋转严格负定（含全局次优的 $`n=5`$ 中心正方形）、$`n=10`$ 精确非旋转零模、$`n=10`$ 显式 `2+8` 两环反例（$`> (113/100)C_{10}`$）与全部 $`n\ge 11`$ 无搜索显式余项改善（合并证得 **全部 $`n\ge 10`$ 中心正多边形非全局极大**），以及全部 $`n\ge 2`$ 共线子类的完整 Stieltjes–Hermite 理论（自动零和/质量 $`n`$、Hermite ODE、IVT 交错证得 $`n`$ 个简单实根、resultant 递推精确判别式与全局锐值 $`R_n = (\prod_{k=1}^n k^k)/(n-1)^{n(n-1)/2}`$，及 $`R_6/C_6 = 2/729`$）。 |
| 一般 $`n`$ 递推、截断指数/库仑桥与双加强薄条带谱容量 | `GeneralNRecurrence`, `GeneralNBounds`, `GeneralNSpectralStrip` | 形式化 `RECURRENCE_PROOF.md`、`general_n_proof.md`、`asymptotics/README.md` 与 `SUBSET_GEOMETRY.md` 核心一般 $`n`$ 定理，并证得 **三项严格加强的有限 $`n`$ / 有限 $`m`$ 新结果**：（1）`GeneralNRecurrence` 给出 $`M_2 = 4, M_3 = 27`$、平面四次边和恒等式、子集质量均值与通用方差下界及取等分类、经 4 点平面 Gram 不可等距导出标准化最大值相邻与跨阶严格单调递减 $`D_n \lt D_{n-1}`$（$`n \ge 4`$），并证明 **新最优区间二次对数常数** `sharpLogQuadConst R = (R - 1 - \log R)/(R - 1)^2`（对全部 $`R > 1`$ 严格优于 $`1/(2R)`$，渐近可达 2 倍更强方差折扣）与封闭形式方差折扣上界；（2）`GeneralNBounds` 从零经复 Gram 矩阵 Schur 降阶证明复 Hadamard 行列式不等式、截断指数严格对数凹恒等式、Vandermonde–Hadamard 上界与唯一全局最优参数 $`\alpha_n^* > 0`$、精确全局库仑–Mordell 能量等价 $`E_n = A_n - \log M_n`$ 及有限 $`n`$ 精确桥接常数双边挟逼 $`-1/4 - 1/(12(n-1)) \le A_n - n^2/2 \le -1/4 - 1/(12n)`$；（3）`GeneralNSpectralStrip` 证明一般 $`n`$ 复稳定矩阵 $`B`$ 的精确平移核 $`B\mathbf{1}=0`$、全复双线性与 $`\ell^2\to\ell^2`$ 算子范数界、局部极大最小平方距 $`2n/(n-1)^2`$、**新边界修剪奇跳望远镜恒等式与上界** $`v_k L - v_k(v_k-1)\delta_0`$、**新 $`\mathbf{1}^\perp`$ 平移核投影二部稳定界**（右端乘以严格小于 1 的因子 $`\sqrt{(1-|I|/n)(1-|J|/n)}`$）、双加强薄条带谱容量定理、无 $`n`$ 微观条带界、共线密度极限 $`a_m/m^3 \to \pi^2/8`$（密度上界 $`\sqrt{2}/\pi`$），以及核内认证的 $`n = 200, m = 20, W = 1/100`$ 三条具体排除（原界 $`L = 27/10`$，加上严格突破原上界 $`2.735 / 2.749`$ 的局部 $`L = 14/5 = 2.80`$ 与全局 $`L = 57/20 = 2.85`$）。 |
| 一般 $`n`$ 多环刚性与旋转阶 Hessian 界 | `RingRigidity` | 形式化 `ring-rigidity/THEOREMS.md` 与 `four-ring-rigidity/THEOREMS.md` 全部主定理：正多边形环自力与 Euler 算子整除判据、不等人口多环至少 3 条严格小于最大人口（Theorem A）、三环驻点必等人口（Theorem 1）、四环唯一最大人口且严格小于其余三环人口和（Theorem B）、三向量等模引理、$`(a,s,s,2s)`$ 排除（Theorem D）、$`(s,s,s,m)`$ 强制倍增律（Theorem E）与子集和障碍（Theorem C）；完整 Hessian Fourier 特征值与一般 $`n`$ 旋转阶界 $`\lfloor m^2/4\rfloor \le 2(n-1+h)`$（Theorem 2）、Gueron–Shafrir 中心正 $`m`$ 边形不稳定性（$`m \ge 10`$）及三环极大构型人口上界。 |
| 连续多环相位、缺额打包与全 $`n`$ 层数界 **（新增）** | `ContinuousPhaseCompatibility` | 形式化 `CONTINUOUS_PHASES.md` 与 `RING_POPULATION.md` 主定理：双环交叉乘积 resultant 与三角分解恒等式、连续相位取等 2-进赋值完整分类与二值 `{0, π}` 相位等价性（Theorem 1）、不相容三角形显式正对数缺额（Theorem 2）与分数/边不重叠三角形打包界、12 点三正方形环精确有理见证（$`\Gamma = 207360000/216002897`$，连续相位超全部 8 组符号相位 2 倍以上）；并直接由 `SubsetDomain` 证明无对称假设的全 $`n`$ 立方预算 $`\sum_{m_l\ge 2} m_l^3 \lt \pi^2 n(n-1)`$ 与通用层数下界 $`K > n/(\pi\sqrt{n-1}) > \sqrt{n}/\pi`$，结合指数人口下界 $`2^{K-1}+4`$ 无条件推出 $`n \ge 4096`$ 不存在相容正规多环全局极大构型。 |
| 十二点候选与 Ward 径向人口 **（新增）** | `TwelveRootData`, `ForceSecant`, `TwelveSecant`, `GaugeRoot`, `TwelveRootBox`, `TwelveSymmetry`, `TwelveShape`, `TwelveCandidate`, `TriangleRigidity`, `SixPointLayer`, `TwelveEquality`, `TwelveRadial`, `TwelveWard`, `TwelveWardCert`, `ExactTwelve`, `TwelvePoint` | 23 坐标中心与 $`2^{-80}`$ 根盒内唯一驻点（距中心 $`\le 2^{-205}`$），识别为四个正三角形轨道且三层半径严格有序、第三谐波支点非零；Vandermonde 与 Newton 恒等式恢复 $`3,3,6`$ 人口与旋转重排唯一轨道；`TwelveWardCert` 核内验证十二点 Ward 核全部 12 块 Gram 正定、精确 4×4 有理对偶解及由 Ward 径向能量直接推出内层恰 3 点（`twelve_inner_population_of_ward_energy`）。 |
| 八点与九点全局解析桥接与等号分类 **（新增）** | `EightNineGlobal` | 形式化一般中心正多边形距离积与 Newton 幂和轨道唯一性（`centeredRegularConfig_distanceProduct`、`sameOrbit_centeredRegular_of_moments`）；完整证明八点必要域 $`D_8`$（$`d > 4/7, u \lt 81/49`$）、$`M_8 = 8^{28}/7^{21}`$ 与非零二三阶矩剩余系统为空（`eight_residual_system_empty`），以及九点完整二阶 Hessian 算子范数界 $`\|A\| \le 4`$（`nine_hessian_opNorm_le_four`）、质量 8 矩与四次恒等式、联合两点必要域 $`D_9`$（`nine_maximizer_pair_in_domain9`）与 $`M_9 = 9^{36}/8^{28}`$ 唯一轨道（保留 Ji–Xu–Yu 署名；仅连续三变量核不等式为 `EightKernelData` / `NineKernelData` 的显式前提）。 |
| 具体无参锐核组装与完整内层双根盒桥接 **（更新）** | `TwelveKernel`, `TenKernel`, `TwelveInnerBridge`, `TwelveInnerNegInit`, `TwelveInnerNegCover0..3`, `TwelveInnerNegLocal13Shift`, `TwelveInnerNegLocal13`, `TwelveInnerNegBridge`, `TenSharpKernel` | `TwelveKernel` / `TenKernel` 将存档正定矩阵盒接入具体分块特征并导出 `isolated_sharp_of_kernel_bound` / `sharp_ten_of_kernel_bound`；`TwelveInnerBridge` 与 `TwelveInnerNeg*` 在核内端到端消去十二点 **全部两个内层有符号根盒（共 7,634 节点 + 接触盒 13 `n`）**：含 `1.txt`（39 节点，$`t \ge 0`$）及 `0.txt`（全部 7,595 个 SWAR 节点，$`t \le 0`$，67 个并行 chunk 跨 4 分片）与接触盒 13 `n` 的 20 片 96-bit `DyadicBall` Taylor 平移、对称上三角 $`W_{13}`$ 预条件 Hessian 区间包络及自动 $`u \leftrightarrow v`$ 对称闭合；`TenSharpKernel` 直接由 `seed.json`、`TenContactCert` 与 `isolatedParameters` 构造十点无自由参数锐核 `TenSharpKernel.sharpKernel` 并证明候选特征求和为零。 |
| 矩阵区间正定性 | `GramCertificate`, `GramData`, `GramReplay` | 十点 12 个 Gram 块 + 2 个二阶变分块、十二点 12 个 Gram 块：核内验证三角合同变换的严格对角优势，推出区间内全部实对称矩阵严格正定。 |
| 44×44 接触线性系统与无参总装 **（更新）** | `IntervalLinear`, `TwelveContactCert`, `TenContactCert`, `SharpMaster` | `IntervalLinear` 提供预条件 $`\ell_\infty`$ 区间线性系统存在唯一性（`IsUnit M.det`）与 $`O(m^3)`$ 纯 `List ℤ` 核内快速验证器 `FastDyadicLinearCert`；`TwelveContactCert` 与 `TenContactCert` 在 Lean 核内直接验收两案 44×44 接触修正系统（解误差 $`\le 2^{-112}`$）及全部 12 + 14 块修正矩阵正定性；`SharpMaster` 将 `TwelveInnerBridge` / `TwelveInnerNegBridge` 与 `TenSharpKernel` 接入双案无自由参数端到端总装定理 `twelve_sharp_master`（核内自动消去全部两个内层根盒 `idx = 0, 1`）与 `ten_sharp_master`。 |
| 全 29 局部接触盒与域桥接 | `LocalContact`, `TwelveLocalBoxes`, `TenLocalBoxes`, `TwelveDomainBridge`, `TenDomainBridge`, `TenRadial` | `LocalContact` 证明局部三次对数上界、精确 2×2 / 3×3 有理区间 LDLᵀ 正定性认证及三类接触盒定理；`TwelveLocalBoxes`（14 盒）与 `TenLocalBoxes`（15 盒，含 12 个 3×3 内部盒与 3 个 2×2 边界盒及 $`G_t > 0`$）核内认证两案全部 29 个局部接触盒；`TenRadial` 通过 6×6 径向 Gram 与一维六次 Bernstein 覆盖证明十点内层恰 2 点、外层 8 点；`TwelveDomainBridge` 与 `TenDomainBridge` 桥接必要域、精确六类点对根盒与十点无序点对计数 $`(1, 16, 8, 8, 8, 4)`$。 |
| 覆盖规则、位打包 SWAR 引擎与扩展回放 **（更新）** | `BoxReplay`, `Cover`, `RationalLog`, `BernsteinTransform`, `BernsteinSplit`, `BernsteinInit`, `BernsteinLeaf`, `GridBernsteinReplay`, `ExtendedReplay`, `PackedSWAR` | 幂基到张量 Bernstein 精确转换、中点二分与向下舍入、奇次有理级数对数包络；`ExtendedReplay` 完整支持全部五类覆盖动作（`P`、`A`、`Q`、`a..n`、`0/1/2`）与十点清分母三次叶；**`PackedSWAR`** 实现通用位打包 SWAR（SIMD Within A Register）三维张量 Bernstein 核内高速回放引擎，提供三轴二分、Gram 剪枝、96-bit 对数上界、局部接触盒委派、三阶段根盒初始化与并行路径分区组合定理（`swarPartition_root_sound`）。 |
| 十二点已有子树回放 | `TwelveInnerCover`, `TwelveInnerPolynomial`, `InnerCoverData`, `InnerCoverChecks`, `InnerInitData`, `InnerInitChecks` | 核验存档 `1.txt` 的 39 个节点前序覆盖与 500 个初始 Bernstein 系数的三次坐标变换、向下舍入及高次省略项下界，并衔接到有理幂基多项式比较。 |

---

## 全域证书的形式化边界与后续工作

两案的无自由参数端到端总装定理 `twelve_sharp_master` 与 `ten_sharp_master`（`SharpMaster`）以及八/九点解析总装 `EightNineGlobal` 已将全部解析结构、二阶 Schwarz 删点锐必要域、十点八外点径向离散与外层恢复、一般 $`n`$ 严格递减/最优方差折扣/复 Hadamard–截断指数–库仑桥/双加强薄条带谱容量/锐化微观与边缘覆盖/指数级 Carathéodory 子集矩裕度/径向 CDF 与厚环排除/中心正多边形完整稳定谱与全 $`n \ge 10`$ 全局次优/共线 Hermite 精确极大值（`GeneralNRecurrence`、`GeneralNBounds`、`GeneralNSpectralStrip`、`GeneralNCovering`、`GeneralNSubsetMargin`、`GeneralNCenteredPolygon`）、一般 $`n`$ 多环刚性与连续相位/层数界、八/九点必要域（含九点完整 $`\|A\| \le 4`$）与唯一正多边形轨道、44×44 接触系统、38 块 Gram/变分矩阵正定性（双案接触核 26 块 + 十二点 Ward 核 12 块）、**十二点全部两个内层根盒端到端桥接（`0.txt` 全 7,595 个 SWAR 节点 + 接触盒 13 `n` 与 `1.txt` 39 节点，共 7,634 节点）**、两案全部 29 个局部接触盒、精确径向内层人口、几何角循环与零和修正直接打通，目前仅保留以下显式前提：

1. **其余大规模非接触覆盖树与接触方程衔接**：十二点 728,050 节点完整覆盖树中除已端到端消去的全部 7,634 个内层节点（根盒 `0, 1` 及接触盒 13）外的其余 4 个有符号根盒（`idx ∈ {2, 3, 4, 5}`）与接触盒 13 的三条精确驻点接触方程；十点 50,267 节点覆盖树中除全 15 局部接触盒外的其余非接触数值叶子；以及八/九点在必要域 $`D_8, D_9`$ 上的连续三变量核不等式（由 `PackedSWAR` 与 `ExtendedReplay` 支撑后续分片导入）。
2. **径向禁区覆盖树的数值衔接**：把两案具体的二维/三维径向禁区覆盖树（如十二点 99,603 节点与十点 96,752 节点行覆盖树）接入 `TwelveWardCert` / `TwelveRadial` 与 `TenRadial` 的输入前提。

在全部有限数值叶子完成 Lean 回放之前，两案的完整全局锐界与唯一性由论文与纯 Python 标准库精确验收器给出。 [十点全域证明](../studies/ten-point-sharp-contacts/README.md) · [十二点全域证明](../studies/twelve-point-sharp-global/README.md)

---

## 数据生成工具

- `tools/generate_root_data.py`、`tools/generate_gram_data.py` 与 `tools/generate_twelve_root_data.py` 从仓库既有证书生成 `RootData.lean`、`GramData.lean` 和 `TwelveRootData.lean`，Lean 构建时独立重新检查所有矩阵区间、逐对割线包络与压缩行和。
- `tools/generate_inner_cover.py` 生成 `InnerCoverData.lean`、`InnerCoverChecks.lean`（`--checks`）与 `InnerInitData.lean`（`--initial`），将整数控制检查拆分为独立定理以控制核内回放内存。
- `tools/generate_contact_cert.py`、`tools/generate_local_boxes.py`、`tools/generate_ten_local_boxes.py`、`tools/generate_ten_radial.py`、`tools/generate_twelve_ward_cert.py`、`tools/generate_twelve_inner_bridge.py`、`tools/generate_twelve_inner_neg.py`、`tools/generate_twelve_local13.py` 与 `tools/generate_ten_sharp_kernel.py` 从两案冻结证书生成 `TwelveContactCert.lean`、`TenContactCert.lean`、`TwelveLocalBoxes.lean`、`TenLocalBoxes.lean`、`TenRadial.lean`、`TwelveWardCert.lean`、`TwelveInnerBridge.lean`、`TwelveInnerNegInit.lean`、`TwelveInnerNegCover0..3.lean`、`TwelveInnerNegLocal13Shift.lean`、`TwelveInnerNegLocal13.lean`、`TwelveInnerNegBridge.lean` 与 `TenSharpKernel.lean`，构建时由 Lean 核独立重新验证全部线性系统、38 块 Gram/变分矩阵、29 个局部接触盒、一维六次 Bernstein 覆盖、Ward 对偶径向解、96-bit 内层桥接展开、全 7,595 节点 `0.txt` 位打包 SWAR 覆盖树、接触盒 13 `n` 20 片中心化 Taylor/Hessian 区间包络及双案无自由参数锐核组装。
