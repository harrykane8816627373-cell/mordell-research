# 仓库整理与状态约定

更新于 **2026-12-28**。 [证明状态](../studies/configuration-bounds/PROOF_STATUS.md) · [研究索引](RESEARCH_INDEX.md) · [构型图册](index.html)

## 2026-12-28 二十五点的短边转角与多边变化

[方向证明](../studies/twenty-five-point/DIRECTIONS.md)用两个正定二次型控制四次余项。若有不同的全局最大轨道，至少一条长度小于 .804 的模板边转过的角度超过 .100 弧度。在短于 1.044 的边中，至少两条向量变化超过 .0785，至少三条超过 .0635。无需另加最大变化不超过 .130 的条件。[重放报告](../studies/twenty-five-point/direction_report.json)记录 65,536 个相位叶子与 2,942,370 个标量节点。计算机辅助证明稿待独立复核。全局最优性与唯一性仍开放。[中英文图册](index.html#n25)增加三档模板边长切换。

## 2026-12-28 二十五点的短边加权和

[新证明](../studies/twenty-five-point/EXCESS.md)把模板边长度阈值降至 1.044，把最大短边变化的下界提高至 .1025，并得到超过 16.1% 的相对变化。若最大变化不超过 .110，至少四条短边的变化超过 .0865。[验证报告](../studies/twenty-five-point/vector_report.json)包含 65,536 个相位叶子和 2,181,120 个标量节点。固定 0、8、22 三点并加入三点受力方程后，七份平方和的公共仿射下界仍遇到三样本障碍。加权不等式排除了这三个样本。全局最优性及唯一性仍待证明。[中英文图册](index.html#n25)已更新短边图和条数表，候选坐标不变。

## 2026-12-27 二十五点的傅里叶平方和与短边向量

[新增证明](../studies/twenty-five-point/VECTORS.md)得到 $`1\le M_{25}/\Delta(Z_*)\lt 1.00866`$。其他可能的全局最大轨道须满足 $`.160\lt D\lt .449`$，且至少有一条短于 1.059 的模板边的向量变化范数在 $`(.0965,.309)`$ 内。[点对报告](../studies/twenty-five-point/refinement_report.json)记录 4,797,631 个点对节点。[向量报告](../studies/twenty-five-point/vector_report.json)还验证了 22 到 0 的单侧投影界和另一条边上的仿射下界局限。全局最优性与唯一性待证，计算机辅助证明稿待独立复核。[中英文图册](index.html#n25)已单列候选，共 24 个构型、324 个点。Lean 统计不变。

## 2026-12-26 二十四点的全局最优性与唯一性

[二十四点专题](../studies/twenty-four-point/README.md)给出 $M_{24}\approx4.700526336238726\cdot10^{44}$。极值构型分为 $2+8+14$ 三组，有十二对对径点、八个半径和两条镜轴。在整体旋转和重排下唯一。

[计算机辅助证明稿](../studies/twenty-four-point/SEPARATION.md)不预设对称性。若存在另一条最大轨道，傅里叶平方和与位移平方的加权和 $J$ 必须小于 $.00703$。同一条短边的转向与伸缩限制结合 Ward 恒等式却给出 $J>.00710$。[整数重放](../studies/twenty-four-point/separation_report.json)覆盖 57,304 个情形，零未决。待独立复核，尚未在 Lean 中形式化。[中英文图册](index.html#n24)当时收录二至二十四点，共 23 个构型、299 个点。

## 2026-12-21 二十三点计算机辅助证明稿

[二十三点专题](../studies/twenty-three-point/README.md)给出原点加八内十四外构型的全局锐界和唯一性。内外两组都不是正多边形，共有十一对对径点和两条镜轴。[重放报告](../studies/twenty-three-point/verification_report.json)覆盖 310 个初始区域、4,811,532 个节点，零未决。待独立复核，Lean 统计未变。[图册](index.html#n23)与[坐标表](configurations.csv)现覆盖二至二十三点，共 275 个点。

## 2026-12-20 二十五点的全局必要条件

[二十五点专题](../studies/twenty-five-point/README.md)证明任一全局最大点必须按 $3+8+14$ 分布，并给出候选的乘积比界及邻域排除。[证书重放](../studies/twenty-five-point/verification_report.json)未覆盖同分组下所有可能的相对角度。尚未得到全局锐值与唯一取等轨道，当时图册和 Lean 统计保持原范围。

## 2026-12-20 旋转对称分类与失稳阈值

[三组正多边形与原点](../studies/three-k-plus-one/README.md)给出 $n=3k+1$ 时具有 $k$ 重旋转对称的类内最优解分类。二十五点的八重对称最优解严格局部极大且全局次优，$k\ge9$ 时这一族失稳。[报告](../studies/three-k-plus-one/verification_report.json)另核验二十五点、四十六点两条自由局部极大轨道的精确反射对称性。待独立复核，未纳入 Lean 统计。当时全局极值图册截至二十二点。

## 2026-12-20 二十二点计算机辅助证明稿

[二十二点研究](../studies/twenty-two-point-global/README.md)给出原点与三个同心正七边形的全局最优性与唯一性论证。[验证报告](../studies/twenty-two-point-global/verification_report.json)记录 161 个根域、1,847,629 个细分节点，未决数为零。256 个相位区间中，215 个由目标差排除，其余 41 个归入唯一性邻域。待独立复核，未计入 Lean 统计。中英文[图册](index.html#n22)与[坐标表](configurations.csv)现覆盖二至二十二点，共 252 个点。

## 2026-12-20 二十一点计算机辅助证明稿

[二十一点研究](../studies/twenty-one-point-global/README.md)给出一近心、七中、十三外构型的全局最优性与唯一性论证。[验证报告](../studies/twenty-one-point-global/verification_report.json)记录 145 个根域、1,584,509 个细分节点，未决数为零。曲率和相位转矩分别在 192 和 1,000 个区间上验证。待独立复核，未计入 Lean 统计。中英文[图册](index.html#n21)与[坐标表](configurations.csv)当时覆盖二至二十一点，共 230 个点。

## 2026-12-19 二十点计算机辅助证明稿

[二十点研究](../studies/twenty-point-global/README.md)给出一近心、六中、十三外构型的全局最优性与唯一性论证。[验证报告](../studies/twenty-point-global/verification_report.json)记录 236 个根域、2,551,058 个细分节点，两条相位曲线各用 192 个区间验证曲率，未决数为零。待独立复核，未计入 Lean 统计。中英文[图册](index.html#n20)与[坐标表](configurations.csv)当时覆盖二至二十点，共 209 个点。

## 2026-12-19 十九点计算机辅助证明稿

[十九点研究](../studies/nineteen-point-global/README.md)给出原点和三个正六边形的全局最优性与唯一性论证。[验证报告](../studies/nineteen-point-global/verification_report.json)记录 960,212 个细分节点、256 个相位区间，未决数为零。待独立复核，未计入 Lean 统计。中英文[图册](index.html#n19)与[坐标表](configurations.csv)当时覆盖二至十九点，共 189 个点。

## 2026-12-19 十八点计算机辅助证明稿

[十八点研究](../studies/eighteen-point-global/README.md)给出一近心、六中、十一外构型的全局最优性与唯一性论证。[验证报告](../studies/eighteen-point-global/verification_report.json)记录 1,221,253 个节点，未决数为零。待独立复核，未计入 Lean 统计。中英文[图册](index.html)与[坐标表](configurations.csv)当时覆盖二至十八点，共 170 个点。

## 2026-12-19 十七点计算机辅助证明稿

[十七点研究](../studies/seventeen-point-global/README.md)包含候选搜索、两个驻点的严格根盒、全局最优性与唯一性论证及[验证报告](../studies/seventeen-point-global/verification_report.json)。该稿待独立复核，未计入 Lean 统计。中英文[图册](index.html)与[坐标表](configurations.csv)当时覆盖二至十七点，共 152 个点。

## 2026-12-19 十四至十六点英文预印本与双语构型图册

- [十四点第 1 版](https://doi.org/10.5281/zenodo.25393356)给出四内十外 $D_2$ 构型的全局锐界与唯一性论证（349,800 节点，256 个曲率区间）。[论文、独立验证包与 SHA-256](../studies/fourteen-point-global/manuscript/README.md)
- [十五点第 1 版](https://doi.org/10.5281/zenodo.25393453)区分两个接近的四内十一外驻点并给出全局锐界与唯一性论证（563,213 节点，192 个曲率区间）。[论文、独立验证包与 SHA-256](../studies/fifteen-point-global/manuscript/README.md)
- [十六点第 1 版](https://doi.org/10.5281/zenodo.25393491)给出五内十一外异侧轴向驻点的全局锐界与唯一性论证（507,762 节点，192 个曲率区间）。[论文、独立验证包与 SHA-256](../studies/sixteen-point-global/manuscript/README.md)

三篇英文预印本（作者 Fengcan Jiang，西安交通大学 / Xi'an Jiaotong University）及其独立验证包均已发布至 Zenodo 并同步入库，待独立复核，未纳入下述 Lean 形式化统计。[静态图册](index.html)当时已显示二至十六点的中英文说明和各点数的构型，提供[坐标表](configurations.csv)与[数据来源](CONFIGURATIONS.md)。此前交互门户的记录保留在下方历史条目中。

## 2026-12-17 一般 n 微观/边缘覆盖、Carathéodory 裕度、径向 CDF 与中心正多边形/共线 Hermite 形式化（88 → 91 模块，364 条公理审计定理）

- **锐化微观与边缘覆盖及圆盘人口界（`GeneralNCovering`）**：完整形式化 `MICROSCOPIC_COVERING.md` 与 `EDGE_COVERING.md` 的 Lagrange–Fekete 高斯插值与 Poisson 尾部界，并证得两项严格加强新结果：（a）Cauchy–Schwarz + Poisson–Markov **新相干高斯采样界** $`\sqrt{n(n-1)/2}\cdot\sqrt{\tau}`$（通用省 $`\sqrt{2}`$ 因子）；（b）基于对径 $`\cosh(2\langle y, v\rangle) \ge 1 + 2\langle y, v\rangle^2`$ 与极坐标 Lebesgue 积分的 **精确对称圆盘均值高斯尾界**（$`R=3`$ 处比旧界紧超 100 倍）。由此将单位盘覆盖从 $`6/\sqrt{n-1}`$（$`n\ge 64`$）锐化至 **$`(17/5)/\sqrt{n-1}`$（全部 $`n\ge 55`$，降 43.3%）** 与 $`4/\sqrt{n-1}`$（$`n\ge 39`$），将全闭背景盘覆盖在三项参数上全面超越原界（$`6\to 18/5, 8n\to 2n, n\ge 64\to n\ge 14`$），并将微观单位圆盘人口密度下界提升超 3.11 倍。
- **指数级更强 Carathéodory 子集矩裕度与有效径向 CDF / 厚环排除（`GeneralNSubsetMargin`）**：通过有限移位单位根纯初等证明锐常数 $`1/2`$ 导数下界与离散 Carathéodory 系数界 $`\|c_k\|\le 2(1-\operatorname{Re}f(0))\le 4\operatorname{Re}f'(1)`$，导出新通用子集矩正裕度 `caratheodorySubsetMargin n m`，并证明它对**每一对** $`2\le m\lt n`$ 严格大于 `SUBSET_PROOF.md` §3 的 Parseval 裕度 `parsevalSubsetMargin n m`（$`(3,2)`$ 处强 $`>2.34\times`$，一般指数级强 $`\sim B^{m(n-m)/2}`$ 倍）；同时完整形式化 `radial_audit.md` §§2–6 的立方径向 CDF 能量界、全尺度修正经验平方半径 CDF 界、四次中心空洞 $`O(n^{-1/4})`$ 界、有理空单元证书与 $`n\ge 100`$ 厚环排除。
- **中心正多边形完整二阶稳定谱、全 $`n\ge 10`$ 全局次优构造与共线 Hermite 精确极大值（`GeneralNCenteredPolygon`）**：完整形式化 `general_n_proof.md` §§5–8：中心正 $`m`$ 边形精确值 $`C_n`$、驻定性、全空间正交 Fourier–中心平移平方和二阶变分对角化、$`n\in\{5,6,7,8,9\}`$ 模旋转严格负定（含全局次优 $`n=5`$ 对比）、$`n=10`$ 精确非旋转零模与 `2+8` 两环反例（$`> (113/100)C_{10}`$）、全部 $`n\ge 11`$ 显式无搜索余项改善（统一推出 **全 $`n\ge 10`$ 非全局极大**），以及全部 $`n\ge 2`$ 共线子类精确最大 $`R_n = (\prod_{k=1}^n k^k)/(n-1)^{n(n-1)/2}`$（自动零和/质量 $`n`$、Hermite ODE、一阶全局严格凹上界、IVT 交错实根、resultant 判别式递推及 $`R_6/C_6 = 2/729`$）。
- **全库构建与清单同步**：全量 91 模块、364 条公理审计定理零错误、零警告、零 `sorry`、仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`；仅同步更新 `studies/configuration-bounds/source_manifest.json` 中 `PROOF_STATUS.md` 的绑定，全部冻结证书与历史快照原字节零改动。

## 2026-12-16 一般 n 形式化与三项严格加强推进（85 → 88 模块，296 条公理审计定理）

- **一般 $`n`$ 递推、子集方差恒等式与新最优二次对数折扣（`GeneralNRecurrence`）**：形式化 `RECURRENCE_PROOF.md` 与 `general_n_proof.md` 的精确 $`n=2, 3`$ 锐值（$`M_2 = 4, M_3 = 27`$）、平面四次边和恒等式、子集质量均值与通用方差下界及取等分类；经 4 点平面 Gram 不可等距证明标准化最大值相邻与跨阶严格单调递减 $`D_n \lt D_{n-1}`$（$`n \ge 4`$）；并新证最优区间二次对数常数 `sharpLogQuadConst R = (R - 1 - \log R) / (R - 1)^2`（对全部 $`R > 1`$ 严格强于既有 $`1/(2R)`$，渐近最高提供 2 倍方差折扣）及封闭形式方差折扣上界。
- **一般 $`n`$ 复 Hadamard、截断指数与精确库仑–Mordell 桥（`GeneralNBounds`）**：从零经矩形复 Gram 矩阵一步 Schur 降阶证明复 Hadamard 行列式不等式，完整形式化截断指数严格对数凹恒等式、一般 $`n`$ Vandermonde–Hadamard 上界、唯一全局最优参数 $`\alpha_n^* > 0`$、精确全局库仑–Mordell 能量等价 $`E_n = A_n - \log M_n`$，以及精确有限 $`n`$ 桥接常数双边挟逼 $`-1/4 - 1/(12(n-1)) \le A_n - n^2/2 \le -1/4 - 1/(12n)`$（所有 $`n \ge 2`$）。
- **一般 $`n`$ 复稳定矩阵与双加强薄条带谱容量定理（`GeneralNSpectralStrip`）**：证明一般 $`n`$ 复稳定矩阵 $`B`$ 的精确平移核 $`B\mathbf{1}=0`$、全复二次/双线性/$`\ell^2\to\ell^2`$ 算子范数界与局部极大最小平方距 $`2n/(n-1)^2`$；在 `SUBSET_GEOMETRY.md` Theorem 1 基础上从左右两端同时提出严格加强——左端为 **新边界修剪奇跳望远镜恒等式与上界** $`v_k L - v_k(v_k-1)\delta_0`$，右端为 **新 $`\mathbf{1}^\perp`$ 平移核投影二部稳定界**（乘以严格小于 1 的因子 $`\sqrt{(1-|I|/n)(1-|J|/n)}`$）；同时形式化无 $`n`$ 微观条带界、共线长度下界、Mathlib 精确极限 $`a_m/m^3 \to \pi^2/8`$（导出共线密度上界 $`\sqrt{2}/\pi`$），并在核内认证 $`n = 200, m = 20, W = 1/100`$ 的三条具体排除（既有 $`L = 27/10 = 2.70`$，加上严格突破旧理论天花板 $`2.735 / 2.749`$ 的局部 $`L = 14/5 = 2.80`$ 与全局 $`L = 57/20 = 2.85`$）。
- **全库构建与清单同步**：全量 88 模块、296 条公理审计定理零错误、零警告、零 `sorry`、仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`；仅同步更新 `studies/configuration-bounds/source_manifest.json` 中 `PROOF_STATUS.md` 的绑定，全部冻结证书与历史快照原字节零改动。

## 2026-12-15 Lean 4 形式化推进（75 → 85 模块，234 条公理审计定理）

- **通用位打包 SWAR 3D Bernstein 核内引擎（`PackedSWAR`）**：在 Lean 核内构建基于位打包整数（SWAR / SIMD Within A Register）的三维张量 Bernstein 覆盖回放引擎，证明三轴中点二分 `swarSplitAxis_sound`、Gram 剪枝 `swarPrune_sound`、96-bit 对数上界 `swarDominates_sound`、局部接触盒委派、三阶段根盒初始化 `swarEnvelope_of_threeStage` 及并行路径分区组合定理 `swarPartition_root_sound`。
- **十二点全内层双根盒端到端核内闭环（`TwelveInnerNegInit`、`TwelveInnerNegCover0..3`、`TwelveInnerNegLocal13Shift`、`TwelveInnerNegLocal13`、`TwelveInnerNegBridge`、`SharpMaster`）**：核内完整回放十二点有符号根盒 0（`0.txt`，全部 **7,595** 个 SWAR 节点，67 个并行 chunk 跨 4 分片）并完成接触盒 13（`n`）的 20 片 96-bit `DyadicBall` 中心化 Taylor 平移、对称上三角 $`W_{13}`$ 预条件 Hessian 区间包络（严格落入 `TwelveLocalBoxes.interiorHessianCert 12`）与自动 $`u \leftrightarrow v`$ 对称闭合，接入 `SharpMaster.twelve_sharp_master` 后两座内层有符号根盒（`0.txt` 7,595 节点 + 接触盒 13 与 `1.txt` 39 节点，共 **7,634** 个内层节点）均已在 Lean 核内端到端消去。
- **八点与九点全局解析桥接与等号分类（`EightNineGlobal`）**：完整形式化一般中心正多边形距离积与 Newton 幂和轨道唯一性、八点必要域 $`D_8`$ 与 $`M_8 = 8^{28}/7^{21}`$ 及非零矩剩余系统排空，以及九点完整二阶 Hessian 算子范数界 $`\|A\| \le 4`$、质量 8 矩/四次恒等式/半径上端、联合两点必要域 $`D_9`$ 与 $`M_9 = 9^{36}/8^{28}`$ 唯一轨道（保留 Ji–Xu–Yu 原作者署名）。
- **全库构建与清单同步**：全量 85 模块、234 条公理审计定理零错误、零警告、零 `sorry`、仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`；仅同步更新 `studies/configuration-bounds/source_manifest.json` 中 `PROOF_STATUS.md` 的绑定，全部冻结证书与历史快照原字节零改动。

## 2026-12-13 十三点与十一点预印本

- [十三点第 1 版](https://doi.org/10.5281/zenodo.25140902)给出四内九外构型的全局锐界与唯一性论证。[论文、独立验证包与 SHA-256](../studies/thirteen-point-global/manuscript/README.md)
- [十一点第 1 版](https://doi.org/10.5281/zenodo.25128607)给出三内八外构型的全局锐界与唯一性论证。[论文、独立验证包与 SHA-256](../studies/eleven-point-global/manuscript/README.md)

两篇计算机辅助证明均待独立复核，尚未完成 Lean 形式化。[复核命令与环境要求](REPRODUCING.md#十三点全局锐界与唯一性)

## 2026-12-06 – 12-07 仓库界面整理与 Lean 形式化推进

- **根目录结构瘦身（99 → 5 个一级目录）**：先以 Git Tag `archive-flat-layout-2026-12-06` 永久锁定原扁平根目录快照，再将 96 个研究与证书目录作为整体平级迁入 [`studies/`](../studies/README.md) 并新增 [`papers/README.md`](../papers/README.md)，根目录仅保留 `docs/`、`formalization/`、`papers/`、`scripts/`、`studies/` 5 个目录；平级迁移 100% 保留了全部 108 份冻结 SHA-256 清单与 377 个验证脚本原字节，并同步更新了根级脚本、工具生成器与文档链接。
- **双语交互式门户与 GitHub 数学公式修复**：升级零构建静态门户 [`docs/index.html`](index.html)（含 `docs/.nojekyll` 支持 GitHub Pages），提供中英双语切换、n = 3–10、12 最优构型交互式 SVG 与点对距离/接触类谱柱状图双向联动、75 模块 Lean 4.28.0 看板、论文与一键复现命令以及分组手风琴式全目录即时检索；同时修复 `README.md` 及维护文档中 GitHub Markdown 公式渲染问题（`\lt` 转义与 GitHub 官方行内公式语法）。
- **Lean 4 形式化新增 23 个模块（52 → 75 模块，205 条公理审计定理）**：完成 `SubsetDomain`、`SecondOrderSchwarz`（一般二阶 Schwarz 交互多项式不等式、十点/十二点精确整数见证下界及删 1/2 点锐必要域）、`TenOuterCycle`、`TenRadialDispersion`（十点八外点径向离散完整解析证明：L¹ > 1/25、最大偏差 > 1/200、L² > 1/5000、跨度 > 1/100）、`TenOuterRecovery`（十点八外点精确恢复两内点及 `B > 77/5`、扰动界、`O(2)` 对称延拓及六外力 + 四全局矩 Vandermonde 等价性）、`RingRigidity`（三环人口刚性、四环代数与子集和障碍、完整 Hessian 旋转阶界与 Gueron–Shafrir 不稳定性 `m ≥ 10`）、`ContinuousPhaseCompatibility`（连续多环 2-进相位取等完整分类、不相容三角形对数缺额分数打包界、12 点三正方形环精确有理见证，以及无对称假设的全 `n` 通用层数下界 `K > n/(π√(n-1)) > √n/π` 与 `n ≥ 4096` 相容多环全局最优排除）、`TwelveKernel`、`TenKernel`、`LocalContact`（含 2×2/3×3 区间 LDLᵀ）、`ExtendedReplay`、`IntervalLinear`（含 $`O(m^3)`$ 列表快速核内验证器）、`TwelveWardCert`（十二点 Ward 核全部 12 块 Gram 正定、4×4 精确对偶解及由 Ward 能量直接推出内层恰 3 点）、`TwelveContactCert` 与 `TenContactCert`（双案 44×44 接触修正线性系统非奇异、`2⁻¹¹²` 解包络及全部 12+14 块修正矩阵正定）、`TwelveInnerBridge`（十二点无自由参数 `sharpKernel` 的 96-bit 谐波展开与 66 对分裂对数界，端到端消去 `1.txt` 正夹角内层根盒 1）、`TenSharpKernel`（十点无自由参数具体锐核 `sharpKernel` 组装）、`TwelveLocalBoxes` 与 `TenLocalBoxes`（两案全部 14+15 = 29 个局部接触盒区间 LDLᵀ 与 `G_t > 0` 认证）、`TenRadial`（十点 6×6 径向 Gram 与一维六次 Bernstein 覆盖证明精确内层 2 点）、`TwelveDomainBridge` 与 `TenDomainBridge`（六类精确点对根盒与十点精确计数 `(1,16,8,8,8,4)`）以及 `SharpMaster`（两案无自由参数端到端总装定理 `twelve_sharp_master` / `ten_sharp_master`），全库零 `sorry`、仅依赖标准公理。
- **冻结清单同步**：按既有约定保持全部历史证书、历史 ZIP 与冻结报告原字节不变，仅同步更新 `studies/configuration-bounds/source_manifest.json` 中 `PROOF_STATUS.md` 的长度、SHA-256 与 `git_blob_sha`。

## 十点与十二点论文归档

十点全局锐界与唯一性已完成，英文预印本第 1 版由 Zenodo 归档。GitHub 的论文目录保存 PDF、LaTeX、引用格式与复现命令。 [十点论文目录](../studies/ten-point-sharp-contacts/manuscript/README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24537890)

十点和十二点论文分别引用固定的证书提交。仓库首页和 GitHub About 提供当前结果入口，研究索引保留各阶段的上界与局部证书。历史 Releases 记录发布时的证明范围。 [十二点论文目录](../studies/twelve-point-sharp-global/manuscript/README.md) · [历史发布](https://github.com/harrykane8816627373-cell/mordell-research/releases)

## 2026-11-04 整理记录

### 远程核对

整理基于 `main` 的 `5ad6b78d38a25cafe42a26541b19fabd4879194b`。核对时远程只有 `main`，没有其他分支、PR 或 Issue，因此没有可据此合并或删除的远程对象。新的证明与研究通过一次可审阅的更新接入。

### 本次整理

- 首页改为点数、定理和复现入口，撤下“八点全局锐界仍开放”的当前状态表述。整理前完整叙述保存在[首页历史快照](HISTORY_2026-11-04.md)，原字节仍可按原提交查阅。
- 八点全域核的已验收完整覆盖，与历史坐标树的未决盒分开说明。新的全局定理不改写旧树的执行范围。
- 九点文献定理、上游授权代码、解析必要域、实际完整重放分别记录于[九点专题](../studies/nine-point-global/README.md)。本项目自己的成果与外部作者的定理保留准确归属。
- 一般点数的连续相位相容性、环对缺额及可复算研究见[结构专题](../studies/general-structure/README.md)。有限族中的最优不自动升级为全部构型的最优。

### 固定材料与当前网页

历史 ZIP、原始主稿、精确输入、冻结报告及其清单保持原字节。`configuration-bounds/source_manifest.json` 中只有当前网页 `PROOF_STATUS.md` 的绑定随状态更新，历史 `status_updates.zip` 与 `status_update_manifest.json` 不重写。

一些受固定输入清单约束的旧证明页，仍在结尾使用“全八点锐界开放”等当时措辞。应按其日期和局部方法理解；当前结论统一由首页和状态表覆盖。这些记录包括：

|历史主题|当时的范围|
|---|---|
|[八点局部能量](../studies/eight-point/ENERGY_BASIN.md)、[矩管域](../studies/eight-point/MOMENT_TUBE.md)|只证明候选附近的目标值排除|
|[局部力方程续算](../studies/joint-refinement/NOV4_PROGRESS.md)、[力方程接合](../studies/joint-refinement/FORCE_CLOSURES.md)|保存未完成的坐标覆盖森林|
|[有限构型结果](../studies/configuration-bounds/FINITE_N_RESULTS.md)、[原稿复核](../studies/source-review/REVIEW.md)|阶段性下界、来源核对与当时的开放问题|
|[径向层数](../studies/radial-angular/RADIAL_LAYERS.md)、[局部能量](../studies/collective-stability/LOCAL_ENERGY.md)、[角向上界](../studies/joint-bounds/ANGULAR_PROOF.md)|一般 n 必要条件或上界，各自不提供八点全域证明|
|[有效层数](../studies/population-transport/EFFECTIVE_LAYERS.md)、[径向运输](../studies/population-transport/RADIAL_TRANSPORT.md)、[微观覆盖](../studies/distribution-geometry/MICROSCOPIC_COVERING.md)|结构定理与尺度条件，其数学结论继续有效|

不应为了消除历史措辞而改写已冻结证书的哈希。后续若修订某项数学证明，需新建版本、更新绑定并重新运行相应验证。

### 整理后的核验

本次实际运行 `python -B -S -O configuration-bounds/verify_all.py` 通过：34 份当前输入绑定、6 份历史状态快照、6 个构型专题入口，以及 n=2…30 的 29 项完整旧下界基线。程序生成的计时报告在检查后恢复历史原字节，避免把既有报告的日期与本次运行混在一起；当前网页绑定随后单独复核。九点和结构专题接入后，当前中央导航检查通过：8页、249个本地链接全部存在且位于仓库内。

### 后续研究的接受标准

n≥10 的改进构型可用整数或有理坐标直接认证下界；全局锐界需要覆盖所有构型的解析不等式或完整穷尽。规则环族的相位最优、力残差为零或 Hessian 必要条件只承担各自作用，不替代全局证明。精确一般 n 锐值、所有最优构型、精确渐近常数与微观晶格结晶仍是开放研究目标。
