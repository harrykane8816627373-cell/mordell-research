# Mordell 距离乘积研究 · Mordell Distance Product Research

[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0_%C2%B7_91_Modules_%C2%B7_0_sorry-0f766e?style=flat-square)](formalization/README.md)
[![n = 16 DOI](https://img.shields.io/badge/n%3D16_DOI-10.5281%2Fzenodo.25393491-1d4ed8?style=flat-square)](https://doi.org/10.5281/zenodo.25393491)
[![n = 15 DOI](https://img.shields.io/badge/n%3D15_DOI-10.5281%2Fzenodo.25393453-1d4ed8?style=flat-square)](https://doi.org/10.5281/zenodo.25393453)
[![n = 14 DOI](https://img.shields.io/badge/n%3D14_DOI-10.5281%2Fzenodo.25393356-1d4ed8?style=flat-square)](https://doi.org/10.5281/zenodo.25393356)
[![n = 13 DOI](https://img.shields.io/badge/n%3D13_DOI-10.5281%2Fzenodo.25140902-1d4ed8?style=flat-square)](https://doi.org/10.5281/zenodo.25140902)
[![n = 11 DOI](https://img.shields.io/badge/n%3D11_DOI-10.5281%2Fzenodo.25128607-1d4ed8?style=flat-square)](https://doi.org/10.5281/zenodo.25128607)
[![n = 10 DOI](https://img.shields.io/badge/n%3D10_DOI-10.5281%2Fzenodo.24537890-1d4ed8?style=flat-square)](https://doi.org/10.5281/zenodo.24537890)
[![Bilingual Gallery](https://img.shields.io/badge/Configurations-GitHub_Pages-6d28d9?style=flat-square)](https://harrykane8816627373-cell.github.io/mordell-research/)
[![Python and C++20](https://img.shields.io/badge/Certificates-Python_%2B_C%2B%2B20-334155?style=flat-square)](docs/REPRODUCING.md)

## Reproduce a calculation

How large can the product of pairwise squared distances be for points in the plane with fixed total squared radius? Explore the [bilingual gallery](https://harrykane8816627373-cell.github.io/mordell-research/) or replay a certificate locally.

From the repository root, run the ten-point verifier with Python 3.12 (standard library only).

```sh
python -B -S -O studies/ten-point-sharp-contacts/verify_sharp.py
```

Compare the output with the [recorded report](studies/ten-point-sharp-contacts/global_verification_report.json). The [reproduction guide](docs/REPRODUCING.md) covers the Python and C++20 tools. The [Lean 4 library](formalization/README.md) checks selected parts of the arguments. See the [proof status](studies/configuration-bounds/PROOF_STATUS.md) for outstanding assumptions and remaining work.

[Contribute a reproduction](CONTRIBUTING.md) · [Cite the software](CITATION.cff) · [MIT license for original code](LICENSE)

MIT applies only to original software that Fengcan Jiang has the right to license. Papers, research data, certificates and third-party materials retain their existing terms, including the attributed eight- and nine-point material.

MIT 许可仅适用于蒋丰灿有权授权的原创代码。论文、研究数据、证书及第三方材料沿用原有权利与许可安排。

蒋丰灿（Fengcan Jiang，西安交通大学 / Xi'an Jiaotong University）研究项目，推导、精确证书与代码包含 AI 协作。更新于 **2026-12-26**。

> **二至二十四点极值构型与二十五点候选 · Extremal configurations and the 25-point candidate**　[中英文图册（GitHub Pages）](https://harrykane8816627373-cell.github.io/mordell-research/) · [324 个点的坐标](docs/configurations.csv) · [构型说明](docs/CONFIGURATIONS.md) · [二十三点证明稿](studies/twenty-three-point/README.md) · [二十四点证明稿](studies/twenty-four-point/SEPARATION.md)
>
> **快速导航**：[当前证明状态](studies/configuration-bounds/PROOF_STATUS.md) · [Lean 4 形式化（91 模块）](formalization/README.md) · [复现指南](docs/REPRODUCING.md) · [研究索引](docs/RESEARCH_INDEX.md) · [仓库状态约定](docs/REPOSITORY_STATUS.md)

---

## 二十四点的全局最优性与唯一性

[二十四点专题](studies/twenty-four-point/README.md)给出 $M_{24}\approx4.700526336238726\cdot10^{44}$。极值构型分为 $2+8+14$ 三组，有十二对对径点、八个半径和两条镜轴。在整体旋转和重排下唯一。

[计算机辅助证明稿](studies/twenty-four-point/SEPARATION.md)不预设对称性。若存在另一条最大轨道，傅里叶平方和与位移平方的加权和 $J$ 必须小于 $.00703$。同一条短边的转向与伸缩限制结合 Ward 恒等式却给出 $J>.00710$。[整数重放](studies/twenty-four-point/separation_report.json)覆盖 57,304 个情形，零未决。待独立复核，尚未在 Lean 中形式化。

[证书与误差控制](studies/twenty-four-point/CERTIFICATES.md) · [重放报告](studies/twenty-four-point/verification_report.json) · [复核命令](docs/REPRODUCING.md#二十四点的全局最优性与唯一性)

## 二十三点的全局锐值与唯一性

[计算机辅助证明稿](studies/twenty-three-point/README.md)给出 $M_{23}\approx4.145946837804975\times10^{41}$。在整体旋转和重排下，等号构型唯一。原点之外的十一对对径点按八内、十四外分布，两组分别占据三个和四个半径，恰有两条互相垂直的镜轴。

[点对证书和误差界](studies/twenty-three-point/CERTIFICATES.md)将任意全局最大点到相位曲线的距离压至 $.104662$ 以下，进入半径 $.105$ 的唯一性论证。[重放报告](studies/twenty-three-point/verification_report.json)记录 4,811,532 个细分节点，零未决。待独立复核，尚未在 Lean 中形式化。

## 二十五点的全局点数分布与乘积上界

[分组证明](studies/twenty-five-point/README.md) · [两相位证明](studies/twenty-five-point/PHASE.md) · [八方向检验](studies/twenty-five-point/VECTORS.md) · [短边加权和](studies/twenty-five-point/EXCESS.md) · [短边转角与英文摘要](studies/twenty-five-point/DIRECTIONS.md) · [重放报告](studies/twenty-five-point/direction_report.json) · [候选图](https://harrykane8816627373-cell.github.io/mordell-research/#n25)

**每个全局最大点都必须按 $`3+8+14`$ 分布。** 三组半径分别落在 $`(.202,.435)`$、$`(.565,.880)`$ 和 $`(1.032,1.335)`$。三组凸包严格嵌套，内三角形严格包含原点。单镜轴候选 $`Z_*`$ 满足 $`1\le M_{25}/\Delta(Z_*)\lt 1.00866`$。任一不同的全局最大轨道到其相位模板的距离必须在 $`(.160,.449)`$ 内，并且至少一条长度小于 $`1.044`$ 的模板边的向量变化范数介于 $`.1025`$ 与 $`.309`$ 之间。这些短边中，至少两条的变化超过 .0785，至少三条超过 .0635。此外至少一条长度小于 .804 的模板边转过的角度超过 .100 弧度。全局最优性与唯一性待证。

## $n=3k+1$ 的构型规律

[旋转对称分类与构型对照图](studies/three-k-plus-one/README.md) · [完整证明](studies/three-k-plus-one/PROOF.md) · [精确重放](studies/three-k-plus-one/verification_report.json)

在具有 $k$ 重旋转对称的构型中，$k\ge6$ 时唯一最优解为原点加三个正 $k$ 边形，内外同向、中圈转过 $\pi/k$。**十九、二十二点的全局规律在二十五点中断**。三个正八边形仍是严格局部极大，但一个仅有一条镜轴的 $3+8+14$ 构型将乘积提高约 32.60%。从 $k=9$ 起，没有保留 $k$ 重旋转对称的全空间局部极大点。计算机辅助证明稿待独立复核，未确定 $M_{25}$。

## 核心问题与十至二十四点的全局锐界

在质量归一化下，研究复平面上 $`n`$ 点平方距离乘积的最大值与唯一极值构型：

$$
M_n = \max_{\sum_{i=1}^{n} |z_i|^2 = n} \prod_{1 \le i \lt j \le n} |z_i - z_j|^2.
$$

| 案例 | 全局锐值与唯一构型 | 覆盖规模 | 论文与精确证书 |
| --- | --- | --- | --- |
| **十点（n = 10）** | $`\mathbf{M_{10} = C_{10} \approx 5.3823025895657 \times 10^{10}}`$ <br> 三层 **2-4-4**（$`D_2`$：内层对径点 + 两同心矩形），旋转与重排下唯一 | 50,267 节点，零补偿，零未决 | [英文论文 PDF](studies/ten-point-sharp-contacts/manuscript/mordell-n10-proof.pdf) · [LaTeX](studies/ten-point-sharp-contacts/manuscript/mordell-n10-proof.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24537890) · [证明与证书](studies/ten-point-sharp-contacts/README.md) · [全域复核报告](studies/ten-point-sharp-contacts/global_verification_report.json) |
| **十一点（n = 11）** | $M_{11}\approx 3.188832084931504\times10^{12}$，三内八外，七个半径，一条镜轴，旋转与重排下唯一 | 216,889 节点，128 个相位区间，零未决 | [英文论文 PDF](studies/eleven-point-global/manuscript/mordell-n11-proof.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25128607) · [计算机辅助证明稿，待独立复核](studies/eleven-point-global/README.md) · [数值引理](studies/eleven-point-global/CERTIFICATES.md) · [复核报告](studies/eleven-point-global/verification_report.json) |
| **十二点（n = 12）** | $`\mathbf{M_{12} = C_{12} \approx 2.599464093232166 \times 10^{14}}`$ <br> 三层 **3-3-6**（$`D_3`$：内中正三角形 + 外层双共圆正三角形），旋转与重排下唯一 | 728,050 节点，零补偿，零未决 | [英文论文 PDF](studies/twelve-point-sharp-global/manuscript/mordell-n12-proof.pdf) · [LaTeX](studies/twelve-point-sharp-global/manuscript/mordell-n12-proof.tex) · [证明与证书](studies/twelve-point-sharp-global/README.md) · [精确复核报告](studies/twelve-point-sharp-global/verification_report.json) |
| **十三点（n = 13）** | $M_{13}\approx 2.457338543553704\times10^{16}$，四内九外，七个半径，一条镜轴，旋转与重排下唯一 | 332,727 节点，128 个相位区间，零未决 | [英文论文 PDF](studies/thirteen-point-global/manuscript/mordell-n13-proof.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25140902) · [引用与校验值](studies/thirteen-point-global/manuscript/README.md#citation) · [计算机辅助证明稿，待独立复核](studies/thirteen-point-global/README.md) · [数值引理](studies/thirteen-point-global/CERTIFICATES.md) · [复核报告](studies/thirteen-point-global/verification_report.json) |
| **十四点（n = 14）** | $M_{14}\approx 3.163671705335223848\times10^{18}$，四内十外，五个半径，$D_2$ 对称，旋转与重排下唯一 | 349,800 节点，256 个曲率区间，零未决 | [英文论文 PDF](studies/fourteen-point-global/manuscript/mordell-n14-proof.pdf) · [LaTeX](studies/fourteen-point-global/manuscript/mordell-n14-proof.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25393356) · [引用与校验值](studies/fourteen-point-global/manuscript/README.md#citation) · [计算机辅助证明稿，待独立复核](studies/fourteen-point-global/README.md) · [数值引理](studies/fourteen-point-global/CERTIFICATES.md) · [复核报告](studies/fourteen-point-global/verification_report.json) · [一般点数](studies/fourteen-point-global/GENERAL.md) |
| **十五点（n = 15）** | $M_{15}\approx 4.620677150028792\times10^{20}$，四内十一外，九个半径，一条镜轴，旋转与重排下唯一 | 563,213 节点，192 个曲率区间，零未决 | [英文论文 PDF](studies/fifteen-point-global/manuscript/mordell-n15-proof.pdf) · [LaTeX](studies/fifteen-point-global/manuscript/mordell-n15-proof.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25393453) · [引用与校验值](studies/fifteen-point-global/manuscript/README.md#citation) · [计算机辅助证明稿，待独立复核](studies/fifteen-point-global/README.md) · [数值引理](studies/fifteen-point-global/CERTIFICATES.md) · [复核报告](studies/fifteen-point-global/verification_report.json) · [一般点数的统一逼近界](studies/fifteen-point-global/GENERAL.md) |
| **十六点（n = 16）** | $M_{16}\approx 9.084490513916778\times10^{22}$，五内十一外，九种半径，一条镜轴，旋转与重排下唯一 | 507,762 节点，192 个曲率区间，零未决 | [英文论文 PDF](studies/sixteen-point-global/manuscript/mordell-n16-proof.pdf) · [LaTeX](studies/sixteen-point-global/manuscript/mordell-n16-proof.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25393491) · [引用与校验值](studies/sixteen-point-global/manuscript/README.md#citation) · [计算机辅助证明稿，待独立复核](studies/sixteen-point-global/README.md) · [有限证书](studies/sixteen-point-global/CERTIFICATES.md) · [复核报告](studies/sixteen-point-global/verification_report.json) |
| **十七点（n = 17）** | $M_{17}\approx 2.065764737911370782\times10^{25}$，一近心、五中、十一外，十种半径，一条镜轴，旋转与重排下唯一 | 1,050,702 节点，192 个曲率区间，零未决 | [计算机辅助证明稿，待独立复核](studies/seventeen-point-global/README.md) · [有限证书](studies/seventeen-point-global/CERTIFICATES.md) · [复核报告](studies/seventeen-point-global/verification_report.json) |
| **十八点（n = 18）** | $M_{18}\approx 6.458758177121349859\times10^{27}$，一近心、六中、十一外，十一种半径，旋转与重排下唯一 | 1,221,253 节点，128 个曲率区间，零未决 | [计算机辅助证明稿，待独立复核](studies/eighteen-point-global/README.md) · [有限证书](studies/eighteen-point-global/CERTIFICATES.md) · [报告](studies/eighteen-point-global/verification_report.json) |
| **十九点（n = 19）** | $M_{19}\approx 2.607292971257129080\times10^{30}$，原点和三个正六边形，六条镜轴，旋转与重排下唯一 | 960,212 节点，256 个相位区间，零未决 | [计算机辅助证明稿，待独立复核](studies/nineteen-point-global/README.md) · [有限证书](studies/nineteen-point-global/CERTIFICATES.md) · [报告](studies/nineteen-point-global/verification_report.json) |
| **二十点（n = 20）** | $M_{20}\approx 1.186728754179649719\times10^{33}$，一近心、六中、十三外，旋转与重排下唯一 | 2,551,058 节点，两条相位曲线，零未决 | [计算机辅助证明稿，待独立复核](studies/twenty-point-global/README.md) · [有限证书](studies/twenty-point-global/CERTIFICATES.md) · [报告](studies/twenty-point-global/verification_report.json) |
| **二十一点（n = 21）** | $M_{21}\approx 7.146962623758515413\times10^{35}$，一近心、七中、十三外，旋转与重排下唯一 | 1,584,509 节点，九条固定步长恒等式，零未决 | [计算机辅助证明稿，待独立复核](studies/twenty-one-point-global/README.md) · [有限证书](studies/twenty-one-point-global/CERTIFICATES.md) · [报告](studies/twenty-one-point-global/verification_report.json) |
| **二十二点（n = 22）** | $M_{22}\approx4.892425249789677481\times10^{38}$，原点与三个正七边形，旋转与重排下唯一 | 1,847,629 节点，256 个相位区间，零未决 | [计算机辅助证明稿，待独立复核](studies/twenty-two-point-global/README.md) · [有限证书](studies/twenty-two-point-global/CERTIFICATES.md) · [报告](studies/twenty-two-point-global/verification_report.json) |
| **二十三点（n = 23）** | $M_{23}\approx4.145946837804975\times10^{41}$，原点与十一对对径点，旋转和重排下唯一 | 310 个根域、4,811,532 个节点，零未决 | [计算机辅助证明稿，待独立复核](studies/twenty-three-point/README.md) · [有限证书](studies/twenty-three-point/CERTIFICATES.md) · [报告](studies/twenty-three-point/verification_report.json) |
| **二十四点（n = 24）** | $M_{24}\approx4.700526336238726\times10^{44}$，十二对对径点，旋转和重排下唯一 | 9,093,411 个点对节点，57,304 个相位与边的情形，零未决 | [计算机辅助证明稿，待独立复核](studies/twenty-four-point/README.md) · [全局证明](studies/twenty-four-point/SEPARATION.md) · [报告](studies/twenty-four-point/separation_report.json) |

---

## Lean 4.28.0 形式化进度

`formalization/` 目录现包含 **91 个模块**与 **364 条公理审计定理**（[AxiomAudit.lean](formalization/AxiomAudit.lean)），全量构建通过、零 `sorry`、仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`：

- **一般 $`n`$ 锐化微观/边缘覆盖、指数级 Carathéodory 子集矩裕度、径向 CDF 与中心正多边形/共线 Hermite 基准（新增）**：**`Mordell.GeneralNCovering`** 形式化 Lagrange–Fekete 高斯插值、Poisson 尾部界与微观/边缘覆盖，并凭 **新相干采样 $`\sqrt{n(n-1)/2}\cdot\sqrt{\tau}`$** 与 **新对径 $`\cosh`$ 精确圆盘均值高斯尾界** 将单位盘覆盖锐化至 **$`(17/5)/\sqrt{n-1}`$（$`n\ge 55`$，比 $`6/\sqrt{n-1}`$ 紧 43.3%）**、全闭背景盘覆盖在全部三项参数上压倒原界（$`6\to 18/5, 8n\to 2n, n\ge 64\to n\ge 14`$）并给出超 3.11 倍更强圆盘人口下界；**`Mordell.GeneralNSubsetMargin`** 经有限移位单位根证明 Carathéodory 系数界，导出对全部 $`2\le m\lt n`$ 严格超越原 Parseval 裕度的 **指数级更强子集矩裕度** `caratheodorySubsetMargin n m`（一般大 $`\sim B^{m(n-m)/2}`$ 倍），并完整形式化立方径向 CDF 能量界、全尺度修正经验平方半径 CDF 界、四次中心空洞 $`O(n^{-1/4})`$ 界与 $`n\ge 100`$ 厚环排除；**`Mordell.GeneralNCenteredPolygon`** 完整证明中心正 $`m`$ 边形精确值 $`C_n`$、驻定性、全空间正交 Fourier–平方和二阶变分对角化、$`n\in\{5,6,7,8,9\}`$ 模旋转严格负定（含全局次优 $`n=5`$）、$`n=10`$ 精确非旋转零模与 `2+8` 两环反例（$`> (113/100)C_{10}`$）、全部 $`n\ge 11`$ 显式无搜索改善（导出 **全 $`n\ge 10`$ 非全局极大**），以及全部 $`n\ge 2`$ 共线子类精确最大 $`R_n = (\prod_{k=1}^n k^k)/(n-1)^{n(n-1)/2}`$（含 IVT 交错实根、resultant 判别式与 $`R_6/C_6 = 2/729`$）。
- **一般 $`n`$ 递推、截断指数/库仑桥与双加强薄条带谱容量**：**`Mordell.GeneralNRecurrence`** 完整形式化 $`M_2=4, M_3=27`$、平面四次边和恒等式、子集质量均值与通用方差下界、经 4 点平面 Gram 不可等距导出标准化最大值相邻与跨阶严格递减 $`D_n \lt D_{n-1}`$（$`n \ge 4`$），并证明 **新最优区间二次对数常数** `sharpLogQuadConst R = (R-1-\log R)/(R-1)^2`（对全部 $`R > 1`$ 严格优于 $`1/(2R)`$）与方差折扣上界；**`Mordell.GeneralNBounds`** 从零经复 Gram 矩阵 Schur 降阶证明复 Hadamard 不等式、截断指数严格对数凹性与唯一最优参数 $`\alpha_n^* > 0`$、精确全局库仑–Mordell 等价 $`E_n = A_n - \log M_n`$ 及精确有限 $`n`$ 桥接双边界 $`-1/4 - 1/(12(n-1)) \le A_n - n^2/2 \le -1/4 - 1/(12n)`$；**`Mordell.GeneralNSpectralStrip`** 证明一般 $`n`$ 复稳定矩阵平移核 $`B\mathbf{1}=0`$ 与全复算子范数界、局部极大最小平方距 $`2n/(n-1)^2`$、**新边界修剪奇跳望远镜界**与 **新 $`\mathbf{1}^\perp`$ 投影二部稳定界**、双加强薄条带谱容量定理、无 $`n`$ 微观条带界与共线密度极限 $`a_m/m^3 \to \pi^2/8`$（密度上界 $`\sqrt{2}/\pi`$），并在核内验证 $`n=200, m=20, W=1/100`$ 的三条具体排除（原界 $`L=2.70`$，及严格突破原上界 $`2.735 / 2.749`$ 的局部 $`L=2.80`$ 与全局 $`L=2.85`$）。

- **通用解析、二阶 Schwarz 锐必要域与精确人口**：紧性、无碰撞、复驻点、Ward 恒等式、二阶变分非正性，**`Mordell.SubsetDomain`**（离散 Parseval 边界恒等式与基础必要域）、**`Mordell.SecondOrderSchwarz`**（一般二阶 Schwarz 交互多项式不等式、十点/十二点精确整数见证下界及删 1/2 点锐必要域：十点 $`u \lt 1.5403, q > 5.68, 9(u+v)+2t \lt 664/25`$ 与十二点 $`u \lt 81/50, q > 7.573, 11(u+v)+2t \lt 3427/100`$）、**`Mordell.TwelveWardCert`** & **`Mordell.TwelveRadial`**（十二点 Ward 核全部 12 块 Gram 正定、4×4 精确对偶解及由 Ward 能量直接推出内层恰 3 点）、**`Mordell.TenRadial`**（十点 6×6 径向 Gram 正定性与一维六次 Bernstein 覆盖证明内层恰 2 点），以及 **`Mordell.TenRadialDispersion`**（十点八外点径向离散完整解析证明：$`L^1 > 1/25`$、最大偏差 $`> 1/200`$、$`L^2 > 1/5000`$、跨度 $`> 1/100`$）与 **`Mordell.TenOuterRecovery`**（八外点精确恢复两内点及 $`B > 77/5`$ 非退化、扰动界、$`O(2)`$ 对称延拓及六外力 + 四全局矩 Vandermonde 等价性）。
- **一般 $`n`$ 多环刚性、连续相位相容性与通用层数界（新增）**：**`Mordell.RingRigidity`** 完整形式化三环人口必相等、四环唯一最大人口且严格小于其余三环人口和、$`(a,s,s,2s)`$ 排除、$`(s,s,s,m)`$ 倍增律与子集和障碍、完整 Hessian 旋转阶界 $`\lfloor m^2/4\rfloor \le 2(n-1+h)`$ 及 Gueron–Shafrir 不稳定性（$`m \ge 10`$）；**`Mordell.ContinuousPhaseCompatibility`** 证明连续多环 2-进相位取等完整分类、不相容三角形显式正对数缺额与分数打包界、12 点三正方形环精确有理见证（$`\Gamma = 207360000/216002897`$，连续相位超全部符号相位 2 倍以上），并直接从 `SubsetDomain` 形式化全 $`n`$ 无对称假设层数下界 $`K > n/(\pi\sqrt{n-1}) > \sqrt{n}/\pi`$，无条件推出 $`n \ge 4096`$ 不存在相容多环全局极大构型。
- **候选根盒、点对域桥接与等号唯一性**：十点五变量根盒、十二点 23 坐标 256-bit 根盒、轨道对称性、两案等号恢复，**`Mordell.TwelveDomainBridge`** 与 **`Mordell.TenDomainBridge`**（两案六类精确点对根盒覆盖及十点精确点对计数 $`(1, 16, 8, 8, 8, 4)`$），以及 **`Mordell.TenOuterCycle`**（四类几何余弦区间与八外点 `ZMod 8` 循环步等价性及纯几何零和修正）。
- **八、九点全局解析桥接与唯一正多边形轨道（新增）**：**`Mordell.EightNineGlobal`** 形式化一般中心正多边形距离积与 Newton 幂和轨道唯一性，完整证明八点必要域 $`D_8`$（$`d > 4/7, u \lt 81/49`$）、$`M_8 = 8^{28}/7^{21}`$ 与非零二三阶矩剩余系统为空，以及九点完整二阶 Hessian 算子范数界 $`\|A\| \le 4`$、质量 8 矩与四次恒等式、联合两点必要域 $`D_9`$ 与 $`M_9 = 9^{36}/8^{28}`$ 唯一轨道（保留 Ji–Xu–Yu 署名；仅 $`D_8, D_9`$ 上的连续三变量核不等式为显式前提）。
- **位打包 SWAR 引擎、十二点全内层双根盒与无参总装（更新）**：**`Mordell.PackedSWAR`** 实现通用位打包 SWAR 三维张量 Bernstein 核内高速回放引擎（三轴二分、Gram 剪枝、96-bit 对数包络、局部盒委派与并行路径分区组合）；**`Mordell.TwelveContactCert`** 与 **`Mordell.TenContactCert`** 核内验收双案 44×44 接触系统（`IsUnit M.det`、$`2^{-112}`$ 解包络及 12 + 14 块正定矩阵）；**`Mordell.TwelveInnerBridge`** 与 **`Mordell.TwelveInnerNeg*`**（`Init`, `Cover0..3`, `Local13Shift`, `Local13`, `Bridge`）在核内端到端消去十二点 **全部两个内层根盒（`0.txt` 全部 7,595 个 SWAR 节点 + 接触盒 13 `n` 的 20 片 Taylor/Hessian 区间包络与自动 $`u \leftrightarrow v`$ 对称，加上 `1.txt` 39 节点，共 7,634 节点）**；**`Mordell.TenSharpKernel`** 组装十点无自由参数锐核；**`Mordell.SharpMaster`** 将两案无参锐核总装为 `twelve_sharp_master`（核内自动消去全部两个内层根盒 `idx = 0, 1`）与 `ten_sharp_master`。
- **两案全部 29 个局部接触盒与扩展回放**：**`Mordell.LocalContact`**、**`Mordell.TwelveLocalBoxes`**（全部 14 盒 `a..n`）与 **`Mordell.TenLocalBoxes`**（全部 15 盒，含 12 个 3×3 内部盒与 3 个 2×2 边界盒及 $`G_t > 0`$）经精确区间 LDLᵀ 在核内完成全部局部接触盒认证；**`Mordell.ExtendedReplay`** 与 **`Mordell.IntervalLinear`** 提供五类动作扩展回放与 $`O(m^3)`$ 列表核内区间线性认证器。

> 两案全局锐界已由论文与纯 Python 标准库精确证书给出；Lean 中仍待分片回放十二点 728,050 节点完整覆盖树中除已端到端消去的全部 7,634 个内层节点（根盒 `0, 1` + 接触盒 13）外的其余 4 个有符号根盒（`2..5`）、十点 50,267 节点中除全 15 局部接触盒外的其余非接触数值叶子、大规模径向禁区覆盖树，以及八/九点 $`D_8, D_9`$ 上的连续三变量核覆盖。详见 [Lean 形式化文档](formalization/README.md) 与 [证明状态总表](studies/configuration-bounds/PROOF_STATUS.md#lean-形式化进度)。

---

## 各点数结果总览

| 范围 | 结论与入口 |
| --- | --- |
| **2 至 5 点** | $`M_n = n^n`$，等号为单位正 $`n`$ 边形。[二至四点](docs/CONFIGURATIONS.md) · [五点与既有证明](studies/earlier-results/README.md) |
| **6、7 点** | $`M_6 = 6^{15}/5^{10}`$，$`M_7 = 7^{21}/6^{15}`$，等号为原点加相应正多边形（引用 Faugère–Svarts 物理驻点分类）。[证明与依赖审计](studies/earlier-results/six_seven_coverage_audit.md) |
| **8 点** | $`M_8 = 8^{28}/7^{21}`$，等号为原点加半径 $`\sqrt{8/7}`$ 正七边形。[证书复现](studies/eight-point-global/README.md) · [解析桥接](studies/eight-point-global/PROOF_BRIDGE.md) |
| **9 点** | $`M_9 = 9^{36}/8^{28}`$，等号为原点加半径 $`\sqrt{9/8}`$ 正八边形。[证明与证书复现](studies/nine-point-global/README.md) |
| **10 点** | $`M_{10} = C_{10}`$，2-4-4 对径内点与两同心矩形给出唯一等号轨道。[全局锐界](studies/ten-point-sharp-contacts/README.md) · [精确值](studies/ten-point-contact-geometry/README.md) · [证明链](docs/REPRODUCING.md#十点全局范围与局部锐界) |
| **11 点** | 三内八外，旋转与重排下唯一。[全局锐界与唯一性证明稿](studies/eleven-point-global/README.md) · [原局部根证书](studies/validated-maxima/README.md) |
| **12 点** | $`M_{12} = C_{12}`$，3-3-6 真实 $`D_3`$ 构型的全局锐值及唯一性。[英文论文与复现](studies/twelve-point-sharp-global/manuscript/README.md) |
| **13 点** | 四内九外，旋转与重排下唯一。[全局锐界与唯一性证明稿](studies/thirteen-point-global/README.md) · [独立验证包](studies/thirteen-point-global/manuscript/mordell-n13-certificates.zip) |
| **14 点** | 四内十外，两条镜轴。[全局锐界与唯一性证明稿](studies/fourteen-point-global/README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25393356) · [独立验证包](studies/fourteen-point-global/manuscript/mordell-n14-certificates.zip) |
| **15 点** | 四内十一外，一条镜轴。[全局锐界与唯一性证明稿](studies/fifteen-point-global/README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25393453) · [独立验证包](studies/fifteen-point-global/manuscript/mordell-n15-certificates.zip) |
| **16 点** | 五内十一外，一条镜轴。[全局锐界与唯一性证明稿](studies/sixteen-point-global/README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25393491) · [独立验证包](studies/sixteen-point-global/manuscript/mordell-n16-certificates.zip) · [两个驻点的根盒](studies/sixteen-point-global/roots.json) |
| **17 点** | 唯一镜轴上有三个点，近心点半径约为 0.00584987。[全局锐界与唯一性证明稿](studies/seventeen-point-global/README.md) · [两个驻点的根盒](studies/seventeen-point-global/roots.json) · [相位转矩](studies/seventeen-point-global/phase.py) |
| **18 点** | 唯一镜轴上有四个点，近心点半径约为 0.00537632。[全局锐界与唯一性证明稿](studies/eighteen-point-global/README.md) · [两个驻点的根盒](studies/eighteen-point-global/roots.json) · [角度与四次估计](studies/eighteen-point-global/CERTIFICATES.md) |
| **19 点** | 三个正六边形中有一个转过 $30^\circ$，外侧十二点半径交替。[唯一性证明](studies/nineteen-point-global/README.md) · [三个半径](studies/nineteen-point-global/radii.json) · [相位与四次型](studies/nineteen-point-global/CERTIFICATES.md) |
| **20 点** | 第八小半径区分两种分组，固定步长和相位转矩排除竞争分支。唯一镜轴通过两点。[唯一性证明](studies/twenty-point-global/README.md) · [三个驻点](studies/twenty-point-global/roots.json) · [误差界](studies/twenty-point-global/CERTIFICATES.md) |
| **21 点** | 单独标记一个点以排除不合界的半径。消去三次项后，903 阶矩阵控制余项，转矩确定相位。唯一镜轴通过三点。[唯一性证明](studies/twenty-one-point-global/README.md) · [两个驻点](studies/twenty-one-point-global/roots.json) · [误差界](studies/twenty-one-point-global/CERTIFICATES.md) |
| **22 点** | 十五个点对上界确定分组和角域。相位转矩与两个 990 阶矩阵给出等号刚性，极值构型有七条镜轴。[唯一性证明](studies/twenty-two-point-global/README.md) · [三个半径](studies/twenty-two-point-global/radii.json) · [误差界](studies/twenty-two-point-global/CERTIFICATES.md) |
| **23 点** | 两次利用循环步长约束，把任意最大点带入相位曲线的邻域。四次型与转矩确定唯一相位。[证明稿](studies/twenty-three-point/README.md) · [证书](studies/twenty-three-point/CERTIFICATES.md) · [图册](docs/index.html#n23) |
| **24 点** | 结合短边转向、伸缩与傅里叶平方和，用两个不相容的界排除其他极值轨道。[证明稿](studies/twenty-four-point/SEPARATION.md) · [整数核验](studies/twenty-four-point/separate.py) · [图册](docs/index.html#n24) |
| **一般 n 与结构** | 一般锐值仍开放；已有严格可达下界、真子集必要域、环人口刚性、连续相位相容性、层数界与局部稳定性证书。[证明状态总表](studies/configuration-bounds/PROOF_STATUS.md) · [一般结构](studies/general-structure/README.md) |

八、九点的全局核与计算机辅助证明归于 **Xiang Ji、Tiancheng Xu、Wensheng Yu**。本仓库保留固定来源、许可与署名，并独立重放其证书。[原预印本](https://arxiv.org/abs/2611.03088v1)

---

## 快速复现

十一点、十三至二十四点复核使用 Python 标准库与支持 `__int128` 的 C++20 编译器（默认 g++）。Windows 上建议使用 `-c core.autocrlf=false` 检出以保护冻结证书的 SHA-256 字节：

```bash
# 1. 构建并审计 Lean 4 形式化（91 模块，364 条公理检查）
cd formalization && lake exe cache get && lake build && lake env lean AxiomAudit.lean
cd ..

# 2. 复核十点最终全局锐界（50,267 节点）
python -B -S -O studies/ten-point-sharp-contacts/verify_sharp.py

# 3. 复核十一点全局锐界与相位估计
python -B -S -O studies/eleven-point-global/verify.py

# 4. 复核十二点完整全局锐界依赖链（728,050 节点）
python -B -S -O studies/twelve-point-removal-domain/verify_all.py
python -B -S -O studies/twelve-point-ward-upper/verify_all.py
python -B -S -O studies/twelve-point-ward-radii/verify_all.py
python -B -S -O studies/twelve-point-sharp-global/verify_all.py

# 5. 复核十三点全局锐界与多项式恒等式
python -B -S -O studies/thirteen-point-global/verify.py
python -B -S -O studies/thirteen-point-global/audit.py

# 6. 复核十四至二十四点证明与多项式恒等式
python -B -S -O studies/fourteen-point-global/verify.py
python -B -S -O studies/fourteen-point-global/audit.py
python -B -S -O studies/fifteen-point-global/verify.py
python -B -S -O studies/fifteen-point-global/audit.py
python -B -S -O studies/sixteen-point-global/verify.py
python -B -S -O studies/sixteen-point-global/audit.py
python -B -S -O studies/seventeen-point-global/verify.py
python -B -S -O studies/seventeen-point-global/audit.py
python -B -S -O studies/eighteen-point-global/verify.py
python -B -S -O studies/eighteen-point-global/audit.py
python -B -S -O studies/nineteen-point-global/verify.py
python -B -S -O studies/nineteen-point-global/audit.py
python -B -S -O studies/twenty-point-global/verify.py
python -B -S -O studies/twenty-point-global/audit.py
python -B -S -O studies/twenty-one-point-global/verify.py
python -B -S -O studies/twenty-one-point-global/audit.py
python -B -S -O studies/twenty-two-point-global/verify.py
python -B -S -O studies/twenty-two-point-global/audit.py
python -B -S -O studies/twenty-three-point/verify.py --jobs 4
python -B -S -O studies/twenty-four-point/verify.py --jobs 4
python -B -S -O studies/twenty-four-point/separate.py --jobs 4

# 7. 核对静态构型图册、导航与标准库核心套件
python -B -S -O scripts/verify_current.py
```

---

## 仓库结构（5 个一级目录）

根目录已收拢为 **5 个清晰的一级目录**，原 96 个平铺专题统一迁入 [`studies/`](studies/README.md)（平级相对路径不变，从而 **100% 保持全部 108 份 SHA-256 清单与 377 个精确验证脚本原字节完整**；原扁平快照已永久保存于 Git Tag `archive-flat-layout-2026-12-06`）：

```text
mordell-research/
├── README.md          # 项目总览与快速入口
├── docs/              # 中英文静态构型图册 (index.html)、复现指南、研究索引与仓库约定
├── formalization/     # Lean 4.28.0 形式化库（91 模块，364 条公理审计定理，零 sorry）
├── papers/            # 论文与预印本汇总入口（十至十六点及小点数 PDF/LaTeX）
├── scripts/           # 统一验证与依赖链重放脚本
└── studies/           # 原 96 个专题、十一点及十三至二十四点全局证明稿、3k+1 旋转对称分类
```

| 我想找 | 入口 |
| --- | --- |
| 查看二至二十四点及二十五点候选的中英文图册与坐标 | [静态图册](https://harrykane8816627373-cell.github.io/mordell-research/) · [docs/index.html](docs/index.html) |
| 读论文、下载 PDF 或编译 LaTeX | [论文总目录](papers/README.md) · [十点论文](studies/ten-point-sharp-contacts/manuscript/README.md) · [十二点论文](studies/twelve-point-sharp-global/manuscript/README.md) |
| 构建 Lean 4 形式化、查看全部 91 个模块 | [Lean 形式化说明](formalization/README.md) · [AxiomAudit.lean](formalization/AxiomAudit.lean) |
| 核对定理、适用范围与外部依赖 | [证明状态总表](studies/configuration-bounds/PROOF_STATUS.md) |
| 运行精确证书、查完整依赖链 | [复现指南](docs/REPRODUCING.md) |
| 浏览全部研究专题 | [专题分类总索引](studies/README.md) · [研究索引](docs/RESEARCH_INDEX.md) · [仓库状态约定](docs/REPOSITORY_STATUS.md) |
| 了解十二点上界到锐界的推导过程 | [候选与核研究记录](docs/CANDIDATE_KERNEL_RESEARCH.md) |
| 查作者原稿及早期证明 | [原稿档案](studies/source-review/README.md) · [既有证明](studies/earlier-results/README.md) |

---

**English Summary.** This repository studies the planar Mordell distance product problem $`M_n = \max_{\sum |z_i|^2 = n} \prod_{1 \le i \lt j \le n} |z_i - z_j|^2`$. The [twenty-four-point proof draft](studies/twenty-four-point/SEPARATION.md) gives a unique global maximizer up to rotation and relabeling, with twelve antipodal pairs on eight radii. It combines the turn and stretch of a short edge with Fourier squares and Ward identities, without imposing symmetry. The computer-assisted proof awaits independent review.

The [twenty-three-point proof draft](studies/twenty-three-point/README.md) gives a unique maximizer up to rotation and permutation. The origin and eleven antipodal pairs form a configuration with exactly two reflection axes. The inner eight points occupy three radii and the outer fourteen occupy four. The proof awaits independent review.

The [twenty-two-point proof draft](studies/twenty-two-point-global/README.md) identifies a unique maximizing orbit up to rotation and permutation. Three concentric regular heptagons surround the origin. The middle one is rotated by $\pi/7$ relative to the other two. All 1,847,629 subdivision nodes passed locally. The computer-assisted proof awaits independent review.

The [twenty-one-point proof draft](studies/twenty-one-point-global/README.md) identifies a unique maximizing orbit up to rotation and permutation. One near-centre point, seven middle points and thirteen outer points occupy twelve distinct radii. The log product exceeds that of a nearby saddle by about $3.6504\times10^{-11}$. All 1,584,509 subdivision nodes passed locally. Independent review is pending.

The [twenty-point proof draft](studies/twenty-point-global/README.md) finds one near-centre point, six middle points and thirteen outer points. It rules out a competing local maximum with seven middle points and proves uniqueness up to rotation and relabelling. All 2,551,058 subdivision nodes passed locally. Independent review is pending. The [nineteen-point proof draft](studies/nineteen-point-global/README.md) gives a unique orbit consisting of the origin and three regular hexagons. Six pair bounds, 256 phase cells and two quartic estimates suffice. All 960,212 nodes passed locally. Independent review is pending. The [eighteen-point proof draft](studies/eighteen-point-global/README.md) gives one maximizing orbit with one near-centre point, six middle points and eleven outer points. An ordered-angle variance identity and a quartic bound on 666 quadratic monomials help separate two stationary orbits whose log products differ by about $2.76808\times10^{-10}$. All 1,221,253 nodes passed locally. The draft awaits independent review. The [seventeen-point proof draft](studies/seventeen-point-global/README.md) gives one maximizing orbit with a near-centre point, five middle and eleven outer points. A cyclic angle identity and a torque bound select the better of two nearby stationary configurations. All 1,050,702 subdivision nodes passed locally. The draft awaits independent review. The [sixteen-point preprint](https://doi.org/10.5281/zenodo.25393491) identifies a 5+11 maximizer with a single reflection axis (axial points on opposite sides of the origin), unique up to rotation and relabeling; its log product exceeds that of the competing stationary branch by about $2.905\times10^{-12}$, and all 507,762 subdivision nodes were replayed locally. The [fifteen-point preprint](https://doi.org/10.5281/zenodo.25393453) separates two close 4+11 stationary branches (log gap $\approx 4.8766\times10^{-9}$) and establishes a unique reflection-symmetric maximizer across 563,213 subdivision nodes. The [fourteen-point preprint](https://doi.org/10.5281/zenodo.25393356) establishes a unique $D_2$-symmetric 4+10 orbit across 349,800 subdivision nodes. The [thirteen-point preprint](https://doi.org/10.5281/zenodo.25140902) gives a unique orbit of maximizers with four inner and nine outer points (332,727 nodes). The [eleven-point preprint](https://doi.org/10.5281/zenodo.25128607) combines four pair bounds with a one-parameter comparison curve and identifies a unique reflection-symmetric maximizer up to rotation and permutation. All $n=11$ and $n=13\text{--}16$ preprints include standalone verification archives and await independent review. Exact, zero-undecided computer-assisted proofs establish the sharp values and unique maximizing orbits for both $`n=10`$ (50,267 nodes, 2-4-4 $`D_2`$, [Paper](studies/ten-point-sharp-contacts/manuscript/README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24537890)) and $`n=12`$ (728,050 nodes, 3-3-6 $`D_3`$, [Paper](studies/twelve-point-sharp-global/manuscript/README.md)), alongside a zero-`sorry` Lean 4.28.0 formalization library (91 modules, 364 audited theorems, including sharpened general-`n` microscopic/edge covering via new coherent Gaussian sampling and antipodal `cosh` disk-averaged tail bounds yielding `(17/5)/√(n-1)` unit-disk covering for `n ≥ 55` and all-parameter stronger closed-disk covering for `n ≥ 14`, exponentially stronger Carathéodory subset-moment margins beating the Parseval margin for every `2 ≤ m < n` plus cubic radial CDF / quartic center-hole `O(n^{-1/4})` / `n ≥ 100` thick-ring exclusions, full centered regular-polygon Fourier Hessian diagonalization proving strict local maximality for `n ∈ {5,6,7,8,9}` and non-maximality for all `n ≥ 10` together with the exact all-`n ≥ 2` collinear Hermite maximum `R_n = (∏_{k=1}^n k^k)/(n-1)^{n(n-1)/2}`, general-`n` strict monotonicity `D_n < D_{n-1}` with a new optimal interval quadratic-log variance discount, complex Hadamard / truncated-exponential / exact Coulomb–Mordell bridge bounds, a double-strengthened general-`n` thin-strip spectral capacity theorem combining a new boundary-trimmed odd-hop telescope and `1^⊥` translation-kernel projection with extended `n = 200, m = 20` exclusions up to `L = 2.80 / 2.85` and the collinear limit `a_m / m^3 → π^2 / 8`, a general bit-packed SWAR 3D Bernstein replay engine, end-to-end kernel verification of BOTH n=12 inner-inner root boxes — all 7,595 nodes of `0.txt` + Contact Box 13 `n` Hessian enclosure & `u ↔ v` symmetry plus all 39 nodes of `1.txt` = 7,634 inner-inner nodes — wired into parameter-free n=10 & n=12 sharp master assemblies, full n=8 & n=9 global analytic bridges including `‖A‖ ≤ 4` and unique regular-polygon orbits, kernel-checked 44×44 contact systems, 38 positive-definite Gram/variation blocks, all 29 local contact boxes, n=10 outer recovery & dispersion, 2nd-order Schwarz removal cuts, multi-ring rigidity & Gueron–Shafrir instability, continuous 2-adic phase classification & triangle-packing deficits, and the universal all-n layer lower bound $`K > \sqrt{n}/\pi`$) in [`formalization/`](formalization/README.md) and a [static bilingual gallery](https://harrykane8816627373-cell.github.io/mordell-research/) with [coordinates for n = 2–22](docs/configurations.csv).
