# 复现指南

## 二十四点的全局最优性与唯一性

从根目录用 Python 3.10+ 标准库与支持 `__int128` 的 C++20 编译器运行，默认 `g++`。

```sh
python -B -S -O studies/twenty-four-point/verify.py --jobs 4
python -B -S -O studies/twenty-four-point/separate.py --jobs 4
python -B -S -O studies/twenty-four-point/short_edges.py
```

[验证程序](../studies/twenty-four-point/verify.py)重建候选区间及 24 张点对证书，核对[报告](../studies/twenty-four-point/verification_report.json)中的 609 个初始区域和 9,093,411 个点对细分节点。三次相位检验分别覆盖 86,308、81,920、81,920 个矩形，见报告中的 `mesh`、`parity`、`turn`。

第二条命令先核对前置报告与输入摘要，再检验 21 个有理上界，自动生成乘子并重新编译纯整数核验程序。[全局证明](../studies/twenty-four-point/SEPARATION.md)解释了短边转向、伸缩、九个矩等式和傅里叶平方和如何排除其余情形。[最终报告](../studies/twenty-four-point/separation_report.json)记录 57,304 个情形、11,627 组乘子和严格下界。若编译器不支持 OpenMP，可在第二条命令后加 `--serial`。可用 `--save proof.bin` 保存本机乘子，再用 `--check proof.bin` 代替该选项单独重放。第三条命令可选，用于核对每个相位至多有 50 条模板边可能见证转向。

## 二十三点全局锐界与唯一性

从根目录运行，使用 Python 3.10+ 标准库和支持 `__int128` 的 C++20 编译器，默认 `g++`。

```sh
python -B -S -O studies/twenty-three-point/verify.py --jobs 4
python -B -S -O scripts/build_gallery.py --check
```

[验证程序](../studies/twenty-three-point/verify.py)重建候选区间，核对旧整数见证、20 张点对证书、相位转矩与四个四次型，并与[报告](../studies/twenty-three-point/verification_report.json)核对。第二条验证[图册和坐标](CONFIGURATIONS.md)。证明使用的整数数据已随仓库提供，无需执行浮点搜索。[证明稿](../studies/twenty-three-point/README.md) · [误差分析](../studies/twenty-three-point/CERTIFICATES.md)

## 二十五点的点数分布与短边向量

使用 Python 3.11+ 标准库及支持 `__int128` 的 C++20 编译器。默认调用 `g++`，从仓库根目录运行以下命令。

```sh
python -B -S -O studies/three-k-plus-one/verify.py
python -B -S -O studies/twenty-five-point/verify.py --jobs 4
python -B -S -O studies/twenty-five-point/refine.py --jobs 4
python -B -S -O studies/twenty-five-point/vectors.py --jobs 4
python -B -S -O studies/twenty-five-point/directions.py --jobs 4
python -B -S -O scripts/build_gallery.py --check
```

第一条检查镜轴等前置结果。[分组验证](../studies/twenty-five-point/verify.py)重建候选区间、点对覆盖和五个四次型，与[原报告](../studies/twenty-five-point/verification_report.json)核对。[增量验证](../studies/twenty-five-point/refine.py)核对七份循环证书和两次相位覆盖的[报告](../studies/twenty-five-point/refinement_report.json)。[短边验证](../studies/twenty-five-point/vectors.py)生成乘子，用独立整数程序重放方向和距离检验，再核实绝对变化、相对变化、加权四次余项和[两组仿射下界样本](../studies/twenty-five-point/obstruction.py)。可加 `--serial` 禁用 OpenMP。[转角验证](../studies/twenty-five-point/directions.py)独立重建相位网格，核实两个二次型的乘积界、逐边矩阵上界与三角形计数。最后一条核对图册及坐标舍入。结论与未排除区域见[方向证明](../studies/twenty-five-point/DIRECTIONS.md)。

## $n=3k+1$ 旋转对称分类

在仓库根目录用 Python 3.11+ 标准库执行。

```sh
python -B -S -O studies/three-k-plus-one/verify.py
```

[验证器](../studies/three-k-plus-one/verify.py)重做 5 次非共线覆盖、30 次共线覆盖、5 个完整 Hessian 的切片惯性检验和 4 个整数见证比较。它还重放 25、46 点的旧根证书并验证镜轴与半径分组，最后逐项核对[冻结报告](../studies/three-k-plus-one/verification_report.json)。[证明](../studies/three-k-plus-one/PROOF.md)说明覆盖之外的统一估计和引用的已有结论。

## Lean 形式化

从仓库根目录运行。工具链和 Mathlib 版本由 `formalization/` 中的配置锁定。

```bash
cd formalization
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

构建包含已接入 Lean 的证书及解析证明。各案的覆盖范围和仍需证明的前提见 [Lean 进度](../formalization/README.md)。

## 二十二点全局锐界与唯一性

在仓库根目录使用 Python 3.11+ 和支持有符号 `__int128` 的 C++20 编译器。默认使用 g++，也可通过 `CXX` 指定。

```sh
python -B -S -O studies/twenty-two-point-global/verify.py
python -B -S -O studies/twenty-two-point-global/audit.py
python -B -S -O scripts/build_gallery.py --check
```

第一条重新验证三个半径的联合根盒、十五个点对上界、256 个相位区间和两个 990 阶四次型矩阵。附加 `--record` 可重写[报告](../studies/twenty-two-point-global/verification_report.json)。第二条用不同公式核对 615,311 组有理网格值和 378,624 组角度网格值。第三条核对[图册和坐标](CONFIGURATIONS.md)，去掉 `--check` 可重建。仅可选的搜索、半径和参考表生成需要 NumPy、SciPy 或 mpmath。

[主证明](../studies/twenty-two-point-global/README.md) · [证书推导](../studies/twenty-two-point-global/CERTIFICATES.md)

## 二十一点全局锐界与唯一性

在仓库根目录使用 Python 3.11+ 和支持有符号 `__int128` 的 C++20 编译器。默认使用 g++，也可通过 `CXX` 指定。

```sh
python -B -S -O studies/twenty-one-point-global/verify.py
python -B -S -O studies/twenty-one-point-global/audit.py
python -B -S -O scripts/build_gallery.py --check
```

第一条重新验证两个驻点盒、十二个点对上界、比较曲线、903 阶四次型矩阵和相位转矩。附加 `--record` 可重写[报告](../studies/twenty-one-point-global/verification_report.json)。第二条用另一套公式核对 554,682 组有理网格值和 359,808 组角度网格值。第三条核对[图册和坐标](CONFIGURATIONS.md)，去掉 `--check` 可重建。仅可选的搜索和初值生成需要 NumPy、SciPy 或 mpmath。

[主证明](../studies/twenty-one-point-global/README.md) · [证书推导](../studies/twenty-one-point-global/CERTIFICATES.md)

## 二十点全局锐界与唯一性

在仓库根目录使用 Python 3.11+ 和支持有符号 `__int128` 的 C++20 编译器。默认使用 g++，也可通过 CXX 指定。

```sh
python -B -S -O studies/twenty-point-global/verify.py
python -B -S -O studies/twenty-point-global/audit.py
python -B -S -O scripts/build_gallery.py --check
```

第一条重新验证三个根盒、十七个点对证书、两条相位曲线和两个 820 阶四次型。附加 --record 可重写[报告](../studies/twenty-point-global/verification_report.json)。第二条以不同公式核对 903,576 组有理网格值与 719,616 组角度网格值。第三条核对[图册和坐标](CONFIGURATIONS.md)，去掉 --check 可重建。仅可选的搜索和初值生成需要 NumPy、SciPy 或 mpmath。

[主证明](../studies/twenty-point-global/README.md) · [证书推导](../studies/twenty-point-global/CERTIFICATES.md)

## 十九点全局锐界与唯一性

在仓库根目录使用 Python 3.11+ 和支持有符号 `__int128` 的 C++20 编译器。默认使用 g++，也可通过 CXX 变量指定编译器。

```sh
python -B -S -O studies/nineteen-point-global/verify.py
python -B -S -O studies/nineteen-point-global/audit.py
python -B -S -O scripts/build_gallery.py --check
```

第一条从有理系数和整数表重建六个点对证书、根盒、256 个相位区间的估计及两次四次型检验。附加 --record 可重写[报告](../studies/nineteen-point-global/verification_report.json)。第二条用不同公式核对 92,803 个有理网格点。第三条核对[图册和坐标](CONFIGURATIONS.md)，去掉 --check 可重建。可选的搜索和参考点生成需要 NumPy 及 SciPy，重放只需上述标准库和编译器。

[主证明](../studies/nineteen-point-global/README.md) · [证书推导](../studies/nineteen-point-global/CERTIFICATES.md)

## 十八点全局锐界与唯一性

从仓库根目录运行，使用 Python 3.11+ 标准库和支持 `__int128` 的 C++20 编译器。默认使用 `g++`，可用 `CXX` 指定兼容编译器。

```sh
python -B -S -O studies/eighteen-point-global/verify.py
python -B -S -O studies/eighteen-point-global/audit.py
python -B -S -O scripts/build_gallery.py --check
```

第一条重新计算两个驻点根盒、十组点对上界、相位曲线、曲率、666 阶四次型和转矩，附加 `--record` 可重写[报告](../studies/eighteen-point-global/verification_report.json)。第二条另用标量公式复算 310,126 组有理网格值和 210,912 组角度网格值。第三条核对[二至二十三点图册和坐标](CONFIGURATIONS.md)，去掉 `--check` 可重新生成。前两项无需运行浮点搜索。

[主证明](../studies/eighteen-point-global/README.md) · [复核细节](../studies/eighteen-point-global/CERTIFICATES.md)

## 十七点全局锐界与唯一性

从仓库根目录运行，使用 Python 3.11+ 标准库和支持 `__int128` 的 C++20 编译器。默认使用 `g++`，可用 `CXX` 指定兼容编译器。

```sh
python -B -S -O studies/seventeen-point-global/verify.py
python -B -S -O studies/seventeen-point-global/audit.py
python -B -S -O scripts/build_gallery.py --check
```

第一条重新计算两个驻点根盒、八组点对上界、相位曲线、曲率与转矩，附加 `--record` 可重写[报告](../studies/seventeen-point-global/verification_report.json)。第二条另用标量公式复算 144,710 组有理网格值和 62,208 组角度网格值。第三条核对[二至二十三点图册和坐标](CONFIGURATIONS.md)，去掉 `--check` 可重新生成。前两项无需运行浮点搜索。

[主证明](../studies/seventeen-point-global/README.md) · [复核细节](../studies/seventeen-point-global/CERTIFICATES.md)

## 十六点全局锐界与唯一性

从仓库或[独立验证包](../studies/sixteen-point-global/manuscript/mordell-n16-certificates.zip)解压后的根目录运行，使用 Python 3.11+ 标准库和支持 `__int128` 的 C++20 编译器。默认使用 `g++`，可用 `CXX` 指定兼容编译器。

```sh
python -B -S -O studies/sixteen-point-global/verify.py
python -B -S -O studies/sixteen-point-global/audit.py
python -B -S -O scripts/build_gallery.py --check
```

第一条检查[十六点证明](../studies/sixteen-point-global/README.md)中的两个根盒、四组点对上界、曲率与转矩。第二条精确复算 27,756 组网格恒等式。第三条在仓库根目录核对[二至二十二点静态图册和坐标](CONFIGURATIONS.md)，去掉 `--check` 可重新生成网页与 CSV。

[解析证明](../studies/sixteen-point-global/README.md) · [复核细节](../studies/sixteen-point-global/CERTIFICATES.md) · [运行记录](../studies/sixteen-point-global/verification_report.json) · [英文论文与 SHA-256](../studies/sixteen-point-global/manuscript/README.md) · [Zenodo 第 1 版](https://doi.org/10.5281/zenodo.25393491)

## 十五点全局锐界与唯一性

从仓库或[独立验证包](../studies/fifteen-point-global/manuscript/mordell-n15-certificates.zip)解压后的根目录运行，使用 Python 3.11+ 标准库和支持 `__int128` 的 C++20 编译器。默认使用 `g++`，可用 `CXX` 指定其他兼容编译器。

```sh
python -B -S -O studies/fifteen-point-global/verify.py
python -B -S -O studies/fifteen-point-global/audit.py
python -B -S -O studies/fifteen-point-global/grid.py
```

第一条验证[十五点证明](../studies/fifteen-point-global/README.md)中的有限不等式，第二条检查 34,374 组网格恒等式。第三条复算[一般逼近界的小规模实例](../studies/fifteen-point-global/GENERAL.md)，与十五点证明相互独立。

[解析证明](../studies/fifteen-point-global/README.md) · [复核细节](../studies/fifteen-point-global/CERTIFICATES.md) · [运行记录](../studies/fifteen-point-global/verification_report.json) · [英文论文与 SHA-256](../studies/fifteen-point-global/manuscript/README.md) · [Zenodo 第 1 版](https://doi.org/10.5281/zenodo.25393453)

## 十四点全局锐界与唯一性

从仓库或[独立验证包](../studies/fourteen-point-global/manuscript/mordell-n14-certificates.zip)解压后的根目录运行，使用 Python 3.11+ 标准库和支持 `__int128` 的 C++20 编译器。默认使用 `g++`，可用 `CXX` 指定其他兼容编译器。

```sh
python -B -S -O studies/fourteen-point-global/verify.py
python -B -S -O studies/fourteen-point-global/audit.py
python -B -S -O studies/fourteen-point-global/transfer.py
```

依次复核[主证明](../studies/fourteen-point-global/README.md)、23,610 组网格恒等式和[跨点数局部界](../studies/fourteen-point-global/GENERAL.md)。第三项独立于十四点全局证明。

[解析证明](../studies/fourteen-point-global/README.md) · [复核细节](../studies/fourteen-point-global/CERTIFICATES.md) · [运行记录](../studies/fourteen-point-global/verification_report.json) · [英文论文与 SHA-256](../studies/fourteen-point-global/manuscript/README.md) · [Zenodo 第 1 版](https://doi.org/10.5281/zenodo.25393356)

## 十三点全局锐界与唯一性

从仓库或[独立验证包](../studies/thirteen-point-global/manuscript/mordell-n13-certificates.zip)解压后的根目录运行。需要 Python 3.10+ 标准库及支持有符号 `__int128` 的 C++20 编译器，默认 `g++`，可用 `CXX` 指定。第一条命令重建根盒、15 个点对域、转矩和曲率的区间界。第二条用有理数复核 28,260 组三元值及端点矩阵的惯性。

```sh
python -B -S -O studies/thirteen-point-global/verify.py
python -B -S -O studies/thirteen-point-global/audit.py
```

[解析证明](../studies/thirteen-point-global/README.md) · [复核细节](../studies/thirteen-point-global/CERTIFICATES.md) · [运行记录](../studies/thirteen-point-global/verification_report.json) · [Zenodo 第 1 版](https://doi.org/10.5281/zenodo.25140902)

## 十一点全局锐界与唯一性

在仓库根目录运行。需要 Python 3.10 以上标准库和支持 `__int128` 的 C++20 编译器。默认为 g++，可设置环境变量 `CXX` 指定编译器路径。程序在临时目录编译细分程序，重放根盒、四个核的 15 个点对域和整段相位证书。

```bash
python -B -S -O studies/eleven-point-global/verify.py
python -B -S -O studies/eleven-point-global/audit.py
```

[解析证明](../studies/eleven-point-global/README.md) · [复核细节](../studies/eleven-point-global/CERTIFICATES.md) · [运行记录](../studies/eleven-point-global/verification_report.json) · [Zenodo 第 1 版](https://doi.org/10.5281/zenodo.25128607)

## 十点全局范围与局部锐界

从仓库根目录运行。接受器只用 Python 标准库，接触几何还复核固定的 Jacobian 原生结果，无需安装或重启后端。

```bash
python -B -S -O scripts/verify_ten_point.py
```

该入口依次运行以下检查，并将重放结果与保存报告比较：

```bash
python -B -S -O studies/maximizer-domain/verify_all.py
python -B -S -O studies/ten-point-collapse-domain/verify_all.py
python -B -S -O studies/ten-point-ward-upper/verify_all.py
python -B -S -O studies/ten-point-ward-radii/verify_all.py
python -B -S -O studies/ten-point-ward-population/verify_all.py
python -B -S -O studies/ten-point-ward-inner-count/verify_all.py
python -B -S -O studies/ten-point-counted-radii/verify_all.py
python -B -S -O studies/ten-point-tail-exclusion/verify_all.py
python -B -S -O studies/ten-point-banded-kernel/verify_all.py
python -B -S -O studies/ten-point-inner-pair/verify_all.py
python -B -S -O studies/ten-point-banded-kernel-refined/verify_all.py
python -B -S -O studies/ten-point-curved-kernel/verify_all.py
python -B -S -O studies/ten-point-refined-radii/verify_all.py
python -B -S -O studies/ten-point-conditioned-inner/verify_all.py
python -B -S -O studies/ten-point-radial-dispersion/verify_all.py
python -B -S -O studies/ten-point-outer-angles/verify_all.py
python -B -S -O studies/ten-point-outer-moments/verify_all.py
python -B -S -O studies/ten-point-contact-geometry/verify_all.py
python -B -S -O studies/ten-point-local-basin/verify_all.py
python -B -S -O studies/ten-point-pair-midpoints/verify_all.py
python -B -S -O studies/ten-point-tight-pairing/verify_all.py
python -B -S -O studies/ten-point-angular-upper/verify_all.py
python -B -S -O studies/ten-point-midpoint-budget/verify_all.py
python -B -S -O studies/ten-point-weighted-pair-basin/verify_all.py
python -B -S -O studies/ten-point-d2-cover/verify_all.py
python -B -S -O studies/ten-point-saddle-exclusion/verify_all.py
python -B -S -O studies/ten-point-angular-radii/verify_all.py
python -B -S -O studies/ten-point-outer-gap/verify_all.py
python -B -S -O studies/ten-point-inner-midpoint/verify_all.py
python -B -S -O studies/ten-point-inner-edge/verify_all.py
python -B -S -O studies/ten-point-quartic-midpoints/verify_all.py
python -B -S -O studies/ten-point-half-turn-chart/verify_all.py
python -B -S -O studies/ten-point-half-turn-dispersion/verify_all.py
python -B -S -O studies/ten-point-phase-sweep/verify_all.py
python -B -S -O studies/ten-point-inner-field/verify_all.py
python -B -S -O studies/ten-point-outer-recovery/verify_all.py
python -B -S -O studies/ten-point-pair-perturbation/verify_all.py
python -B -S -O studies/ten-point-sharp-contacts/verify_sharp.py
```

以下入口使用支持 `__int128` 的 GNU C++ 编译器。默认半转径向覆盖重放两个参数图至深度 25，并报告未决盒数。其余两项复核半转分支的五径向严格凹性，以及任意最大构型的内边与外角联合凹性和相位覆盖。可通过 `--compiler` 指定编译器。[半转径向覆盖](../studies/ten-point-half-turn-radial-cover/README.md) · [半转径向凹性](../studies/ten-point-half-turn-radial-concavity/README.md) · [联合凹性与相位覆盖](../studies/ten-point-joint-angular-inner/README.md)

```bash
python -B -S -O studies/ten-point-half-turn-radial-cover/verify_all.py
python -B -S -O studies/ten-point-half-turn-radial-concavity/verify_all.py
python -B -S -O studies/ten-point-joint-angular-inner/verify_all.py
```

接受五径向凹性后，再以 Python 标准库核对半转分支的纯角度邻域和整周覆盖。[纯角度邻域](../studies/ten-point-half-turn-angle-neighborhoods/README.md) · [相对外角的整周覆盖](../studies/ten-point-half-turn-phase-sweep/README.md)

```bash
python -B -S -O studies/ten-point-half-turn-angle-neighborhoods/verify_all.py
python -B -S -O studies/ten-point-half-turn-phase-sweep/verify_all.py
```

接受五径向凹性、纯角度邻域和对径投影误差后，从仓库根运行以下 GNU C++20 入口。半转条件分类的全域重放访问 90,880 个节点。联合中点范数至多 \(1/18\) 的一般构型覆盖访问 566,046 个角度节点和 26,722 个径向子覆盖节点。两次均无未决盒。[四角完整覆盖](../studies/ten-point-half-turn-four-angle/README.md)

```bash
python -B -S -O studies/ten-point-half-turn-four-angle/verify_all.py
```

初始上界核重放 149,817 个节点，内层人数的最后一步重放 96,752 个节点。先前两次分带覆盖分别重放 191,632 和 328,752 个节点。24,681 节点的曲率核给出 1.0024 倍上界，新增角序分区重放 98,557 个节点，将其收紧到候选值的 1.0022 倍。D₂ 条件分类重放 623,198 个节点，计算范围只包括已经具有 D₂ 对称的构型。Windows 检出若会转换换行符，可用 `git clone -c core.autocrlf=false URL` 保留已有证书所固定的源文件字节。 [研究索引](RESEARCH_INDEX.md#十点全局锐界与唯一性)

### 十点全局锐界的最终证书

接受十点候选根、径向带、内边、相邻外角和近对径配对后，运行以下标准库入口。它重算 44 阶接触子式、两个二阶变分块、12 个 Gram 块、15 个接触邻域以及六类点对的 50,267 个零补偿覆盖节点，并逐项比对固定报告。 [完整证明](../studies/ten-point-sharp-contacts/README.md) · [全域复核报告](../studies/ten-point-sharp-contacts/global_verification_report.json)

```text
python -B -S -O studies/ten-point-sharp-contacts/verify_sharp.py
```

## 编译十点英文论文

在 [论文目录](../studies/ten-point-sharp-contacts/manuscript/README.md)中使用 TeX Live。

```bash
latexmk -pdf mordell-n10-proof.tex
```

[已编译 PDF](../studies/ten-point-sharp-contacts/manuscript/mordell-n10-proof.pdf) · [单文件 LaTeX 源码](../studies/ten-point-sharp-contacts/manuscript/mordell-n10-proof.tex) · [Zenodo 第 1 版与 DOI](https://doi.org/10.5281/zenodo.24537890)

## 编译十二点英文论文

进入 [论文目录](../studies/twelve-point-sharp-global/manuscript/README.md)，使用 TeX Live 编译。

```bash
latexmk -pdf mordell-n12-proof.tex
```

[已编译 PDF](../studies/twelve-point-sharp-global/manuscript/mordell-n12-proof.pdf) · [单文件 LaTeX 源码](../studies/twelve-point-sharp-global/manuscript/mordell-n12-proof.tex)

## 十二点全局锐界的依赖顺序

```bash
python -B -S -O studies/twelve-point-removal-domain/verify_all.py
python -B -S -O studies/twelve-point-ward-upper/verify_all.py
python -B -S -O studies/twelve-point-ward-radii/verify_all.py
python -B -S -O studies/twelve-point-sharp-global/verify_all.py
```

以上命令从仓库根目录运行，只需 Python 标准库。它们依次复核删点必要域、Ward 缺额上界、内三外九分带和最终锐界。最后一步重算真实根、接触方程、十二个 Gram 块和十四个局部盒，再重放 728,050 个节点的零补偿覆盖。 [完整证明](../studies/twelve-point-sharp-global/README.md) · [固定输入](../studies/twelve-point-sharp-global/source_manifest.json)

## 早期精确接触与分带上界

```bash
python -B -S -O studies/twelve-point-sharp-contacts/verify_all.py
python -B -S -O studies/twelve-point-banded-upper/verify_all.py
```

两个入口分别复核锐接触的局部证书和早期分带非锐上界。 [接触](../studies/twelve-point-sharp-contacts/README.md) · [707,469 节点分带覆盖](../studies/twelve-point-banded-upper/README.md)

## Ward 全局证书与解析梯度

```bash
python -B -S -O studies/twelve-point-ward-upper/verify_all.py
```

该命令用标准库重放268239个节点并重建精确 Gram 块及 Ward 修正。`--record-report` 保存实际报告和节点进度。[证书及固定输入](../studies/twelve-point-ward-upper/README.md)

在 Jacobian 0.23.0 环境中可生成含 Ward 项的完整梯度。输出为 `work/jacobian-gradient-ward/gradient.json`，可由既有 `Residual` 读取。统一入口的 `--jacobian` 也会运行此生成器。[实现](../scripts/build_ward_gradient.py)

```bash
python -B scripts/build_ward_gradient.py
```

## 历史 301/300 界与结构核验

```bash
python -B -S -O studies/twelve-point-kernel-refinement-2/verify_all.py
python -B -S -O studies/jacobian-gradient/verify_all.py
python -B -S -O studies/twelve-point-subset-domain/verify_all.py
python -B -S -O studies/stationary-kernel/verify_all.py
```

全部正式接受仅需Python标准库。第一项默认重放229113个节点，约3分钟，并重新计算全部Gram块、真实根和整数可达值。证明M₁₂<(301/300)V₁₂。梯度接受器验证29份原生结果的完整系数恒等式，不重启Jacobian。三点域核对已接受九点全域证据，未重新运行九点大覆盖。Ward程序核对带force残差的恒等式及结构化零形式，不宣称任意点自动驻定。

统一入口会复核历史证书和十二点完整依赖链。加 `--jacobian` 可额外运行后端并重算有理 Ward 核的组合梯度，输出保存在 `work/`。

## Jacobian 与历史十二点 3% 全局证书

```bash
python -B -S -O studies/twelve-point-kernel-refinement/verify_all.py
python -B -S -O studies/jacobian-assist/verify_all.py
```

第一个命令实际重放87385节点、全部Gram矩块和可达值比较，约65秒；证明M₁₂<103V₁₂/100。第二个只核对已发生的Jacobian计算记录及独立有理检查，不要求安装或重启Jacobian。两者均接入统一默认入口。原15%全域覆盖仍保存并照常验证。

要重算真实Jacobian后端与stdio调用，在完成[固定版本安装](../studies/jacobian-assist/README.md)后执行统一入口的`--jacobian`选项；非默认解释器可用`--jacobian-python`指定。新核严格接受不依赖Jacobian，Windows配置未启用PPL、Singular、QEPCAD。

更新于 2026-11-09。

所有命令均在仓库根目录运行，除非另行注明。默认接受只需要 Python 标准库；解析证明与外部论文输入还需阅读正文。

## 候选、必要域与正定核

以下五组正式接受均只需Python标准库，关键判断在`-O`下保留：

```bash
python -B -S -O studies/candidate-global-screen/verify_all.py
python -B -S -O studies/maximizer-domain/verify_all.py
python -B -S -O studies/candidate-basin/verify_all.py
python -B -S -O studies/candidate-kernel/verify_all.py
python -B -S -O studies/twelve-point-kernel-upper/verify_all.py
```

[候选专题](../studies/candidate-global-screen/README.md)核对1000次已保存数值记录的来源与汇总，并重放真实根、精确对称与点对类型证书；它不重新运行搜索，也不把频率变成全局证明。[必要域](../studies/maximizer-domain/README.md)核对已验收的八九点证据绑定，精确重算十点整数下界、Schwarz端点及非线性排除；完整八九点覆盖仍由下述独立重放命令执行。[局部上界](../studies/candidate-basin/README.md)重放真实根与整个扩大盒的Hessian负性，而非只检查候选点处特征值。

[正定核专题](../studies/candidate-kernel/README.md)核验精确矩恒等式及原始数值核的有理失败见证；无余量majorant仍不成立。[十二点全局上界](../studies/twelve-point-kernel-upper/README.md)另行精确接受增加21/10000余量后的连续majorant，重算整数可达值与比值比较、真实候选值下端，以及37053节点的完整树。该入口约30秒，纯标准库；统一默认入口也实际重放完整覆盖，不用已有零未决报告跳过计算。它证明M₁₂<23V₁₂/20，不证明候选锐界或最大构型分类。

数值搜索另外需要NumPy；SDP发现需要NumPy、SciPy、CVXPY及相应求解器。发现依赖不参与正式接受，复现浮点搜索或求解器不能替代连续域证明。各次发现记录及具体运行参数随专题保存。

## 11月8日四环、非线性相位与高点数认证

以下正式接受只需要Python标准库：

```bash
python -B -S -O studies/four-ring-rigidity/verify_all.py
python -B -S -O studies/phase-deficit-sharp/verify_all.py
python -B -S -O studies/family-exclusion-nov8/verify_all.py
python -B -S -O studies/validated-maxima-nov8/verify_all.py
python -B -S -O studies/validated-maxima-nov8/check_integrity.py
```

四组正式检查已接入统一入口。它们固定引用前轮代码、整数种子或角向数据；复制单个新目录而遗漏所列依赖会被拒绝。统一入口在临时副本运行，避免相位与家族程序生成的报告改写冻结文件。新的局部证书仍使用384位整数区间，所有接受判断在`-O`下执行；高精度发现不属于正式接受依赖。

## 11月5日一般点数与局部认证

以下均只需标准库，接受判断在 `-O` 下保留：

```bash
python -B -S -O studies/ring-rigidity/verify_all.py
python -B -S -O studies/phase-packing/verify_all.py
python -B -S -O studies/finite-search-nov5/verify_all.py
python -B -S -O studies/validated-maxima/verify_all.py
python -B -S -O studies/validated-maxima/check_integrity.py
```

统一入口 `scripts/verify_current.py` 也执行上述四组正式核验。相位程序会生成报告，统一入口将它复制到临时目录运行；其余三组默认不改写冻结报告。局部认证拒绝伪造预条件矩阵、Hessian合同、偏移中点和固定数据篡改，记录另见[拒绝检查](../studies/validated-maxima/integrity_report.json)。

[搜索复现](../studies/finite-search-nov5/README.md)另需NumPy，[高精度驻点发现](../studies/validated-maxima/discover.py)另需mpmath；两者只生成候选。正式下界与驻点存在、稳定性接受不依赖数值优化器。实际执行范围及所有作用域见[本轮研究记录](NOV5_RESEARCH.md)。

## 九点与一般点数结构

九点固定上游与完整解析推导见[九点专题](../studies/nine-point-global/README.md)和[证明正文](../studies/nine-point-global/PROOF.md)。首次复核在独立环境安装所列依赖：

~~~powershell
python -m venv .venv-n9
.venv-n9\Scripts\python.exe -m pip install -r studies/nine-point-global/vendor/n9/requirements.txt
.venv-n9\Scripts\python.exe -B studies/nine-point-global/verify_global.py
~~~

该入口默认从完整初始域重新运行，不使用 `--resume` 复用旧零未决结果；`--check-inputs` 仅核对固定字节，不执行证明。只有实际完整运行成功后，才可用 `--record-report` 保存本地报告。本仓库的实际重放与文献原始证书分别记录；不能把下载的零未决报告当成本地重新运行。

[九点实际重放记录](../studies/nine-point-global/reports/replay.json)保存完整初始域的31613个处理盒、15807个终端盒和0未决结果，全部8个上游检查实际执行。记录绑定具体输入与软件版本；默认轻量接受与重新运行完整覆盖应分开理解。

一般点数的连续相位相容性、环对缺额及有限有理见证见[结构研究](../studies/general-structure/README.md)，检查只需 Python 标准库：

```bash
python -B -S -O studies/general-structure/verify_all.py
```

该检查认证环族内的相位结构与明确缺额；不把受限环族中的改善称为全部十二点构型的最优性证明。

十点严格比较只需标准库：

```bash
python -B -S -O scripts/verify_ten_point_transition.py
```

它用精确整数复核 Δ/C₁₀>1，不证明这个见证达到 M₁₀；转换推导见[十点证明](TEN_POINT_TRANSITION.md)。

## 八点完整域证书与桥接

Ji–Xu–Yu固定核证书的首次完整重放使用独立环境：

~~~powershell
python -m venv .venv-n8
.venv-n8\Scripts\python.exe -m pip install -r studies/eight-point-global/vendor/n8/requirements.txt
.venv-n8\Scripts\python.exe -B studies/eight-point-global/verify_global.py
~~~

这会从完整初始盒重新运行六个原始脚本及准确桥接，原始断言保持启用；不读取已保存的零未决结果来跳过覆盖。固定输入及MIT/CC BY署名见[全局目录](../studies/eight-point-global/README.md)。基础统一入口只审核已验收记录、输入绑定并重算桥接；需要统一入口重新运行完整全域时，在上述环境运行 `scripts/verify_current.py --global-eight`。

旧局部树的未决盒作为历史计算记录保留；其 `full_eight_point_exclusion_proved=false` 表示那棵坐标树未展开完成，不撤回新全域核的全局结论。

## 当前幂和与历史八点局部路线

```bash
python -B -S -O scripts/verify_current.py
```

此入口核对当前导航的本地链接，将两组固定输入复制到临时目录，再运行：

- `power-moment/verify_all.py`：四个旧精确入口，包含代数、结构、参考谱及11个目标盒。
- `radial-gap/verify_all.py`：包含已有 `eight-point/verify_all.py` 的两个精确入口、上传统一包的14个标准库入口，以及新的径向—角向常数和实际点见证。新门槛是 E≤1/1200、对数缺口 E/32；上传原包的49条哈希也会核对。可选 SymPy 根配对测试未执行。

仓库文件不因重放而更新计时。这两个历史程序保留 `full_eight_point_exclusion_proved=false`，表示各自局部证书未完成全覆盖；当前全局结论见 `eight-point-global/reports/replay.json`，其完整重放标志为true。

仅重放本轮径向专题及必需输入：

```bash
python -B -S -O studies/radial-gap/verify_all.py
```

[新证明页](../studies/radial-gap/README.md)给出全角度能量比较、一般真实点假设与七点锐界依赖。原统一 ZIP 固定保存，所有脚本在临时副本运行。新包只需标准库，且不依赖32MB首三次图整数对象。

## 联合物理系统与部分覆盖

当前完整续算入口先重放完整父链，再核对上传证书、精确力余项/Newton、相关点差/复余项/二列Gram、共同子集预算、历史119/80半径、二阶Schwarz半径、旧椭圆–Schur半径、19dbbd3前缀防伪、平移子集及力方程总树，共10个接受入口：[11月4日证明与执行范围](../studies/joint-refinement/NOV4_PROGRESS.md)。

~~~bash
python -B -S -O studies/joint-refinement/verify_force.py
~~~

也可在当前基础导航、幂和与径向检查之后一并运行：

~~~bash
python -B -S -O scripts/verify_current.py --refinement
~~~

该命令包含旧联合覆盖，只重放一次旧覆盖树。新专题[证明与报告](../studies/joint-refinement/README.md)明确保留未排空状态；历史离线包仍是当时的冻结快照。

[全局二次证明](../studies/joint-refinement/GLOBAL_QUADRATIC.md)给出150组标量二次极值核对、1152个独立 Cartesian 角点核对及实际非空大盒基准。该阶段节点明确标记算法2或3，较早节点仍按算法1重放。仅核对输入哈希的 `--check-fixed-inputs` 会明确输出 `proof_replay_performed=false`，不能替代完整重放。

算法4继续加入[中心化切片与质量对偶](../studies/joint-refinement/CENTERED_MASS.md)，核对8组切片、1208个可行顶点记录，以及违反交换凸性时的内部极大反例。各版本节点均按记录版本重放。

父阶段算法5加入[精确质量范围与参数包络](../studies/joint-refinement/MASS_DUAL_ENVELOPE.md)，以独立面枚举、255条 Cartesian 顶点记录、264个包络查询及24组穷举参数最小化核对新算术。森林仍逐节点按原算法版本重放。

父阶段[联合证明](../studies/joint-refinement/JOINT_STABILITY.md)给出内点条件 min|qᵢ|²<3/4、严格四阶径向预算与旧椭圆的两个参数包络。新算术独立穷举267220对整数参数，并按系数核对平方和分解、105个 Bernstein 查询与201个质量参数；六份伪造覆盖必须被拒绝。

当前新增 `--nov2-prefix-already-replayed`，仅当19dbbd3此前已经验收时使用：复用94399个旧处理步骤及祖先链，要求70个旧算术输入逐字节不变，仍逐节点重放全部新增步骤。首次复核使用不带跳过参数的默认完整命令。

~~~bash
python -B -S -O studies/joint-refinement/verify_force.py --nov2-prefix-already-replayed
~~~

[执行记录](../studies/joint-refinement/reports/force_execution.json)明确列出本次实际范围。更早的 `--accepted-prefix-already-replayed` 固定8be9f91的60791个处理步骤与61个旧输入；19dbbd3历史阶段曾使用它重放33608个新增步骤。旧选项保留其原语义。

更早的 `--checkpoint-already-replayed` 仍对应768598a的25790步及50个旧算术输入；`--parent-already-replayed` 对应e846b8e父链及36个旧输入。它们不是本次实际使用的前缀模式。

[力方程联合证明](../studies/joint-refinement/FORCE_CLOSURES.md)核对312个复Jacobian条目、24个精确余项、3个已知目标力的Newton像，以及局部圆盘不确定而终点点距可用的条件外包；254个指示向量模式核对完整Hessian必要谱条件，8份伪造覆盖必须被拒绝。上传门槛729/1000按全部多项式系数复核。新增接受检查不使用 `assert`，`-O` 不会跳过它们；原ZIP完整保留。

[新的独立检查](../studies/joint-refinement/EDGE_REMAINDERS.md)另外核对448条点差记录、256个复余项分量、两种必要像各16个已知解，以及84个复Gram主子式；11种伪造检查点必须被拒绝。另有质量7、旧椭圆内的严格探针加强见证，单独运行 `python -B -S -O studies/joint-refinement/verify_mass7_gram.py` 可复算其有理反射、全部127个旧不等式和负主子式。该演示不作为总树叶的依赖。原编号10在19dbbd3阶段已完整关闭；11月4日仅导入旧叶9与55820的两棵部分树，旧14盒没有新增整盒关闭。这条历史路线的原区域仍0–9，保存28个开放后代盒；全部新增步骤已独立重放，但该树未逐盒排空。当前八点全局结论由完整核证书承担。

[新子集检查](../studies/joint-refinement/SUBSET_BUDGET.md)核对1968个准确子集恒等式及重心包围，并验证真实单叶关闭与原父区域关闭的区别。[119/80半径证明](../studies/joint-refinement/TARGET_RADIUS.md)中的四次非负分解、严格有理比较和边界导数恒等式由脚本检查；全体多项式的Schwarz解析桥梁需阅读正文，七点完整驻点分类没有在本轮重建。

[二阶Schwarz核对](../studies/joint-refinement/verify_schwarz2_radius.py)检查231/160常数与0处一次项消失；[旧椭圆–Schur核对](../studies/joint-refinement/verify_ellipse_schur_radius.py)检查23/16的二次项与严格有理间隙；[平移子集核对](../studies/joint-refinement/verify_translated_subset.py)独立核对1968个实际角点恒等式、相关重心包围、5个准确质量7保留盒、连续严格加强、边界等号与作用域。圆盘映射的解析桥梁仍须阅读证明，七点完整驻点分类未在本轮重建。

`reports/force_cover.json` 是最新力方程总账；`reports/joint_cover.json` 和 `reports/cover.json` 分别保留e846b8e、92fbc4d父快照报告。`summarize_frontier.py` 只核对2f25467到92fbc4d的历史边界，不能替代最新增量的算术重放。

基础入口默认不重复耗时较长的60021节点覆盖重放。加上新专题：

~~~bash
python -B -S -O scripts/verify_current.py --joint
~~~

单独重放新专题及其必需旧输入：

~~~bash
python -B -S -O studies/joint-closure/verify_all.py
~~~

接受入口核对等价多项式模型、真实驻点盒和覆盖树；所有21个开放区域都显式保留。接受通过表示这些有限证书正确重放，完整排空状态仍为 false。[解析等价证明与续算命令](../studies/joint-closure/README.md)

## 保留的全局低阶矩耦合

这项检查需要旧首三次图的32MB整数证书，默认轻量入口不会隐式下载或跳过它。用原2026-10-16证明包重放：

```bash
python -B -S -O studies/algebraic-gap/verify_all.py --source-archive PATH_TO_FIRST3_ZIP
```

也可一次执行全部当前入口：

```bash
python -B -S -O scripts/verify_current.py --refinement --first3-archive PATH_TO_FIRST3_ZIP
```

[本轮证明页](../studies/algebraic-gap/README.md)列出准确源包名和哈希；完整新离线包只携带3个必要旧文件，解压后无需额外参数。该入口重新构造结果式、逐项重放14179个整数系数、验证齐次权和七个乘子范数，再用精确分数核算全局楔形下界。它没有重跑旧零矩构型的全部分类；这个局部方法的完整八点排除标志仍为 false。

## 保留的两阶段局部能量证书

只验证最新专题可运行：

```bash
python -B -S -O studies/eight-point/verify_all.py
```

[最新离线包](../studies/eight-point/mordell-eight-point-energy-2026-11-01.zip)解压后也使用这条命令。固定输入由 `eight-point/source_manifest.json` 约束；包内报告应当与重新计算结果完全相同。可用 `eight-point/build_package.py` 从已固定输入确定性重建最新能量 ZIP；首阶段 ZIP 保持原字节。

## 既有一般 n 的累计检查

```bash
python -B -S -O studies/annular-layer/verify_all.py
```

该入口累计重放28个所列程序，覆盖层数、能量及百点条件证书。它不会执行所有历史巨型网格、重建所有六七点外部分类，或完成八点全域消元。

较早构型专题的标准库检查：

```bash
python -B -S -O studies/configuration-bounds/verify_all.py
```

其他专题以[研究索引](RESEARCH_INDEX.md)所链接的各自首页为准。部分旧入口会重写本专题的计时报告；需保留干净工作区时，在副本或对应离线包中运行。

## 历史包与当前网页

历史 ZIP 是冻结快照；当前 README、证明状态页可能随后更新。`configuration-bounds/status_updates.zip` 中的状态快照由自己的清单检查，不要求与当前网页逐字相同。当前 `PROOF_STATUS.md` 在本地专题清单里的字节数与哈希随网页状态更新；历史 ZIP 与其快照清单保持原字节。

哈希保证字节一致；有理程序保证所列运算与有限检查；数学桥梁与全覆盖量词必须由证明及实际穷尽证据承担。[旧八点方法的开放域记录](../studies/eight-point/OPEN_BRANCHES.md)作为历史保留；当前剩余系统由新的全域核接合排除。
