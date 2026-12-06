# Mordell 距离乘积研究 · Mordell Distance Product Research

[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0_%C2%B7_63_Modules_%C2%B7_0_sorry-0f766e?style=flat-square)](formalization/README.md)
[![Zenodo DOI](https://img.shields.io/badge/Zenodo_DOI-10.5281%2Fzenodo.24537890-1d4ed8?style=flat-square)](https://doi.org/10.5281/zenodo.24537890)
[![Interactive Portal](https://img.shields.io/badge/Web_Portal-GitHub_Pages-6d28d9?style=flat-square)](https://harrykane8816627373-cell.github.io/mordell-research/)
[![Pure Python Stdlib](https://img.shields.io/badge/Certificates-Pure_Python_Stdlib-334155?style=flat-square)](docs/REPRODUCING.md)

蒋丰灿（Fengcan Jiang）研究项目，推导、精确证书与代码包含 AI 协作。更新于 **2026-12-07**。

> **交互式门户与构型可视化**：[在线门户（GitHub Pages）](https://harrykane8816627373-cell.github.io/mordell-research/) · [门户源码](docs/index.html)
>
> **快速导航**：[当前证明状态](studies/configuration-bounds/PROOF_STATUS.md) · [Lean 4 形式化（63 模块）](formalization/README.md) · [复现指南](docs/REPRODUCING.md) · [研究索引](docs/RESEARCH_INDEX.md) · [仓库状态约定](docs/REPOSITORY_STATUS.md)

---

## 核心问题与两大全局锐界

在质量归一化下，研究复平面上 $`n`$ 点平方距离乘积的最大值与唯一极值构型：

$$
M_n = \max_{\sum_{i=1}^{n} |z_i|^2 = n} \prod_{1 \le i \lt j \le n} |z_i - z_j|^2.
$$

| 案例 | 全局锐值与唯一构型 | 覆盖规模 | 论文与精确证书 |
| --- | --- | --- | --- |
| **十点（n = 10）** | $`\mathbf{M_{10} = C_{10} \approx 5.3823025895657 \times 10^{10}}`$ <br> 三层 **2-4-4**（$`D_2`$：内层对径点 + 两同心矩形），旋转与重排下唯一 | 50,267 节点，零补偿，零未决 | [英文论文 PDF](studies/ten-point-sharp-contacts/manuscript/mordell-n10-proof.pdf) · [LaTeX](studies/ten-point-sharp-contacts/manuscript/mordell-n10-proof.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24537890) · [证明与证书](studies/ten-point-sharp-contacts/README.md) · [全域复核报告](studies/ten-point-sharp-contacts/global_verification_report.json) |
| **十二点（n = 12）** | $`\mathbf{M_{12} = C_{12} \approx 2.599464093232166 \times 10^{14}}`$ <br> 三层 **3-3-6**（$`D_3`$：内中正三角形 + 外层双共圆正三角形），旋转与重排下唯一 | 728,050 节点，零补偿，零未决 | [英文论文 PDF](studies/twelve-point-sharp-global/manuscript/mordell-n12-proof.pdf) · [LaTeX](studies/twelve-point-sharp-global/manuscript/mordell-n12-proof.tex) · [证明与证书](studies/twelve-point-sharp-global/README.md) · [精确复核报告](studies/twelve-point-sharp-global/verification_report.json) |

---

## Lean 4.28.0 形式化进度

`formalization/` 目录现包含 **63 个模块**与 **110 条公理审计定理**（[AxiomAudit.lean](formalization/AxiomAudit.lean)），全量构建通过、零 `sorry`、仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`：

- **通用解析与必要域**：紧性、无碰撞、复驻点、Ward 恒等式、二阶变分非正性，以及 **`Mordell.SubsetDomain`**（离散 Parseval 边界恒等式、严格真子集矩界、十点 $`d > 2/5, u \lt 81/50`$ 与十二点 $`d > 1/3, u \lt 121/72`$ 全局必要域）和 **`Mordell.TwelveDomainBridge`**（桥接必要域、内层 3 点与 6 个有符号根盒）。
- **候选根盒与等号唯一性**：十点五变量根盒、十二点 23 坐标 256-bit 根盒、轨道对称性、两案等号恢复与 **`Mordell.TenOuterCycle`**（四类几何余弦区间与八外点 `ZMod 8` 循环步等价性及纯几何零和修正）。
- **44×44 接触修正系统与具体锐核**：**`Mordell.TwelveContactCert`** 与 **`Mordell.TenContactCert`** 在 Lean 核内直接验证双案 44×44 接触线性系统非奇异（`IsUnit M.det`）、解误差 $`\le 2^{-112}`$ 且全部 12 + 14 块接触修正 Gram/变分矩阵严格正定，直接衔接 **`Mordell.TwelveKernel`** 与 **`Mordell.TenKernel`** 的全局唯一性归约定理。
- **全 14 局部接触盒、扩展回放与快速线性求解**：**`Mordell.LocalContact`** 与 **`Mordell.TwelveLocalBoxes`** 经精确区间 LDLᵀ 在核内认证十二点全部 14 个局部接触盒（13 个 3×3 内部盒 + 边界盒 12 的 2×2 切向 Hessian 及 $`G_t > 0`$）；**`Mordell.ExtendedReplay`** 支持五类覆盖动作与清分母三次叶；**`Mordell.IntervalLinear`** 提供 $`O(m^3)`$ 列表核内区间线性认证器。

> 两案全局锐界已由论文与纯 Python 标准库精确证书给出；Lean 中仍待分片回放十点 50,267 节点与十二点 728,050 节点完整覆盖树中其余非接触数值叶子以及径向分带禁区覆盖树。详见 [Lean 形式化文档](formalization/README.md) 与 [证明状态总表](studies/configuration-bounds/PROOF_STATUS.md#lean-形式化进度)。

---

## 各点数结果总览

| 范围 | 结论与入口 |
| --- | --- |
| **2 至 5 点** | $`M_n = n^n`$，等号为单位正 $`n`$ 边形。[五点与既有证明](studies/earlier-results/README.md) |
| **6、7 点** | $`M_6 = 6^{15}/5^{10}`$，$`M_7 = 7^{21}/6^{15}`$，等号为原点加相应正多边形（引用 Faugère–Svarts 物理驻点分类）。[证明与依赖审计](studies/earlier-results/six_seven_coverage_audit.md) |
| **8 点** | $`M_8 = 8^{28}/7^{21}`$，等号为原点加半径 $`\sqrt{8/7}`$ 正七边形。[证书复现](studies/eight-point-global/README.md) · [解析桥接](studies/eight-point-global/PROOF_BRIDGE.md) |
| **9 点** | $`M_9 = 9^{36}/8^{28}`$，等号为原点加半径 $`\sqrt{9/8}`$ 正八边形。[证明与证书复现](studies/nine-point-global/README.md) |
| **10 点** | $`M_{10} = C_{10}`$，2-4-4 对径内点与两同心矩形给出唯一等号轨道。[全局锐界](studies/ten-point-sharp-contacts/README.md) · [精确值](studies/ten-point-contact-geometry/README.md) · [证明链](docs/REPRODUCING.md#十点全局范围与局部锐界) |
| **11 点** | 尚未确定全局锐值与全部最大构型；已认证严格局部极大轨道。[局部极大区间认证](studies/validated-maxima/README.md) |
| **12 点** | $`M_{12} = C_{12}`$，3-3-6 真实 $`D_3`$ 构型的全局锐值及唯一性。[英文论文与复现](studies/twelve-point-sharp-global/manuscript/README.md) |
| **一般 n 与结构** | 一般锐值仍开放；已有严格可达下界、真子集必要域、环人口刚性、连续相位相容性、层数界与局部稳定性证书。[证明状态总表](studies/configuration-bounds/PROOF_STATUS.md) · [一般结构](studies/general-structure/README.md) |

八、九点的全局核与计算机辅助证明归于 **Xiang Ji、Tiancheng Xu、Wensheng Yu**。本仓库保留固定来源、许可与署名，并独立重放其证书。[原预印本](https://arxiv.org/abs/2611.03088v1)

---

## 快速复现

所有正式接受脚本仅依赖 Python 标准库；Windows 上建议使用 `-c core.autocrlf=false` 检出以保护冻结证书的 SHA-256 字节：

```bash
# 1. 构建并审计 Lean 4 形式化（63 模块，110 条公理检查）
cd formalization && lake exe cache get && lake build && lake env lean AxiomAudit.lean

# 2. 复核十点最终全局锐界（50,267 节点）
python -B -S -O studies/ten-point-sharp-contacts/verify_sharp.py

# 3. 复核十二点完整全局锐界依赖链（728,050 节点）
python -B -S -O studies/twelve-point-removal-domain/verify_all.py
python -B -S -O studies/twelve-point-ward-upper/verify_all.py
python -B -S -O studies/twelve-point-ward-radii/verify_all.py
python -B -S -O studies/twelve-point-sharp-global/verify_all.py

# 4. 运行维护导航与标准库核心套件检查
python -B -S -O scripts/verify_current.py
```

---

## 仓库结构（5 个一级目录）

根目录已收拢为 **5 个清晰的一级目录**，原 96 个平铺专题统一迁入 [`studies/`](studies/README.md)（平级相对路径不变，从而 **100% 保持全部 108 份 SHA-256 清单与 377 个精确验证脚本原字节完整**；原扁平快照已永久保存于 Git Tag `archive-flat-layout-2026-12-06`）：

```text
mordell-research/
├── README.md          # 项目总览与快速入口
├── docs/              # 交互式 GitHub Pages 门户 (index.html)、复现指南、研究索引与仓库约定
├── formalization/     # Lean 4.28.0 形式化库（63 模块，110 条公理审计定理，零 sorry）
├── papers/            # 论文与预印本汇总入口（十点 Zenodo、十二点及小点数 PDF/LaTeX）
├── scripts/           # 统一验证与依赖链重放脚本
└── studies/           # 全部 96 个冻结研究与精确证书专题（见 studies/README.md 分类索引）
```

| 我想找 | 入口 |
| --- | --- |
| 交互式构型可视化、Lean 模块与全目录检索 | [在线门户](https://harrykane8816627373-cell.github.io/mordell-research/) · [docs/index.html](docs/index.html) |
| 读论文、下载 PDF 或编译 LaTeX | [论文总目录](papers/README.md) · [十点论文](studies/ten-point-sharp-contacts/manuscript/README.md) · [十二点论文](studies/twelve-point-sharp-global/manuscript/README.md) |
| 构建 Lean 4 形式化、查看全部 63 个模块 | [Lean 形式化说明](formalization/README.md) · [AxiomAudit.lean](formalization/AxiomAudit.lean) |
| 核对定理、适用范围与外部依赖 | [证明状态总表](studies/configuration-bounds/PROOF_STATUS.md) |
| 运行精确证书、查完整依赖链 | [复现指南](docs/REPRODUCING.md) |
| 浏览全部 96 个研究专题 | [专题分类总索引](studies/README.md) · [研究索引](docs/RESEARCH_INDEX.md) · [仓库状态约定](docs/REPOSITORY_STATUS.md) |
| 了解十二点上界到锐界的推导过程 | [候选与核研究记录](docs/CANDIDATE_KERNEL_RESEARCH.md) |
| 查作者原稿及早期证明 | [原稿档案](studies/source-review/README.md) · [既有证明](studies/earlier-results/README.md) |

---

**English Summary.** This repository studies the planar Mordell distance product problem $`M_n = \max_{\sum |z_i|^2 = n} \prod_{1 \le i \lt j \le n} |z_i - z_j|^2`$. Exact, zero-undecided computer-assisted proofs establish the sharp values and unique maximizing orbits for both $`n=10`$ (50,267 nodes, 2-4-4 $`D_2`$, [Paper](studies/ten-point-sharp-contacts/manuscript/README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24537890)) and $`n=12`$ (728,050 nodes, 3-3-6 $`D_3`$, [Paper](studies/twelve-point-sharp-global/manuscript/README.md)), alongside a zero-`sorry` Lean 4.28.0 formalization library (63 modules, 110 audited theorems, including kernel-checked 44×44 contact systems and all 14 n=12 local contact boxes) in [`formalization/`](formalization/README.md) and a bilingual interactive web explorer at [`docs/index.html`](docs/index.html).
