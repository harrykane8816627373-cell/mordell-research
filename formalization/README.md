# Mordell 问题的 Lean 4 形式化

`lean-toolchain` 固定 **Lean 4.28.0**，`lake-manifest.json` 锁定 Mathlib 及传递依赖。当前形式化库包含 **67 个 `Mordell.*` 模块**，[AxiomAudit.lean](AxiomAudit.lean) 对 **124 条核心定理**执行公理依赖审计：全量构建零错误、零警告、零 `sorry`，全部定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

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
| 严格真子集与必要域 **（新增）** | `SubsetDomain` | 基于单位圆移位 $`N`$ 次单位根的初等离散 Parseval 边界恒等式，推出任意全局极大构型的严格真子集内部质量上界 `strict_subset_mass_bound`，一般最小点距下界 `min_distanceSq_of_maximizer` 与最大平方半径上界 `max_normSq_of_maximizer`，并实例化十二点（$`d > 1/3`$，$`u \lt 121/72`$）与十点（$`d > 2/5`$，$`u \lt 81/50`$）必要域。 |
| 十点候选与等号唯一 | `Candidate`, `RootData`, `RootBox`, `Rigidity`, `TenEquality`, `TenVariation`, `TenWard`, `TenPoint` | 五条代数方程在有理盒中恰有一根，核内验收预条件压缩并给出可达下界；径向罚项与有限整数检查锁定 $`2,4,4`$ 人口，Chebyshev 特征恢复全部层矩并推出唯一轨道；两个二阶变分块给出非负预算，Ward、径向力、质量、人口和循环角类修正总和为零。 |
| 十点外角循环等价 **（新增）** | `TenOuterCycle` | 证明四类外角余弦区间 $`(59/100, 39/50)`$、$`(-1519/5000, 271/1250)`$、$`(-237121/250000, -6903/15625)`$、$`(-\infty, -31/32)`$ 两两互斥；对满足相邻夹角与近对径配对约束的八外点循环次序，证明纯几何余弦指标与 `ZMod 8` 循环步完全等价（`outerAngleIndicator_eq_cyclicStep`），并导出纯几何形式的角度零和修正 `tenOuterAngleClass_pairSum_zero`。 |
| 十二点候选与等号唯一 | `TwelveRootData`, `ForceSecant`, `TwelveSecant`, `GaugeRoot`, `TwelveRootBox`, `TwelveSymmetry`, `TwelveShape`, `TwelveCandidate`, `TriangleRigidity`, `SixPointLayer`, `TwelveEquality`, `TwelveRadial`, `TwelveWard`, `ExactTwelve`, `TwelvePoint` | 23 坐标中心与 $`2^{-80}`$ 根盒内唯一驻点（距中心 $`\le 2^{-205}`$），对称置换保持原盒，识别为四个正三角形轨道且三层半径严格有序、第三谐波支点非零；Vandermonde 与 Newton 恒等式恢复 $`3,3,6`$ 人口与旋转重排唯一轨道；五子区间 Bernstein 控制推出内带恰三点；前四谐波 Ward 修正块总和为零。 |
| 具体锐核组装 **（新增）** | `TwelveKernel`, `TenKernel` | 直接将存档正定矩阵盒 `twelve_gram_box_posDef` / `ten_gram_box_posDef` 接入具体分块特征并证明零矩即蕴含 `TwelveGramMoments` / `TenGramMoments`：十二点 12 块谐波 Gram 核 + 四块 Ward 修正组装出 `TwelveRootBox.isolated_sharp_of_kernel_bound`；十点 12 块谐波 Gram + $`2^{-40}`$ 刚性块 + 2 块二阶变分 + 5 族零和修正组装出 `sharp_ten_of_kernel_bound`。 |
| 矩阵区间正定性 | `GramCertificate`, `GramData`, `GramReplay` | 十点 12 个 Gram 块 + 2 个二阶变分块、十二点 12 个 Gram 块：核内验证三角合同变换的严格对角优势，推出区间内全部实对称矩阵严格正定。 |
| 44×44 接触线性系统与总装 **（新增）** | `IntervalLinear`, `TwelveContactCert`, `TenContactCert`, `SharpMaster` | `IntervalLinear` 提供预条件 $`\ell_\infty`$ 区间线性系统存在唯一性（`IsUnit M.det`）与 $`O(m^3)`$ 纯 `List ℤ` 核内快速验证器 `FastDyadicLinearCert`；`TwelveContactCert` 与 `TenContactCert` 在 Lean 核内直接验收两案 44×44 接触修正系统（解误差 $`\le 2^{-112}`$）及全部 12 + 14 块修正矩阵正定性；`SharpMaster` 给出端到端总装定理 `twelve_sharp_master` 与 `ten_sharp_master`。 |
| 全 29 局部接触盒与域桥接 **（新增）** | `LocalContact`, `TwelveLocalBoxes`, `TenLocalBoxes`, `TwelveDomainBridge`, `TenDomainBridge`, `TenRadial` | `LocalContact` 证明局部三次对数上界、精确 2×2 / 3×3 有理区间 LDLᵀ 正定性认证及三类接触盒定理；`TwelveLocalBoxes`（14 盒）与 `TenLocalBoxes`（15 盒，含 12 个 3×3 内部盒与 3 个 2×2 边界盒及 $`G_t > 0`$）核内认证两案全部 29 个局部接触盒；`TenRadial` 通过 6×6 径向 Gram 与一维六次 Bernstein 覆盖证明十点内层恰 2 点、外层 8 点；`TwelveDomainBridge` 与 `TenDomainBridge` 桥接必要域、精确六类点对根盒与十点无序点对计数 $`(1, 16, 8, 8, 8, 4)`$。 |
| 覆盖规则与扩展回放 **（新增）** | `BoxReplay`, `Cover`, `RationalLog`, `BernsteinTransform`, `BernsteinSplit`, `BernsteinInit`, `BernsteinLeaf`, `GridBernsteinReplay`, `ExtendedReplay` | 幂基到张量 Bernstein 精确转换、中点二分与向下舍入、奇次有理级数对数包络；`ExtendedReplay` 完整支持全部五类覆盖动作（`P` 几何剔除、`A` 切线叶、`Q` 二次对数缺额叶、`a..n` 局部接触盒叶、`0/1/2` 三轴二分）与十点清分母三次叶 `clearedCubic_controls_sound`。 |
| 十二点已有子树回放 | `TwelveInnerCover`, `TwelveInnerPolynomial`, `InnerCoverData`, `InnerCoverChecks`, `InnerInitData`, `InnerInitChecks` | 核验存档 `1.txt` 的 39 个节点前序覆盖与 500 个初始 Bernstein 系数的三次坐标变换、向下舍入及高次省略项下界，并衔接到有理幂基多项式比较。 |

---

## 全域证书的形式化边界与后续工作

两案的端到端总装定理 `twelve_sharp_master` 与 `ten_sharp_master`（`SharpMaster`）已将全部解析结构、44×44 接触系统、26 块修正 Gram/变分矩阵正定性、两案全部 29 个局部接触盒、精确径向内层人口、几何角循环与零和修正直接打通，目前仅保留两类大规模有限数值树的显式前提：

1. **完整非接触覆盖树数值回放**：十点 50,267 节点与十二点 728,050 节点完整覆盖树中，除十二点已回放的 39 节点 `1.txt` 内层子树与两案全部 29 个局部接触盒外的其余非接触数值叶子向 `ExtendedReplay` 的分片导入。
2. **径向禁区覆盖树的数值衔接**：把两案具体的二维/三维径向禁区覆盖树（如十二点 99,603 节点与十点 96,752 节点行覆盖树）接入 `TwelveRadial` 与 `TenRadial` 的输入前提。

在全部有限数值叶子完成 Lean 回放之前，两案的完整全局锐界与唯一性由论文与纯 Python 标准库精确验收器给出。 [十点全域证明](../studies/ten-point-sharp-contacts/README.md) · [十二点全域证明](../studies/twelve-point-sharp-global/README.md)

---

## 数据生成工具

- `tools/generate_root_data.py`、`tools/generate_gram_data.py` 与 `tools/generate_twelve_root_data.py` 从仓库既有证书生成 `RootData.lean`、`GramData.lean` 和 `TwelveRootData.lean`，Lean 构建时独立重新检查所有矩阵区间、逐对割线包络与压缩行和。
- `tools/generate_inner_cover.py` 生成 `InnerCoverData.lean`、`InnerCoverChecks.lean`（`--checks`）与 `InnerInitData.lean`（`--initial`），将整数控制检查拆分为独立定理以控制核内回放内存。
- `tools/generate_contact_cert.py`、`tools/generate_local_boxes.py`、`tools/generate_ten_local_boxes.py` 与 `tools/generate_ten_radial.py` 从两案冻结证书生成 `TwelveContactCert.lean`、`TenContactCert.lean`、`TwelveLocalBoxes.lean`、`TenLocalBoxes.lean` 与 `TenRadial.lean`，构建时由 Lean 核独立重新验证全部线性系统、29 个局部接触盒与一维六次 Bernstein 覆盖。
