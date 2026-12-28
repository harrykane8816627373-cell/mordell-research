# 冻结证书与研究专题目录 (`studies/`)

本目录集中存放原有 **96 个研究与精确证书专题**、十一点和十三至二十三点全局证明稿，以及 $n=3k+1$ 的旋转对称分类。专题平级归档，以保留验收脚本的相对路径。原扁平根目录快照见 Git Tag `archive-flat-layout-2026-12-06`。

> 建议通过 [中英文静态图册](../docs/index.html) 或下方按主题分组的快捷入口查找，新增的十一点、十三至二十三点证明稿见下表。

---

## 核心精选入口

| 专题 | 目录 | 说明 |
| --- | --- | --- |
| **二十四点全局最优性与唯一性** | [twenty-four-point/](twenty-four-point/README.md) | $2+8+14$，十二对对径点。用[短边与傅里叶平方和](twenty-four-point/SEPARATION.md)排除其他最大轨道，待独立复核 |
| **二十三点全局锐界与唯一性** | [twenty-three-point/](twenty-three-point/README.md) | 原点与十一对对径点，八个半径，两条镜轴，4,811,532 个节点，待独立复核 |
| **二十五点全局必要条件** | [twenty-five-point/](twenty-five-point/README.md) | 所有最大点均为 $3+8+14$ 分布，[傅里叶与短边检验](twenty-five-point/VECTORS.md)给出 1.00866 的乘积比上界，[方向检验](twenty-five-point/DIRECTIONS.md)限制短边转角和条数，取等轨道待证 |
| **$n=3k+1$ 旋转对称分类** | [three-k-plus-one/](three-k-plus-one/README.md) | 全部 $k\ge2$ 的对称类最优解，$k\ge9$ 完整 Hessian 失稳，25、46 点的单镜轴局部极大轨道 |
| **十点全局锐界与唯一性** | [`ten-point-sharp-contacts/`](ten-point-sharp-contacts/README.md) | $`M_{10}=C_{10}`$，50,267 节点零未决，含英文论文 PDF/TeX |
| **十一点全局锐界与唯一性** | [`eleven-point-global/`](eleven-point-global/README.md) · [DOI](https://doi.org/10.5281/zenodo.25128607) | 三内八外，216,889 节点，128 个相位区间，待独立复核 |
| **十二点全局锐界与唯一性** | [`twelve-point-sharp-global/`](twelve-point-sharp-global/README.md) | $`M_{12}=C_{12}`$，728,050 节点零未决，含英文论文 PDF/TeX |
| **十三点全局锐界与唯一性** | [`thirteen-point-global/`](thirteen-point-global/README.md) · [DOI](https://doi.org/10.5281/zenodo.25140902) | 四内九外，332,727 节点，128 个相位区间，待独立复核 |
| **十四点全局锐界与唯一性** | [`fourteen-point-global/`](fourteen-point-global/README.md) · [DOI](https://doi.org/10.5281/zenodo.25393356) | 四内十外，349,800 节点，256 个曲率区间，含英文预印本与验证包，待独立复核 |
| **十五点全局锐界与唯一性** | [`fifteen-point-global/`](fifteen-point-global/README.md) · [DOI](https://doi.org/10.5281/zenodo.25393453) | 四内十一外，563,213 节点，192 个曲率区间，含英文预印本与验证包，待独立复核 |
| **十六点全局锐界与唯一性** | [`sixteen-point-global/`](sixteen-point-global/README.md) · [DOI](https://doi.org/10.5281/zenodo.25393491) | 五内十一外，507,762 节点，192 个曲率区间，含英文预印本与验证包，待独立复核 |
| **十七点全局锐界与唯一性** | [`seventeen-point-global/`](seventeen-point-global/README.md) | 一近心、五中、十一外，1,050,702 节点，192 个曲率区间，待独立复核 |
| **十八点全局锐界与唯一性** | [eighteen-point-global/](eighteen-point-global/README.md) | 一近心、六中、十一外，1,221,253 节点，128 个曲率区间，待独立复核 |
| **十九点全局锐界与唯一性** | [nineteen-point-global/](nineteen-point-global/README.md) | 原点与三个正六边形，960,212 节点，256 个相位区间，待独立复核 |
| **二十点全局锐界与唯一性** | [twenty-point-global/](twenty-point-global/README.md) | 一近心、六中、十三外，两分支共 2,551,058 节点，待独立复核 |
| **二十一点全局锐界与唯一性** | [twenty-one-point-global/](twenty-one-point-global/README.md) | 一近心、七中、十三外，1,584,509 节点，待独立复核 |
| **二十二点全局锐界与唯一性** | [twenty-two-point-global/](twenty-two-point-global/README.md) | 原点与三个正七边形，1,847,629 节点，待独立复核 |
| **当前证明状态总表** | [`configuration-bounds/PROOF_STATUS.md`](configuration-bounds/PROOF_STATUS.md) | 全项目定理边界、Lean 进度与构型上下界总表 |
| **八点与九点全局重放** | [`eight-point-global/`](eight-point-global/README.md) · [`nine-point-global/`](nine-point-global/README.md) | Ji–Xu–Yu 外部全局核证书重放与严格子集桥接 |
| **一般点数结构与层数** | [`general-structure/`](general-structure/README.md) · [`annular-layer/`](annular-layer/README.md) | 连续相位相容性、严格环对缺额与 $`K > 0.51\sqrt{n}`$ 层数定理 |
| **真实局部极大区间认证** | [`validated-maxima/`](validated-maxima/README.md) · [`validated-maxima-nov8/`](validated-maxima-nov8/README.md) | 10–19 点及 25、35、42、46 点严格局部极大轨道认证 |

---

## 按研究方向分组

<details>
<summary><strong>十点专题 n = 10（44 个目录）</strong></summary>

- [ten-point-sharp-contacts](ten-point-sharp-contacts/README.md) · 最终全局锐界与唯一性（50,267 节点 & 论文）
- [ten-point-contact-geometry](ten-point-contact-geometry/README.md) · 五变量代数定义、等号刚性与秩 44 接触
- [maximizer-domain](maximizer-domain/README.md) · 全局最大点的必要两点域
- 径向、人口与阶段上界：[collapse-domain](ten-point-collapse-domain/README.md) · [ward-upper](ten-point-ward-upper/README.md) · [ward-radii](ten-point-ward-radii/README.md) · [ward-population](ten-point-ward-population/README.md) · [ward-inner-count](ten-point-ward-inner-count/README.md) · [counted-radii](ten-point-counted-radii/README.md) · [tail-exclusion](ten-point-tail-exclusion/README.md) · [banded-kernel](ten-point-banded-kernel/README.md) · [inner-pair](ten-point-inner-pair/README.md) · [banded-kernel-refined](ten-point-banded-kernel-refined/README.md) · [curved-kernel](ten-point-curved-kernel/README.md) · [refined-radii](ten-point-refined-radii/README.md) · [conditioned-inner](ten-point-conditioned-inner/README.md) · [radial-dispersion](ten-point-radial-dispersion/README.md) · [angular-radii](ten-point-angular-radii/README.md) · [angular-upper](ten-point-angular-upper/README.md)
- 外角序、内边与局部归约：[outer-angles](ten-point-outer-angles/README.md) · [outer-gap](ten-point-outer-gap/README.md) · [outer-moments](ten-point-outer-moments/README.md) · [tight-pairing](ten-point-tight-pairing/README.md) · [inner-edge](ten-point-inner-edge/README.md) · [inner-midpoint](ten-point-inner-midpoint/README.md) · [inner-field](ten-point-inner-field/README.md) · [outer-recovery](ten-point-outer-recovery/README.md) · [local-basin](ten-point-local-basin/README.md) · [pair-midpoints](ten-point-pair-midpoints/README.md) · [midpoint-budget](ten-point-midpoint-budget/README.md) · [weighted-pair-basin](ten-point-weighted-pair-basin/README.md) · [quartic-midpoints](ten-point-quartic-midpoints/README.md) · [pair-perturbation](ten-point-pair-perturbation/README.md) · [phase-sweep](ten-point-phase-sweep/README.md) · [joint-angular-inner](ten-point-joint-angular-inner/README.md) · [d2-cover](ten-point-d2-cover/README.md) · [saddle-exclusion](ten-point-saddle-exclusion/README.md)
- 半转分支完整分类：[half-turn-chart](ten-point-half-turn-chart/README.md) · [half-turn-dispersion](ten-point-half-turn-dispersion/README.md) · [half-turn-radial-cover](ten-point-half-turn-radial-cover/README.md) · [half-turn-radial-concavity](ten-point-half-turn-radial-concavity/README.md) · [half-turn-angle-neighborhoods](ten-point-half-turn-angle-neighborhoods/README.md) · [half-turn-phase-sweep](ten-point-half-turn-phase-sweep/README.md) · [half-turn-four-angle](ten-point-half-turn-four-angle/README.md)

</details>

<details>
<summary><strong>十二点专题 n = 12（13 个目录）</strong></summary>

- [twelve-point-sharp-global](twelve-point-sharp-global/README.md) · 最终全局锐界与唯一性（728,050 节点 & 论文）
- [twelve-point-sharp-contacts](twelve-point-sharp-contacts/README.md) · 秩 44 精确接触与局部不等式
- [twelve-point-ward-radii](twelve-point-ward-radii/README.md) · 内三外九径向分带（99,603 节点）
- [twelve-point-ward-upper](twelve-point-ward-upper/README.md) · Ward 核全局上界（268,239 节点）
- [twelve-point-removal-domain](twelve-point-removal-domain/README.md) · 删点必要域
- [twelve-point-banded-upper](twelve-point-banded-upper/README.md) · 分带 Ward 核上界（707,469 节点）
- 早期演进与梯度辅助：[twelve-point-kernel-upper](twelve-point-kernel-upper/README.md) · [twelve-point-kernel-refinement](twelve-point-kernel-refinement/README.md) · [twelve-point-kernel-refinement-2](twelve-point-kernel-refinement-2/README.md) · [twelve-point-subset-domain](twelve-point-subset-domain/README.md) · [stationary-kernel](stationary-kernel/README.md) · [jacobian-assist](jacobian-assist/README.md) · [jacobian-gradient](jacobian-gradient/README.md)

</details>

<details>
<summary><strong>小点数 n = 2..9（9 个目录）</strong></summary>

- [earlier-results](earlier-results/README.md) · 五、六、七点既有证明
- [eight-point-global](eight-point-global/README.md) · 八点全局锐界重放与桥接
- [nine-point-global](nine-point-global/README.md) · 九点全局锐界 31,613 盒重放
- 八点历史阶段路线：[eight-point](eight-point/README.md) · [algebraic-gap](algebraic-gap/README.md) · [radial-gap](radial-gap/README.md) · [joint-closure](joint-closure/README.md) · [joint-refinement](joint-refinement/README.md) · [power-moment](power-moment/README.md)

</details>

<details>
<summary><strong>一般 n、分布几何与渐近（18 个目录）</strong></summary>

- [configuration-bounds](configuration-bounds/README.md) · [general-structure](general-structure/README.md) · [finite-n](finite-n/README.md) · [global-n](global-n/README.md) · [asymptotics](asymptotics/README.md) · [source-review](source-review/README.md)
- [joint-bounds](joint-bounds/README.md) · [radial-angular](radial-angular/README.md) · [collective-stability](collective-stability/README.md) · [population-transport](population-transport/README.md) · [distribution-geometry](distribution-geometry/README.md) · [local-defect](local-defect/README.md) · [overlap-budget](overlap-budget/README.md) · [layer-circumference](layer-circumference/README.md) · [joint-variational](joint-variational/README.md) · [gaussian-angular](gaussian-angular/README.md) · [annular-layer](annular-layer/README.md) · [stationary-screening](stationary-screening/README.md)

</details>

<details>
<summary><strong>候选筛选、环刚性与相位打包（12 个目录）</strong></summary>

- [validated-maxima](validated-maxima/README.md) · [validated-maxima-nov8](validated-maxima-nov8/README.md) · [candidate-global-screen](candidate-global-screen/README.md) · [candidate-basin](candidate-basin/README.md) · [candidate-kernel](candidate-kernel/README.md)
- [ring-rigidity](ring-rigidity/README.md) · [four-ring-rigidity](four-ring-rigidity/README.md) · [phase-packing](phase-packing/README.md) · [phase-deficit-sharp](phase-deficit-sharp/README.md) · [family-exclusion-nov8](family-exclusion-nov8/README.md) · [finite-search-nov5](finite-search-nov5/README.md) · [symmetry-breaking](symmetry-breaking/README.md)

</details>

---

[返回仓库首页](../README.md) · [论文目录](../papers/README.md) · [Lean 4 形式化](../formalization/README.md) · [复现指南](../docs/REPRODUCING.md)
