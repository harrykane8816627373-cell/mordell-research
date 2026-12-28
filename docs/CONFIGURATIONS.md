# 极值构型数据 · Extremal configurations

[图册 · Gallery](index.html) · [坐标 · CSV](configurations.csv) · [生成程序 · Generator](../scripts/build_gallery.py) · [证明状态 · Proof status](../studies/configuration-bounds/PROOF_STATUS.md)

**二十五点为候选。** 全局最优性与唯一性仍待证明。 · **The 25-point entry is a candidate.** Global optimality and uniqueness remain open.

固定 $\sum_i |z_i|^2=n$，目标为 $\prod_{i<j}|z_i-z_j|^2$。表中每个点数从 0 开始编号。每行给出一个点的组别以及 $z=x+\mathrm i y$ 的近似坐标。图中纵轴向上，同一构型允许整体旋转、重标号。内外分组不要求同组半径相等。

The CSV lists one representative for each size under the normalization $\sum_i |z_i|^2=n$. Each row gives the size, zero-based point index, group and approximate real and imaginary coordinates. The imaginary axis points up. Rotation and permutation leave the product unchanged. Points of a given colour can have different radii.

|$n$|代表构型 / Representative|来源 / Source|
|---|---|---|
|2–5|单位圆上的 $n$ 次单位根 · roots of unity|下文及 [五点 / Five points](../studies/earlier-results/five_point_method.md)|
|6–9|原点与半径 $\sqrt{n/(n-1)}$ 的正 $(n-1)$ 边形 · origin and regular polygon|[6–7 外部分类 / External classification](../studies/earlier-results/six_seven_verification.md) · [8](../studies/eight-point-global/README.md) · [9](../studies/nine-point-global/README.md) Ji–Xu–Yu|
|10–14|各行的区间中心 · box centres|[局部根盒 / Local boxes](../studies/validated-maxima/certificates.json)|
|15|四内十一外 · four inner, eleven outer|[高值分支 / Higher branch](../studies/fifteen-point-global/root.json)|
|16|五内十一外 · five inner, eleven outer|[第一行 / First row](../studies/sixteen-point-global/roots.json)|
|17|一近心、五中、十一外 · one near the centre, five middle, eleven outer|[第一行 / First row](../studies/seventeen-point-global/roots.json) · [证明 / Proof](../studies/seventeen-point-global/README.md)|
|18|一近心、六中、十一外 · one near the centre, six middle, eleven outer|[第一行 / First row](../studies/eighteen-point-global/roots.json) · [证明稿 / Proof draft](../studies/eighteen-point-global/README.md)|
|19|原点和三个正六边形 · origin and three regular hexagons|[半径 / Radii](../studies/nineteen-point-global/radii.json) · [证明稿 / Proof draft](../studies/nineteen-point-global/README.md)|
|20|一近心、六中、十三外 · one near the centre, six middle, thirteen outer|[第一行 / First row](../studies/twenty-point-global/roots.json) · [证明稿 / Proof draft](../studies/twenty-point-global/README.md)|
|21|一近心、七中、十三外 · one near the centre, seven middle, thirteen outer|[第一行 / First row](../studies/twenty-one-point-global/roots.json) · [证明稿 / Proof draft](../studies/twenty-one-point-global/README.md)|
|22|原点和三个正七边形 · origin and three regular heptagons|[半径 / Radii](../studies/twenty-two-point-global/radii.json) · [证明稿 / Proof draft](../studies/twenty-two-point-global/README.md)|
|23|原点与十一对对径点 · origin and eleven antipodal pairs|[相位曲线 / Phase curve](../studies/twenty-three-point/path.json) · [证明稿 / Proof draft](../studies/twenty-three-point/README.md)|
|24|十二对对径点，八个半径，两条镜轴 · twelve antipodal pairs, eight radii and two mirror axes|[坐标 / Coordinates](../studies/twenty-four-point/peak.json) · [主文 / Main text](../studies/twenty-four-point/README.md) · [证明稿 / Proof draft](../studies/twenty-four-point/SEPARATION.md)|
|25|**候选 · Candidate**　3 + 8 + 14，十四个半径，一条镜轴 · fourteen radii, one mirror axis|[根盒 / Root box](../studies/validated-maxima-nov8/certificates.json) · [镜轴 / Reflection](../studies/three-k-plus-one/README.md) · [界 / Bounds](../studies/twenty-five-point/DIRECTIONS.md)|

十七点图中，第 16 号点位于实轴负半轴，离原点约 $0.0058498707804$。右上角小图以相同方向把位移放大 50 倍。十六点图的两个轴上点分处原点两侧，十七点图的三个轴上点有两个在原点左侧。

For $n=17$, point 16 lies on the negative real axis about $0.0058498707804$ from zero. The inset magnifies this displacement by a factor of 50. The two axial points for $n=16$ lie on opposite sides of the origin. Two of the three axial points for $n=17$ lie to its left.

十八点图中，近心点 17 的实部约为 $-0.005376320961$。它与中间点 14 在原点左侧，中间点 11 和外点 0 在右侧。四个轴上点和七对共轭点有十一种半径。

For $n=18$, point 17 is about $0.005376320961$ to the left of the origin. It shares the negative real axis with middle point 14. Middle point 11 and outer point 0 lie on the positive real axis. The four axial points and seven conjugate pairs give eleven distinct radii.

十九点图中，第 18 号点精确位于原点。0 至 5 号点构成最小正六边形。6 至 17 号点按角度顺序排列，偶数号为最外圈，奇数号为中间圈。图册按半径分色，证明中的外组包含这两圈。

For $n=19$, point 18 is exactly at the origin. Points 0–5 form the smallest regular hexagon. Points 6–17 are ordered by angle. The even indices form the largest hexagon and the odd indices form the intermediate one. The proof groups both as the twelve outer points. The plot distinguishes them by radius.

二十点图采用第一行根盒。编号 0 至 12 为外组，13 至 18 为中间组，19 为近心点。唯一镜轴通过 0 和 19。右上角小图把近心点相对于原点的位移放大 300 倍。第三行根盒中的一近心、七中、十二外构型也是严格局部极大值，其对数乘积约低 $4.19\times10^{-5}$。

For $n=20$ the gallery uses the first root box. Points 0–12 are the outer group, points 13–18 the middle group and point 19 the near-centre point. The only reflection axis passes through 0 and 19. The inset magnifies the displacement from the origin 300 times. The third box gives a different local maximum with seven middle points and a log product about $4.19\times10^{-5}$ lower.

二十一点图采用第一行根盒。编号 0 至 12 为外组，13 至 19 为中间组，20 为近心点。唯一镜轴通过 0、16 和 20。点 16 在负实轴上，点 0 与 20 均在正实轴上。小图把近心点相对于原点的位移放大 600 倍。全构型共有十二种半径。第二行根盒给出同样分组的鞍点，对数乘积约低 $3.6504\times10^{-11}$。

For $n=21$ the gallery uses the first root box. Points 0–12 are the outer group, points 13–19 the middle group and point 20 the near-centre point. The only reflection axis contains point 16 to the left of the origin and points 0 and 20 to the right. The inset magnifies the displacement of point 20 by a factor of 600. There are twelve distinct radii. The second box describes a saddle with the same group sizes and a log product about $3.6504\times10^{-11}$ lower.

二十三点图中，0 至 7 号为内组，8 至 21 号为外组，22 号在原点。内组有三个半径，外组有四个半径。两条镜轴取为实轴与虚轴。坐标由相位曲线的常数行乘对应单位根得到，距精确代表小于 $10^{-73}$，随后再舍入为 CSV。

For $n=23$, indices 0–7 form the inner group and 8–21 the outer group. Point 22 is the origin. The two axes of reflection are the coordinate axes. The constant term of the phase curve, in world coordinates, lies within $10^{-73}$ of the exact representative before CSV rounding.

二十二点图中，21 号点精确位于原点。0 至 6 号点为内圈，7 至 20 号点按辐角排列，奇数号为外圈，偶数号为中圈。内圈与外圈的正七边形同向，中圈转过 $\pi/7$。三个半径依次约为 $0.61853930,1.15438754,1.19484546$。证明中的外组包含中圈与外圈。

For $n=22$, point 21 is exactly at the origin. Points 0–6 form the inner heptagon. Points 7–20 are ordered by angle, with odd indices on the outer heptagon and even indices on the middle one. The inner and outer heptagons are aligned. The middle one is rotated by $\pi/7$. The three radii are approximately $0.61853930,1.15438754,1.19484546$. The outer group in the proof includes both larger heptagons.

对 $10\le n\le18$，取 `strict_local_maximum_mod_rotation` 行的 `center_numerators`，在第一个分量后插入 0，按实、虚交替除以 $2^{256}$。这些数据用于绘图。全局性与唯一性由各篇证明单独论证。十一、十三至二十四点待独立复核。

For $10\le n\le18$ the generator reads the strict local maximum, inserts zero for the first imaginary coordinate and divides the interleaved integers by $2^{256}$. These centres are for plotting. The arguments for global optimality and uniqueness are separate. The proofs for $n=11$ and $13$ through $24$ await independent review.

### 十七点的舍入误差 · Rounding at seventeen points

对 CSV 中的十七点十进坐标 $w_i$，令 $q=\sum_i |w_i|^2$。将所有点按 $\sqrt{17/q}$ 等比缩放到指定质量，实际可达的距离乘积为

$$
D_{\rm CSV}=(17/q)^{136}\prod_{i<j}|w_i-w_j|^2.
$$

生成程序用有理数精确求出此式。与[证明稿的乘积区间](../studies/seventeen-point-global/verification_report.json)比较，得到 $0.03738911<M_{17}-D_{\rm CSV}<0.03738912$，相对损失小于 $1.81\times10^{-27}$。这项核对不依赖于图中像素位置。

The generator treats the printed decimal coordinates as exact rationals. After rescaling to mass 17, the product falls between 0.03738911 and 0.03738912 below the value enclosed by the proof draft. The relative loss is below $1.81\times10^{-27}$.

### 十八点的舍入误差 · Rounding at eighteen points

按相同方法，将 CSV 的十八点坐标归一化到质量 18。用精确有理数和[乘积区间](../studies/eighteen-point-global/verification_report.json)得

$$
16.45265130 < M_{18}-(18/q)^{153}\prod_{i<j}|w_i-w_j|^2 <16.45265131.
$$

相对损失小于 $2.55\times10^{-27}$。

After rescaling the printed coordinates to mass 18, the product is between 16.45265130 and 16.45265131 below the certified value. The relative loss is below $2.55\times10^{-27}$.

### 十九点的舍入误差 · Rounding at nineteen points

图册按三个半径和十二次单位根构造点集。用 CSV 的十进坐标及[乘积区间](../studies/nineteen-point-global/verification_report.json)精确核对，得

$$
3529.26463874<M_{19}-(19/q)^{171}\prod_{i<j}|w_i-w_j|^2<3529.26463875.
$$

相对损失小于 $1.36\times10^{-27}$。

The generator uses the three radii and twelfth roots of unity. After rescaling the rounded CSV to mass 19, the relative loss is below $1.36\times10^{-27}$.

### 二十点的舍入误差 · Rounding at twenty points

将 CSV 的二十个十进坐标当作有理数，按总质量 20 归一化。与[乘积区间](../studies/twenty-point-global/verification_report.json)比较，得

$$
2680416.78959344<M_{20}-(20/q)^{190}\prod_{i<j}|w_i-w_j|^2<2680416.78959345.
$$

相对损失小于 $2.26\times10^{-27}$。

The generator computes the product of the rounded CSV coordinates exactly after rescaling to total squared norm 20. The relative loss is below $2.26\times10^{-27}$.

### 二十一点的舍入误差 · Rounding at twenty-one points

将 CSV 的二十一个十进坐标当作有理数，按总质量 21 归一化。与[乘积区间](../studies/twenty-one-point-global/verification_report.json)比较，得

$$
2285682137.42264332<M_{21}-(21/q)^{210}\prod_{i<j}|w_i-w_j|^2<2285682137.42264333.
$$

相对损失小于 $3.20\times10^{-27}$。

The generator computes the product of the rounded CSV coordinates exactly after rescaling to total squared norm 21. The relative loss is below $3.20\times10^{-27}$.

### 二十二点的舍入误差 · Rounding at twenty-two points

图册由三个半径和十四次单位根生成。把 CSV 中的十进坐标视为有理数并归一化至总质量 22，与[乘积区间](../studies/twenty-two-point-global/verification_report.json)比较，得

$$
846595897110.53964401<M_{22}-(22/q)^{231}\prod_{i<j}|w_i-w_j|^2<846595897110.53964402.
$$

相对损失小于 $1.74\times10^{-27}$。

The generator uses the three radii and the fourteenth roots of unity. It computes the product of the rounded CSV coordinates exactly after rescaling to total squared norm 22. The relative loss is below $1.74\times10^{-27}$.

### 二十三点的舍入误差 · Rounding at twenty-three points

设 $w_i$ 是 CSV 的有理坐标，$q=\sum|w_i|^2$。与[证明给出的乘积区间](../studies/twenty-three-point/verification_report.json)比较，归一化后有

$$
1067634188186018.46210600<M_{23}-(23/q)^{253}\prod_{i<j}|w_i-w_j|^2<1067634188186018.46210601.
$$

相对损失小于 $2.58\cdot10^{-27}$。The relative loss after rescaling the rounded coordinates to mass 23 is below $2.58\cdot10^{-27}$.

### 二十四点的唯一性与舍入误差 · Uniqueness and rounding at 24 points

不预设任何对称性，最大构型在旋转和重排下唯一。[计算机辅助证明稿](../studies/twenty-four-point/SEPARATION.md)待独立复核。若存在另一条最大轨道，傅里叶平方和与位移平方的加权和 $J$ 必须小于 $0.00703$。同一条短边的转向与伸缩限制却要求 $J>0.00710$。

With no symmetry assumption, the global maximizer is unique up to rotation and relabeling. The [computer-assisted proof](../studies/twenty-four-point/SEPARATION.md) awaits independent review. For any other maximizing orbit the weighted sum $J$ of Fourier squares and squared displacement would be below $0.00703$. The turn and stretch constraints on the same short edge force $J>0.00710$.

$$
4.70052633623872597111211\cdot10^{44}<M_{24}<4.70052633623872597111212\cdot10^{44}.
$$

[图册](index.html#n24)可切换到短边视图。在极值构型中，排除近心点之间的连线后，共有 46 条边长小于 $0.668$。对照开关用虚线补出原门槛 $0.85$ 多出的 12 条边。证明中的转向指假设的竞争构型相对于其相位模板的方向变化。每个模板至多有 [50 条可能的短边](../studies/twenty-four-point/REFINEMENT.md)。

The [gallery](index.html#n24) highlights the 46 edges shorter than $0.668$ in the maximizer, excluding the central pair. The comparison control adds 12 dashed edges from the earlier $0.85$ cutoff. The turn in the proof measures how a hypothetical competitor differs from its own phase template. Each template has at most 50 eligible short edges.

内组为 0–7 号，外组为 8–21 号，近心组为 22、23 号。CSV 由整数坐标除以 $2^{300}$ 后舍入得到。重新归一化到 $Q=24$ 后，距离乘积比 $M_{24}$ 低约 $1.55386755\times10^{18}$，相对误差小于 $3.31\times10^{-27}$。

Indices 0–7 form the inner group, 8–21 the outer group and 22–23 the central pair. The generator divides the integer coordinates by $2^{300}$ and rounds to 14 decimal places. After normalization to $Q=24$ the product falls short of $M_{24}$ by about $1.55386755\times10^{18}$, a relative loss below $3.31\times10^{-27}$.

### 二十五点候选 · 25-point candidate

[图中](index.html#n25)点的编号沿用根盒。将 22 号点转到正实轴，镜轴通过 17、21、22 号点。可切换的色带显示任意全局最大点的必要半径范围。十四个不同半径及镜面对称是图中候选的性质。附带的新界为 $`1\le M_{25}/\Delta(Z_*)\lt 1.00866`$。CSV 重新归一化到 $`Q=25`$ 后的乘积比候选低约 $`2.96172803\cdot10^{21}`$，相对舍入误差小于 $`4.69\cdot10^{-27}`$。

切换到“模板”可查看零相位例子。长度上限为 0.804、1.044、1.409 时分别显示 64、103、158 条边。实线标出转角检验的范围，提高上限可叠加虚线。箭头按[证明](../studies/twenty-five-point/DIRECTIONS.md)的分组编号从内组 22 指向中组 0。边数依赖相位。模板编号与候选 CSV 编号分开使用。

The [plot](index.html#n25) keeps the labels of the certified local maximum. Rotating vertex 22 to the positive real axis places vertices 17, 21 and 22 on the mirror axis. The shaded bands apply to every global maximizer. The fourteen radii and reflection symmetry describe the candidate. The template view sets both relative angles to zero. The three cutoffs 0.804, 1.044 and 1.409 show 64, 103 and 158 edges respectively. Solid lines show the edges used in the turn test. Larger cutoffs add dashed edges. The arrow from 22 to 0 uses the proof numbering, which differs from the CSV labels. Edge counts depend on the phases. Its product is within a factor of 1.00866 of the global maximum. After rescaling the CSV to $`Q=25`$, the relative rounding loss against the candidate is below $`4.69\cdot10^{-27}`$.

若存在不同的全局最大轨道，在短于 .804 的模板边中，至少一条转过的角度超过 .100 弧度，至少一条的垂直变化超过模板边长的 11.4%。若要求同一条边同时满足两项条件，可保证的阈值为 .090 弧度和 10.3%。在短于 1.044 的模板边中，最大的向量变化范数超过 .1025，至少两条变化超过 .0785，至少三条变化超过 .0635。图中画的是模板边，未指定哪些边发生这些变化。

On any other maximizing orbit, some template edge shorter than .804 must turn by more than .100 radians. On a possibly different edge in that class, the perpendicular change exceeds 11.4% of its template length. One edge in the class must meet both conditions at thresholds of .090 radians and 10.3%. Among template edges shorter than 1.044, the largest norm of a vector change must exceed .1025. At least two vector changes exceed .0785 and at least three exceed .0635. The drawing shows the template edges. Which ones would change remains unknown.

## 二至四点 · Two to four points

平移到质心再放大至原质量可改进任何质心非零且无碰撞的构型。故在最大点 $\sum z_i=0$，从而 $\sum_{i<j}|z_i-z_j|^2=n^2$。对二、三点用算术几何平均不等式，等号分别对应一对对径点、正三角形，最大值为 4、27。

Centring and rescaling improves any collision-free configuration with a nonzero centroid. The sum of squared pair distances is therefore $n^2$ at a maximizer. For two and three points the arithmetic–geometric mean inequality gives 4 and 27 respectively, with equality only for an antipodal pair or an equilateral triangle.

四点用正交变换写成下列形式。取 $A=a^2,B=b^2,C=c^2$，可任取平方根，故可直接在 $A,B,C$ 上优化。

For four points use the orthogonal change of variables below. Every complex number admits a square root, so $A=a^2,B=b^2,C=c^2$ are free subject to the indicated constraint.

$$
2z=(a+b+c,a-b-c,-a+b-c,-a-b+c),\qquad
|A|+|B|+|C|=4,\qquad
\Delta=|(A-B)(B-C)(C-A)|^2.
$$

若 $C=0$，则 $|AB|\le4, |A-B|\le4$，同时取等恰当 $A=-B, |A|=2$，还原为单位正方形，$\Delta=256$。其他零项同理。若三者均非零，在无碰撞最大点对 $\log\Delta$ 用拉格朗日乘子法。缩放给出非零乘子，平移给出三个单位方向之和为零，故方向两两相差 $120^\circ$。令 $x=|A|\ge y=|B|\ge z'=|C|$。只改变 $A$ 的辐角，由驻定性得到

$$
\frac{y}{x^2+xy+y^2}=\frac{z'}{x^2+xz'+z'^2},\qquad (y-z')(x^2-yz')=0.
$$

故 $y=z'$，再对 $B$ 用同式得到 $x=y=z'$。此时 $\Delta=(16/3)^3<256$。所以最优者恰为单位正方形。

If one variable vanishes, say $C=0$, then $|AB|\le4$ and $|A-B|\le4$. Equality requires $A=-B$ and $|A|=2$, giving the unit square and $\Delta=256$. Otherwise the Lagrange multiplier for $\log\Delta$ is nonzero by scaling. A common translation shows that the three unit directions sum to zero, so their angles differ by $120^\circ$. Order the radii as $x=|A|\ge y=|B|\ge z'=|C|$. Differentiating with respect to the angle of $A$ alone gives the identity above. It forces $y=z'$, and the corresponding equation for $B$ forces all radii equal. This gives only $(16/3)^3<256$.

## 复现 · Reproduction

从仓库根目录运行。第一条重建 HTML 和 CSV，第二条只检查文件、质心、质量及距离乘积。除上面的十七至二十五点舍入检验外，图册检查使用浮点近似，精确证书另见[复现指南](REPRODUCING.md)。

From the repository root, the first command rebuilds the static files. The second checks them, the centroid, mass and product without writing. Gallery checks use floating point except for the nine rational calculations above. See the [reproduction guide](REPRODUCING.md) for exact certificates.

```sh
python -B -S -O scripts/build_gallery.py
python -B -S -O scripts/build_gallery.py --check
```
