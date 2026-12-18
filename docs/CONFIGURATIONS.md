# 极值构型数据 · Extremal configurations

[图册 · Gallery](index.html) · [坐标 · CSV](configurations.csv) · [生成程序 · Generator](../scripts/build_gallery.py) · [证明状态 · Proof status](../studies/configuration-bounds/PROOF_STATUS.md)

固定 $\sum_i |z_i|^2=n$，目标为 $\prod_{i<j}|z_i-z_j|^2$。表中每个点数从 0 开始编号。每行给出一个点的组别以及 $z=x+\mathrm i y$ 的近似坐标。图中纵轴向上，同一构型允许整体旋转、重标号。内外分组不要求同组半径相等。

The CSV lists one representative for each size under the normalization $\sum_i |z_i|^2=n$. Each row gives the size, zero-based point index, group and approximate real and imaginary coordinates. The imaginary axis points up. Rotation and permutation leave the product unchanged. Points of a given colour can have different radii.

|$n$|代表构型 / Representative|来源 / Source|
|---|---|---|
|2–5|单位圆上的 $n$ 次单位根 · roots of unity|下文及 [五点 / Five points](../studies/earlier-results/five_point_method.md)|
|6–9|原点与半径 $\sqrt{n/(n-1)}$ 的正 $(n-1)$ 边形 · origin and regular polygon|[6–7 外部分类 / External classification](../studies/earlier-results/six_seven_verification.md) · [8](../studies/eight-point-global/README.md) · [9](../studies/nine-point-global/README.md) Ji–Xu–Yu|
|10–14|各行的区间中心 · box centres|[局部根盒 / Local boxes](../studies/validated-maxima/certificates.json)|
|15|四内十一外 · four inner, eleven outer|[高值分支 / Higher branch](../studies/fifteen-point-global/root.json)|
|16|五内十一外 · five inner, eleven outer|[第一行 / First row](../studies/sixteen-point-global/roots.json)|

对 $n\ge10$，取 `strict_local_maximum_mod_rotation` 行的 `center_numerators`，在第一个分量后插入 0，按实、虚交替除以 $2^{256}$。这些数据用于绘图。全局性与唯一性由各篇证明单独论证。十一、十三至十六点待独立复核。

For $n\ge10$ the generator reads the strict local maximum, inserts zero for the first imaginary coordinate and divides the interleaved integers by $2^{256}$. These centres are for plotting. The arguments for global optimality and uniqueness are separate. The proofs for $n=11$ and $13$ through $16$ await independent review.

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

从仓库根目录运行。第一条重建 HTML 和 CSV，第二条只检查文件、质心、质量及距离乘积。图册检查使用浮点近似，精确证书另见[复现指南](REPRODUCING.md)。

From the repository root, the first command rebuilds the static files. The second checks them, the centroid, mass and product without writing. Gallery checks use floating point. See the [reproduction guide](REPRODUCING.md) for exact certificates.

```sh
python -B -S -O scripts/build_gallery.py
python -B -S -O scripts/build_gallery.py --check
```
