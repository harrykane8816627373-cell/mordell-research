# $n=3k+1$ 时，三个正多边形何时最优？

蒋丰灿（Fengcan Jiang）研究项目，推导、代码和整理包含 AI 协作。2026-12-20。**计算机辅助证明稿，待独立复核，未在 Lean 中形式化。**

[完整证明](PROOF.md) · [覆盖算法](cover.py) · [精确验收](verify.py) · [重放报告](verification_report.json) · [图形生成](figures.py)

十九点的三个正六边形和二十二点的三个正七边形，能否延续到二十五点的三个正八边形？**八重对称类内可以。放开对称性后，三个正八边形仍是严格局部极大，但另一个构型的平方距离乘积高出约 32.60%。从二十八点起，三个正多边形连局部极大也保不住。**

## 三种几何形态

固定 $Q=\sum |z_i|^2=n$，最大化 $\Delta=\prod_{i<j}|z_i-z_j|^2$。记 $M_n$ 为自由最大值，$S_k$ 为 $n=3k+1$ 点中要求绕原点旋转 $2\pi/k$ 后点集不变的最大值，$k\ge2$。对称性允许更高阶旋转、任意相位和重复半径。每个非零轨道有 $k$ 个点，故无碰撞点集必有一个原点与三个正 $k$ 边形。

**对每个 $k\ge2$，对称类内只有一条局部最大轨道，按旋转和重排计。** 它达到 $S_k$。下图按相同尺度绘制这些类内最优解，不能把整排都读作自由最大点。

![各对称类最优解，从共圆到分成三个互异半径](sequence.svg)

| $k$ | $n$ | 对称类内最优的非零点 | 允许独立移动 | 与自由最大值的关系 |
|---:|---:|---|---|---|
|2|7|正六边形|严格局部极大|相等，引用[七点论证](../earlier-results/six_seven_coverage_audit.md)|
|3|10|正九边形|严格局部极大，需四阶项|严格较小|
|4|13|内正方形，外两正方形共圆|有两个上升方向|严格较小|
|5|16|内正五边形，外两正五边形共圆|严格局部极大|严格较小|
|6|19|三个交错正六边形|严格局部极大|相等，引用[十九点证明稿](../nineteen-point-global/README.md)|
|7|22|三个交错正七边形|严格局部极大|相等，引用[二十二点证明稿](../twenty-two-point-global/README.md)|
|8|25|三个交错正八边形|严格局部极大|严格较小|
|$\ge9$|$\ge28$|三个交错正 $k$ 边形|有上升方向|严格较小|

表中点数均限于 $n=3k+1$，严格局部极大按模旋转理解。$k=1$ 时旋转条件为空，四点的最优构型是正方形。全部严格比较都不依赖十九、二十二点的全局证书。

## 从共圆到交错

$k=4,5$ 时外侧两组共圆，角间隙交替变化。$k\ge6$ 时外侧两组等角交错，半径交替变化。令 $\omega=e^{i\pi/k}$，此时对称类唯一最优构型为

$$
\{0\}\cup\{a\omega^{2j},\ b\omega^{2j+1},\ c\omega^{2j}:0\le j<k\},\qquad a<b<c.
$$

特别地，内外两圈同向，中圈转过半步。半径方程与选根条件见[证明](PROOF.md)第 5、6 节。

| $n$ | $a$ | $b$ | $c$ |
|---:|---:|---:|---:|
|19|0.6258410930|1.1550379566|1.2003653243|
|22|0.6185392995|1.1543875414|1.1948454637|
|25|0.6138454013|1.1362798301|1.2070882201|
|28|0.6106361401|1.0900321317|1.2450158904|

当 $k$ 增大，**平方半径趋于 $[0,2]$ 三等分后的三个中点**。更精确地，

$$
(a^2,b^2,c^2)=\left(\frac13,1,\frac53\right)+\frac{(1,1,1)}{3k}
+O\left((3/4)^{k/2}\right).
$$

对称约束的代价也可量化。由[一般点数的渐近界](../earlier-results/general_n_proof.md)，有 $\log(M_n/S_k)=\gamma n^2-(n/2)\log n+O(n)$，其中 $\gamma\approx0.01571160>0$。精确常数与中点求积的关系见证明第 6 节。

## 放开旋转对称后

![二十五、四十六点的对称最优与更好的单镜轴局部极大构型](comparison.svg)

每组左图为对称类最优解，右图是乘积更大的自由局部极大点，虚线是唯一镜轴。颜色按半径区间分组，同组不必共圆。右图的两个真实驻点已有[严格局部证书](../validated-maxima-nov8/README.md)。本次重放原证书，利用原根盒的唯一性证明反射精确成立，并分离所有不同半径。

| $n$ | 自由局部极大点的分组 | 不同半径数 | 唯一镜轴上的点数 | $\Delta/S_k$ |
|---:|---|---:|---:|---:|
|25|3 + 8 + 14|14|3|约 1.32602906|
|46|3 + 9 + 14 + 20|26|6|约 216.025175|

即使只用[原始整数见证](../finite-search-nov5/integer_witnesses.json)，也有 $M_{25}>1.32602906\,S_8$。**本文未确定 $M_{25}$ 或 $M_{46}$，也未证明右图是自由全局最大点。** 排除 $k$ 重对称并不能排除所有阶数更低的对称性。

## 证明和复现

先用 $z\mapsto z^k$ 将三个轨道压缩成三个复数。非共线分支通过单位球面的等边三角形表示消去相位，共线分支通过相位二阶条件确定哪两圈同向。对有限范围用整数分格和区间 Jacobian 证明唯一性，$k\ge32$ 用统一压缩估计。最后用完整 Hessian 区分局部极大与鞍点。内圈 Fourier 模式加上环间作用，将该族的失稳起点从[通用旋转阶界](../ring-rigidity/THEOREMS.md)能排除的 $k\ge25$ 推至 $k\ge9$，$k=8$ 的完整负定性说明阈值不可再降。

从仓库根目录运行，只需 Python 3.11+ 标准库。默认命令核对依赖文件的 SHA-256，重新计算并比对冻结报告。它不会覆盖报告。

```sh
python -B -S -O studies/three-k-plus-one/verify.py
```

[报告](verification_report.json)中 `noncollinear` 的 429 个节点和 `collinear` 的 11,162 个节点包含分裂节点。后者的 150 个末层保留格归入 26 个唯一性矩形。`values` 保存五个完整 Hessian 的旋转切片惯性、乘积包围及四个整数比较。`free_orbits` 保存两条自由轨道的反射置换、分组与乘积比值。可选的 `figures.py` 仅用浮点数绘制示意图，图形不参与证明。

**文献范围。** Aref 与 van Buren 的 [Vortex triple rings (2005)](https://doi.org/10.1063/1.1898143) 研究了有无中心涡旋的三环相对平衡。Aref 的 [A note on the energy of relative equilibria of point vortices (2007)](https://doi.org/10.1063/1.2795276) 第 III.E 节讨论三环类型及能量。本文不以文献中的驻点数量表作为证明前提，讨论重点是类内最优性、完整二阶失稳及与自由下界的比较，不作优先权声明。

**English summary.** For $n=3k+1$ and $k\ge2$, this computer-assisted draft classifies the unique local maximum within the class invariant under rotation by $2\pi/k$. For $k\ge6$, the three regular polygons have distinct radii and the middle polygon is shifted by a half step. The full problem loses local maximality at $k=9$. At $k=8$, the symmetric maximum is still a strict local maximum, but a certified 25-point configuration with one reflection axis improves the product by about 32.60%. The unrestricted maxima for 25 and 46 points remain open here.
