# 二十五点的乘积上界与两个相对转角

[分组定理与记号](README.md) · [原点对证书](CERTIFICATES.md) · [新增验算](refine.py) · [重放报告](refinement_report.json) · [中英文图册](../../docs/index.html#n25)

**后续结果。** [八方向检验](VECTORS.md)把下文的乘积比上界降至 1.00866，将其他最优轨道的距离上界降至 .449。随后[加权四次余项](EXCESS.md)把短边条件加强到长度小于 1.044、向量变化大于 .1025。[转角检验](DIRECTIONS.md)进一步单独给出 .100 弧度的转角下界。下文保留第一阶段的证明和常数。

**计算机辅助证明稿，待独立复核。全局最优性和唯一性仍开放。** 在 $`\sum|X_j|^2=25`$ 下最大化 $`\Delta(X)=\prod_{i\lt j}|X_i-X_j|^2`$。记 $`Z_*`$ 为[已隔离的严格局部极大点](README.md)，$`\sim`$ 表示相差整体旋转和重排。

**定理。** 有
```math
1\le\frac{M_{25}}{\Delta(Z_*)}<\exp(.0087)<1.00874.
```
任取全局最大点 $`X`$，按第 2 节定相位、编号并取模板 $`T`$。若 $`X\not\sim Z_*`$，则下列条件同时成立。
```math
.160< D=\|X-T\|_2<.552,\qquad
\exists i<j:\quad |T_i-T_j|<1.409,\quad
|(X_i-X_j)-(T_i-T_j)|>.090.
```
因此，全局最大点只要满足 $`D\le .160`$ 就属于候选轨道。这里比较每条边的向量，单独的长度变化或转角未必有这样的下界。模板可以随两个相对转角连续变化。对竞争者没有施加镜面对称条件。

**English summary.** For the sharper ratio and a one-sided projection bound, see [the sequel](VECTORS.md). The product at the certified strict local maximum is within a factor of 1.00874 of the unknown global optimum. Every maximizer has groups of 3, 8 and 14 points. Aligning the three groups with regular polygons gives a two-parameter reference configuration. An exhaustive comparison over both angles proves that any maximizer within Euclidean distance 0.160 of its reference agrees with the candidate up to rotation and relabeling. Any other maximizing orbit must satisfy both strict inequalities above, including the change in an edge vector. The remaining region has not been excluded. The computer-assisted bounds await independent review.

## 1. 循环步长与两轮角度收紧

令 $`B=110.06571312309`$。由[原证明第 1 至 4 节](README.md)，$`\log\Delta(X)>B`$，点间距离平方至少为 $`1/6`$。按程序顺序记中、外、内组为 $`M,O,C`$，组大小为 $`8,14,3`$。各组按角度排序，用局部编号 $`j=0,\ldots,n-1`$，把角度写成 $`\theta_g+2\pi j/n+y_j`$，其中 $`\sum_{j\in g} y_j=0`$。记
```math
A=(.737,1.204,.299),\quad V_g=\sum_{j\in g}y_j^2,\qquad
E=\sum_g\sum_{j\in g}(r_j-A_g)^2+.62V_M+1.60V_O+.13V_C.
```
对步长 $`1\le s\le n/2`$，记 $`t=y_{j+s}-y_j`$，则 $`|t|\le\sqrt{2V_g}`$。取循环下标，每个非直径步长有 $`n`$ 条边。偶数组的直径步长只取 $`n/2`$ 条边，每对只取一次。“直径”只表示下标相差半周。分段覆盖允许不同步长的角区间相交，实际使用哪条不等式由编号确定。

下表每行均断言 $`\log\Delta(X)+P\lt B+\eta`$。同一轮的两行独立。表中宽度为中、外组 $`|t|`$ 的上界，内组始终用 $`.74`$。这些数由前一轮的 $`V_g`$ 界给出，首轮用原证明的 $`19/85,33/380,4/15`$。

|证书|中、外组宽度|$`P`$|$`\eta`$|
|---|---|---|---|
|[middle-step](middle-step.json)|.67, .42|$`.18V_M`$|.02249|
|[outer-step](outer-step.json)|.67, .42|$`.38V_O`$|.0187|
|[middle-tight](middle-tight.json)|.50, .314|$`.155V_M`$|.01569|
|[outer-tight](outer-tight.json)|.50, .314|$`.34V_O`$|.01498|
|[cycle](cycle.json)|.45, .297|0|.0087|
|[shape](shape.json)|.45, .297|$`.15E`$|.0241|

例如 $`2(.02249)/.18\lt .50^2`$，$`2(.01498)/.34\lt .297^2`$。最后两行给出定理中的乘积界和 $`E\lt .0241/.15`$。

### 逐边不等式

[cycles.py](cycles.py) 调用 [pair.py](pair.py) 的分组点对式。沿用[原证书第 1 至 3 节](CERTIFICATES.md)中的归一化、径向基底、矩恒等式、径向驻点方程与正定矩阵项。两个组计数分别固定为 8 和 3。输入整数除以 $`10^{13}`$，24 个十二阶矩阵的对角元净加 $`10^{-9}`$，再做有理数正定检验。前 196 个系数沿用原来的顺序，求解器记录的目标项由 $`\eta/300`$ 代替。表中首张证书先从 $`\eta`$ 扣去 $`.000016`$，再向中组八条步长 1 的边各加 $`.000002`$，总和不变。

* 每个径向平方分给该点的 24 条关联边。对同组每条边扣去相应角系数乘 $`t^2/n`$，用 $`\sum_{i\lt j}(y_j-y_i)^2=nV_g`$。
* 从零起算的系数 196 至 267 为中、外组的九个非直径步长各指定一个七次 Chebyshev 多项式 $`H_s`$。在该步长加 $`H_s(r_i)+H_s(r_j)`$，在直径步长减去这个表达式的两倍。每个顶点出现两次和一次，贡献抵消。系数 268 至 277 给三组各非直径步长加上线性项 $`c_st`$，总和同样为零。
* 中、外组还使用[二十四点的循环傅里叶平方和](../twenty-four-point/SPECTRUM.md)。写 $`f_j=8(r_j-A_g)`$，对 $`k=0,6,13,20,29,40,54`$ 和 $`1\le m\lt n`$ 取
```math
U_{mk}=\sum_j(1,f_j)^{\mathsf T}e^{\mathrm i(2\pi mj/n+k y_j)} .
```
$`k=0`$ 时只取 $`m\le n/2`$。每张表共 131 个实对称二阶块 $`P_{mk}`$，三个元素依次记作 $`a,b,c`$，验算 $`a,c>0,ac>b^2`$。令 $`u=2\pi ms/n,\ v=\cos(u+kt)`$。从逐边余量减去
```math
a(v-\cos u+k t\sin u)+b(f_i+f_j)(v-\cos u)
+c\left(f_i f_j v+\frac{f_i^2+f_j^2}{2(n-1)}\right).
```
对全组无序边求和恰为 $`U_{mk}^*P_{mk}U_{mk}/2\ge0`$。展开平方后利用 $`\sum_j e^{2\pi\mathrm i mj/n}=0`$ 和固定非直径步长的 $`\sum t=0`$ 即得。直径步长的 $`\sin u=0`$，取向无影响。这样只要剩余的逐边不等式成立，求和就得到表中的严格界。

### 有限覆盖

跨组按余弦变量分两段。同组写 $`t=h(j_0+2x-1)`$，$`0\le x\le1`$，每组宽度除以 $`8,5,8`$ 得各自的 $`h`$，中点指标从 $`1-m`$ 到 $`m-1`$ 隔二取值，$`m`$ 是分段数。每张表共 $`6+4\cdot8+7\cdot5+8=81`$ 个域。

[arcs.py](arcs.py) 将余弦幂展开成谐波，角向 Bernstein 次数为 35。计算 $`e^{\mathrm i u}`$ 时先将自变量缩至绝对值不超过 $`.3`$，用 39 次 Taylor 式和 $`10^{-60}`$ 的余项，再反复平方。对 $`t^p`$ 乘谐波，先展开到 $`35-p`$ 次，余项不超过 $`|kh|^{36-p}/(36-p)!`$ 乘本段 $`|t|^p`$ 上界。径向变换用有理数。每个径向系数的角向总误差检验小于一个网格单位，再向下扣一个单位。

[spectrum.py](spectrum.py) 将上述扣除项乘以负的边长平方，用积化和差移频到 $`k\pm1`$。中点指数先在频率乘中点除以 128 处求值，再平方七次。对各频率 $`l`$ 的角向系数，以区间外扩 $`|lh|^{36}/36!`$，一次项则先用 34 次再乘 $`t`$。按径向系数的符号取端点得到下网。

用 [cover.cpp](cover.cpp) 同一程序，在临时副本中只将刻度改为 $`S=2^{45}`$。原舍入估计仍成立，在角向下网中，距离平方及其二次幂的两侧 Taylor 误差与向下取整合计不足四个单位，$`4+35\cdot85\lt 4096`$。对数尾项 $`2(.78)^{151}/(151(1-.78^2))\lt 1/S`$，中点加法 $`200000S\lt 2^{63}`$，乘积与比较在有符号 128 位范围内。各叶仍要求严格通过带 500000 个单位扣减的检验或被距离下界排除。

## 2. 让模板随三组的相对转角变化

以下复数向量一律用实内积。对每组定义
```math
\gamma_g=\arg\sum_{j=0}^{n-1}X_j e^{-2\pi\mathrm i j/n},\qquad
w_j=e^{\mathrm i(\gamma_g+2\pi j/n)} .
```
前一节的角度界保证在旋去 $`\theta_g`$ 后求和各项实部都为正。因此相位有定义，$`\sum_{j\in g}\Im(X_j\overline{w_j})=0`$，并且这个相位使 $`\|X_g-A_gw_g\|`$ 最小。这里的相位通常不同于第一节的等权角均值。

记 $`\alpha=\gamma_C-\gamma_M,\ \beta=\gamma_M-\gamma_O`$。循环移标内组和中组可以使 $`\alpha`$ 改变 $`2\pi/3,\pi/4`$ 的任意整数线性组合，从而约化到 $`[-\pi/24,\pi/24]`$。再移标外组约化 $`\beta`$。必要时共轭并反向编号，然后整体旋转。得到
```math
0\le\alpha\le\pi/24,\qquad |\beta|\le\pi/14,\qquad
(\gamma_M,\gamma_O,\gamma_C)=(\beta,0,\alpha+\beta).
```
[候选有一条镜轴](../three-k-plus-one/README.md)，故共轭不影响 $`X\sim Z_*`$ 的判定。边界如有多个选择，以下论证对每个选择都适用。

精确定义模板时，取 [mesh.cpp](mesh.cpp) 的 modes 表。每行是组号 $`g`$、整数 $`p,q`$ 和系数 $`b`$。计算组 $`g`$ 的第 $`j`$ 个点时，$`W_g`$ 用该点的 $`w_j`$，另两组 $`W`$ 各用本组编号 0 的射线。置
```math
u=W_C\overline{W_M},\quad v=W_M\overline{W_O},\qquad
T_j=w_j\sum_{(g,p,q,b)}10^{-6}b\,u^pv^q .
```
求和只取该组。逐组对 $`|b(p+\mathbf1_{g=C})|`$ 及 $`|b(q+\mathbf1_{g\ne O})|`$ 求和，再以组大小为权取二范数，验证
$`\|\partial_\alpha T\|\lt 1.2,\ \|\partial_\beta T\|\lt 3.4`$。表本身定义参考列，不要求它满足任何驻点方程。

取半角变量 $`a=\tan(\alpha/2),\ b=\tan(\beta/2)`$。由 $`\arctan x>x-x^3/3`$ 和 $`\pi\lt 22/7`$，只需覆盖
```math
[0,68/1024]\times[-58/512,58/512].
```
从 $`32\times128`$ 个矩形开始，半宽 $`h_a=68/65536,\ h_b=58/65536`$，必要时同时对半细分。实际角度到中心的误差至多是半宽的两倍。以下带下标 0 的量在矩形中心求值。

## 3. 任意参考点上的驻点比较

写 $`f=\log\Delta-12Q,\ F=\nabla f/2`$。由[主文第 1 节](README.md)可知全局最大点在整个空间最大化 $`f`$，且 $`F(X)=0`$。给定无碰撞参考列 $`Z`$，令 $`d=X-Z,\ R=\|d\|`$，各边用
```math
e=Z_i-Z_j,\quad z=(d_i-d_j)/e=x+\mathrm i y,\quad A_z=|1+z|^2,\qquad
d^{\mathsf T}H d=12R^2+\sum_{i<j}(x^2-y^2).
```
从 $`3(f(X)-f(Z))`$ 减去零量 $`2\langle F(X),d\rangle`$，整理得
```math
3(f(X)-f(Z))=4\langle F(Z),d\rangle-d^{\mathsf T}H d+\sum_{i<j}L(z),
\quad L(z)=3\log A_z-2\Re\frac z{1+z}-4x+\Re(z^2).
```
这是端点恒等式。只要求两端无碰撞。令 $`\rho=|z|>0,\ h=x/\rho,\ k=2h+\rho`$，则 $`A_z=1+\rho k`$。代入并对下式的积分作换元 $`t=1+s(A_z-1)`$，得
```math
\frac{L(z)}{\rho^4}=\frac12-\frac{k^2}{A_z}+k^4 J(A_z),
\qquad J(A)=\int_0^1\frac{s^3}{(1-s+sA)^2}\,ds.
```
$`A_z=1`$ 时直接代入，$`z=0`$ 时 $`L=0`$。

### 标量界

按 $`l=\lfloor100|e|\rfloor`$ 分箱，整数比较核实 $`46\le l\le265`$。给定参数 $`r`$ 和 $`|d_i-d_j|\le\sqrt2 r`$，只需在
```math
0\le\rho\le100\sqrt2 r/l,\quad -1\le h\le1,\qquad
A_z\ge\frac{1}{6((l+1)/100)^2}
```
上验证 $`L(z)\le(a_l x^4+b_l y^4)/2`$。最后一项来自全局点的最小距离。程序 [anglebound.hpp](anglebound.hpp) 提议两系数并逐盒验证，失败才增加系数重试，使用后者的检查结果。

具体地，下界 $`A_-`$ 向下取到 $`1/4096`$ 网格。$`J`$ 随 $`A`$ 递减，积分核随 $`s`$ 递增，故可用 4096 等分的右端和上界 $`J(A_-)`$。对上界 $`A_+`$，函数 $`1/2-t/A_++t^2J(A_-)`$ 在 $`t=k^2`$ 的区间上凸，只需取两端较大值。与 $`(a_l h^4+b_l(1-h^2)^2)/2`$ 的区间下界比较。未能判定就二分，所有取整均向保守方向。标量运算刻度 $`S=2^{49}`$，积分网格上的 $`s^3`$ 可精确表示。

### 从标量界到矩阵界

每个保留的四次项写成 $`\omega(b^{\mathsf T}d)^4`$，其中 $`b`$ 是计算 $`x`$ 或 $`y`$ 的实线性形式，$`\omega\ge0`$。对正定矩阵 $`A`$，在实对称矩阵空间定义
```math
\mathcal L(U)=(AU+UA)/2,\qquad
\mathcal K(U)=\sum \omega\,bb^{\mathsf T}Ubb^{\mathsf T}.
```
若找到 $`Q_0\succ0`$ 使 $`c\mathcal L(Q_0)-\mathcal K(Q_0)\succ0`$，则
```math
\sum\omega(b^{\mathsf T}d)^4\le cR^2d^{\mathsf T}A d .
```
事实上 $`\mathcal L^{-1}(U)=2\int_0^\infty e^{-tA}Ue^{-tA}\,dt`$ 保持半正定序，$`\mathcal K`$ 也保持该序。因此 $`\mathcal L^{-1}\mathcal K`$ 在以 $`-Q_0\preceq U\preceq Q_0`$ 为单位球的范数下算子范数至多为 $`c`$。它相似于自伴算子 $`\mathcal L^{-1/2}\mathcal K\mathcal L^{-1/2}`$，故在迹内积下 $`\langle U,\mathcal K(U)\rangle\le c\langle U,\mathcal L(U)\rangle`$。取 $`U=dd^{\mathsf T}`$ 即证。

## 4. 第一次覆盖排除 $`D\le .160`$ 的其他最大轨道

在每个矩形中心，浮点迭代提出参考列，舍入得到精确有理列 $`Z`$。在每组上以 $`\mathrm i w_{0,j}`$ 为分量、其余组为零的向量记作 $`u_g`$。令 $`\Pi`$ 是这三个正交向量所张空间的正交投影。取 $`\epsilon=10^{-9}`$，用整数运算检验
```math
\left\|F(Z)-\sum_g\tau_g u_g\right\|<\epsilon,\qquad
|\langle Z,u_g\rangle|<\epsilon.
```
对 $`X`$ 用第 2 节的相位条件和各组半径上界，得
```math
\frac{|\langle d,u_g\rangle|}{\sqrt{n_g}}\le p_g,\quad
p=(5h_b+\epsilon,\epsilon,1.6(h_a+h_b)+\epsilon).
```
例如 $`2\sqrt8\cdot .880\lt 5`$。因此在 $`R\le1`$ 时有
```math
\|\Pi d\|^2\le P_2=\sum p_g^2,\qquad
4\langle F(Z),d\rangle\le M=4\epsilon+4\sum_g|\tau_g|\sqrt{n_g}\,p_g.
```
由模板导数界，
```math
\|T-Z\|\le L_0=\|T_0-Z\|+2.4h_a+6.8h_b .
```
假定 $`D\le .160`$，取 $`r=.160+L_0`$ 为 $`R`$ 的初始上界。若超过程序的 $`.168`$ 向下取整值，立即细分。其余矩形验证
```math
H+2\Pi\succeq .4I,\qquad
\sum L(z)\le35R^2 d^{\mathsf T}(H+32\Pi)d .
```
后一项按第 3 节，用 $`r_0=\lfloor .168S\rfloor/S`$ 的标量表和 $`H+32\Pi`$ 的正定下界验证。置 $`s=35r^2\lt 1`$，有
```math
3(f(X)-f(Z))\le M+(2+30s)P_2-.4(1-s)R^2 .
```
左边非负，且严格大于 $`3(B-300-f(Z))`$。若后者已不小于 $`M+(2+30s)P_2`$，该域无解。否则用非负性缩小 $`r`$，最多迭代十次。若 $`r+\|Z-Z_*'\|\lt .028`$，其中 $`Z_*'`$ 是 [phase.py](phase.py) 指定的旋转和重排，则由[原证明第 5 节](README.md)的 $`.029`$ 邻域得 $`X\sim Z_*`$。两种检验都不通过时继续四分。

总计检查 20,816 个矩形。16,546 个叶子由目标值排除，90 个叶子归入候选邻域。这一结论遍及整个相位矩形，前提仍是 $`D\le .160`$。

## 5. 第二次覆盖把剩余情形限制到短边向量的变化

假设 $`X\not\sim Z_*`$。对每组先用等权角均值定向，再改用最小二乘相位。由 $`2(1-\cos y)\le y^2`$ 和各带上端点乘 $`A_g`$ 不超过角权重的 $`1.05`$ 倍，
```math
\|X-Aw\|^2\le 1.05 E < 1.05\cdot .0241/.15 < .411^2 .
```
这里 $`Aw`$ 表示在每组把射线乘以 $`A_g`$。独立再覆盖同一矩形，要求
```math
L_0\le .006,\qquad M+32P_2<1/6000,\qquad \|Z-Aw_0\|<.129 .
```
前两项不够就细分。初始半宽已保证
$`\|Aw-Aw_0\|\le2\sqrt8\cdot.737 h_b+2\sqrt3\cdot.299(h_a+h_b)\lt .006`$。
故
```math
.154=.160-.006<R<.411+.129+.006=.546,\qquad D<.552 .
```

假定每条 $`|e|\lt 1.40`$ 的参考边都满足 $`|d_i-d_j|\le.099`$。对这些边用 $`.071`$ 向下取整的标量参数，因 $`\sqrt2\cdot .0709>.099`$ 足够。由 $`x^2,y^2\le .099^2/|e|^2`$，它们的余项总和至多是一个二次型
```math
d^{\mathsf T}S_1 d=\sum_{|e|<1.40}\frac{.099^2}{2|e|^2}
\left(a_l x^2+b_l y^2\right).
```
对其余边用 $`.58`$ 向下取整的标量参数，保留四次型。程序在 65,536 个叶子上逐一验证
```math
0\prec A\preceq H+32\Pi-S_1-I/40,\qquad
\sum_{|e|\ge1.40}L(z)\le 2R^2d^{\mathsf T}A d .
```
代回端点式，有
```math
0\le3(f(X)-f(Z))\le M+32P_2-R^2/40-(1-2R^2)d^{\mathsf T}A d<0 ,
```
因为 $`.154^2/40>1/6000`$。所以存在一条 $`|e|\lt 1.40`$ 的边使 $`|d_i-d_j|>.099`$。从参考列换回模板时，该边向量的误差至多为 $`\sqrt2 L_0\lt .009`$。这就同时给出 $`1.409`$ 和 $`.090`$ 两个阈值。

## 6. 数值误差与重放

[phase.py](phase.py) 用二进有理区间确定各单位根的幂及旋转后候选的坐标。七次单位根的实部是 $`8x^3+4x^2-4x-1`$ 在 $`(.62,.63)`$ 中的根。该区间上导数为正，另外两根为负。取正虚部，再用 $`-\zeta_7^4`$ 得十四次单位根。候选旋转取有理半角正切 $`-796790325807/10^{12}`$。所有输入区间的两端舍入到同一个格点。

[mesh.cpp](mesh.cpp) 的坐标刻度为 $`S=2^{49}`$，矩阵刻度为 $`T_s=2^{35}`$。下面的“单位”指相应刻度的倒数。浮点计算只用于提出有理参考列、辅助矩阵和开方初值。每次用于取舍的开方和长度分箱均用整数平方核实。

* 坐标乘除每次截断误差小于一个单位。半角旋转用 $`(1-x^2+2\mathrm i x)/(1+x^2)`$，半宽及细分中心为二进有理数。两次旋转和射线相乘后每个分量误差小于 $`50/S`$。复乘截断的二范数误差小于 $`3/S`$。模板的 $`u,v`$ 各自误差小于 $`150/S`$，各项 $`|p|+|q|\le40`$。单位复数的幂用逐次相乘的误差递推估计，重复平方时按因子重数计入误差。每项幂积误差小于 $`7000/S`$。每组绝对系数和小于 2，项数小于 40，故 25 点模板的总范数误差小于 $`10^{-9}`$。参考列本身视为精确格点。候选的舍入和范数计算另留 $`1000/S`$。
* 边平方长下取整两次得 $`m`$，$`1/5\lt m\lt 7`$。向量 $`e/m`$ 各分量相对真实 $`e/|e|^2`$ 的绝对误差小于 $`25/S`$，复平方误差小于 $`240/S`$。每点至多 24 项。力残差的分量绝对值和实测小于 $`100000/S`$，各组规范误差小于 $`10000/S`$，$`|\tau_g|\lt .1`$，加入射线及力的误差后均小于 $`\epsilon`$。对数按 $`(m-1)/(m+1)`$ 展开到 123 次，变量绝对值至多 $`.75`$，奇幂截断、除法及尾项合计每边小于 $`1000/S`$。另计输入误差及质量项后，目标差扣除 $`10^6/S`$ 足以给出下界。
* $`H,\Pi`$ 逐元素误差分别小于 $`10000/S,1000/S`$。改用矩阵格后 $`H+\beta\Pi`$ 每项不足 $`1+42000T_s/S\lt 4`$ 个单位，扣去对角 256 单位覆盖 50 列的行和。短边二次型中，先向上舍入 $`.099^2/|e|^2`$，它小于 $`.05`$。用 $`|e/|e|^2|\lt 2.24`$、$`a_l,b_l\lt 5`$ 和上述分量误差，二次型每项截断误差小于两个矩阵单位。每行至多 $`24\cdot4`$ 次，额外扣除 400 单位也覆盖 $`T_s/40`$ 的取整。
* 四次型的每条边只需存五个张量系数。每项为两组四个分量乘积的加权平均，输入与截断误差小于 $`7000/S`$，转到矩阵格后不足两个单位。辅助矩阵每项绝对值至多 8，故其四项差分至多 32。每边每个输出元素误差至多 $`4\cdot32\cdot2+1=257`$ 个矩阵单位，每行至多 $`24\cdot4`$ 次。加上 $`c\mathcal L(Q_0)`$ 逐元素截断，仍小于对角扣减的 100000 单位。每次整数 Schur 补的逐元素误差不足一单位，对角再扣 50 单位，故全部正主元足以证明所需的严格正定性。乘积及内积用有符号 128 位，消元数值回存前检查绝对值不超过 $`2^{61}`$。

从仓库根目录运行，使用 Python 3.11 以上的标准库和支持有符号 128 位整数的 C++20 编译器。
```sh
python -B -S -O studies/three-k-plus-one/verify.py
python -B -S -O studies/twenty-five-point/verify.py --jobs 4
python -B -S -O studies/twenty-five-point/refine.py --jobs 4
python -B -S -O scripts/build_gallery.py --check
```
第三条命令验证本文 486 个点对域的 4,028,694 个节点、[后续](VECTORS.md)新增 81 个域的 768,937 个节点和两次相位覆盖，核对树的叶子数、源文件与系数摘要及[增量报告](refinement_report.json)。无需优化器。报告中的全局轨道证明标志仍为假。

**剩余问题。** 取等轨道的唯一性要求排除第 5 节留下的区域。循环证书还给出更精确的必要条件。把 shape 证书的普通傅里叶平方和及 131 项循环平方和分别记为 $`K_0,K_1`$，保留第 1 节求和时的非负项就有
```math
K_0(X)+K_1(X)+.15E(X)<.0241 .
```
还需证明全局驻点不能在这一预算内同时满足距离和短边向量变化的下界。[后续证明](VECTORS.md)直接使用向量变化，不需要纯转角下界。
