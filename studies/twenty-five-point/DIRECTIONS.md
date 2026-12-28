# 二十五点的短边转角与多边变化

[分组定理](README.md) · [相位模板](PHASE.md) · [傅里叶乘子](VECTORS.md) · [加权四次余项](EXCESS.md) · [重放程序](directions.py) · [整数检验](directions.hpp) · [报告](direction_report.json) · [中英文图册](../../docs/index.html#n25)

**计算机辅助证明稿，待独立复核。全局最优性与唯一性仍待证明。**

## 1. 主要结论

固定 $`\sum |X_i|^2=25`$，最大化 $`\Delta(X)=\prod_{i<j}|X_i-X_j|^2`$。设 $`X`$ 是全局最大点，且不能由候选 $`Z_*`$ 经整体旋转和重排得到。按 [PHASE.md 第 2 节](PHASE.md) 对齐三组点，取相位模板 $`T`$，置

```math
 t_{ij}=T_i-T_j,\quad \delta_{ij}=X_i-X_j-t_{ij},\quad u_{ij}=|\delta_{ij}|,\quad
 \theta_{ij}=\arg\!\frac{X_i-X_j}{t_{ij}},\quad
 \mathcal E_b=\{(i,j):i<j,\ |t_{ij}|<b\}.
```

**定理。** 以下条件同时成立。转角取主值，条数按无向边计算。

```math
\begin{aligned}
 \max_{\mathcal E_{.804}}|\theta_{ij}| &> .100\ {\rm rad},\\
 \max_{\mathcal E_{.804}}\left|\Im(\delta_{ij}/t_{ij})\right|&>.114,\\
 \#\{ij\in\mathcal E_{1.044}:u_{ij}>.0785\}&\ge2,\\
 \#\{ij\in\mathcal E_{1.044}:u_{ij}>.0635\}&\ge3 .
\end{aligned}
```

前两行可由不同的边实现。第一行直接限制转角，比[上一版](EXCESS.md)的“长度变化或转角”多排除了一类情形，即只发生大的长度变化、所有短边转角都很小。后两行对整个剩余区域有效，包括 $`m=\max_{\mathcal E_{1.044}}u_{ij}>.130`$。上一版的 $`.1025<m<.309`$ 和条件计数表仍适用。第 4 节还给出两条对所有 $`m`$ 有效的加权不等式。

**同一条边的联合条件。** 在 $`\mathcal E_{.804}`$ 中至少有一条边同时满足
```math
 |\theta_{ij}|>.090,\qquad |\Im(\delta_{ij}/t_{ij})|>.103 .
```

**可交给乘子法的线性条件。** 固定相位，写 $`a+\mathrm i b=\delta_{ij}/t_{ij}`$。由 $`u_{ij}<.309`$ 和 $`|t_{ij}|>.456`$ 得 $`1+a>0`$。利用 $`\tan .1>.1+.1^3/3>.1003`$，至少有一条长度小于 .804 的模板边满足下列两支之一。
```math
 b>.1003(1+a)\quad\text{或}\quad -b>.1003(1+a).
```
此外还须有一条同一长度范围内的边满足 $`\pm b>.114`$ 中的一支。两组条件均可乘以 $`|t_{ij}|^2`$ 去掉除法。不能预先指定是哪一条边，也不能要求两个条件来自同一条边。

联合条件则只需选一条边和一个符号。由 $`\tan .09>.09+.09^3/3>.0902`$，有
```math
 \exists\, ij\in\mathcal E_{.804},\quad \exists\,\sigma\in\{-1,1\}:\qquad
 \sigma b>.0902(1+a),\quad \sigma b>.103.
```

**English summary.** For any other maximizing orbit, some template edge shorter than 0.804 must turn by more than 0.100 radians. The perpendicular component of the vector change on a possibly different edge of that class exceeds 11.4% of its template length in magnitude. A single edge in this class must satisfy both bounds with thresholds of 0.090 radians and 10.3%. Among edges shorter than 1.044, at least two vector changes exceed 0.0785 and at least three exceed 0.0635. These counts hold without a cap of 0.130 on the largest change. The proof combines Fourier bounds, a comparison using two positive quadratic forms and a bound on the contribution of each edge. Global optimality and uniqueness remain open.

## 2. 两个正定二次型的乘积

对每个相位矩形沿用 [EXCESS.md 第 2 节](EXCESS.md) 的有理参考列 $`Z`$。令 $`d=X-Z,\ R=\|d\|_2`$。每对点使用
```math
e=Z_i-Z_j,\quad v=|d_i-d_j|,\qquad z=(d_i-d_j)/e=x+\mathrm i y.
```
[傅里叶平方和与八方向检验](VECTORS.md)给出 $`.160<D=\|X-T\|<.449`$，且 $`|t_{ij}|<1.409`$ 时 $`u_{ij}<.309`$。结合 $`\|Z-T\|\le.006`$、$`|e-t_{ij}|<.0035`$ 与 $`|e|\ge.46`$，可用
```math
 .154<R<.455,\qquad v\le l_e,\qquad
 l_e=\begin{cases}.313&|e|<1.40,\\ .644&|e|\ge1.40.\end{cases}
```
后一段用 $`v\le\sqrt2 R`$。按 [PHASE.md 第 3、5 节](PHASE.md)，令 $`H_0=H+32\Pi`$。由全局最大性及驻点条件有
```math
0\le3(f(X)-f(Z))<1/6000-d^{\mathsf T}H_0d+\sum_e L(z),
\qquad L(z)\le(a_e x^4+b_e y^4)/2 .
\tag{1}
```
按 $`k=\lfloor100|e|\rfloor`$ 取标量系数，$`k<140`$ 使用参数 .222，$`k\ge140`$ 使用 .456，均向下取整到 $`2^{-49}`$ 格。第 4 节还将对部分边使用适用范围较小的表。

**矩阵引理。** 设 $`A,B\succ0`$，$`P(d)=\sum_r\omega_r(h_r^{\mathsf T}d)^4`$ 且 $`\omega_r\ge0`$。在实对称矩阵上定义
```math
\mathcal L(U)=(AUB+BUA)/2,\qquad
\mathcal K(U)=\sum_r\omega_r h_rh_r^{\mathsf T}U h_rh_r^{\mathsf T}.
```
若存在 $`Q\succ0`$ 满足 $`c\mathcal L(Q)-\mathcal K(Q)\succ0`$，则
```math
 P(d)\le c\,(d^{\mathsf T}A d)(d^{\mathsf T}B d).
\tag{2}
```

证明只需在[原 Lyapunov 引理](PHASE.md)中作合同变换。令 $`V=B^{1/2}UB^{1/2},\ C=B^{-1/2}AB^{-1/2}`$。对输出左右乘 $`B^{-1/2}`$ 后，$`\mathcal L`$ 化成 $`(CV+VC)/2`$，$`\mathcal K`$ 中的向量变为 $`B^{-1/2}h_r`$。新见证为 $`B^{1/2}QB^{1/2}`$，代入向量 $`B^{1/2}d`$ 即得 (2)。程序只检验原矩阵，不需求平方根矩阵。

## 3. 转角证明

在本节中令 $`S_0=\{ij:|e|<.80\}`$。先考虑每条 $`S_0`$ 中的边均满足
```math
y^4\le .135^2 y^2+.02x^4.
\tag{3}
```
若 $`|y|\le.135`$，(3) 自动成立。若 $`|y|\le.109(1+x)`$，(3) 也成立。具体地，$`x\le.23`$ 时直接用 $`.109(1+.23)<.135`$。$`x\ge.46`$ 时有 $`(.109(1+.46)/.46)^4<.02`$。中间三段的端点依次为 .23、.28、.35、.46。每段 $`[l,h]`$ 用 $`q=.109^2(1+h)^2`$，验证 $`q(q-.135^2)<.02l^4`$，再利用 $`u(u-.135^2)`$ 在 $`[0,q]`$ 上取最大值于端点。

记 $`J(d)=\sum_{S_0}y^2`$，$`V(d)=\sum_{S_0}(x^2+y^2)`$，$`s^{\mathsf T}d=\sum_{S_0}x`$。置
```math
\begin{aligned}
 U(d)&=\tfrac12\sum_{S_0} b_e\,.135^2 y^2,\\
 P(d)&=\tfrac12\sum_{S_0}(a_e+.02 b_e)x^4+
        \tfrac12\sum_{e\notin S_0}(a_e x^4+b_e y^4).
\end{aligned}
```
这里用边 $`e`$ 代表对应的下标对。把 $`P`$ 中每个 $`x^4,y^4`$ 分别改为 $`(l_e/|e|)^2 x^2,(l_e/|e|)^2 y^2`$ 得到 $`P_2`$。由 (1) 和 (3)，
```math
 \sum L(z)\le U(d)+P(d)\le U(d)+P_2(d),\qquad
 K(d):=d^{\mathsf T}H_0d-U(d)-P_2(d)<1/6000 .
```
每个叶子独立检验
```math
\begin{aligned}
 &\#S_0\le68,\qquad \|s\|<16.01,\qquad V(d)\le32 R^2,\\
 &0<d^{\mathsf T}A d\le d^{\mathsf T}H_0d-U(d)-.010R^2,\\
 &0<d^{\mathsf T}B d\le J(d)+K(d),\qquad
 P(d)\le .9(d^{\mathsf T}A d)(d^{\mathsf T}B d).
\end{aligned}
```
第二、三行针对非零向量，末项由 (2) 验证。由 $`.010 R^2>1/6000`$，若 $`.9(J(d)+1/6000)\le1`$ 则 (1) 右端为负。因此
```math
 \text{若 (3) 在 }S_0\text{ 上成立，则}\qquad J(d)>10/9-1/6000 .
\tag{4}
```

**推出转角。** 反设 $`\mathcal E_{.804}`$ 中所有转角绝对值均不超过 .100。$`S_0`$ 包含于该集合，且 $`e`$ 与 $`t_{ij}`$ 的夹角小于 .008，因为 $`.0035/.46<\sin(.008)`$。故 $`|\arg(1+z)|<.108`$。于是 $`|y|\le\tan(.108)(1+x)<.109(1+x)`$，从而可用 (4)。另一方面
```math
 J(d)\le .108^2\sum_{S_0}|1+z|^2
 \le .108^2(68+2\cdot16.01 R+32 R^2)<10/9-1/6000 .
```
矛盾。这里利用了所有边的有符号一次项之和，逐条取绝对值会丢失这部分信息。

**推出法向变化。** 若 $`S_0`$ 中 $`|y|\le.127`$ 处处成立，(3) 成立而 $`J(d)\le68\cdot.127^2`$，也与 (4) 矛盾。取 $`|y|>.127`$ 的边。由
```math
\left|\frac{\delta_{ij}}{t_{ij}}-z\right|
= |1+z|\frac{|e-t_{ij}|}{|t_{ij}|}
< (1+.313/.46)\frac{.0035}{.46-.0035}<.013
```
得到定理第二行。

**推出同一条边的联合条件。** 反设每条 $`S_0`$ 中的边至少满足下列一项。

* 转角绝对值不超过 .090。此时 $`|y|\le h(1+x)`$，其中 $`h=.0985>\tan(.098)`$。
* 法向变化的相对值不超过 .103。由上面的转移估计，$`|y|\le p=.116`$。

两种情形都能用 (3)，故 $`J>1.11`$。另一方面，$`.035(p^2-h^2)>p^2 h^2`$，配方得到对所有实数 $`x`$ 都有 $`h^2(1+x)^2\le p^2+.035x^2`$。因此两种情形都给出 $`y^2\le p^2+.035x^2`$。求和得
```math
 J\le 68p^2+.035(V-J)
 <68\cdot.116^2+.035(32\cdot.455^2-1.11)
 =1.108026<1.11 ,
```
矛盾。这里允许每条边各自选择上述两种情形之一。

## 4. 用逆矩阵限制单条边的贡献

令 $`S_1=\{ij:|e|<1.04\}`$，记 $`\epsilon=.0035`$。下列两行各给出一条必要条件。对 $`S_1`$ 内的边另用一份参数为 $`r`$ 的局部标量表，记系数为 $`a'_e,b'_e`$，适用范围包含 $`v\le2p`$。第 2 节的全范围系数仍记为 $`a_e,b_e`$。

|行|$`p`$|$`r`$|$`c`$|
|---|---:|---:|---:|
|1|.082|.117|2.4|
|2|.067|.096|2.3|

对任一组系数记
```math
 C_e(a,b)[d]=\frac{a x^2+b y^2}{2|e|^2},\qquad C'_e=C_e(a'_e,b'_e),\quad C_e=C_e(a_e,b_e).
```
此处方括号表示二次型求值。于是 $`L(z)\le v^2 C_e[d]`$，在局部表适用时另有 $`L(z)\le v^2 C'_e[d]`$。取正定矩阵 $`A`$ 验证
```math
\begin{aligned}
 d^{\mathsf T}A d&\le d^{\mathsf T}H_0d-.008R^2-p^2\sum_{S_1}C'_e[d],\\
 \sum_{e\notin S_1} L(z)&\le c R^2 d^{\mathsf T}A d .
\end{aligned}
```
后一行用 (2) 且 $`B=I`$。另检验两套逐边上界 $`C'_e\preceq h_e A,\ C_e\preceq g_e A`$，如下表。

|参考边长区间|第 1 行 $`h_e`$|第 1 行 $`g_e`$|第 2 行 $`h_e`$|第 2 行 $`g_e`$|
|---|---:|---:|---:|---:|
|[.46,.49)|25.5|32|20|26|
|[.49,.55)|17|22|14|18|
|[.55,.62)|10|12|8|9.5|
|[.62,.75)|8|10|6|7.5|
|[.75,.95)|4|6|3|4.8|
|[.95,1.04)|2|2|1.4|1.6|

**怎样同时检验所有边。** 每行对每个叶子只需一个对称矩阵 $`W`$，验证 $`(AW+WA)/2\succ I`$。由正定 $`A`$ 的 Lyapunov 逆算子保持半正定序，$`W\succ A^{-1}`$。令 $`D_e d=(\Re(d_i-d_j),\Im(d_i-d_j))^{\mathsf T}`$，$`U_e`$ 的两行分别为 $`(\Re e,\Im e),(-\Im e,\Re e)`$。验证二阶不等式
```math
 U_eD_e W D_e^{\mathsf T} U_e^{\mathsf T}
 \prec 2h_e |e|^6\,\operatorname{diag}(1/a'_e,1/b'_e).
```
因为 $`U_eD_e d=|e|^2(x,y)^{\mathsf T}`$，用 $`A^{-1}`$ 替换 $`W`$，取 Schur 补即得所需上界。全范围表同理。

**回到模板。** 对每条 $`ij\in\mathcal E_{1.044}`$，根据 $`\max(.46,|t_{ij}|-\epsilon)`$ 查表得 $`h,g`$，末段向右延长。各列单调不增，因此对于 $`S_1`$ 中的边，这样查得的数不会偏小。令 $`q=(u_{ij}+\epsilon)^2`$，置
```math
 W_p(ij)=\begin{cases}
 h(q-p^2)_+,& q\le4p^2,\\
 g q,& q>4p^2 .
 \end{cases}
```
若 $`q\le4p^2`$，则 $`v\le 2p`$，故 $`L-p^2 C'_e[d]\le (q-p^2)_+ C'_e[d]`$。另一情形直接丢掉减项。两种情形均以 $`W_p(ij)d^{\mathsf T}A d`$ 为上界。代入 (1)，由 $`.008R^2>1/6000`$ 得到对所有 $`m`$ 都成立的条件
```math
 \boxed{\qquad
 \sum_{\mathcal E_{1.044}}W_p(ij)+c(D+.006)^2>1 .
 \qquad} \tag{5}
```
事实上，直接代入 (1) 得
```math
0<1/6000-.008R^2+
\left(\sum_{S_1}W_p(ij)+cR^2-1\right)d^{\mathsf T}A d .
```
因此仅在 $`S_1`$ 上求和并用 $`R`$ 代替 $`D+.006`$ 也成立。扩大求和范围只加入非负项，且 $`R\le D+.006`$。式 (5) 采用模板量，便于与傅里叶预算一起使用。

**条数。** 程序验证 $`S_1`$ 中每条边至少有两个不同的共同邻点，即经它们分别形成两个全在 $`S_1`$ 内的三角形。令 $`b=p-\epsilon`$。若至多一条边超过 $`b`$，或者至多两条边超过 $`b`$，则对每条超标边，至少有一个三角形的另两条边都不超标。由 $`\delta_{ij}=\delta_{ik}+\delta_{kj}`$ 得 $`u_{ij}\le2b`$。因此只需 (5) 第一段。分别代入“第 1 行至多一条”和“第 2 行至多两条”的假设，左端至多为
```math
\begin{aligned}
 25.5(.1605^2-.082^2)+2.4\cdot.455^2&=.982284375,\\
 2\cdot20(.1305^2-.067^2)+2.3\cdot.455^2&=.9778075 .
\end{aligned}
```
均小于 1，矛盾。两种计数允许重叠。

## 5. 零相位的一支为何仍需加权和

取 $`\alpha=\beta=0`$，选 $`ij=(0,8)`$ 和 $`\sigma=-1`$。把模板表的中组与外组系数分别求和得 $`t_{0,8}=.770824-1.239471=-.468647`$。对[上次的三个样本](EXCESS.md)，$`\Im\delta_{0,8}>.10259`$ 且 $`|\delta_{0,8}|<.1031`$，故
```math
 -b>\frac{.10259}{.469}>.218,\qquad
 |\sin\theta_{0,8}|>\frac{.10259}{.469+.1031}>.179 .
```
因此它们在同一条边上连两项较强的单项界也通过，且都属于联合条件的负号分支。三个样本在 0、8、22 号点坐标相同，并满足这三点的受力方程。[七份平方和的平均值检验](EXCESS.md)说明，在包含这三个样本的分支上，即使固定这三点，仅用每份平方和的一条公共仿射下界与已列的零等式乘子仍无法严格分离。第 1 节的同边条件本身不能消除这个障碍。[已有的加权四次不等式](EXCESS.md)则逐一排除了这三个样本。这里没有排除整条负号分支。

## 6. 有限检验与误差

[directions.py](directions.py) 从 [mesh.cpp](mesh.cpp) 提取第二次覆盖、参考列、标量界及原有的矩阵检验，在临时目录编译。它重算逐边模板误差与 300 条边的分箱。[directions.hpp](directions.hpp) 在每个叶子上重新检验第 3、4 节的矩阵。共 86,016 个相位节点、65,536 个叶子和 2,942,370 个标量节点。浮点数只用来提出见证和平方根、分箱的初值。

以下误差补充 [PHASE.md 第 6 节](PHASE.md) 与 [EXCESS.md 第 5 节](EXCESS.md)。坐标刻度 $`S=2^{49}`$，矩阵刻度 $`T_s=2^{35}`$。

* 二次型用 $`e/|e|^2`$ 的格点近似，各分量误差小于 $`25/S`$。用于减去的非负系数向上放宽。因 $`l_e/|e|<.69`$，每个方向的系数小于 1.3。每项乘积取整及转格后，单个矩阵元素误差小于两个矩阵单位。每个型每行至多 $`24\cdot4`$ 次贡献，两个型相加时扣除的 1024 单位仍足够。$`s`$ 每个实分量至多累加 24 个误差，程序以 16 作格点检验，结论放宽到 16.01。
* 第 3 节将 $`a_e+.02 b_e`$ 向上取整，检验结果小于 5。保留四次项的张量误差沿用原估算，每行至多 $`24\cdot4\cdot257`$ 个矩阵单位。验证 (2) 时 $`AQ`$ 在矩阵格截断后再乘 $`B`$，后者各元素绝对值小于 100。对称化并乘 .9 后，每个元素误差小于 5002 单位，故对角扣除 500000 单位覆盖全行及张量误差。第 4 节用 $`B=I`$ 的原检验，对角扣除 100000 单位。
* $`(AW+WA)/2-I`$ 逐元素截断后对角扣除 64 单位。二阶检验中 $`W`$ 每项绝对值小于 8，四项差分小于 32。$`U_e`$ 各分量向零截断到 $`2^{-28}`$ 网格，模小于 1.04。左端每个元素的误差小于 $`4\cdot32\cdot2.1/2^{28}+1/T_s`$，故对角增加 $`\lfloor T_s/10000\rfloor`$ 单位足够。右端的边长六次幂及商都向下取整。
* 矩阵乘法和整数 Schur 补用有符号 128 位中间量。辅助矩阵元素绝对值小于 8，$`AQ`$ 中间元素检验小于 $`10^5`$，乘 $`B`$ 及乘系数后仍在范围内。各正定检验每轮消元后再扣除矩阵阶数个单位以覆盖截断。

按[复算说明](../../docs/REPRODUCING.md)先核实分组、相位与向量证书，再从仓库根目录运行

```sh
python -B -S -O studies/twenty-five-point/directions.py --jobs 4
python -B -S -O scripts/build_gallery.py --check
```

**仍需排除的区域。** 上述结论同时限制转角、法向位移、向量变化条数和加权和。它们没有给出满足这些条件的全局驻点，也未排除所有满足条件的分支。原先的乘积比上界 $`1\le M_{25}/\Delta(Z_*)<1.00866`$ 不变。
