# 十九点 Mordell 距离乘积的全局最大值与唯一性

**计算机辅助证明稿，待独立复核，未在 Lean 中形式化。** [证书推导](CERTIFICATES.md) · [重放报告](verification_report.json) · [图册和坐标](../../docs/CONFIGURATIONS.md) · [十八点方法](../eighteen-point-global/README.md)

## 结论

令 $Q(z)=\sum_{i=0}^{18}|z_i|^2$，$\Delta(z)=\prod_{i<j}|z_i-z_j|^2$。在 $z\in\mathbb C^{19}$、$Q(z)=19$ 下，令 $M_{19}=\max\Delta(z)$。记 $\omega=e^{\mathrm i\pi/6}$。所有最大点经整体旋转、重标号后均为

$$
Z_*=\{0\}\cup\{a\omega^{2j},\ b\omega^{2j+1},\ c\omega^{2j}:0\le j<6\}.
$$

这里 $a,b,c$ 由第 1 节的方程与[根盒](radii.json)确定。三圈都是正六边形，最内与最外两圈同向，中间一圈错开 $30^\circ$。外侧十二点虽等角排列，却有交替出现的两种半径。

|半径|近似值|点数|
|---|---:|---:|
|0|0|1|
|$a$|0.625841093025483|6|
|$b$|1.155037956597457|6|
|$c$|1.200365324293611|6|

$$
M_{19}=6^{18}(abc)^{42}
\big[(a^6+b^6)(b^6+c^6)(c^6-a^6)\big]^{12}.
$$

令 $L=2607292971257129080321843468407.35236926229601740239695169314967597504072300120736$，则 $L<M_{19}<L+10^{-50}$。唯一性的等价关系只用旋转和重排。点集的对称群为阶 12 的 $D_6$，有六条镜轴。

**English overview.** This computer-assisted draft gives a unique maximizing orbit up to rotation and permutation. The origin is surrounded by three concentric regular hexagons. The two larger hexagons alternate in angle and differ in radius by about 0.04532737. Six pair inequalities first localize an arbitrary maximizer, with no symmetry assumption. We use the common sixfold period to reduce the relative angle to a 15-degree interval. A torque estimate controls the displacement from the midpoint of each of 256 cells. A cubic cancellation and two quartic bounds on 741 quadratic monomials exclude 208 cells and take the other 48 into a single uniqueness neighbourhood. The proof awaits independent review and has not been formalized in Lean.

## 1. 搜索、平衡方程与严格基准

取 $f=\log\Delta-9Q$，用实内积 $\langle u,v\rangle=\Re\sum_i\bar u_i v_i$，则 $\nabla f=2F$，其中

$$
F_i(z)=\sum_{j\ne i}\frac{1}{\overline{z_i-z_j}}-9z_i.
$$

质量球面紧，最大值为正，故最大点无碰撞。若 $Q(z)=19$，则 $f(sz)-f(z)=171(2\log s-s^2+1)\le0$，$s>0$。所以任意最大点 $X$ 也是全空间的 $f$ 最大点，满足 $F(X)=0$。对无碰撞驻点，将力求和、再对力与位置的内积求和，得 $\sum_i z_i=0,\ 9Q=171$。

[自由搜索](search.py)用种子 192661，取高斯、两圈受扰正多边形、均匀圆盘各 800 组初值。全部 38 个实坐标自由变化。以下是一次 BFGS 运行的记录，相邻末位及非常接近的数值合并。收敛频率仅用于发现候选。

|半径小于 .8 的点数|$171+f$ 约值|次数|
|---:|---:|---:|
|7|70.03586530|1876|
|8|69.888901|274|
|6|69.841807|65|
|6|69.767319|185|

对上面给出的候选，置 $r=(a,b,c)$，$w=(a^6,-b^6,c^6)$。各顶点的切向力因反射为零。把共轭力乘以顶点本身，原点贡献 1，同圈另五点贡献 $5/2$，他圈用 $z^6-w_j$ 的对数导数求和，得到

$$
R_i=\frac72-9r_i^2+6\sum_{j\ne i}\frac{w_i}{w_i-w_j}=0,\qquad i=1,2,3.
$$

原点处的力因旋转为零。[区间检验](phase.py)在三个十进中心各加减 $2^{-300}$ 的盒上验证 $r\mapsto r+R(r)/18$ 自映压缩。故得到一个真驻点 $Z_*$，质量自动为 19。每个六边形内部的平方距离乘积为 $6^6r_i^{30}$，与中心的边贡献 $r_i^{12}$，圈间贡献 $|w_i-w_j|^{12}$，从而得到开头的乘积式。将该式和全部 171 条边的直接乘积分别做区间运算都得到同一夹逼。以下使用

$$
\log\Delta(X)\ge\log\Delta(Z_*)>B=70.03586529715.
$$

这里 $\exp B<L$ 由正项级数至 180 次、尾部从第 181 项按公比 $B/182$ 放大得到。现在暂时只用候选提供下界。

## 2. 从任意最大点到三组点

取任意 $m$ 个点，相对其质心同时乘复数 $t$，相对质心的平方距离和记为 $q$。Vandermonde 乘积变成 $t^{\binom m2}P(t)$。在单位圆上质量不变，$|P|$ 在 1 处取圆周最大值。最大模原理给出沿实轴从左的 $(\log |P|)'(1)\ge0$。由 $f$ 驻定及质量增量 $(|t|^2-1)q$，得 $9q\ge\binom m2$。取两点或删去一点，得到

$$
d_{ij}=|X_i-X_j|^2\ge 2/9,\qquad
19-\frac{19}{18}|X_i|^2\ge17,\qquad |X_i|^2\le 36/19 < 1.38^2 .
$$

沿用[多尺度共享指标张量](../eighteen-point-global/README.md)的点对表示。盘内 $k$ 点和盘外点之间的展平秩是 $2^{k(19-k)}$，对圆心和尺度积分给出对数核与逆距离平方核。这里直接用它们的点对形式。若一条边两端半径为 $r,s$ 且 $t=\Re X_i\bar X_j$，对任意分段径向权 $A$，由 $\langle X_i,F_i(X)\rangle=0$ 得

$$
\sum_{i<j}\left[
\frac{A(r)(r^2-t)+A(s)(s^2-t)}{d_{ij}}-
\frac{A(r)r^2+A(s)s^2}{2}\right]=0.
$$

将这个 Ward 恒等式、复矩零和、谐波正定核及点数约束加入对数上界，得到下表。每行断言 $\log\Delta(X)+\lambda E<B+\eta$。具体的代数构造、各行适用的闭带和 Bernstein 覆盖均见[有限证书](CERTIFICATES.md)。令 $m$ 为半径小于 $.8$ 的点数，$p$ 为最小半径。

|证书|条件|$\eta$|$\lambda$|$E$|
|---|---|---:|---:|---|
|count|$m\ne7$|−.002|0|0|
|hole|$m=7,\ p\ge.235$|−.09|0|0|
|offset|$m=7,\ .14\le p<.235$|−.007|0|0|
|radial|三组已确定|.009|.5|$D+.001U+.0002V$|
|radius|第一次收窄后|.0054|.55|$D+.001U+.0002V$|
|angles|第二次收窄后|.00052|.35|$D+.002U+.0005V$|

前三行依次强制 $m=7,\ p<.14$。由于 $2\cdot.235<.471<\sqrt{2/9}$，半径小于 $.235$ 的点至多一个。记这个点为 $C$，其余六个内点为 $I$，十二个外点为 $O$。中间组半径大于 $.471-.14=.331$。分别记两组的半径与辐角为 $(r_i,\theta_i),(s_j,\phi_j)$。令 $r_0^*=.62584,\ s_0^*=1.1777,\ h=.02266$，定义

$$
\begin{aligned}
L_r^2&=\sum_I(r_i-r_0^*)^2,\quad
M_r^2=\frac16\sum_{IO}(s_j-s_0^*-h\cos(6(\phi_j-\theta_i)))^2,\\
D&=p^2+L_r^2+M_r^2,\\
U&=\sum_{i<l\ \mathrm{in}\ I}(1-\cos(6(\theta_i-\theta_l))),\\
V&=\sum_{j<l\ \mathrm{in}\ O}(1-\cos(12(\phi_j-\phi_l))).
\end{aligned}
$$

对每个外点的六项取平均，有 $|s_j-s_0^*|\le M_r+h$。第四行给 $D<.009/.5<.135^2$，故 $r_i\in[.47,.785], s_j\in[.99,1.36]$。第五行给 $D<.0054/.55<.1^2$，故 $p<.1,\ r_i\in[.525,.727],\ s_j\in[1.055,1.301]$。最后一行给出联合估计

$$
E=D+.002U+.0005V<13/8750<.039^2 .
$$

## 3. 角度标号与相对相位

对两组分别取 $k=6,12$，组内辐角记为 $\psi_j$，令 $m_k=|\sum e^{\mathrm ik\psi_j}|/k$。两组的 $U,V$ 分别等于 $k^2(1-m_k^2)/2$，故两者均有 $m_k>.978$。将 $k\psi_j$ 减去合向量的辐角，取主幅角 $\xi_j$。则 $\sum(1-\cos\xi_j)=k(1-m_k)<.022k$。利用 $1-\cos u\ge u^2/2-u^4/24$ 在 $.53,.75$ 处的值与单调性，得两组分别有 $|\xi_j|<.53,.75$。

各点因此落在某个 $k$ 次根方向附近。若两点对应同一方向，平方距离分别至多为

$$
.202^2+(.727\cdot1.06/6)^2,\qquad
.246^2+(1.301\cdot1.50/12)^2,
$$

均小于 $2/9$。所以每方向恰有一点。吸收角误差均值后可写

$$
\theta_i=\alpha+2\pi i/6+x_i,\qquad
\phi_j=\beta+2\pi j/12+y_j,\qquad \sum x_i=\sum y_j=0.
$$

任一固定循环步长的角偏差之和都为零。这里联合证书还允许直接用全体边的平方和。对误差 $e$ 有 $\sum_{i<j}(e_i-e_j)^2=k\|e\|^2$，且 $k(e_i-e_j)=\xi_i-\xi_j$。两组右端绝对值分别小于 $1.06,1.50$，于是

$$
U\ge97\|x\|^2,\quad V\ge690\|y\|^2,\qquad
A_x=\|x\|<.09,\quad A_y=\|y\|<.067 .
$$

事实上将 $1-\cos u$ 下界为 $(1/2-u_{\max}^2/24)u^2$ 后，两系数分别是 $6^3(1/2-1.06^2/24)>97$ 与 $12^3(1/2-1.5^2/24)>690$。

以两组正多边形的方向为局部坐标，比较模板在中心取 0，中间组取 $r_0^*$，外组取

$$
S_j(t)=s_0^*+(-1)^jh\cos(6t),\qquad t=\alpha-\beta .
$$

对 $M_r$ 中六行先取平均，再移去余弦中的 $y_j$，最后关于 $x_i$ 展开。由 $\sum x_i=0$ 消去一次项，得到

$$
\|s-S(t)\|\le M_r+6h A_y+3h\sqrt{12}A_x^2<M_r+.012.
$$

由 $2(1-\cos x)\le x^2$，总距离至多

$$
\sqrt{D+.727r_0^*A_x^2+1.301(s_0^*+h)A_y^2}+.012
\le 2.15\sqrt E+.012.
$$

**选择旋转方向。** 将 $\alpha,\beta$ 各加上组内局部复坐标和的辐角，记为 $\alpha',\beta'$。每组局部虚部之和现在为零。若参考半径为 $r$、半径偏差和零均值角偏差的二范数至多为 $d,e$，由 $|\sin u-u|\le|u|^3/6$ 与 $\cos u\ge1-u^2/2$，辐角改变量至多为

$$
\frac{de+re^3/6}{kr-\sqrt k\,d-re^2/2}.
$$

分别代入 $(r_0^*,.039,.09)$ 和 $(s_0^*,.118,.067)$，分母均正，改变量小于 $.002,.001$。这里 $\|s-s_0^*\mathbf1\|\le M_r+\sqrt{12}h<.118$。

外组循环重标号使新相对角改变任意 $\pi/6$ 的整数倍，外模板的奇偶标记同步变换。必要时共轭并反向编号。经整体转动可取 $\beta'=0$，$t'=\alpha'-\beta'\in[0,\pi/12]$。将 $t'=2\arctan u$ 参数化，$0\le u\le.132$ 即足够，因为 $2(.132-.132^3/3)>(22/7)/12$。取所在等分区间的中点

$$
u_l=.132(2l+1)/512,\qquad t_l=2\arctan u_l,\qquad 0\le l<256.
$$

则 $|t'-t_l|\le.132/256<.000516$。

将局部均值旋到正实轴使其与模板均值更接近，去均值部分与均值正交。中间组的模板为常数，外组模板去均值后的范数小于 $.079$，对相位的导数范数小于 $6\cdot.079$。因此上述旋转和换用 $S(t_l)$ 额外花费至多 $.079(.001+6(.003+.000516))<.002$。再将中间组模板方向换至 $t_l$，增加距离至多 $\sqrt6 r_0^*\cdot.000516<.001$。下文的 $X$ 均取经过这些等距变换的版本。

## 4. 离散参考构型和连续误差

按 $I,O,C$ 的顺序定义方向 $w=(e^{\mathrm i t_l}\omega^{2i},\omega^j,1)$。令 $w_I,w_O$ 为只保留对应组、其余分量置零的向量。取[整数表](references.json)第 $l$ 行除以 $10^{13}$ 得 $(a_l,c_l,b_l,y_l)$。参考构型 $Y_l$ 在上述局部坐标中为

* 中间六点均为 $a_l$。
* 外组偶号点为 $c_l+\mathrm i y_l$，奇号点为 $b_l-\mathrm i y_l$。
* 中心为 0。

[证书](CERTIFICATES.md)逐行验证它到第 3 节最后模板的距离小于 $.032$。令 $Y=Y_l,\ v=X-Y,\ R=\|v\|$，有

$$
R<2.15\cdot.039+.012+.002+.001+.032<.14 .
$$

令 $\Pi$ 投影到 $\mathrm i w_I,\mathrm i w_O$ 的实张成空间。$Y$ 的两组局部虚部和为零。$X$ 的外组也满足此式，中间组的方向相差至多 $.000516$，所以

$$
\langle v,\mathrm i w_O\rangle=0,\qquad
\|\Pi v\|\le\sqrt6\cdot.727\cdot.000516<.001 .
$$

这一步给出整段相位的误差界。参考表不必精确解出随相位变化的驻点。令

$$
H(Y)=-\tfrac12\nabla^2 f(Y),\qquad A_l=H(Y)+15\Pi.
$$

[有限检验](phase.py)给出下列结论，全部参考点对的距离大于 $.57$。

1. $F(Y)=\tau_I\mathrm i w_I+\tau_O\mathrm i w_O+e$，$|\tau_I|,|\tau_O|<.006,\ \|e\|<10^{-8}$。
2. $A_l\succeq .6\,\mathrm{Id}$ 且 $A_l\succeq .6T$，其中 $T$ 是 $A_{127}$ 的固定正定下界。
3. 若 $u_l\ge.025$，则 $f(Y)-f(Z_*)<-.0004$。若 $u_l<.025$，则 $\|Y-Z_*\|<.082$。
4. 对所有参考构型共用一组非负边权 $W_{ij}$，有 $\sum W_{ij}|v_i-v_j|^4\le18R^2 v^\mathsf T T v$。边权定义见下一节。

## 5. 三次消去与两个四次界

令 $G(s)=f(Y+sv),\ \ell=G'(0)=2\langle F(Y),v\rangle$。记 $z=Y_i-Y_j,\ q=v_i-v_j,\ \zeta_{ij}=q/z$。因 $\sqrt2 R<.20<.57$，线段无碰撞，可逐边展开 $2\Re\log(1+s\zeta)$。三倍增量减去终点导数将三次项完全消去，得到

$$
3(G(1)-G(0))-G'(1)=
2\ell-v^\mathsf T H(Y)v+
2\Re\sum_{i<j}\zeta_{ij}^4\int_0^1\frac{s^3}{(1+s\zeta_{ij})^2}\,ds .
$$

余项公式可由展开 $(1+s\zeta)^{-2}$ 后逐项积分核对。对任意本节所用的线段，终点是最大点，故 $|z+q|^2\ge2/9$。利用

$$
|z+sq|^2=(1-s)|z|^2+s|z+q|^2-s(1-s)|q|^2
$$

及反三角不等式，取 $W_{ij}\ge2\int_0^1 s^3/(|z|^2|z+sq|^2)\,ds$。则积分余项的绝对值至多为 $\sum W_{ij}|q|^4$。[两次 741 阶矩阵检验](CERTIFICATES.md)分别用于下述两步。

**第一步，压缩到真驻点附近。** 记 $D_l=v^\mathsf T A_l v$。因 $X$ 是全空间最大点，$G'(1)=0,\ G(1)\ge G(0)$。结合上节估计，

$$
\begin{aligned}
0\le3(f(X)-f(Y))
&\le 2|\ell|+15\|\Pi v\|^2-(1-18R^2/.6)D_l\\
&<.000076-.4D_l .
\end{aligned}
$$

这里 $2|\ell|\le4(.006\sqrt6\cdot.001+10^{-8}R)$，因为外组转矩的贡献为零。若 $u_l\ge.025$，则左端大于 $3\cdot.0004$，矛盾，排除 208 段。其余 48 段用 $D_l\ge.6R^2$ 得 $R<.018$，从而 $\|X-Z_*\|<.018+.082=.100$。

**第二步，等号刚性。** 选择使 $X$ 到 $Z_*$ 距离最小的整体旋转，重新记 $v=X-Z_*,\ R=\|v\|<.118$。此时 $\langle v,\mathrm i Z_*\rangle=0$。以 $Y=Z_*$ 重用上式，$\ell=0$。令 $\Pi_*$ 为到 $\mathrm i Z_*$ 的投影，$A_*=H(Z_*)+15\Pi_*$。证书给 $A_*\succeq .1\,\mathrm{Id}$，对应的新边权满足

$$
\sum_{i<j} W^*_{ij}|v_i-v_j|^4
\le 70 R^2 v^\mathsf T A_* v.
$$

所以 $0\le3(f(X)-f(Z_*))\le-(1-70R^2)v^\mathsf T A_*v$。因 $70\cdot.118^2<1$，必有 $v=0$。

最后，$Z_*$ 在实轴反射下不变，故先前可能使用的共轭不会给出第二个旋转轨道。任何保持点集的等距变换固定质心，并保持半径 $a$ 的正六边形。该六边形的所有对称也保持另两圈，故对称群恰为 $D_6$。这同时证明了最大值公式、中心精确为零和唯一性。

## 6. 重放

从仓库根目录运行以下命令，使用 Python 3.11+ 标准库和支持有符号 `__int128` 的 C++20 编译器，默认 g++。第一条重建全部有限检验，可附加 `--record` 写报告。第二条用不同公式核对多项式及 Bernstein 变换。已有报告和浮点搜索输出均不参与验收。

```sh
python -B -S -O studies/nineteen-point-global/verify.py
python -B -S -O studies/nineteen-point-global/audit.py
```

本地重放通过 26 个根域、960,212 个细分节点，未决数为零。公式核对通过 92,803 个有理网格点。[验证报告](verification_report.json)含逐域计数及输入文件的 SHA-256。
