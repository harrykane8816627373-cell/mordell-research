# 二十二点 Mordell 距离乘积的全局最大值与唯一性

**计算机辅助证明稿，待独立复核，尚未在 Lean 中形式化。** [证书与误差界](CERTIFICATES.md) · [重放报告](verification_report.json) · [中英文图册](../../docs/index.html#n22) · [坐标说明](../../docs/CONFIGURATIONS.md)

## 结论

令 $Q(z)=\sum_{i=0}^{21}|z_i|^2$，$\Delta(z)=\prod_{i<j}|z_i-z_j|^2$，$M_{22}=\max_{Q(z)=22}\Delta(z)$。记 $\omega=e^{\mathrm i\pi/7}$。在复平面上，所有最大点经整体旋转与重排均化为

$$
Z_*=\{0\}\cup\{a\omega^{2j},\ b\omega^{2j+1},\ c\omega^{2j}:0\le j<7\}.
$$

三个半径由第 1 节的方程与[根盒](radii.json)确定。内、外两个正七边形的顶点逐对在同一条射线上，中间的正七边形转过 $\pi/7$。外侧十四个点的辐角等距，半径在 $c$ 与 $b$ 之间交替。点集的对称群为阶 14 的 $D_7$，恰有七条镜轴。

|位置|半径近似值|点数|
|---|---:|---:|
|原点|0|1|
|内圈 $a$|0.618539299527393|7|
|中圈 $b$|1.154387541421674|7|
|外圈 $c$|1.194845463651149|7|

$$
M_{22}=7^{21}(abc)^{56}
\left[(a^7+b^7)(b^7+c^7)(c^7-a^7)\right]^{14}.
$$

取

$$
L=489242524978967748068785693108177456589.08268667306710274988316199496090957757116870727.
$$

则 $L<M_{22}<L+10^{-47}$。

**English overview.** The maximizer consists of the origin and three concentric regular heptagons. The innermost and outermost heptagons are aligned. The middle one is rotated by $\pi/7$. The orbit is unique up to rotation and permutation. Of the 2,400 unconstrained starts, the most frequent numerical outcome had a smaller product. Fifteen pair bounds first locate every possible maximizer without assuming symmetry. The proof then combines nine cyclic angle identities, a mesh of 256 relative phases and two quartic bounds on 990 quadratic monomials. This computer-assisted draft awaits independent review and has not been formalized in Lean.

## 1. 自由搜索和精确候选

令 $f=\log\Delta-\tfrac{21}{2}Q$。实内积为 $\langle v,w\rangle=\Re\sum_i\bar v_i w_i$，则 $\nabla f=2F$，其中

$$
F_i(z)=\sum_{j\ne i}\frac{1}{\overline{z_i-z_j}}-\tfrac{21}2 z_i .
$$

质量球面紧，乘积有正的最大值，故最大点无碰撞。若 $Q(z)=22$，则 $f(sz)-f(z)=231(2\log s-s^2+1)\le0$ 对每个 $s>0$ 成立。故任一最大点 $X$ 也是全空间的 $f$ 最大点，满足 $F(X)=0$。对任意无碰撞驻点，求和及与位置作内积求和分别得 $\sum_i z_i=0$ 和 $21Q/2=231$。

[搜索](search.py)用种子 222661，从高斯点、受扰的两圈正多边形和均匀圆盘点各取 800 组初值，放开全部 44 个实坐标做 BFGS。按 $231+f$ 的八位小数和半径小于 $.8$ 的点数分组，一次运行结果如下。

|浮点目标|半径小于 $.8$ 的点数|次数|
|---:|---:|---:|
|89.08592168|8|575|
|89.03288191|9|1,091|
|89.00385245|9|410|
|89.00377348|9|324|

最高一档的半径分成一个单点与三组七点。由其辐角得到开头的候选。以下只用这个候选建立严格下界。第 2 节开始处理任意最大点，分组、形状和对称性都需要推导。

置 $r=(a,b,c),\ w=(a^7,-b^7,c^7)$。每个顶点所在直线都是反射轴，切向力为零。计算顶点 $z$ 乘该点的共轭力。原点贡献 1，同圈另六点贡献 3，其他两圈用 $z^7-w_j$ 的对数导数求和，得到

$$
R_i(r)=4-\tfrac{21}2 r_i^2+7\sum_{j\ne i}\frac{w_i}{w_i-w_j}=0,\qquad 1\le i\le3.
$$

原点的力由七重旋转对称性为零。[区间检验](phase.py)在三个十进中心各加减 $2^{-300}$ 的盒上验证 $r\mapsto r+R(r)/21$ 自映且压缩，故存在唯一真根，给出驻点 $Z_*$。每个七边形内部的平方距离乘积为 $7^7r_i^{42}$，与原点的边贡献 $r_i^{14}$，圈间贡献 $|w_i-w_j|^{14}$，从而得到开头的乘积式。将此式与全部 231 条边的直接乘积分别做区间运算，都给出 $(L,L+10^{-47})$ 内的区间。以下用到

$$
\log\Delta(X)\ge\log\Delta(Z_*)>B=89.08592167541.
$$

这里 $\exp B<L$ 由正项级数至 180 次、尾部从第 181 项按公比 $B/182$ 放大得到。

## 2. 先验界、张量与 Ward 项

选任意 $m$ 点，相对所选质心乘复数 $t$，记原来相对质心的平方距离和为 $q$。Vandermonde 乘积变为 $t^{\binom m2}P(t)$。在 $|t|=1$ 上，质量不变，故 $|P|$ 在 1 处取得圆周最大值。由最大模原理沿实轴从左求导得 $(\log|P|)'(1)\ge0$。质量增量是 $(|t|^2-1)q$，由 $f$ 驻定得 $\tfrac{21}2 q\ge\binom m2$。取两点或删去一点分别得

$$
d_{ij}=|X_i-X_j|^2\ge4/21,\qquad
22-\tfrac{22}{21}|X_i|^2\ge20,\qquad |X_i|^2\le42/22<1.39^2 .
$$

沿用[十七点的共享指标表示](../seventeen-point-global/README.md)。完全图的每条边给两端各放一个指标，取张量 $e_0\otimes e_0+e_1\otimes e_1$，对边独立作张量积，按顶点合并。把圆盘内的 $k$ 个顶点与盘外顶点分开，展平秩为 $2^{k(22-k)}$，跨边各贡献秩 2，同侧边贡献秩 1。对半径 $R$ 的盘，将秩的二进对数按圆心积分再除以 $2\pi R^2$。每边贡献 $1-q_0(\sqrt d/R)$，$q_0(s)$ 是中心距 $s$ 的两单位盘重合面积除以 $\pi$。

截断尺度积分再换元，用 $q_0(0)=1$、原点附近的 Lipschitz 性和紧支撑，得到第一式。单位盘指示函数卷积的积分给 $2\int_0^\infty s q_0(s)\,ds=1$，得到第二式。

$$
\log d=2\int_0^\infty[q_0(1/R)-q_0(\sqrt d/R)]\,\frac{dR}{R},
\qquad
\frac1d=2\int_0^\infty q_0(\sqrt d/R)\,\frac{dR}{R^3}.
$$

令 $r,s$ 为端点半径，$t=\Re(X_i\overline{X_j})$。允许依赖点标签的分段径向权 $A$，记 $\omega=A(r)(r^2-t)+A(s)(s^2-t)$。将 $\langle F_i,X_i\rangle=0$ 乘 $A(r)$ 后求和，有

$$
\sum_{i<j}\left[\frac{\omega}{d}-\frac{A(r)r^2+A(s)s^2}{2}\right]=0 .
$$

所以在第一式中把第二个重合核乘 $1+\omega/R^2$，再逐边补回半和，总目标不变。解出原始对数后便得到[点对上界](CERTIFICATES.md)中的 Ward 修正。张量表示解释两个核的来源。实际计算直接使用力恒等式，另用谐波正定性、整数点数和角度约束。

## 3. 排除竞争分组和过小半径

对任一全局最大点 $X$，令 $m$ 为半径小于 $.82$ 的点数，$p$ 为最小半径。[点对证书](CERTIFICATES.md)逐边证明 $\log\Delta(X)+\kappa E<B+\eta$。先使用 $\kappa=0$ 的下列十二行。各行可使用此前的结论。负的 $\eta$ 与第 1 节矛盾，故所列情形全部被排除。

|证书|要排除的情形|$\eta$|
|---|---|---:|
|count|$m\le5$ 或 $m\ge12$|−.009|
|six|$m=6$|−.009|
|seven|$m=7$|−.009|
|ten|$m=10$|−.012|
|eleven|$m=11$|−.030|
|nineHole|$m=9,\ p\ge.17$|−.002|
|nine|$m=9,\ p<.17$|−.006|
|center|$m=8,\ p\ge.14$|−.004|
|middle|一个非中心内点半径在 $[.296,.37]$|−.008|
|split|一个外点半径在 $[.82,.95]$|−.003|
|floorI|一个非中心内点半径在 $[.37,.486]$|−.008|
|floorO|一个外点半径在 $[.95,1.01]$|−.0025|

第一行利用整数点数的空档，$(m-17/2)^2-49/4$ 在该行条件下非负。前五行只留下 8 与 9。若 $m=9$，则 nineHole 给出 $p<.17$。由 $(.17+.266)^2<4/21$ 及最小间距，其余八个内点的半径都大于 $.266$。这正好进入 nine 的三个闭带，排除整支。若 $m=8$，同理 center 使 $p<.14$，由 $(.14+.296)^2<4/21$ 得另七个内点半径大于 $.296$。此时把最小半径点记为 $C$，另七个内点记为 $I$，外侧十四点记为 $O$。此处尚未假定 $C$ 位于原点。

最后四行每次将一个可能违反界的点单独标记。其余同组点仍在原闭带，允许多个违规点并存。先把 $I$ 的下界提高到 $.37$，再把 $O$ 的下界提高到 $.95$，最后分别提高到 $.486$ 与 $1.01$。放宽第一组下界后，按 $I,O,C$ 次序可用

$$
\mathcal T=([.48,.82],[1.01,1.39],[0,.14]).
$$

## 4. 用排序方差给两组标号

记 $k=7,h=14$。以下恒等式中的组大小可任意选取。

**排序方差。** 对任意 $k$ 个方向，将辐角在同一个长度 $2\pi$ 的半开区间内排序，写为 $\phi_j=\beta+2\pi j/k+y_j$，选 $\beta$ 使 $\sum y_j=0$，下标从零起。令 $\theta_{ij}=\arccos\cos(\phi_j-\phi_i)$。无需预先证明这些方向接近正多边形，就有

$$
\sum_{i<j}(\pi-\theta_{ij})^2
=\frac{\pi^2(k-1)(k-2)}{6}+k\sum_j y_j^2 .
$$

事实上，左边逐项等于 $(\pi-(\phi_j-\phi_i))^2$。展开后，常数项是 $\sum_{\ell=1}^{k-1}(k-\ell)(\pi-2\pi\ell/k)^2$，即所示常数。线性项按循环步长配对，反向同时改变 $\pi-2\pi\ell/k$ 和 $y_{j+\ell}-y_j$ 的符号。故把有向全和除以二得到无序和。每个步长上，$\sum_j(y_{j+\ell}-y_j)=0$。二次项由零均值给出。

对大小为 $n$ 的一组定义 $E_n$ 为下式各边之和，其中 $\pi_0=3.141592653589793<\pi$。

$$
\frac{(\pi-\arccos c)^2}{n}-\frac{\pi_0^2(n-2)}{3n^2}.
$$

由恒等式，$E_n$ 至少为对应角误差的平方和。按角度排序，写

$$
\theta_i=\alpha+2\pi i/k+x_i,\qquad
\phi_j=\beta+2\pi j/h+y_j,\qquad
\sum x_i=\sum y_j=0,\qquad a_x=\|x\|_2,\quad b_y=\|y\|_2.
$$

在闭带 $\mathcal T$ 上对 $I,O$ 分别用 inner、outer 证书，代价为 $E_7,E_{14}$，取 $(\eta,\kappa)=(.016,.25),(.011,.54)$。由严格基准得

$$
a_x^2<.016/.25,\qquad b_y^2<.011/.54.
$$

两坐标差至多为向量二范数的 $\sqrt2$ 倍，故两组角误差直径分别小于 $.414,.218$。下文 $c$ 为边两端辐角差的余弦，原点的辐角可任取。

两组误差直径都小于各自的 $\pi/n$。记角误差为 $v_j$。对 $1\le\ell<n/2$，有向边 $j\to j+\ell$ 的角差模 $2\pi$ 在 $(0,\pi)$ 内，故

$$
\delta_{j,\ell}=\arccos c_{j,j+\ell}-2\pi\ell/n=v_{j+\ell}-v_j,\qquad
\sum_j\delta_{j,\ell}=0 .
$$

$I$ 组有三个这样的步长，$O$ 组有六个。十四点组的步长 7 单独处理。每对只取一次，此时 $\delta=\arccos c-\pi=-|v_{j+7}-v_j|$，只使用平方，不施加零和。于是每组的无序边仍满足 $\sum\delta^2=n\sum v_j^2$。对任一径向函数，各短步长的两端函数和总计为全组函数和的两倍，步长 7 只等于一倍。

## 5. 从固定步长到相位区间

用 $r_i,s_j$ 表示 $I,O$ 两组的半径，令 $T_k(\cos t)=\cos(kt)$。取

$$
(A,D,H,w_I,w_O)=(.6181,1.17482,.0202,.485,1.65).
$$

在第 4 节已知的角域上，[cycle 证书](CERTIFICATES.md)取 $\kappa=.28,\eta=.004$，代价为

$$
\begin{aligned}
L_r^2&=\sum_i(r_i-A)^2,\qquad
M_r^2=\frac1k\sum_{i,j}\big(s_j-D-H T_k(\cos(\phi_j-\theta_i))\big)^2,\\
\sigma^2&=p^2+L_r^2+M_r^2+w_Ia_x^2+w_Ob_y^2.
\end{aligned}
$$

由 $\log\Delta(X)>B$ 得 $\sigma^2<.004/.28$，故 $\sigma<.12,\ a_x<.173,\ b_y<.094$。令 $t=\alpha-\beta$，取外组参考半径

$$
S_j(t)=D+H\cos(k(2\pi j/h-t))=D+(-1)^jH\cos(7t).
$$

在 $M_r$ 中先对 $i$ 求均值，所得向量的范数至多 $M_r$。去掉 $y_j$ 的代价至多 $Hkb_y$。再按 $x_i$ 展开余弦，因 $\sum x_i=0$，均值的一阶项消失。每个余项至多 $k^2x_i^2/2$，故

$$
\|s-S(t)\|_2\le M_r+Hk(b_y+\sqrt h\,a_x^2/2)<M_r+.022.
$$

取两组正多边形的参考方向为各点局部实轴，先比较 $X$ 与局部坐标为 $(A,S(t),0)$ 的模板。由 $2(1-\cos u)\le u^2$，距离平方至多

$$
p^2+L_r^2+A\max_i r_i\,a_x^2+(M_r+.022)^2+(D+H)\max_j s_j\,b_y^2.
$$

由半径带，两个角项的系数分别小于 $1.03^2w_I$、$1.03^2w_O$。由三角不等式，总距离小于 $1.03\sigma+.022$。

**改变参考角。** 给 $\alpha,\beta$ 分别加上 $\arg\sum_i r_i e^{\mathrm i x_i}$、$\arg\sum_j s_j e^{\mathrm i y_j}$，得到 $\alpha',\beta'$。以这两个新方向为基准，每组局部虚部之和为零。若某组大小为 $n$，参考半径为 $r_0$，半径误差与零均值角误差的二范数至多为 $d,v$，则角改变量的绝对值至多

$$
\frac{dv+r_0v^3/6}{nr_0-\sqrt n\,d-r_0v^2/2}.
$$

分子用 $|\sin u-u|\le |u|^3/6$ 和 Cauchy–Schwarz，分母用 $\cos u\ge1-u^2/2$。对外组，直接从 $M_r$ 的行均值得 $\|s-D\mathbf1\|\le M_r+\sqrt h\,H$。分别代入 $(r_0,d,v)=(A,.12,.173),(D,.12+\sqrt h\,H,.094)$，两分母为正，角改变量分别小于 $.006,.002$。

**利用共同周期。** 外组循环移一位，相对角改变 $\pi/7$，模板中的奇偶标签随之互换。共轭并反向编号可令相对角变号。故经重标号、必要的共轭和整体旋转，可取 $\beta'=0,\ t'=\alpha'-\beta'\in[0,\pi/14]$。用 $t'=2\arctan u$ 参数化，$0\le u\le.113$ 已足够，因为 $2(.113-.113^3/3)>(22/7)/14$。把 $u$ 区间等分为 256 段，令

$$
u_l=.113(2l+1)/512,\quad t_l=2\arctan u_l,\quad 0\le l<256 .
$$

对于所在区间有 $|t'-t_l|\le.113/256<.000442$。

将局部坐标的均值转到正实方向后，到正实模板均值的距离不增。去均值部分与均值正交。$I$ 的模板为常数。$O$ 的模板均值为 $D$，去均值部分的范数至多 $\sqrt h H$，对相位的导数范数至多 $k\sqrt h H$。因此，将旧模板的去均值部分跟随局部坐标转动，再换成 $S(t_l)$，额外距离至多

$$
\sqrt h H\big(.002+k(.006+.002+.000442)\big)<.005 .
$$

将内组模板的方向从 $t'$ 换至 $t_l$，距离再增至多 $\sqrt k A\cdot.000442<.001$。重标号只对模板作相同的置换。

## 6. 参考构型和相位转矩

按 $I,O,C$ 排列，令 $w=(e^{\mathrm i t_l}\omega^{2i},\omega^j,1)$ 表示各点的参考方向。令 $w_I',w_O'$ 为只保留对应组、其余置零的向量。这里用撇号与第 5 节的常数权重区分。取[参考表](references.json)第 $l$ 行除以 $10^{13}$，得 $(a_l,c_l,b_l,y_l)$。构型 $Y_l$ 的局部坐标为

* $I$ 组的七点都取 $a_l$。
* $O$ 组的偶号点取 $c_l+\mathrm i y_l$，奇号点取 $b_l-\mathrm i y_l$。
* 中心点取 0。

[区间程序](phase.py)逐行验证 $Y_l$ 到上述最终模板的距离小于 $.015$。置 $Y=Y_l,\ v=X-Y,\ R=\|v\|$，得

$$
R<1.03\cdot.12+.022+.005+.001+.015<.17 .
$$

令 $\Pi$ 正交投影到 $\mathrm i w_I',\mathrm i w_O'$ 的实张成空间。$Y$ 的两组局部虚部和均为零。$X$ 的外组也满足此式，内组参考方向的偏差小于 $.000442$，故

$$
\langle v,\mathrm i w_O'\rangle=0,\qquad
\|\Pi v\|\le\sqrt7\cdot.82\cdot.000442<.001 .
$$

置 $H(Y)=-\tfrac12\nabla^2 f(Y)$，$A_l=H(Y)+15\Pi$。下列[有限命题](CERTIFICATES.md)均逐项验证。

1. 每条参考边的长度大于 $.51$。$F(Y)=\mathrm i\tau_I w_I'+\mathrm i\tau_O w_O'+e$，$|\tau_I|,|\tau_O|<.01,\ \|e\|<10^{-8}$。
2. $A_l\succeq .6\,\mathrm{Id}$ 且 $A_l\succeq .67T$，$T$ 是以零为起点的第 127 号区间所给的固定矩阵。
3. 若 $u_l\ge.018$，则 $f(Y)-f(Z_*)<-.0004$。否则 $\|Y-Z_*\|<.064$。
4. 所有参考点共用一套非负边权 $W_{ij}$，有 $\sum_{i<j} W_{ij}|v_i-v_j|^4\le21R^2v^\mathsf T T v$。权重的定义见下节。

## 7. 三次项消去和两次四次型估计

令 $G(s)=f(Y+sv),\ \ell=G'(0)=2\langle F(Y),v\rangle$。记 $z=Y_i-Y_j,\ q=v_i-v_j,\ \zeta_{ij}=q/z$。因 $\sqrt2 R<.241<.51$，线段无碰撞，可逐边展开 $2\Re\log(1+s\zeta)$。三倍增量减去终点导数将三次项完全消去，得到

$$
3(G(1)-G(0))-G'(1)=
2\ell-v^\mathsf T H(Y)v+
2\Re\sum_{i<j}\zeta_{ij}^4\int_0^1\frac{s^3}{(1+s\zeta_{ij})^2}\,ds .
$$

余项公式可由展开 $(1+s\zeta)^{-2}$ 后逐项积分核对。对任意本节所用的线段，终点是最大点，故 $|z+q|^2\ge4/21$。利用

$$
\lvert z+sq\rvert^2=(1-s)|z|^2+s|z+q|^2-s(1-s)|q|^2
$$

及反三角不等式，取 $W_{ij}\ge2\int_0^1 s^3/(|z|^2|z+sq|^2)\,ds$。则积分余项的绝对值至多为 $\sum W_{ij}|q|^4$。[两次 990 阶矩阵检验](CERTIFICATES.md)分别用于下述两步。

**第一步，限制相位和距离。** 记 $D_l=v^\mathsf T A_l v$。全空间最大性给出 $G'(1)=0,\ G(1)\ge G(0)$。用上节的第一、二、四条得

$$
\begin{aligned}
0\le 3(f(X)-f(Y))
&\le 2|\ell|+15\|\Pi v\|^2-(1-21R^2/.67)D_l\\
&<.000122-.09D_l .
\end{aligned}
$$

其中 $2|\ell|\le4(.01\sqrt7\cdot.001+10^{-8}R)$，因为外组转矩的贡献为零。若 $u_l\ge.018$，则左端大于 $3\cdot.0004$，矛盾。这排除 215 段。其余 41 段用 $D_l\ge.6R^2$ 得 $R<.048$，从而 $\|X-Z_*\|<.048+.064=.112$。

**第二步，证明等号刚性。** 取使 $X$ 到 $Z_*$ 距离最小的整体旋转，重新记 $v=X-Z_*,\ R=\|v\|<.13$。由旋转参数的一阶条件，$\langle v,\mathrm i Z_*\rangle=0$。以 $Y=Z_*$ 重用三次消去式。此时 $\ell=0$。令 $\Pi_*$ 为到 $\mathrm i Z_*$ 方向的正交投影，$A_*=H(Z_*)+15\Pi_*$。证书给出 $A_*\succeq .1\,\mathrm{Id}$，并对新的边权验证

$$
\sum_{i<j} W^*_{ij}|v_i-v_j|^4\le45R^2v^\mathsf T A_*v .
$$

所以 $0\le3(f(X)-f(Z_*))\le-(1-45R^2)v^\mathsf T A_*v$。因 $45\cdot.13^2<1$，必有 $v=0$。

$Z_*$ 在实轴反射下不变，故先前可能使用的共轭也不会给出第二个旋转轨道。保持点集的平面等距变换固定质心，并保持半径 $a$ 的正七边形。它的全部对称也保持其余两圈，故对称群恰为 $D_7$。这同时证明了最大值公式、中心精确为零和唯一性。

## 8. 复核

在仓库根目录执行以下命令。需要 Python 3.11+ 标准库和支持有符号 `__int128` 的 C++20 编译器，默认 g++，可用 `CXX` 指定。第一条重建所有有限检验，附加 `--record` 可写报告。第二条用不同公式核对多项式与角度换元。两者均不使用搜索结果或已有报告作验收条件。

```sh
python -B -S -O studies/twenty-two-point-global/verify.py
python -B -S -O studies/twenty-two-point-global/audit.py
```

本地重放覆盖 161 个根域和 1,847,629 个细分节点，未决数为零。公式核对通过 615,311 组有理网格值、378,624 组角度网格值。[证书说明](CERTIFICATES.md)给出输入与误差界。
