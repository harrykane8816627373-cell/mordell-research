# 二十点 Mordell 距离乘积的全局最大值与唯一性

**计算机辅助证明稿，待独立复核，尚未在 Lean 中形式化。** [证书与误差界](CERTIFICATES.md) · [重放报告](verification_report.json) · [中英文图册](../../docs/index.html#n20) · [坐标说明](../../docs/CONFIGURATIONS.md)

## 结论

令 $Q(z)=\sum_{i=0}^{19}|z_i|^2$，$\Delta(z)=\prod_{i<j}|z_i-z_j|^2$。在 $z\in\mathbb C^{20}$、$Q(z)=20$ 下，最大值 $M_{20}=\Delta(z_*)$，其中 $z_*$ 是[第一行根盒](roots.json)指定的唯一驻点。取

$$
L=1186728754179649718613388273950662.873159345467702040752740817363312 .
$$

则 $L<M_{20}<L+10^{-33}$。全部等号由整体旋转和重标号得到。这个点集有一个近心点、六个中间点和十三个外点，共十一种半径。唯一镜轴通过近心点和一个外点。把该外点放在正实轴，近似坐标如下。非零虚部行各表示一对共轭点。

|组|实部|虚部|
|---|---:|---:|
|近心|−0.000865084350|0|
|中间|0.528673430376|±0.303826785369|
|中间|0.002376142810|±0.608934344860|
|中间|−0.526175735058|±0.305126149998|
|外|1.141634327398|0|
|外|1.059213234757|±0.554860130306|
|外|0.646712615422|±0.944006709071|
|外|0.146594584500|±1.181334900749|
|外|−0.414790274281|±1.075409994451|
|外|−0.879457154229|±0.786429724847|
|外|−1.133531465822|±0.272325259564|

**English overview.** With total squared norm 20, the squared distance product has a unique maximizer up to rotation and permutation. Only two points lie on its reflection axis. The innermost point is about 0.00086508 from the origin. A local maximum with seven middle points occurs more often in the numerical search. A saddle with six middle points differs from the winner by only about $4.71\times10^{-11}$ in log product. The proof singles out the eighth smallest radius, establishes separate bounds on both populations and uses ordered angular variances to label the cyclic steps. Two projected equilibrium curves, cubic cancellation and phase torque estimates then isolate the first root. This computer-assisted draft awaits independent review and has not been formalized in Lean.

## 1. 搜索、驻点和严格下界

取 $f=\log\Delta-\tfrac{19}{2}Q$，实欧氏梯度为 $2F$，其中

$$
F_i(z)=\sum_{j\ne i}\frac1{\overline{z_i-z_j}}-\tfrac{19}{2}z_i .
$$

质量球面紧，最大值为正，故最大点无碰撞。在此球面上对 $s>0$ 有 $f(sz)-f(z)=190(2\log s-s^2+1)\le0$。任意最大点 $X$ 也是全空间的 $f$ 最大点，满足 $F(X)=0$。求和及与位置作实内积求和分别给出无碰撞驻点的 $\sum_i z_i=0,\ Q=20$。

[自由搜索](search.py)使用种子 202661，分别从高斯点、受扰的两组正多边形和圆盘点各取 800 组初值，放开全部 40 个实坐标做 BFGS。按 $190+f$ 的八位小数和半径小于 $.8$ 的点数分组，得到下表。

|浮点目标|半径小于 $.8$ 的点数|次数|
|---:|---:|---:|
|76.15650864|7|957|
|76.15646673|8|1443|

对 $k=6,7$，令 $h=19-k$。分别在中间 $k$ 点和外围 $h$ 点的参考正多边形上固定平均切向位移，近心点保留两个自由坐标。[投影平衡](curve.py)给出初值，再[高精度求根](roots.py)。按 $(k,\text{中间组基准角}-\text{外组基准角})=(6,\pi/6),(6,0),(7,0)$ 的顺序称三根为 $z_*,z_-,z_7$。这些参数只定义搜索初值。全局证明不假设点组、对称性或搜索完备性。

[根盒](roots.json)按外组、中间组、近心点排列。固定第 0 点虚部为零、实部为正。其余坐标实虚交替。记 $c$ 为中心整数除以 $2^{256}$，$C$ 为近似逆矩阵整数除以 $2^{192}$，$F_r$ 为删去固定分量的力。[验证器](verify.py)调用[整数区间程序](../validated-maxima/verify_all.py)，检查三个半宽 $d_0=2^{-240}$ 的立方体均无碰撞，且

$$
\|CF_r(c)\|_\infty<d_0/4,\qquad
\sup_{\|x-c\|_\infty\le d_0}\|I-CDF_r(x)\|_\infty<1/4 .
$$

故 $C$ 可逆，$x-CF_r(x)$ 在各盒中自映并压缩。由 $\langle F,\mathrm iz\rangle=0$ 补回缺失分量。第一、三行经合同变换检验负曲率，第二行有 $v^\mathsf T DF_r v>0$ 的证书。第一行在半宽 $2^{-80}$ 的大盒上也通过压缩和曲率检验。第二行沿正曲率方向提高 $f$ 后再缩放至指定质量可提高 $\Delta$。沿径向 $f$ 下降，故它是鞍点。

在小盒直接求乘积区间得到开头的夹逼。由 $1-1/x\le\log x\le x-1$ 得

$$
\begin{aligned}
4.71131\cdot10^{-11}&<\log(\Delta(z_*)/\Delta(z_-))<4.71132\cdot10^{-11},\\
4.1914\cdot10^{-5}&<\log(\Delta(z_*)/\Delta(z_7))<4.1917\cdot10^{-5}.
\end{aligned}
$$

取 $B=76.156508644568$，以 $\exp B$ 到 160 次的和加第 161 项除以 $1-B/162$ 为上界，验证 $\log\Delta(X)\ge\log\Delta(z_*)>B$。

## 2. 先验界、张量与 Ward 项

选任意 $m$ 点，相对所选质心乘复数 $t$，记原来相对质心的平方距离和为 $q$。Vandermonde 乘积变为 $t^{\binom m2}P(t)$。在 $|t|=1$ 上，质量不变，故 $|P|$ 在 1 处取得圆周最大值。由最大模原理沿实轴从左求导得 $(\log|P|)'(1)\ge0$。质量增量是 $(|t|^2-1)q$，由 $f$ 驻定得 $(19/2)q\ge\binom m2$。取两点或删去一点分别得

$$
d_{ij}=|X_i-X_j|^2\ge4/19,\qquad
20-\tfrac{20}{19}|X_i|^2\ge18,\qquad |X_i|^2\le1.9<1.38^2 .
$$

沿用[十七点的共享指标表示](../seventeen-point-global/README.md)。完全图的每条边给两端各放一个指标，取张量 $e_0\otimes e_0+e_1\otimes e_1$，对边独立作张量积，按顶点合并。把圆盘内的 $k$ 个顶点与盘外顶点分开，展平秩为 $2^{k(20-k)}$，跨边各贡献秩 2，同侧边贡献秩 1。对半径 $R$ 的盘，将秩的二进对数按圆心积分再除以 $2\pi R^2$。每边贡献 $1-q_0(\sqrt d/R)$，$q_0(s)$ 是中心距 $s$ 的两单位盘重合面积除以 $\pi$。

截断尺度积分再换元，用 $q_0(0)=1$、原点附近的 Lipschitz 性和紧支撑，得到第一式。单位盘指示函数卷积的积分给 $2\int_0^\infty s q_0(s)\,ds=1$，得到第二式。

$$
\log d=2\int_0^\infty[q_0(1/R)-q_0(\sqrt d/R)]\,\frac{dR}{R},
\qquad
\frac1d=2\int_0^\infty q_0(\sqrt d/R)\,\frac{dR}{R^3}.
$$

令 $r,s$ 为端点半径，$t=\Re(X_i\overline{X_j})$。允许分段径向权 $A$，记 $\omega=A(r)(r^2-t)+A(s)(s^2-t)$。将 $\langle F_i,X_i\rangle=0$ 乘 $A(r)$ 后求和，有

$$
\sum_{i<j}\left[\frac{\omega}{d}-\frac{A(r)r^2+A(s)s^2}{2}\right]=0 .
$$

所以在第一式中把第二个重合核乘 $1+\omega/R^2$，再逐边补回半和，总目标不变。解出原始对数后便得到[点对上界](CERTIFICATES.md)中的 Ward 修正。张量表示解释两个核的来源。实际计算直接使用力恒等式，另用谐波正定性、整数点数和角度约束。

## 3. 第八小半径与两个分支

[有限证书](CERTIFICATES.md)逐边证明 $\log\Delta(X)+\kappa E<B+\eta$。记 $m$ 为半径小于 $.82$ 的点数，$p$ 为最小半径，$\rho_8$ 为从小到大数第八个半径。因 $2\cdot.229<\sqrt{4/19}$，至多一个点的半径小于 $.229$。下表均取 $\kappa=0$。

|证书|条件|$\eta$|
|---|---|---:|
|cnt|$m\notin\{6,7,8\}$|−.006|
|six|$m=6$|−.015|
|hole6|$m=7,\ p\ge.229$|−.012|
|hole7|$m=8,\ p\ge.229$|−.04|
|off6|$m=7,\ .14\le p<.229$|−.0003|
|off7|$m=8,\ .14\le p<.229$|−.002|
|cross|$m=7,8,\ p<.14,\ \rho_8\in[.78,.955]$|−.001|

前六行和严格下界强制 $m=7,8$ 且 $p<.14$。记唯一近心点为 $C$。其余半径大于 $.458-.14=.318$。最后一行单独标记第八小的点，从而两个分支都剩下六个半径在 $[.318,.82]$ 的点、十二个半径在 $[.82,1.38]$ 的点和 $C$。带端点可以重叠，标签由排序确定。于是 $\rho_8$ 不在所列闭区间。令 $I$ 为其余半径小于 $.82$ 的点，$O$ 为外组，$k=m-1,\ h=19-k$。若 $k=6$，全部外点半径大于 $.955$。若 $k=7$，全部中间点半径小于 $.78$。

记中间、外组半径为 $r_i,s_j$。令 $T_l(c)=\cos(l\theta)$，$c$ 为边两端辐角差 $\theta$ 的余弦，零点辐角任取。定义

$$
\begin{aligned}
L_r^2&=\sum_I(r_i-A)^2,\qquad
M_r^2=k^{-1}\sum_{IO}(s_j-D-H T_k(c))^2,\\
D_0&=p^2+L_r^2+M_r^2,\qquad
E_r=D_0+.0008\sum_{II}(1-T_k(c))+.00015\sum_{OO}(1-T_h(c)).
\end{aligned}
$$

同组取无序边。两分支常数如下，末三列用于第 5 节。

|$k$|$h$|$A$|$D$|$H$|$e$|$w_I$|$w_O$|
|---:|---:|---:|---:|---:|---:|---:|---:|
|6|13|.609|1.1687|.0275|.0056|.46|1.575|
|7|12|.6498|1.1915|.0127|.0059|.51|1.68|

由于 $D_0\le E_r<\eta/\kappa$，逐点有 $|r_i-A|\le L_r$，对每个外点的 $k$ 项取平均得 $|s_j-D|\le M_r+H$。每行结合以前的范围得到右列闭带，次序为 $I,O,C$。

|证书|$k$|$\eta$|$\kappa$|$\sqrt{D_0}$ 上界|收窄后的闭带|
|---|---:|---:|---:|---:|---|
|thin6|6|.016|.4|.2|$[.395,.82],[.955,1.38],[0,.14]$|
|tight6|6|.0072|.45|.127|$[.48,.74],[1,1.34],[0,.13]$|
|r7|7|.0255|.4|.253|$[.395,.82],[.92,1.38],[0,.14]$|
|tight7|7|.021|.43|.222|$[.425,.78],[.955,1.38],[0,.14]$|

## 4. 用排序方差给两组标号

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
\sum x_i=\sum y_j=0,\qquad a=\|x\|_2,\quad b=\|y\|_2.
$$

以下四行以 $E_n$ 为代价。对六点分支用 tight6 后的带，七点分支用 r7 后的带。最后一列由两坐标差至多为向量二范数的 $\sqrt2$ 倍得到。

|证书|$k$|组|$\eta$|$\kappa$|组内角误差直径上界|
|---|---:|---|---:|---:|---:|
|ina6|6|$I$|.010|.28|.32|
|ang6|6|$O$|.009|.5|.219|
|ina7|7|$I$|.0143|.22|.365|
|ang7|7|$O$|.0134|.48|.238|

每个直径均小于 $\pi/n$。记角误差为 $v_j$。对于 $1\le\ell<n/2$，有向边 $j\to j+\ell$ 的角差模 $2\pi$ 在 $(0,\pi)$ 中，故

$$
\delta_{j,\ell}=\arccos c_{j,j+\ell}-2\pi\ell/n=v_{j+\ell}-v_j,\qquad \sum_j\delta_{j,\ell}=0.
$$

若 $n$ 偶，步长 $n/2$ 每边只取一次，$\delta=-|v_{j+n/2}-v_j|$，只用其平方。全组有 $\sum_{\rm edges}\delta^2=n\sum_j v_j^2$。任意径向函数的两端之和在每个短步长上总计为全组函数和的两倍，偶数组的末步长只计一倍。这两类恒等式同时用于下面的点对上界。


## 5. 共同的横向邻域

令 $D_j=\beta+2\pi j/h-\alpha$，$S_{ij}=\sin(k(D_j-x_i))$，定义

$$
b_*^2=k^{-1}\sum_i\|y-e S_{i\cdot}\|_2^2,\qquad
C_k=k^{-1}\sum_{IO}T_k(c),\qquad
E_*=D_0+w_I a^2+w_O b^2+\frac{2w_Oe}{k} C_k+\frac{h w_Oe^2}{2}.
$$

两个固定步长证书 cyc6、cyc7 分别用 tight6、tight7 后的闭带及第 4 节的角域，给出 $\log\Delta(X)+.27E_*<B+\eta$。因 $h$ 不整除 $k$ 或 $2k$，每行 $\sum_j\cos(k(D_j-x_i))=0$ 且 $\sum_j S_{ij}^2=h/2$。跨组余弦是 $\cos(k(D_j-x_i+y_j))$。关于 $y_j$ 展开，一阶项为 $-ky_jS_{ij}$，余项绝对值至多 $k^2 y_j^2/2$。于是

$$
\sigma^2:=D_0+w_I a^2+w_O b_*^2\le E_*+w_Oek b^2<\eta/.27+w_Oek b^2 .
$$

下表先由 ang6、ang7 得 $b$，再由上式得 $\sigma,a$，末两列是下文的误差预算。

|证书|$\eta$|$b$ 上界|$\sigma$ 上界|$a$ 上界|$\epsilon_r$|$\epsilon_y$|
|---|---:|---:|---:|---:|---:|---:|
|cyc6|.0046|.135|.135|.20|.031|.0018|
|cyc7|.0069|.168|.166|.233|.021|.0028|

令 $R_j=D+H\cos(kD_j)$，$\delta_j=e\sin(kD_j)$。对 $M_r,b_*$ 定义中的 $k$ 行分别取平均，所得向量范数至多 $M_r,b_*$。先在径向余弦中去掉 $y_j$，再关于 $x_i$ 展开。由于 $\sum x_i=0$，一阶项消失。按 $j$ 排列的正弦和余弦向量对同一相移的二阶导数范数都是 $k^2\sqrt{h/2}$。因此

$$
\begin{aligned}
\|s-R\|_2&\le M_r+Hkb+\tfrac12 Hk\sqrt{h/2}\,a^2<M_r+\epsilon_r,\\
\|y-\delta\|_2&\le b_*+\tfrac12 ek\sqrt{h/2}\,a^2<b_*+\epsilon_y .
\end{aligned}
$$

以各自参考正多边形的每个方向为局部实轴。由 $2(1-\cos t)\le t^2$，到中间组常数 $A$、外组 $R_j e^{\mathrm i\delta_j}$、近心点 0 拼成的参考向量的距离平方至多

$$
p^2+L_r^2+A(\max r_i)a^2+\|s-R\|_2^2+(\max s_j)(D+H)\|y-\delta\|_2^2 .
$$

第 3 节末的带给 $A\max r_i<1.01^2w_I$，$(D+H)\max s_j<\min(1.01^2w_O,1.3^2)$。故距离小于 $1.01\sigma+\epsilon_r+1.3\epsilon_y$。换成下面的外组模板，额外距离至多 $\sqrt h(He+(D+H)e^2/2)<.001$，用 $|e^{\mathrm it}-1-\mathrm it|\le t^2/2$ 即得。

$$
P(D_j)=D+H\cos(kD_j)+\mathrm i De\sin(kD_j).
$$

**改变参考角。** 将 $\alpha,\beta$ 分别加上 $\arg\sum_i r_i e^{\mathrm i x_i}$、$\arg\sum_j s_j e^{\mathrm i y_j}$ 得 $\alpha',\beta'$，使组内局部虚部之和为零。若组大小为 $n$，参考半径为 $r_0$，半径误差和零均值角误差的二范数至多为 $d,v$，则角改变量的绝对值至多

$$
\frac{dv+r_0v^3/6}{nr_0-\sqrt n\,d-r_0v^2/2}.
$$

分子用 $|\sin t-t|\le |t|^3/6$ 和 Cauchy–Schwarz，分母用 $\cos t\ge1-t^2/2$。分别代入 $(r_0,d,v)=(A,\sigma,a),(D,\sigma+H\sqrt h,b)$，分母均正，改变量小于 $.010,.003$。

转动局部均值至正实方向后，到正实参考均值的距离不增。去均值部分与常数向量正交。中间组的去均值范数不变。外组模板的均值为 $D$，去均值部分范数为 $\sqrt{h(H^2+D^2e^2)/2}<.073$，相位导数范数为前者的 $k$ 倍。把旧模板一并转动，再用新角度改变模板，额外距离小于 $.073(.003+k\cdot.013)<.007$。

**覆盖相位。** 令 $\gamma_6=\pi/6,\ \gamma_7=0$。因 $\gcd(k,h)=1$，两组循环重标号使相对角改变任意 $2\pi/(kh)$ 的整数倍。中间组循环不改模板，外组循环只重排模板。又 $P(-D_j)=\overline{P(D_j)}$，可用共轭及反向编号使相对角变号。由于 $2\gamma_k$ 是上述周期的整数倍，可将 $\alpha'-\beta'$ 取为 $\gamma_k+t$，其中 $0\le t\le\pi/(kh)$。整体旋转使 $\beta'=0$。置 $t=2\arctan(.0203u)$，$0\le u\le1$ 覆盖所需区间，$.040<t'\le.0406$。

按中间组 $e^{\mathrm i(\gamma_k+t+2\pi i/k)}$、外组 $e^{2\pi\mathrm i j/h}$、近心点 1 拼成单位方向向量 $w$，定义实线性切片

$$
\mathcal S_u=\{z:\ \sum_{i\in G}\Im(\bar w_i z_i)=0,\quad G=I,O\}.
$$

至此任意最大点都能化到某一 $\mathcal S_u$。在局部坐标 $\bar w_iX_i$ 下，到模板 $(A,\ P(2\pi j/h-\gamma_k-t),\ 0)$ 的总距离小于 $1.01\sigma+\epsilon_r+1.3\epsilon_y+.001+.007$。

## 6. 消去三次项

[曲线证书](CERTIFICATES.md)对两个分支分别给出 $Z_i(u)=w_i(u)q_i(u)$。局部坐标 $q_i$ 和两个实转矩 $\tau_I,\tau_O$ 是至多 100 次的多项式。记 $\Pi_u$ 为到 $\mathcal S_u^\perp$ 的正交投影，

$$
A_u=-\tfrac12\nabla^2 f(Z)+15\Pi_u,\qquad \epsilon=10^{-53}.
$$

以下界对整个 $[0,1]$ 成立。记 $g(i)$ 为点的组别，$\tau_C=0$。

* $Z\in\mathcal S_u$，$q$ 到第 5 节模板的距离在六点、七点分支分别小于 $.0082,.006$。各边长均大于 $.54$，$3.6<\sum_I\Re q_i<5$，$\|Z'\|_2<3$。
* $\sum_i|F_i(Z)-\mathrm i\tau_{g(i)}w_i|<\epsilon$。六点分支有 $\tau_I(u)\le-3.8\cdot10^{-10}u$ 于 $[0,.6]$，$\tau_I(u)\le10^{-11}$ 于 $[.6,1]$。七点分支始终有 $|\tau_I(u)|\le10^{-7}$。
* 每个分支有固定实对称矩阵 $B_0$ 和非负边权 $W_{ij}$，使 $A_u\succeq I_{40}/4,\ A_u\succeq.89B_0$，且对所有 $v\in\mathbb C^{20}\simeq\mathbb R^{40}$，

$$
\sum_{i<j}W_{ij}|v_i-v_j|^4\le19\,\|v\|_2^2 v^\mathsf T B_0 v .
$$

由第 5 节的距离估计加模板误差，$v=X-Z\in\mathcal S_u$，$R=\|v\|_2<.215$。设 $G(s)=f(Z+sv)$，$\ell=G'(0)$，$D_v=v^\mathsf T A_u v$，$\zeta_{ij}=(v_i-v_j)/(Z_i-Z_j)$。转矩沿切片法向，故 $|\ell|\le2\epsilon R$。因 $\sqrt2 R/.54<1$，在 $[0,1]$ 上可逐项求导，

$$
G(s)=G(0)+s\ell-s^2D_v+2\Re\sum_{i<j}\sum_{l\ge3}
\frac{(-1)^{l+1}}{l}s^l\zeta_{ij}^l .
$$

全空间最大性给 $G(1)\ge G(0)$ 及 $G'(1)=0$。从三倍增量中减去终点导数，三次项完全消失。展开 $(1+s\zeta)^{-2}$ 再积分，得

$$
3(G(1)-G(0))-G'(1)=
2\ell-D_v+2\Re\sum_{i<j}\zeta_{ij}^4\int_0^1\frac{s^3}{(1+s\zeta_{ij})^2}\,ds .
$$

令 $z=Z_i-Z_j,\ w_0=v_i-v_j$。有 $|w_0|^2\le2R^2<.093$，且终点 $|z+w_0|^2\ge4/19$。所以

$$
|z+sw_0|^2=(1-s)|z|^2+s|z+w_0|^2-s(1-s)|w_0|^2
\ge(1-s)|z|^2+4s/19-.093s(1-s).
$$

结合 $|z+sw_0|\ge |z|-.305s$，[边权计算](phase.py)取

$$
W_{ij}\ \ge\ 2\int_0^1\frac{s^3\,ds}{|z|^2\,|z+sw_0|^2}.
$$

四次界由 40 个实变量的 820 个二次单项式上的正定性得到。于是

$$
0\le3(G(1)-G(0))
\le4\epsilon R-D_v+\frac{19}{.89}R^2D_v
\le4\epsilon R-.012D_v.
$$

据 $D_v\ge R^2/4$ 得 $R<2\cdot10^{-50}$，$0\le f(X)-f(Z)<3\cdot10^{-103}$。

## 7. 排除七点分支，锁定六点分支的相位

令 $J(u)=f(Z(u))$。两组各有 $\sum\Im q'_i=0$，中间组 $w'_i=\mathrm i t'w_i$，外组方向不变。故

$$
|J'(u)-2t'(u)\tau_I(u)\sum_I\Re q_i(u)|<6\epsilon .
$$

把根盒中的点按中间、外、近心重新排列。小盒比较给两个分支的 $Z(0)$ 分别距 $z_*,z_7$ 小于 $10^{-60}$，甚至各实虚部误差绝对值之和也小于此界。两根各点模小于 2、边长大于 $.5$，到 $Z(0)$ 的线段上点模小于 3、边长大于 $.49$，故梯度各分量绝对值小于 $2(19/.49+9.5\cdot3)<140$。端点函数值误差小于 $10^{-56}$。

若 $k=7$，则 $|J'|<10^{-7}$。因此 $f(X)\le f(z_7)+10^{-56}+10^{-7}+3\cdot10^{-103}< f(z_*)$，最后一步用第 1 节的严格间隙，与最大性矛盾。

若 $k=6$，在 $[0,.6]$ 积分得 $J(u)-J(0)\le-5.4\cdot10^{-11}u^2+6\epsilon u$。后段导数小于 $5\cdot10^{-12}$，故后段 $J(u)<J(0)-10^{-11}$。另一方面，全空间最大性给 $f(X)\ge J(0)$，故 $J(0)-J(u)<3\cdot10^{-103}$。在前段若 $u\ge10^{-41}$，则 $u(5.4\cdot10^{-11}u-6\epsilon)>3\cdot10^{-103}$，也有矛盾。因此 $u<10^{-41}$。

由速度界 $\|X-z_*\|_2<2\cdot10^{-50}+3\cdot10^{-41}+10^{-60}<10^{-40}$。在 $z_*$ 中原第 0 点是大于 1 的正实数。转动 $X$ 使其对应点正实，转动因子与 1 的距离小于 $2\cdot10^{-40}$，用 $|z/|z|-1|\le2|z-c|/c$（$c>0$）即可。由 $\|X\|_2=\sqrt{20}$，转动后总距离小于 $11\cdot10^{-40}$。再加小盒半宽仍小于 $2^{-80}$。回到原编号，由第 1 节的大盒压缩唯一性得 $X=z_*$。

## 8. 镜像与复核

按根盒编号，第一行整数中心在共轭并将外点 $j$ 置换为 $-j\bmod13$、中间点 $13+i$ 置换为 $13+(5-i)$、固定点 19 后不变。固定切片也不变，根盒唯一性使这种对称性传给真根。只有 0、19 在实轴上，点 19 的实部在 $(-.000866,-.000865)$。半径平方的区间比较把两单点和九对共轭点严格分开。任何保持点集的平面等距变换都固定质心 0 和唯一的非零近心点，只能是恒等或关于此轴的反射。因此第 5 节如用过共轭也不会产生第二个旋转轨道。

在仓库根目录执行以下命令。需要 Python 3.11+ 标准库和支持有符号 `__int128` 的 C++20 编译器，默认 g++，可用 CXX 指定。第一条重建全部有限检验，附加 --record 可写报告。第二条以另一套公式交叉核对多项式和角度换元。两者都不读已有通过标志。

```sh
python -B -S -O studies/twenty-point-global/verify.py
python -B -S -O studies/twenty-point-global/audit.py
```

本地重放覆盖 236 个根域、2,551,058 个细分节点，未决数为零。[证书说明](CERTIFICATES.md)给出输入表、区间算术和误差界。
