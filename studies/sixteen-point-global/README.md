# 十六点 Mordell 距离乘积的全局最大值与唯一性

**计算机辅助证明草稿，待独立复核，尚未在 Lean 中形式化。** [有限证书的推导](CERTIFICATES.md) · [复核报告](verification_report.json) · [十五点方法](../fifteen-point-global/README.md)

## 结论与构型

设 $Q(z)=\sum_i |z_i|^2$，$\Delta(z)=\prod_{i<j}|z_i-z_j|^2$。在 $\mathbb C^{16}$ 上限制 $Q=16$。下文给出最大值 $M_{16}=\Delta(z_*)$ 的精确定义，且

$$
90844905139167775997644.90133215304090926961664850437094
<M_{16}<
90844905139167775997644.90133215304090926961664850437095 .
$$

最大构型在旋转和重标号下唯一，有五个内点、十一个外点、九种半径和一条镜轴。将镜轴置于实轴时，轴上两点分列原点两侧。表中坐标为近似值，非零虚部的一行代表两个共轭点。特别地，内外各组半径都有变化。

|组|实部|虚部|
|---|---:|---:|
|内|−0.517938760098|0|
|内|−0.160062108092|±0.492610459844|
|内|0.419048478735|±0.304461212035|
|外|1.132916992953|0|
|外|0.988944282712|±0.632959659553|
|外|0.468897238039|±1.035214197828|
|外|−0.160646461666|±1.157005926265|
|外|−0.754941055701|±0.861904366279|
|外|−1.108729490454|±0.332848414089|

**English overview.** Under the normalization $\sum |z_i|^2=16$, this computer-assisted proof draft identifies a unique maximizing orbit up to rotation and permutation. The maximizer has five inner and eleven outer points, nine distinct radii and a single reflection axis. Its two axial points lie on opposite sides of the origin. The competing stationary orbit has a positive second variation. Its log product is lower by about $2.905\times10^{-12}$. Four global pair inequalities localize every maximizer near a comparison curve. Cubic cancellation controls displacement from the curve, and a torque bound selects its endpoint. The draft awaits independent review and has no Lean formalization. The table lists rounded coordinates. The first row of [roots.json](roots.json) defines the exact solution via a contraction box.

**复核 / Reproduction.** 从仓库根目录运行以下命令。需要 Python 3.11+ 标准库与支持 `__int128` 的 C++20 编译器，默认 `g++`，可用 `CXX` 指定。第一条重新生成全部有限检查，附加 `--record` 可重写报告。第二条独立重建点对标量公式作交叉检查。两条命令均无需读取报告、拟合程序或浮点优化结果中的成功标记。文中用于证明的有限小数均取精确有理值。

```sh
python -B -S -O studies/sixteen-point-global/verify.py
python -B -S -O studies/sixteen-point-global/audit.py
```

## 1. 搜索和两条近简并分支

置 $\lambda=15/2$，令

$$
f(z)=\log\Delta(z)-\lambda Q(z),\qquad
F_i(z)=\sum_{j\ne i}\frac1{\overline{z_i-z_j}}-\lambda z_i,\qquad \nabla f=2F.
$$

内积取复向量的实欧氏内积。质量球面紧，最大值为正，故最大点无碰撞。对 $Q(z)=16$ 和 $s>0$ 有 $f(sz)-f(z)=120(2\log s-s^2+1)\le0$。任一最大点 $X$ 也是全空间的 $f$ 最大点，满足 $F(X)=0$。反之，合力求和及力与位置内积求和表明，任一无碰撞驻点满足 $\sum_i z_i=0$ 和 $Q=16$。

[浮点搜索](search.py)用种子 421786，三种初值分别为高斯点、两个受扰正多边形和均匀圆盘点，各 600 次。用 NumPy 2.3.5 和 SciPy 1.18.1 作 BFGS，按 $120+f$ 保留八位小数，内点取半径小于 $.8$ 的点。

|内点数|外点数|分组值|次数|
|---:|---:|---:|---:|
|5|11|52.86344067|1392|
|6|10|52.71812167|272|
|4|12|52.68461185|136|

第一行的精度会合并不同相位。为此[分别以轴上两点异侧、同侧为初值](curve.py)，解投影平衡方程，再[放开相对相位作高精度 Newton 迭代](roots.py)。以下证明从精确盒证书和任意最大点出发，无需假设搜索找全驻点。

[roots.json](roots.json) 的两行依次对应异侧与同侧驻点。各行外组在前，固定原第 0 点的虚部为零，实部为正。其余 31 个实坐标按实虚交替排列，取 `center_numerators` 除以 $2^{256}$ 为中心 $c$，半宽 $h=2^{-240}$。[验证器](verify.py)调用[区间程序](../validated-maxima/verify_all.py)，对删去该虚分量的力 $F_r$ 和给定的矩阵 $C$（整数分子除以 $2^{192}$）检查

$$
\|CF_r(c)\|_\infty<h/4,\qquad \sup_{\|x-c\|_\infty\le h}\|I-CDF_r(x)\|_\infty<1/4 .
$$

盒内无碰撞，第二式保证 $C$ 可逆，$x\mapsto x-CF_r(x)$ 在盒内自映且压缩。旋转恒等式 $\langle F,\mathrm i z\rangle=0$ 补回缺失方程。记两盒内的唯一根分别为 $z_*,z_-$。第一行在半宽 $2^{-80}$ 的盒内也通过压缩及负曲率验证。第二行有向量 $v$ 使 $v^\mathsf T DF_r v>0$，故可沿此方向增加 $f$，再归一化质量仍可增加目标。对小盒直接求乘积，利用 $1-1/x\le\log x\le x-1$ 得

$$
2.90499\cdot10^{-12}<\log\frac{\Delta(z_*)}{\Delta(z_-)}<2.90500\cdot10^{-12}.
$$

设 $B=52.863440666223$。用 $\exp B$ 的前 161 项和加上第 161 次项的 $1/(1-B/162)$ 倍作上界，得到 $\log\Delta(X)\ge\log\Delta(z_*)>B$。

## 2. 多尺度张量表示和 Ward 修正

先取 $X$ 的任意 $m$ 点，以其质心为中心同时乘复数 $t$，记所选点到该质心的平方距离和为 $q$。Vandermonde 乘积变为 $t^{\binom m2}P(t)$。当 $|t|=1$ 时质量不变，故 $|P|$ 在单位圆上以 $t=1$ 为最大点。最大模原理给出从左沿实轴的 $(\log|P|)'(1)\ge0$。质量增量为 $(|t|^2-1)q$，用 $f$ 驻定性得 $\lambda q\ge\binom m2$。取两点或删去一点可得

$$
|X_i-X_j|^2\ge4/15,\qquad 16-\tfrac{16}{15}|X_i|^2\ge14,\qquad |X_i|^2\le30/16<1.37^2 .
$$

在完全图每条边上给两端放一个独立的二元共享指标，即张量 $e_0\otimes e_0+e_1\otimes e_1$，按顶点合并各因子。圆盘内外的二分将张量展平，若盘内有 $k$ 点，矩阵秩是 $2^{k(16-k)}$，因为每条跨边贡献秩 2，同侧边贡献秩 1。这里采用[算术张量几何的共享指标模型](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L296)。

对半径 $R$ 的盘，将秩的二进对数按圆心积分再除以 $2\pi R^2$。每条平方距离为 $d$ 的边贡献 $1-q_0(\sqrt d/R)$，其中 $q_0(s)$ 为相距 $s$ 的两单位盘交面积除以 $\pi$。截断积分后换元，用 $q_0(0)=1$、紧支撑和原点附近的 Lipschitz 性可得第一式。单位盘指示函数的卷积积分给出 $2\int_0^\infty s q_0(s)\,ds=1$，故又有第二式。

$$
\log d=2\int_0^\infty[q_0(1/R)-q_0(\sqrt d/R)]\,\frac{dR}R,\qquad
\frac1d=2\int_0^\infty q_0(\sqrt d/R)\,\frac{dR}{R^3}.
$$

一条边上记 $r=|X_i|,s=|X_j|,t=\Re(X_i\bar X_j)$。对径向函数 $A$ 令 $\omega=A(r)(r^2-t)+A(s)(s^2-t)$。将 $\langle F_i,X_i\rangle=0$ 乘 $A(r)$ 后求和，得到

$$
\sum_{i<j}\left[\frac{\omega}{d}-\frac{A(r)r^2+A(s)s^2}{2}\right]=0 .
$$

因而在对数积分中将第二个重合核乘以 $1+\omega/R^2$，再逐边补回半和，总目标保持不变。权重可以带符号。此表示给出下面点对上界中的径向 Ward 项，也可以直接从力方程得到同一项。[删项检验](ward_test.py)给出保持其余系数固定时四个上界都会失败的同一个点对。

## 3. 从任意最大点推出五内十一外与角标号

以 $r<.8$ 为内组 $I$，其余为外组 $O$，记 $m=|I|$。令 $c$ 为两点辐角差的余弦，$T_k(c)$ 为 $k$ 倍角余弦。若有零点，给它任取辐角。组内求和取无序边，跨组边的外端半径记为 $s$。定义

$$
\begin{aligned}
L^2&=\sum_I(r-.518)^2,&M^2&=\tfrac15\sum_{IO}(s-1.154-.021T_5(c))^2,\\
U&=\sum_{II}(1-T_5(c)),&Y&=.0015\sum_{OO}(1-T_{11}(c)),\\
C_5&=\tfrac15\sum_{IO}T_5(c).
\end{aligned}
$$

[四组点对证书](CERTIFICATES.md)分别给出 $\log\Delta(X)+\kappa E<B+\eta$。

|核|条件|$\eta$|$\kappa$|$E$|
|---|---|---:|---:|---|
|`ex`|$m\ne5$|$-.005$|0|0|
|`rad`|$m=5$|$.0022$|$.095$|$L^2+M^2+.0008U+.1Y$|
|`angle`|$m=5$，半径带缩小后|$.00064$|$.12$|$.006U+Y$|
|`mix`|同上|$.00070$|$.14$|$L^2+M^2+.005U+Y+.0024C_5+.000198$|

第一行和 $\log\Delta(X)>B$ 迫使 $m=5$。第二行给 $L^2+M^2<.0022/.095<.153^2$。对每个外点的五条跨组边取平均，得 $|s-1.154|\le M+.021$。因此内、外半径分别落在 $[.36,.68]$ 与 $[.97,1.34]$，后两行适用。

对 $k=5,11$ 点组，设 $m_k$ 为 $e^{\mathrm i k\theta_j}$ 的均值的模。由 $\sum_{i<j}(1-T_k)=k^2(1-m_k^2)/2$ 和 $.006U+Y<.00064/.12$ 得 $m_5>.963,\ m_{11}>.968$。令 $\xi_j$ 为相对该均值的主幅角，$\delta_5=.18,\ \delta_{11}=.11$。则

$$
\sum_j(1-\cos \xi_j)=k(1-m_k)<(k\delta_k/2)^2-(k\delta_k/2)^4/12<1.
$$

故 $|\xi_j|<\pi/2$，任意两项的和至少为 $2(1-\cos((\xi_j-\xi_l)/2))$。用 $1-\cos v\ge v^2/2-v^4/24$ 及单调性得 $|\xi_j-\xi_l|/k<\delta_k$。将均值方向取 $k$ 次方根有 $k$ 种选择。若两点对应相同方向，在半径带 $[l,h]$ 中平方距离至多 $(h-l)^2+h^2\delta_k^2<4/15$，与间距界矛盾。故每个方向恰有一个点。将平均角误差吸收至公共相位，可重标号使

$$
\theta_i=\alpha+2\pi i/5+x_i,\qquad \phi_j=\beta+2\pi j/11+y_j,\qquad \sum x_i=\sum y_j=0 .
$$

两组下标分别从零开始，$a=\|x\|_2,\ b=\|y\|_2$。由误差的直径界、上述余弦下界及 $\sum_{i<l}(x_i-x_l)^2=5a^2$ 和对应外组公式，

$$
.005U\ge.29a^2,\qquad Y\ge.875b^2,\qquad b<.079 .
$$

置 $D_j=\beta+2\pi j/11-\alpha$，$S_{ij}=\sin(5(D_j-x_i))$，$h^2=\tfrac15\sum_i\|y-.006 S_{i\cdot}\|_2^2$。由于 11 不整除 5 或 10，每行 $\sum_j\cos(5(D_j-x_i))=0$ 且 $\sum_j S_{ij}^2=11/2$。将跨组余弦按 $y_j$ 展开，二次余项的绝对值至多 $25y_j^2/2$，故

$$
.0024 C_5\ge-\tfrac{.012}{5}\sum_{ij}S_{ij}y_j-.030b^2,\qquad
h^2=b^2-\tfrac{.012}{5}\sum_{ij}S_{ij}y_j+.000198 .
$$

代入 `mix` 得

$$
\sigma^2=L^2+.29a^2+M^2+h^2<.005+.155b^2<.078^2,\qquad a<.145 .
$$

## 4. 选取相对角和切片

记 $R_j=1.154+.021\cos(5D_j)$，$\delta_j=.006\sin(5D_j)$。对 $M$ 的五行取平均后，误差向量范数至多 $M$。先移除余弦中的 $y_j$，再关于 $x_i$ 展开，因 $\sum x_i=0$ 一次项消失。对 $h$ 同理，正弦向量的二阶导数范数为 $25\sqrt{11/2}$。得到

$$
\begin{aligned}
\|s-R\|_2&\le M+.105b+.0525\sqrt{11}\,a^2<M+.0121,\\
\|y-\delta\|_2&\le h+.015\sqrt{11/2}\,a^2<h+.00075 .
\end{aligned}
$$

沿各正多边形方向取局部坐标。内组到常数 $.518$ 的距离平方至多 $L^2+.518\cdot.68a^2$，外组到 $R_j e^{\mathrm i\delta_j}$ 的距离平方至多 $\|s-R\|_2^2+1.34\cdot1.175\|y-\delta\|_2^2$。用三角不等式合并，总距离小于 $1.255(\sigma+.00075)+.0121<.112$。将外组参考值换为

$$
P(D)=1.154+.021\cos(5D)+.006924\,\mathrm i\sin(5D)
$$

多出的距离至多 $\sqrt{11}(.021\cdot.006+1.175\cdot.006^2/2)<.00075$，由 $|e^{\mathrm i v}-1-\mathrm i v|\le v^2/2$ 即得。

分别给 $\alpha,\beta$ 加上 $\arg\sum_i r_i e^{\mathrm i x_i}$ 和 $\arg\sum_j s_j e^{\mathrm i y_j}$，得到 $\alpha',\beta'$，令组内局部虚部之和为零。若组大小为 $k$，参考半径为 $r_0$，半径误差和零均值角误差的二范数至多 $d,e$，则角改变量的绝对值至多

$$
\frac{de+r_0e^3/6}{kr_0-\sqrt k\,d-r_0e^2/2}.
$$

分子来自 $|\sin v-v|\le |v|^3/6$ 和 Cauchy–Schwarz，分母来自 $\cos v\ge 1-v^2/2$。代入 $(r_0,d,e)=(.518,.078,.145)$ 和 $(1.154,.078+.021\sqrt{11},.079)$，分母均为正，改变量分别小于 $.008,.002$。

局部均值旋到正实方向后，到实正常数的均值误差不增。去均值部分与均值正交，内组去均值范数不变。外组 $P-1.154$ 的向量范数小于 $.055$，对相位的导数范数小于 $5\cdot.055$，故转动旧参考值并换成新相位，额外距离小于 $.055(.002+5\cdot.010)<.0029$。

因 $\gcd(5,11)=1$，两组循环重标号使相对角可变动任意 $2\pi/55$ 的整数倍。内组平移 $2\pi/5$ 的整数倍保持 $P$ 不变，外组重排只置换模板。由 $P(-D)=\overline{P(D)}$，复共轭配合反向编号使相对角变号。再整体旋转可令 $\beta'=0,\ t=\alpha'-\beta'-\pi\in[0,\pi/55]$。用 $t=2\arctan(.029u),\ 0\le u\le1$ 覆盖该区间，因为 $2(.029-.029^3/3)>(22/7)/55$。有 $.057<t'\le.058$。

将内组 $-e^{\mathrm i(t+2\pi i/5)}$ 和外组 $e^{2\pi\mathrm i j/11}$ 拼成方向向量 $w$，定义

$$
\mathcal S_u=\{z:\ \sum_{i\in G}\Im(\bar w_i z_i)=0,\quad G=I,O\}.
$$

这样已为任意最大点找到一个参数 $u$，使 $X\in\mathcal S_u$ 且局部坐标 $\bar w_i X_i$ 到内组常数 $.518$ 和外组 $P(2\pi j/11-\pi-t)$ 拼成的模板的总距离小于 $.112+.00075+.0029$。

## 5. 横向三次消去

[曲线证书](CERTIFICATES.md)给出 $Z_i(u)=w_i(u)q_i(u)$。局部坐标 $q_i$ 和两个实转矩 $\tau_I,\tau_O$ 是次数至多 100 的多项式。令 $\Pi_u$ 为到 $\mathcal S_u^\perp$ 的正交投影，$A_u=-\nabla^2 f(Z)/2+15\Pi_u$。下列结论对整个 $[0,1]$ 成立。

* $Z\in\mathcal S_u$，$q$ 与第 4 节模板的距离小于 $.004$，边长均大于 $.60$，$2.5<\sum_I\Re q_i<2.7$，$\|Z'\|_2<3$。
* 令 $\epsilon=10^{-60}$，$g(i)$ 为所属组，$\sum_i|F_i(Z)-\mathrm i\tau_{g(i)}w_i|<\epsilon$。
* 在 $[0,.6]$ 上 $\tau_I(u)\le-2\cdot10^{-11}u$，在 $[.6,1]$ 上 $\tau_I(u)\le10^{-12}$。
* 对所有 $v\in\mathbb C^{16}\simeq\mathbb R^{32}$，

$$
A_u\succeq I_{32}/4,\qquad
\sum_{i<j}\left|\frac{v_i-v_j}{Z_i-Z_j}\right|^4\le44\|v\|_2^2\, v^\mathsf T A_u v .
$$

取第 4 节的 $u$，令 $v=X-Z,\ R=\|v\|_2$，则 $v\in\mathcal S_u$ 且 $R<.112+.00075+.0029+.004<.125$。定义 $G(s)=f(Z+sv),\ \ell=G'(0),\ D=v^\mathsf T A_u v$ 和 $\zeta_{ij}=(v_i-v_j)/(Z_i-Z_j)$。转矩对应法向力，故 $|\ell|\le2\epsilon R$。由 $|\zeta_{ij}|\le\sqrt2 R/.60<.295$ 以及 $\Pi_u v=0$，在 $[0,1]$ 上有可逐项求导的展开

$$
G(s)=G(0)+s\ell-s^2D+
2\Re\sum_{i<j}\sum_{k\ge3}\frac{(-1)^{k+1}}{k}s^k\zeta_{ij}^k.
$$

全空间最大性给 $G(1)\ge G(0)$，驻定性给 $G'(1)=0$。组合 $3(G(1)-G(0))-G'(1)$ 恰好消去三次项，四次和五次项的系数绝对值为 $.5,.8$。取 $x=.295$，从六次起用几何级数控制，得

$$
\begin{aligned}
0\le3(G(1)-G(0))
&\le2\ell-D+\left(.5+.8x+\frac{2x^2}{1-x}\right)\sum_{i<j}|\zeta_{ij}|^4\\
&\le4\epsilon R-.30D .
\end{aligned}
$$

由 $D\ge R^2/4$ 得 $R<10^{-58}$ 及 $0\le f(X)-f(Z)<2\cdot10^{-118}$。

## 6. 转矩选出端点，三次上界封闭等号

置 $J(u)=f(Z(u))$。组内 $\sum\Im q'_i=0$，内组 $w'_i=\mathrm i t'w_i$，外组 $w'_i=0$，故

$$
|J'(u)-2t'(u)\tau_I(u)\sum_I\Re q_i(u)|<6\epsilon .
$$

在 $[0,.6]$ 积分得 $J(u)-J(0)\le-2.8\cdot10^{-12}u^2+6\epsilon u$。后段导数小于 $3.2\cdot10^{-13}$，故整个后段 $J(u)<J(0)-8\cdot10^{-13}$。又 $f(X)\ge J(0)$，第 5 节给 $J(0)-J(u)<2\cdot10^{-118}$。前段若 $u\ge10^{-47}$，则 $u(2.8\cdot10^{-12}u-6\epsilon)>2\cdot10^{-118}$，仍有矛盾。因此 $u<10^{-47}$。

将 $z_*$ 按原编号 $(11,12,13,14,15,0,1,\ldots,10)$ 重排，以下采用新编号，从 0 起。小盒比较给 $\|Z(0)-z_*\|_2<10^{-60}$，故

$$
\|X-z_*\|_2<10^{-58}+3\cdot10^{-47}+10^{-60}<10^{-46}.
$$

第 5 号点为原第 0 号点，$(z_*)_5>1$ 为正实数。再转动 $X$ 使对应点正实，旋转因子与 1 的距离小于 $2\cdot10^{-46}$，可用 $|z/|z|-1|\le 2|z-c|/c$（$c>0$）验证。因 $\|X\|_2=4$，转动后 $R_*=\|X-z_*\|_2<9\cdot10^{-46}<3\cdot10^{-12}$。

在固定第 5 号点虚部的切片上，端点证书给 $-\nabla^2 f(z_*)/2\succeq\mu I$，$\mu=1.5\cdot10^{-9}$，边长大于 $\rho=.60$。令

$$
P_3(x)=(x-1)-(x-1)^2/2+(x-1)^3/3.
$$

对 $x>0$ 有 $0\le P_3(x)-\log x=\int_1^x(s-1)^3\,ds/s\le |x-1|^4/(4\min(1,x))$。令 $v=X-z_*$，每条边取 $w=(v_i-v_j)/((z_*)_i-(z_*)_j)$ 和 $t=|w|\le\sqrt2 R_*/\rho<1/8$。结合 $2\Re\log(1+w)$ 展开到二次后的尾项，

$$
P_3(|1+w|^2)\le 2\Re w-\Re(w^2)+
\left(\frac{2}{3(1-t)}+\frac{t(2+t)^4}{4(1-t)^2}\right)t^3
\le2\Re w-\Re(w^2)+2t^3 .
$$

逐边求和并减去 $\lambda(Q(X)-Q(z_*))$。一次项由驻性消失，二次项至多 $-\mu R_*^2$。用 $\sum_{i<j}|v_i-v_j|^2\le16 R_*^2$ 得

$$
f(X)-f(z_*)\le-\mu R_*^2+\frac{2\sqrt2\cdot16}{\rho^3}R_*^3
\le-\tfrac12\mu R_*^2 ,
$$

其中 $3\cdot10^{-12}<\min(\rho/12,\mu\rho^3/96)$。最大性迫使 $X=z_*$。

## 7. 对称性与唯一性

小盒中心的整数坐标在复共轭及置换 $(1\,4)(2\,3)(6\,15)(7\,14)(8\,13)(9\,12)(10\,11)$ 下不变。该操作保持盒与切片，根的唯一性保证 $z_*$ 同样不变。小盒比较严格分开了以下按半径递增的九类，

$$
\{0\},\{1,4\},\{2,3\},\{5\},\{7,14\},\{9,12\},\{10,11\},\{8,13\},\{6,15\}.
$$

最内点唯一且非零，故没有非平凡旋转对称。质心是原点，两条不同镜轴将给出非平凡旋转，故镜轴唯一。第 4 节曾使用的复共轭可以用重标号撤销。最大点存在，第 6 节把每个最大点化到同一根，遂得所述最大值和唯一性。
