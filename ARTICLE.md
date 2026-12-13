# 一个新的素性判定方法：k-bonacci 根幂和的层级伪素数

*——一个 2005 年手稿想法的展开*

**Tim Chay**（timchay@qq.com）

> 说明：本文源于作者 2005 年 9 月 29 日的手写笔记。手稿提出了多项式
> $x^m-x^{m-1}-\cdots-x-1$ 的根幂和恒等式与一类伪素数定义。
> 本文把其中能证明的结论逐条证明，把与已有文献重合的部分明确标注出处，
> 把计算观察与猜想同定理分开。凡引用他人定理处均注明来源；
> 凡本文新证处给出完整证明。

## 摘要

对整数 $m\ge 2$，设
$$f_m(x)=x^m-x^{m-1}-x^{m-2}-\cdots-x-1,$$
$\lambda_1,\dots,\lambda_m$ 为其复根，$V_n^{(m)}=\sum_{i=1}^m\lambda_i^n$。
手稿的核心观察是：$1\le n\le m$ 时 $V_n^{(m)}=2^n-1$（梅森数），
且素数 $p$ 满足 $V_p^{(m)}\equiv1\pmod p$。
由此定义 **$m$ 次伪素数**为满足 $V_q^{(m)}\equiv1\pmod q$ 的合数 $q$，
集合记为 $S_m$。$m=2$ 时这是 Bruckman–Lucas（Dickson）伪素数；
固定 $q$ 而 $m\ge q$ 时条件化为以 2 为底的 Fermat 伪素数条件，
故该层级在 Lucas 伪素数与 Fermat 伪素数之间插值。

本文证明：(i) 约化引理 $V_{rt}\equiv V_t\pmod r$（$r$ 素数），
由此无平方因子 $q$ 的成员资格可逐素因子判定；
(ii) 阈值定理：无平方因子的以 2 为底 Fermat 伪素数 $q$
在 $m\ge q/p_{\min}$ 时必属于 $S_m$（$p_{\min}$ 为最小素因子），
把平凡阈值 $m\ge q$ 大幅提前，且对 $q=341$ 是紧的；
(iii) 素数幂判据 $p^k\in S_m\iff V_{p^{k-1}}\equiv1\pmod{p^k}$，
基于 Euler 迹同余 $\operatorname{tr}A^{p^k}\equiv\operatorname{tr}A^{p^{k-1}}\pmod{p^k}$，
我们给出闭游走轨道计数的初等证明；特别地 $p^2\in S_m$ 是
Wieferich 型条件 $V_p\equiv1\pmod{p^2}$，$m=2$ 时即 Wall–Sun–Sun 素数问题；
(iv) 奇偶性完全分类。
引用 Grantham 关于 Frobenius 伪素数无穷多性的定理，
我们推出每个固定 $m$ 的 $S_m$ 无穷，且任意有限个 $m$ 可同时通过的合数也无穷多；
但对一切 $m$ 同时通过的合数不存在（定理 4.4）：
取素因子 $r\mid q$、$t=q/r$，$m=t-1$ 与 $m=t-2$ 两层已互相矛盾。
由此得到严格的素性判据：$q>1$ 为素数当且仅当
$V_q^{(m)}\equiv1\pmod q$ 对一切 $m\ge2$ 成立；
合数若非 Poulet 数则在大 $m$ 层失败，
若为 Poulet 数则在 $m=t-1$ 或 $m=t-2$ 层失败。
这是一个理论判据而非实用算法（需查层数随 $q$ 增长），
其价值在于把 Dickson 伪素数、层级伪素数与 Fermat 伪素数
统一在同一族同余条件之下。
计算方面，我们枚举了 $m=2,\dots,12$ 时 $10^6$ 以下的全部 $m$ 次伪素数：
$m=2$ 有 86 个，$m\ge3$ 时每层仅 2–13 个，$m=8$ 最少（2 个）。
文献检索未发现 $m\ge3$ 时这一迹条件层级的系统研究；
最接近的已有理论是 Dickson 伪素数、Perrin 伪素数、
Gurak 的高阶递推伪素数与 Grantham 的 Frobenius 伪素数，本文逐一对照。

**关键词**：k-bonacci 多项式；根幂和；伪素数；Dickson 伪素数；
Frobenius 伪素数；Euler 迹同余；Wieferich 素数

---

## 1. 引言与定义

### 1.1 手稿的想法

2005 年的手稿研究方程
$$x^m-x^{m-1}-\cdots-x^2-x-1=0\tag{1.1}$$
的根 $\lambda_1,\dots,\lambda_m$ 与幂和 $V_n=\sum_i\lambda_i^n$，
记录了三件事：

1. $1\le n\le m$ 时 $V_n=2^n-1$；固定 $n$、$m\to\infty$ 时极限为梅森数 $2^n-1$；
2. $m=2$ 时 $V_n$ 是 Lucas 数列；
3. 素数 $p$ 满足 $V_p\equiv1\pmod p$，于是合数 $q$ 若满足
   $V_q\equiv1\pmod q$ 便可称为“$m$ 次伪素数”；
   $m\to\infty$ 时应回到以 2 为底的 Fermat 伪素数。

手稿还计算了三阶、四阶的符号变体递推表、$a,b,c$ 展开的幂和公式，
以及 $p^{p-1}-\frac{p^{p-1}-1}{p-1}$ 的一串数值。
本文沿这条线深入：先把恒等式与同余全部证明，
再研究集合 $S_m$ 的结构、素数幂、阈值与无穷多性，
最后做计算枚举与文献对照。

### 1.2 定义与记号

全文 $m\ge2$ 为整数，
$$f_m(x)=x^m-x^{m-1}-\cdots-x-1,\qquad
V_n^{(m)}=\sum_{i=1}^m\lambda_i^n\ \ (n\ge0),$$
其中 $\lambda_i$ 是 $f_m$ 的复根（下文证明根互不相同）。
在不引起混淆时省略上标 $(m)$。
$V_n$ 是整数：它等于伴随矩阵 $A_m$ 的 $\operatorname{tr}(A_m^n)$，
也满足递推
$$V_{n+m}=V_{n+m-1}+\cdots+V_{n+1}+V_n\qquad(n\ge0).\tag{1.2}$$
$f_m$ 即文献中的 **k-bonacci 多项式**（k-广义 Fibonacci 多项式）：
k-广义 Fibonacci 数由 Miles 于 1960 年引入，
“k-bonacci”一词至少在 1973 年 Hoggatt 与 Bicknell 的工作中已出现 [22, 23]。
其正实根是 Pisot 数，其余根都在单位圆内，$f_m$ 在 $\mathbb Q$ 上不可约 [21]。

**定义 1.1（$m$ 次伪素数）.** 合数 $q$ 若满足
$$V_q^{(m)}\equiv1\pmod q,\tag{1.3}$$
称为 $m$ 次伪素数；全体记为 $S_m$。

注意本文定义不排除偶数、不要求与判别式互素，
这与 Lucas 伪素数的标准定义（通常要求奇数且 $\gcd(n,2QD)=1$）不同；
差异在第 3.3、9 节讨论。两个端点先交代清楚：

- **$m=2$**：$f_2=x^2-x-1$，$V_n$ 为 Lucas 数 $L_n$，
  $S_2$ 即满足 $L_q\equiv1\pmod q$ 的合数，
  文献中称 Bruckman–Lucas 伪素数或 Dickson 伪素数（参数 $(P,Q)=(1,-1)$），
  OEIS A005845，前几项 $705,2465,2737,3745,4181,\dots$ [4, 13]。
  它**不是** Baillie–Wagstaff 意义的 Lucas 伪素数
  （后者条件为 $U_{n-(D/n)}\equiv0\pmod n$，最小例子 323）[1]。
- **$m\to\infty$**：固定合数 $q$，当 $m\ge q$ 时由定理 2.1，
  $V_q^{(m)}=2^q-1$，条件 (1.3) 化为 $2^q\equiv2\pmod q$，
  即 $q$ 为以 2 为底的 Fermat 伪素数（Poulet 数，OEIS A001567）。

因此 $\{S_m\}$ 是连接 Dickson 伪素数与 Fermat 伪素数的一族集合。
第 4 节的阈值定理将说明：对无平方因子的 Poulet 数，
其实 $m\ge q/p_{\min}$ 就已足够通过。

从素性判定的角度看，条件 (1.3) 是一族以 $m$ 为参数的素性检验：
素数通过每一层（定理 3.1），合数可能通过个别层（即 $m$ 次伪素数），
但定理 4.4 证明合数不可能通过全部层，
且失败层可以定位：非 Poulet 合数在 $m\ge q$ 层失败，
Poulet 合数在 $m=q/r-1$ 或 $m=q/r-2$ 层失败（$r$ 为任一素因子）。
因此“通过全部层”是素数的充要条件。
需要说明的是，这不是与 Miller–Rabin 竞争的实用算法：
单层检验的伪素数虽稀疏但存在（第 8 节），
而查遍足够多层所需的计算量随 $q$ 本身增长。
本文的贡献是这一族检验的结构理论——阈值、素数幂后门、
有限层与全层的分界——而非新的快速素性测试。

### 1.3 主要结果一览

| 结果 | 内容 | 位置 |
|---|---|---|
| 恒等式 | $1\le n\le m\Rightarrow V_n=2^n-1$；$V_{m+1}=2^{m+1}-m-2$ | 定理 2.1 |
| 素数同余 | $V_p\equiv1\pmod p$，$V_{-p}\equiv-1\pmod p$ | 定理 3.1 |
| 约化引理 | $V_{rt}\equiv V_t\pmod r$；无平方因子判定 | 引理 3.2、推论 3.3 |
| 阈值定理 | Poulet 数 $q$ 在 $m\ge q/p_{\min}$ 时属于 $S_m$ | 定理 4.1 |
| 素数幂判据 | $p^k\in S_m\iff V_{p^{k-1}}\equiv1\pmod{p^k}$ | 定理 5.2 |
| 奇偶分类 | $m$ 奇时 $V_n$ 恒奇；$m$ 偶时 $V_n$ 偶 $\iff(m+1)\mid n$ | 定理 3.5 |
| 全层不存在 | 无合数属于一切 $S_m$ | 定理 4.4 |
| 无穷多性 | 每层 $S_m$ 无穷；有限层同时通过者无穷（引用 Grantham） | 定理 6.2 |
| 计算 | $m=2,\dots,12$、$q<10^6$ 完整枚举 | 第 8 节 |

---

## 2. 基本恒等式

### 2.1 梅森恒等式

$f_m$ 的初等对称函数由系数直接读出：
$$e_k(\lambda_1,\dots,\lambda_m)=(-1)^{k+1}\qquad(1\le k\le m),\tag{2.1}$$
因为 $f_m(x)=\prod(x-\lambda_i)=x^m-e_1x^{m-1}+\cdots+(-1)^me_m$
与 $x^m-x^{m-1}-\cdots-1$ 比较系数即得。

**定理 2.1.** $V_0=m$；$1\le n\le m$ 时 $V_n=2^n-1$；
$V_{m+1}=2^{m+1}-m-2$。

*证明.* Newton 恒等式对 $1\le n\le m$ 给出
$$V_n-e_1V_{n-1}+e_2V_{n-2}-\cdots+(-1)^{n-1}e_{n-1}V_1+(-1)^n n e_n=0.$$
代入 (2.1)：$e_k=(-1)^{k+1}$ 使每一项 $(-1)^{k}e_k$ 型系数化为 $-1$，
整理得
$$V_n=\sum_{j=1}^{n-1}V_j+n\qquad(1\le n\le m).\tag{2.2}$$
$n=1$ 时空和给出 $V_1=1=2^1-1$；
若 $V_j=2^j-1\ (j<n)$，则
$V_n=\sum_{j=1}^{n-1}(2^j-1)+n=(2^n-2)-(n-1)+n=2^n-1$。归纳完成。
$V_0=\sum1=m$。最后由递推 (1.2)，
$V_{m+1}=V_m+\cdots+V_1=(2^{m+1}-2)-m$。∎

**注 2.2（与手稿证明的关系）.** 手稿 2005-09-29 的证明用
$W_M(n)=\sum r_i^n$（$M$ 阶的根幂和）、引理
“$M>n\ge l\ge1\Rightarrow W_M(l)=W_n(l)$”与对角递推
$W_{n+1}(n+1)=2W_n(n)+1$。该思路正确：
Newton 展开中 $W_M(l)$ 只用到 $e_1,\dots,e_l$，
而各阶的 $e_k$ 都是 $(-1)^{k+1}$，故与 $M$ 无关；
对角递推中的 $+1$ 来自例外值 $W_M(0)=M$。
上面的证明是同一事实的直接写法。

**推论 2.3.** 固定 $n\ge1$，$m\ge n$ 时 $V_n^{(m)}=2^n-1$；
特别地 $\lim_{m\to\infty}V_n^{(m)}=2^n-1$。
固定合数 $q$，$m\ge q$ 时 $q\in S_m\iff2^q\equiv2\pmod q$。

### 2.2 生成函数、判别式与无平方因子

**命题 2.4.** $\displaystyle\sum_{n\ge0}V_nx^n=
\frac{m-(m-1)x-(m-2)x^2-\cdots-x^{m-1}}{1-x-x^2-\cdots-x^m}$。

*证明.* $\sum_nV_nx^n=\sum_i\frac1{1-\lambda_ix}$。
记 $D(x)=\prod_i(1-\lambda_ix)=1-x-\cdots-x^m$（由 (2.1)），
则 $\sum_i\frac1{1-\lambda_ix}=m-\frac{xD'(x)}{D(x)}$，
分子 $mD-xD'=m-(m-1)x-\cdots-x^{m-1}$（$x^m$ 系数抵消）。∎

判别式有闭式（Luca [21] 引用的已知公式）：
$$\operatorname{disc}(f_m)=(-1)^{\binom{m+1}{2}-1}\,
\frac{2^{m+1}m^m-(m+1)^{m+1}}{(m-1)^2}.\tag{2.3}$$
如 $\operatorname{disc}(f_2)=5$，$\operatorname{disc}(f_3)=-44$，
$\operatorname{disc}(f_4)=-563$，$\operatorname{disc}(f_5)=2^4\cdot599$。
我们只需要无平方因子性，给初等证明：

**命题 2.5.** $f_m$ 无重根；不同阶的 $f_m,f_k\ (m\ne k)$ 无公共根。
故任意有限乘积 $\prod_{m=2}^{M}f_m$ 也无平方因子。

*证明.* $(x-1)f_m(x)=x^{m+1}-2x^m+1=:g(x)$。
若 $\lambda$ 是 $f_m$ 的重根，则 $\lambda\ne1$（$f_m(1)=1-m\ne0$），
且 $g(\lambda)=g'(\lambda)=0$。
$g'(x)=x^{m-1}\big((m+1)x-2m\big)$，$\lambda\ne0$（$f_m(0)=-1$），
故 $\lambda=\frac{2m}{m+1}$。代入 $g(\lambda)=0$ 得
$\lambda^m(2-\lambda)=1$，即 $\big(\frac{2m}{m+1}\big)^m=\frac{m+1}{2}$。
但 $\frac{2m}{m+1}\ge\frac43$，而 $(\frac43)^m>\frac{m+1}{2}$ 对 $m\ge2$
由归纳成立（$m=2$ 时 $16/9>3/2$；左端每步乘 $4/3$，
右端每步乘 $\frac{m+2}{m+1}\le\frac43$），矛盾。
若 $\lambda$ 是 $f_m,f_k$ 的公共根（$m>k$），
由 $\lambda^m(2-\lambda)=\lambda^k(2-\lambda)=1$ 得 $\lambda^{m-k}=1$，
于是 $|\lambda|=1$ 且 $|2-\lambda|=|\lambda|^{-m}=1$，
这迫使 $\operatorname{Re}\lambda=1$，即 $\lambda=1$，与 $f_m(1)\ne0$ 矛盾。∎

### 2.3 手稿中的 $U_n$ 与负指标

手稿还定义了
$$U_n=\frac12\sum_{i\ne j}\frac{\lambda_i^n-\lambda_j^n}{\lambda_i-\lambda_j}
=\sum_{i<j}h_{n-1}(\lambda_i,\lambda_j),\tag{2.4}$$
$h_{n-1}$ 为完全齐次对称多项式。$U_n$ 是整数、满足同一递推 (1.2)，
$U_0=0$，$U_1=\binom m2$，$U_2=m-1$；
$m=2$ 时 $U_n$ 是 Fibonacci 数 $F_n$（注意手稿原文把 $V,U$ 与
Lucas/Fibonacci 的对应写反了，此处更正）。
展开 (2.4) 还得
$$U_n=\frac12\Big(\sum_{a=0}^{n-1}V_aV_{\,n-1-a}-nV_{n-1}\Big).\tag{2.5}$$
与 $V_n$ 不同，$U_p\bmod p$ 没有统一的简单值：
它依赖 $f_m\bmod p$ 的分解型（Frobenius 置换根的轮换结构），
这正是 Lucas 伪素数理论用 $U_{n-(D/n)}$ 而非 $U_n$ 的原因 [1]。
本文的主线是 $V_n$，$U_n$ 仅在此交代。

负指标：$\prod\lambda_i=(-1)^{m+1}$，伴随矩阵行列式 $\pm1$，
故 $V_{-n}=\operatorname{tr}(A_m^{-n})$ 也是整数，
且 $V_{-1}=\sum\lambda_i^{-1}=e_{m-1}/e_m=-1$。

---

## 3. Frobenius 迹同余与约化

### 3.1 素数同余

**定理 3.1.** 对素数 $p$ 与任意 $m$，
$V_p^{(m)}\equiv1\pmod p$，$V_{-p}^{(m)}\equiv-1\pmod p$。

*证明.* 在特征 $p$ 中
$\sum_i\lambda_i^p=\big(\sum_i\lambda_i\big)^p$，
左端是整数 $V_p$ 模 $p$，右端为 $V_1^p=1$。
对逆根同理，$\sum\lambda_i^{-1}=-1$。∎

这是所有递推伪素数理论的共同起点：
对任意首一整系数多项式，根幂和 $s_n$ 满足 $s_p\equiv s_1\pmod p$
（Gurak [10]、Grantham [8] 的框架；
通俗 exposition 见 MathPages 的 symmetric pseudoprimes 系列）。
本文的特殊之处在于 $s_1=1$ 且前 $m$ 个幂和是梅森数。

### 3.2 约化引理

**引理 3.2（约化引理）.** 素数 $r$、任意 $m,t\ge1$：
$$V_{rt}^{(m)}\equiv V_t^{(m)}\pmod r.\tag{3.1}$$

*证明.* 特征 $r$ 中
$V_{rt}=\sum_i(\lambda_i^t)^r=\big(\sum_i\lambda_i^t\big)^r=V_t^r\equiv V_t\pmod r$，
最后一步是 Fermat 小定理（$V_t$ 为整数）。∎

**推论 3.3.** $q$ 无平方因子时，
$$q\in S_m\iff V_{q/r}^{(m)}\equiv1\pmod r\ \ \text{对每个素因子 }r\mid q.\tag{3.2}$$
（含 $r=2$：此时条件是 $V_{q/2}$ 为奇数。）

*证明.* 中国剩余定理把 $V_q\equiv1\pmod q$ 分解为模每个 $r$ 的条件，
再由引理 3.2，$V_q=V_{r\cdot(q/r)}\equiv V_{q/r}\pmod r$。∎

推论 3.3 是全文的枢纽：它把“$q$ 是否通过 $m$ 层检验”
化为对每个素因子 $r$ 检查一个更小的指标 $q/r$ 处的幂和模 $r$。
阈值定理（第 4 节）正是当 $m\ge q/r$ 时该幂和成为梅森数的情形。


**引理 3.4（广义约化）.** 素数 $r$、$a\ge1$、$s\ge1$、任意 $m$：
$$V_{r^a s}^{(m)}\equiv V_{r^{a-1}s}^{(m)}\pmod{r^a}.\tag{3.3}$$

*证明.* 用第 5.1 节的闭游走公式 (5.2)（此处先引用，
证明在该节）：$V_N=\sum_{d\mid N}dF_d(N/d)$，
$F_d(e)=\sum_{[w]}w^e$ 为本原长度 $d$ 游走权重 $w$（整数）的幂和。
比较 $N=r^as$ 与 $M=r^{a-1}s$。
$d\mid M$ 的项之差为 $d\big(F_d(re)-F_d(e)\big)$，$e=M/d$；
每个 $w^{re}-w^e$ 被 $r^{v_r(e)+1}$ 整除
（写 $e=r^vu$，化为单变量同余 $b^{r^{v+1}}\equiv b^{r^v}\pmod{r^{v+1}}$，
见 5.1 节），而 $v_r(d)+v_r(e)=v_r(M)\ge a-1$，
故该项差被 $r^a$ 整除。
$d\mid N$ 而 $d\nmid M$ 时必有 $v_r(d)=a+v_r(s)\ge a$，
该项本身被 $r^a$ 整除。合计得 (3.3)。∎

$a=1$ 时 (3.3) 即引理 3.2；$s=1$ 时即 Euler 迹同余 (5.1)。
它是定理 4.4 的关键工具。

### 3.3 奇偶性

**定理 3.5.** (i) $m$ 为奇数时，$V_n$ 对一切 $n\ge1$ 为奇数。
(ii) $m$ 为偶数时，$V_n$ 为偶数当且仅当 $(m+1)\mid n$。

*证明.* (i) $V_1,\dots,V_m$ 皆奇（定理 2.1），
递推 (1.2) 是 $m$ 个奇数之和，$m$ 奇故恒奇。
(ii) 模 2 时 $f_m\equiv\frac{x^{m+1}+1}{x+1}$，
$m$ 偶使 $m+1$ 为奇数，$x^{m+1}+1$ 在 $\overline{\mathbb F}_2$ 中无重根，
$f_m$ 的根恰为全部 $m+1$ 次单位根除去 $1$。
序列 $a_n=\sum_{\zeta^{m+1}=1,\zeta\ne1}\zeta^n$（在 $\overline{\mathbb F}_2$ 中）
满足与 $V_n\bmod2$ 相同的递推与初值
（$a_0=m\equiv0=V_0$，$a_1=\cdots=a_m=1$），故 $V_n\equiv a_n\pmod2$。
而 $\sum_{\zeta^{m+1}=1}\zeta^n$ 在 $(m+1)\nmid n$ 时为 $0$、在 $(m+1)\mid n$ 时为 $m+1\equiv1$，
减去 $\zeta=1$ 的贡献 $1$ 得：$(m+1)\nmid n$ 时 $a_n=1$，
$(m+1)\mid n$ 时 $a_n=0$。∎

**推论 3.6.** $q$ 为偶数、$m$ 为偶数且 $q\in S_m$ 时 $(m+1)\nmid q$。
特别地 $S_2$ 中无 3 的倍数（$L_n$ 为偶 $\iff3\mid n$，熟知事实的特例）。

计算中偶的 $m$ 次伪素数确实存在（$m$ 奇时较多，
如 $42,84,910\in S_5$，$182\in S_3$），见第 8 节。

---

## 4. 阈值定理：Poulet 数提前通过

固定合数 $q$，记 $T_q=\{m\ge2:q\in S_m\}$。
推论 2.3 说 $m\ge q$ 时 $m\in T_q\iff q$ 是 Poulet 数。
下面的定理把阈值提前到 $q/p_{\min}$。

**定理 4.1（阈值定理）.** 设 $q$ 是无平方因子的以 2 为底 Fermat 伪素数，
$p_{\min}$ 为其最小素因子。则一切 $m\ge q/p_{\min}$ 都有 $q\in S_m$。

*证明.* 由推论 3.3，只需对每个素因子 $r\mid q$ 证
$V_{q/r}^{(m)}\equiv1\pmod r$。
$r\ge p_{\min}$ 给出 $q/r\le q/p_{\min}\le m$，
由定理 2.1，$V_{q/r}^{(m)}=2^{q/r}-1$（整数等式）。
设 $d=\operatorname{ord}_r(2)$（$q$ 为奇数，$r$ 奇，阶有定义）。
$q$ 是 Fermat 伪素数给出 $2^{q-1}\equiv1\pmod r$，即 $d\mid q-1$；
Fermat 小定理给出 $d\mid r-1$。
于是 $q\equiv1\pmod d$ 且 $r\equiv1\pmod d$，
故 $q/r\equiv1\pmod d$，$2^{q/r}\equiv2\pmod r$，
$V_{q/r}\equiv1\pmod r$。∎

**例 4.2.** $q=341=11\cdot31$ 是最小的 Poulet 数，
$q/p_{\min}=31$。计算得
$$T_{341}\cap[2,340]=\{11\}\cup[31,340],$$
即阈值 $31$ 是紧的（$m=30$ 不通过），
而 $m=11$ 的额外通过是小指标巧合：
模 31 处 $V_{11}^{(11)}=2^{11}-1=2047\equiv1\pmod{31}$，
模 11 处 $V_{31}^{(11)}\equiv V_{31}^{(11)}\bmod{11}$ 经直接计算为 1。
对 14 个最小 Poulet 数
$341,561,645,1105,1387,1729,1905,2047,2465,2701,2821,3277,4033,4681$
逐一验证：$q/p_{\min}\le m<q$ 时全部通过，与定理一致；
阈值以下则散布着少量额外通过的 $m$（如 $T_{561}$ 在 187 以下有散点），
其结构见开放问题 10.2。

**注 4.3（无单调性）.** $S_m$ 之间没有包含关系：
$25\in S_4$ 但 $V_{25}^{(5)}\equiv6\pmod{25}$，$25\notin S_5$；
$341$ 在 $m=2,\dots,12$ 中仅 $m=11$ 通过
（$V_{341}^{(m)}\bmod341$ 依次为
$199,133,280,331,135,223,112,227,207,1,156$）。
层级不是“越往上越强”，而是每层一种不同的迹条件；
只有对 Poulet 数，足够大的 $m$ 才统一通过。

**定理 4.4（全层伪素数不存在）.** 没有合数属于一切 $S_m\ (m\ge2)$。
事实上，任一合数 $q$ 与其任一素因子 $r$、$t=q/r$，
$q$ 不能同时通过 $m\ge q$ 的某一层与 $m=t-1,t-2$ 两层。

*证明.* 设 $q$ 通过一切 $m\ge2$。由推论 2.3（$m\ge q$），
$q$ 是 Poulet 数，特别地 $q$ 为奇数。
取素因子 $r\mid q$，记 $t=q/r\ge3$。
引理 3.2 给出 $V_t^{(m)}\equiv V_q^{(m)}\equiv1\pmod r$ 对一切 $m$。
取 $m=t-1\ge2$：由定理 2.1，
$V_t^{(t-1)}=V_{m+1}=2^{m+1}-m-2=2^t-t-1$。
另一方面 $2^t\equiv2\pmod r$：设 $d=\operatorname{ord}_r(2)$，
Poulet 条件模 $r$ 给出 $d\mid q-1$，Fermat 小定理给出 $d\mid r-1$，
故 $q\equiv r\equiv1\pmod d$ 且 $\gcd(r,d)=1$，
于是 $t=q/r\equiv1\pmod d$。
代入得 $2-t-1\equiv1\pmod r$，即 $r\mid t$，$r^2\mid q$。
写 $q=r^as$，$a\ge2$，$r\nmid s$，则 $t=r^{a-1}s$。
$q=9$ 不是 Poulet 数，故 $t\ge4$（$t=3$ 只对应 $q=9$）。
广义约化引理 3.4 给出更强的
$V_t^{(m)}\equiv V_q^{(m)}\equiv1\pmod{r^a}$ 对一切 $m$。
取 $m=t-1$ 与 $m=t-2$（均 $\ge2$），用
$V_{m+1}=2^{m+1}-m-2$ 与
$V_{m+2}=V_{m+1}+\cdots+V_2=2^{m+2}-2m-5$ 得
$$2^t-t-1\equiv1\pmod{r^a},\qquad 2^t-2t-1\equiv1\pmod{r^a}.$$
两式相减得 $t\equiv0\pmod{r^a}$，
但 $v_r(t)=a-1$，矛盾。∎

注：证明只用了三层——$m\ge q$ 的一层（迫使 $q$ 为 Poulet 数）
与 $m=t-1,t-2$ 两层。有限层同时通过则由定理 6.2 保证无穷多，
故“有限层可以、全层不行”的分界是 sharp 的。

**推论 4.5（素性判据）.** 整数 $q>1$ 为素数，当且仅当
$V_q^{(m)}\equiv1\pmod q$ 对一切 $m\ge2$ 成立。
合数的失败层可定位：$q$ 非 Poulet 数时任一 $m\ge q$ 层失败；
$q$ 为 Poulet 数时，对任一素因子 $r$，
$m=q/r-1$ 与 $m=q/r-2$ 两层至少一层失败。

与之相对，固定的有限层集合永远不够：
对任意有限集 $\mathcal M\subset\{2,3,\dots\}$，
定理 6.2 给出无穷多合数同时通过 $\mathcal M$ 中每一层。
因此素性判据本质上需要无穷多层（或随 $q$ 增长的层集合，
如 $m=q$ 与 $2\le m\le q/3$，或已知素因子 $r$ 时的三层
$m\ge q$、$m=q/r-1$、$m=q/r-2$）；
不存在与 $q$ 无关的有限层组合能判定素性。
这与 Fermat 检验形成对照：Carmichael 数通过一切底数，
而层检验中全层通过者不存在，但任一有限层组合都有无穷多伪素数。

---

## 5. 素数幂与 Euler 迹同余

### 5.1 Euler 迹同余的初等证明

**定理 5.1（Euler 迹同余）.** 任意整数矩阵 $A$、素数 $p$、$k\ge1$：
$$\operatorname{tr}\big(A^{p^k}\big)\equiv\operatorname{tr}\big(A^{p^{k-1}}\big)\pmod{p^k}.\tag{5.1}$$
更一般地，迹序列 $a_n=\operatorname{tr}(A^n)$ 满足 Gauss 同余
$\sum_{d\mid n}\mu(n/d)a_d\equiv0\pmod n$。

这是已知结果：Arnold 曾将其作为猜想提出，
Witt 向量（ghost 分量）观点下是标准事实 [2]；
矩阵版 Euler 同余的历史与综述见 Zarelua [29] 等。
下面给出闭游走轨道计数的初等证明，它同时证明 Gauss 同余。

*证明.* 先证单变量引理：整数 $a$ 满足
$a^{p^t}\equiv a^{p^{t-1}}\pmod{p^t}$（$t\ge1$）。
$t=1$ 是 Fermat 小定理；归纳步用
$x\equiv y\pmod{p^{t-1}}\Rightarrow x^p\equiv y^p\pmod{p^t}$
（二项展开：$p x^{p-1}(x-y)$ 被 $p^t$ 整除，
$(x-y)^p$ 被 $p^{p(t-1)}$ 整除且 $p(t-1)\ge t$），
取 $x=a^{p^{t-1}},y=a^{p^{t-2}}$。

$\operatorname{tr}(A^n)=\sum_{i_1,\dots,i_n}a_{i_1i_2}\cdots a_{i_ni_1}$
是长度 $n$ 闭游走的权重和。循环移位群 $C_n$ 作用在游走上，
同一轨道权重相同，轨道大小等于游走的最小周期 $d\mid n$。
周期恰为 $d$ 的游走由本原长度 $d$ 游走重复 $n/d$ 次得到，
权重为 $w^{n/d}$（$w$ 为本原块权重，整数）。
按本原游走的旋转等价类 $[w]$ 分组：
$$\operatorname{tr}(A^n)=\sum_{d\mid n}\ d\sum_{[w]\text{ 本原},\,|w|=d} w^{n/d}.\tag{5.2}$$
Gauss 同余由此经 Möbius 反演得到
（$\sum_{d\mid n}\mu(n/d)\operatorname{tr}(A^d)
=n\sum_{[w]\text{ 本原},|w|=n}w$）。
对 $n=p^k$ 与 $n=p^{k-1}$ 用 (5.2) 作差：
周期 $p^j\ (j<k)$ 的层贡献
$p^j\sum\big(w^{p^{k-j}}-w^{p^{k-1-j}}\big)$，
括号内由单变量引理被 $p^{k-j}$ 整除，乘 $p^j$ 后被 $p^k$ 整除；
周期 $p^k$ 的层贡献 $p^k\sum w$。合计即 (5.1)。∎

### 5.2 素数幂判据

**定理 5.2.** 素数 $p$、$k\ge2$：
$$p^k\in S_m\iff V_{p^{k-1}}^{(m)}\equiv1\pmod{p^k}.\tag{5.3}$$
特别地 $p^2\in S_m\iff V_p^{(m)}\equiv1\pmod{p^2}$。

*证明.* $V_n=\operatorname{tr}(A_m^n)$，
定理 5.1 给出 $V_{p^k}\equiv V_{p^{k-1}}\pmod{p^k}$，
而 $p^k\in S_m$ 的定义是 $V_{p^k}\equiv1\pmod{p^k}$。∎

于是素数平方进入 $S_m$ 完全由一个 Wieferich 型条件决定：
素数同余 $V_p\equiv1\pmod p$（定理 3.1）是否提升到模 $p^2$。
$m=2$ 时 $L_p\equiv1\pmod{p^2}$ 正是 **Wall–Sun–Sun 素数**
（Fibonacci–Wieferich 素数）的等价定义，
至今未找到一例，搜索已排除 $2^{64}$ 以下 [18, 19]；
这解释了 $S_2$ 中为何没有素数平方（最小元 705 无平方因子）。
$m\ge3$ 时这类素数则实际存在。计算 $p<5000$ 得
$V_p^{(m)}\equiv1\pmod{p^2}$ 的素数：

| $m$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $p$ | 无 | 233 | 5,7,13,37 | 11,19 | 29,47 | 13,1319 | 无 | 17,23,1307 | 137 | 无 | 4051 |

注意 $m=3$ 的 $p=233$ 是迹条件 $V_p^{(3)}\equiv1\pmod{p^2}$ 的例子，
与文献中以 Tribonacci 数列周期定义的 tribonacci–Wieferich 素数不是同一概念。
这张表解释了第 8 节枚举中素数幂的分布：
$233^2=54289\in S_3$；$S_4$ 开头一串
$25,49,125,169,343,1369$ 全部来自 $p=5,7,13,37$
（$125=5^3,343=7^3$ 还需 $V_{p^2}\equiv1\pmod{p^3}$，亦成立）；
$121,361\in S_5$；$841,2209\in S_6$；$169\in S_7$；$289,529\in S_9$；
$18769=137^2\in S_{10}$。
$m=4$ 的“素数幂后门”由此完全说明：
不是 $S_4$ 本身弱，而是 $V_p^{(4)}\bmod p^2$ 在小素数处异常地常为 1。
$m=8$ 在 $p<5000$ 无此素数，与其 $10^6$ 以下仅 2 个元素相呼应。

**注 5.3.** 定理 5.1 只对素数幂指标成立；
对合数 $q$ 一般没有 $V_{q^k}\equiv V_{q^{k-1}}\pmod{q^k}$
（反例：$m=3,q=182$ 时 $V_q\not\equiv V_{q^2}\pmod{q^2}$）。
故 $q\in S_m\nRightarrow q^2\in S_m$，
如 $705\in S_2$ 而 $705^2\notin S_2$。
这与 Bruckman 的提升定理形成对照：
$\gcd(q,6)=1$ 的 Dickson 伪素数 $q$ 使 $L_q$ 仍是 Dickson 伪素数 [4]，
Somer–Křížek 将其推广到一般二阶 Lucas 序列 [14]；
高阶情形是否有类似提升，见开放问题 10.4。

---

## 6. 无穷多性

每层 $S_m$ 是否无穷？$m=2$ 时 Lehmer（1964）与 Bruckman（1994）
给出初等构造（$q\mapsto L_q$ 提升）[4]；
$m\to\infty$ 端即 Poulet 数无穷（平凡的 Fermat 伪素数构造）。
中间层没有初等构造，但有深刻得多的一般定理可用。

**定理 6.1（Grantham [9]）.** 设 $f\in\mathbb Z[x]$ 首一、无平方因子。
则存在无穷多个 Frobenius 伪素数（关于 $f$）。
其证明实际构造无穷多个 Carmichael 数 $q$，
使每个素因子 $r\mid q$ 处 $f\bmod r$ 完全分裂
（Carmichael–Frobenius 数），且计数 $\gg x^{c}$（$c>0$ 依赖 $f$ 的分裂域）。

背景：Alford–Granville–Pomerance 证明 Carmichael 数无穷多 [3]；
Grantham 把构造加强到素因子在预先给定的数域中完全分裂，
用 Hecke $L$ 函数零点密度估计，
由此解决 Adams–Shanks 1982 年关于 Perrin 伪素数无穷多性的问题 [9]。

**定理 6.2.** 每个固定 $m\ge2$，$S_m$ 无穷多；
更强地，对任意 $M$，同时属于 $S_2\cap S_3\cap\cdots\cap S_M$ 的合数无穷多。

*证明.* 对 $f=f_m$（命题 2.5：无平方因子）用定理 6.1，
取 Carmichael 数 $q$ 使每个素因子 $r\mid q$ 处 $f_m\bmod r$ 完全分裂。
Carmichael 数无平方因子且满足 Korselt 条件 $r-1\mid q-1$。
$f_m$ 的根模 $r$ 全部落在 $\mathbb F_r$ 中且非零（$f_m(0)=-1$），
故每个根 $\lambda$ 满足 $\lambda^{q}=\lambda$（因 $\lambda^{r-1}=1$、$r-1\mid q-1$），
于是 $V_q=\sum\lambda_i^q=\sum\lambda_i=1$ 在 $\mathbb F_r$ 中成立，
即 $V_q\equiv1\pmod r$ 对每个 $r\mid q$ 成立，
中国剩余定理给出 $V_q\equiv1\pmod q$，$q\in S_m$。
有限层同时通过：对 $F=\prod_{m=2}^{M}f_m$ 用同一论证，
$F$ 无平方因子（命题 2.5），完全分裂的素因子处每个 $f_m$ 都完全分裂。∎

**注 6.3.** 定理 6.2 的 $q$ 是 Carmichael 数、奇数、无平方因子，
与第 8 节枚举到的小元素（多为偶数、素数幂或小因子光滑数）完全是两类：
无穷多性由解析数论保证，但构造出的例子巨大，
不解释小元素的存在。反过来，小元素（如 $42\in S_5$）来自局部同余的巧合，
也不给出无穷族。两条路线之间是否有初等构造，见开放问题 10.4。

与之相对，对一切 $m\ge2$ 同时通过的合数不存在（定理 4.4），
尽管每个有限层集合 $S_2\cap\cdots\cap S_M$ 都无穷。
最小的双重候选 $2465$（同时是 Poulet 数与 Dickson 伪素数）在 $m=3$ 已失败，
与定理 4.4 的证明机制一致：$r=5$ 时 $t=493$，
$m=492,491$ 两层不可能同时通过。

---

## 7. 强版本：对称伪素数与限制伪素数

迹条件 (1.3) 只用了一个对称函数。自然的加强有两条：

**定义 7.1（强 $m$ 次伪素数 / 对称伪素数）.** 合数 $q$ 若对一切
$j=1,\dots,m$ 有
$$e_j(\lambda_1^q,\dots,\lambda_m^q)\equiv e_j(\lambda_1,\dots,\lambda_m)\pmod q,\tag{7.1}$$
称为强 $m$ 次伪素数。$j=1$ 即 (1.3)，故强 $\Rightarrow$ 弱。
(7.1) 蕴含 $f_m(x^q)\equiv0\pmod{(q,f_m(x))}$：
事实上以 $\lambda_i^q$ 为根的多项式系数与 $f_m$ 模 $q$ 同余，
而它在 $x^q$ 处被 $f_m(x)$ 整除（在每个 $\lambda_i$ 处为零、$f_m$ 可分）。
这类条件在文献中称 symmetric pseudoprime（关于多项式 $f$），
其系统定义可追溯到 Szekeres 1996 年的高阶伪素数 [25]
（Grantham 证明 Frobenius 伪素数蕴含 Szekeres 意义与 Gurak 意义的伪素数），
是 Gurak 高阶递推伪素数理论 [10] 与 Grantham Frobenius 伪素数 [8]
共同的加强方向；Grantham 的定义还附加分解型与 Jacobi 符号条件，
在二次情形等价于 Lucas 条件与 Dickson 条件同时成立 [8, 13]。

$m=2$ 时强弱等价（奇数）：$e_2(\lambda^q,\mu^q)=(\lambda\mu)^q=(-1)^q=-1=e_2(\lambda,\mu)$，
故奇 Dickson 伪素数自动是对称伪素数，最小者 705。
$m\ge3$ 时则悬殊：我们逐一检验合数 $q$ 的
$f_m(x^q)\equiv0\pmod{(q,f_m)}$ 条件（强条件蕴含它），
$m=3,4$ 时 $q<2\times10^5$、$m=5$ 时 $q<10^5$ 均无一例，
而同期弱伪素数已有数个。最小强 $m$ 次伪素数（$m\ge3$）未知，
见开放问题 10.3。作为对照，
Perrin 多项式 $x^3-x-1$ 的最小对称伪素数是 $27664033$，
而其弱（Perrin）伪素数最小是 $271441$ [6, 7]。

**定义 7.2（限制 $m$ 次伪素数）.** 合数 $q$ 若同时满足
$V_q\equiv1\pmod q$ 与 $V_{-q}\equiv-1\pmod q$，
称为限制 $m$ 次伪素数（仿 Adams–Shanks 的 restricted Perrin pseudoprime [6]）。
素数满足两式（定理 3.1）。计算显示限制条件强得多：
$S_3$ 的前几个元素 $182,25201,54289,63618,804055$ 全部不满足第二式；
$S_4$ 中 $49$ 满足（$V_{-49}\equiv-1\pmod{49}$）而 $25,125,493$ 不满足。

---

## 8. 计算结果

### 8.1 方法

对每个合数 $q<N$ 直接计算 $V_q^{(m)}\bmod q$：
用线性递推的二进制幂（多项式模 $f_m$ 的乘法，$O(m^2\log q)$ 次模乘），
C 程序实现（`search.c`），与 Python 独立实现及伴随矩阵迹在小范围交叉验证一致；
$m=2$ 的结果与 OEIS A005845 逐项吻合，
$m=3,8$ 奇数部分另以 $2\times10^6$ 为界复核。

### 8.2 $10^6$ 以下完整枚举

| $m$ | 个数 | $S_m\cap[4,10^6)$ 的元素 |
|---|---|---|
| 2 | 86 | 705, 2465, 2737, 3745, 4181, 5777, 6721, 10877, 13201, 15251, …（A005845） |
| 3 | 7 | 182, 25201, 54289, 63618, 194390, 750890, 804055 |
| 4 | 11 | 25, 49, 125, 169, 343, 493, 1369, 7825, 29877, 64253, 98093 |
| 5 | 13 | 42, 84, 121, 361, 910, 1582, 5626, 6751, 19390, 20052, 30954, 55893, 128052 |
| 6 | 7 | 186, 841, 2209, 39035, 72046, 245301, 307142 |
| 7 | 9 | 169, 567, 1701, 11907, 42925, 137781, 242839, 449935, 908901 |
| 8 | 2 | 192691, 605698 |
| 9 | 7 | 289, 529, 1034, 1160, 14314, 20920, 49495 |
| 10 | 8 | 45, 70, 186, 1215, 2769, 7714, 18769, 89622 |
| 11 | 7 | 341, 730, 1113, 2057, 32799, 91762, 201283 |
| 12 | 6 | 45, 186, 45405, 328605, 624818, 779526 |

观察（均为计算事实，非定理）：

1. **稀疏性**：$m\ge3$ 时 $10^6$ 以下每层只有个位数到十余个，
   远少于 $m=2$ 的 86 个与 Poulet 数的数百个。
   迹条件随次数升高而变强，但定理 6.2 保证每层仍无穷——
   例子主要出现在远大于 $10^6$ 的 Carmichael–Frobenius 数中。
2. **素数幂后门**：$m=4,5,6,7,9,10$ 的小元素大量是素数幂，
   全部由 5.2 节的 Wieferich 型素数表解释。
3. **光滑数巧合**：$m=7$ 的元素多为 $3,7$ 光滑数
   （$567=3^4\cdot7$，$1701=3^5\cdot7$，$11907=3^5\cdot7^2$，
   $137781=3^9\cdot7$）；$m=5$ 的偶元素多含因子 $2,3,7$；
   $45\in S_{10}\cap S_{12}$。这类小因子局部同余的系统解释尚缺，
   见开放问题 10.5。
4. **最小奇元素**：$m=3$ 为 $25201=11\cdot29\cdot79$，
   $m=8$ 为 $192691=233\cdot827$（且 $2\times10^6$ 以下奇元素仅此一个）。
   若要求奇数、无平方因子、与判别式互素（标准伪素数惯例），
   各层最小元明显变大，这也是与文献定义对照时必须声明口径的原因。

### 8.3 启发式

对随机合数 $q$，$V_q\bmod q$ 近似均匀时通过概率约 $1/q$，
$\sum_{q<x}1/q\sim\log\log x$ 量级与 $10^6$ 以下个位数计数相容；
但素数幂与光滑数的局部偏差使小范围计数高于此启发式。
严格的计数下界目前只有定理 6.1 给出的 $\gg x^{c_m}$（$c_m$ 很小），
上界与渐近均未知。Fiori–Shallue 对二次 Frobenius 伪素数的
平均 liar 计数 [12] 是相邻方向的严格结果，
高次迹条件的对应理论尚不存在。

### 8.4 哪一层对素性判定更强

以 $10^6$ 以下伪素数个数（越少越强）、最小奇无平方因子伪素数
（越大越强）与单层计算成本 $O(m^2\log q)$ 三个指标衡量：

| $m$ | 个数 | 最小奇无平方因子元 | 评注 |
|---|---|---|---|
| 2 | 86 | 705 | Dickson 层，最弱（Poulet 层 245 个） |
| 3 | 7 | 25201 | 成本最低的强层 |
| 4 | 11 | 493 | 素数幂后门（$p=5,7,13,37$）拖累 |
| 5 | 13 | 6751 | 个数最多 |
| 6 | 7 | 39035 | |
| 7 | 9 | 242839 | 小元素多为 $3,7$ 光滑数 |
| 8 | 2 | 192691 | 单层最强 |
| 9 | 7 | 49495 | |
| 10 | 8 | 2769 | 素数幂后门（$p=137$） |
| 11 | 7 | 341 | 含最小 Poulet 数 341 |
| 12 | 6 | 328605 | 个数第二少，但有小光滑元 45, 186 |

两层组合的强度跃升更明显：$10^6$ 以下
$S_2\cap S_m=\varnothing$ 对一切 $3\le m\le12$ 成立，
绝大多数层对的交集为空；
仅有的非空交集是 $S_4\cap S_7=\{169\}$、
$S_6\cap S_{10}\cap S_{12}=\{186\}$、$S_{10}\cap S_{12}=\{45,186\}$。
与 Fermat 层组合亦然：245 个 Poulet 数中
无一属于 $S_m\ (m=3,\dots,10,12)$，仅 341 属于 $S_{11}$。
也就是说在 $10^6$ 以下，
“基 2 Fermat 检验 + $m=3$ 层检验”或“Dickson 检验 + 任一 $m\ge3$ 层检验”
已是确定性素性判据。

综合成本与强度：$m=3$ 是性价比最高的单层
（7 个伪素数、成本最低）；$m=8$ 是最强单层
（2 个伪素数，且 $p<5000$ 无 Wieferich 型素数，
与 $m=2,11$ 同属无素数幂后门者），
但成本约为 $m=3$ 的 $(8/3)^2\approx7$ 倍。
须强调样本量小：每层个位数计数受小因子光滑数与
Wieferich 型素数的偶然分布支配，
$m=8$ 的领先是否在更大范围保持，需要更大规模枚举验证；
这与 Baillie–PSW 在 $2^{64}$ 以下的确定性 [11, 17]
不在同一量级，本文的层检验定位是结构理论而非实用竞争者。

---

## 9. 文献综述与定位

我们以 tribonacci / tetranacci / k-bonacci / multinacci 与
pseudoprime、power sum、trace、companion matrix 等组合词
多轮检索，并核对 OEIS。结论先行：
**未发现 $m\ge3$ 时条件 $V_q^{(m)}\equiv1\pmod q$ 的系统研究**；
$m=3$ 的序列已见于 OEIS A371805（Ferreol, 2024，注释中称 tribonacci pseudoprimes），
与本文枚举逐项一致，$m\ge4$ 未见 OEIS 序列；
手稿的层级观点（固定 $q$ 随 $m$ 变化、在 Dickson 与 Fermat 之间插值）
在所查文献中亦未见。以下是最接近的已有理论，逐一说明关系。

### 9.1 二阶理论：Lucas、Dickson、Bruckman

Lucas 序列 $U_n(P,Q),V_n(P,Q)$ 的伪素数理论由
Baillie–Wagstaff [1] 系统化：标准 Lucas 伪素数用
$U_{n-(D/n)}\equiv0\pmod n$；与之并列的
$V_n\equiv P\pmod n$ 型条件称 Dickson 伪素数
（术语可追溯到 Müller–Oswald 1991 年关于 Dickson 伪素数与素性测试的工作 [26]；
现代整理见 Somer–Křížek [13, 14]）。
我们的 $S_2$ 正是 $(P,Q)=(1,-1)$ 的 Dickson 伪素数（但不要求奇数；
由推论 3.6 它自动与 3 互素，枚举中亦无偶数）。
Bruckman 证明 Dickson 伪素数无穷多且有提升 $q\mapsto L_q$ [4]；
Lehmer 1964 年证明 Fibonacci 伪素数无穷多 [27]，
Kiss–Phong–Lieuwens 1986 年证明同时为 Fibonacci 与 Lucas 伪素数者无穷多 [28]。
Baillie–PSW 测试（强 Fermat 基 2 + 强 Lucas）至今无反例，
$2^{64}$ 以下已验证无反例 [11, 17]；
注意它用的不是 Dickson 条件，
但 Baillie–Fiori–Wagstaff 的加强版加入了 Lucas-$V$ 条件 [11]，
与本文迹条件同源。

### 9.2 三阶理论：Perrin 与 Adams–Shanks

手稿三阶表中的 $r_4=r_2+r_3$ 一行正是 Perrin 数列
（$x^3-x-1$ 的根幂和，$3,0,2,3,2,5,5,7,10,\dots$）。
Perrin 伪素数（$n\mid P(n)$）由 Adams–Shanks [6] 深入研究，
最小者 $271441=521^2$，$10^9$ 以下共 17 个（OEIS A013998），
Grantham 证明无穷多 [9]。
我们的 $m=3$ 是另一个三阶多项式 $x^3-x^2-x-1$（Tribonacci），
条件 $V_q\equiv1$ 而非 $q\mid V_q$（因 $V_1=1\ne0$）；
两者同属“根幂和迹条件”，但多项式与常数不同，
计数悬殊（$S_3$ 在 $10^6$ 以下 7 个，Perrin 伪素数在 $10^6$ 以下 2 个，
但后者最小奇无平方因子例子大得多）。

### 9.3 高阶一般理论：Gurak、Szekeres、对称伪素数

Gurak [10] 建立了高阶线性递推伪素数的一般理论，
用分裂域中的签名（signature）刻画；
Szekeres 亦有高阶伪素数工作。
Grantham [8] 把 Lucas、Perrin 等统一为 Frobenius 伪素数：
模 $n$ 的分解型与 Frobenius 条件同时模仿素数。
本文的强版本（定义 7.1）即 symmetric pseudoprime 的特例；
弱版本只保留迹这一个对称函数，
因此比 Gurak/Grantham 的条件都弱——这正是它在 $m\ge3$ 时
仍有小例子、而强版本 $2\times10^5$ 以下无例的原因。
Fiori–Shallue [12] 与后续工作研究 Frobenius 伪素数的计数与 liar 平均，
是这一方向的现代进展。

### 9.4 容易混淆的 “level k”

Andrica–Bagdasar 等人的 generalized Lucas pseudoprimality of level $k$ [15, 16]
是二阶 Lucas 序列内部的指标倍数层级
（条件形如 $n\mid F_{kn-(5/n)}-F_{k-1}$），
与本文的“多项式次数层级”不是一回事，引用时须区分。

### 9.5 k-bonacci 多项式本身

$f_m$ 的根分布（Pisot 数、其余根在单位圆内）、不可约性、
判别式闭式 (2.3) 都是已知结果 [21]；
Parks–Wills [23] 综述了 k-bonacci 数的历史与求和公式。
恒等式 $V_n=2^n-1\ (n\le m)$ 是 Newton 恒等式的直接推论，
我们在文献中未找到单独出处，应视为 k-bonacci 理论的初等事实；
手稿 2005 年独立得到它并以此定义伪素数层级，
其新意在层级观点与阈值现象，而不在恒等式本身。

### 9.6 手稿的 $p^{p-1}$ 数值

手稿反复计算的 $p^{p-1}-\frac{p^{p-1}-1}{p-1}$ 等于 $f_{p-1}(p)$
（OEIS A083070：$5,469,98041,23343682141,\dots$）。
我们检验了它（或其因子）构造 $S_{p-1}$ 元素的猜想：
$p=5,11,13$ 时 $q=f_{p-1}(p)$ 均不满足 $V_q^{(p-1)}\equiv1\pmod q$，
该构造不成立；文献中亦未见此量的特殊素性意义。

---

## 10. 开放问题

**10.1 有限层的最小例子.** 定理 4.4 排除全层通过，
定理 6.2 保证任意有限层同时通过者无穷多，
但构造出的例子巨大。给定 $M$，
$S_2\cap\cdots\cap S_M$ 的最小元素多大？
$M=3$ 时 $10^6$ 以下无例（$S_2\cap S_3$ 在枚举表中为空）；
其确切最小值与增长阶未知。

**10.2 阈值以下的 $T_q$ 结构.** 对 Poulet 数 $q$，
$\{m<q/p_{\min}:q\in S_m\}$ 有何刻画？
$T_{341}$ 含 $11=q/p_{\min}$ 的因子层，
$T_{561}$ 在阈值下有散点。是否与 $q$ 的素因子
$r$ 处 $f_m\bmod r$ 的分解型有关？

**10.3 最小强 $m$ 次伪素数.** $m\ge3$ 时最小强（对称）例子多大？
$m=3,4$ 已排除 $2\times10^5$ 以下。
Grantham 的 Carmichael–Frobenius 数同时是强例子，
但巨大；小例子搜索需要用分解型筛选而非逐个检验。

**10.4 初等无穷构造与提升.** 能否不用解析数论，
为固定 $m\ge3$ 构造无穷多 $S_m$ 元素？
$q\in S_m$ 时是否有 Bruckman 型提升
（某个由 $V$ 构成的数仍在 $S_m$ 中）？

**10.5 光滑小元素的解释.** $m=7$ 的 $3,7$ 光滑元素、
$m=5$ 的 $2,3,7$ 型元素来自哪些局部同余？
对素数幂 $p^k$，条件 $V_{p^k}\equiv1\pmod{p^k}$
经定理 5.2 化为 $V_{p^{k-1}}\equiv1\pmod{p^k}$；
$p\mid m+1$ 或 $p$ 小时 $V_n\bmod p^k$ 的周期结构值得分类。

**10.6 Wieferich 型素数的分布.** 集合
$\{p:V_p^{(m)}\equiv1\pmod{p^2}\}$ 对每个 $m$ 是否无穷？
$m=2$ 是 Wall–Sun–Sun 问题（连存在性都未知）；
$m=4$ 小素数异常密集（$5,7,13,37$）是否有代数原因，
还是小样本巧合？$V_p^{(4)}\bmod p^2$ 的闭式表达是具体切入点。

**10.7 计数.** $|S_m\cap[1,x]|$ 的阶？
下界 $\gg x^{c_m}$ 来自 Grantham；
启发式 $\sim\log\log x$ 与下界之间差距巨大，
说明 Carmichael–Frobenius 型元素远多于随机模型预测，
或启发式需按分解型修正。

---

## 参考文献

[1] R. Baillie and S. S. Wagstaff, Jr., Lucas pseudoprimes,
*Mathematics of Computation* 35 (1980), no. 152, 1391–1417.

[2] G. Almkvist, Integrity of ghosts, arXiv:math/0612443 (2006).
（迹序列的 Gauss/Euler 同余与 Witt 向量 ghost 分量。）

[3] W. R. Alford, A. Granville and C. Pomerance,
There are infinitely many Carmichael numbers,
*Annals of Mathematics* (2) 139 (1994), no. 3, 703–722.

[4] P. S. Bruckman, On the infinitude of Lucas pseudoprimes,
*The Fibonacci Quarterly* 32 (1994), no. 2, 153–154.
（$L_n\equiv1\pmod n$ 型伪素数与提升 $q\mapsto L_q$。）

[5] R. Crandall and C. Pomerance, *Prime Numbers: A Computational Perspective*,
2nd ed., Springer, 2005.（Frobenius 测试、Perrin 伪素数综述。）

[6] W. W. Adams and D. Shanks, Strong primality tests that are not sufficient,
*Mathematics of Computation* 39 (1982), 255–300.

[7] W. W. Adams, Characterizing pseudoprimes for third-order linear recurrences,
*Mathematics of Computation* 48 (1987), 1–15.

[8] J. Grantham, Frobenius pseudoprimes,
*Mathematics of Computation* 70 (2001), 873–891. arXiv:1903.06820.

[9] J. Grantham, There are infinitely many Perrin pseudoprimes,
*Journal of Number Theory* 130 (2010), no. 5, 1117–1128. arXiv:1903.06825.
（定理 2.1：任意首一无平方因子多项式有无穷多 Frobenius 伪素数；
构造为 Carmichael–Frobenius 数。）

[10] S. Gurak, Pseudoprimes for higher-order linear recurrence sequences,
*Mathematics of Computation* 55 (1990), no. 192, 783–813.

[11] R. Baillie, A. Fiori and S. S. Wagstaff, Jr.,
Strengthening the Baillie–PSW primality test,
*Mathematics of Computation* 90 (2021), no. 330, 1931–1955.

[12] A. Fiori and A. Shallue, Average liar count for degree-2 Frobenius pseudoprimes,
*Mathematics of Computation* 89 (2020), no. 321, 493–514.

[13] L. Somer and M. Křížek, Frobenius, Lucas, and Dickson pseudoprimes,
*The Fibonacci Quarterly* 60 (2022), no. 4, 325–343.

[14] L. Somer and M. Křížek,
Generalization of a theorem of Bruckman on Dickson pseudoprimes,
*The Fibonacci Quarterly* 60 (2022), no. 4, 357–361.

[15] D. Andrica and O. Bagdasar,
On generalized Lucas pseudoprimality of level $k$,
*Mathematics* 9 (2021), no. 8, 838.

[16] D. Andrica, O. Bagdasar and M. Th. Rassias,
On some links between the generalised Lucas pseudoprimes of level $k$,
*Analele Ştiinţifice ale Universităţii Ovidius Constanţa* 31 (2023), no. 1, 23–46.

[17] J. Feitsma and W. Galway, Tables of pseudoprimes and related data
（$2^{64}$ 以下以 2 为底伪素数的完整枚举，CECM, Simon Fraser University）；
Baillie–PSW 无 $2^{64}$ 以下反例由此并经独立复核得到，见 [11] 的综述。

[18] R. J. McIntosh and E. L. Roettger,
A search for Fibonacci–Wieferich and Wolstenholme primes,
*Mathematics of Computation* 76 (2007), 2087–2094.

[19] Wall–Sun–Sun prime, Wikipedia 与 PrimeGrid 搜索记录：
无已知例子，搜索排除 $2^{64}$ 以下（2022 年完成）。

[20] OEIS Foundation, The On-Line Encyclopedia of Integer Sequences:
A001567（Poulet 数）, A001608（Perrin 数）, A005845（Bruckman–Lucas 伪素数）,
A013998（Perrin 伪素数）, A083070, A212424（Frobenius $(1,-1)$ 伪素数）, A371805（tribonacci 伪素数，即本文 $S_3$，R. Ferreol, 2024）。

[21] F. Luca, On the discriminant of the $k$-generalized Fibonacci polynomial,
*The Fibonacci Quarterly* 59 (2021), no. 4, 298–307；
续篇 *ibid.* 62 (2024), no. 3, 193–200.（判别式公式、根分布。）

[22] E. P. Miles, Jr., Generalized Fibonacci numbers and associated matrices,
*American Mathematical Monthly* 67 (1960), 745–752.

[23] H. R. Parks and D. C. Wills, Sums of $k$-bonacci numbers,
*The Fibonacci Quarterly* 61 (2023), no. 2, 129–134. arXiv:2208.01224.
（k-bonacci 术语史：Miles 1960、Hoggatt–Bicknell 1973。）

[24] Symmetric pseudoprimes, MathPages (K. S. Brown):
Basic propositions on symmetric pseudoprimes;
Symmetric pseudoprimes relative to selected polynomials.
（对称伪素数定义与小例子，如 Perrin 多项式最小对称伪素数 27664033。）


[25] G. Szekeres, Higher order pseudoprimes in primality testing,
in *Combinatorics, Paul Erdős is eighty*, vol. 2, János Bolyai Math. Soc.,
Budapest, 1996, 451–458.（对称伪素数型定义的源头，见 Grantham [8] 引述。）

[26] W. B. Müller and A. Oswald, Dickson pseudoprimes and primality testing,
in *Advances in Cryptology — EUROCRYPT '91*, LNCS 547, Springer, 1991, 512–516.

[27] D. H. Lehmer, On the infinitude of Fibonacci pseudo-primes,
*The Fibonacci Quarterly* 2 (1964), no. 3, 229.

[28] P. Kiss, B. M. Phong and E. Lieuwens,
On Lucas pseudoprimes which are products of $s$ primes,
in *Fibonacci Numbers and Their Applications*, Reidel, Dordrecht, 1986, 131–139.

[29] A. V. Zarelua, On congruences for the traces of powers of some matrices,
*Proceedings of the Steklov Institute of Mathematics* 263 (2008), 78–98.

---

## 附录 A. 手稿内容与本文的对应

| 手稿（2005） | 本文 |
|---|---|
| $V_n=2^n-1\ (1\le n\le m)$ 及 2005-09-29 证明 | 定理 2.1、注 2.2 |
| $m\to\infty$ 梅森极限 | 推论 2.3 |
| $V_p\equiv1\pmod p$、$m$ 次伪素数定义 | 定理 3.1、定义 1.1 |
| $m=2$ Lucas、$U_n$ Fibonacci | 1.2 节、2.3 节（更正对应） |
| 三阶 $a,b,c$ 幂和展开 | Newton 恒等式的特例；$a=0,b=c=1$ 即 Perrin（9.2 节） |
| 符号变体递推表 | $r_4=r_2+r_3$ 行为 Perrin 数列；其余变体未展开 |
| $p^{p-1}-\frac{p^{p-1}-1}{p-1}$ 数值 | 9.6 节（A083070，构造猜想已否证） |

## 附录 B. 计算复现说明

枚举程序 `search.c`（同目录）：筛法标记合数，
对每个合数 $q$ 以多项式模 $f_m$ 的二进制幂计算
$x^q\bmod f_m$ 并由迹公式得 $V_q\bmod q$；
强版本检验计算 $f_m(x^q)\bmod(q,f_m)$。
结果经 Python 独立实现（伴随矩阵迹、递推滑动窗）交叉验证。
本文所有计算结论均标注范围，不外推为定理。
