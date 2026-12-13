# A New Primality Test: Layered Pseudoprimes from k-Bonacci Root Power Sums

*—An Elaboration of a 2005 Manuscript Idea*

**Tim Chay**

Independent researcher

timchay@qq.com

> Note: This paper originates from the author's handwritten notes dated September 29, 2005. The manuscript proposed identities for root power sums and a class of pseudoprimes for the polynomial $x^m-x^{m-1}-\cdots-x-1$. In this paper, provable assertions from the manuscript are proved step by step, parts overlapping with existing literature are explicitly cited, and computational observations and conjectures are separated from theorems. Sources are cited for theorems quoted from others, and complete proofs are given for new theorems in this paper.

## Abstract

For an integer $m\ge 2$, let
$$f_m(x)=x^m-x^{m-1}-x^{m-2}-\cdots-x-1,$$
let $\lambda_1,\dots,\lambda_m$ be its complex roots, and let $V_n^{(m)}=\sum_{i=1}^m\lambda_i^n$. The core observation of the manuscript is that $V_n^{(m)}=2^n-1$ (Mersenne numbers) for $1\le n\le m$, and that prime numbers $p$ satisfy $V_p^{(m)}\equiv1\pmod p$. Based on this, an **$m$-th order pseudoprime** is defined as a composite number $q$ satisfying $V_q^{(m)}\equiv1\pmod q$, and the set is denoted by $S_m$. When $m=2$, these are the Bruckman–Lucas (Dickson) pseudoprimes. When $q$ is fixed and $m\ge q$, the condition reduces to the Fermat pseudoprime condition to base 2; thus, this hierarchy interpolates between Lucas pseudoprimes and Fermat pseudoprimes.

This paper proves: (i) The reduction lemma $V_{rt}\equiv V_t\pmod r$ ($r$ prime), from which membership for squarefree $q$ can be determined prime-factor by prime-factor; (ii) The threshold theorem: squarefree Fermat pseudoprimes to base 2, $q$, necessarily belong to $S_m$ when $m\ge q/p_{\min}$ ($p_{\min}$ is the smallest prime factor), which significantly advances the trivial threshold $m\ge q$ and is sharp for $q=341$; (iii) The prime power criterion $p^k\in S_m\iff V_{p^{k-1}}\equiv1\pmod{p^k}$, based on the Euler trace congruence $\mathrm{tr}A^{p^k}\equiv\mathrm{tr}A^{p^{k-1}}\pmod{p^k}$, for which we give an elementary proof via counting closed walk orbits; in particular, $p^2\in S_m$ is a Wieferich-type condition $V_p\equiv1\pmod{p^2}$, which for $m=2$ is the Wall–Sun–Sun prime problem; (iv) A complete parity classification. Citing Grantham's theorem on the infinitude of Frobenius pseudoprimes, we deduce that $S_m$ is infinite for every fixed $m$, and that the set of composite numbers simultaneously passing any finite number of $m$'s is also infinite; however, no composite number simultaneously passes for all $m$ (Theorem 4.4): taking prime factors $r\mid q$ and $t=q/r$, the levels $m=t-1$ and $m=t-2$ already contradict each other. This yields a strict primality criterion: $q>1$ is prime if and only if $V_q^{(m)}\equiv1\pmod q$ holds for all $m\ge 2$; composite numbers fail at large $m$ levels if they are not Poulet numbers, and fail at the $m=t-1$ or $m=t-2$ levels if they are Poulet numbers. This is a theoretical criterion rather than a practical algorithm (requiring checking a number of levels growing with $q$), and its value lies in unifying Dickson pseudoprimes, layered pseudoprimes, and Fermat pseudoprimes under the same family of congruence conditions. Computationally, we enumerate all $m$-th order pseudoprimes below $10^6$ for $m=2,\dots,12$: there are 86 for $m=2$, and only 2–13 per level for $m\ge 3$, with $m=8$ having the fewest (2). Literature searches reveal no systematic study of this trace congruence hierarchy for $m\ge 3$; the closest existing theories are Dickson pseudoprimes, Perrin pseudoprimes, Gurak's higher-order linear recurrence pseudoprimes, and Grantham's Frobenius pseudoprimes, which are compared with our results one by one.

**Keywords**: $k$-bonacci polynomial; root power sum; pseudoprime; Dickson pseudoprime; Frobenius pseudoprime; Euler trace congruence; Wieferich prime

---

## 1. Introduction and Definitions

### 1.1 Manuscript Ideas

The 2005 manuscript studied the roots $\lambda_1,\dots,\lambda_m$ and power sums $V_n=\sum_i\lambda_i^n$ of the equation
$$x^m-x^{m-1}-\cdots-x^2-x-1=0\tag{1.1}$$
and recorded three facts:

1. $V_n=2^n-1$ for $1\le n\le m$; when $n$ is fixed and $m\to\infty$, the limit is the Mersenne number $2^n-1$;
2. When $m=2$, $V_n$ is the Lucas sequence;
3. Prime numbers $p$ satisfy $V_p\equiv1\pmod p$, so a composite number $q$ satisfying $V_q\equiv1\pmod q$ can be called an "$m$-th order pseudoprime"; as $m\to\infty$, this should return to Fermat pseudoprimes to base 2.

The manuscript also calculated third- and fourth-order sign-variant recurrence tables, power sum formulas for $a,b,c$ expansions, and a sequence of numerical values for $p^{p-1}-\frac{p^{p-1}-1}{p-1}$. This paper deepens this line of investigation: first proving all identities and congruences, then studying the structure of the sets $S_m$, prime powers, thresholds, and infinitude, and finally performing computational enumerations and literature comparisons.

### 1.2 Definitions and Notation

Throughout the paper, $m\ge 2$ is an integer,
$$f_m(x)=x^m-x^{m-1}-\cdots-x-1,\qquad
V_n^{(m)}=\sum_{i=1}^m\lambda_i^n\ \ (n\ge0),$$
where $\lambda_i$ are the complex roots of $f_m$ (proven below to be distinct). The superscript $(m)$ is omitted when no confusion arises. $V_n$ is an integer: it equals $\mathrm{tr}(A_m^n)$ of the companion matrix $A_m$, and also satisfies the recurrence
$$V_{n+m}=V_{n+m-1}+\cdots+V_{n+1}+V_n\qquad(n\ge0).\tag{1.2}$$
$f_m$ is the **$k$-bonacci polynomial** ($k$-generalized Fibonacci polynomial) in the literature: $k$-generalized Fibonacci numbers were introduced by Miles in 1960, and the term "$k$-bonacci" appeared at least as early as 1973 in the work of Hoggatt and Bicknell [22, 23]. Its positive real root is a Pisot number, all other roots lie within the unit circle, and $f_m$ is irreducible over $\mathbb Q$ [21].

**Definition 1.1 ($m$-th Order Pseudoprime).** A composite number $q$ is called an $m$-th order pseudoprime if it satisfies
$$V_q^{(m)}\equiv1\pmod q,\tag{1.3}$$
and the set of all such numbers is denoted by $S_m$.

Note that our definition does not exclude even numbers and does not require coprimality with the discriminant, which differs from the standard definition of Lucas pseudoprimes (which typically require odd numbers and $\gcd(n,2QD)=1$); this difference is discussed in Sections 3.3 and 9. Two endpoints are clarified upfront:

- **$m=2$**: $f_2=x^2-x-1$, $V_n$ are the Lucas numbers $L_n$, and $S_2$ consists of composite numbers satisfying $L_q\equiv1\pmod q$, referred to in the literature as Bruckman–Lucas pseudoprimes or Dickson pseudoprimes (with parameters $(P,Q)=(1,-1)$), OEIS A005845, with the first few terms $705,2465,2737,3745,4181,\dots$ [4, 13]. They are **not** Lucas pseudoprimes in the sense of Baillie–Wagstaff (whose condition is $U_{n-(D/n)}\equiv0\pmod n$, with smallest example 323) [1].
- **$m\to\infty$**: For a fixed composite number $q$, when $m\ge q$, Theorem 2.1 implies $V_q^{(m)}=2^q-1$, and condition (1.3) simplifies to $2^q\equiv2\pmod q$, meaning $q$ is a Fermat pseudoprime to base 2 (Poulet number, OEIS A001567).

Thus $\{S_m\}$ is a family of sets bridging Dickson pseudoprimes and Fermat pseudoprimes. The threshold theorem in Section 4 will show that for squarefree Poulet numbers, $m\ge q/p_{\min}$ is actually sufficient for membership.

From the perspective of primality testing, condition (1.3) is a family of primality tests parameterized by $m$: primes pass every level (Theorem 3.1), while composite numbers may pass individual levels (i.e., $m$-th order pseudoprimes), but Theorem 4.4 proves that composite numbers cannot pass all levels, and the failing level can be located: non-Poulet composites fail at levels $m\ge q$, while Poulet composites fail at level $m=q/r-1$ or $m=q/r-2$ ($r$ being any prime factor). Therefore, "passing all levels" is a necessary and sufficient condition for primality. It should be noted that this is not a practical algorithm competing with Miller–Rabin: pseudoprimes for single-level tests are sparse but existent (Section 8), whereas the computational effort required to check sufficiently many levels grows with $q$ itself. The contribution of this paper is the structural theory of this family of tests—thresholds, prime power backdoors, the dichotomy between finite and all levels—rather than a new fast primality test.

### 1.3 Summary of Main Results

| Result | Content | Location |
|---|---|---|
| Identity | $1\le n\le m\Rightarrow V_n=2^n-1$; $V_{m+1}=2^{m+1}-m-2$ | Theorem 2.1 |
| Prime Congruence | $V_p\equiv1\pmod p$, $V_{-p}\equiv-1\pmod p$ | Theorem 3.1 |
| Reduction Lemma | $V_{rt}\equiv V_t\pmod r$; squarefree primality test | Lemma 3.2, Corollary 3.3 |
| Threshold Theorem | Poulet number $q$ belongs to $S_m$ when $m\ge q/p_{\min}$ | Theorem 4.1 |
| Prime Power Criterion | $p^k\in S_m\iff V_{p^{k-1}}\equiv1\pmod{p^k}$ | Theorem 5.2 |
| Parity Classification | $V_n$ is always odd when $m$ is odd; $V_n$ is even $\iff(m+1)\mid n$ when $m$ is even | Theorem 3.5 |
| Non-existence for All Levels | No composite number belongs to every $S_m$ | Theorem 4.4 |
| Infinitude | $S_m$ is infinite for each level; composites simultaneously passing finite levels are infinite (citing Grantham) | Theorem 6.2 |
| Computation | Complete enumeration for $m=2,\dots,12$, $q<10^6$ | Section 8 |

---

## 2. Basic Identities

### 2.1 Mersenne Identities

The elementary symmetric functions of $f_m$ can be read directly from the coefficients:
$$e_k(\lambda_1,\dots,\lambda_m)=(-1)^{k+1}\qquad(1\le k\le m),\tag{2.1}$$
since comparing coefficients in $f_m(x)=\prod(x-\lambda_i)=x^m-e_1x^{m-1}+\cdots+(-1)^me_m$ and $x^m-x^{m-1}-\cdots-1$ yields this immediately.

**Theorem 2.1.** $V_0=m$; for $1\le n\le m$, $V_n=2^n-1$;
$V_{m+1}=2^{m+1}-m-2$.

*Proof.* Newton's identities for $1\le n\le m$ give
$$V_n-e_1V_{n-1}+e_2V_{n-2}-\cdots+(-1)^{n-1}e_{n-1}V_1+(-1)^n n e_n=0.$$
Substituting (2.1): $e_k=(-1)^{k+1}$ turns every term with coefficient $(-1)^{k}e_k$ into $-1$.
Rearranging yields
$$V_n=\sum_{j=1}^{n-1}V_j+n\qquad(1\le n\le m).\tag{2.2}$$
For $n=1$, the empty sum gives $V_1=1=2^1-1$;
if $V_j=2^j-1\ (j<n)$, then
$V_n=\sum_{j=1}^{n-1}(2^j-1)+n=(2^n-2)-(n-1)+n=2^n-1$. The induction is complete.
$V_0=\sum1=m$. Finally, by the recurrence relation (1.2),
$V_{m+1}=V_m+\cdots+V_1=(2^{m+1}-2)-m$. ∎

**Remark 2.2 (Relation to the Manuscript Proof).** The proof in the manuscript of 2005-09-29 uses
$W_M(n)=\sum r_i^n$ (root power sums of order $M$), the lemma
"$M>n\ge l\ge1\Rightarrow W_M(l)=W_n(l)$", and the diagonal recurrence
$W_{n+1}(n+1)=2W_n(n)+1$. This approach is correct:
in Newton's expansion, $W_M(l)$ only uses $e_1,\dots,e_l$,
and the $e_k$ of all orders are $(-1)^{k+1}$, hence independent of $M$;
the $+1$ in the diagonal recurrence comes from the exceptional value $W_M(0)=M$.
The proof above is a direct write-up of the same fact.

**Corollary 2.3.** Fix $n\ge1$. For $m\ge n$, $V_n^{(m)}=2^n-1$;
in particular, $\lim_{m\to\infty}V_n^{(m)}=2^n-1$.
Fix a composite $q$. For $m\ge q$, $q\in S_m\iff2^q\equiv2\pmod q$.

### 2.2 Generating Functions, Discriminants, and Squarefreeness

**Proposition 2.4.** $\displaystyle\sum_{n\ge0}V_nx^n=
\frac{m-(m-1)x-(m-2)x^2-\cdots-x^{m-1}}{1-x-x^2-\cdots-x^m}$.

*Proof.* $\sum_nV_nx^n=\sum_i\frac1{1-\lambda_ix}$.
Let $D(x)=\prod_i(1-\lambda_ix)=1-x-\cdots-x^m$ (by (2.1)),
then $\sum_i\frac1{1-\lambda_ix}=m-\frac{xD'(x)}{D(x)}$,
and the numerator is $mD-xD'=m-(m-1)x-\cdots-x^{m-1}$ (the $x^m$ terms cancel out). ∎

The discriminant has a closed form (a known formula cited by Luca [21]):
$$\mathrm{disc}(f_m)=(-1)^{\binom{m+1}{2}-1}\,
\frac{2^{m+1}m^m-(m+1)^{m+1}}{(m-1)^2}.\tag{2.3}$$
For example, $\mathrm{disc}(f_2)=5$, $\mathrm{disc}(f_3)=-44$,
$\mathrm{disc}(f_4)=-563$, $\mathrm{disc}(f_5)=2^4\cdot599$.
We only need squarefreeness, for which we give an elementary proof:

**Proposition 2.5.** $f_m$ has no multiple roots; $f_m$ and $f_k$ of distinct orders ($m\ne k$) share no common roots.
Consequently, any finite product $\prod_{m=2}^{M}f_m$ is also squarefree.

*Proof.* $(x-1)f_m(x)=x^{m+1}-2x^m+1=:g(x)$.
If $\lambda$ is a multiple root of $f_m$, then $\lambda\ne1$ ($f_m(1)=1-m\ne0$),
and $g(\lambda)=g'(\lambda)=0$.
$g'(x)=x^{m-1}\big((m+1)x-2m\big)$, $\lambda\ne0$ ($f_m(0)=-1$),
so $\lambda=\frac{2m}{m+1}$. Substituting into $g(\lambda)=0$ gives
$\lambda^m(2-\lambda)=1$, i.e., $\big(\frac{2m}{m+1}\big)^m=\frac{m+1}{2}$.
However, $\frac{2m}{m+1}\ge\frac43$, while $(\frac43)^m>\frac{m+1}{2}$ holds for $m\ge2$
by induction ($16/9>3/2$ for $m=2$; multiplying the left-hand side by $4/3$ at each step,
and the right-hand side by $\frac{m+2}{m+1}\le\frac43$), a contradiction.
If $\lambda$ is a common root of $f_m$ and $f_k$ ($m>k$),
then $\lambda^m(2-\lambda)=\lambda^k(2-\lambda)=1$ implies $\lambda^{m-k}=1$,
so $|\lambda|=1$ and $|2-\lambda|=|\lambda|^{-m}=1$,
which forces $\mathrm{Re}\lambda=1$, i.e., $\lambda=1$, contradicting $f_m(1)\ne0$. ∎

### 2.3 $U_n$ and Negative Indices in the Manuscript

The manuscript also defines
$$U_n=\frac12\sum_{i\ne j}\frac{\lambda_i^n-\lambda_j^n}{\lambda_i-\lambda_j}
=\sum_{i<j}h_{n-1}(\lambda_i,\lambda_j),\tag{2.4}$$
where $h_{n-1}$ is the complete homogeneous symmetric polynomial. $U_n$ is an integer, satisfies the same recurrence (1.2),
$U_0=0$, $U_1=\binom m2$, $U_2=m-1$;
when $m=2$, $U_n$ is the Fibonacci number $F_n$ (note that the manuscript original inverted the correspondence of $V,U$ with
Lucas/Fibonacci numbers, which is corrected here).
Expanding (2.4) further yields
$$U_n=\frac12\Big(\sum_{a=0}^{n-1}V_aV_{\,n-1-a}-nV_{n-1}\Big).\tag{2.5}$$
Unlike $V_n$, $U_p\bmod p$ has no uniform simple value:
it depends on the splitting type of $f_m\bmod p$ (the cycle structure of the Frobenius permutation of roots),
which is precisely why the Lucas pseudoprime theory uses $U_{n-(D/n)}$ rather than $U_n$ [1].
The main thread of this paper is $V_n$; $U_n$ is merely introduced here for completeness.

Negative indices: $\prod\lambda_i=(-1)^{m+1}$, and the determinant of the companion matrix is $\pm1$,
so $V_{-n}=\mathrm{tr}(A_m^{-n})$ are also integers,
and $V_{-1}=\sum\lambda_i^{-1}=e_{m-1}/e_m=-1$.

---

## 3. Frobenius Trace Congruences and Reduction

### 3.1 Prime Congruences

**Theorem 3.1.** For any prime $p$ and any $m$,
$V_p^{(m)}\equiv1\pmod p$ and $V_{-p}^{(m)}\equiv-1\pmod p$.

*Proof.* In characteristic $p$,
$\sum_i\lambda_i^p=\big(\sum_i\lambda_i\big)^p$.
The left-hand side is the integer $V_p$ modulo $p$, and the right-hand side is $V_1^p=1$.
The same holds for inverse roots: $\sum\lambda_i^{-1}=-1$. ∎

This is the common starting point of all Lehmer/Lucas pseudoprime theories:
for any monic polynomial with integer coefficients, the root power sums $s_n$ satisfy $s_p\equiv s_1\pmod p$
(the framework of Gurak [10] and Grantham [8];
for a popular exposition, see MathPages' symmetric pseudoprimes series).
The special feature of this paper is that $s_1=1$ and the first $m$ power sums are Mersenne numbers.

### 3.2 Reduction Lemma

**Lemma 3.2 (Reduction Lemma).** For a prime $r$ and any $m,t\ge1$:
$$V_{rt}^{(m)}\equiv V_t^{(m)}\pmod r.\tag{3.1}$$

*Proof.* In characteristic $r$,
$V_{rt}=\sum_i(\lambda_i^t)^r=\big(\sum_i\lambda_i^t\big)^r=V_t^r\equiv V_t\pmod r$,
where the last step is Fermat's Little Theorem ($V_t$ being an integer). ∎

**Corollary 3.3.** When $q$ is squarefree,
$$q\in S_m\iff V_{q/r}^{(m)}\equiv1\pmod r\ \ \text{for each prime factor }r\mid q.\tag{3.2}$$
(including $r=2$: in this case the condition is that $V_{q/2}$ is odd.)

*Proof.* The Chinese Remainder Theorem breaks $V_q\equiv1\pmod q$ into conditions modulo each $r$.
Then, by Lemma 3.2, $V_q=V_{r\cdot(q/r)}\equiv V_{q/r}\pmod r$. ∎

Corollary 3.3 is the pivot of the entire paper: it transforms the question of whether "$q$ passes the $m$-layer test"
into checking the power sum modulo $r$ at a smaller index $q/r$ for each prime factor $r$.
The Threshold Theorem (Section 4) is precisely the case where $m\ge q/r$ and this power sum becomes a Mersenne number.

**Lemma 3.4 (Generalized Reduction).** For a prime $r$, $a\ge1$, $s\ge1$, and any $m$:
$$V_{r^a s}^{(m)}\equiv V_{r^{a-1}s}^{(m)}\pmod{r^a}.\tag{3.3}$$

*Proof.* Using the closed-walk formula (5.2) from Section 5.1 (quoted here in advance,
with proof given in that section): $V_N=\sum_{d\mid N}dF_d(N/d)$,
where $F_d(e)=\sum_{[w]}w^e$ is the power sum of weights $w$ (integers) of primitive walks of length $d$.
Compare $N=r^as$ and $M=r^{a-1}s$.
The difference of terms for $d\mid M$ is $d\big(F_d(re)-F_d(e)\big)$, with $e=M/d$;
each $w^{re}-w^e$ is divisible by $r^{v_r(e)+1}$
(writing $e=r^vu$ and reducing to the single-variable congruence $b^{r^{v+1}}\equiv b^{r^v}\pmod{r^{v+1}}$,
see Section 5.1), and $v_r(d)+v_r(e)=v_r(M)\ge a-1$,
so this term's difference is divisible by $r^a$.
When $d\mid N$ but $d\nmid M$, we necessarily have $v_r(d)=a+v_r(s)\ge a$,
making the term itself divisible by $r^a$. Summing these up yields (3.3). ∎

When $a=1$, (3.3) reduces to Lemma 3.2; when $s=1$, it reduces to the Euler trace congruence (5.1).
It is a key tool for Theorem 4.4.

### 3.3 Parity

**Theorem 3.5.** (i) If $m$ is odd, $V_n$ is odd for all $n\ge1$.
(ii) If $m$ is even, $V_n$ is even if and only if $(m+1)\mid n$.

*Proof.* (i) $V_1,\dots,V_m$ are all odd (Theorem 2.1),
and the recurrence (1.2) is the sum of $m$ odd numbers; since $m$ is odd, it remains always odd.
(ii) Modulo 2, $f_m\equiv\frac{x^{m+1}+1}{x+1}$.
Since $m$ is even, $m+1$ is odd, and $x^{m+1}+1$ has no multiple roots in $\overline{\mathbb F}_2$.
The roots of $f_m$ are precisely all $(m+1)$-th roots of unity excluding $1$.
The sequence $a_n=\sum_{\zeta^{m+1}=1,\zeta\ne1}\zeta^n$ (in $\overline{\mathbb F}_2$)
satisfies the same recurrence and initial values as $V_n\bmod2$
($a_0=m\equiv0=V_0$, $a_1=\cdots=a_m=1$), so $V_n\equiv a_n\pmod2$.
On the other hand, $\sum_{\zeta^{m+1}=1}\zeta^n$ is $0$ when $(m+1)\nmid n$, and $m+1\equiv1$ when $(m+1)\mid n$.
Subtracting the contribution $1$ from $\zeta=1$ gives: when $(m+1)\nmid n$, $a_n=1$,
and when $(m+1)\mid n$, $a_n=0$. ∎

**Corollary 3.6.** If $q$ is even, $m$ is even, and $q\in S_m$, then $(m+1)\nmid q$.
In particular, $S_2$ contains no multiples of 3 ($L_n$ is even $\iff 3\mid n$, which is a special case of a well-known fact).

Even-order pseudoprimes do exist in computations (they are more frequent when $m$ is odd,
e.g., $42,84,910\in S_5$, $182\in S_3$), see Section 8.

---

## 4. Threshold Theorem: Early Passing of Poulet Numbers

Fix a composite number $q$, and denote $T_q=\{m\ge2:q\in S_m\}$.
Corollary 2.3 states that when $m\ge q$, $m\in T_q\iff q$ is a Poulet number.
The following theorem advances the threshold to $q/p_{\min}$.

**Theorem 4.1 (Threshold Theorem).** Let $q$ be a square-free base-2 Fermat pseudoprime, and
$p_{\min}$ be its smallest prime factor. Then $q\in S_m$ for all $m\ge q/p_{\min}$.

*Proof.* By Corollary 3.3, it suffices to prove $V_{q/r}^{(m)}\equiv1\pmod r$ for each prime factor $r\mid q$.
$r\ge p_{\min}$ gives $q/r\le q/p_{\min}\le m$,
so by Theorem 2.1, $V_{q/r}^{(m)}=2^{q/r}-1$ (as an integer equality).
Let $d=\mathrm{ord}_r(2)$ (since $q$ is odd, $r$ is odd, and the order is well-defined).
$q$ being a Fermat pseudoprime gives $2^{q-1}\equiv1\pmod r$, i.e., $d\mid q-1$;
Fermat's Little Theorem gives $d\mid r-1$.
Thus $q\equiv1\pmod d$ and $r\equiv1\pmod d$,
hence $q/r\equiv1\pmod d$, $2^{q/r}\equiv2\pmod r$, and
$V_{q/r}\equiv1\pmod r$.∎

**Example 4.2.** $q=341=11\cdot31$ is the smallest Poulet number,
and $q/p_{\min}=31$. Computation shows
$$T_{341}\cap[2,340]=\{11\}\cup[31,340],$$
meaning that the threshold $31$ is tight ($m=30$ does not pass),
whereas the extra passing at $m=11$ is a small-index coincidence:
modulo 31, $V_{11}^{(11)}=2^{11}-1=2047\equiv1\pmod{31}$;
modulo 11, $V_{31}^{(11)}\equiv V_{31}^{(11)}\bmod{11}$ is 1 by direct calculation.
Verifying one by one for the 14 smallest Poulet numbers
$341,561,645,1105,1387,1729,1905,2047,2465,2701,2821,3277,4033,4681$:
all pass when $q/p_{\min}\le m<q$, consistent with the theorem;
below the threshold, there are a few extra passing values of $m$ scattered around (e.g., $T_{561}$ has scattered points below 187),
whose structure is discussed in Open Problem 10.2.

**Remark 4.3 (Non-monotonicity).** There are no inclusion relations between $S_m$:
$25\in S_4$ but $V_{25}^{(5)}\equiv6\pmod{25}$, so $25\notin S_5$;
among $m=2,\dots,12$, $341$ passes only at $m=11$
($V_{341}^{(m)}\bmod341$ are successively
$199,133,280,331,135,223,112,227,207,1,156$).
The hierarchy is not "stronger higher up", but rather each level represents a different trace condition;
only for Poulet numbers do sufficiently large $m$ uniformly pass.

**Theorem 4.4 (Nonexistence of All-Level Pseudoprimes).** No composite number belongs to all $S_m\ (m\ge2)$.
In fact, for any composite number $q$ and any of its prime factors $r$, with $t=q/r$,
$q$ cannot simultaneously pass a level $m\ge q$ and the two levels $m=t-1,t-2$.

*Proof.* Suppose $q$ passes all $m\ge2$. By Corollary 2.3 ($m\ge q$),
$q$ is a Poulet number, and in particular $q$ is odd.
Take a prime factor $r\mid q$, and set $t=q/r\ge3$.
Lemma 3.2 gives $V_t^{(m)}\equiv V_q^{(m)}\equiv1\pmod r$ for all $m$.
Take $m=t-1\ge2$: by Theorem 2.1,
$V_t^{(t-1)}=V_{m+1}=2^{m+1}-m-2=2^t-t-1$.
On the other hand, $2^t\equiv2\pmod r$: set $d=\mathrm{ord}_r(2)$,
the Poulet condition modulo $r$ gives $d\mid q-1$, and Fermat's Little Theorem gives $d\mid r-1$,
so $q\equiv r\equiv1\pmod d$ and $\gcd(r,d)=1$,
whence $t=q/r\equiv1\pmod d$.
Substituting yields $2-t-1\equiv1\pmod r$, i.e., $r\mid t$, $r^2\mid q$.
Write $q=r^as$, $a\ge2$, $r\nmid s$, so $t=r^{a-1}s$.
Since $q=9$ is not a Poulet number, $t\ge4$ ($t=3$ corresponds only to $q=9$).
The generalized reduction lemma (Lemma 3.4) gives the stronger congruence
$V_t^{(m)}\equiv V_q^{(m)}\equiv1\pmod{r^a}$ for all $m$.
Take $m=t-1$ and $m=t-2$ (both $\ge2$). Using
$V_{m+1}=2^{m+1}-m-2$ and
$V_{m+2}=V_{m+1}+\cdots+V_2=2^{m+2}-2m-5$, we get
$$2^t-t-1\equiv1\pmod{r^a},\qquad 2^t-2t-1\equiv1\pmod{r^a}.$$
Subtracting the two equations yields $t\equiv0\pmod{r^a}$,
which contradicts $v_r(t)=a-1$.∎

Note: The proof uses only three levels—one level with $m\ge q$ (forcing $q$ to be a Poulet number)
and the two levels $m=t-1,t-2$. Simultaneous passing for finitely many levels is guaranteed to hold for infinitely many numbers by Theorem 6.2;
thus the boundary of "finitely many levels are possible, but all levels are impossible" is sharp.

**Corollary 4.5 (Primality Criterion).** An integer $q>1$ is prime if and only if
$V_q^{(m)}\equiv1\pmod q$ holds for all $m\ge2$.
The failing levels of a composite number can be located: when $q$ is not a Poulet number, any level $m\ge q$ fails;
when $q$ is a Poulet number, for any prime factor $r$,
at least one of the two levels $m=q/r-1$ and $m=q/r-2$ fails.

In contrast, a fixed finite set of levels is never sufficient:
for any finite set $\mathcal M\subset\{2,3,\dots\}$,
Theorem 6.2 yields infinitely many composite numbers that simultaneously pass every level in $\mathcal M$.
Therefore, a primality criterion essentially requires infinitely many levels (or a set of levels growing with $q$,
such as $m=q$ together with $2\le m\le q/3$, or three levels $m\ge q$, $m=q/r-1$, $m=q/r-2$ when a prime factor $r$ is known);
no finite combination of levels independent of $q$ can test primality.
This contrasts with the Fermat test: Carmichael numbers pass for all bases,
whereas in the level test no number passes for all levels, but any finite combination of levels has infinitely many pseudoprimes.

---

## 5. Prime Powers and Euler Trace Congruences

### 5.1 Elementary Proof of Euler Trace Congruences

**Theorem 5.1 (Euler Trace Congruence).** For any integer matrix $A$, prime $p$, and $k\ge1$:
$$\mathrm{tr}\big(A^{p^k}\big)\equiv\mathrm{tr}\big(A^{p^{k-1}}\big)\pmod{p^k}.\tag{5.1}$$
More generally, the trace sequence $a_n=\mathrm{tr}(A^n)$ satisfies the Gauss congruence
$\sum_{d\mid n}\mu(n/d)a_d\equiv0\pmod n$.

This is a known result: Arnold originally posed it as a conjecture,
and it is a standard fact from the perspective of Witt vectors (ghost components) [2];
for the history and a survey of the matrix version of Euler congruences, see Zarelua [29] et al.
Below we present an elementary proof via counting closed walk orbits, which simultaneously proves the Gauss congruence.

*Proof.* We first prove a single-variable lemma: an integer $a$ satisfies
$a^{p^t}\equiv a^{p^{t-1}}\pmod{p^t}$ ($t\ge1$).
The case $t=1$ is Fermat's Little Theorem; the induction step uses
$x\equiv y\pmod{p^{t-1}}\Rightarrow x^p\equiv y^p\pmod{p^t}$
(binomial expansion: $p x^{p-1}(x-y)$ is divisible by $p^t$,
$(x-y)^p$ is divisible by $p^{p(t-1)}$, and $p(t-1)\ge t$),
setting $x=a^{p^{t-1}},y=a^{p^{t-2}}$.

$\mathrm{tr}(A^n)=\sum_{i_1,\dots,i_n}a_{i_1i_2}\cdots a_{i_ni_1}$
is the weight sum of closed walks of length $n$. The cyclic shift group $C_n$ acts on the walks,
walks in the same orbit have equal weight, and the orbit size equals the minimal period $d\mid n$ of the walk.
A walk with period exactly $d$ is obtained by repeating a primitive walk of length $d$ $n/d$ times,
with weight $w^{n/d}$ ($w$ is the integer weight of the primitive block).
Grouping by rotation equivalence classes $[w]$ of primitive walks gives:
$$\mathrm{tr}(A^n)=\sum_{d\mid n}\ d\sum_{[w]\text{ primitive},\,|w|=d} w^{n/d}.\tag{5.2}$$
The Gauss congruence follows from this via Möbius inversion
($\sum_{d\mid n}\mu(n/d)\mathrm{tr}(A^d)
=n\sum_{[w]\text{ primitive},|w|=n}w$).
Taking the difference of (5.2) for $n=p^k$ and $n=p^{k-1}$:
the contribution of levels with period $p^j\ (j<k)$ is
$p^j\sum\big(w^{p^{k-j}}-w^{p^{k-1-j}}\big)$,
where the expression inside the parentheses is divisible by $p^{k-j}$ by the single-variable lemma, which becomes divisible by $p^k$ after multiplying by $p^j$;
the contribution of the level with period $p^k$ is $p^k\sum w$. Summing them yields (5.1).∎

### 5.2 Prime Power Criterion

**Theorem 5.2.** For a prime $p$ and $k\ge2$:
$$p^k\in S_m\iff V_{p^{k-1}}^{(m)}\equiv1\pmod{p^k}.\tag{5.3}$$
In particular, $p^2\in S_m\iff V_p^{(m)}\equiv1\pmod{p^2}$.

*Proof.* Since $V_n=\mathrm{tr}(A_m^n)$,
Theorem 5.1 gives $V_{p^k}\equiv V_{p^{k-1}}\pmod{p^k}$,
while the definition of $p^k\in S_m$ is $V_{p^k}\equiv1\pmod{p^k}$.∎

Thus, whether a prime square enters $S_m$ is completely determined by a Wieferich-type condition:
whether the prime congruence $V_p\equiv1\pmod p$ (Theorem 3.1) lifts to modulo $p^2$.
When $m=2$, $L_p\equiv1\pmod{p^2}$ is precisely the equivalent definition of **Wall–Sun–Sun primes**
(Fibonacci–Wieferich primes),
for which not a single example has been found to date, and search has ruled out primes below $2^{64}$ [18, 19];
this explains why there are no prime squares in $S_2$ (the smallest element 705 is square-free).
When $m\ge3$, such primes do actually exist. Computing for $p<5000$ yields the primes satisfying $V_p^{(m)}\equiv1\pmod{p^2}$:

| $m$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $p$ | None | 233 | 5,7,13,37 | 11,19 | 29,47 | 13,1319 | None | 17,23,1307 | 137 | None | 4051 |

Note that for $m=3$, $p=233$ is an example for the trace condition $V_p^{(3)}\equiv1\pmod{p^2}$,
which is not the same concept as the tribonacci–Wieferich primes defined via the period of the Tribonacci sequence in the literature.
This table explains the distribution of prime powers in the enumeration in Section 8:
$233^2=54289\in S_3$; the initial sequence in $S_4$
$25,49,125,169,343,1369$ all come from $p=5,7,13,37$
($125=5^3,343=7^3$ additionally require $V_{p^2}\equiv1\pmod{p^3}$, which also holds);
$121,361\in S_5$; $841,2209\in S_6$; $169\in S_7$; $289,529\in S_9$;
$18769=137^2\in S_{10}$.
The "prime power backdoor" for $m=4$ is thus fully accounted for:
it is not that $S_4$ itself is weak, but rather that $V_p^{(4)}\bmod p^2$ is abnormally often 1 at small primes.
For $m=8$, there are no such primes for $p<5000$, echoing the fact that it has only 2 elements below $10^6$.

**Remark 5.3.** Theorem 5.1 holds only for prime power indices;
for a composite $q$, in general $V_{q^k}\equiv V_{q^{k-1}}\pmod{q^k}$ does not hold
(counterexample: when $m=3,q=182$, $V_q\not\equiv V_{q^2}\pmod{q^2}$).
Hence $q\in S_m\nRightarrow q^2\in S_m$,
such as $705\in S_2$ while $705^2\notin S_2$.
This contrasts with Bruckman's lifting theorem:
a Dickson pseudoprime $q$ with $\gcd(q,6)=1$ makes $L_q$ still a Dickson pseudoprime [4],
which Somer–Křížek generalized to general second-order Lucas sequences [14];
for whether higher-order cases have a similar lifting, see Open Problem 10.4.

## 6. Infinitude

Are the sets $S_m$ infinite for each $m$? For $m=2$, Lehmer (1964) and Bruckman (1994) gave elementary constructions (via the lifting $q\mapsto L_q$) [4]; the limit $m\to\infty$ corresponds to the infinitude of Poulet numbers (the trivial construction of Fermat pseudoprimes). The intermediate layers lack elementary constructions, but much deeper general theorems are available.

**Theorem 6.1 (Grantham [9]).** Let $f\in\mathbb Z[x]$ be monic and squarefree. Then there are infinitely many Frobenius pseudoprimes (with respect to $f$). Its proof actually constructs infinitely many Carmichael numbers $q$ such that $f\bmod r$ splits completely for every prime factor $r\mid q$ (Carmichael–Frobenius numbers), with the counting function $\gg x^{c}$ ($c>0$ depends on the splitting field of $f$).

Background: Alford, Granville, and Pomerance proved that Carmichael numbers are infinite [3]; Grantham strengthened the construction by requiring prime factors to split completely in a preassigned number field, using zero-density estimates for Hecke $L$-functions, thereby resolving the 1982 conjecture of Adams and Shanks on the infinitude of Perrin pseudoprimes [9].

**Theorem 6.2.** For every fixed $m\ge2$, $S_m$ is infinite; more strongly, for any $M$, the set of composite numbers simultaneously belonging to $S_2\cap S_3\cap\cdots\cap S_M$ is infinite.

*Proof.* Apply Theorem 6.1 to $f=f_m$ (Proposition 2.5: $f_m$ is squarefree), choosing a Carmichael number $q$ such that $f_m\bmod r$ splits completely for every prime factor $r\mid q$. Carmichael numbers are squarefree and satisfy the Korselt condition $r-1\mid q-1$. The roots of $f_m$ modulo $r$ all lie in $\mathbb F_r$ and are non-zero ($f_m(0)=-1$), so every root $\lambda$ satisfies $\lambda^{q}=\lambda$ (since $\lambda^{r-1}=1$ and $r-1\mid q-1$). Consequently, $V_q=\sum\lambda_i^q=\sum\lambda_i=1$ holds in $\mathbb F_r$, which means $V_q\equiv1\pmod r$ holds for every $r\mid q$. The Chinese Remainder Theorem then yields $V_q\equiv1\pmod q$, so $q\in S_m$. For finite layers simultaneously: applying the same argument to $F=\prod_{m=2}^{M}f_m$, the polynomial $F$ is squarefree (Proposition 2.5), and every $f_m$ splits completely at the completely splitting prime factors. $\blacksquare$

**Remark 6.3.** The $q$ in Theorem 6.2 is a Carmichael number, odd, and squarefree, which is completely different from the small elements enumerated in Section 8 (which are mostly even, prime powers, or numbers with small smooth factors). The infinitude is guaranteed by analytic number theory, but the constructed examples are huge and do not explain the existence of small elements. Conversely, small elements (such as $42\in S_5$) arise from coincidences of local congruences and do not yield an infinite family. Whether an elementary construction exists between these two routes is posed as Open Problem 10.4.

In contrast, there is no composite number that passes all $m\ge2$ simultaneously (Theorem 4.4), even though each finite-layer intersection $S_2\cap\cdots\cap S_M$ is infinite. The smallest double candidate $2465$ (being both a Poulet number and a Dickson pseudoprime) already fails at $m=3$, which is consistent with the proof mechanism of Theorem 4.4: for $r=5$, $t=493$, and the layers $m=492$ and $491$ cannot pass simultaneously.

---

## 7. Strong Versions: Symmetric and Restricted Pseudoprimes

The trace condition (1.3) uses only a single elementary symmetric polynomial. There are two natural strengthenings:

**Definition 7.1 (Strong $m$-pseudoprimes / Symmetric pseudoprimes).** A composite number $q$ is called a strong $m$-pseudoprime if for all $j=1,\dots,m$,
$$e_j(\lambda_1^q,\dots,\lambda_m^q)\equiv e_j(\lambda_1,\dots,\lambda_m)\pmod q,\tag{7.1}$$
For $j=1$, this reduces to (1.3), so strong implies weak. Condition (7.1) implies $f_m(x^q)\equiv0\pmod{(q,f_m(x))}$: indeed, the coefficients of the polynomial with roots $\lambda_i^q$ are congruent modulo $q$ to those of $f_m$, and this polynomial is divisible by $f_m(x)$ at $x^q$ (since it vanishes at each $\lambda_i$, and $f_m$ is separable). Such conditions are termed symmetric pseudoprimes (with respect to a polynomial $f$) in the literature; their systematic definition traces back to Szekeres's higher-order pseudoprimes in 1996 [25] (Grantham proved that Frobenius pseudoprimes imply pseudoprimes in the senses of Szekeres and Gurak). This is a common strengthening direction of Gurak's theory of higher-order linear recurrence pseudoprimes [10] and Grantham's Frobenius pseudoprimes [8]; Grantham's definition additionally includes splitting type and Jacobi symbol conditions, which in the quadratic case are equivalent to the simultaneous satisfaction of the Lucas and Dickson conditions [8, 13].

For $m=2$, strong and weak are equivalent (for odd numbers): $e_2(\lambda^q,\mu^q)=(\lambda\mu)^q=(-1)^q=-1=e_2(\lambda,\mu)$, so odd Dickson pseudoprimes are automatically symmetric pseudoprimes, with the smallest being $705$. For $m\ge3$, however, they diverge drastically: we tested the condition $f_m(x^q)\equiv0\pmod{(q,f_m)}$ (which is implied by the strong condition) for composite numbers $q$, and for $q<2\times10^5$ when $m=3,4$ and $q<10^5$ when $m=5$, not a single example was found, whereas several weak pseudoprimes exist in the same ranges. The smallest strong $m$-pseudoprime ($m\ge3$) is unknown, see Open Problem 10.3. By comparison, the smallest symmetric pseudoprime for the Perrin polynomial $x^3-x-1$ is $27664033$, while its smallest weak (Perrin) pseudoprime is $271441$ [6, 7].

**Definition 7.2 (Restricted $m$-pseudoprimes).** A composite number $q$ is called a restricted $m$-pseudoprime if it satisfies both $V_q\equiv1\pmod q$ and $V_{-q}\equiv-1\pmod q$ (analogous to Adams and Shanks's restricted Perrin pseudoprimes [6]). Prime numbers satisfy both equations (Theorem 3.1). Calculations show that the restricted condition is much stronger: the first few elements of $S_3$, namely $182, 25201, 54289, 63618, 804055$, all fail the second equation; in $S_4$, $49$ satisfies it ($V_{-49}\equiv-1\pmod{49}$), whereas $25, 125, 493$ do not.

---

## 8. Computational Results

### 8.1 Method

For each composite number $q<N$, we compute $V_q^{(m)}\bmod q$ directly using binary powering for linear recurrences (polynomial multiplication modulo $f_m$, requiring $O(m^2\log q)$ modular multiplications). Implemented in C (`search.c`), the results were independently cross-verified with a Python implementation and via companion matrix traces on a small range. The results for $m=2$ match OEIS A005845 term by term, and the odd parts for $m=3,8$ were re-checked up to the bound $2\times10^6$.

### 8.2 Complete Enumeration Below $10^6$

| $m$ | Count | Elements of $S_m\cap[4,10^6)$ |
|---|---|---|
| 2 | 86 | 705, 2465, 2737, 3745, 4181, 5777, 6721, 10877, 13201, 15251, … (A005845) |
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

Observations (all computational facts, not theorems):

1. **Sparsity**: For $m\ge3$, each layer below $10^6$ contains only single-digit to low double-digit numbers of elements, which is far fewer than the 86 elements for $m=2$ and the hundreds of Poulet numbers. The trace condition becomes stronger as the degree increases, but Theorem 6.2 guarantees that each layer remains infinite—examples mostly appear among Carmichael–Frobenius numbers much larger than $10^6$.
2. **Prime-power backdoor**: Many small elements for $m=4, 5, 6, 7, 9, 10$ are prime powers, all of which are explained by Wieferich-type primes in Section 5.2.
3. **Smooth-number coincidences**: Elements for $m=7$ are mostly $3,7$-smooth numbers ($567=3^4\cdot7$, $1701=3^5\cdot7$, $11907=3^5\cdot7^2$, $137781=3^9\cdot7$); even elements for $m=5$ mostly contain factors $2, 3, 7$; $45\in S_{10}\cap S_{12}$. A systematic explanation for such local congruence coincidences involving small factors is currently lacking, see Open Problem 10.5.
4. **Smallest odd elements**: For $m=3$, it is $25201=11\cdot29\cdot79$; for $m=8$, it is $192691=233\cdot827$ (which is the only odd element below $2\times10^6$). If one requires odd, squarefree numbers coprime to the discriminant (standard pseudoprime conventions), the smallest elements in each layer become significantly larger, which is why the caliber must be stated when comparing with literature definitions.

### 8.3 Heuristics

For a random composite number $q$, assuming $V_q\bmod q$ is approximately uniform, the passing probability is about $1/q$, and the sum $\sum_{q<x}1/q\sim\log\log x$ is compatible with the single-digit counts below $10^6$. However, local deviations from prime powers and smooth numbers make the small-range counts higher than this heuristic suggests. Rigorous lower bounds for the counting function are currently limited to $\gg x^{c_m}$ given by Theorem 6.1 (with $c_m$ very small), while upper bounds and asymptotics are both unknown. Fiori and Shallue's work on the average number of liars for quadratic Frobenius pseudoprimes [12] represents rigorous results in a neighboring direction; the corresponding theory for higher-order trace conditions does not yet exist.

### 8.4 Which Layer is Stronger for Primality Testing?

Measured by three indicators: the number of pseudoprimes below $10^6$ (fewer is stronger), the smallest odd squarefree pseudoprime (larger is stronger), and the single-layer computational cost $O(m^2\log q)$:

| $m$ | Count | Smallest odd squarefree element | Comments |
|---|---|---|---|
| 2 | 86 | 705 | Dickson layer, weakest (245 Poulet numbers) |
| 3 | 7 | 25201 | Strong layer with the lowest cost |
| 4 | 11 | 493 | Burdened by prime-power backdoors ($p=5, 7, 13, 37$) |
| 5 | 13 | 6751 | Most elements |
| 6 | 7 | 39035 | |
| 7 | 9 | 242839 | Small elements mostly $3,7$-smooth numbers |
| 8 | 2 | 192691 | Strongest single layer |
| 9 | 7 | 49495 | |
| 10 | 8 | 2769 | Prime-power backdoor ($p=137$) |
| 11 | 7 | 341 | Contains the smallest Poulet number 341 |
| 12 | 6 | 328605 | Second fewest elements, but contains small smooth elements 45, 186 |

The jump in strength when combining layers is even more pronounced: below $10^6$, $S_2\cap S_m=\varnothing$ holds for all $3\le m\le12$, and the intersection of the vast majority of layer pairs is empty; the only non-empty intersections are $S_4\cap S_7=\{169\}$, $S_6\cap S_{10}\cap S_{12}=\{186\}$, and $S_{10}\cap S_{12}=\{45, 186\}$. The same holds when combined with the Fermat layer: among the 245 Poulet numbers, none belong to $S_m$ ($m=3,\dots,10,12$), and only 341 belongs to $S_{11}$. In other words, below $10^6$, a "Base-2 Fermat test + $m=3$ layer test" or a "Dickson test + any $m\ge3$ layer test" already forms a deterministic primality criterion.

Combining cost and strength: $m=3$ offers the best cost-effectiveness as a single layer (7 pseudoprimes, lowest cost); $m=8$ is the strongest single layer (2 pseudoprimes, with no Wieferich-type primes for $p<5000$, sharing the absence of prime-power backdoors with $m=2, 11$), but its cost is about $(8/3)^2\approx 7$ times that of $m=3$. It must be emphasized that the sample size is small: the single-digit counts per layer are governed by the accidental distribution of small-factor smooth numbers and Wieferich-type primes, and whether the lead of $m=8$ holds over a larger range requires verification through larger-scale enumerations. This is not on the same scale as the Baillie–PSW determinism below $2^{64}$ [11, 17]; the layer tests in this paper are positioned as structural theory rather than practical competitors.

---

## 9. Literature Review and Positioning

We conducted multiple rounds of searches combining tribonacci / tetranacci / k-bonacci / multinacci with terms such as pseudoprime, power sum, trace, and companion matrix, and cross-checked with the OEIS. Our primary conclusion is:
**No systematic research on the condition $V_q^{(m)}\equiv1\pmod q$ for $m\ge3$ has been found**;
the $m=3$ sequence itself appears in the OEIS as A371805 (Ferreol, 2024, where the terms are called tribonacci pseudoprimes) and agrees term by term with our enumeration, while no OEIS sequence was found for $m\ge4$;
nor has the hierarchical perspective of the manuscript (fixing $q$ while varying $m$, interpolating between Dickson and Fermat) appeared in the literature reviewed. The closest existing theories are detailed below, with their relationships explained one by one.

### 9.1 Second-Order Theory: Lucas, Dickson, Bruckman

The pseudoprime theory for Lucas sequences $U_n(P,Q),V_n(P,Q)$ was systematized by Baillie–Wagstaff [1]: standard Lucas pseudoprimes use $U_{n-(D/n)}\equiv0\pmod n$; the parallel condition of type $V_n\equiv P\pmod n$ is termed Dickson pseudoprimes (the terminology traces back to the work of Müller–Oswald in 1991 on Dickson pseudoprimes and primality tests [26]; for a modern compilation, see Somer–Křížek [13, 14]).
Our $S_2$ corresponds precisely to Dickson pseudoprimes for $(P,Q)=(1,-1)$ (though without requiring oddness; by Corollary 3.6, it is automatically coprime to 3, and no even numbers appear in the enumeration).
Bruckman proved that Dickson pseudoprimes are infinitely many and possess a lifting property $q\mapsto L_q$ [4];
Lehmer proved in 1964 that Fibonacci pseudoprimes are infinite [27],
and Kiss–Phong–Lieuwens proved in 1986 that the set of numbers which are simultaneously Fibonacci and Lucas pseudoprimes is infinite [28].
The Baillie–PSW test (strong Fermat base 2 + strong Lucas) has no known counterexamples to date, with none found up to $2^{64}$ [11, 17];
note that it does not use the Dickson condition,
though the enhanced version by Baillie–Fiori–Wagstaff incorporates the Lucas-$V$ condition [11],
which shares the same origin as the trace condition in this paper.

### 9.2 Third-Order Theory: Perrin and Adams–Shanks

The row $r_4=r_2+r_3$ in the third-order table of the manuscript corresponds precisely to the Perrin sequence
(the root power sums of $x^3-x-1$, $3,0,2,3,2,5,5,7,10,\dots$).
Perrin pseudoprimes ($n\mid P(n)$) were studied in depth by Adams–Shanks [6],
with the smallest being $271441=521^2$ and a total of 17 below $10^9$ (OEIS A013998);
Grantham proved their infinitude [9].
Our $m=3$ case arises from another cubic polynomial, $x^3-x^2-x-1$ (Tribonacci),
with the condition $V_q\equiv1$ rather than $q\mid V_q$ (since $V_1=1\ne0$);
both belong to "root power sum trace conditions," but differ in polynomials and constants,
with a stark difference in enumeration ($7$ elements for $S_3$ below $10^6$, versus $2$ Perrin pseudoprimes below $10^6$, though the smallest squarefree odd example for the latter is much larger).

### 9.3 Higher-Order General Theory: Gurak, Szekeres, Symmetric Pseudoprimes

Gurak [10] established a general theory of linear recurrence pseudoprimes of higher order,
characterized using signatures in splitting fields;
Szekeres also has work on higher-order pseudoprimes.
Grantham [8] unified Lucas, Perrin, and other sequences into Frobenius pseudoprimes:
the splitting type modulo $n$ and the Frobenius condition simultaneously mimic prime numbers.
The strong version in this paper (Definition 7.1) is a special case of symmetric pseudoprimes;
the weak version retains only the trace as a single symmetric function,
making it weaker than the conditions of both Gurak and Grantham—which explains why it still possesses small examples for $m\ge3$, whereas the strong version has no examples below $2\times10^5$.
Fiori–Shallue [12] and subsequent works study the counting and average number of liars for Frobenius pseudoprimes,
representing modern progress in this direction.

### 9.4 Easily Confused "Level k"

The generalized Lucas pseudoprimality of level $k$ by Andrica–Bagdasar et al. [15, 16]
refers to a hierarchy of index multiples within second-order Lucas sequences
(with conditions of the form $n\mid F_{kn-(5/n)}-F_{k-1}$),
which is distinct from the "polynomial degree hierarchy" of this paper and must be distinguished when citing.

### 9.5 The k-bonacci Polynomials Themselves

The root distribution of $f_m$ (Pisot numbers, with remaining roots inside the unit circle), irreducibility,
and the closed-form discriminant (2.3) are all known results [21];
Parks–Wills [23] reviewed the history and summation formulas of k-bonacci numbers.
The identity $V_n=2^n-1\ (n\le m)$ is a direct corollary of Newton's sums;
we have not found a separate source for it in the literature and it should be regarded as an elementary fact of k-bonacci theory.
The manuscript independently derived it in 2005 and used it to define a hierarchy of pseudoprimes,
where the novelty lies in the hierarchical perspective and threshold phenomena, rather than the identity itself.

### 9.6 Manuscript's $p^{p-1}$ Numerical Values

The values repeatedly computed in the manuscript, such as $p^{p-1}-\frac{p^{p-1}-1}{p-1}$, equal $f_{p-1}(p)$
(OEIS A083070: $5,469,98041,23343682141,\dots$).
We tested the conjecture of using it (or its factors) to construct elements of $S_{p-1}$:
for $p=5,11,13$, $q=f_{p-1}(p)$ fails to satisfy $V_q^{(p-1)}\equiv1\pmod q$,
disproving the construction; nor does this quantity possess any special primality significance in the literature.

---

## 10. Open Problems

**10.1 Minimum Examples at Finite Levels.** Theorem 4.4 rules out passing all levels simultaneously,
and Theorem 6.2 guarantees that the number of elements passing any finite level simultaneously is infinite,
yet the constructed examples are gigantic. Given $M$,
what is the size of the smallest element in $S_2\cap\cdots\cap S_M$?
For $M=3$, there are no examples below $10^6$ ($S_2\cap S_3$ is empty in the enumeration tables);
its exact minimum and growth rate remain unknown.

**10.2 Structure of $T_q$ Below Threshold.** For a Poulet number $q$,
what is the characterization of $\{m<q/p_{\min}:q\in S_m\}$?
$T_{341}$ contains the factor levels of $11=q/p_{\min}$,
while $T_{561}$ exhibits scattered points below the threshold. Is this related to the splitting type of $f_m\bmod r$ at the prime factors $r$ of $q$?

**10.3 Minimum Strong $m$-th Pseudoprimes.** What is the size of the smallest strong (symmetric) examples for $m\ge3$?
For $m=3,4$, examples below $2\times10^5$ have been ruled out.
Grantham's Carmichael–Frobenius numbers are simultaneously strong examples,
but they are gigantic; searching for small examples requires filtering by splitting type rather than testing individually.

**10.4 Elementary Infinite Constructions and Lifting.** Can one construct infinitely many elements of $S_m$ for a fixed $m\ge3$ without resorting to analytic number theory?
When $q\in S_m$, does there exist a Bruckman-type lifting (where a certain number formed by $V$ remains in $S_m$)?

**10.5 Explanation of Smooth Small Elements.** From which local congruencies do the $3,7$-smooth elements for $m=7$
and the $2,3,7$-type elements for $m=5$ originate?
For a prime power $p^k$, the condition $V_{p^k}\equiv1\pmod{p^k}$
simplifies via Theorem 5.2 to $V_{p^{k-1}}\equiv1\pmod{p^k}$;
the periodic structure of $V_n\bmod p^k$ when $p\mid m+1$ or when $p$ is small deserves classification.

**10.6 Distribution of Wieferich-type Primes.** Is the set $\{p:V_p^{(m)}\equiv1\pmod{p^2}\}$ infinite for each $m$?
The case $m=2$ is the Wall–Sun–Sun problem (where even existence is unknown);
do the unusually dense small primes ($5,7,13,37$) for $m=4$ have an algebraic cause,
or are they small-sample coincidences? A closed-form expression for $V_p^{(4)}\bmod p^2$ serves as a concrete starting point.

**10.7 Enumeration.** What is the order of magnitude of $|S_m\cap[1,x]|$?
The lower bound $\gg x^{c_m}$ comes from Grantham;
the huge gap between the heuristic $\sim\log\log x$ and the lower bound
suggests that Carmichael–Frobenius-type elements are far more abundant than predicted by random models,
or that the heuristics require correction based on splitting types.

---

## Acknowledgments and AI-use disclosure

The layered pseudoprime idea, the identity $V_n=2^n-1$ for $1\le n\le m$,
and the manuscript proof dated September 29, 2005 are the author's.
The elaboration of the theory in this article — the threshold theorem,
the generalized reduction lemma, the nonexistence of composites passing
all layers, the enumeration, and the literature verification — was carried
out with substantial assistance from Muse (Meta AI), with additional
literature searches by DeepSeek and WorkBuddy (Hy4 flash).
All statements were checked by the author, who takes full responsibility
for the contents of this article.

---

## References

[1] R. Baillie and S. S. Wagstaff, Jr., Lucas pseudoprimes,
*Mathematics of Computation* 35 (1980), no. 152, 1391–1417.

[2] G. Almkvist, Integrity of ghosts, arXiv:math/0612443 (2006).
(Gauss/Euler congruences of trace sequences and Witt vector ghost components.)

[3] W. R. Alford, A. Granville and C. Pomerance,
There are infinitely many Carmichael numbers,
*Annals of Mathematics* (2) 139 (1994), no. 3, 703–722.

[4] P. S. Bruckman, On the infinitude of Lucas pseudoprimes,
*The Fibonacci Quarterly* 32 (1994), no. 2, 153–154.
(Pseudoprimes of the type $L_n\equiv1\pmod n$ and the lifting $q\mapsto L_q$.)

[5] R. Crandall and C. Pomerance, *Prime Numbers: A Computational Perspective*,
2nd ed., Springer, 2005. (Review of Frobenius tests and Perrin pseudoprimes.)

[6] W. W. Adams and D. Shanks, Strong primality tests that are not sufficient,
*Mathematics of Computation* 39 (1982), 255–300.

[7] W. W. Adams, Characterizing pseudoprimes for third-order linear recurrences,
*Mathematics of Computation* 48 (1987), 1–15.

[8] J. Grantham, Frobenius pseudoprimes,
*Mathematics of Computation* 70 (2001), 873–891. arXiv:1903.06820.

[9] J. Grantham, There are infinitely many Perrin pseudoprimes,
*Journal of Number Theory* 130 (2010), no. 5, 1117–1128. arXiv:1903.06825.
(Theorem 2.1: Any monic squarefree polynomial has infinitely many Frobenius pseudoprimes;
constructed as Carmichael–Frobenius numbers.)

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
(Complete enumeration of base 2 pseudoprimes below $2^{64}$, CECM, Simon Fraser University);
The absence of Baillie–PSW counterexamples below $2^{64}$ is derived from this and independently verified, see the review in [11].

[18] R. J. McIntosh and E. L. Roettger,
A search for Fibonacci–Wieferich and Wolstenholme primes,
*Mathematics of Computation* 76 (2007), 2087–2094.

[19] Wall–Sun–Sun prime, Wikipedia and PrimeGrid search records:
No known examples, search exhausted up to $2^{64}$ (completed in 2022).

[20] OEIS Foundation, The On-Line Encyclopedia of Integer Sequences:
A001567 (Poulet numbers), A001608 (Perrin numbers), A005845 (Bruckman–Lucas pseudoprimes),
A013998 (Perrin pseudoprimes), A083070, A212424 (Frobenius $(1,-1)$ pseudoprimes), A371805 (tribonacci pseudoprimes, i.e. $S_3$ in this paper, R. Ferreol, 2024).

[21] F. Luca, On the discriminant of the $k$-generalized Fibonacci polynomial,
*The Fibonacci Quarterly* 59 (2021), no. 4, 298–307;
Sequel *ibid.* 62 (2024), no. 3, 193–200. (Discriminant formulas, root distribution.)

[22] E. P. Miles, Jr., Generalized Fibonacci numbers and associated matrices,
*American Mathematical Monthly* 67 (1960), 745–752.

[23] H. R. Parks and D. C. Wills, Sums of $k$-bonacci numbers,
*The Fibonacci Quarterly* 61 (2023), no. 2, 129–134. arXiv:2208.01224.
(History of $k$-bonacci terminology: Miles 1960, Hoggatt–Bicknell 1973.)

[24] Symmetric pseudoprimes, MathPages (K. S. Brown):
Basic propositions on symmetric pseudoprimes;
Symmetric pseudoprimes relative to selected polynomials.
(Definition of symmetric pseudoprimes and small examples, such as the minimum symmetric pseudoprime for the Perrin polynomial being 27664033.)


[25] G. Szekeres, Higher order pseudoprimes in primality testing,
in *Combinatorics, Paul Erdős is eighty*, vol. 2, János Bolyai Math. Soc.,
Budapest, 1996, 451–458. (Origin of the symmetric pseudoprime-type definition, see citation in Grantham [8].)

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

## Appendix A. Correspondence Between the Manuscript and This Article

| Manuscript (2005) | This Article |
|---|---|
| $V_n=2^n-1\ (1\le n\le m)$ and the proof of 2005-09-29 | Theorem 2.1, Remark 2.2 |
| Mersenne limit as $m\to\infty$ | Corollary 2.3 |
| $V_p\equiv1\pmod p$, definition of $m$-th order pseudoprimes | Theorem 3.1, Definition 1.1 |
| $m=2$ Lucas, $U_n$ Fibonacci | Section 1.2, Section 2.3 (CORRECTED correspondence) |
| Power sum expansions for third order $a,b,c$ | Special case of Newton's sums; $a=0,b=c=1$ yields Perrin (Section 9.2) |
| Recurrence table for sign variants | The $r_4=r_2+r_3$ row corresponds to Perrin numbers; other variants not expanded |
| $p^{p-1}-\frac{p^{p-1}-1}{p-1}$ numerical values | Section 9.6 (A083070, construction conjecture disproved) |

## Appendix B. Computational Replication Notes

The enumeration program `search.c` (in the same directory): sieves composite numbers,
and for each composite number $q$, computes $x^q\bmod f_m$ using binary exponentiation of polynomials modulo $f_m$,
obtaining $V_q\bmod q$ via trace formulas;
the strong version test computes $f_m(x^q)\bmod(q,f_m)$.
The results were cross-validated by an independent Python implementation (companion matrix traces, sliding window recurrences).
All computational conclusions in this article are explicitly scope-bounded and are not extrapolated as theorems.
