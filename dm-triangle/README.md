# The D_m triangle (q = 2..10000), and an open problem in batch algebra

![The D_m triangle, q=2..500](dm_triangle_500.png)

Every composite number leaks its factors somewhere in this triangle. The
table is easy to compute at this size and, as far as we can tell, genuinely
hard to compute one cell at a time when the modulus is large — the difficulty
has been isolated to a single missing primitive in batch polynomial algebra,
stated at the end of this page. If you work on power projections, modular
composition, or structured linear algebra, that last section is the reason
this directory exists.

## What the table is

For a layer m ≥ 2, let f_m(x) = x^m − x^(m−1) − … − x − 1 and let
V_n^(m) be the sum of the n-th powers of its roots. The cell in row q,
column m (2 ≤ m ≤ q) is

    D_m(q) = (V_q^(m) − 2^q + 1) mod q.

Adding back the root 1 gives the trace W_n = V_n + 1 of the trinomial
x^(m+1) − 2x^m + 1, whose generating function has denominator
1 − 2x + x^(m+1); that three-term denominator is what makes the family
tractable at all, and also what the open problem is about.

Reading the colours:

- **Gold rows are primes.** Every cell is 0, as it must be: for prime q the
  trace satisfies W_q ≡ W_1 = 2 ≡ 2^q (mod q).
- **Red cells leak a factor:** 1 < gcd(D_m(q), q) < q, so one gcd hands you
  a nontrivial divisor of q. Composites are red mostly at small layers,
  with a sharp boundary against the blue region.
- **Dark blue** is composite with D = 0 — the layer sees nothing.
- **Light grey** is the rare remainder, D ≠ 0 but coprime to q.

Balanced semiprimes barely leak, and only their larger factor:
1763 = 41·43 leaks at m = 8, 41, 42; 899 = 29·31 only at m = 29, 30.
That thin red trace near m ≈ √q is exactly the expensive cell discussed
below.

The full-resolution picture (one pixel per cell) is
[`dm_triangle_10000.png`](dm_triangle_10000.png); the detail above is
[`dm_triangle_500.png`](dm_triangle_500.png).

## Numbers

The table has 49,995,000 entries. All 1,229 prime rows are identically
zero. The 8,770 composite rows contain 44,259,833 cells: 36,861,210 with
D = 0, **7,286,108 that leak a factor**, and 112,515 others. All but one
composite row leaks somewhere (8,769/8,770; the exception is q = 4, whose
three cells are all zero). A composite row leaks at 830.8 layers on
average, at most 3,320 (q = 9990), but the distribution has real spikes at
1, 4 and 9 layers — 670 rows leak at exactly one layer, nearly all of them
twice a prime. The complete distribution is in `stats.json` / `stats.txt`.

| q | factorisation | leaking layers | D = 0 cells |
|---|---|---|---|
| 341 | 11·31 | 23 | 312 |
| 561 | 3·11·17 | 150 | 393 |
| 1105 | 5·13·17 | 172 | 890 |
| 1763 | 41·43 | 3 | 1,721 |
| 9409 | 97² | 93 | 9,315 |
| 9999 | 3²·11·101 | 3,086 | 6,855 |

`dm_table.csv.gz` (3.5 MB) holds the data, one line per row:
`q,D_2,D_3,...,D_q`. The 96 MiB binary version isn't in the repository;
`compute_dm.c` regenerates it in about two minutes.

## How it was checked, and who did what

AI systems did the computation and much of the analysis, under the author's
direction, and we'd rather say so plainly than leave it to be guessed.
WorkBuddy computed the table (a C/OpenMP program that fixes q, runs the
layers in decreasing m, and shares one array between them — 137 seconds).
DeepSeek audited that program as code, without running it. Muse then
recomputed a sample by two independent routes that share no trick with the
original: a direct per-cell recurrence, and exact-integer Newton identities
for f_m itself, reduced mod q only at the end.

The independent check covers 480 sampled cells (primes, composites,
semiprimes, prime powers, edges m = 2, 3, q−2, q−1, q, and balanced
semiprimes near the small factor, where the red cells actually live), six
complete rows totalling 23,763 entries, and 1,794 exact-integer entries,
with zero mismatches. The prime rows, all statistics, the CSV, and the
picture's pixels were scanned over the full table. That's a sample plus
full-table statistics, not a proof that all fifty million entries are
right; `VERIFICATION.md` and `verify_output.txt` separate the two, and
`verify_dm.py` reruns everything in about half a minute.

## The open problem: the fourth layer of power projection

Now take one cell with a large modulus: compute V_N mod N where the degree
d = m+1 is about √N. Both ends of the family are cheap — small d by
Fiduccia or Bostan–Mori, d near N because the inclusion–exclusion closed
form has only K ≈ N/d terms — but in the middle the state dimension and
the term count are both √N, and the sparsity doesn't survive iteration
(measured: a few dozen terms, one more squaring, completely dense).

What we have is a deterministic algorithm in Õ(K^(1/2)) bit operations up
to polylogarithmic factors, i.e. 2^(L/4) in the middle layer for L = log₂N.
The chain is cyclotomic extraction, a Cartier digit DP whose state count
is an equality rather than an estimate, the classical Gauss–Dold
congruence W_N ≡ W_(N/p) (mod p^e) spent before reducing the trace to
coefficients (that congruence is Jänichen's, from 1921; the only novelty
we claim is the splicing and the total accounting), block aggregation, and
a sparse Taylor shift. Constants are honest but ugly: 3–10 times √K when
e = 1, far worse for large e, with a practical crossover around
d ~ 10^7–10^12. The algorithm contains a factorisation step internally
and has zero value for factoring.

Everything below that exponent reduces to one object. Picture a p×p table
whose rows are p shifted initial values and whose columns are p staircase
functionals:

1. One initial value, one far term — Bostan–Mori. A single cell, fast.
2. One functional applied to a whole power sequence — Shoup's power
   projection. A whole row, fast.
3. Many compositions at once, full polynomials out — Xiong–Wang (2026,
   unrefereed). The whole table, so p² of output can't be avoided.
4. **The diagonal.** The i-th initial value paired only with the i-th
   functional. Input O(p), output p numbers — and every mechanism we
   found writes out the dense p² table first and then picks off the
   diagonal.

In its smallest form the missing piece is a single structured inner
product ⟨G, Q⟩, where Q satisfies a low-order recurrence with O(V)
boundary clusters as forcing terms, G is structured, and Q itself has
degree 1.1–1.5 p² with almost no zero coefficients. Everything around it
already costs p^1.685; that one inner product is the entire difficulty.

Three facts make us think the problem is worth someone's time. There's
**no lower bound above Ω(p)** — generic batch masking is 3SUM-flavoured,
but here the cluster centres form an arithmetic progression with step
exactly p, and that structure leaks the hardness away. A row of peaks,
not one peak, sets the exponent: p = K^(1/(2m)) is hard for every m, so a
fix must scale in m, which is why matrix multiplication alone (conditional
K^0.421–K^0.476 on one peak, a gain of only 1/(4m) per peak in general)
doesn't finish the job. And there's a cheap touchstone for candidate
mechanisms: if the proof never uses "the step is exactly p", the
accounting is probably wrong.

What a solution would buy, in tiers: o(p²) on one peak moves that peak but
not the total; a fixed δ > 0 saved uniformly in m gives K^(1/2−δ) and
breaks the wall; a mechanism of shape Õ(s + √J), opening a square root on
one side only, rebalances to K^(1/3), which is our guess for what a
realistic new primitive delivers. Polynomial in L we don't believe, since
the middle trace carries factor information — but that's intuition, with
no lower bound behind it.

Method classes already closed, each for a specific reason rather than for
lack of trying: changing the extraction step, generic hypergeometric √K
(the term-ratio degree hides in the factors), falling-factorial batch
evaluation, BSGS blocking, preserving sparsity, digit-series equations,
joint layers (dimension is exactly Σd_i − (w−1)), creative telescoping,
Frobenius orbits, half-layer Cartier, convolution of the pairing sum
(sumset at least p²/3), low rank and displacement rank (the Hadamard
product restores full rank at once), black-box Krylov/Wiedemann (the
minimal polynomial itself has degree Θ(p²), an equality), carries as
state, trinomial structure via Galois theory (full S_m), shared product
trees, middle products and transposition (the threshold matrix is full
rank), blocked matrix multiplication against the staircase mask (Θ(p)
cut points can't share boundaries, whatever ω is), coordinate changes,
bivariate diagonals and roots-of-unity filters, randomisation and
divide-and-conquer, Shoup strip splicing (a conservation law: strips plus
explicit functionals are Ω(p²) for every split), and batch modular
composition (when the functionals move with the state, p² just changes
address). Negative powers, other coefficients, closed forms and splitting
off the main root were also tested; the main root's 2^(−d) gap from 2,
amplified by the N-th power into d layers of correction, is precisely the
object the diagonal primitive would have to contract in bulk.

Two scope notes. "No predecessor found" means within the sources we
searched (including zbMATH); MathSciNet wasn't checked. And the p-automatic
line — Christol and others, Denef–Lipshitz 1987 — answers a different
question, a fixed series with the index running off to infinity, where
here the series grows together with the index.

If you see a way at the diagonal, or a reason it can't be done, an issue
on this repository would be very welcome. A lower bound above Ω(p) would
settle it just as well as an algorithm.

*Tim Chay, with substantial AI assistance (Muse, WorkBuddy, DeepSeek),
December 2026. Related papers are in the repository root; the V-algorithm
manuscript is in preparation.*
