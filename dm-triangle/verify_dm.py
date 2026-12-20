#!/usr/bin/env python3
"""Independent verification of yb's D_m triangle (q=2..10000).

Independence: nothing here uses compute_dm.c's descending-m shared array.
  (1) Exact-integer Newton identities for f_m itself (V_n = sum of previous
      m values), small q, compared with the binary table.
  (2) independent_check.c: fresh array + full recurrence for every (q,m).
  (3) Full-table rescan of prime rows, leak statistics, CSV.gz vs .bin,
      and PNG core pixels vs .bin.
"""
import gzip, json, os, random, subprocess, sys
from collections import Counter
import numpy as np
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
QMAX, HEADER = 10000, 64
raw = np.fromfile(os.path.join(HERE, "dm_table.bin"), dtype="<u2", offset=HEADER)
def row(q):
    o = (q - 2) * (q - 1) // 2
    return raw[o:o + q - 1]
def D(q, m): return int(row(q)[m - 2])

# sieve / factorisation
is_p = np.ones(QMAX + 1, bool); is_p[:2] = False
for i in range(2, 101):
    if is_p[i]: is_p[i*i::i] = False
primes = [int(q) for q in range(2, QMAX + 1) if is_p[q]]
def factors(n):
    out, d = [], 2
    while d * d <= n:
        while n % d == 0: out.append(d); n //= d
        d += 1 if d == 2 else 2
    if n > 1: out.append(n)
    return out
FAC = {q: factors(q) for q in range(2, QMAX + 1)}
composites = [q for q in range(4, QMAX + 1) if not is_p[q]]
semiprimes = [q for q in composites if len(FAC[q]) == 2 and FAC[q][0] != FAC[q][1]]
prime_powers = [q for q in composites if len(set(FAC[q])) == 1]

print("entries", raw.size, "expected", QMAX * (QMAX - 1) // 2,
      "max_residue_ok", all(int(row(q).max(initial=0)) < q for q in range(2, QMAX + 1)))

# ---- (1) exact Newton identities on f_m, no modulus, no W at all ----
def exact_V(q, m):
    # f_m = x^m - x^{m-1} - ... - 1 ; a_i = -1 for i=1..m
    p = [0] * (q + 1); p[0] = m
    for k in range(1, q + 1):
        if k <= m:
            p[k] = k - sum(-p[k - i] for i in range(1, k))  # -k*a_k - sum a_i p_{k-i}
        else:
            p[k] = sum(p[k - i] for i in range(1, m + 1))
    return p[q]
rng = random.Random(20261220)
exact_pts = [(q, m) for q in range(2, 61) for m in range(2, q + 1)]
exact_bad = [(q, m) for q, m in exact_pts if (exact_V(q, m) - 2**q + 1) % q != D(q, m)]
print(f"EXACT Newton (f_m, integers): q<=60 all m, {len(exact_pts)} entries, mismatches {len(exact_bad)} {exact_bad[:5]}")
spot = [(q, rng.randint(2, q)) for q in (341, 561, 1105, 1763) for _ in range(6)]
spot_bad = [(q, m) for q, m in spot if (exact_V(q, m) - 2**q + 1) % q != D(q, m)]
print(f"EXACT Newton spot q=341/561/1105/1763: {len(spot)} entries, mismatches {len(spot_bad)}")

# ---- (2) random sample for the C direct recurrence ----
pts, cats = [], {}
def add(cat, q, m):
    if 2 <= m <= q:
        pts.append((q, m)); cats.setdefault(cat, []).append((q, m))
for _ in range(60):
    q = rng.choice(primes); add("prime", q, rng.randint(2, q))
for _ in range(80):
    q = rng.choice(composites); add("composite", q, rng.randint(2, q))
for _ in range(60):
    q = rng.choice(semiprimes); add("semiprime", q, rng.randint(2, q))
for _ in range(40):
    q = rng.choice(prime_powers); add("prime_power", q, rng.randint(2, q))
for _ in range(40):
    q = rng.randint(4, QMAX)
    for m in (2, 3, q - 2, q - 1, q): add("edge", q, m)
# balanced semiprimes near the leak window, where the interesting cells are
bal = [q for q in semiprimes if FAC[q][1] < 1.3 * FAC[q][0] and q > 1000]
for _ in range(40):
    q = rng.choice(bal); p = FAC[q][0]; add("balanced_near_p", q, rng.randint(max(2, p - 3), min(q, FAC[q][1] + 3)))
uniq = sorted(set(pts))
with open(os.path.join(HERE, "sample_points.txt"), "w") as f:
    f.write("\n".join(f"{q} {m}" for q, m in uniq) + "\n")
print("SAMPLE", {k: len(v) for k, v in cats.items()}, "unique", len(uniq),
      "semiprimes_available", len(semiprimes), "prime_powers_available", len(prime_powers))

subprocess.run(["gcc", "-O2", "-o", os.path.join(HERE, "independent_check"),
                os.path.join(HERE, "independent_check.c")], check=True)
for args in (["sample_points.txt"], ["--rows", "341", "561", "1105", "1763", "9999", "10000"]):
    r = subprocess.run([os.path.join(HERE, "independent_check"),
                        os.path.join(HERE, "dm_table.bin")] +
                       [os.path.join(HERE, a) if a.endswith(".txt") else a for a in args],
                       capture_output=True, text=True)
    print("DIRECT", args[0], "\n" + r.stdout.strip(), "rc", r.returncode)

# ---- (3) full-table rescan ----
prime_nonzero, leak_total, zero_total, comp_cells = [], 0, 0, 0
counts, dist, other = {}, Counter(), 0
for q in range(2, QMAX + 1):
    r = row(q)
    if is_p[q]:
        if np.any(r): prime_nonzero.append(q)
        continue
    g = np.gcd(r.astype(np.int64), q)
    leak = (g > 1) & (g < q)
    n = int(leak.sum()); counts[q] = n; dist[n] += 1
    leak_total += n; zero_total += int((r == 0).sum()); comp_cells += len(r)
    other += int(((r != 0) & ~leak).sum())
no_leak = [q for q, n in counts.items() if n == 0]
one_leak = [q for q, n in counts.items() if n == 1]
print(f"PRIME rows {len(primes)} nonzero_rows {prime_nonzero}")
print(f"COMPOSITE rows {len(counts)} cells {comp_cells} zero {zero_total} leak {leak_total} other {other} "
      f"sum_ok {zero_total + leak_total + other == comp_cells}")
print(f"rows_with_leak {len(counts) - len(no_leak)}/{len(counts)} no_leak {no_leak} "
      f"max {max(counts.items(), key=lambda kv: kv[1])} mean {leak_total/len(counts):.2f}")
print("dist_head", {k: dist[k] for k in range(0, 12)}, "dist_rows_sum", sum(dist.values()))
for q in no_leak + [341, 561, 1105, 1763, 9999, 10000, 899, 9409]:
    r = row(q); g = np.gcd(r.astype(np.int64), q); leak = (g > 1) & (g < q)
    ms = (np.nonzero(leak)[0] + 2).tolist()
    print(f"ROWINFO q={q} fac={FAC[q]} leaks={len(ms)} zero={int((r==0).sum())} "
          f"gcd_values={sorted(set(g[leak].tolist()))} m={ms[:30]}{'...' if len(ms)>30 else ''} "
          f"row_values={r.tolist() if q<=10 else ''}")
# what are the 670 single-leak rows?
print("one_leak_rows", len(one_leak), "examples", [(q, FAC[q]) for q in one_leak[:15]],
      "all_prime_powers?", all(len(set(FAC[q])) == 1 for q in one_leak),
      "kinds", Counter(len(FAC[q]) for q in one_leak))
st = json.load(open(os.path.join(HERE, "stats.json")))
print("STATSJSON match:",
      st["composite_leak_cells"] == leak_total, st["composite_D_zero_cells"] == zero_total,
      st["composite_cells"] == comp_cells, st["rows_with_leaks"] == len(counts) - len(no_leak),
      {int(k): v for k, v in st["leak_layer_count_distribution"].items()} == dict(dist))

# CSV.gz vs bin, whole file
bad_csv, nlines = 0, 0
with gzip.open(os.path.join(HERE, "dm_table.csv.gz"), "rt") as f:
    for line in f:
        parts = line.rstrip("\n").split(","); q = int(parts[0]); nlines += 1
        if len(parts) - 1 != q - 1 or [int(x) for x in parts[1:]] != row(q).tolist(): bad_csv += 1
print(f"CSV lines {nlines} mismatching_rows {bad_csv}")

# ---- PNG core vs bin ----
img = np.asarray(Image.open(os.path.join(HERE, "dm_triangle.png")).convert("RGB"))
left, top = 260, 210
core = img[top:top + QMAX - 1, left:left + QMAX - 1]
GOLD, RED, NAVY, GREY, WHITE = (255,205,0), (255,45,30), (25,25,60), (222,222,222), (255,255,255)
colours = Counter(map(tuple, core.reshape(-1, 3)[::997]))
diff_rows = []
tot_diff = 0
for q in range(2, QMAX + 1):
    r = row(q); exp = np.tile(np.array(WHITE, np.uint8), (QMAX - 1, 1))
    if is_p[q]:
        exp[:q-1] = GOLD
    else:
        g = np.gcd(r.astype(np.int64), q); c = np.tile(np.array(GREY, np.uint8), (q-1, 1))
        c[r == 0] = NAVY; c[(g > 1) & (g < q)] = RED; exp[:q-1] = c
    d = np.nonzero(np.any(core[QMAX - q] != exp, axis=1))[0]
    if len(d):
        tot_diff += len(d)
        if len(diff_rows) < 8: diff_rows.append((q, len(d), d[:10].tolist(),
                                                [tuple(core[QMAX-q][i]) for i in d[:3]]))
print(f"PNG size {img.shape} core_diff_pixels {tot_diff} of {(QMAX-1)**2} first_diff_rows {diff_rows}")
# legend swatches actually drawn
ly = top + (QMAX - 1) + 130
print("PNG legend first swatch pixel", tuple(img[ly + 25, left + 30]), "prime rows in core are", GOLD)
