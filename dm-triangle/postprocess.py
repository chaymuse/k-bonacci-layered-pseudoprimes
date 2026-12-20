#!/usr/bin/env python3
"""Post-process dm_table.bin: CSV.gz, statistics, high-resolution color PNG."""
import os
import sys
import json
import time
import gzip
import hashlib
from collections import Counter

import numpy as np
from PIL import Image, ImageDraw, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "dm_table.bin")
QMAX = 10000
HEADER = 64


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(8 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sieve(n):
    is_p = np.ones(n + 1, dtype=bool)
    is_p[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = False
    return is_p


def load_rows():
    raw = np.fromfile(BIN, dtype="<u2", offset=HEADER)
    off = 0
    for q in range(2, QMAX + 1):
        yield q, raw[off:off + q - 1]
        off += q - 1
    assert off == raw.size, (off, raw.size)


def make_csv():
    out = os.path.join(HERE, "dm_table.csv.gz")
    t0 = time.time()
    with gzip.open(out, "wb", compresslevel=6) as f:
        for q, row in load_rows():
            f.write(str(q).encode())
            f.write(b",")
            f.write(b",".join(str(int(x)).encode() for x in row))
            f.write(b"\n")
    print(f"CSV.gz written in {time.time()-t0:.1f}s -> {out}")
    return out


def compute_stats():
    is_p = sieve(QMAX)
    prime_nonzero = []
    prime_rows = 0
    comp_rows = 0
    leak_total = 0
    zero_total = 0
    comp_total = 0
    leak_counts = Counter()
    leak_rows_detail = []
    examples = {}
    example_qs = [341, 561, 1105, 899, 1763, 2491, 3599, 5183, 8633, 9409]

    for q, row in load_rows():
        if is_p[q]:
            prime_rows += 1
            nz = int(np.count_nonzero(row))
            if nz:
                prime_nonzero.append((q, nz))
            continue
        comp_rows += 1
        comp_total += len(row)
        g = np.gcd(row.astype(np.int64), q)
        leak_mask = (g > 1) & (g < q)
        zero_mask = row == 0
        nleak = int(leak_mask.sum())
        leak_total += nleak
        zero_total += int(zero_mask.sum())
        leak_counts[nleak] += 1
        if nleak:
            leak_rows_detail.append((q, nleak, np.nonzero(leak_mask)[0] + 2))
        if q in example_qs:
            examples[q] = {
                "leaked_layers": (np.nonzero(leak_mask)[0] + 2).tolist(),
                "leak_count": nleak,
                "zero_count": int(zero_mask.sum()),
                "nonzero_count": int(np.count_nonzero(row)),
                "factorization": factor(q),
            }

    leak_rows_detail.sort(key=lambda t: -t[1])
    stats = {
        "q_range": [2, QMAX],
        "total_entries": int(QMAX * (QMAX - 1) // 2),
        "prime_rows": prime_rows,
        "prime_rows_with_nonzero_D": prime_nonzero[:20],
        "prime_rows_all_zero": len(prime_nonzero) == 0,
        "composite_rows": comp_rows,
        "composite_cells": comp_total,
        "composite_leak_cells": leak_total,
        "composite_D_zero_cells": zero_total,
        "leak_layer_count_distribution": {
            str(k): leak_counts[k] for k in sorted(leak_counts)
        },
        "rows_with_leaks": len(leak_rows_detail),
        "max_leaks_in_a_row": leak_rows_detail[0][:2] if leak_rows_detail else None,
        "top_20_rows_by_leak_count": [
            {"q": q, "leaks": n, "factorization": factor(q)}
            for q, n, _ in leak_rows_detail[:20]
        ],
        "examples": examples,
    }
    with open(os.path.join(HERE, "stats.json"), "w") as f:
        json.dump(stats, f, indent=2)

    lines = []
    lines.append("D_m(q) table statistics  (q=2..10000, m=2..q)")
    lines.append("=" * 62)
    lines.append(f"Total entries: {stats['total_entries']:,}")
    lines.append(f"Prime rows: {prime_rows}, all D=0: {stats['prime_rows_all_zero']}")
    if prime_nonzero:
        lines.append(f"  VIOLATIONS: {prime_nonzero[:10]}")
    lines.append(f"Composite rows: {comp_rows}, composite cells: {comp_total:,}")
    lines.append(f"Composite cells with D=0: {zero_total:,}")
    lines.append(f"Composite leak cells (1<gcd(D,q)<q): {leak_total:,}")
    lines.append(f"Composite rows with >=1 leak: {len(leak_rows_detail):,}")
    lines.append("")
    lines.append("Distribution of #leaked layers per composite row:")
    lines.append("  leaks   rows")
    for k in sorted(leak_counts):
        lines.append(f"  {k:>5}  {leak_counts[k]:>7}")
    lines.append("")
    lines.append("Top rows by leaked-layer count:")
    for item in stats["top_20_rows_by_leak_count"][:15]:
        lines.append(f"  q={item['q']:>5} ({item['factorization']}): {item['leaks']} leaked layers")
    lines.append("")
    lines.append("Examples (leaked layers m):")
    for q, e in examples.items():
        ms = e["leaked_layers"]
        shown = str(ms[:40]) + (" ..." if len(ms) > 40 else "")
        lines.append(f"  q={q} ({e['factorization']}): leaks={e['leak_count']}, "
                     f"D=0 cells={e['zero_count']}, nonzero={e['nonzero_count']}")
        lines.append(f"      m = {shown}")
    txt = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "stats.txt"), "w") as f:
        f.write(txt)
    print(txt)
    return stats


def factor(n):
    d, parts = 2, []
    x = n
    while d * d <= x:
        while x % d == 0:
            parts.append(d)
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        parts.append(x)
    return "*".join(map(str, parts)) if parts else "1"


def make_png():
    is_p = sieve(QMAX)
    # palette indices: 0 outside triangle, 1 prime row, 2 leak, 3 D=0 composite, 4 other
    img = np.zeros((QMAX - 1, QMAX - 1), dtype=np.uint8)
    for q, row in load_rows():
        r = QMAX - q  # q=10000 at top row 0, q=2 at bottom row 9998
        if is_p[q]:
            assert not np.any(row), f"prime row {q} not all zero!"
            img[r, :q - 1] = 1
        else:
            g = np.gcd(row.astype(np.int64), q)
            col = np.full(len(row), 4, dtype=np.uint8)
            col[row == 0] = 3
            col[(g > 1) & (g < q)] = 2
            img[r, :q - 1] = col

    pal = Image.new("P", (1, 1))
    pal.putpalette([
        255, 255, 255,   # 0 outside
        255, 205, 0,     # 1 prime rows (bright gold)
        255, 45, 30,     # 2 leak cells (bright red)
        25, 25, 60,      # 3 D=0 composite (dark navy)
        222, 222, 222,   # 4 other composite (light gray)
    ] + [0, 0, 0] * 251)
    core = Image.fromarray(img, mode="L")
    core.putpalette(pal.getpalette())

    left, top, right, bottom = 260, 210, 70, 250
    W = core.width + left + right
    H = core.height + top + bottom
    canvas = Image.new("RGB", (W, H), (255, 255, 255))
    canvas.paste(core.convert("RGB"), (left, top))

    draw = ImageDraw.Draw(canvas)
    fontpath = "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"
    fb = "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"

    def font(sz, bold=False):
        try:
            return ImageFont.truetype(fb if bold else fontpath, sz)
        except OSError:
            return ImageFont.load_default()

    f_title = font(78, True)
    f_lab = font(54)
    f_tick = font(40)
    f_leg = font(44)

    draw.text((left, 42), "D_m(q) Residue Triangle  (q = 2..10000, m = 2..q)",
              fill=(15, 15, 35), font=f_title)
    draw.text((left, 130),
              "D_m(q) = (V_q^(m) - 2^q + 1) mod q   |   V_n = sum of roots of x^m - x^(m-1) - ... - 1",
              fill=(70, 70, 90), font=font(38))

    # axes ticks
    d = draw
    for v in range(2000, 10001, 2000):
        x = left + (v - 2)
        d.line([(x, top), (x, top - 14)], fill=(0, 0, 0), width=3)
        d.text((x - 30, top - 66), str(v), fill=(0, 0, 0), font=f_tick)
        y = top + (QMAX - v)
        d.line([(left - 14, y), (left, y)], fill=(0, 0, 0), width=3)
        d.text((left - 150, y - 24), str(v), fill=(0, 0, 0), font=f_tick)

    d.line([(left, top - 16), (left, top + core.height)], fill=(0, 0, 0), width=4)
    d.line([(left, top + core.height), (left + core.width, top + core.height)],
           fill=(0, 0, 0), width=4)
    d.text((left + core.width // 2 - 60, top + core.height + 40), "m (layer)",
           fill=(0, 0, 0), font=f_lab)
    d.text((left - 190, top + 90), "q", fill=(0, 0, 0), font=f_lab)

    # legend
    ly = top + core.height + 130
    items = [
        ((0, 130, 255), "Prime q row (verified: D = 0 for all m)"),
        ((255, 45, 30), "Composite q: leaked factor  1 < gcd(D,q) < q"),
        ((25, 25, 60), "Composite q: D = 0"),
        ((222, 222, 222), "Composite q: other residues (coprime to q)"),
    ]
    x = left
    for color, label in items:
        d.rectangle([x, ly, x + 60, ly + 50], fill=color, outline=(0, 0, 0), width=2)
        d.text((x + 78, ly - 4), label, fill=(10, 10, 20), font=f_leg)
        x += 78 + int(d.textlength(label, font=f_leg)) + 90

    out = os.path.join(HERE, "dm_triangle.png")
    canvas.save(out, optimize=True)
    print(f"PNG written: {out}  size={canvas.size}  in {time.time():.0f}")
    return out


def main():
    t0 = time.time()
    print("SHA256:", sha256(BIN))
    print("file size:", os.path.getsize(BIN), "bytes")
    compute_stats()
    make_png()
    make_csv()
    print("SHA256 CSV.gz:", sha256(os.path.join(HERE, "dm_table.csv.gz")))
    print("total postprocess time: %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
