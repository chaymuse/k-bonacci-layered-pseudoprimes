/*
 * compute_dm.c -- D_m(q) residue table for m-nacci power sums.
 *
 * Definition (verified against root sums and exact integer recurrences):
 *   f_m(x) = x^m - x^{m-1} - ... - x - 1,  V_n^(m) = sum_i lambda_i^n
 *   W_n = V_n + 1 = power sum of roots of (x-1)f_m(x) = x^{m+1} - 2x^m + 1
 *   W_0 = m+1,  W_n = 2^n (1<=n<=m),  W_{m+1} = 2^{m+1}-(m+1)
 *   W_n = 2 W_{n-1} - W_{n-m-1}  (n > m+1)
 *   D_m(q) = (V_q - 2^q + 1) mod q = (W_q - 2^q) mod q
 *
 * Algorithm (key trick):
 *   For a fixed q, run the recurrence mod q for all m = q, q-1, ..., 2 in
 *   DESCENDING m order, sharing one array A[0..q].
 *   A[n] holds W_n^(m) mod q.  Before processing m, positions 1..m+1 still
 *   hold the initial values 2^n mod q, because every larger m' > m only
 *   writes positions >= m'+1 >= m+2.  We only overwrite A[m+1] with the
 *   special initial value 2^{m+1}-(m+1), then sweep n = m+2..q writing
 *   A[n] = 2*A[n-1] - A[n-m-1] (mod q).  No per-m initialization/copy.
 *   Total inner steps = sum_q (q-1)(q-2)/2 ~ 1.67e11 for q<=10000.
 *   All arithmetic is uint16 (q<=10000) with branch-reduced modular adjust.
 *   Embarrassingly parallel over q with OpenMP.
 *
 * Usage: compute_dm QMAX output.bin
 *   output format: 64-byte header + flat uint16_t array (little endian),
 *   blocks for q=2..QMAX in order, block q = q-1 residues for m=2..q.
 */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>

#define HARD_MAX 10000
#define HEADER_BYTES 64

int main(int argc, char **argv) {
    int QMAX = (argc > 1) ? atoi(argv[1]) : 10000;
    const char *outname = (argc > 2) ? argv[2] : "dm_table.bin";
    if (QMAX < 2 || QMAX > HARD_MAX) {
        fprintf(stderr, "QMAX must be in [2, %d]\n", HARD_MAX);
        return 1;
    }

    uint64_t *off = malloc((size_t)(QMAX + 2) * sizeof(uint64_t));
    off[2] = 0;
    for (int q = 2; q <= QMAX; q++) off[q + 1] = off[q] + (uint64_t)(q - 1);
    uint64_t total = off[QMAX + 1];

    uint16_t *D = malloc(total * sizeof(uint16_t));
    if (!D || !off) { fprintf(stderr, "allocation failed\n"); return 1; }

    double t0 = omp_get_wtime();
    #pragma omp parallel
    {
        uint16_t A[HARD_MAX + 2], P[HARD_MAX + 2];
        #pragma omp for schedule(dynamic, 4)
        for (int q = 2; q <= QMAX; q++) {
            P[0] = 1 % (uint16_t)q;
            for (int n = 1; n <= q; n++) {
                int v = 2 * (int)P[n - 1];
                if (v >= q) v -= q;
                P[n] = (uint16_t)v;
            }
            memcpy(A, P, (size_t)(q + 1) * sizeof(uint16_t));

            uint16_t *row = D + off[q];
            int p2q = P[q];

            for (int m = q; m >= 2; m--) {
                if (m + 1 <= q) {
                    int s = (int)P[m + 1] - ((m + 1) % q);
                    if (s < 0) s += q;
                    A[m + 1] = (uint16_t)s;
                }
                int lag = m + 1;
                for (int n = m + 2; n <= q; n++) {
                    int t = 2 * (int)A[n - 1] - (int)A[n - lag];
                    if (t < 0) t += q;
                    else if (t >= q) t -= q;
                    A[n] = (uint16_t)t;
                }
                int d = (int)A[q] - p2q;
                if (d < 0) d += q;
                row[m - 2] = (uint16_t)d;
            }
        }
    }
    double t1 = omp_get_wtime();

    FILE *fp = fopen(outname, "wb");
    if (!fp) { perror("fopen"); return 1; }
    char hdr[HEADER_BYTES];
    memset(hdr, 0, sizeof(hdr));
    memcpy(hdr, "DMTR1\0", 6);
    memcpy(hdr + 8, &QMAX, sizeof(int));
    memcpy(hdr + 16, &total, sizeof(uint64_t));
    hdr[24] = 2; /* uint16 residues */
    fwrite(hdr, 1, sizeof(hdr), fp);
    fwrite(D, sizeof(uint16_t), total, fp);
    fclose(fp);

    fprintf(stderr, "QMAX=%d entries=%llu threads=%d time=%.3f s -> %s\n",
            QMAX, (unsigned long long)total, omp_get_max_threads(), t1 - t0, outname);
    free(D); free(off);
    return 0;
}
