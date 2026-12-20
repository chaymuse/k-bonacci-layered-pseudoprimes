/* Independent checker for dm_table.bin.
 *
 * Deliberately does NOT use compute_dm.c's descending-m shared-array trick.
 * Every (q,m) pair gets a freshly allocated, freshly initialised array and
 * runs the full recurrence from scratch:
 *   W_0 = m+1;  W_n = 2^n (1<=n<=m);  W_{m+1} = 2^{m+1}-(m+1);
 *   W_n = 2*W_{n-1} - W_{n-m-1} (n>m+1),  all mod q.
 *   D_m(q) = (W_q - 2^q) mod q.
 *
 * Usage:
 *   independent_check dm_table.bin points.txt      # lines "q m"
 *   independent_check dm_table.bin --rows 341 561 ...
 * Prints one line per mismatch, then a summary line starting with SUMMARY.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint16_t *D;
static long off_of(long q) { return (q - 2) * (q - 1) / 2; }

static int direct_dm(int q, int m) {
    int *W = malloc((size_t)(q + 1) * sizeof(int));
    if (!W) { fprintf(stderr, "oom\n"); exit(1); }
    W[0] = (m + 1) % q;
    long p = 1;
    for (int n = 1; n <= q; n++) {
        p = (p * 2) % q;              /* 2^n mod q */
        if (n <= m) W[n] = (int)p;
        else if (n == m + 1) W[n] = (int)((p - (m + 1) % q + q) % q);
        else {
            int t = (2 * W[n - 1] - W[n - m - 1]) % q;
            W[n] = t < 0 ? t + q : t;
        }
    }
    int p2q = 1 % q;
    for (int n = 0; n < q; n++) p2q = (2 * p2q) % q;
    int d = (W[q] - p2q) % q;
    free(W);
    return d < 0 ? d + q : d;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror("bin"); return 1; }
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 64, SEEK_SET);
    D = malloc(sz - 64);
    if (fread(D, 1, sz - 64, f) != (size_t)(sz - 64)) { fprintf(stderr, "read\n"); return 1; }
    fclose(f);

    long checked = 0, bad = 0;
    if (strcmp(argv[2], "--rows") == 0) {
        for (int i = 3; i < argc; i++) {
            int q = atoi(argv[i]);
            long rowbad = 0;
            for (int m = 2; m <= q; m++) {
                int want = direct_dm(q, m);
                int got = D[off_of(q) + m - 2];
                checked++;
                if (want != got) { bad++; rowbad++; if (bad <= 20) printf("MISMATCH q=%d m=%d table=%d direct=%d\n", q, m, got, want); }
            }
            printf("ROW q=%d entries=%d mismatches=%ld\n", q, q - 1, rowbad);
        }
    } else {
        FILE *p = fopen(argv[2], "r");
        if (!p) { perror("points"); return 1; }
        int q, m;
        while (fscanf(p, "%d %d", &q, &m) == 2) {
            int want = direct_dm(q, m);
            int got = D[off_of(q) + m - 2];
            checked++;
            if (want != got) { bad++; if (bad <= 20) printf("MISMATCH q=%d m=%d table=%d direct=%d\n", q, m, got, want); }
        }
        fclose(p);
    }
    printf("SUMMARY checked=%ld mismatches=%ld\n", checked, bad);
    return bad ? 2 : 0;
}
