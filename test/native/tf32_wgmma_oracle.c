/* Exact host oracle of the single-TF32 GEMM source (#581) for the native wgmma checks (#588).
 *
 * For every active output (r, c), r < rows, c < n, it evaluates the declared source chain
 *   acc = +0;  for k = 0 .. kact-1:  acc = fma(rna(A[r*pa + k]), rna(B(k, c)), acc)
 * with B(k, c) = B[k*pb + c] (NN) or B[c*pb + k] (TN), rna the tf32-rna/v1 rounding of
 * runtime/numerics/mma_tf32_contract.py (ties away from zero; NaN becomes 0x7fc00000), and fma the
 * IEEE binary32 fused multiply-add (fmaf: x86 FMA3, round to nearest even, subnormals kept; the build
 * uses -ffp-contract=off and no fast-math). NaN results are written as 0x7fffffff, the source word.
 *
 * It also writes, per output, the norm sum_k |rna(a) * rna(b)| as a double (each product is exact in
 * binary64; the sum is rounded, and the checker lowers it by its worst relative error), and per
 * 64 x tile_n output tile the machine guard wg_guardb (spec/machine/WgmmaTf32Contraction.v): every
 * active operand word of the tile has magnitude bits below 0x5b800000 and a zero or normal rounded word.
 *
 * With the optional last argument "split" (#596) it evaluates the split-TF32 source chain instead,
 *   hi(w) = rna(w), lo(w) = rna(w - hi(w)) (binary32 subtraction);
 *   acc = fma(hi a, hi b, fma(hi a, lo b, fma(lo a, hi b, acc)))
 * with the norm sum_k |lo a hi b| + |hi a lo b| + |hi a hi b|, and the split machine guard
 * (spec/machine/WgmmaSplitTf32Contraction.v): every active raw word and its difference w - hi(w) pass the
 * operand test above.
 *
 * usage: tf32_wgmma_oracle A.bin B.bin rows n kact pa pb tn tile_n OUT_PREFIX [split]
 *   writes OUT_PREFIX.source (rows*n uint32), OUT_PREFIX.norm (rows*n double), OUT_PREFIX.guard (uint8 per tile)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t rna(uint32_t raw) {
    if ((raw & 0x7fffffffu) > 0x7f800000u) return 0x7fc00000u;
    return (raw + 0x1000u) & 0xffffe000u;
}

static int operand_ok(uint32_t raw) {
    uint32_t rounded = rna(raw), exponent = (rounded >> 23) & 0xff, mantissa = rounded & 0x7fffff;
    return (raw & 0x7fffffffu) < 0x5b800000u && !(exponent == 0 && mantissa != 0);
}

static float as_float(uint32_t word) { float f; memcpy(&f, &word, 4); return f; }
static uint32_t as_word(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }

static uint32_t difference(uint32_t raw) { return as_word(as_float(raw) - as_float(rna(raw))); }
static uint32_t lo(uint32_t raw) { return rna(difference(raw)); }

static void *load(const char *path, size_t bytes) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    void *data = malloc(bytes ? bytes : 1);
    if (!data || fread(data, 1, bytes, f) != bytes) { fprintf(stderr, "short read %s\n", path); exit(1); }
    fclose(f);
    return data;
}

static void store(const char *prefix, const char *suffix, const void *data, size_t bytes) {
    char path[4096];
    snprintf(path, sizeof path, "%s.%s", prefix, suffix);
    FILE *f = fopen(path, "wb");
    if (!f || fwrite(data, 1, bytes, f) != bytes || fclose(f)) { perror(path); exit(1); }
}

int main(int argc, char **argv) {
    if (argc != 11 && !(argc == 12 && !strcmp(argv[11], "split"))) {
        fprintf(stderr, "usage: %s A B rows n kact pa pb tn tile_n OUT [split]\n", argv[0]); return 2;
    }
    const int split = argc == 12;
    size_t rows = strtoull(argv[3], 0, 10), n = strtoull(argv[4], 0, 10), kact = strtoull(argv[5], 0, 10);
    size_t pa = strtoull(argv[6], 0, 10), pb = strtoull(argv[7], 0, 10), tile_n = strtoull(argv[9], 0, 10);
    int tn = atoi(argv[8]);
    if (kact > pa || (tn ? kact > pb : n > pb) || tile_n == 0) { fprintf(stderr, "bad shape\n"); return 2; }
    size_t a_words = rows ? (rows - 1) * pa + kact : 0;
    size_t b_words = kact ? (tn ? (n - 1) * pb + kact : (kact - 1) * pb + n) : 0;
    uint32_t *a = load(argv[1], a_words * 4), *b = load(argv[2], b_words * 4);
    /* Rounded operands: A as rows x kact, B as kact x n (TN is transposed here). */
    float *ar = malloc((rows * kact + 1) * 4), *br = malloc((kact * n + 1) * 4);
    float *al = malloc((rows * kact + 1) * 4), *bl = malloc((kact * n + 1) * 4);
    uint8_t *aok = malloc(rows * kact + 1), *bok = malloc(kact * n + 1);
    #pragma omp parallel for schedule(static)
    for (size_t r = 0; r < rows; r++)
        for (size_t k = 0; k < kact; k++) {
            uint32_t raw = a[r * pa + k];
            ar[r * kact + k] = as_float(rna(raw));
            al[r * kact + k] = as_float(lo(raw));
            aok[r * kact + k] = (uint8_t)(operand_ok(raw) && (!split || operand_ok(difference(raw))));
        }
    #pragma omp parallel for schedule(static)
    for (size_t k = 0; k < kact; k++)
        for (size_t c = 0; c < n; c++) {
            uint32_t raw = tn ? b[c * pb + k] : b[k * pb + c];
            br[k * n + c] = as_float(rna(raw));
            bl[k * n + c] = as_float(lo(raw));
            bok[k * n + c] = (uint8_t)(operand_ok(raw) && (!split || operand_ok(difference(raw))));
        }
    uint32_t *source = malloc(rows * n * 4 + 4);
    double *norm = malloc(rows * n * 8 + 8);
    #pragma omp parallel
    {
        float *acc = malloc(n * 4 + 4);
        double *nacc = malloc(n * 8 + 8);
        #pragma omp for schedule(dynamic, 16)
        for (size_t r = 0; r < rows; r++) {
            for (size_t c = 0; c < n; c++) { acc[c] = 0.0f; nacc[c] = 0.0; }
            for (size_t k = 0; k < kact; k++) {
                const float x = ar[r * kact + k], xl = al[r * kact + k];
                const double xd = fabs((double)x), xld = fabs((double)xl);
                const float *row = br + k * n, *rowl = bl + k * n;
                if (split)
                    for (size_t c = 0; c < n; c++) {
                        acc[c] = fmaf(x, row[c], fmaf(x, rowl[c], fmaf(xl, row[c], acc[c])));
                        nacc[c] += xld * fabs((double)row[c]) + xd * fabs((double)rowl[c]) + xd * fabs((double)row[c]);
                    }
                else
                    for (size_t c = 0; c < n; c++) {
                        acc[c] = fmaf(x, row[c], acc[c]);
                        nacc[c] += xd * fabs((double)row[c]);
                    }
            }
            for (size_t c = 0; c < n; c++) {
                uint32_t w = as_word(acc[c]);
                source[r * n + c] = isnan(acc[c]) ? 0x7fffffffu : w;
                norm[r * n + c] = nacc[c];
            }
        }
        free(acc); free(nacc);
    }
    size_t row_tiles = (rows + 63) / 64, col_tiles = (n + tile_n - 1) / tile_n;
    uint8_t *guard = malloc(row_tiles * col_tiles + 1);
    #pragma omp parallel for schedule(static)
    for (size_t t = 0; t < row_tiles * col_tiles; t++) {
        size_t r0 = 64 * (t / col_tiles), c0 = tile_n * (t % col_tiles);
        int ok = 1;
        for (size_t r = r0; ok && r < r0 + 64 && r < rows; r++)
            for (size_t k = 0; k < kact; k++) if (!aok[r * kact + k]) { ok = 0; break; }
        for (size_t c = c0; ok && c < c0 + tile_n && c < n; c++)
            for (size_t k = 0; k < kact; k++) if (!bok[k * n + c]) { ok = 0; break; }
        guard[t] = (uint8_t)ok;
    }
    store(argv[10], "source", source, rows * n * 4);
    store(argv[10], "norm", norm, rows * n * 8);
    store(argv[10], "guard", guard, row_tiles * col_tiles);
    return 0;
}
