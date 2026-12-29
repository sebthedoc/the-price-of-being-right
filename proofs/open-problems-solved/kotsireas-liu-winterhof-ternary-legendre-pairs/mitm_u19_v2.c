#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

// Ultimate MITM 2-Compression solver with Z_M^* Galois canonicalization!
// For L = 38 (M = 19, prime): |Z_19^*| = 18 -> 18x effective collision boost!
// For L = 32 (M = 16): |Z_16^*| = 8 -> 8x effective collision boost!
// Every Stage-1 hit runs EXACT Stage-2 Meet-in-the-Middle lifting over ALL
// 2^(diff_A-1) * 2^(diff_B-1) sign flips with Eisenstein half-frequency filtering!

#define MAXL 64
#define MAXM 32
#define MAX_DIFF 16

static int L, M, HALF_M, H, TARGET_SAME, T0_FULL, T1_FULL;
static double MAX_PSD;
static int units[MAXM], n_units = 0;

static int gcd_i(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

static uint64_t rs[4];
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng(void) {
    uint64_t r = rotl(rs[1] * 5, 7) * 9, t = rs[1] << 17;
    rs[2] ^= rs[0]; rs[3] ^= rs[1]; rs[1] ^= rs[2]; rs[0] ^= rs[3];
    rs[2] ^= t; rs[3] = rotl(rs[3], 45);
    return r;
}
static void seed_rng(uint64_t s) {
    for (int i = 0; i < 4; i++) {
        s += 0x9e3779b97f4a7c15ULL;
        uint64_t z = s;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        rs[i] = z ^ (z >> 31);
    }
}
static inline int rng_i(int n) { return (int)(rng() % (uint64_t)n); }

// 6 unordered pairs (a, b) with a <= b from {0, 1, 2}:
// 0:(0,0), 1:(1,1), 2:(2,2), 3:(0,1), 4:(0,2), 5:(1,2)
static const int PA[6] = {0, 1, 2, 0, 0, 1};
static const int PB[6] = {0, 1, 2, 1, 2, 2};
static const int PAIR_ID[3][3] = {
    {0, 3, 4},
    {3, 1, 5},
    {4, 5, 2}
};
static const int WX[3] = {1, 0, -1};
static const int WY[3] = {0, 1, -1};
static const uint8_t sub3[3][3] = {{0,2,1},{1,0,2},{2,1,0}};

static double UX_F[6], UY_F[6];
static int UX_I[6], UY_I[6];
static int DX_I[6], DY_I[6];
static double COS_T[MAXM][MAXM], SIN_T[MAXM][MAXM];

static inline void mul_conj(int a0, int a1, int b0, int b1, int *r0, int *r1) {
    *r0 = a0 * b0 - a0 * b1 + a1 * b1;
    *r1 = a1 * b0 - a0 * b1;
}
static inline int en_norm(int x, int y) { return x * x - x * y + y * y; }

static int valid_3q[128], n_valid_3q = 0;
static void init_tables(void) {
    const double s32 = sqrt(3.0) * 0.5;
    double wx_f[3] = {1.0, -0.5, -0.5};
    double wy_f[3] = {0.0, s32, -s32};
    for (int t = 0; t < 6; t++) {
        UX_I[t] = WX[PA[t]] + WX[PB[t]];
        UY_I[t] = WY[PA[t]] + WY[PB[t]];
        DX_I[t] = WX[PA[t]] - WX[PB[t]];
        DY_I[t] = WY[PA[t]] - WY[PB[t]];
        UX_F[t] = wx_f[PA[t]] + wx_f[PB[t]];
        UY_F[t] = wy_f[PA[t]] + wy_f[PB[t]];
    }
    const double PI = 3.14159265358979323846;
    for (int k = 1; k <= HALF_M; k++) {
        for (int j = 0; j < M; j++) {
            double ang = 2.0 * PI * (double)(j * k) / (double)M;
            COS_T[k][j] = cos(ang);
            SIN_T[k][j] = sin(ang);
        }
    }
    n_units = 0;
    for (int g = 1; g < M; g++) if (gcd_i(g, M) == 1) units[n_units++] = g;

    int maxQ = (2 * L - 1) / 3;
    int seen[256] = {0};
    for (int d0 = -30; d0 <= 30; d0 += 2) {
        for (int d1 = -30; d1 <= 30; d1 += 2) {
            int o1 = d1 + 1;
            int q = d0 * d0 + d0 * o1 + o1 * o1;
            if (q > 0 && q <= maxQ && (q & 1)) seen[q] = 1;
        }
    }
    n_valid_3q = 0;
    for (int q = 1; q <= maxQ; q++) {
        int q2 = (2 * L + 2) / 3 - q;
        if (seen[q] && q2 > 0 && q2 <= maxQ && seen[q2]) valid_3q[n_valid_3q++] = 3 * q;
    }
}
static inline int is_valid_3q(int norm) {
    for (int i = 0; i < n_valid_3q; i++) if (valid_3q[i] == norm) return 1;
    return 0;
}

static inline uint64_t pack_u(const uint8_t *u) {
    uint64_t v = 0;
    for (int j = 0; j < M; j++) v = (v << 3) | (uint64_t)u[j];
    return v;
}
static inline void unpack_u(uint64_t v, uint8_t *u) {
    for (int j = M - 1; j >= 0; j--) { u[j] = (uint8_t)(v & 7ULL); v >>= 3; }
}

static int psd_ok(const uint8_t *u) {
    for (int k = 1; k <= HALF_M; k++) {
        double re = 0.0, im = 0.0;
        const double *cs = COS_T[k];
        const double *sn = SIN_T[k];
        for (int j = 0; j < M; j++) {
            int t = u[j];
            double x = UX_F[t], y = UY_F[t];
            re += x * cs[j] - y * sn[j];
            im += x * sn[j] + y * cs[j];
        }
        if (re * re + im * im > MAX_PSD) return 0;
    }
    return 1;
}

// Compute full PAF(u, s) for s = 1..M-1
static inline void compute_paf_full(const uint8_t *u, int rx[MAXM], int ry[MAXM]) {
    for (int s = 1; s <= HALF_M; s++) {
        int sx = 0, sy = 0;
        for (int j = 0; j < M; j++) {
            int j2 = j + s; if (j2 >= M) j2 -= M;
            int r0, r1;
            mul_conj(UX_I[u[j]], UY_I[u[j]], UX_I[u[j2]], UY_I[u[j2]], &r0, &r1);
            sx += r0; sy += r1;
        }
        rx[s] = sx; ry[s] = sy;
        // conj(sx + sy*w) = (sx - sy) - sy*w
        rx[M - s] = sx - sy;
        ry[M - s] = -sy;
    }
}

// Canonicalize a PAF vector (indexed 1..M-1) under Z_M^*.
// Returns best multiplier g such that s -> (rx[g*s], ry[g*s]) for s=1..HALF_M is lex-min.
static inline int canon_paf(const int rx[MAXM], const int ry[MAXM], int ox[MAXM], int oy[MAXM]) {
    int best_g = units[0];
    for (int s = 1; s <= HALF_M; s++) {
        int idx = (best_g * s) % M;
        ox[s - 1] = rx[idx];
        oy[s - 1] = ry[idx];
    }
    for (int ui = 1; ui < n_units; ui++) {
        int g = units[ui];
        int better = 0;
        for (int s = 1; s <= HALF_M; s++) {
            int idx = (g * s) % M;
            int vx = rx[idx], vy = ry[idx];
            if (vx != ox[s - 1]) { better = (vx < ox[s - 1]); break; }
            if (vy != oy[s - 1]) { better = (vy < oy[s - 1]); break; }
        }
        if (better) {
            best_g = g;
            for (int s = 1; s <= HALF_M; s++) {
                int idx = (g * s) % M;
                ox[s - 1] = rx[idx];
                oy[s - 1] = ry[idx];
            }
        }
    }
    return best_g;
}

static inline uint64_t hash_vec(const int ox[MAXM], const int oy[MAXM]) {
    uint64_t h = 1469598103934665603ULL;
    for (int s = 0; s < HALF_M; s++) {
        uint64_t v = ((uint64_t)(ox[s] + 1024) << 16) | (uint64_t)(oy[s] + 1024);
        h ^= v;
        h *= 1099511628211ULL;
    }
    return h ? h : 1;
}

static int verify_full(const int8_t *A, const int8_t *B) {
    for (int s = 1; s < L; s++) {
        int c[3] = {0, 0, 0};
        for (int j = 0; j < L; j++) {
            int j2 = (j + s) % L;
            c[sub3[A[j]][A[j2]]]++;
            c[sub3[B[j]][B[j2]]]++;
        }
        if (c[0] != T0_FULL || c[1] != T1_FULL || c[2] != T1_FULL) return 0;
    }
    return 1;
}

static void print_seq(const char *label, const int8_t *seq) {
    printf("%s = [", label);
    for (int i = 0; i < L; i++) printf("%s%d", i?", ":"", seq[i]);
    printf("]\n");
}

// Stage 2 hash table
#define S2_BITS 18
#define S2_SIZE (1U << S2_BITS)
#define S2_MASK (S2_SIZE - 1)
typedef struct { uint64_t hash; uint32_t mask; } S2Entry;
static S2Entry s2ht[S2_SIZE];
static uint32_t s2gen[S2_SIZE];
static uint32_t cur_s2gen = 0;

static inline void compute_npaf(const int dx[MAXM], const int dy[MAXM], int rx[MAXM], int ry[MAXM]) {
    for (int s = 1; s <= HALF_M; s++) {
        int sx = 0, sy = 0;
        for (int j = 0; j < M; j++) {
            int j2 = j + s;
            int bx, by;
            if (j2 < M) { bx = dx[j2]; by = dy[j2]; }
            else { j2 -= M; bx = -dx[j2]; by = -dy[j2]; }
            int r0, r1;
            mul_conj(dx[j], dy[j], bx, by, &r0, &r1);
            sx += r0; sy += r1;
        }
        rx[s - 1] = sx; ry[s - 1] = sy;
    }
}

static int stage2_lift_u(const uint8_t *uA, const uint8_t *uB) {
    int8_t A0[MAXL], B0[MAXL];
    int posA[MAXM], nA = 0, posB[MAXM], nB = 0;
    int dax0[MAXM], day0[MAXM], dbx0[MAXM], dby0[MAXM];
    for (int j = 0; j < M; j++) {
        A0[j] = (int8_t)PA[uA[j]]; A0[j + M] = (int8_t)PB[uA[j]];
        dax0[j] = DX_I[uA[j]]; day0[j] = DY_I[uA[j]];
        if (A0[j] != A0[j + M]) posA[nA++] = j;
        B0[j] = (int8_t)PA[uB[j]]; B0[j + M] = (int8_t)PB[uB[j]];
        dbx0[j] = DX_I[uB[j]]; dby0[j] = DY_I[uB[j]];
        if (B0[j] != B0[j + M]) posB[nB++] = j;
    }
    if (nA > MAX_DIFF || nB > MAX_DIFF || nA < 1 || nB < 1) return 0;

    int swp = (nA > nB);
    const int8_t *pA = swp ? B0 : A0, *pB = swp ? A0 : B0;
    int *pposA = swp ? posB : posA, *pposB = swp ? posA : posB;
    int pnA = swp ? nB : nA, pnB = swp ? nA : nB;
    int *pdax0 = swp ? dbx0 : dax0, *pday0 = swp ? dby0 : day0;
    int *pdbx0 = swp ? dax0 : dbx0, *pdby0 = swp ? day0 : dby0;

    cur_s2gen++;
    if (cur_s2gen == 0) { memset(s2gen, 0, sizeof(s2gen)); cur_s2gen = 1; }

    uint32_t totalA = 1U << (pnA - 1);
    uint32_t totalB = 1U << (pnB - 1);
    int dx[MAXM], dy[MAXM], rx[MAXM], ry[MAXM];
    uint32_t inserted = 0;

    for (uint32_t mask = 0; mask < totalA; mask++) {
        memcpy(dx, pdax0, (size_t)M * sizeof(int));
        memcpy(dy, pday0, (size_t)M * sizeof(int));
        for (int b = 0; b < pnA; b++) {
            if (mask & (1U << b)) { int j = pposA[b]; dx[j] = -dx[j]; dy[j] = -dy[j]; }
        }
        int sumx = 0, sumy = 0;
        for (int j = 0; j < M; j++) { sumx += dx[j]; sumy += dy[j]; }
        if (!is_valid_3q(en_norm(sumx, sumy))) continue;
        compute_npaf(dx, dy, rx, ry);
        uint64_t h = hash_vec(rx, ry);
        uint32_t slot = (uint32_t)h & S2_MASK;
        while (s2gen[slot] == cur_s2gen) slot = (slot + 1) & S2_MASK;
        s2gen[slot] = cur_s2gen;
        s2ht[slot].hash = h;
        s2ht[slot].mask = mask;
        inserted++;
    }
    if (inserted == 0) return 0;

    int crx[MAXM], cry[MAXM];
    for (uint32_t maskB = 0; maskB < totalB; maskB++) {
        memcpy(dx, pdbx0, (size_t)M * sizeof(int));
        memcpy(dy, pdby0, (size_t)M * sizeof(int));
        for (int b = 0; b < pnB; b++) {
            if (maskB & (1U << b)) { int j = pposB[b]; dx[j] = -dx[j]; dy[j] = -dy[j]; }
        }
        int sumx = 0, sumy = 0;
        for (int j = 0; j < M; j++) { sumx += dx[j]; sumy += dy[j]; }
        if (!is_valid_3q(en_norm(sumx, sumy))) continue;
        compute_npaf(dx, dy, rx, ry);
        for (int s = 0; s < HALF_M; s++) { crx[s] = -rx[s]; cry[s] = -ry[s]; }
        uint64_t h = hash_vec(crx, cry);
        uint32_t slot = (uint32_t)h & S2_MASK;
        while (s2gen[slot] == cur_s2gen) {
            if (s2ht[slot].hash == h) {
                uint32_t maskA = s2ht[slot].mask;
                int8_t candA[MAXL], candB[MAXL];
                memcpy(candA, pA, (size_t)L);
                memcpy(candB, pB, (size_t)L);
                for (int b = 0; b < pnA; b++) if (maskA & (1U << b)) {
                    int j = pposA[b]; int8_t t = candA[j]; candA[j] = candA[j+M]; candA[j+M] = t;
                }
                for (int b = 0; b < pnB; b++) if (maskB & (1U << b)) {
                    int j = pposB[b]; int8_t t = candB[j]; candB[j] = candB[j+M]; candB[j+M] = t;
                }
                if (verify_full(candA, candB)) {
                    printf("FOUND_TLP L=%d\n", L);
                    if (swp) { print_seq("A", candB); print_seq("B", candA); }
                    else     { print_seq("A", candA); print_seq("B", candB); }
                    fflush(stdout);
                    return 1;
                }
            }
            slot = (slot + 1) & S2_MASK;
        }
    }
    return 0;
}

// 2^27 entries * 16 bytes = 2 GB (64 GB M4!)
#define HT_BITS 27
#define HT_SIZE (1U << HT_BITS)
#define HT_MASK (HT_SIZE - 1)
#define MAX_INS 92000000ULL
typedef struct {
    uint64_t hash;
    uint64_t packed;
} HTEntry;
static HTEntry ht[HT_SIZE];

int main(int argc, char **argv) {
    L = (argc > 1) ? atoi(argv[1]) : 38;
    uint64_t seed = (argc > 2) ? strtoull(argv[2], NULL, 10) : 1;
    uint64_t max_gen = (argc > 3) ? strtoull(argv[3], NULL, 10) : 200000000ULL;
    int fix_same = (argc > 4) ? atoi(argv[4]) : -1;

    if ((L & 1) || ((L + 1) % 3 != 0)) {
        fprintf(stderr, "L=%d invalid\n", L);
        return 1;
    }
    M = L / 2;
    HALF_M = M / 2;
    H = (L + 1) / 3;
    TARGET_SAME = (L - 2) / 3;
    T0_FULL = 2 * H - 2;
    T1_FULL = 2 * H;
    MAX_PSD = (double)(2 * L + 2) + 1e-4;
    if (fix_same < 0) fix_same = TARGET_SAME / 2;

    init_tables();
    seed_rng(seed);
    memset(ht, 0, sizeof(ht));

    fprintf(stderr, "MITM_V2 L=%d M=%d n_units=%d fix_same=%d HT=%uM\n",
            L, M, n_units, fix_same, (unsigned)(HT_SIZE >> 20));

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    uint64_t inserted = 0, s1_hits = 0, psd_pass = 0;
    int8_t seq[MAXL];
    uint8_t u[MAXM], u_perm[MAXM], uB[MAXM];
    int rx[MAXM], ry[MAXM], crx[MAXM], cry[MAXM];
    int ox[MAXM], oy[MAXM], cox[MAXM], coy[MAXM];
    int rxB[MAXM], ryB[MAXM];

    int8_t base[MAXL];
    {
        int idx = 0;
        for (int i = 0; i < H - 1; i++) base[idx++] = 0;
        for (int i = 0; i < H; i++) base[idx++] = 1;
        for (int i = 0; i < H; i++) base[idx++] = 2;
    }

    for (uint64_t gen = 1; gen <= max_gen; gen++) {
        if (gen % 50000000ULL == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
            fprintf(stderr, "L=%d gen=%lluM psd=%llu ins=%llu s1_hits=%llu time=%.1fs\n",
                    L, (unsigned long long)(gen/1000000ULL), (unsigned long long)psd_pass,
                    (unsigned long long)inserted, (unsigned long long)s1_hits, dt);
        }

        memcpy(seq, base, (size_t)L);
        for (int i = L - 1; i > 0; i--) {
            int j = rng_i(i + 1);
            int8_t t = seq[i]; seq[i] = seq[j]; seq[j] = t;
        }
        int same = 0;
        for (int j = 0; j < M; j++) same += (seq[j] == seq[j + M]);
        if (same != fix_same) continue;

        for (int j = 0; j < M; j++) u[j] = (uint8_t)PAIR_ID[seq[j]][seq[j + M]];
        if (!psd_ok(u)) continue;
        psd_pass++;

        compute_paf_full(u, rx, ry);

        // Complement vector: C[s] = -4 - PAF(u, s) for s = 1..M-1
        for (int s = 1; s < M; s++) { crx[s] = -4 - rx[s]; cry[s] = -ry[s]; }
        int gc = canon_paf(crx, cry, cox, coy);
        uint64_t ch = hash_vec(cox, coy);
        uint32_t slot = (uint32_t)ch & HT_MASK;
        while (ht[slot].hash != 0) {
            if (ht[slot].hash == ch) {
                unpack_u(ht[slot].packed, uB);
                compute_paf_full(uB, rxB, ryB);
                int match = 1;
                for (int s = 1; s <= HALF_M; s++) {
                    if (rxB[s] != cox[s - 1] || ryB[s] != coy[s - 1]) { match = 0; break; }
                }
                if (match) {
                    // Permute u by gc: u_perm[j] = u[(gc * j) % M]
                    for (int j = 0; j < M; j++) u_perm[j] = u[(gc * j) % M];
                    s1_hits++;
                    if (stage2_lift_u(u_perm, uB)) {
                        clock_gettime(CLOCK_MONOTONIC, &t1);
                        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
                        fprintf(stderr, "SOLVED L=%d gen=%llu ins=%llu s1_hits=%llu time=%.2fs\n",
                                L, (unsigned long long)gen, (unsigned long long)inserted,
                                (unsigned long long)s1_hits, dt);
                        return 0;
                    }
                }
            }
            slot = (slot + 1) & HT_MASK;
        }

        // Insert canonicalized u (permuted by gu so its PAF matches ox, oy)
        if (inserted < MAX_INS) {
            int gu = canon_paf(rx, ry, ox, oy);
            uint64_t h = hash_vec(ox, oy);
            uint32_t islot = (uint32_t)h & HT_MASK;
            while (ht[islot].hash != 0) islot = (islot + 1) & HT_MASK;
            for (int j = 0; j < M; j++) u_perm[j] = u[(gu * j) % M];
            ht[islot].hash = h;
            ht[islot].packed = pack_u(u_perm);
            inserted++;
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    fprintf(stderr, "DONE L=%d ins=%llu s1_hits=%llu time=%.1fs\n",
            L, (unsigned long long)inserted, (unsigned long long)s1_hits, dt);
    return 1;
}
