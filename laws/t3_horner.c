#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#include "t3_horner.inc"

/* Match shift_round from proofs/exact-llm/t3_token.c verbatim: (v + ((1 << k) >> 1)) >> k */
static inline int64_t ref_shift_round(int64_t v, int64_t k) {
    return (v + (int64_t)(((uint64_t)1 << k) >> 1)) >> k;
}

static uint64_t fnv64(uint64_t h, uint64_t v) {
    for (int i = 0; i < 8; i++) {
        h ^= (v >> (i * 8)) & 0xFFu;
        h *= 1099511628211ULL;
    }
    return h;
}

int main(void) {
    t3_machine m;
    memset(&m, 0, sizeof(m));
    const t3_machine orig = m;

    int64_t xs[64], ws[64], ops[64], shifts[64];
    uint64_t rng = UINT64_C(0x535045454452554e);
    uint64_t digest = 1469598103934665603ULL;
    int64_t ref_acc[8] = {0};

    for (int i = 0; i < 64; i++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        const int lane = i & 7;
        xs[i] = (int64_t)((int16_t)(rng & 0xFFFFu));
        ws[i] = (int64_t)((rng >> 16) & 0x7FFFu);
        ops[i] = (int64_t)((rng >> 32) & 1u);
        shifts[i] = (int64_t)(1 + ((rng >> 36) & 11u));

        t3_accum(&m, lane, ops[i], xs[i]);
        ref_acc[lane] += (ops[i] == 0) ? xs[i] : -xs[i];

        t3_horner_mac(&m, lane, xs[i], ws[i]);
        ref_acc[lane] += xs[i] * ws[i];

        if (m.acc[lane] != ref_acc[lane]) {
            fprintf(stderr, "horner acc mismatch at %d: %" PRId64 " vs %" PRId64 "\n", i, m.acc[lane], ref_acc[lane]);
            return 1;
        }
        t3_emit_round(&m, lane, shifts[i]);
        const int64_t exp_r = ref_shift_round(ref_acc[lane], shifts[i]);
        if (m.out[lane] != exp_r) {
            fprintf(stderr, "round mismatch at %d: %" PRId64 " vs %" PRId64 "\n", i, m.out[lane], exp_r);
            return 2;
        }
        digest = fnv64(digest, (uint64_t)m.out[lane]);
        t3_emit_round_back(&m, lane, shifts[i]);
    }

    for (int i = 63; i >= 0; i--) {
        const int lane = i & 7;
        t3_horner_mac_back(&m, lane, xs[i], ws[i]);
        t3_accum_back(&m, lane, ops[i], xs[i]);
    }
    if (memcmp(&m, &orig, sizeof(m)) != 0) return 3;

    printf("%zu bytes, 64 speedrunpapi t3 horner steps, %016" PRIx64 ", returned\n",
           sizeof(t3_machine), digest);
    return 0;
}
