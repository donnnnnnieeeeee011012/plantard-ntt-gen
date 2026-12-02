#include <stdint.h>

#define N            32
#define Q            5218248641
#define PLAN_ALPHA   30
#define PLAN_ENLARGE (1 << 30)
static const __int128 N_INV = ((__int128)(uint64_t)17870283321516598286ULL << 64)
                             | (__int128)(uint64_t)1586769347791627106ULL;


static const __int128 zetas[32] = {
  ((__int128)(uint64_t)3535045058ULL << 64) | (__int128)(uint64_t)13883130981912964140ULL, ((__int128)(uint64_t)11162529705346929969ULL << 64) | (__int128)(uint64_t)18443594143529589637ULL, ((__int128)(uint64_t)14249524081785138748ULL << 64) | (__int128)(uint64_t)17263498327106689703ULL, ((__int128)(uint64_t)10059403057761316043ULL << 64) | (__int128)(uint64_t)18217828087857217754ULL, 
  ((__int128)(uint64_t)9327179386202121069ULL << 64) | (__int128)(uint64_t)4639810620393313790ULL, ((__int128)(uint64_t)10827994601226396666ULL << 64) | (__int128)(uint64_t)12052434906627553979ULL, ((__int128)(uint64_t)14044519101824711867ULL << 64) | (__int128)(uint64_t)15125153081366981651ULL, ((__int128)(uint64_t)14911820684137777724ULL << 64) | (__int128)(uint64_t)11438699720223397896ULL, 
  ((__int128)(uint64_t)7592172823444154860ULL << 64) | (__int128)(uint64_t)14125129724112063995ULL, ((__int128)(uint64_t)15504167858123864091ULL << 64) | (__int128)(uint64_t)356159370669969575ULL, ((__int128)(uint64_t)9313663523204846825ULL << 64) | (__int128)(uint64_t)6354664273056197736ULL, ((__int128)(uint64_t)3183136537345245767ULL << 64) | (__int128)(uint64_t)9746405399483576049ULL, 
  ((__int128)(uint64_t)15065671324414532205ULL << 64) | (__int128)(uint64_t)17675984405803901669ULL, ((__int128)(uint64_t)6420083325542210296ULL << 64) | (__int128)(uint64_t)9679723077435547892ULL, ((__int128)(uint64_t)18205978171404601615ULL << 64) | (__int128)(uint64_t)11956544274781582415ULL, ((__int128)(uint64_t)914775735057963386ULL << 64) | (__int128)(uint64_t)749798802052119425ULL, 
  ((__int128)(uint64_t)16317613050177104347ULL << 64) | (__int128)(uint64_t)6224253851975560740ULL, ((__int128)(uint64_t)14277043859635543680ULL << 64) | (__int128)(uint64_t)5390562042852820808ULL, ((__int128)(uint64_t)17554509069167551173ULL << 64) | (__int128)(uint64_t)4746284735264558312ULL, ((__int128)(uint64_t)3425514554528699188ULL << 64) | (__int128)(uint64_t)15362588451574963060ULL, 
  ((__int128)(uint64_t)4069506322387386001ULL << 64) | (__int128)(uint64_t)7852254918959140852ULL, ((__int128)(uint64_t)13981295930953069957ULL << 64) | (__int128)(uint64_t)2551675595713256844ULL, ((__int128)(uint64_t)5639454426930363296ULL << 64) | (__int128)(uint64_t)2938924358498013498ULL, ((__int128)(uint64_t)9608040476572454877ULL << 64) | (__int128)(uint64_t)15017111577007317046ULL, 
  ((__int128)(uint64_t)16170502849996036280ULL << 64) | (__int128)(uint64_t)1072374329087269026ULL, ((__int128)(uint64_t)13436389167706795326ULL << 64) | (__int128)(uint64_t)6547927204928931256ULL, ((__int128)(uint64_t)13772336289015326418ULL << 64) | (__int128)(uint64_t)2616509520471054556ULL, ((__int128)(uint64_t)16770666111123331362ULL << 64) | (__int128)(uint64_t)4320434892418769992ULL, 
  ((__int128)(uint64_t)14094429317750406875ULL << 64) | (__int128)(uint64_t)7904730789282442149ULL, ((__int128)(uint64_t)15082190607649308427ULL << 64) | (__int128)(uint64_t)13641479116010254386ULL, ((__int128)(uint64_t)11754883659549439023ULL << 64) | (__int128)(uint64_t)16554578740158399650ULL, ((__int128)(uint64_t)17961195627177319847ULL << 64) | (__int128)(uint64_t)17968814437593979816ULL};


static inline int64_t plantard_mul_reduce(int64_t a, __int128 b) {
    __int128 t = (__int128)a * b;
    t = ((t >> 64) + (1LL << 30)) * 5218248641;
    return (int64_t)(t >> 64);
}


// Automatically generated NTT Layer 1
static void ntt_1(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 4;
    k = 0;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = zetas[k];

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            t = rp[offset];
            t = plantard_mul_reduce(t, zeta);
            a_j = rp[j];
            a_jlen = a_j - t;
            rp[offset] = a_jlen;
            t += a_j;
            rp[j] = t;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated NTT Layer 2
static void ntt_2(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 3;
    k = 1;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = zetas[k];

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            t = rp[offset];
            t = plantard_mul_reduce(t, zeta);
            a_j = rp[j];
            a_jlen = a_j - t;
            rp[offset] = a_jlen;
            t += a_j;
            rp[j] = t;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated NTT Layer 3
static void ntt_3(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 2;
    k = 3;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = zetas[k];

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            t = rp[offset];
            t = plantard_mul_reduce(t, zeta);
            a_j = rp[j];
            a_jlen = a_j - t;
            rp[offset] = a_jlen;
            t += a_j;
            rp[j] = t;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated NTT Layer 4
static void ntt_4(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 1;
    k = 7;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = zetas[k];

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            t = rp[offset];
            t = plantard_mul_reduce(t, zeta);
            a_j = rp[j];
            a_jlen = a_j - t;
            rp[offset] = a_jlen;
            t += a_j;
            rp[j] = t;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated NTT Layer 5
static void ntt_5(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 0;
    k = 15;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = zetas[k];

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            t = rp[offset];
            t = plantard_mul_reduce(t, zeta);
            a_j = rp[j];
            a_jlen = a_j - t;
            rp[offset] = a_jlen;
            t += a_j;
            rp[j] = t;
            j += 1;
        }
        start = j + len;
    }
}

void ntt(int64_t rp[N]) {
    ntt_1(rp);
    ntt_2(rp);
    ntt_3(rp);
    ntt_4(rp);
    ntt_5(rp);
}


// Automatically generated INVNTT Layer 1
static void invntt_1(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 0;
    k = 31;
    start = 0;

    while (start < N) {
        zeta = zetas[k];
        zeta = -zeta;
        k -= 1;

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            a_jlen = rp[offset];
            a_j = rp[j];
            t = a_j + a_jlen;
            rp[j] = t;
            a_jlen = a_j - rp[offset];
            a_jlen = plantard_mul_reduce(a_jlen, zeta);
            rp[offset] = a_jlen;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated INVNTT Layer 2
static void invntt_2(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 1;
    k = 15;
    start = 0;

    while (start < N) {
        zeta = zetas[k];
        zeta = -zeta;
        k -= 1;

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            a_jlen = rp[offset];
            a_j = rp[j];
            t = a_j + a_jlen;
            rp[j] = t;
            a_jlen = a_j - rp[offset];
            a_jlen = plantard_mul_reduce(a_jlen, zeta);
            rp[offset] = a_jlen;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated INVNTT Layer 3
static void invntt_3(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 2;
    k = 7;
    start = 0;

    while (start < N) {
        zeta = zetas[k];
        zeta = -zeta;
        k -= 1;

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            a_jlen = rp[offset];
            a_j = rp[j];
            t = a_j + a_jlen;
            rp[j] = t;
            a_jlen = a_j - rp[offset];
            a_jlen = plantard_mul_reduce(a_jlen, zeta);
            rp[offset] = a_jlen;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated INVNTT Layer 4
static void invntt_4(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 3;
    k = 3;
    start = 0;

    while (start < N) {
        zeta = zetas[k];
        zeta = -zeta;
        k -= 1;

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            a_jlen = rp[offset];
            a_j = rp[j];
            t = a_j + a_jlen;
            rp[j] = t;
            a_jlen = a_j - rp[offset];
            a_jlen = plantard_mul_reduce(a_jlen, zeta);
            rp[offset] = a_jlen;
            j += 1;
        }
        start = j + len;
    }
}
// Automatically generated INVNTT Layer 5
static void invntt_5(int64_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int64_t a_j, a_jlen, t;
    __int128 zeta;

    len = 1 << 4;
    k = 1;
    start = 0;

    while (start < N) {
        zeta = zetas[k];
        zeta = -zeta;
        k -= 1;

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            a_jlen = rp[offset];
            a_j = rp[j];
            t = a_j + a_jlen;
            rp[j] = t;
            a_jlen = a_j - rp[offset];
            a_jlen = plantard_mul_reduce(a_jlen, zeta);
            rp[offset] = a_jlen;
            j += 1;
        }
        start = j + len;
    }
}

static void ntt_scale(int64_t rp[N]) {
    __int128 zeta_ninv = N_INV;
    for (int j = 0; j < N; j++) {
        rp[j] = plantard_mul_reduce(rp[j], zeta_ninv);
    }
}

void invntt(int64_t rp[N]) {
    invntt_1(rp);
    invntt_2(rp);
    invntt_3(rp);
    invntt_4(rp);
    invntt_5(rp);
    ntt_scale(rp);
}