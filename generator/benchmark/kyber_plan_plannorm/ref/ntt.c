#include <stdint.h>
#include "params.h"
#include "ntt.h"
#include "reduce.h"

/* Code to generate zetas and zetas_inv used in the number-theoretic transform:

#define KYBER_ROOT_OF_UNITY 17

static const uint8_t tree[128] = {
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120,
  4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60, 124,
  2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126,
  1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57, 121,
  5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123,
  7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127
};

void init_ntt() {
  unsigned int i;
  int16_t tmp[128];

  tmp[0] = MONT;
  for(i=1;i<128;i++)
    tmp[i] = fqmul(tmp[i-1],MONT*KYBER_ROOT_OF_UNITY % KYBER_Q);

  for(i=0;i<128;i++) {
    zetas[i] = tmp[tree[i]];
    if(zetas[i] > KYBER_Q/2)
      zetas[i] -= KYBER_Q;
    if(zetas[i] < -KYBER_Q/2)
      zetas[i] += KYBER_Q;
  }
}
*/

const int16_t zetas[128] = {
  1976, 950, 1381, 856, 720, 3163, 18, 1161, 
  1242, 213, 1862, 255, 2299, 145, 2471, 1252, 
  2321, 1564, 2638, 372, 64, 799, 1999, 769, 
  1442, 3126, 1867, 2242, 1388, 2972, 2365, 1073, 
  1805, 1572, 2958, 1038, 1682, 1961, 1873, 2629, 
  2735, 1635, 2149, 457, 1940, 1957, 1713, 2296, 
  1640, 2581, 41, 980, 1851, 1210, 1794, 2527, 
  613, 1255, 265, 2112, 1652, 26, 1040, 500, 
  302, 2834, 174, 1236, 2253, 507, 306, 3092, 
  1140, 292, 1693, 1006, 2464, 2465, 2059, 1310, 
  2838, 3285, 1569, 2995, 1088, 267, 693, 3086, 
  1211, 3207, 1778, 1495, 293, 589, 257, 1596, 
  724, 92, 351, 1001, 1962, 47, 1880, 1416, 
  3218, 1163, 3243, 1111, 3019, 3308, 2489, 2413, 
  1248, 600, 697, 15, 1506, 596, 537, 3011, 
  434, 1361, 1176, 2614, 1452, 442, 1035, 1842};
/*************************************************
* Name:        fqmul
*
* Description: Multiplication followed by Montgomery reduction
*
* Arguments:   - int16_t a: first factor
*              - int16_t b: second factor
*
* Returns 16-bit integer congruent to a*b*R^{-1} mod q
**************************************************/
static int16_t fqmul(int16_t a, int16_t b) {
  return plantard_reduce((int32_t)a*b);
}

/*************************************************
* Name:        ntt
*
* Description: Inplace number-theoretic transform (NTT) in Rq.
*              input is in standard order, output is in bitreversed order
*
* Arguments:   - int16_t r[256]: pointer to input/output vector of elements of Zq
**************************************************/
// void ntt(int16_t r[256]) {
//   unsigned int len, start, j, k;
//   int16_t t, zeta;

//   k = 1;
//   for(len = 128; len >= 2; len >>= 1) {
//     for(start = 0; start < 256; start = j + len) {
//       zeta = zetas[k++];
//       for(j = start; j < start + len; j++) {
//         t = fqmul(zeta, r[j + len]);
//         r[j + len] = r[j] - t;
//         r[j] = r[j] + t;
//       }
//     }
//   }
// }

/*************************************************
* Name:        invntt_tomont
*
* Description: Inplace inverse number-theoretic transform in Rq and
*              multiplication by Montgomery factor 2^16.
*              Input is in bitreversed order, output is in standard order
*
* Arguments:   - int16_t r[256]: pointer to input/output vector of elements of Zq
**************************************************/
// void invntt(int16_t r[256]) {
//   unsigned int start, len, j, k;
//   int16_t t, zeta;
//   const int16_t f = 1441; // mont^2/128

//   k = 127;
//   for(len = 2; len <= 128; len <<= 1) {
//     for(start = 0; start < 256; start = j + len) {
//       zeta = zetas[k--];
//       for(j = start; j < start + len; j++) {
//         t = r[j];
//         r[j] = barrett_reduce(t + r[j + len]);
//         r[j + len] = r[j + len] - t;
//         r[j + len] = fqmul(zeta, r[j + len]);
//       }
//     }
//   }

//   for(j = 0; j < 256; j++)
//     r[j] = fqmul(r[j], f);
// }

/*************************************************
* Name:        basemul
*
* Description: Multiplication of polynomials in Zq[X]/(X^2-zeta)
*              used for multiplication of elements in Rq in NTT domain
*
* Arguments:   - int16_t r[2]: pointer to the output polynomial
*              - const int16_t a[2]: pointer to the first factor
*              - const int16_t b[2]: pointer to the second factor
*              - int16_t zeta: integer defining the reduction polynomial
**************************************************/
void basemul(int16_t r[2], const int16_t a[2], const int16_t b[2], int16_t zeta)
{
  r[0]  = fqmul(a[1], b[1]);
  r[0]  = fqmul(r[0], zeta);
  r[0] += fqmul(a[0], b[0]);
  r[1]  = fqmul(a[0], b[1]);
  r[1] += fqmul(a[1], b[0]);
}


#define N            KYBER_N
#define Q            KYBER_Q
#define PLAN_ALPHA   3
#define PLAN_ENLARGE (1 << 3)
static const int32_t N_INV = -33544352;



const int32_t plantard_zetas[128] = {
  1290168, -2064267850, -966335387, -51606696, -886345008, 812805467, -1847519726, 1094061961, 
  1370157786, -1819136043, 249002310, 1028263423, -700560901, -89021551, 734105255, -2042335004, 
  381889553, -1137927652, 1727534158, 1904287092, -365117376, 72249375, -1404992305, 1719793153, 
  1839778722, -1593356746, 690239563, -576704830, -1207596692, -580575332, -1748176835, 1059227441, 
  372858381, 427045412, -98052722, -2029433330, 1544330386, -1322421591, -1357256111, -1643673275, 
  838608815, -1744306333, -1052776603, 815385801, -598637676, 42575525, 1703020977, -1824296712, 
  -1303069080, 1851390229, 1041165097, 583155668, 1855260731, -594767174, 1979116802, -1195985185, 
  -879894171, -918599193, 1910737929, 836028480, -1103093132, -282546662, 1583035408, 1174052340, 
  21932846, -732815086, 752167598, -877313836, 2112004045, 932791035, -1343064270, 1419184148, 
  1817845876, -860541660, -61928035, 300609006, 975366560, -1513366367, -405112565, -359956706, 
  -2097812202, 2130066389, -696690399, -1986857805, -1912028096, 1228239371, 1884934581, -828287474, 
  1211467195, -1317260921, -1150829326, -1214047529, 945692709, -1279846067, 345764865, 826997308, 
  2043625172, -1330162596, -1666896289, -140628247, 483812778, -1006330577, -1598517416, 2122325384, 
  1371447954, 411563403, -717333077, 976656727, -1586905909, 723783916, -1113414471, -948273043, 
  -677337888, 1408862808, 519937465, 1323711759, 1474661346, -1521107372, -714752743, 1143088323, 
  -2073299022, 1563682897, -1877193576, 1327582262, -1572714068, -508325958, 1141798155, -1515946702};


static inline int16_t plantard_mul_reduce(int16_t a, int32_t b) {
    int32_t t = (int32_t)((uint32_t)(int32_t)a * (uint32_t)b);
    t = ((t >> 16) + (1LL << 3)) * 3329;
    return (int16_t)(t >> 16);
}

void poly_reduce(int16_t rp[N]) {
    int32_t one_enc = plantard_zetas[0];  // Plantard encoding of 1
    for (int j = 0; j < N; j++) {
        rp[j] = plantard_mul_reduce(rp[j], one_enc);
    }
}

// Automatically generated NTT Layer 1
static void ntt_1(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 1 << 7;
    k = 0;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = plantard_zetas[k];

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
static void ntt_2(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 1 << 6;
    k = 1;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = plantard_zetas[k];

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
static void ntt_3(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 1 << 5;
    k = 3;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = plantard_zetas[k];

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
static void ntt_4(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 1 << 4;
    k = 7;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = plantard_zetas[k];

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
static void ntt_5(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 1 << 3;
    k = 15;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = plantard_zetas[k];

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
// Automatically generated NTT Layer 6
static void ntt_6(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 1 << 2;
    k = 31;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = plantard_zetas[k];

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
// Automatically generated NTT Layer 7
static void ntt_7(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 1 << 1;
    k = 63;
    start = 0;

    while (start < N) {
        k += 1;
        zeta = plantard_zetas[k];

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

void ntt(int16_t rp[N]) {
    ntt_1(rp);
    ntt_2(rp);
    ntt_3(rp);
    ntt_4(rp);
    ntt_5(rp);
    ntt_6(rp);
    ntt_7(rp);
    poly_reduce(rp);
}


// Automatically generated INVNTT Layer 1
static void invntt_1(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 2 << 0;
    k = 127;
    start = 0;

    while (start < N) {
        zeta = plantard_zetas[k];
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
static void invntt_2(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 2 << 1;
    k = 63;
    start = 0;

    while (start < N) {
        zeta = plantard_zetas[k];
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
static void invntt_3(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;
    int32_t zeta_reduce = plantard_zetas[0];

    len = 2 << 2;
    k = 31;
    start = 0;

    while (start < N) {
        zeta = plantard_zetas[k];
        zeta = -zeta;
        k -= 1;

        j = start;
        cmp = start + len;

        while (j < cmp) {
            offset = j + len;
            a_jlen = rp[offset];
            a_j = rp[j];
            t = a_j + a_jlen;
            t = plantard_mul_reduce(t, zeta_reduce);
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
static void invntt_4(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 2 << 3;
    k = 15;
    start = 0;

    while (start < N) {
        zeta = plantard_zetas[k];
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
static void invntt_5(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 2 << 4;
    k = 7;
    start = 0;

    while (start < N) {
        zeta = plantard_zetas[k];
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
// Automatically generated INVNTT Layer 6
static void invntt_6(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 2 << 5;
    k = 3;
    start = 0;

    while (start < N) {
        zeta = plantard_zetas[k];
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
// Automatically generated INVNTT Layer 7
static void invntt_7(int16_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int16_t a_j, a_jlen, t;
    int32_t zeta;

    len = 2 << 6;
    k = 1;
    start = 0;

    while (start < N) {
        zeta = plantard_zetas[k];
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

static void ntt_scale(int16_t rp[N]) {
    int32_t zeta_ninv = N_INV;
    for (int j = 0; j < N; j++) {
        rp[j] = plantard_mul_reduce(rp[j], zeta_ninv);
    }
}

void invntt(int16_t rp[N]) {
    invntt_1(rp);
    invntt_2(rp);
    invntt_3(rp);
    invntt_4(rp);
    invntt_5(rp);
    invntt_6(rp);
    invntt_7(rp);
    ntt_scale(rp);
}