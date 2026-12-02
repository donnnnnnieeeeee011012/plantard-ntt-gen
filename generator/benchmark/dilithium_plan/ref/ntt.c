#include <stdint.h>
#include "params.h"
#include "ntt.h"
#include "reduce.h"

// static const int32_t zetas[N] = {
//          0,    25847, -2608894,  -518909,   237124,  -777960,  -876248,   466468,
//    1826347,  2353451,  -359251, -2091905,  3119733, -2884855,  3111497,  2680103,
//    2725464,  1024112, -1079900,  3585928,  -549488, -1119584,  2619752, -2108549,
//   -2118186, -3859737, -1399561, -3277672,  1757237,   -19422,  4010497,   280005,
//    2706023,    95776,  3077325,  3530437, -1661693, -3592148, -2537516,  3915439,
//   -3861115, -3043716,  3574422, -2867647,  3539968,  -300467,  2348700,  -539299,
//   -1699267, -1643818,  3505694, -3821735,  3507263, -2140649, -1600420,  3699596,
//     811944,   531354,   954230,  3881043,  3900724, -2556880,  2071892, -2797779,
//   -3930395, -1528703, -3677745, -3041255, -1452451,  3475950,  2176455, -1585221,
//   -1257611,  1939314, -4083598, -1000202, -3190144, -3157330, -3632928,   126922,
//    3412210,  -983419,  2147896,  2715295, -2967645, -3693493,  -411027, -2477047,
//    -671102, -1228525,   -22981, -1308169,  -381987,  1349076,  1852771, -1430430,
//   -3343383,   264944,   508951,  3097992,    44288, -1100098,   904516,  3958618,
//   -3724342,    -8578,  1653064, -3249728,  2389356,  -210977,   759969, -1316856,
//     189548, -3553272,  3159746, -1851402, -2409325,  -177440,  1315589,  1341330,
//    1285669, -1584928,  -812732, -1439742, -3019102, -3881060, -3628969,  3839961,
//    2091667,  3407706,  2316500,  3817976, -3342478,  2244091, -2446433, -3562462,
//     266997,  2434439, -1235728,  3513181, -3520352, -3759364, -1197226, -3193378,
//     900702,  1859098,   909542,   819034,   495491, -1613174,   -43260,  -522500,
//    -655327, -3122442,  2031748,  3207046, -3556995,  -525098,  -768622, -3595838,
//     342297,   286988, -2437823,  4108315,  3437287, -3342277,  1735879,   203044,
//    2842341,  2691481, -2590150,  1265009,  4055324,  1247620,  2486353,  1595974,
//   -3767016,  1250494,  2635921, -3548272, -2994039,  1869119,  1903435, -1050970,
//   -1333058,  1237275, -3318210, -1430225,  -451100,  1312455,  3306115, -1962642,
//   -1279661,  1917081, -2546312, -1374803,  1500165,   777191,  2235880,  3406031,
//    -542412, -2831860, -1671176, -1846953, -2584293, -3724270,   594136, -3776993,
//   -2013608,  2432395,  2454455,  -164721,  1957272,  3369112,   185531, -1207385,
//   -3183426,   162844,  1616392,  3014001,   810149,  1652634, -3694233, -1799107,
//   -3038916,  3523897,  3866901,   269760,  2213111,  -975884,  1717735,   472078,
//    -426683,  1723600, -1803090,  1910376, -1667432, -1104333,  -260646, -3833893,
//   -2939036, -2235985,  -420899, -2286327,   183443,  -976891,  1612842, -3545687,
//    -554416,  3919660,   -48306, -1362209,  3937738,  1400424,  -846154,  1976782
// };

// /*************************************************
// * Name:        ntt
// *
// * Description: Forward NTT, in-place. No modular reduction is performed after
// *              additions or subtractions. Output vector is in bitreversed order.
// *
// * Arguments:   - uint32_t p[N]: input/output coefficient array
// **************************************************/
// void ntt(int32_t a[N]) {
//   unsigned int len, start, j, k;
//   int32_t zeta, t;

//   k = 0;
//   for(len = 128; len > 0; len >>= 1) {
//     for(start = 0; start < N; start = j + len) {
//       zeta = zetas[++k];
//       for(j = start; j < start + len; ++j) {
//         t = montgomery_reduce((int64_t)zeta * a[j + len]);
//         a[j + len] = a[j] - t;
//         a[j] = a[j] + t;
//       }
//     }
//   }
// }

// /*************************************************
// * Name:        invntt_tomont
// *
// * Description: Inverse NTT and multiplication by Montgomery factor 2^32.
// *              In-place. No modular reductions after additions or
// *              subtractions; input coefficients need to be smaller than
// *              Q in absolute value. Output coefficient are smaller than Q in
// *              absolute value.
// *
// * Arguments:   - uint32_t p[N]: input/output coefficient array
// **************************************************/
// void invntt_tomont(int32_t a[N]) {
//   unsigned int start, len, j, k;
//   int32_t t, zeta;
//   const int32_t f = 41978; // mont^2/256

//   k = 256;
//   for(len = 1; len < N; len <<= 1) {
//     for(start = 0; start < N; start = j + len) {
//       zeta = -zetas[--k];
//       for(j = start; j < start + len; ++j) {
//         t = a[j];
//         a[j] = t + a[j + len];
//         a[j + len] = t - a[j + len];
//         a[j + len] = montgomery_reduce((int64_t)zeta * a[j + len]);
//       }
//     }
//   }

//   for(j = 0; j < N; ++j) {
//     a[j] = montgomery_reduce((int64_t)f * a[j]);
//   }
// }

#define N            256
#define Q            8380417
#define PLAN_ALPHA   8
#define PLAN_ENLARGE (1 << 8)
static const int64_t N_INV = -72057585439597561;


static const int64_t plantard_zetas[256] = {
  2201172575746, -7863079302046539641, 8288750859434465318, 8279739258909364132, -7047040794213066872, -6347578587163640000, -6924180145725268194, -7046899919168219174, 
  -1324408118892148701, 7797620831989026436, 5904178785850661821, 4688259859699270849, 8287121991728413809, -2212704518869611853, 1227061261729813591, -2688021322530896626, 
  -7418719789490536518, -8943480837399596562, 5862554612443318533, -3686116612931685950, -7757905075204854306, -955584044445420686, 1489291353023500565, -2940625686150849480, 
  -7105112129106378910, 3773459140737258754, 5401640080945135142, 3215292402497497299, -1414535130006039286, -7891419398959260151, 6197707349998870964, 5026890449924500827, 
  7929103473456019385, 7006063765542992697, 6032408094250703243, -7894386579591364791, -6847447269734787653, 4625566062396893718, 8154954785590364077, 2553085041292559330, 
  867587768384851536, 2044336828550855209, 2411314119206532932, -7718147496141743017, 4560453176433772522, -8846488369021956441, 7136139857734084411, 4745838131935615944, 
  7517156227077865544, 3872626367619735213, -1799537822884495125, -7868016532133936309, 8269343120834119164, -4261027670955141767, -3779386898483740798, -8694748336340379660, 
  -6377488120122866896, 7026922076870754993, 1225736155839214932, 8519235639840753830, 6421564399779590430, 4080546927952058835, 7365041995058412064, 4090694333526244587, 
  6764223135818434274, 2812273112086566323, -5801130891717146429, 8478949779359463673, 9208323720540693186, -7093954385319926074, -6870828124834354041, -603253356108752072, 
  5522697969093398433, 4464237721975370487, 4264925947586786663, -8399069226585667376, 6188136651639530476, -6567816909229834223, -2442236191550602657, 9152669273135549468, 
  3363536973128790573, 1062393742510884766, 2528834723025573555, -6520454278917522983, -1244989812359258915, 373512572033065467, 5420264202108515975, -7339552416631281694, 
  -9171020448899537885, -7678532993296055171, 4375521662482532628, -7037694615456452403, 3821924558510018380, 518171432538469675, -7154149851748832310, 7172426187645245390, 
  -5677380969508746657, 3935571098595747306, -5263199532966211354, -4963043238192433167, 7664936350295676563, -9207317784673577591, -2861559567230078939, -5199308297782628790, 
  -2900436677262892115, 5417937562695953212, 6682715916511162215, 1367289161840242547, 8587813171438098100, -2700092552936283754, 6440225940876758934, 7427306563708518865, 
  2985776138024536712, -6109915782987846123, 5906340337320043689, -6116591939410081564, -7632929099871764412, 5090955577741567269, -1437971014419999306, -1010697003396931065, 
  767795408490863417, -721650026612939317, 2225876335562871623, -5182033495408179814, -8405457029400480185, -4231210587244096173, -4923419930656442340, 3839960966595675223, 
  3858655525281480, -4260193426548934305, -5854073494508971959, -3204665141301799075, 5856017129893355044, -3918586851001296706, -130194955510181958, 6102971083511369758, 
  2602320869466829805, 191959857985594581, 1401986245151715432, -8728322821638222451, -8709478583217267089, -5054766099423739081, -7230664811654314068, -8181639600726124134, 
  -61219011676627791, 1810554691626100264, 2221786556917136888, -5401996670902405876, -4357214510170059114, 3514880794746733204, -8709916616559840400, -8275231257474237793, 
  -3709312569534889735, -7507248749314436028, 5895352083821923239, -8296104977010030305, -7816377023506951986, 1399848906580666763, -551274866905102975, -5404708515515724064, 
  -9126642608599937249, -3901772093695178495, 4827034985909707919, -3801618741498768149, 5255328139835346226, -7950085050448023415, -590917984994275510, -7000732525564537623, 
  8248343934461509170, 5054110149996166988, 2729258089564908746, -8449154707374175530, 7034234372167380821, 5817655094243266264, 2760688632773975632, -27331959873029170, 
  6599597438878444610, 312203312280832118, -196566912186629456, 5531586303954257883, -2982351113496677051, 1349842668004885439, -2884110580268589356, -4883228720595909230, 
  -1009765907397390811, -4230640483546978145, 8893168635835786645, -7642623063895346636, 4488507850795537970, -4137935899346889835, -1802234259289783096, -4796278001508819088, 
  -3573282305526407033, 4634097807300482433, -5226468566194749828, -4476760192758785397, 1290417611977490052, -2596531785592619712, 1162177297714569905, -6038721057197940712, 
  -3251098876787145805, 4389239369974577228, 5483836267268615474, -3066583384452721770, 1118034982880574013, -2614739885139184687, -1595418687590483605, -4038108320691689791, 
  -6677789692286644273, -744920823083718442, 5828691773538053110, 6624974757504211970, -5751340368053788143, 9131496194129455597, 1649948335809421485, -8854766979079334448, 
  8761985353839095054, 5654836559987963476, -3556060331293775944, 3793124416528967106, 3665652311494982061, 4464061628169310864, 2561280006792059016, -7416351327799034594, 
  8792960254324982667, -26147729027278208, -3016744434992697087, 6648406239573020500, 7403736407767438382, 472987963076146265, 1200466694669659091, -1695873600429771055, 
  6835869101986367469, -2428650554413102774, 1118514838502086484, -1218828876296526235, 1893325383991850115, 7550981646049343298, 308701246712821374, -3332909857909870713, 
  -4809746976499804470, 6875939247555234588, 5191185970978128699, -4827362960623493965, -6635258635778093928, -3779003894455561119, 6440749819949786311, -864415878703202583, 
  -666966296313699269, 7772844433476437539, -8748527384710988397, -8306633185439819990, 4182342354889975161, -1721041807660842613, 2321088055326733810, -1610012461767674827};


static inline int32_t plantard_mul_reduce(int32_t a, int64_t b) {
    int64_t t = (int64_t)((uint64_t)(int64_t)a * (uint64_t)b);
    t = ((t >> 32) + (1LL << 8)) * 8380417;
    return (int32_t)(t >> 32);
}

static void poly_reduce(int32_t rp[N]) {
    int64_t one_enc = plantard_zetas[0];
    for (int j = 0; j < N; j++) {
        rp[j] = plantard_mul_reduce(rp[j], one_enc);
    }
}

// Automatically generated NTT Layer 1
static void ntt_1(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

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
static void ntt_2(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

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
static void ntt_3(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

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
static void ntt_4(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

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
static void ntt_5(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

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
static void ntt_6(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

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
static void ntt_7(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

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
// Automatically generated NTT Layer 8
static void ntt_8(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 0;
    k = 127;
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

void ntt(int32_t rp[N]) {
    ntt_1(rp);
    ntt_2(rp);
    ntt_3(rp);
    ntt_4(rp);
    ntt_5(rp);
    ntt_6(rp);
    ntt_7(rp);
    ntt_8(rp);
    poly_reduce(rp);
}


// Automatically generated INVNTT Layer 1
static void invntt_1(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 0;
    k = 255;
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
static void invntt_2(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 1;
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
// Automatically generated INVNTT Layer 3
static void invntt_3(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 2;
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
// Automatically generated INVNTT Layer 4
static void invntt_4(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 3;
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
static void invntt_5(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 4;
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
// Automatically generated INVNTT Layer 6
static void invntt_6(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 5;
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
// Automatically generated INVNTT Layer 7
static void invntt_7(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 6;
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
// Automatically generated INVNTT Layer 8
static void invntt_8(int32_t rp[N]) {
    int len, start, j, cmp, offset, k;
    int32_t a_j, a_jlen, t;
    int64_t zeta;

    len = 1 << 7;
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

static void ntt_scale(int32_t rp[N]) {
    int64_t zeta_ninv = N_INV;
    for (int j = 0; j < N; j++) {
        rp[j] = plantard_mul_reduce(rp[j], zeta_ninv);
    }
}

void invntt(int32_t rp[N]) {
    invntt_1(rp);
    invntt_2(rp);
    invntt_3(rp);
    invntt_4(rp);
    invntt_5(rp);
    invntt_6(rp);
    invntt_7(rp);
    invntt_8(rp);
    ntt_scale(rp);
}