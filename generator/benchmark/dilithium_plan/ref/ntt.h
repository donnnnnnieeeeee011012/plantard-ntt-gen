#ifndef NTT_H
#define NTT_H

#include <stdint.h>
#include "params.h"

#define ntt DILITHIUM_NAMESPACE(ntt)
void ntt(int32_t a[N]);

#define invntt DILITHIUM_NAMESPACE(invntt)
void invntt(int32_t a[N]);

// #define plantard_zetas DILITHIUM_NAMESPACE(plantard_zetas)
// extern const int64_t plantard_zetas[256];
#endif
