#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "cpucycles.h"
#include "speed_print.h"
#include "falcon_ntt.c"

#define NTESTS 10000
#define N 1024                         // Falcon-1024

uint64_t t[NTESTS];

int main(void)
{
  unsigned int i;
  uint16_t ap[N];                      // or whatever poly type Falcon uses

  for (i = 0; i < NTESTS; i++) {
    t[i] = cpucycles();
    ntt(ap,10);                  // e.g. mq_NTT(ap, 10) for Falcon-1024
  }
  print_results("NTT: ", t, NTESTS);

  for (i = 0; i < NTESTS; i++) {
    t[i] = cpucycles();
    invntt(ap,10);
  }
  print_results("INVNTT: ", t, NTESTS);

  for (i = 0; i < NTESTS; i++) {
    t[i] = cpucycles();
    ntt(ap,10);
    invntt(ap,10);
  }
  print_results("NTT + INVNTT: ", t, NTESTS);

  return 0;
}