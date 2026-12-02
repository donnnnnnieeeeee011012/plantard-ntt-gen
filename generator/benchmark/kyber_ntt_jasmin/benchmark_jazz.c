/*============================================================================
 * NTT Benchmark Harness
 * Compile: gcc -O3 -o bench bench.c
 *============================================================================*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ITERATIONS 10000
#define WARMUP     100

#define N 256

#define Q 3329
extern void ntt(int16_t *rp);
extern void invntt(int16_t *rp);


/* ---- rdtsc ---- */
static inline uint64_t rdtsc_begin(void) {
    unsigned lo, hi;
    asm volatile("CPUID\n\tRDTSC\n\tmov %%edx,%0\n\tmov %%eax,%1"
        :"=r"(hi),"=r"(lo)::"%rax","%rbx","%rcx","%rdx");
    return ((uint64_t)hi<<32)|lo;
}
static inline uint64_t rdtsc_end(void) {
    unsigned lo, hi;
    asm volatile("RDTSCP\n\tmov %%edx,%0\n\tmov %%eax,%1\n\tCPUID"
        :"=r"(hi),"=r"(lo)::"%rax","%rbx","%rcx","%rdx");
    return ((uint64_t)hi<<32)|lo;
}
static int cmp_u64(const void*a,const void*b){
    uint64_t x=*(const uint64_t*)a, y=*(const uint64_t*)b;
    return (x>y)-(x<y);
}

static void print_stats(const char *label, uint64_t *r, int count) {
    qsort(r, count, sizeof(uint64_t), cmp_u64);
    uint64_t total = 0;
    for (int i = 0; i < count; i++) total += r[i];
    printf("  %-20s avg:%7lu  med:%7lu  min:%7lu  max:%7lu\n",
        label, total/count, r[count/2], r[0], r[count-1]);
}

int main(void) {
    int16_t poly[N], temp[N];
    uint64_t results[ITERATIONS];

    srand(42);
    for (int i = 0; i < N; i++)
        poly[i] = (int16_t)(rand() % Q);

    printf("NTT Benchmark (N=%d, q=%d, %d iterations)\n\n", N, Q, ITERATIONS);

    /* NTT */
    for (int i = 0; i < WARMUP; i++) { memcpy(temp,poly,sizeof(poly)); ntt(temp); }
    for (int i = 0; i < ITERATIONS; i++) {
        memcpy(temp, poly, sizeof(poly));
        uint64_t s = rdtsc_begin(); ntt(temp); uint64_t e = rdtsc_end();
        results[i] = e - s;
    }
    print_stats("NTT", results, ITERATIONS);

    /* INVNTT */
    int16_t ntt_poly[N];
    memcpy(ntt_poly, poly, sizeof(poly));
    ntt(ntt_poly);

    for (int i = 0; i < WARMUP; i++) { memcpy(temp,ntt_poly,sizeof(ntt_poly)); invntt(temp); }
    for (int i = 0; i < ITERATIONS; i++) {
        memcpy(temp, ntt_poly, sizeof(ntt_poly));
        uint64_t s = rdtsc_begin(); invntt(temp); uint64_t e = rdtsc_end();
        results[i] = e - s;
    }
    print_stats("INVNTT", results, ITERATIONS);

    /* NTT + INVNTT */
    for (int i = 0; i < WARMUP; i++) { memcpy(temp,poly,sizeof(poly)); ntt(temp); invntt(temp); }
    for (int i = 0; i < ITERATIONS; i++) {
        memcpy(temp, poly, sizeof(poly));
        uint64_t s = rdtsc_begin(); ntt(temp); invntt(temp); uint64_t e = rdtsc_end();
        results[i] = e - s;
    }
    print_stats("NTT+INVNTT", results, ITERATIONS);

    return 0;
}