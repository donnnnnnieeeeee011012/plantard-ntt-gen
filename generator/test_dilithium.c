#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>
#include "dilithium_ntt.c"
// Dilithium parameters
#define N 256
#define Q 8380417

// extern void ntt(int32_t *rp);
// extern void invntt(int32_t *rp);
// extern void ntt_scale(int32_t *rp);

// ============== Timing Functions ==============

static inline uint64_t rdtsc_begin(void) {
    unsigned cycles_low, cycles_high;
    asm volatile (
        "CPUID\n\t"
        "RDTSC\n\t"
        "mov %%edx, %0\n\t"
        "mov %%eax, %1\n\t"
        : "=r" (cycles_high), "=r" (cycles_low)
        :: "%rax", "%rbx", "%rcx", "%rdx"
    );
    return ((uint64_t)cycles_high << 32) | cycles_low;
}

static inline uint64_t rdtsc_end(void) {
    unsigned cycles_low, cycles_high;
    asm volatile(
        "RDTSCP\n\t"
        "mov %%edx, %0\n\t"
        "mov %%eax, %1\n\t"
        "CPUID\n\t"
        : "=r" (cycles_high), "=r" (cycles_low)
        :: "%rax", "%rbx", "%rcx", "%rdx"
    );
    return ((uint64_t)cycles_high << 32) | cycles_low;
}

// ============== Statistics ==============

typedef struct {
    uint64_t min;
    uint64_t max;
    uint64_t count;
    double mean;
    double m2;  // For Welford's algorithm
} BenchStats;

void init_stats(BenchStats *s) {
    s->min = UINT64_MAX;
    s->max = 0;
    s->count = 0;
    s->mean = 0;
    s->m2 = 0;
}

void update_stats(BenchStats *s, uint64_t value) {
    if (value < s->min) s->min = value;
    if (value > s->max) s->max = value;
    s->count++;
    
    // Welford's online algorithm for mean and variance
    double delta = (double)value - s->mean;
    s->mean += delta / s->count;
    double delta2 = (double)value - s->mean;
    s->m2 += delta * delta2;
}

double get_stddev(BenchStats *s) {
    if (s->count < 2) return 0;
    double variance = s->m2 / (s->count - 1);
    
    // Newton-Raphson square root approximation
    if (variance <= 0) return 0;
    double x = variance;
    for (int i = 0; i < 15; i++) {
        x = (x + variance / x) / 2.0;
    }
    return x;
}

void print_stats_line(const char *name, BenchStats *s) {
    printf("  %-15s: avg %10.1f | min %8lu | max %8lu | stddev %8.1f\n",
           name, s->mean, s->min, s->max, get_stddev(s));
}

// ============== Random Data Generation ==============

static uint64_t lcg_state = 12345;

void seed_rand(uint64_t seed) {
    lcg_state = seed;
}

int32_t rand_mod_q(void) {
    lcg_state = lcg_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return (int32_t)((lcg_state >> 33) % Q);
}

void fill_random(int32_t *poly) {
    for (int i = 0; i < N; i++) {
        poly[i] = rand_mod_q();
    }
}

void fill_centered_random(int32_t *poly) {
    for (int i = 0; i < N; i++) {
        int32_t val = rand_mod_q();
        if (val > Q/2) val -= Q;
        poly[i] = val;
    }
}

// ============== Correctness Verification ==============

int verify_correctness(int iterations) {
    int32_t poly[N];
    int32_t original[N];
    int errors = 0;
    
    printf("Verifying correctness with %d random tests...\n", iterations);
    
    for (int i = 0; i < iterations; i++) {
        seed_rand(i * 12345 + 67890);
        fill_random(original);
        memcpy(poly, original, sizeof(poly));
        
        // Center
        for (int j = 0; j < N; j++) {
            if (poly[j] > Q/2) poly[j] -= Q;
        }
        
        ntt(poly);
        invntt(poly);
        
        // Normalize
        for (int j = 0; j < N; j++) {
            if (poly[j] < 0) poly[j] += Q;
        }
        
        // Verify
        for (int j = 0; j < N; j++) {
            int32_t expected = original[j] % Q;
            int32_t got = poly[j] % Q;
            if (got < 0) got += Q;
            if (expected < 0) expected += Q;
            
            if (got != expected) {
                errors++;
                if (errors <= 3) {
                    printf("  Error in iter %d, idx %d: got %d, expected %d\n",
                           i, j, got, expected);
                }
            }
        }
    }
    
    if (errors == 0) {
        printf("  ✓ All %d tests passed\n", iterations);
    } else {
        printf("  ✗ %d total errors\n", errors);
    }
    
    return errors;
}

// ============== Benchmark Functions ==============

void benchmark_ntt_only(int iterations, int warmup) {
    int32_t poly[N];
    BenchStats stats;
    init_stats(&stats);
    
    // Warmup
    for (int i = 0; i < warmup; i++) {
        fill_centered_random(poly);
        ntt(poly);
    }
    
    // Benchmark
    for (int i = 0; i < iterations; i++) {
        fill_centered_random(poly);
        
        uint64_t start = rdtsc_begin();
        ntt(poly);
        uint64_t end = rdtsc_end();
        
        update_stats(&stats, end - start);
    }
    
    print_stats_line("NTT", &stats);
}

void benchmark_invntt_only(int iterations, int warmup) {
    int32_t poly[N];
    BenchStats stats;
    init_stats(&stats);
    
    // Warmup
    for (int i = 0; i < warmup; i++) {
        fill_centered_random(poly);
        ntt(poly);
        invntt(poly);
    }
    
    // Benchmark (measure only INVNTT, data already in NTT domain)
    for (int i = 0; i < iterations; i++) {
        fill_centered_random(poly);
        ntt(poly);  // Transform to NTT domain
        
        uint64_t start = rdtsc_begin();
        invntt(poly);
        uint64_t end = rdtsc_end();
        
        update_stats(&stats, end - start);
    }
    
    print_stats_line("INVNTT", &stats);
}

void benchmark_ntt_invntt(int iterations, int warmup) {
    int32_t poly[N];
    BenchStats stats;
    init_stats(&stats);
    
    // Warmup
    for (int i = 0; i < warmup; i++) {
        fill_centered_random(poly);
        ntt(poly);
        invntt(poly);
    }
    
    // Benchmark
    for (int i = 0; i < iterations; i++) {
        fill_centered_random(poly);
        
        uint64_t start = rdtsc_begin();
        ntt(poly);
        invntt(poly);
        uint64_t end = rdtsc_end();
        
        update_stats(&stats, end - start);
    }
    
    print_stats_line("NTT + INVNTT", &stats);
}

void benchmark_full_roundtrip(int iterations, int warmup) {
    int32_t poly[N];
    int32_t original[N];
    BenchStats stats;
    init_stats(&stats);
    
    // Warmup
    for (int i = 0; i < warmup; i++) {
        fill_random(original);
        memcpy(poly, original, sizeof(poly));
        for (int j = 0; j < N; j++) {
            if (poly[j] > Q/2) poly[j] -= Q;
        }
        ntt(poly);
        invntt(poly);
        for (int j = 0; j < N; j++) {
            if (poly[j] < 0) poly[j] += Q;
        }
    }
    
    // Benchmark full roundtrip
    for (int i = 0; i < iterations; i++) {
        fill_random(original);
        memcpy(poly, original, sizeof(poly));
        
        uint64_t start = rdtsc_begin();
        
        // Center
        for (int j = 0; j < N; j++) {
            if (poly[j] > Q/2) poly[j] -= Q;
        }
        
        ntt(poly);
        invntt(poly);
        
        // Normalize
        for (int j = 0; j < N; j++) {
            if (poly[j] < 0) poly[j] += Q;
        }
        
        uint64_t end = rdtsc_end();
        
        update_stats(&stats, end - start);
    }
    
    print_stats_line("Full roundtrip", &stats);
}

// ============== Main ==============

int main(int argc, char *argv[]) {
    int iterations = 10000;
    int warmup = 1000;
    int verify_count = 100;
    
    // Parse command line arguments
    if (argc > 1) iterations = atoi(argv[1]);
    if (argc > 2) warmup = atoi(argv[2]);
    if (argc > 3) verify_count = atoi(argv[3]);
    
    printf("=============================================\n");
    printf("  Dilithium NTT/INVNTT Benchmark\n");
    printf("=============================================\n");
    printf("  N = %d, Q = %d\n", N, Q);
    printf("  Iterations: %d, Warmup: %d\n", iterations, warmup);
    printf("=============================================\n\n");
    
    // Step 1: Verify correctness
    int errors = verify_correctness(verify_count);
    if (errors > 0) {
        printf("\nAborting benchmark due to correctness errors.\n");
        return 1;
    }
    
    // Step 2: Run benchmarks
    printf("\n=============================================\n");
    printf("  Benchmark Results (cycles)\n");
    printf("=============================================\n");
    
    seed_rand(42);
    benchmark_ntt_only(iterations, warmup);
    
    seed_rand(42);
    benchmark_invntt_only(iterations, warmup);
    
    seed_rand(42);
    benchmark_ntt_invntt(iterations, warmup);
    
    seed_rand(42);
    benchmark_full_roundtrip(iterations, warmup);
    
    printf("=============================================\n");
    
    // Summary
    printf("\nUsage: %s [iterations] [warmup] [verify_count]\n", argv[0]);
    printf("Default: %s 10000 1000 100\n", argv[0]);
    
    return 0;
}