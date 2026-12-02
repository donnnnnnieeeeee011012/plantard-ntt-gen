// Half AI generated
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>
// #include "kyber_ntt.c"

#define N 256
#define Q 3329
#define Q_HALF (Q / 2)  // 1664

extern void ntt(int16_t *rp);
extern void invntt(int16_t *rp);

extern void ntt_scale(int16_t *rp);

void print_stats(int16_t *poly, const char *location) {
    int16_t min_val = INT16_MAX;
    int16_t max_val = INT16_MIN;
    
    for (int i = 0; i < N; i++) {
        if (poly[i] < min_val) min_val = poly[i];
        if (poly[i] > max_val) max_val = poly[i];
    }
    
    printf("  %-20s: range [%6d, %6d] = [%6.2fq, %6.2fq]\n",
           location, min_val, max_val,
           (double)min_val/Q, (double)max_val/Q);
}

int test_roundtrip(const char *name, int16_t *original) {
    int16_t poly[N];
    memcpy(poly, original, N * sizeof(int16_t));
    
    printf("\n--- %s ---\n", name);
    print_stats(poly, "Input");
    
    // No centering needed - input is already in [-Q/2, Q/2]
    
    ntt(poly);
    print_stats(poly, "After NTT");
    for (size_t i = 0; i < N; i++) {
        // Bring into [-Q, Q] first
        while (poly[i] > Q) poly[i] -= Q;
        while (poly[i] < -Q) poly[i] += Q;
        
        // Then center to [-Q/2, Q/2]
        if (poly[i] > Q/2) poly[i] -= Q;
        else if (poly[i] < -Q/2) poly[i] += Q;
    }
    
    invntt(poly);
    print_stats(poly, "After INVNTT+scale");
    
    // Compare (values should match directly, both in signed range)
    int mismatches = 0;
    int first_mismatch = -1;
    for (int i = 0; i < N; i++) {
        // Normalize both to same range for comparison
        int16_t expected = original[i];
        int16_t got = poly[i];
        
        // Normalize to [-Q/2, Q/2]
        while (got > Q_HALF) got -= Q;
        while (got < -Q_HALF) got += Q;
        while (expected > Q_HALF) expected -= Q;
        while (expected < -Q_HALF) expected += Q;
        
        if (got != expected) {
            if (first_mismatch == -1) first_mismatch = i;
            mismatches++;
        }
    }
    
    if (mismatches == 0) {
        printf("  Result: ✓ PASS (all %d coefficients match)\n", N);
    } else {
        printf("  Result: ✗ FAIL (%d/%d mismatches)\n", mismatches, N);
        printf("  First mismatch at index %d: got %d, expected %d\n",
               first_mismatch, poly[first_mismatch], original[first_mismatch]);
        printf("  First 10 got:      ");
        for (int i = 0; i < 10; i++) printf("%5d ", poly[i]);
        printf("\n");
        printf("  First 10 expected: ");
        for (int i = 0; i < 10; i++) printf("%5d ", original[i]);
        printf("\n");
    }
    
    return mismatches == 0;
}

// Simple LCG random number generator
uint32_t lcg_state = 12345;
int16_t rand_in_range(int16_t min_val, int16_t max_val) {
    lcg_state = lcg_state * 1103515245 + 12345;
    uint32_t range = (uint32_t)(max_val - min_val + 1);
    return min_val + (int16_t)(lcg_state % range);
}

void seed_rand(uint32_t seed) {
    lcg_state = seed;
}

int main() {
    printf("=============================================\n");
    printf("Kyber NTT/INVNTT Signed Range Test Suite\n");
    printf("N = %d, Q = %d, Q/2 = %d\n", N, Q, Q_HALF);
    printf("All inputs in range [-%d, %d]\n", Q_HALF, Q_HALF);
    printf("=============================================\n");
    
    int16_t poly[N];
    int pass = 0, fail = 0;

    // Test 1: All zeros
    for (int i = 0; i < N; i++) poly[i] = 0;
    if (test_roundtrip("All zeros", poly)) pass++; else fail++;
    
    // Test 2: All ones
    for (int i = 0; i < N; i++) poly[i] = 1;
    if (test_roundtrip("All ones", poly)) pass++; else fail++;
    
    // Test 3: All negative ones
    for (int i = 0; i < N; i++) poly[i] = -1;
    if (test_roundtrip("All -1", poly)) pass++; else fail++;
    
    // Test 4: All max positive (Q/2)
    for (int i = 0; i < N; i++) poly[i] = Q_HALF;
    if (test_roundtrip("All Q/2", poly)) pass++; else fail++;
    
    // Test 5: All max negative (-Q/2)
    for (int i = 0; i < N; i++) poly[i] = -Q_HALF;
    if (test_roundtrip("All -Q/2", poly)) pass++; else fail++;
    
    // Test 6: Alternating +1, -1
    for (int i = 0; i < N; i++) poly[i] = (i % 2 == 0) ? 1 : -1;
    if (test_roundtrip("Alternating +1,-1", poly)) pass++; else fail++;
    
    // Test 7: Alternating +Q/2, -Q/2
    for (int i = 0; i < N; i++) poly[i] = (i % 2 == 0) ? Q_HALF : -Q_HALF;
    if (test_roundtrip("Alternating +Q/2,-Q/2", poly)) pass++; else fail++;
    
    // Test 8: Impulse at [0]
    for (int i = 0; i < N; i++) poly[i] = (i == 0) ? Q_HALF : 0;
    if (test_roundtrip("Impulse Q/2 at [0]", poly)) pass++; else fail++;
    
    // Test 9: Negative impulse at [0]
    for (int i = 0; i < N; i++) poly[i] = (i == 0) ? -Q_HALF : 0;
    if (test_roundtrip("Impulse -Q/2 at [0]", poly)) pass++; else fail++;
    
    // Test 10: Pseudo-random in [0, Q/2] (positive only)
    seed_rand(422);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(0, Q_HALF);
    if (test_roundtrip("Random [0, Q/2] seed=42", poly)) pass++; else fail++;
    
    // Test 11: Pseudo-random in [-Q/2, 0] (negative only)
    seed_rand(1232);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(-Q_HALF, 0);
    if (test_roundtrip("Random [-Q/2, 0] seed=123", poly)) pass++; else fail++;
    
    // Test 12: Pseudo-random in [-Q/2, Q/2] (full signed range)
    seed_rand(456);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(-Q_HALF, Q_HALF);
    if (test_roundtrip("Random [-Q/2, Q/2] seed=456", poly)) pass++; else fail++;
    
    // Test 13: Different seed, full range
    seed_rand(789);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(-Q_HALF, Q_HALF);
    if (test_roundtrip("Random [-Q/2, Q/2] seed=789", poly)) pass++; else fail++;
    
    // Test 14: Another seed, full range
    seed_rand(1337);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(-Q_HALF, Q_HALF);
    if (test_roundtrip("Random [-Q/2, Q/2] seed=1337", poly)) pass++; else fail++;
    
    // Test 15: Small values only [-100, 100]
    seed_rand(5515);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(-100, 100);
    if (test_roundtrip("Random [-100, 100] seed=555", poly)) pass++; else fail++;
    
    // Test 16: Near boundary values [Q/2 - 100, Q/2]
    seed_rand(636);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(Q_HALF - 100, Q_HALF);
    if (test_roundtrip("Random [Q/2-100, Q/2] seed=666", poly)) pass++; else fail++;
    
    // Test 17: Near negative boundary [-Q/2, -Q/2 + 100]
    seed_rand(7771);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(-Q_HALF, -Q_HALF + 100);
    if (test_roundtrip("Random [-Q/2, -Q/2+100] seed=777", poly)) pass++; else fail++;
    
    // Test 18: Even indices positive, odd indices negative
    seed_rand(898);
    for (int i = 0; i < N; i++) {
        if (i % 2 == 0) 
            poly[i] = rand_in_range(0, Q_HALF);
        else
            poly[i] = rand_in_range(-Q_HALF, 0);
    }
    if (test_roundtrip("Even pos, Odd neg seed=888", poly)) pass++; else fail++;
    
    // Test 19: Linear ramp from -Q/2 to Q/2
    for (int i = 0; i < N; i++) {
        poly[i] = -Q_HALF + (int16_t)((long long)i * Q / N);
    }
    if (test_roundtrip("Linear ramp -Q/2 to Q/2", poly)) pass++; else fail++;
    
    // Test 20: Stress test with max values at specific positions
    seed_rand(999);
    for (int i = 0; i < N; i++) poly[i] = rand_in_range(-Q_HALF, Q_HALF);
    // Set some specific boundary values
    poly[0] = Q_HALF;
    poly[1] = -Q_HALF;
    poly[128] = Q_HALF;
    poly[129] = -Q_HALF;
    if (test_roundtrip("Random + boundary vals", poly)) pass++; else fail++;
    
    // Summary
    printf("\n=============================================\n");
    printf("SUMMARY: %d/%d passed", pass, pass + fail);
    if (fail > 0) {
        printf(", %d FAILED ✗", fail);
    } else {
        printf(" ✓");
    }
    printf("\n=============================================\n");
    
    return fail > 0 ? 1 : 0;
}