#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>
#include "falcon_ntt.c"

// Falcon-1024 parameters
#define N 1024
#define Q 12289

// extern void ntt(int16_t *rp);
// extern void invntt(int16_t *rp);
// extern void ntt_scale(int16_t *rp);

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
    
    // Convert to centered representation [-q/2, q/2) before NTT
    for (size_t i = 0; i < N; i++) {
        if (poly[i] > Q/2) {
            poly[i] -= Q;
        }
    }
    print_stats(poly, "After centering");
    
    ntt(poly);
    print_stats(poly, "After NTT");
    
    invntt(poly);
    print_stats(poly, "After INVNTT");
    
    // Convert back to positive representation [0, q) after INTT
    for (size_t i = 0; i < N; i++) {
        if (poly[i] < 0) {
            poly[i] += Q;
        }
    }
    print_stats(poly, "After normalizing");
    
    // Compare
    int mismatches = 0;
    int first_mismatch = -1;
    for (int i = 0; i < N; i++) {
        int16_t expected = original[i] % Q;
        int16_t got = poly[i] % Q;
        if (got < 0) got += Q;
        if (expected < 0) expected += Q;
        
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
               first_mismatch, poly[first_mismatch], original[first_mismatch] % Q);
        printf("  First 10 got:      ");
        for (int i = 0; i < 10; i++) printf("%5d ", poly[i]);
        printf("\n");
        printf("  First 10 expected: ");
        for (int i = 0; i < 10; i++) printf("%5d ", original[i] % Q);
        printf("\n");
    }
    
    return mismatches == 0;
}

int main() {
    printf("=============================================\n");
    printf("Falcon-1024 NTT/INVNTT Roundtrip Test Suite\n");
    printf("N = %d, Q = %d\n", N, Q);
    printf("=============================================\n");
    
    int16_t poly[N];
    int pass = 0, fail = 0;

    // Test 1: All ones
    for (int i = 0; i < N; i++) poly[i] = 1;
    if (test_roundtrip("All ones", poly)) pass++; else fail++;
    
    // Test 2: All zeros
    for (int i = 0; i < N; i++) poly[i] = 0;
    if (test_roundtrip("All zeros", poly)) pass++; else fail++;
    
    // Test 3: Single impulse at position 0
    for (int i = 0; i < N; i++) poly[i] = (i == 0) ? 1 : 0;
    if (test_roundtrip("Impulse at [0]", poly)) pass++; else fail++;
    
    // Test 4: Single impulse at position 1
    for (int i = 0; i < N; i++) poly[i] = (i == 1) ? 1 : 0;
    if (test_roundtrip("Impulse at [1]", poly)) pass++; else fail++;
    
    // Test 5: Single impulse at position 2
    for (int i = 0; i < N; i++) poly[i] = (i == 2) ? 1 : 0;
    if (test_roundtrip("Impulse at [2]", poly)) pass++; else fail++;
    
    // Test 6: Single impulse at position 3
    for (int i = 0; i < N; i++) poly[i] = (i == 3) ? 1 : 0;
    if (test_roundtrip("Impulse at [3]", poly)) pass++; else fail++;
    
    // Test 7: Alternating 0, 1
    for (int i = 0; i < N; i++) poly[i] = i % 2;
    if (test_roundtrip("Alternating 0,1", poly)) pass++; else fail++;
    
    // Test 8: Alternating 1, Q-1 (represents 1, -1 unsigned)
    for (int i = 0; i < N; i++) poly[i] = (i % 2 == 0) ? 1 : Q - 1;
    if (test_roundtrip("Alternating 1, Q-1", poly)) pass++; else fail++;
    
    // Test 9: Linear ramp
    for (int i = 0; i < N; i++) poly[i] = i % Q;
    if (test_roundtrip("Linear ramp (0..1023)", poly)) pass++; else fail++;
    
    // Test 10: All Q-1 (represents -1 unsigned)
    for (int i = 0; i < N; i++) poly[i] = Q - 1;
    if (test_roundtrip("All Q-1", poly)) pass++; else fail++;
    
    // Test 11: All Q/2
    for (int i = 0; i < N; i++) poly[i] = Q / 2;
    if (test_roundtrip("All Q/2", poly)) pass++; else fail++;
    
    // Test 12: Pseudo-random (LCG)
    for (int i = 0; i < N; i++) poly[i] = (int16_t)((i * 1337 + 42) % Q);
    if (test_roundtrip("Pseudo-random (1337i+42)", poly)) pass++; else fail++;
    
    // Test 13: Different pseudo-random
    for (int i = 0; i < N; i++) poly[i] = (int16_t)((i * 7919 + 1013) % Q);
    if (test_roundtrip("Pseudo-random (7919i+1013)", poly)) pass++; else fail++;
    
    // Test 14: Larger pseudo-random values
    for (int i = 0; i < N; i++) poly[i] = (int16_t)(((long long)i * 12345 + 6789) % Q);
    if (test_roundtrip("Pseudo-random (large)", poly)) pass++; else fail++;
    
    // Test 15: Values near Q/2
    for (int i = 0; i < N; i++) poly[i] = Q/2 + (i % 1000) - 500;
    if (test_roundtrip("Values near Q/2", poly)) pass++; else fail++;
    
    // Test 16: Only even indices nonzero
    for (int i = 0; i < N; i++) poly[i] = (i % 2 == 0) ? 1000 : 0;
    if (test_roundtrip("Even indices = 1000", poly)) pass++; else fail++;
    
    // Test 17: Only odd indices nonzero
    for (int i = 0; i < N; i++) poly[i] = (i % 2 == 0) ? 0 : 1000;
    if (test_roundtrip("Odd indices = 1000", poly)) pass++; else fail++;
    
    // Test 18: Single value at [0]
    for (int i = 0; i < N; i++) poly[i] = 0;
    poly[0] = 5000;
    if (test_roundtrip("Single 5000 at [0]", poly)) pass++; else fail++;
    
    // Test 19: Single value at [1]
    for (int i = 0; i < N; i++) poly[i] = 0;
    poly[1] = 5000;
    if (test_roundtrip("Single 5000 at [1]", poly)) pass++; else fail++;
    
    // Test 20: Max value stress test
    for (int i = 0; i < N; i++) poly[i] = Q - 1;
    poly[0] = 0;
    if (test_roundtrip("All Q-1 except [0]=0", poly)) pass++; else fail++;
    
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