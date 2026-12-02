#include <stdio.h>
#include <stdint.h>
#include "code.c"

#define Q 5218248641

// pointwise multiplication in NTT domain
void poly_mul_ntt(int64_t a[N], int64_t b[N], int64_t res[N]) {
    for (int i = 0; i < N; i++)
        res[i] = a[i] * b[i] % Q;
}

int main() {
    // Test 1: round trip with sequential values
    {
        int64_t poly[32], original[32];
        for (int i = 0; i < 32; i++)
            poly[i] = original[i] = i + 1;
        ntt(poly);
        invntt(poly);
        int ok = 1;
        for (int i = 0; i < 32; i++)
            if (poly[i] != original[i]) { ok = 0; break; }
        printf("Test 1 (sequential): %s\n", ok ? "PASS" : "FAIL");
    }

    // Test 2: round trip with random-ish values
    {
        int64_t poly[32], original[32];
        for (int i = 0; i < 32; i++)
            poly[i] = original[i] = (i * 12345 + 67890) % Q;
        ntt(poly);
        invntt(poly);
        int ok = 1;
        for (int i = 0; i < 32; i++)
            if (poly[i] != original[i]) { ok = 0; break; }
        printf("Test 2 (random-ish): %s\n", ok ? "PASS" : "FAIL");
    }

    // Test 3: zero polynomial
    {
        int64_t poly[32], original[32];
        for (int i = 0; i < 32; i++)
            poly[i] = original[i] = 0;
        ntt(poly);
        invntt(poly);
        int ok = 1;
        for (int i = 0; i < 32; i++)
            if (poly[i] != original[i]) { ok = 0; break; }
        printf("Test 3 (zero poly): %s\n", ok ? "PASS" : "FAIL");
    }


    // Test 4: polynomial multiplication
    {
        int64_t a[32], b[32], ntta[32], nttb[32];
        for (int i = 0; i < 32; i++) {
            a[i] = ntta[i] = (i + 1);
            b[i] = nttb[i] = (i + 1);
        }
        ntt(ntta);
        ntt(nttb);
        for (int i = 0; i < 32; i++)
            ntta[i] = ((__int128)ntta[i] * nttb[i]) % Q;
        invntt(ntta);

        // schoolbook a*b mod (x^32+1, q)
        int64_t ref[32] = {0};
        for (int i = 0; i < 32; i++)
            for (int j = 0; j < 32; j++) {
                int idx = i + j;
                if (idx < 32)
                    ref[idx] = (ref[idx] + a[i] * b[j]) % Q;
                else
                    ref[idx - 32] = (ref[idx - 32] - a[i] * b[j] % Q + Q) % Q;
            }

        int ok = 1;
        for (int i = 0; i < 32; i++) {
            int64_t got = ntta[i] % Q;
            if (got < 0) got += Q;
            if (got != ref[i]) {
                ok = 0;
                printf("MISMATCH at %d: got %ld expected %ld\n", i, got, ref[i]);
            }
        }
        printf("Test 4 (poly mul): %s\n", ok ? "PASS" : "FAIL");
    }
    // Test 5: poly mul with different values
    {
        int64_t a[32], b[32], ntta[32], nttb[32];
        for (int i = 0; i < 32; i++) {
            a[i] = ntta[i] = (i * 31 + 7) % Q;
            b[i] = nttb[i] = (i * 17 + 13) % Q;
        }
        ntt(ntta);
        ntt(nttb);
        for (int i = 0; i < 32; i++)
            ntta[i] = ((__int128)ntta[i] * nttb[i]) % Q;
        invntt(ntta);

        int64_t ref[32] = {0};
        for (int i = 0; i < 32; i++)
            for (int j = 0; j < 32; j++) {
                int idx = i + j;
                if (idx < 32)
                    ref[idx] = (ref[idx] + a[i] * b[j]) % Q;
                else
                    ref[idx - 32] = (ref[idx - 32] - a[i] * b[j] % Q + Q) % Q;
            }

        int ok = 1;
        for (int i = 0; i < 32; i++) {
            int64_t got = ntta[i] % Q;
            if (got < 0) got += Q;
            if (got != ref[i]) {
                ok = 0;
                printf("MISMATCH at %d: got %ld expected %ld\n", i, got, ref[i]);
            }
        }
        printf("Test 5 (poly mul different): %s\n", ok ? "PASS" : "FAIL");
    }

    // Test 6: poly mul with large coefficients close to q
    {
        int64_t a[32], b[32], ntta[32], nttb[32];
        for (int i = 0; i < 32; i++) {
            a[i] = ntta[i] = (Q - i - 1) % Q;
            b[i] = nttb[i] = (Q / 2 + i) % Q;
        }
        ntt(ntta);
        ntt(nttb);
        for (int i = 0; i < 32; i++)
            ntta[i] = ((__int128)ntta[i] * nttb[i]) % Q;
        invntt(ntta);

        int64_t ref[32] = {0};
        for (int i = 0; i < 32; i++)
            for (int j = 0; j < 32; j++) {
                int idx = i + j;
                if (idx < 32)
                    ref[idx] = (ref[idx] + (__int128)a[i] * b[j]) % Q;
                else
                    ref[idx - 32] = (ref[idx - 32] - (__int128)a[i] * b[j] % Q + Q) % Q;
            }

        int ok = 1;
        for (int i = 0; i < 32; i++) {
            int64_t got = ntta[i] % Q;
            if (got < 0) got += Q;
            if (got != ref[i]) {
                ok = 0;
                printf("MISMATCH at %d: got %ld expected %ld\n", i, got, ref[i]);
            }
        }
        printf("Test 6 (poly mul large coeffs): %s\n", ok ? "PASS" : "FAIL");
    }

    return 0;
}