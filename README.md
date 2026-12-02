# Formally Verified NTT with Plantard Arithmetic

Research artifact for the paper *Code Generation of Faster Formally Verified
NTT with Plantard Reduction* (PKC 2027), on the formal verification of the
Number-Theoretic Transform (NTT) using Plantard modular arithmetic, together
with a parameter-driven generator that produces NTT implementations in C and
Jasmin from a user-supplied parameter set.

## Repository layout

```
.
├── ec_verification/   EasyCrypt formalisation and proofs
└── generator/         Parameter-driven NTT code generator
```

### `ec_verification/`

Contains the formal development in [EasyCrypt](https://www.easycrypt.info/):

- `Plantard16.ec`, `Plantard32.ec` — formalisation of 16-bit and 32-bit
  Plantard modular reduction/multiplication, including correctness bounds.
- `Fq.ec`, `ZqDef.ec`, `NTT_algebra.ec`, `NTT_Fq.ec` — algebraic background
  for the prime field `Fq` and the NTT specification used throughout.
- `Array256_extra.ec`, `W16extra.ec` — auxiliary lemmas over fixed-size
  arrays and machine words.
- `spec/` — executable EasyCrypt specification of ML-KEM, including
  `Kyber.ec`, `KyberLib.ec`, `PolyReduce.ec`, `EncDecCorrectness.ec`,
  `DistrExtra.ec` and the `ArrayN.ec` size families.
- `extraction/jntt.ec` — Jasmin-extracted NTT implementation that is proved
  equivalent to the specification.
- `eclib/` — generic library lemmas (`Fastexp.ec`, `For.ec`,
  `IntDiv_extra.ec`, `List_extra.ec`).

The ML-KEM NTT is formally verified against the algebraic NTT specification,
using the verified Plantard arithmetic as the reduction primitive.

### `generator/`

A layer-by-layer NTT code generator driven by a user-supplied
parameter set `(q, n, ω)`:

- `lazygenerator.py` — CLI entry point (built with `click`).
- `generator.py` — core `NTTGenerator`; validates parameters, detects
  complete vs. incomplete NTT, computes the twiddle table, Plantard
  constants (`α`, `qinv`) and per-layer lazy-reduction bounds.
- `analyzer.py` — static range analyser used to drive lazy reduction
  placement.
- `templates/` — Jinja2 templates: `ntt_template.jinja2` (Jasmin) and
  `ntt_template_c.jinja2` (C).
- `benchmark/` — performance benchmarks. The generated Plantard NTT is
  dropped into the official [pq-crystals](https://github.com/pq-crystals)
  reference implementations and timed against the upstream baseline:
  `kyber/` / `dilithium/` are the unmodified references and
  `kyber_plan_plannorm/` / `dilithium_plan/` the Plantard-modified variants.
  `falcon_ntt/` and `kyber_ntt_jasmin/` are standalone NTT harnesses.
  The generated inverse NTTs expect inputs with `|x| <= q`. The FN-DSA
  forward NTT leaves its output lazily reduced, so normalise it before
  feeding it back into the inverse.
  Collected timings are in `data.xlsx` (and the `*.csv` files).
- `output_c/` — example generator outputs (`code.c`, `test_main.c`,
  `script.py`).
- `test_kyber.c`, `test_dilithium.c`, `test_falcon.c` — correctness tests
  against reference implementations.

The generator supports both **complete** and **incomplete** NTTs (residue
degree ≥ 2) and selects the Plantard backend width (16- or 32-bit)
according to `q`.

## Requirements

Generator:

- Python ≥ 3.9
- [`click`](https://click.palletsprojects.com/) — CLI parsing
- [`jinja2`](https://jinja.palletsprojects.com/) — template rendering
- `pycryptodome` (for `Crypto.Util.number`) — primality test on `q`

Install with:

```sh
pip install -r generator/requirement.txt pycryptodome
```

Verification:

- [EasyCrypt](https://www.easycrypt.info/) with the Jasmin library
- An SMT backend (Alt-Ergo / Z3 / CVC4/5)

Benchmarks:

- A C toolchain (`gcc` or `clang`) and `make`
- [Jasmin](https://github.com/jasmin-lang/jasmin) for the assembly backend

## Usage

### Generating an NTT

From the `generator/` directory:

```sh
cd generator
python lazygenerator.py -p "q=3329 n=256 omega=17"
```

Common options:

| Flag | Description |
|------|-------------|
| `-p, --params`  | Parameter set, e.g. `"q=3329 n=256 omega=17"`. Required keys: `q`, `n`, `omega`. |
| `-o, --output`  | Output file path. |
| `-b, --backend` | `jasmin` (default) or `c`. For large `q` the C backend is auto-selected. |
| `-h, --help`    | Show CLI help. |

Examples:

```sh
# ML-KEM (q = 3329, n = 256)
python lazygenerator.py -p "q=3329 n=256 omega=17"

# ML-DSA-style prime
python lazygenerator.py -p "q=8380417 n=256 omega=1753" -b c

# FN-DSA (q = 12289, n = 1024)
python lazygenerator.py -p "q=12289 n=1024 omega=7" -b c
```

Parameter constraints enforced by the generator:

- `q` prime,
- `n` a power of two,
- `n | (q - 1)` (so that an `n`-th root of unity exists),
- `omega^n ≡ q-1 (mod q)` for a complete NTT, or `omega^n ≡ 1 (mod q)` for an
  incomplete one.

### Running benchmarks

The ML-KEM and ML-DSA benchmarks reuse the pq-crystals reference build. Each
variant ships a `make speed` target that builds the per-parameter-set speed
tests (e.g. `test/test_speed512/768/1024` for Kyber). Compare the Plantard
variant against the baseline:

```sh
# baseline
cd generator/benchmark/kyber/ref && make speed && ./test/test_speed768

# Plantard variant
cd generator/benchmark/kyber_plan_plannorm/ref && make speed && ./test/test_speed768
```

The ML-DSA pair (`dilithium/` vs `dilithium_plan/`) works the same way, with
speed tests `test/test_speed2/3/5`. The standalone `falcon_ntt/` and
`kyber_ntt_jasmin/` harnesses are compiled directly with the C toolchain.

To check that the Plantard variants are functionally identical to the
references, run the NIST KAT generator in both folders and compare the hashes
of the `.rsp` files:

```sh
cd generator/benchmark/kyber_plan_plannorm/ref && make nistkat
for p in 512 768 1024; do ./nistkat/PQCgenKAT_kem$p; done
sha256sum PQCkemKAT_*.rsp   # must match the same run in kyber/ref
```

### Checking the EasyCrypt proofs

```sh
cd ec_verification
easycrypt -I . -I eclib -I spec -I extraction <file>.ec
```

`NTT_Fq.ec` is the top-level theorem tying the Plantard-based extracted
implementation to the algebraic NTT specification.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).