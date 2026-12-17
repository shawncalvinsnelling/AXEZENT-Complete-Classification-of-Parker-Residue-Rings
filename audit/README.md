# Audit of the Parker classification · Conjectures 9.3 and 9.4

> **Follow-up.** The [Lean 4 formalization](../formal/README.md) proves the full classification for every n ≥ 2 and both maximum statements (201 and 3216) for grids of nine distinct square residues. A finite Legendre-symbol cover replaces the analytic bound. The proof uses native_decide and trusts compiled evaluation. The report below describes the initial audit.

**Finding.** The finite classification reproduced exactly. I found no counterexample or fatal gap in the written reduction under the stated definition. The proof still relies on a classical character bound and on the correspondence between the mathematics and the programs. Lean checks parts of that chain. This AI-assisted audit is neither external peer review nor a certification of priority.

Audited [v1.0.0](https://doi.org/10.5281/zenodo.25323039), using repository revision `36d3b59adb9f89db23b3a0a641e392e39b84c6a9`. Compare [Cain, §§5, 8–9](https://arxiv.org/pdf/1908.03236v2#page=14), [the manuscript](../manuscript.pdf), [proof notes](../proof.md) and the [companion audit](https://github.com/shawncalvinsnelling/AXEZENT-Infinitely-Many-Exceptional-Record-Moduli/tree/main/audit).

| Test | Result |
|---|---|
| Odd prime orders through 20,000 | 2,261 tested, 12 excluded |
| Remaining candidate divisors greater than 1 | 96,767 |
| Explicit witnesses and coprime extensions | 123 seeds cover 96,631 |
| Direct exclusions and comparison with Table 1 | 136 matches, 28 odd |
| Largest odd / overall | 201 / 3,216 |

## Adversarial review by dependency

### 1. Definition and completeness of the parameters

Cain permits zero, as his example over the field of order 29 shows. Distinctness concerns the nine squared values. Conjectures 9.3 and 9.4 specify maxima. Identifying every exception is a stronger claim. Extension fields of order pᵏ and cyclic rings modulo pᵏ must be kept separate for k > 1.

Adding the four lines through the center counts the whole grid and three additional centers. Subtracting three row sums gives s = 3e, even in characteristics two and three. The diagonals give the opposite corners, the first and last rows give their middle entries, and the outer columns give the two remaining cells. Substitution recovers every line. No division by 2 or 3 occurs. The nine offsets form the whole grid of ia + jb with i,j in {−1,0,1}. Sign changes and interchange permute it. A self-negative nonzero offset collides with its opposite, so the strict half-interval used by the direct search is safe. The new Python search also tests the negative cases without this symmetry reduction.

### 2. Large-prime step

For odd p, summing (1+χ(1+a))(1+χ(1−a)) gives p−χ(−1). The quadratic identity follows by counting (a−y)(a+y)=1, using invertibility of 2. Removing 0, ±1, ±2 costs at most 20. Thus there is a permissible a when p > 20,000. Excluding ±1 also rules out zero factors here.

The six roots ±1, ±1−a, ±1+a are distinct. Each nonempty subset gives a squarefree polynomial, even after multiplying by a nonzero scalar. Thus the quadratic-character Weil estimate applies with degree k and error (k−1)√p. The coefficient is 15+40+45+24+5 = 129. Compare Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 5.41. The only possible bad b values are 0, ±a, ±2a, ±a/2. Indeed a difference of two positions has coefficients from −2 to 2 and a zero coefficient of b alone cannot give a collision. The bad weight is at most 448. With d = p−20,000,

    (p−448)² − 129²p = d² + 22,463d + 49,460,704 > 0.

Since p > 448, the direction survives squaring. A positive weight permits zero square values. Replacing the weight by an exact indicator at zero would be wrong. This argument uses the lower bound only.

### 3. Small primes and prime powers

For a nonzero square center, multiplication by its inverse preserves square membership and distinctness. Center zero must be tested separately. The independently enumerated odd exceptions are 3, 5, 7, 11, 13, 17, 19, 23, 31, 43, 47, 67. Python checks the actual witnesses by enumerating square residues and tests the empty prime rows directly. Lean recomputes from normalized centers. Regeneration of all 2,314 odd prime-power field rows with SymPy 1.14.0 matched the archive byte for byte. Only prime rows affect the cyclic-ring theorem.

A zero residue is a singular square root. Blind Hensel lifting would fail. Lift the centered parameters to integers first. Shift every cell by the negative of the unique entry divisible by p if present, otherwise by zero. This keeps every residue unchanged and preserves exact line equalities. The remaining roots r have invertible 2r. For x−r²=mt, p dividing m, and 2ru=1+pv, the next root r+mtu has error divisible by mp. The inverse remains valid modulo p. Repeating the step proves lifting at every precision.

For the progression construction use offsets in units of h arranged as (1,−4,3), (2,0,−2), (−3,4,−1). The largest nonzero coefficient difference is eight. Modulo hq with q ≥ 9, equality forces the indices to agree. For odd p take h=p, q=p^(k−1). For two take h=8, q=2^(k−3). Adding 2^(j−1) to an odd root changes its square by 2^j modulo 2^(j+1) for j ≥ 3. This covers k ≥ 7, leaving 2⁶. For 3, 5 and 7 the first covered exponent is three. For each larger exceptional prime it is two.

### 4. Coprimality, composition and pruning

If m has a witness and gcd(m,d)=1, multiplying its entries by d² produces a witness modulo md. Squares and line sums descend modulo md because d² absorbs the extra d. Distinctness follows by cancellation modulo m. This gives a second proof of the extension rule. Dropping coprimality is false. The supplied example at 50 works and direct search at 100 fails. Modulo four every entry equals the center, so nine distinct values modulo 100 would give nine distinct values modulo 25.

Consequently every Parker modulus divides the manuscript's M. The divisor count is 7 × 3³ × 2⁹, including 1. Local arrays can have repeats. Their collision sets combine by intersection because equality modulo a coprime product requires equality in both components. CRT combines both parameters and individual roots. Induction over prime groups therefore enumerates all possible collision sets. Discarding a state with an empty mask is safe only for extensions by new primes. The code snapshots the old states before testing alternate powers of the same prime. The Python certificate route independently avoids this pruning argument.

### 5. Tests and limitations

The new [checker](check.py) visits every candidate, checks full coprime divisibility against the verified seeds, and reconstructs grids at uncovered moduli from the center and first two cells. It compares the sorted survivors with both the JSON list and the typeset source table. The [mutation tests](mutations.py) require the existing checker to reject a collision, a line-sum error, a deleted witness and a deleted exception. The two original scripts also passed. The implementations share mathematical premises and do not constitute independent refereeing.

The classification would exclude the strategy of proving integer impossibility by finding arbitrarily large Parker moduli. Integer entries can collide upon reduction. Other congruence arguments and the integer question remain open here.

## Lean scope

[Proof.lean](Proof.lean) contains the following checks.

- Ordinary proofs over commutative rings and integers cover both directions of the centered equations, distinct roots and offsets, the cutoff inequality, simple-root iteration, the power-of-two lift, the two progression constructions, Bézout CRT and coprime extension. The integer Witness predicate uses exact line equalities, sufficient for these constructions.
- Compiled finite checks independently compute the prime exceptions, the CRT survivor list and direct negative tests. The mask order differs from the generator but is fixed within the computation. The list is embedded as a regression target. No CSV is read by Lean.
- `maxima` derives the two extrema **conditional on** the link between a mathematical predicate and the computed survivor set. The file does not prove the Weil theorem, its full character expansion, prime factorization reduction, or semantic correctness of the enumerators. It does not prove the complete classification end to end.

## Literature and next review

The [OEIS table A309810](https://oeis.org/A309810/b309810.txt) consulted ends at 114. Its terminology needs care. Compare the finite-field results of [Haiech](https://hal.science/hal-05703840) and [Lai](https://doi.org/10.5281/zenodo.23027866). Searches of DataCite and OpenAlex for “Parker residue rings” and related magic-square terms cannot rule out prior results under different terminology. Priority remains open. A referee should check the six-factor bound, the normalization at zero and the translation between masks and actual residue arrays first.

## Reproduce the audit

Use Linux, Python 3.11 or newer and Lean 4.24.0. The audit uses the standard libraries. With [elan](https://github.com/leanprover/elan) installed, the toolchain file inside this directory selects Lean. From the repository root run

```sh
sha256sum -c audit/SHA256SUMS
sh audit/run.sh
```

The [hash list](SHA256SUMS) pins the reviewed inputs. The runner compares Python output against [results.txt](results.txt), runs negative controls in temporary copies and elaborates all Lean declarations. See the [captured run](run.log) for theorem dependencies. The audit ran on Linux with Python 3.12.14. No theorem uses a placeholder or a project-defined axiom. Lean's `native_decide` relies on the compiler and runtime, visible as `Lean.trustCompiler` and `Lean.ofReduceBool`. The algebraic arguments use ordinary kernel checking. The main README gives separate instructions for the original programs.
