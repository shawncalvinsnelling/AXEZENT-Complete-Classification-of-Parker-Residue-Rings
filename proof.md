# A classification of Parker residue rings

[Typeset preprint](manuscript.pdf) · [Verification guide](README.md)


Shawn Calvin Snelling · AXEZENT AI Research. This AI-assisted research draft uses the centered square-pair method in the AXZ Research Atlas. External review and historical priority are unverified.

## Result

For n ≥ 2, call Z/nZ Parker if no 3 by 3 array of nine pairwise distinct square residues, including zero if desired, has all rows, columns and main diagonals summing to the same residue. The calculation below gives precisely 136 such n. The largest odd n is 201 and the largest n is 3216. This answers the two statements in Onno Cain, [Conjectures 9.3 and 9.4](https://arxiv.org/abs/1908.03236) under this definition. The complete output is in rings.txt. The claim concerns cyclic residue rings. It does not decide the positive integer square problem or arbitrary rings of a given size.

## 1. The shared test

If the center is e and the common sum is s, the four lines through the center sum to 4s. They also count all entries once and the center three more times, giving 3s + 3e. Hence s = 3e even when 2 or 3 is not invertible. Taking the upper corners to be e+a and e+b gives exactly the following array of offsets from e.

    a       -a-b      b
    b-a       0      a-b
    -b       a+b     -a

Conversely these offsets always have zero line sums. For the set S of square residues put D(e) = {t : e+t and e-t belong to S}. Thus e must be square and a, b, a+b, a-b must belong to D(e). This is the centered difference test from the [AXZ atlas](https://github.com/shawncalvinsnelling/axz-research-atlas/blob/main/PROVED_RESULTS.md), with collisions checked separately. An entry may be zero.

## 2. Reducing infinitely many primes to a finite computation

For any odd finite field of size q > 20000 write χ for the quadratic character extended by zero. Choose a outside {0, ±1, ±2} such that 1±a are both nonzero squares. Indeed the sum over a of (1+χ(1+a))(1+χ(1-a)) is at least q−1 by the quadratic character sum for a quadratic with distinct roots. The five excluded points contribute at most 20.

Vary b. The six forms 1 ± (b+t), t in {0,a,−a}, have distinct roots because a avoids 0, ±1, ±2. Sum the product of 1+χ(L) for these six forms L over b. A term for a nonempty subset of size k is the character sum of a product of k distinct linear factors. The standard Weil multiplicative character bound for a squarefree polynomial bounds its absolute value by (k−1)√q. In particular it is zero when k=1. Thus the sum is at least

    q − (Σ from k=1 to 6 of binom(6,k)(k−1))√q = q − 129√q.

This exceeds 7 × 64 at q=20000 and increases thereafter. Collisions of the nine offsets amount to u a + v b = 0 for u,v in {0, ±1, ±2} not both zero. Because q is odd and a is nonzero, they require b in {0, ±a, ±2a, ±a/2}. Each such b contributes at most 64. Some other b therefore has positive weight, which means each form is square, possibly zero. With e=1 this proves existence. The bound used here is the classical Weil bound, for example Lidl and Niederreiter, Finite Fields, Theorem 5.41.

For odd q ≤ 20000, parker.py enumerates all 2314 odd prime powers. Every nonzero square center can be normalized to one by dividing the array by that center. For center zero, −1 must be square because a nonzero opposite pair is needed. For each normalized center the loop checks all unordered pairs of distinct admissible offsets until success or exhaustion. Switching the pair just permutes positions. For prime powers the polynomial basis is encoded by base-p digits, low degree first. fields.csv gives the polynomial's lower coefficients (leading coefficient one) and a row-major witness for every success.

The odd exceptions are 3,5,7,9,11,13,17,19,23,25,27,31,43,47,67,243. In characteristic two every opposite pair is equal. The field classification itself has prior work by [Haiech](https://hal.science/hal-05703840) and [Lai](https://doi.org/10.5281/zenodo.23027866). Only the prime part is required below. No extension field is identified with a residue ring modulo a composite prime power.

## 3. Prime powers in the cyclic ring problem

If a prime p has a witness modulo p, with p odd, lift its three parameters e,a,b to integers. At most one cell is zero modulo p. If present, set that cell to exactly zero by choosing e equal to the negative of its lifted offset. This preserves e modulo p. Every other cell is a unit square modulo p and hence a square modulo every p^k by lifting its root, since 2 times that root is invertible modulo p. The cells remain distinct by reduction. A witness for any full prime-power factor of n can be combined with zero arrays on all other factors by the Chinese remainder theorem.

A second construction confines the exceptional primes to small exponents. Use e=1, a=h, b=3h. The entries are 1+jh for −4 ≤ j ≤ 4. These are distinct whenever h has additive order at least 9. For odd p take h=p. Every entry is a square by the same lifting argument. Thus p^k is covered when p^(k−1) ≥ 9. For p=2 take h=8. Every number congruent to 1 modulo 8 is a square modulo 2^k. Indeed from an odd root modulo 2^j, j ≥ 3, adding 2^(j−1) toggles its square by 2^j modulo 2^(j+1). This covers k ≥ 7.

It follows that all Parker n divide

    2^6 · 3^2 · 5^2 · 7^2 · 11 · 13 · 17 · 19 · 23 · 31 · 43 · 47 · 67.

This is a restriction on possible n. It does not assert that every divisor is Parker.

## 4. Exhaustive CRT classification

For each allowed prime power enumerate every square center and every a,b passing the shared test. Local repeats are essential. Store the set of unordered position pairs having equal values. When two coprime components are combined, the collision set is exactly the intersection of their collision sets. Every combination is possible by CRT on the three parameters, and roots combine by CRT as well. The global array is distinct exactly when that intersection is empty.

Start with all pairs colliding modulo 1. Process one prime at a time, choosing either no factor or exactly one of its allowed powers. Retain all possible intersection sets for each modulus. If even one is empty, that modulus has a witness and all extensions by future coprime factors have witnesses. Prune that branch. The survivors other than 1 are precisely the answer.

parker.py represents collisions as 36-bit masks. audit.py repeats the classification in reverse prime order using equality partitions built from absolute corner values and centers. It also checks all 136 survivors by direct modular search without CRT. For the direct check one can use 0 < b < a < n/2, because a change of sign or order permutes the offsets, and a self-negative offset forces repetition.

The two classifications agree. In particular 120 is already an exception beyond the last term 114 in the [A309810 table](https://oeis.org/A309810/b309810.txt) consulted. We interpret that entry specifically as Z/nZ in light of its Cain reference. The finite-field list and the ring list are different.
[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 51, 52, 56, 57, 60, 62, 64, 66, 67, 68, 69, 72, 75, 76, 78, 80, 84, 86, 88, 92, 93, 94, 96, 100, 102, 104, 112, 114, 120, 124, 129, 132, 134, 136, 138, 141, 144, 147, 152, 156, 168, 172, 176, 184, 186, 188, 192, 196, 201, 204, 208, 228, 240, 248, 258, 264, 268, 272, 276, 282, 300, 304, 312, 336, 344, 368, 372, 376, 402, 408, 456, 496, 516, 528, 536, 552, 564, 588, 624, 688, 744, 752, 804, 816, 912, 1032, 1072, 1104, 1128, 1488, 1608, 2064, 2256, 3216]

## 4. Checking the complement

The finite reduction gives 96,768 divisors including 1. For each row of [witnesses.csv](witnesses.csv), [certificate.py](certificate.py) checks all nine entries for distinctness and square membership and computes the eight line sums. A witness modulo m gives one modulo md whenever gcd(m,d) = 1. Combine each cell with zero modulo d by the Chinese remainder theorem. Distinctness survives projection onto the original component, roots combine with zero, and the line sums agree in both components.

The 123 rows and their coprime extensions cover exactly 96,631 divisors. Together with the 136 direct nonexistence checks and the excluded divisor 1, these exhaust the candidate set. The certificate checker also verifies the prime rows of the field table up to 20,000, using Euler’s criterion for each nonzero witness entry.
