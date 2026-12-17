# A machine-checked classification of Parker residue rings

For every natural number n ≥ 2, Lean proves that no valid grid exists modulo n exactly when n belongs to the explicit 136-element table. In particular 201 is the largest odd obstruction and 3216 is the largest obstruction. The statements include existence of these obstructions. See [Main.lean](Main.lean), the [table](../audit/Proof.lean) and the [preprint](https://doi.org/10.5281/zenodo.25323039).

The predicate [Magic](Negative.lean) quantifies over nine entries of ZMod n and a common sum. Every entry must be a square, zero included, the list must be duplicate-free and all eight line sums must agree. The proof makes no distinct-root assumption and gives no conclusion about integer magic squares.

## How the proof works

1. For an arbitrary grid the center and top corners force the other six entries, even in characteristics two and three. [Negative](Negative.lean) proves completeness of a search for such triples, then checks that the search fails at every listed modulus. Only completeness is needed here.
2. For primes p ≥ 400, [Cover](Cover.lean) replaces the paper’s analytic estimate with a finite proof. [Data](Data.lean) encodes 113 integer grids by prime factors. Lean verifies their lines, distinctness and range, then checks all 1,024 sign assignments for the ten primes through 29. For the assignment from the Legendre symbol at p, some grid has every nonzero entry of the same character as its center. Multiplying every entry by that center makes each a square modulo p. The center is nonzero modulo p, so distinctness survives.
3. [Base](Base.lean) and the [earlier lemmas](../audit/Proof.lean) lift odd prime witnesses, handle sufficiently high powers directly and extend across coprime factors. [Positive](Positive.lean) proves that any failure divides the product of the thirteen prime powers in [Finite](Finite.lean).
4. [Finite](Finite.lean) checks the 188 explicit [seed certificates](Seeds.lean), including their roots, and proves exhaustive divisor coverage by seeds and coprime extension outside the table. [Main](Main.lean) converts the resulting integer witnesses to actual modular grids and combines the two directions.

This is an alternative proof of the classification. It does not certify the manuscript’s Weil-bound derivation or depend on the Python search being correct. The grid and seed lists are inputs whose required properties are proved during the build.

## Replay

With elan installed, from this directory run

```sh
lake update
lake exe cache get Mathlib.NumberTheory.LegendreSymbol.Basic Mathlib.Data.Nat.Factorization.Basic Mathlib.Tactic.FinCases Mathlib.Tactic.Ring
sh build.sh
```

The script recompiles the shared audit file and all eight modules in a fresh temporary directory. Compare the [recorded output](verification.log). The final declarations are Parker.classification, Parker.cain93 and Parker.cain94. Their printed dependencies include propext, Classical.choice, Quot.sound, Lean.ofReduceBool and Lean.trustCompiler. The last two come from native_decide, so verification trusts compiled evaluation. There are no admitted proof obligations in those theorems. This AI-assisted formalization has not undergone independent peer review.
