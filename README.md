# A proposed classification of Parker residue rings

**Shawn Calvin Snelling · AXEZENT AI Research**

For which integers n ≥ 2 is it impossible to arrange nine distinct square residues modulo n in a 3 × 3 magic square? Such a residue ring is called Parker. Zero is allowed as a square.

The [draft argument](proof.md) reduces the problem to a finite calculation. The [candidate list](rings.txt) contains **136 moduli**. Its largest odd member is **201** and its largest member is **3216**, in agreement with [Cain’s Conjectures 9.3 and 9.4](https://arxiv.org/abs/1908.03236v2). Independent review and historical priority remain open.

## Reproduce the calculation

Run from this directory in a Python 3.11 environment.

```sh
python3 -m pip install -r requirements.txt
python3 parker.py
python3 audit.py
```

The first script regenerates the [finite-field table](fields.csv) and the residue-ring list using collision masks. The second directly checks each listed modulus and repeats the classification by combining partitions of equal positions in reverse prime order. Both depend on the reduction in the draft.

Finite fields and cyclic residue rings of the same order can have different square residues. The field calculation supplies the prime cases needed for the ring argument. The existence of a magic square of nine distinct integer squares remains open.

The [companion preprint](https://doi.org/10.5281/zenodo.25304367) addresses the separate record-count question in Conjecture 9.2.
