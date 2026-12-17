# A classification of Parker residue rings

**Shawn Calvin Snelling · AXEZENT AI Research**  
Research preprint · Version 1.0.0 · 16 December 2026

[![DOI 10.5281/zenodo.25323039](https://zenodo.org/badge/DOI/10.5281/zenodo.25323039.svg)](https://doi.org/10.5281/zenodo.25323039)

[Read the paper (PDF)](manuscript.pdf) · [Proof notes](proof.md) · [Complete list](rings.txt) · [Cite this work](CITATION.cff)

[![Verify classification](https://github.com/shawncalvinsnelling/AXEZENT-Complete-Classification-of-Parker-Residue-Rings/actions/workflows/verify.yml/badge.svg)](https://github.com/shawncalvinsnelling/AXEZENT-Complete-Classification-of-Parker-Residue-Rings/actions/workflows/verify.yml)

For which integers *n* ≥ 2 is it impossible to arrange nine distinct square residues modulo *n* in a 3 × 3 magic square? We allow zero as a square and require all rows, columns and both diagonals to have the same sum modulo *n*. We call a residue ring with no such array **Parker**.

The proposed computer-assisted proof gives **136 Parker residue rings**. It supports [O. M. Cain’s Conjectures 9.3 and 9.4, p. 14](https://arxiv.org/pdf/1908.03236v2#page=14) under this definition.

| Moduli | Number of Parker rings | Largest modulus |
| --- | ---: | ---: |
| Odd | 28 | 201 |
| Even | 108 | 3,216 |
| All | 136 | 3,216 |

## Why the calculation is finite

A character-sum bound handles primes above 20,000. Explicit squares for smaller primes and constructions for prime powers restrict the possible Parker moduli to 96,768 divisors of a single integer. Excluding 1 leaves 96,767 cases.

- **136 cases without a square.** A direct search checks every listed modulus. A second calculation combines partitions of equal cells in reverse prime order and recovers the same list.
- **96,631 cases with a square.** The [123 explicit examples](witnesses.csv) cover every remaining case by extension across coprime factors. Page 4 explains why coprimality matters using 50 and 100.

## Proof audit and Lean 4

The [audit report](audit/README.md) reviews the written argument and documents the [Python checks](audit/check.py), [Lean proofs and finite checks](audit/Proof.lean), and [run log](audit/run.log). The [Lean 4 formalization](formal/README.md) proves the full classification for every n ≥ 2 and both maximum statements (201 and 3216) for grids of nine distinct square residues. A finite Legendre-symbol cover replaces the analytic bound. The proof uses native_decide and trusts compiled evaluation.

## Verify the result

From the repository root, run both checks with Python 3.11 and its standard library.

```sh
python3 audit.py
python3 certificate.py
```

Expect the direct count of 136, agreement of the second classification, and coverage of 96,631 moduli. The [automated checks](.github/workflows/verify.yml) also remove a witness in a temporary copy and require verification to fail.

To regenerate the tables in a clean checkout, install the pinned dependency in a virtual environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python parker.py
git diff --exit-code -- fields.csv rings.txt
```

An empty diff means both files match the archived data. To typeset the [source](manuscript.tex), run `pdflatex manuscript.tex` twice with TeX Live installed.

## Data guide

| File | Contents |
| --- | --- |
| [rings.txt](rings.txt) | Sorted JSON array of the 136 moduli |
| [witnesses.csv](witnesses.csv) | Modulus followed by nine square residues in row order |
| [fields.csv](fields.csv) | Odd prime powers through 20,000, characteristic, degree, defining polynomial and a row-order witness where one exists |

Field elements use base-*p* digits in increasing degree. The polynomial column omits the monic leading coefficient. An empty array means the field search found no witness. Only prime rows enter the residue-ring proof. Extension fields and cyclic residue rings of equal size can give different answers.

## Scope and review

This AI-assisted preprint is open for independent review. Historical priority remains unverified. The calculations depend on the mathematical reduction in the paper. They leave the classical problem of nine distinct integer squares open.

## Cite this preprint

Snelling, S. C. (2026). *A Classification of Parker Residue Rings* (Version 1.0.0) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.25323039

Use the DOI above for this version. The [all-versions DOI](https://doi.org/10.5281/zenodo.25323038) resolves to the latest version. [Author ORCID](https://orcid.org/0009-0009-3605-7109)

## Companion paper

[Infinitely Many Exceptional Record Moduli for Magic Squares of Squares](https://doi.org/10.5281/zenodo.25304367) presents a proposed disproof of Cain’s Conjecture 9.2 on record moduli. [Verification code and data](https://github.com/shawncalvinsnelling/AXEZENT-Infinitely-Many-Exceptional-Record-Moduli)
