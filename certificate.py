"""Check all positive certificates using only the Python standard library.

For negative cases use audit.py. This program never imports the generator.
"""

import csv
from ast import literal_eval
from itertools import product
from math import isqrt, prod, gcd
from pathlib import Path


def require(condition, label):
    if not condition:
        raise ValueError(label)


def validate(n, cells, prime=False):
    require(
        len(cells) == len(set(cells)) == 9 and all(0 <= x < n for x in cells),
        (n, "entries"),
    )
    if prime:
        require(
            all(x == 0 or pow(x, (n - 1) // 2, n) == 1 for x in cells),
            (n, "Euler criterion"),
        )
    else:
        require(set(cells) <= {i * i % n for i in range(n)}, (n, "square residues"))
    rows = [cells[i : i + 3] for i in (0, 3, 6)]
    lines = rows + list(zip(*rows)) + [cells[::4], cells[2:7:2]]
    require(len({sum(line) % n for line in lines}) == 1, (n, "line sums"))


def check():
    primes = {
        p for p in range(3, 20001, 2) if all(p % d for d in range(3, isqrt(p) + 1, 2))
    }
    exceptional = set()
    with open("fields.csv") as f:
        for row in csv.DictReader(f):
            if int(row["degree"]) != 1:
                continue
            p = int(row["order"])
            primes.remove(p)
            cells = literal_eval(row["cells_row_major"])
            if cells:
                validate(p, cells, True)
            else:
                exceptional.add(p)
    require(not primes, "missing prime rows")
    choices = [[1, 2, 4, 8, 16, 32, 64]]
    for p in sorted(exceptional):
        choices.append([1, p, p * p] if p < 9 else [1, p])
    candidates = {prod(t) for t in product(*choices)}
    require(len(candidates) == 96768, "candidate divisor count")
    parker = set(literal_eval(Path("rings.txt").read_text()))
    require(
        exceptional <= parker and parker < candidates and 1 not in parker,
        "exception list",
    )
    covered = set()
    with open("witnesses.csv") as f:
        for row in csv.DictReader(f):
            n = int(row.pop("n"))
            validate(n, list(map(int, row.values())))
            require(n in candidates and n not in covered, (n, "unexpected witness"))
            # Append zero arrays on coprime components only.
            covered.update(
                n * d for d in candidates if gcd(d, n) == 1 and n * d in candidates
            )
    require(covered == candidates - parker - {1}, "incomplete or conflicting coverage")
    print(f"Checked {len(covered):,} moduli by witness and coprime extension.")


if __name__ == "__main__":
    check()
