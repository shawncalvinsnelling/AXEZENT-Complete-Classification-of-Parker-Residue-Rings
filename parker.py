"""Generate the field witnesses and classify cyclic residue rings."""

from itertools import combinations, product
from sympy import primerange, Poly, Symbol
from sympy import isprime
import csv

X = Symbol("x")


def field(p, k):
    """Represent the field in a polynomial basis. Encode coefficient vectors as base-p integers."""
    q = p**k
    if k == 1:
        return (
            (lambda x, y: (x + y) % p),
            (lambda x: -x % p),
            {x * x % p for x in range(p)},
            None,
        )
    for c in product(range(p), repeat=k):
        if (
            c[0]
            and Poly(
                X**k + sum(v * X**j for j, v in enumerate(c)), X, modulus=p
            ).is_irreducible
        ):
            break
    else:
        raise ValueError
    pp = [p**j for j in range(k)]
    digits = [[(x // w) % p for w in pp] for x in range(q)]

    def pack(u):
        return sum(w * (x % p) for w, x in zip(pp, u))

    def plus(x, y):
        return pack([a + b for a, b in zip(digits[x], digits[y])])

    def neg(x):
        return pack([-a for a in digits[x]])

    def square(u):
        z = [0] * (2 * k - 1)
        for i, x in enumerate(u):
            for j, y in enumerate(u):
                z[i + j] += x * y
        for i in range(2 * k - 2, k - 1, -1):
            for j, v in enumerate(c):
                z[i - k + j] -= v * z[i]
        return pack(z)

    return plus, neg, {square(u) for u in digits}, c


def find(p, k):
    """Return the defining coefficients and one square, or an empty witness after exhaustion."""
    q = p**k
    add, neg, S, c = field(p, k)
    assert len(S) == (q + 1) // 2
    for e in [1, 0]:
        if e == 0 and neg(1) not in S:
            continue

        def good(a):
            return add(e, a) in S and add(e, neg(a)) in S

        D = []
        for a in range(1, q):
            if not good(a):
                continue
            for b in D:
                u = add(a, b)
                v = add(a, neg(b))
                if not (good(u) and good(v)):
                    continue
                cells = [
                    add(e, t) for t in (a, neg(u), b, neg(v), 0, v, neg(b), u, neg(a))
                ]
                if len(set(cells)) != 9:
                    continue
                assert S.issuperset(cells)
                for i, j, l in lines:
                    assert add(add(cells[i], cells[j]), cells[l]) == add(e, add(e, e))
                return c, cells
            D.append(a)
    return c, []


lines = [
    (0, 1, 2),
    (3, 4, 5),
    (6, 7, 8),
    (0, 3, 6),
    (1, 4, 7),
    (2, 5, 8),
    (0, 4, 8),
    (2, 4, 6),
]


def fields():
    """Tabulate all small odd fields and pass only prime orders to the ring search."""
    bad = []
    cnt = 0
    with open("fields.csv", "w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            ["order", "p", "degree", "modulus_low_coefficients", "cells_row_major"]
        )
        for p in primerange(3, 20001):
            k = 1
            while p**k <= 20000:
                c, cells = find(p, k)
                cnt += 1
                out.writerow([p**k, p, k, c, cells])
                if not cells:
                    bad.append(p**k)
                k += 1
    print("fields", cnt, sorted(bad), flush=True)
    return sorted(p for p in bad if isprime(p))


def masks(q):
    """Encode all equal pairs of positions, including the constant local array."""
    S = {x * x % q for x in range(q)}
    out = set()
    for e in S:
        D = {a for a in range(q) if (e + a) % q in S and (e - a) % q in S}
        for a in D:
            for b in D:
                if (a + b) % q not in D or (a - b) % q not in D:
                    continue
                v = [t % q for t in (a, -a - b, b, b - a, 0, a - b, -b, a + b, -a)]
                out.add(
                    sum(
                        (v[i] == v[j]) << h
                        for h, (i, j) in enumerate(combinations(range(9), 2))
                    )
                )
    return out


def rings(ps):
    """Intersect collision masks. Extend only by powers of a fresh prime."""
    groups = [[2, 4, 8, 16, 32, 64], [3, 9], [5, 25], [7, 49]] + [
        [p] for p in ps if p > 7
    ]
    states = {1: {(1 << 36) - 1}}
    for group in groups:
        old = list(states.items())
        for q in group:
            t = masks(q)
            for n, u in old:
                v = {a & b for a in t for b in u}
                if 0 not in v:
                    states[q * n] = v
    del states[1]
    print("rings", len(states), max(states), max(n for n in states if n % 2))
    print(sorted(states))
    open("rings.txt", "w").write(str(sorted(states)) + "\n")


if __name__ == "__main__":
    rings(fields())
