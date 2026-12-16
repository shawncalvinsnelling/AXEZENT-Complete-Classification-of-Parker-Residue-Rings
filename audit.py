"""Cross-check the list by direct tests and reversed CRT enumeration."""

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions")
from ast import literal_eval
from itertools import product

bad = literal_eval(open("rings.txt").read())


def possible(q):
    """Test a single modulus without using the Chinese remainder theorem."""
    S = {x * x % q for x in range(q)}
    for c in S:
        D = {(x - c) % q for x in S if (2 * c - x) % q in S}
        for a in D:
            if not 0 < a * 2 < q:
                continue
            for b in D:
                if not 0 < b < a or (a + b) % q not in D or a - b not in D:
                    continue
                if (
                    len(
                        {
                            0,
                            a,
                            b,
                            -a % q,
                            -b % q,
                            (a + b) % q,
                            (-a - b) % q,
                            a - b,
                            (b - a) % q,
                        }
                    )
                    == 9
                ):
                    return True
    return False


assert len(bad) == 136 and bad == sorted(set(bad)) and bad[-1] == 3216
assert max(n for n in bad if n % 2) == 201
assert all(not possible(q) for q in bad)
print("direct ring check", len(bad))


# A second classification by combining partitions of equal positions
def types(q):
    """Use the center and actual top corners, retaining local repetitions."""
    S = {i * i % q for i in range(q)}
    out = set()
    for c, u, v in product(S, repeat=3):
        z = [
            u,
            3 * c - u - v,
            v,
            c + v - u,
            c,
            c + u - v,
            2 * c - v,
            u + v - c,
            2 * c - u,
        ]
        z = [t % q for t in z]
        if set(z) <= S:
            out.add(tuple(z.index(t) for t in z))
    return out


def join(a, b):
    """Label each pair of local classes by its first position."""
    z = list(zip(a, b))
    return tuple(z.index(t) for t in z)


full = tuple(range(9))
groups = [
    [67],
    [47],
    [43],
    [31],
    [23],
    [19],
    [17],
    [13],
    [11],
    [7, 49],
    [5, 25],
    [3, 9],
    [2, 4, 8, 16, 32, 64],
]


def classify():
    state = {1: {(0,) * 9}}
    for qs in groups:
        new = dict(state)
        for q in qs:
            T = types(q)
            for m, A in state.items():
                C = {join(a, b) for a in A for b in T}
                if full not in C:
                    new[m * q] = C
        state = new
    return sorted(x for x in state if x != 1)


assert classify() == bad
print("alternative CRT classification matches")
