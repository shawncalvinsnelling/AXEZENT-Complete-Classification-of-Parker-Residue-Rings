"""Standalone certificate audit. Python 3.11+, run from any directory."""
import csv
import json
from pathlib import Path
from math import isqrt, gcd, prod
from itertools import product

ROOT = Path(__file__).resolve().parents[1]


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def squares(n):
    return {j*j % n for j in range(n//2 + 1)}


def valid(n, grid):
    if len(grid) != 9 or len(set(grid)) != 9 or not set(grid) <= squares(n):
        return False
    a, b, c, d, e, f, g, h, i = grid
    return all((t-a-b-c) % n == 0 for t in
               [d+e+f, g+h+i, a+d+g, b+e+h, c+f+i, a+e+i, c+e+g])


def search(n):
    # No center normalization, orientation reduction or factorization.
    # Fix center, top left and top middle. Reconstruct all remaining cells.
    S = squares(n)
    for e in S:
        for a in S:
            i = (2*e-a) % n
            if i not in S or i == a:
                continue
            for b in S:
                c, h = (3*e-a-b) % n, (2*e-b) % n
                if c not in S or h not in S:
                    continue
                g = (2*e-c) % n
                d = (3*e-a-g) % n
                f = (2*e-d) % n
                grid = [a,b,c,d,e,f,g,h,i]
                if set(grid) <= S and len(set(grid)) == 9:
                    check(valid(n, grid), (n, grid))
                    return True
    return False


def main():
    primes = {n for n in range(3, 20001, 2)
              if all(n % j for j in range(2, isqrt(n)+1))}
    allowed = {}
    with (ROOT/'fields.csv').open() as stream:
        for row in csv.DictReader(stream):
            if row['degree'] != '1':
                continue
            p = int(row['p'])
            primes.remove(p)
            check(int(row['order']) == p, p)
            cells = json.loads(row['cells_row_major'])
            if cells:
                check(valid(p, cells), p)
            else:
                check(not search(p), p)
                allowed[p] = 2 if p < 9 else 1
    check(not primes, primes)
    check(sorted(allowed) == [3,5,7,11,13,17,19,23,31,43,47,67], allowed)
    print('Odd primes through 20000 checked. Exceptions:', sorted(allowed))
    allowed[2] = 6
    choices = [[p**i for i in range(k+1)] for p,k in allowed.items()]
    seeds = set()
    with (ROOT/'witnesses.csv').open() as stream:
        rows = csv.reader(stream)
        next(rows)
        for row in rows:
            m, *cells = map(int, row)
            check(m not in seeds and valid(m, cells), m)
            check(not valid(m, [cells[1]] + cells[1:]), 'collision test')
            seeds.add(m)
    check(len(seeds) == 123, len(seeds))
    # Test coverage from the candidate side. Search every uncovered case.
    failures, total, used = [], 0, set()
    for factors in product(*choices):
        n = prod(factors)
        if n == 1:
            continue
        total += 1
        for m in seeds:
            if n % m == 0 and gcd(m, n//m) == 1:
                used.add(m)
                break
        else:
            check(not search(n), ('uncovered witness', n))
            failures.append(n)
    failures.sort()
    check(total == 96767 and used == seeds, (total, seeds-used))
    check(failures == json.loads((ROOT/'rings.txt').read_text()), failures)
    table = (ROOT/'manuscript.tex').read_text().split(r'\toprule')[1].split(r'\bottomrule')[0]
    check([int(t) for t in table.replace('&',' ').replace(chr(92),' ').split()] == failures, 'Table 1')
    odd = [n for n in failures if n % 2]
    check((len(failures),max(failures),len(odd),max(odd)) == (136,3216,28,201), 'extrema')
    check(search(50) and not search(100), 'noncoprime extension')
    print('96767 candidates, 96631 covered, 136 direct exclusions. Table 1 matches.')
    print('28 odd, max 201. Overall max 3216. 50 works, 100 fails.')


if __name__ == '__main__':
    main()
