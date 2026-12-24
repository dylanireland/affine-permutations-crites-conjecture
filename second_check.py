#!/usr/bin/env python3
"""A second check for the paper

    Affine permutations avoiding 3412 or 4123: proof of conjectures of Crites, Woodhouse and Zizyte

It shares no code with verify.py and goes another way. Python 3, no other packages, exact arithmetic.
Run it with  python3 second_check.py . The last line is CONFIRMED, or the program stops with an error.

1. Section 2. Matchings are made from labels with the growth diagrams of Fomin, that is, with partitions at the places of
   the path instead of labels on lines. For all types with at most 3 openers in a period: different balanced labelings give
   different matchings, the largest label is the largest number of arcs that cross, and every matching with short arcs
   and at most 3 crossing arcs occurs.
2. Theorem 1.3 for larger periods than in verify.py. For all pairs of words the affine permutation is built, the
   results are different, and they avoid the pattern. The test of avoidance is (3.1): it looks at the corners of the grid.
3. Corollary 1.4 again, by listing all affine permutations in the range of Section 6 and testing them one by one.
4. The numbers in the text: Table 1 with Gessel's determinant, standard tableaux and a direct count, the examples of
   Figures 1 and 2 and of Section 4.3, Table 2, the two refinements for the pattern 312 and the walks in Section 5.2, the
   lengths in Section 5.3 and the patterns of length 5 in Section 5.4.
In this program columns and rows are numbered from 0. So an affine permutation of period n has the sum 0+1+...+(n-1), and
[0,6,1,3] in the paper is (-1,5,0,2) here.
"""
import time
from bisect import bisect_left
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


# ------------------------------------------------------------------ 1. growth diagrams along a periodic path

def shapes(kinds, labels):
    """The partitions at the places before the steps 0, 1, ..., L-1. Row l changes at the steps with the label l. The smallest
    choice for which all of them are partitions (lengths of the rows not growing, not negative) is the right one."""
    L, rows = len(kinds), [[0] * len(kinds)]
    for l in range(max(labels), 0, -1):
        run = [0]
        for t in range(L):
            run.append(run[-1] + (0 if labels[t] != l else 1 if kinds[t] == 'o' else -1))
        assert run.pop() == 0, 'labeling not balanced'
        lift = max(x - y for x, y in zip(rows[-1], run))
        rows.append([x + lift for x in run])
    return [[row[t] for row in reversed(rows[1:])] for t in range(L)]


def growth(kinds, labels):
    """The arcs (s, t) with 0 <= s < L. The path is moved over one cell after the other, away from the cells below it."""
    L, shape = len(kinds), shapes(kinds, labels)
    order, arcs = list(zip(kinds, range(L))), []
    while any(any(x) for x in shape):
        for t in range(L):
            last = t == L - 1
            (kind, s), (kind2, e) = order[t], order[0 if last else t + 1]
            if (kind, kind2) != ('o', 'c'):
                continue
            left, corner, right = shape[t], shape[(t + 1) % L], shape[(t + 2) % L]
            new = [min(x, y) for x, y in zip(left, right)]
            if left == right != corner:
                row, = [x for x in range(len(corner)) if corner[x] != left[x]]
                if row:
                    new[row - 1] -= 1
                else:
                    m = s // L * L
                    arcs.append((s - m, e + (L if last else 0) - m))
            assert all(x >= y for x, y in zip(new, new[1:])) and min(new) >= 0
            shape[(t + 1) % L] = new
            if last:
                order[t], order[0] = ('c', e + L), ('o', s - L)
            else:
                order[t], order[t + 1] = ('c', e), ('o', s)
    assert sorted(x % L for arc in arcs for x in arc) == list(range(L))
    return arcs


def chain(pairs):
    """Largest number of pairs in which both entries grow together; the first entries are different."""
    ends = []
    for _, b in sorted(pairs):
        x = bisect_left(ends, b)
        ends[x:x + 1] = [b]
    return len(ends)


def crossing(arcs, L):
    """Largest number of arcs that cross each other."""
    far = max((t - s) // L for s, t in arcs) + 1
    every = [(s + m * L, t + m * L) for s, t in arcs for m in range(-far, 1)]
    return max(chain([(s, t) for s, t in every if s < c <= t]) for c in range(L))


def check_section_2():
    labelings = matchings = 0
    for d in (1, 2, 3):
        L = 2 * d
        for openers in combinations(range(L), d):
            kinds = ['o' if t in openers else 'c' for t in range(L)]
            closers = [t for t in range(L) if t not in openers]
            found = set()
            for word in product((1, 2, 3), repeat=d):
                for other in set(permutations(word)):
                    labels = [0] * L
                    for t, x in zip(openers + tuple(closers), word + other):
                        labels[t] = x
                    arcs = growth(kinds, labels)
                    assert crossing(arcs, L) == max(labels)
                    found.add(tuple(sorted(arcs)))
                    labelings += 1
            assert len(found) == number(3, d)
            for image in permutations(closers):
                for turns in product(range(4 if d < 3 else 3), repeat=d):
                    arcs = [(s, t + m * L) for s, t, m in zip(openers, image, turns)]
                    if all(s < t for s, t in arcs) and crossing(arcs, L) <= 3:
                        assert tuple(sorted(arcs)) in found
                        matchings += 1
    print('Section 2:', labelings, 'labelings,', matchings, 'matchings')


# ------------------------------------------------------------------ 2. from words to affine permutations

def affine(U, V, i):
    """The affine permutation with the words U, V: column q has the letter U[q mod n]. The first special column gets row n-1,
    then a constant is subtracted."""
    n = len(U)
    special = [q for q in range(n) if U[q] == 0]
    rows = [h for h in range(n) if V[h] == 0]
    rows = [n - 1] + [h + n for h in rows[:-1]]
    steps = []                                             # (block, kind of step, coordinate) is the order on the path
    for q in range(special[0], special[0] + n):
        m = sum(p + e <= q for p in special for e in (0, n)) - 1
        steps.append((m, 0 if U[q % n] == 0 else 2, q))
    for h in range(rows[0], rows[0] + n):
        m = sum(v + e <= h for v in rows for e in (0, n)) - 1
        steps.append((m, 1 if V[h % n] == 0 else 3, h))
    steps.sort()
    w = [None] * n
    for outer in (True, False):
        chosen = []
        for _, kind, z in steps:
            letter = (V if kind % 2 else U)[z % n]
            if outer and letter < i:
                chosen.append(('c' if kind % 2 else 'o', letter or i, z))
            if not outer and letter >= i:
                chosen.append(('o' if kind % 2 else 'c', letter - i + 1, z))
        if chosen:
            L = len(chosen)
            for s, t in growth([c[0] for c in chosen], [c[1] for c in chosen]):
                x, y = chosen[s][2], chosen[t % L][2] + t // L * n
                q, h = (x, y) if outer else (y, x)
                w[q % n] = h - q // n * n
    shift, rest = divmod(sum(w) - n * (n - 1) // 2, n)
    assert rest == 0
    return tuple(h - shift for h in w)


def avoids(w, i, j):
    """(3.1): no corner has a chain of i points to the left and above and a chain of j points to the right and below. For every
    column it is enough to look at the highest corner with the first property."""
    n = len(w)
    up, down = max(h - q for q, h in enumerate(w)), min(h - q for q, h in enumerate(w))
    for q in range(n):
        h = q + up
        while True:                                        # the corner to the right of column q and above row h
            if chain([(x, w[x % n] + x // n * n) for x in range(h - up, q + 1) if w[x % n] + x // n * n > h]) >= i:
                break
            h -= 1
        if chain([(x, w[x % n] + x // n * n) for x in range(q + 1, h - down + 1) if w[x % n] + x // n * n <= h]) >= j:
            return False
    return True


def number(k, n):
    """M_k(n), from M_k(n) = sum_a binom(n,a)^2 M_(k-1)(n-a)."""
    row = [1] + [0] * n
    for _ in range(k):
        row = [sum((factorial(m) // factorial(a) // factorial(m - a)) ** 2 * row[m - a] for a in range(m + 1)) for m in range(n + 1)]
    return row[n]


def check_theorem(i, j, n):
    k, found, pairs = i + j - 1, set(), 0
    for U in product(range(k), repeat=n):
        for V in set(permutations(U)):
            if V[-1] == 0:
                w = affine(U, V, i)
                assert sum(w) == n * (n - 1) // 2 and len({h % n for h in w}) == n and avoids(w, i, j)
                found.add(w)
                pairs += 1
    assert len(found) == pairs and pairs * k == number(k, n)
    return pairs


# ------------------------------------------------------------------ 3. complete lists

def windows(n, spread, keep=None):
    """All bijections w of the integers with w(q+n) = w(q)+n and w(0) = 0 for which the numbers w(q)-q differ by less than spread.
    If a function keep is given, a beginning of a window that does not satisfy it is not continued."""
    def go(w):
        if len(w) == n:
            yield tuple(w)
            return
        q = len(w)
        d = [h - x for x, h in enumerate(w)]
        for h in range(q + max(d) - spread + 1, q + min(d) + spread):
            if all((h - x) % n for x in w) and (keep is None or keep(w + [h] + [None] * (n - q - 1))):
                yield from go(w + [h])
    return go([0])


# ------------------------------------------------------------------ 4. the numbers in the text

def occurs(w, p):
    """The definition of containment, for a pattern p that is not a direct sum. Columns without a value (None) are left out.
    For every r >= 1 one of the entries before p_r is larger than p_r or a later entry, because p is not a direct sum. This gives
    a bound for the column of the entry number r: a column x has a value that is at least x + lowest."""
    n, m = len(w), len(p)
    lowest = min(h - q for q, h in enumerate(w) if h is not None)
    before = [[f for f in range(r) if p[f] > min(p[r:])] for r in range(m)]

    def go(chosen, last):
        r = len(chosen)
        if r == m:
            return True
        low = max((chosen[e] for e in range(r) if p[e] < p[r]), default=-10 ** 9)
        high = min((chosen[e] for e in range(r) if p[e] > p[r]), default=10 ** 9)
        for x in range(last + 1, min(chosen[f] for f in before[r]) - lowest if r else n):
            if w[x % n] is not None and low < w[x % n] + x // n * n < high and go(chosen + [w[x % n] + x // n * n], x):
                return True
        return False
    return go([], -1)


def everywhere(p):
    """Every affine permutation of period n for which the numbers w(q)-q differ by (m-1)n or more contains p, where m is the
    length of p. Take two classes of columns with such a difference. Their points are ordered like those of a permutation of
    period 2 with the window (2g, 1) for some g >= m-1: the points A_e = (2e, 2e+2g) and B_f = (2f+1, 2f+1), where A_e is to the
    left of B_f and above it exactly if 0 <= f-e < g. This function tests that p occurs for m-1 <= g <= 2(m-1). For a larger g let
    u be g/(m-1) rounded down and let g' be g/u rounded up. Then m-1 <= g' <= 2(m-1), and the points A_(ue), B_(uf) are ordered as
    for g', because 0 <= u(f-e) < g means the same as 0 <= f-e < g'."""
    return all(occurs((2 * g, 1), p) for g in range(len(p) - 1, 2 * len(p) - 1))


def avoiders(p, n):
    return list(windows(n, (len(p) - 1) * n, lambda w: not occurs(w, p)))


def length(w):
    n = len(w)
    return sum(w[x % n] + x // n * n < w[q] for q in range(n) for x in range(q + 1, q + n + max(w) - min(w) + 1))


def tableaux(k, n):
    """The number of permutations of n numbers without an increasing subsequence of length k+1, by the hook formula."""
    def partitions(rest, largest, parts):
        if rest == 0:
            yield ()
        elif parts:
            for a in range(min(rest, largest), 0, -1):
                for other in partitions(rest - a, a, parts - 1):
                    yield (a,) + other
    total = 0
    for shape in partitions(n, n, k):
        hooks = 1
        for r, a in enumerate(shape):
            for c in range(a):
                hooks *= a - c + sum(b > c for b in shape[r + 1:])
        total += (factorial(n) // hooks) ** 2
    return total


def determinant(k, top):
    """The coefficients of x^(2n)/n!^2 in Gessel's determinant det(I_|r-s|(2x)), r, s = 1, ..., k, for n = 0, ..., top."""
    size = 2 * top + 1
    entry = [[Fraction(0)] * size for _ in range(k)]
    for m in range(k):
        for a in range(top + 1):
            if 2 * a + m < size:
                entry[m][2 * a + m] = Fraction(1, factorial(a) * factorial(a + m))
    total = [Fraction(0)] * size
    for p in permutations(range(k)):
        sign = (-1) ** sum(p[a] > p[b] for a, b in combinations(range(k), 2))
        term = [Fraction(sign)] + [Fraction(0)] * (size - 1)
        for r in range(k):
            f = entry[abs(r - p[r])]
            term = [sum((term[a] * f[x - a] for a in range(x + 1)), Fraction(0)) for x in range(size)]
        total = [a + b for a, b in zip(total, term)]
    return [total[2 * a] * factorial(a) ** 2 for a in range(top + 1)]


def walks(k, n):
    """Walks with 2n-1 steps from 0 to the first unit vector: the steps are +e_1, ..., +e_k and -e_1, ..., -e_k in turn."""
    now = {(0,) * k: 1}
    for step in range(2 * n - 1):
        after = {}
        for x, number_of_walks in now.items():
            for r in range(k):
                y = x[:r] + (x[r] + (-1 if step % 2 else 1),) + x[r + 1:]
                after[y] = after.get(y, 0) + number_of_walks
        now = after
    return now[(1,) + (0,) * (k - 1)]


# k: the numbers M_k(n)/k and u_k(n) for n = 1, ..., 7. The row k = 5 is not in the paper.
TABLE_1 = {2: ([1, 3, 10, 35, 126, 462, 1716], [1, 2, 5, 14, 42, 132, 429]),
           3: ([1, 5, 31, 213, 1551, 11723, 90945], [1, 2, 6, 23, 103, 513, 2761]),
           4: ([1, 7, 64, 679, 7876, 96784, 1237888], [1, 2, 6, 24, 119, 694, 4582]),
           5: ([1, 9, 109, 1577, 25581, 448245, 8293545], [1, 2, 6, 24, 120, 719, 5003])}
TABLE_2 = {('00', '00'): ([1, 2], [1, 2], [1, 2]), ('01', '10'): ([2, 1], [2, 1], [3, 0]), ('10', '10'): ([0, 3], [0, 3], [-1, 4]),
           ('02', '20'): ([3, 0], [3, 0], [2, 1]), ('20', '20'): ([-1, 4], [-1, 4], [0, 3])}


def rotation(i, j):
    return tuple(range(j + 1, j + i + 1)) + tuple(range(1, j + 1))


def check_table_1():
    for k, (affine_numbers, ordinary) in TABLE_1.items():
        assert affine_numbers == [number(k, n) // k for n in range(1, 8)]
        assert ordinary == [tableaux(k, n) for n in range(1, 8)]
        if k < 5:
            assert [1] + ordinary == determinant(k, 7)
        for i in range(1, k + 1):                          # all rotations are avoided by equally many permutations
            p = rotation(i, k + 1 - i)
            for n in range(1, 7):
                assert ordinary[n - 1] == sum(not any(all((x[a] < x[b]) == (p[a] < p[b]) for a, b in combinations(range(k + 1), 2))
                                                      for x in combinations(y, k + 1)) for y in permutations(range(n)))
        for n in range(1, 8 if k < 4 else 6):
            assert walks(k, n) == affine_numbers[n - 1]


def window(U, V, i):
    """The affine permutation of the words U and V in the notation of the paper."""
    return [h + 1 for h in affine(tuple(map(int, U)), tuple(map(int, V)), i)]


def check_examples():
    assert sorted(growth('oocc', (2, 1, 1, 2))) == [(0, 7), (1, 2)]                       # Figure 1
    assert [window('0021', '1200', i) for i in (1, 2, 3)] == [[1, 4, 2, 3], [0, 6, 1, 3], [0, 7, 2, 1]]
    for (U, V), row in TABLE_2.items():
        assert tuple(window(U, V, i) for i in (1, 2, 3)) == row
    for w in windows(2, 16):                               # period 2: the length decides
        assert all(avoids(w, i, j) == (length(w) <= i + j - 2) for i in range(1, 6) for j in range(1, 6))
    sets = [{w for w in windows(3, 9) if avoids(w, i, 4 - i)} for i in (1, 2, 3)]
    assert len({frozenset(s) for s in sets}) == 3
    assert [[sum(length(w) == x for w in s) for x in range(7)] for s in sets[:2]] == [[1, 3, 6, 6, 9, 6, 0], [1, 3, 6, 9, 6, 6, 0]]


def check_refinements():
    """Section 5.2 for the pattern 312: the number of left-to-right maxima in a period, and the number of places at which all
    earlier values are smaller than all later ones (Theorem 4.2 of Ehrenborg, Kitaev and Steingrimsson)."""
    def binom(a, b):
        return factorial(a) // factorial(b) // factorial(a - b)
    for n in range(1, 6):
        maxima, places = [0] * (n + 1), [0] * (n + 1)
        for w in windows(n, 2 * n):
            if avoids(w, 1, 2):
                line = [w[q % n] + q // n * n for q in range(3 * n)]
                maxima[sum(max(line[q - n:q]) < line[q] for q in range(n, 2 * n))] += 1
                places[sum(max(line[q - n:q]) < min(line[q:q + n]) for q in range(n, 2 * n))] += 1
        assert maxima == [0] + [binom(n, a) * binom(n - 1, a - 1) for a in range(1, n + 1)]
        assert places == [0] + [binom(2 * n - a - 1, n - 1) for a in range(1, n + 1)]


def check_other_patterns():
    def right(p, numbers):
        assert everywhere(p) and [len(avoiders(p, n)) for n in range(1, len(numbers) + 1)] == numbers, p
    right((3, 4, 1, 2), [1, 5, 31, 213])
    right((3, 1, 4, 2), [sum((n - x) * factorial(n - 1 + x) // factorial(x) // factorial(n - 1) * 2 ** x for x in range(n)) // n
                         for n in (1, 2, 3, 4)])
    seen = set()
    for first, numbers in (((2, 3, 5, 1, 4), [1, 5, 31, 221, 1731]), ((2, 4, 5, 1, 3), [1, 5, 34, 281, 2626])):
        right(first, numbers)
        inverse = tuple(first.index(x) + 1 for x in range(1, 6))
        turned = [tuple(6 - x for x in reversed(p)) for p in (first, inverse)]
        for p in [inverse] + turned:
            right(p, numbers[:3])
        seen |= {first, inverse} | set(turned)
    # the patterns of length 5 that avoid 321 and are not direct sums
    rest = {p for p in permutations(range(1, 6)) if not any(a > b > c for a, b, c in combinations(p, 3))
            and all(max(p[:r]) > r for r in range(1, 5))}
    assert len(rest) == 14 and rest - seen == {rotation(i, 5 - i) for i in (1, 2, 3, 4)} | {(3, 1, 5, 2, 4), (2, 4, 1, 5, 3)}


if __name__ == '__main__':
    begin = time.time()

    def say(*text):
        print(*text, '(%.0f s)' % (time.time() - begin), flush=True)
    check_section_2()
    for i, j, n in ((1, 2, 7), (2, 1, 7), (1, 3, 5), (2, 2, 6), (3, 1, 5), (2, 3, 4), (3, 2, 4), (1, 5, 4), (3, 3, 4)):
        say('pattern', ''.join(map(str, rotation(i, j))), 'period', n, ':', check_theorem(i, j, n),
            'different affine permutations that avoid it')
    for i, j, n in ((1, 3, 4), (2, 2, 5), (3, 1, 4), (1, 4, 3), (2, 3, 3)):
        assert sum(avoids(w, i, j) for w in windows(n, (i + j - 1) * n)) * (i + j - 1) == number(i + j - 1, n)
    say('complete lists: right')
    check_table_1()
    say('Table 1, the determinant and the walks: right')
    check_examples()
    check_refinements()
    say('Figures 1 and 2, Table 2, the refinements and the lengths: right')
    check_other_patterns()
    say('the patterns of length 5: right')
    print('CONFIRMED')
