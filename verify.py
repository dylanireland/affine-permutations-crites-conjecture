#!/usr/bin/env python3
"""Checks the theorem and the bijection of the paper

    Affine permutations avoiding 3412 or 4123: proof of conjectures of Crites, Woodhouse and Zizyte

for small periods. Python 3, no other packages, only whole numbers. The numbers of theorems, lemmas and sections are
those of the paper.
Run it with  python3 verify.py . The last line is CONFIRMED, or the program stops with an error.

The objects. An affine permutation of period n is a bijection w of the integers with w(q+n) = w(q)+n for all q and
w(1)+...+w(n) = 1+...+n. It is given by its window (w(1), ..., w(n)). It contains a pattern p_1 ... p_m if there are
integers q_1 < ... < q_m such that w(q_1), ..., w(q_m) are in the same order as p_1, ..., p_m. The patterns here are
(j+1) (j+2) ... (j+i) 1 2 ... j  with i, j >= 1, for example 4123, 3412 and 2341.

The claim. With k = i+j-1, the number of affine permutations of period n that avoid this pattern is 1/k times the
number of pairs of words of length n over k letters in which every letter occurs as often in the first word as in the
second. For i+j = 4 this is the formula of Crites, (1/3) sum_k binom(n,k)^2 binom(2k,k).

How it is tested.
1. A complete search finds all affine permutations that avoid the pattern. The search uses the definition of
   containment and one fact (Section 6): if w avoids the pattern, then the numbers w(q)-q differ by less than kn.
2. For every one of them the pair of words Phi_i(w) of Theorem 1.3 is computed as in Sections 3 and 4. The pairs have to
   be all pairs of words over k letters with the same letters and with last letter 0 in the second word, every pair once,
   and the inverse construction has to give w back.
3. For all affine permutations of period 2, 3 and 4 in some range, with no pattern in mind, the largest letter
   of Phi_i(w) has to say which of the patterns w avoids.
4. On the way the statements of Lemma 2.2 and Proposition 3.2 are tested in every case.
"""
import time
from itertools import product
from math import factorial

FAR = 10 ** 9


# ------------------------------------------------------------------ affine permutations and patterns

def rotation(i, j):
    """The pattern (j+1) ... (j+i) 1 ... j."""
    return tuple(range(j + 1, j + i + 1)) + tuple(range(1, j + 1))


def value(window, q):
    n = len(window)
    return window[(q - 1) % n] + (q - 1) // n * n


def contains(points, n, pattern):
    """The definition. points: the points (q, w(q)) of some columns q >= 1, ordered by q. Because of the period it is
    enough to look for occurrences whose first column is one of 1, ..., n."""
    chosen = []

    def choose(start):
        r = len(chosen)
        if r == len(pattern):
            return True
        low = max((chosen[e] for e in range(r) if pattern[e] < pattern[r]), default=-FAR)
        high = min((chosen[e] for e in range(r) if pattern[e] > pattern[r]), default=FAR)
        for x in range(start, len(points)):
            q, h = points[x]
            if r == 0 and q > n:
                return False
            if low < h < high:
                chosen.append(h)
                if choose(x + 1):
                    return True
                chosen.pop()
        return False
    return choose(0)


def avoiders(n, i, j):
    """All windows of affine permutations of period n that avoid the pattern. The search fixes w(1) = 1 and chooses w(2),
    w(3), ... one after the other; a choice that contains the pattern already is not continued. Adding a constant to all
    values does not change which patterns occur, and one constant gives the sum 1+...+n."""
    k, pattern, found = i + j - 1, rotation(i, j), []

    def extend(window):
        q = len(window) + 1
        if q > n:
            too_much = sum(window) - n * (n + 1) // 2
            assert too_much % n == 0
            found.append(tuple(h - too_much // n for h in window))
            return
        for h in range(q - k * n + 1, q + k * n):
            if all((h - window[r]) % n and abs((h - q) - (window[r] - r - 1)) < k * n for r in range(q - 1)):
                new = window + [h]
                # an occurrence that begins in the columns 1, ..., n ends before column n + kn, because its last entry is
                # smaller than its first one
                points = [(r + 1 + t * n, new[r] + t * n) for t in range(k + 1) for r in range(q)]
                if not contains(points, n, pattern):
                    extend(new)
    extend([1])
    return found


# ------------------------------------------------------------------ Section 2: matchings and labels
# A type is given by one period, a list of 'o' (opener) and 'c' (closer). A matching is given by its arcs (s, t) with s in
# the first period 0, ..., L-1. A line is given by its first step, and lab[s] is the present label of the line of s.

def matching_of_labels(kinds, labels):
    """From labels to the matching: the cells (s, t) are treated in the order of growing t-s. Returns arcs and levels."""
    L, lab, arcs, level, d = len(kinds), list(labels), [], {}, 0
    while any(lab):
        d += 1
        for s in range(L):
            t = (s + d) % L
            if kinds[s] == 'o' and kinds[t] == 'c' and lab[s] == lab[t] >= 1:
                level[s, s + d] = lab[s]
                if lab[s] == 1:
                    arcs.append((s, s + d))
                lab[s] -= 1
                lab[t] -= 1
    return arcs, level


def labels_of_matching(kinds, arcs):
    """From the matching to the labels: the same cells in the order of falling t-s, beginning with labels 0."""
    L, lab, level = len(kinds), [0] * len(kinds), {}
    for d in range(max((t - s for s, t in arcs), default=0), 0, -1):
        for s in range(L):
            t = (s + d) % L
            if kinds[s] == 'o' and kinds[t] == 'c':
                if (s, s + d) in arcs:
                    assert lab[s] == lab[t] == 0
                    lab[s] = lab[t] = level[s, s + d] = 1
                elif lab[s] == lab[t] >= 1:
                    lab[s] += 1
                    lab[t] += 1
                    level[s, s + d] = lab[s]
    return lab, level


def longest_chain(pairs):
    best = {}
    for s, t in sorted(pairs):
        best[s, t] = 1 + max((best[x, y] for x, y in best if x < s and y < t), default=0)
    return max(best.values(), default=0)


def around(pairs, L, c):
    """All translates (s, t) of the given pairs with s < c < t, where c is the place between the steps c-1 and c."""
    out = []
    for s, t in pairs:
        m = (c - t) // L - 1
        while s + m * L < c:
            if t + m * L >= c:
                out.append((s + m * L, t + m * L))
            m += 1
    return out


def test_levels(kinds, arcs, level):
    """Lemma 2.2: the longest chain of arcs around a place is the largest level of a cell around it."""
    L = len(kinds)
    for c in range(L):
        assert longest_chain(around(arcs, L, c)) == \
            max((x for cell, x in level.items() if around([cell], L, c)), default=0), 'Lemma 2.2'


# ------------------------------------------------------------------ Section 3: the path

def northwest(window, q, h):
    """The points of w in the columns up to q and above the row h."""
    top = max(window[r] - r - 1 for r in range(len(window)))
    return [(x, value(window, x)) for x in range(h - top, q + 1) if value(window, x) > h]


def special(window, i):
    """The special columns p in 1, ..., n with their rows s(p). g(q) is the height of the region Y above the column q."""
    n = len(window)

    def g(q):
        h = q + max(window[r] - r - 1 for r in range(n))
        while longest_chain(northwest(window, q, h)) < i:
            h -= 1
        return h
    height = [g(q) for q in range(n + 1)]
    assert height[n] == height[0] + n
    return [(q, height[q] + 1) for q in range(1, n + 1) if height[q] > height[q - 1]]


def path(pairs, n):
    """One period of the path (3.2), as a list of ('column', q) and ('row', h)."""
    pairs = pairs + [(pairs[0][0] + n, pairs[0][1] + n)]
    steps = []
    for (p, v), (p2, v2) in zip(pairs, pairs[1:]):
        steps += [('column', p), ('row', v)]
        steps += [('column', q) for q in range(p + 1, p2)] + [('row', h) for h in range(v + 1, v2)]
    assert len(steps) == 2 * n
    return steps


def part(steps, n, points, opener):
    """The type and the matching that belong to some of the points; opener is 'column' or 'row'."""
    place = {}
    for x, (kind, z) in enumerate(steps):
        place[kind, z % n] = x, z

    def when(kind, z):                                   # the number of the step of the path through this column or row
        x, z0 = place[kind, z % n]
        return x + (z - z0) // n * (2 * n)
    used = {when('column', q) % (2 * n) for q, h in points} | {when('row', h) % (2 * n) for q, h in points}
    order = sorted(used)
    number = {x: y for y, x in enumerate(order)}
    L, arcs = len(order), []
    for q, h in points:
        a, b = when('column', q), when('row', h)
        if opener == 'row':
            a, b = b, a
        assert a < b
        s, t = number[a % (2 * n)] + a // (2 * n) * L, number[b % (2 * n)] + b // (2 * n) * L
        arcs.append((s % L, t - s // L * L))
    return [steps[x] for x in order], ['o' if steps[x][0] == opener else 'c' for x in order], arcs, when


def words(window, i):
    """The pair of words Phi_i(w) of Theorem 1.3."""
    n = len(window)
    pairs = special(window, i)
    steps = path(pairs, n)
    points = [(q, window[q - 1]) for q in range(1, n + 1)]
    _, _, _, when = part(steps, n, points[:0], 'column')
    outer = [(q, h) for q, h in points if when('column', q) < when('row', h)]
    inner = [(q, h) for q, h in points if when('column', q) > when('row', h)]
    colour = {}
    for some, opener, shift in ((outer, 'column', 0), (inner, 'row', i - 1)):
        used, kinds, arcs, _ = part(steps, n, some, opener)
        labels, level = labels_of_matching(kinds, arcs)
        test_levels(kinds, arcs, level)
        for (kind, z), x in zip(used, labels):
            colour[kind, z % n] = x + shift
            if opener == 'column':                       # Proposition 3.2(a)
                is_special = any((z - (p if kind == 'column' else v)) % n == 0 for p, v in pairs)
                assert x == i if is_special else x < i, 'Proposition 3.2(a)'
    for p, v in pairs:
        assert colour['column', p % n] == colour['row', v % n] == i
        colour['column', p % n] = colour['row', v % n] = 0
    v = pairs[0][1]
    return tuple(colour['column', q % n] for q in range(1, n + 1)), \
        tuple(colour['row', h % n] for h in range(v - n + 1, v + 1))


def permutation(U, V, i):
    """The inverse of Phi_i, as in the proof of Proposition 4.1."""
    n = len(U)
    columns = [q for q in range(1, n + 1) if U[q - 1] == 0]
    rows = [h for h in range(1, n + 1) if V[h - 1] == 0]
    assert len(columns) == len(rows) and rows[-1] == n
    steps = path(list(zip(columns, [n] + [h + n for h in rows[:-1]])), n)
    w = {}
    for outer in (True, False):
        chosen = []
        for kind, z in steps:
            c = (U if kind == 'column' else V)[(z - 1) % n]
            if (c < i) == outer:
                chosen.append((kind, z, i if c == 0 else c if outer else c - i + 1))
        opener = 'column' if outer else 'row'
        arcs, _ = matching_of_labels(['o' if kind == opener else 'c' for kind, _, _ in chosen], [x for _, _, x in chosen])
        for s, t in arcs:
            a = chosen[s][1]
            b = chosen[t % len(chosen)][1] + t // len(chosen) * n
            q, h = (a, b) if outer else (b, a)
            w[(q - 1) % n + 1] = h - (q - 1) // n * n
    assert sorted(w) == list(range(1, n + 1))
    too_much = sum(w.values()) - n * (n + 1) // 2
    return tuple(w[q] - too_much // n for q in range(1, n + 1))


# ------------------------------------------------------------------ the tests

def squares(k, n):
    """M_k(n), the sum of (n! / (a_1! ... a_k!))^2 over all a_1 + ... + a_k = n."""
    def contents(parts, rest):
        if parts == 1:
            yield (rest,)
        else:
            for a in range(rest + 1):
                for other in contents(parts - 1, rest - a):
                    yield (a,) + other
    total = 0
    for a in contents(k, n):
        x = factorial(n)
        for b in a:
            x //= factorial(b)
        total += x * x
    return total


def binom(a, b):
    return factorial(a) // factorial(b) // factorial(a - b) if 0 <= b <= a else 0


def pairs_of_words(k, n):
    """All pairs (U, V) of words of length n over 0, ..., k-1 with the same letters and with last letter 0 in V."""
    same = {}
    for U in product(range(k), repeat=n):
        same.setdefault(tuple(sorted(U)), []).append(U)
    return {(U, V) for some in same.values() for U in some for V in some if V[-1] == 0}


def test_theorem(i, j, n):
    k = i + j - 1
    found = avoiders(n, i, j)
    assert len(found) == len(set(found))
    assert len(found) * k == squares(k, n), 'Corollary 1.4'
    if k == 3:
        assert 3 * len(found) == sum(binom(n, x) ** 2 * binom(2 * x, x) for x in range(n + 1)), 'Conjecture 1.1'
    images = {w: words(w, i) for w in found}
    assert set(images.values()) == pairs_of_words(k, n) and len(set(images.values())) == len(found), 'Theorem 1.3'
    for w, (U, V) in images.items():
        assert permutation(U, V, i) == w, 'inverse'
    for a in range(1, n + 1):                            # Section 5.2: the number of letters 0
        assert sum(U.count(0) == a for U, V in images.values()) == \
            binom(n, a) * binom(n - 1, a - 1) * (squares(k - 1, n - a) if k > 1 else int(a == n)), 'Section 5.2'
    return len(found)


def test_all_patterns(n, size, spread):
    """All affine permutations of period n for which the numbers w(q)-q differ by less than spread. An occurrence of a
    pattern that begins in the columns 1, ..., n ends before column n + spread, as in the function avoiders."""
    count = 0
    for rest in product(range(-spread + 1, spread), repeat=n - 1):
        w = (1,) + tuple(q + d for q, d in zip(range(2, n + 1), rest))
        if len({h % n for h in w}) < n or max(rest + (0,)) - min(rest + (0,)) >= spread:
            continue
        too_much = sum(w) - n * (n + 1) // 2
        w = tuple(h - too_much // n for h in w)
        points = [(q, value(w, q)) for q in range(1, n + spread + 1)]
        for i in range(1, size):
            U, V = words(w, i)
            assert sorted(U) == sorted(V) and V[-1] == 0 and permutation(U, V, i) == w, 'Theorem 1.3'
            for j in range(1, size - i + 1):
                assert (max(U) <= i + j - 2) == (not contains(points, n, rotation(i, j))), 'Theorem 1.3'
        count += 1
    return count


if __name__ == '__main__':
    begin = time.time()
    for size, longest in ((2, 5), (3, 6), (4, 4), (5, 4), (6, 3)):
        for i in range(1, size):
            j = size - i
            numbers = [test_theorem(i, j, n) for n in range(1, longest + 1)]
            print('pattern', ''.join(map(str, rotation(i, j))), 'avoided for n = 1, 2, ... by', numbers,
                  'affine permutations; bijection right (%.0f s)' % (time.time() - begin), flush=True)
    for n, size, spread in ((2, 6, 14), (3, 5, 11), (4, 4, 7)):
        print('period', n, ':', test_all_patterns(n, size, spread), 'affine permutations tested with all patterns up to'
              ' length', size, '(%.0f s)' % (time.time() - begin), flush=True)
    print('CONFIRMED')
