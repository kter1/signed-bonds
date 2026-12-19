"""Rebuild the nine P_- hulls from retained corners without the shift test.

Anchor the second center at zero. Take the polar of the signed binary
configuration. Use vertex truncation, checking edges by exact common rank.
Then count in the anchored lattice by slicing on the first center.
"""
from collections import Counter, defaultdict
from itertools import product, combinations_with_replacement
from math import factorial, gcd, prod, comb
from pathlib import Path
import sys
from recount import require, upper, MinRatio


def primitive(z):
    g = gcd(*z)
    return tuple(x//g for x in z)


def rank(rows):
    # Integer elimination, no tolerance or prime modulus.
    pivots = {}
    for w in rows:
        for i in sorted(pivots):
            if w[i]:
                u = pivots[i]
                z = tuple(u[i]*y-w[i]*x for x, y in zip(u, w))
                w = primitive(z) if any(z) else z
        if any(w):
            pivots[next(i for i, x in enumerate(w) if x)] = w
    return len(pivots)


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def corners(a, d):
    # Coordinates (first center, first leaves, all other noncenters).
    # The anchored second center is absent. Other signs follow by complementation.
    for z in product((0, 1), repeat=1+a+d):
        if not any(z):
            continue
        if z[0]:
            if all(z[1:1+a]):                 # the extra deleted face
                continue
            if any(z[1:1+a]) and not any(z[1+a:]):  # forbidden star side
                continue
        yield z
        yield tuple(-i for i in z)


def hull(a, d):
    dim = 1+a+d
    points = list(corners(a, d))
    unit = [v for v in points if sum(map(abs, v)) == 1]
    require(len(unit) == 2*dim, "missing axes")
    # Homogenize a polar vertex as (x, denominator).
    verts = {w+(1,): frozenset(v for v in unit if dot(v, w) == 1)
             for w in product((-1, 1), repeat=dim)}
    for p in sorted(set(points)-set(unit), key=lambda v: (-abs(sum(v)), v)):
        value = {w: dot(w, p)-w[-1] for w in verts}
        if max(value.values()) <= 0:
            # A redundant row can never be needed to identify a later edge.
            continue
        old, verts = verts, {}
        inner = [v for v in old if value[v] < 0]
        for w, rows in old.items():
            if value[w] <= 0:
                verts[w] = rows if value[w] < 0 else rows.union([p])
                continue
            for v in inner:
                common = rows & old[v]
                if len(common) < dim-1 or rank(common) != dim-1:
                    continue
                t = primitive(tuple(value[w]*x-value[v]*y for x, y in zip(v, w)))
                verts[t] = common.union([p])
    for w in verts:
        require(w[-1] > 0 and max(dot(w, p) for p in points) == w[-1], "invalid support")
        require(rank([p for p in points if dot(w, p) == w[-1]]) == dim, "not a facet")
        require(tuple(-z for z in w[:-1])+(w[-1],) in verts, "opposite")
    return set(verts)


def projected_rows(a, d):
    # Independently eliminate the translation from (12), both signs and box.
    # Full coordinates are A, all leaves, d values, B. A row is (v, rhs).
    n = a+d+2
    rows = []
    for i in range(n):
        v = [int(j == i) for j in range(n)]
        rows.append((v, 1))
        rows.append(([-x for x in v], 0))
    upper_rows = []
    for i in range(a):
        upper_rows.append(([1]+[int(j == i) for j in range(a)]+[-1]*d+[-1], 1))
    upper_rows.append(([1]+[1]*a+[0]*d+[-1], a))
    upper_rows.append(([a]+[1]*a+[1-a]*d+[-a], a))
    for v, rhs in upper_rows:
        rows.extend([(v, rhs), ([-x for x in v], rhs-sum(v))])
    plus, minus, out = [], [], set()
    for v, rhs in rows:
        row = tuple(v[:-1]+[rhs])
        slope = sum(v)
        if slope == 0:
            out.add(primitive(row))
        else:
            (plus if slope > 0 else minus).append((abs(slope), row))
    for (s, u), (t, v) in product(plus, minus):
        z = tuple(t*i+s*j for i, j in zip(u, v))
        if any(z[:-1]):
            out.add(primitive(z))
    return out


def table(s, limit, normals, offset):
    result = defaultdict(list)
    for z in combinations_with_replacement(range(-limit, limit+1), s):
        low, high = min(0, z[0]), max(0, z[-1])
        if high-low > limit:
            continue
        weight = factorial(s)//prod(factorial(b) for b in Counter(z).values())
        dots = tuple(dot(z, row[offset:offset+s]) for row in normals)
        result[low, high].append((weight, dots))
    return result


def lattice_counts(a, d, facets):
    limit = a+d+1
    # By permutation symmetry and rearrangement it suffices to test each
    # normal in nondecreasing order on each of the two sorted blocks.
    normals = set()
    for w in facets:
        v, rhs = w[:-1], w[-1]
        if max(sum(max(0, z) for z in v), sum(max(0, -z) for z in v)) <= rhs:
            continue  # automatic once all coordinates have spread <= m including 0
        canon = (v[0], *sorted(v[1:a+1]), *sorted(v[a+1:]), rhs)
        require(canon in facets, "symmetry")
        normals.add(canon)
    normals = sorted(normals)
    left = table(a, limit, normals, 1)
    right = table(d, limit, normals, 1+a)
    answer = [0]*(limit+1)
    for (l, u), lv in left.items():
        for (r, v), rv in right.items():
            lo, hi = min(l, r), max(u, v)
            if hi-lo > limit:
                continue
            for wt, x in lv:
                for wt2, y in rv:
                    rem = [(row[0], row[-1], i+j)
                           for row, i, j in zip(normals, x, y)]
                    for m in range(hi-lo, limit+1):
                        lower, higher = hi-m, lo+m
                        for z, b, t in rem:
                            if z > 0:
                                higher = min(higher, (m*b-t)//z)
                            elif z < 0:
                                lower = max(lower, -((m*b-t)//(-z)))
                            elif t > m*b:
                                break
                        else:
                            answer[m] += wt*wt2*max(0, higher-lower+1)
    return answer


def main():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from coefficients import inner_count, loss_bound  # comparison targets only
    checks = MinRatio()
    dilations = count = 0
    for n in range(5, 10):
        for a in range(1, n-3):
            d = n-2-a
            if d > a+1:
                continue
            f = hull(a, d)
            rows = projected_rows(a, d)
            require(f <= rows, "missing projected facets", n, a, f-rows)
            points = list(corners(a, d))
            require(all(max(dot(w, p) for p in points) <= w[-1] for w in rows),
                    "projection excluded a corner", n, a)
            if (a, d) == (3, 3):
                # The lift in Section 5.2 must use a fractional shift.
                z = (2, 1, 2, 2, 0, 0, 0)
                require(all(dot(z, w) <= 3*w[-1] for w in f), "fractional witness")
                for shift in (0, 1):
                    require(1+2*shift < 2 or 4-3*shift < 2,
                            "incorrect integral witness", shift)
            vals = lattice_counts(a, d, f)
            # Recover numerator by triangular subtraction, not alternating sums.
            h = []
            for m, total in enumerate(vals):
                h.append(total-sum(x*comb(n-1+m-i, m-i) for i, x in enumerate(h)))
            p = upper(n, a)
            require(all(0 < x <= y for x, y in zip(h, p)), "inclusion", n, a)
            for k in range(1, n-1):
                checks.test(h[k]**2, p[k-1]*p[k+1], n, a, k)
                require(p[k]-h[k] <= loss_bound(n, a, k), "small-order Lemma 7", n, a, k)
            expected = [inner_count(a, d, m) for m in range(n)]
            require(vals == expected, "shift count mismatch", n, a, vals, expected)
            print(f"n={n} a={a} d={d} facets={len(f)} h*={h}", flush=True)
            count += len(f)
            dilations += n
    require(dilations == 68 and checks.count == 50, "coverage")
    print(f"Verified {count} facets and {dilations} dilation counts")
    print(f"Verified Lemma 7 at all {checks.count} small interior indices")
    checks.report("Small inner hulls")


if __name__ == "__main__":
    main()
