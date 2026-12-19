"""Independent small examples. Build the signed bond hull by exact polarity."""
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb, factorial, gcd, prod

from coefficients import prediction


def graph(n, stars):
    adj = [set(range(n)) - {i} for i in range(n)]
    groups = []
    center = 0
    for b in stars:
        leaves = list(range(center+1, center+1+b))
        for i in leaves:
            adj[center].remove(i)
            adj[i].remove(center)
        groups.extend([[center], leaves] if b > 1 else [[center]+leaves])
        center += b+1
    if center < n:
        groups.append(list(range(center, n)))
    return adj, groups


def connected(adj, side):
    seen = {next(iter(side))}
    while True:
        enlarged = seen | (set.union(*(adj[i] for i in seen)) & side)
        if enlarged == seen:
            return seen == side
        seen = enlarged


def bonds(adj):
    # Anchor at a possible articulation so all the other singleton cuts are bonds.
    n = len(adj)
    whole = set(range(n))
    articulations = [i for i in whole if not connected(adj, whole-{i})]
    assert len(articulations) <= 1
    anchor = articulations[0] if articulations else n-1
    order = sorted(whole-{anchor})
    result = []
    for x in product(range(2), repeat=n-1):
        side = {i for i, bit in zip(order, x) if bit}
        if side and connected(adj, side) and connected(adj, whole-side):
            result.extend([x, tuple(-a for a in x)])
    return order+[anchor], result


def facets(adj):
    order, points = bonds(adj)
    d = len(adj)-1
    units = [tuple(s*int(i == j) for j in range(d))
             for i in range(d) for s in (-1, 1)]
    assert set(units) <= set(points)
    # Intersect the polar cube with each new halfspace. Vertices are homogeneous
    # primitive integer tuples, with a bit for each tight halfspace.
    vertices = {x+(1,): sum(1 << (2*j+(s == 1)) for j, s in enumerate(x))
                for x in product((-1, 1), repeat=d)}
    extra = sorted(set(points)-set(units), key=lambda x: (abs(sum(x)), x))
    for index, p in enumerate(extra, 2*d):
        bit = 1 << index
        inside, outside, keep = [], [], {}
        for x, mark in vertices.items():
            value = sum(a*b for a, b in zip(p, x))-x[-1]
            if value > 0:
                outside.append((x, mark, value))
            elif value == 0:
                keep[x] = mark | bit
            else:
                keep[x] = mark
                inside.append((x, mark, value))
        if outside:
            marks = list(vertices.values())
            for x, mx, fx in outside:
                for y, my, fy in inside:
                    common = mx & my
                    if common.bit_count() < d-1:
                        continue
                    # An edge has precisely its two endpoints on the common face.
                    if any(m != mx and m != my and m & common == common for m in marks):
                        continue
                    z = tuple(fx*b-fy*a for a, b in zip(x, y))
                    scale = gcd(*z)
                    keep[tuple(a//scale for a in z)] = common | bit
        vertices = keep

    # Return to unanchored coordinates so that the minimum can be fixed to zero.
    normals = set()
    for x in vertices:
        assert x[-1] > 0
        v = [0]*len(adj)
        for i, a in zip(order, x[:-1]+(-sum(x[:-1]),)):
            v[i] = a
        normals.add((tuple(v), x[-1]))
    assert all((tuple(-i for i in v), u) in normals for v, u in normals)
    return normals


def assignments(group, limit):
    # Every permutation within a group preserves the graph.
    for vals in combinations_with_replacement(range(limit+1), len(group)):
        mult = factorial(len(group))//prod(factorial(x) for x in Counter(vals).values())
        yield vals, mult


def counts(n, stars, limit):
    adj, groups = graph(n, stars)
    normals = facets(adj)
    # Every bond has coordinate spread one. Conversely a class of spread s
    # meets every normal with sum of positive entries <= u at dilation s.
    extra = [(v, u) for v, u in sorted(normals)
             if sum(v) == 0 and sum(max(0, x) for x in v) > u and max(v) > 0
             and next(x for x in v if x) > 0]
    assert all(sum(v) == 0 for v, _ in normals)
    hist = [0]*(limit+1)
    parts = []
    for group in groups:
        table = []
        for vals, weight in assignments(group, limit):
            dots = tuple(sum(v[i]*a for i, a in zip(group, vals)) for v, _ in extra)
            table.append((vals[0], vals[-1], weight, dots))
        parts.append(table)
    den = [u for _, u in extra]
    for assignment in product(*parts):
        if all(x[0] for x in assignment):
            continue
        level = max(x[1] for x in assignment)
        for u, nums in zip(den, zip(*(x[3] for x in assignment))):
            level = max(level, (abs(sum(nums))+u-1)//u)
            if level > limit:
                break
        else:
            hist[level] += prod(x[2] for x in assignment)
    for k in range(1, limit+1):
        hist[k] += hist[k-1]
    return hist, len(normals)


def numerator(n, vals):
    return [sum((-1)**j*comb(n, j)*vals[k-j] for j in range(k+1))
            for k in range(len(vals))]


def forests(n, largest=None):
    yield ()
    for b in range(1, min(n-1, largest if largest else n-1)+1):
        for rest in forests(n-b-1, b):
            yield (b,)+rest


def check_negative_roots(row):
    """Certify all roots by exact division and signs on a fixed rational grid."""
    assert row[0] == row[-1] == 1
    p = row[:]
    while sum(p[::2]) == sum(p[1::2]):  # p(-1) = 0
        quotient = [p[0]]
        for x in p[1:-1]:
            quotient.append(x-quotient[-1])
        assert quotient[-1] == p[-1]
        p = quotient
    signs = []
    for j in range(-10, 11):
        x = -(Fraction(2)**j)
        value = 0
        for coeff in reversed(p):
            value = value*x+coeff
        if value:
            signs.append(value > 0)
    changes = sum(s != t for s, t in zip(signs, signs[1:]))
    assert changes == len(p)-1, (row, changes)


def main():
    total = cases = controls = 0
    complete = 0
    small_boundary = set()
    middle_checks = 0
    examples = {(5, (1,)): [1, 24, 64, 26, 1], (5, (2,)): [1, 20, 50, 20, 1],
                (5, (1, 1)): [1, 22, 56, 22, 1]}
    for n in range(3, 10):
        for stars in forests(n):
            if stars == (n-1,):
                continue  # disconnected
            spare = n-sum(b+1 for b in stars)
            boundary = len(stars) == 2 and spare < 2
            redundant = boundary and spare == 0 and stars[-1] == 1
            if n == 9 and (not boundary or redundant):
                continue
            limit = n-1 if n <= 7 else n-4 if boundary and not redundant else 3
            vals, nf = counts(n, stars, limit)
            a = numerator(n, vals)
            if n <= 7:
                assert len(a) == n
                check_negative_roots(a)
                complete += 1
            if (n, stars) in examples:
                assert a == examples[n, stars]
            if boundary and not redundant:
                controls += 1
                status = "boundary"
                if n <= 7:
                    assert len(a) == n and min(a) > 0
                    assert all(a[i]**2 > a[i-1]*a[i+1] for i in range(1, n-1))
                    small_boundary.add((n, stars))
                else:
                    assert n in (8, 9) and len(a) == n-3
                    p = prediction(n, stars[:1])
                    for k in (n-5, n-4):
                        assert a[k] > 0 and a[k]**2 > p[k-1]*p[k+1], (n, stars, k)
                        middle_checks += 1
                if n == 6 and stars == (2, 1):
                    assert a == [1, 49, 274, 288, 57, 1]
                    predicted = prediction(n, stars)
                    assert predicted == [1, 49, 280, 292, 57, 1]
                    print(f"Prediction n=6 stars=(2, 1) h*={predicted}")
            else:
                expected = prediction(n, stars[:1] if redundant else stars)
                assert expected[:limit+1] == a, (n, stars, a, expected)
                cases += 1
                total += len(a)
                status = "pass"
            print(f"{status:8s} n={n} stars={str(stars):15s} facets={nf:3d} h*[:{limit+1}]={a}",
                  flush=True)
    assert small_boundary == {(5, (1, 1)), (6, (2, 1)), (6, (2, 2)),
                              (7, (2, 2)), (7, (3, 1)), (7, (3, 2))}
    assert middle_checks == 18 and controls == 15
    print(f"Passed {total} dilation counts in {cases} graphs, plus {controls} boundary graphs")
    print(f"Strict log-concavity verified for all {len(small_boundary)} small boundary cases")
    print(f"Verified {middle_checks} central comparisons for n=8,9")
    assert complete == 36
    print(f"Certified negative real roots for {complete} full graph numerators, n=3..7")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to enable proof checks")
    main()
