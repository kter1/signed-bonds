"""Finite part of the deleted-star proof. Run with assertions enabled."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial


def step(row, n, p, q):
    """Output k is (k+p) row[k] + (n+q-k) row[k-1], padded with zeros."""
    return [(k+p)*u + (n+q-k)*v
            for k, (u, v) in enumerate(zip(row+[0], [0]+row))]


def eulerian(limit):
    rows = [[], [1]]
    for n in range(2, limit+1):
        rows.append(step(rows[-1], n, 1, 0))
    return rows


def corrections(rows, b):
    """Yield (c,T) in ascending c, where T=(c+1)! R is padded to length n."""
    f = rows[b]
    for c in range(len(rows)-b-1):
        n = b+c+1
        if c >= 2:
            t = step(f, n, c, 1)
            yield c, t + [0]*(n-len(t))
        f = step(f, n, c, -c)
        if c:
            assert f[-1] == 0
            f.pop()


def prediction(n, stars):
    """Use the additive expression even on excluded examples to test its limits."""
    rows = eulerian(n)
    out = rows[n][:]
    for b in stars:
        c = n-b-1
        if c == 1:
            assert len(stars) == 1
            return [a+d for a, d in zip(rows[n-1]+[0], [0]+rows[n-1])]
        t = dict(corrections(rows, b))[c]
        for k, x in enumerate(t):
            assert x % factorial(c+1) == 0
            out[k] -= 2*(x//factorial(c+1))
    return out


def short_formula(rows, n, c):
    out = rows[n][:]
    factors = {2: {2: [-1, -4, -1]},
               3: {1: [2, -2], 2: [-1, -10, -1], 3: [-2, -6, 6, 2]}}
    for d, coefs in factors[c].items():
        for i, x in enumerate(rows[n-d]):
            for j, a in enumerate(coefs):
                out[i+j] += x*a
    return out


def loss_bound(n, a, k):
    """Coefficient bound from the two-star argument, using reciprocity on the right."""
    h = min(k, n-1-k)
    d = n-a-2
    return 2*((h+1)**d*comb(h+a+2-int(h == k), a+2) + a*comb(n+2*h-1, n))


def inner_count(a, d, m):
    """Count classes in the smaller polytope of (12), including real shifts."""
    values = range(m+1)

    def groups(size):
        return Counter((min(z), max(z), sum(z))
                       for z in product(values, repeat=size)).items()

    total = 0
    for A, B, leaves, outside in product(values, values, groups(a), groups(d)):
        (u0, u1, u), wu = leaves    # potential values before taking deficits
        (v0, v1, V), wv = outside
        if A < B or min(B, u0, v0) != 0:
            continue
        t = A-B
        U = a*m-u
        # shift equals a times the largest real shift allowed by the box
        # and the second inequality. The first test is easiest there.
        # So is the third for a >= 2. For a = 1 it repeats the second.
        shift = min(a*(m-max(A, u1, v1)), U-t)
        if shift < 0:
            continue
        if a*(m-u1+V-t)+(d-1)*shift < 0:
            continue
        if a >= 2 and a*(U+(a-1)*V-a*t)+(a*d-d-a)*shift < 0:
            continue
        total += wu*wv*(1+(A > B))  # reflection if centers are unequal
    return total


def check_small():
    checks = 0
    for n in range(5, 10):
        for d in range(2, (n-1)//2+1):
            a = n-d-2
            vals = [inner_count(a, d, m) for m in range(n)]
            lower = [sum((-1)**j*comb(n, j)*vals[k-j] for j in range(k+1))
                     for k in range(n)]
            p = prediction(n, (a,))
            assert lower[0] == lower[-1] == 1
            assert all(0 < x <= y for x, y in zip(lower, p))
            for k in range(1, n-1):
                assert lower[k]**2 > p[k-1]*p[k+1], (n, a, k)
                checks += 1
    print(f"Two-star inner polytope, n=5..9: {checks} strict comparisons")


def check_finite():
    rows = eulerian(127)
    pairs = indices = identities = 0
    boundary_rows = boundary_indices = 0
    for b in range(1, 125):
        for c, t in corrections(rows, b):
            n = b+c+1
            a = rows[n]
            if c in (2, 3):
                assert t == short_formula(rows, n, c), (n, b)
                identities += 1
            scale = (b+1)*factorial(c+1)
            v = [scale*x-2*n*y for x, y in zip(a, t)]
            assert len(v) == n and min(v) > 0, (n, b)
            pairs += 1
            for k in range(1, n-1):
                left, right = a[k-1], a[k+1]
                assert v[k]**2*left*right > max(v[k-1]*right,
                                                 v[k+1]*left)**2, (n, b, k)
                indices += 1
            # In the two-star proof the larger star is called a, here b.
            d = c-1
            if n >= 10 and 2 <= d <= b+1:
                assert b >= 3
                den = factorial(c+1)
                assert all(x % den == 0 for x in t)
                p = [x-2*(y//den) for x, y in zip(a, t)]
                for k in range(1, n-1):
                    bound = loss_bound(n, b, k)
                    assert p[k] > bound, (n, b, k)
                    assert (p[k]-bound)**2 > p[k-1]*p[k+1], (n, b, k)
                    boundary_indices += 1
                boundary_rows += 1
    assert pairs == sum(n-3 for n in range(4, 128))
    assert indices == sum((n-3)*(n-2) for n in range(4, 128))
    print(f"n=4..127: {pairs} positive rows, {indices} interior indices, "
          f"{2*indices} strict comparisons, {identities} short identities")
    assert boundary_rows == sum(1 for n in range(10, 128)
                                for d in range(2, (n-1)//2+1))
    print(f"Two-star dilation test, n=10..127: {boundary_rows} rows, "
          f"{boundary_indices} strict comparisons")


def check_constants():
    f = Fraction
    assert max(f(128, 378), f(128, 500)) < f(34, 100)
    discount = 129*f(11, 12)**128
    assert discount < 1
    assert f(143, 144)**128/(1-discount)**2 < f(412, 1000) < f(66, 100)**2
    h = 12
    assert f(128, 378)*(1+(2*h+1)*f(4, (h-1)**2)) < 1
    assert f(128, 1500)*(1+f(2, h)+f(4, (h-2)**3) +
                        (2*h+1)*(f(4, h)+f(7, (h-1)**2)+f(8, (h-2)**3))) < f(952, 1000) < 1
    for c in (7, 8):
        assert 4*c*f(128, 128-c) < 2**(c-1)
    assert 4*9*11 < 2**9
    assert f(12, 11)*(6+f(11, 11)+f(6, 121)) < 8
    assert 1+f(26, 12)*8+f(25, 12)*f(21, 2) < 45
    v = f(3, 2)**4
    assert v+f(25, 6)*(10*v+11) < 270
    n = 128
    for h in range(1, 64):
        w = comb(n+h, h)
        assert n*n*(w*w*(h+1)**64+n*w**3) < (h+1)**128
    # Equation (16). Square only the first ratio to clear its square root.
    for growth, base in ((1+f(7, 129), 2), (f(3, 2), 9)):
        ratio = f(129, 128)*growth
        assert ratio**4 < base and ratio**3 < base
    assert f(27, 4)**3 < 18**2
    assert 129**2*(f(27, 32)**129+129*f(18, 64)**129) < 1
    assert f(130, 129)**2*f(27, 32) < 1
    assert f(130, 129)**3*f(18, 64) < 1
    print("Equation (16): both ratio regimes, binomial constant and tail ratios passed")
    print("Large-n threshold inequalities passed with exact rational arithmetic")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to enable proof checks")
    check_constants()
    check_small()
    check_finite()
