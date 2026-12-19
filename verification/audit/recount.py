"""Recompute by binomial inversion. Import the primary arrays only to compare."""
from math import comb, factorial
from fractions import Fraction
from pathlib import Path
import sys


def require(test, *case):
    if not test:
        raise AssertionError(case)


def numerator(values, n):
    # Multiply the actual count series by (1-t)^n. Compute through degree n
    # to catch dimension and endpoint errors.
    factors = [(-1)**j*comb(n, j) for j in range(n+1)]
    coeff = [sum(v*f for v, f in zip(values[i::-1], factors)) for i in range(n+1)]
    require(coeff.pop() == 0, "tail", n)
    return coeff


def uncut(n):
    return numerator([(m+1)**n-m**n for m in range(n+1)], n)


def correction(n, leaves):
    # Count the two cases for a highest lift from (4), with no F_j or T recurrence.
    c = n-1-leaves
    counts = [0]
    running = 0
    for m in range(1, n+1):
        choices = (m+1)**leaves - m**leaves
        running += comb(m+c-1, m-1)*choices
        counts.append(running + comb(m+c-1, c+1)*choices)
    return numerator(counts, n)


def upper(n, a):
    return [x-2*y for x, y in zip(uncut(n), correction(n, a))]


def cumulative(variables, budget):
    # Stars and bars with a slack variable.
    return comb(variables+budget, budget)


class MinRatio:
    def __init__(self):
        self.p = self.q = 1
        self.where = None
        self.count = 0

    def test(self, p, q, *where):
        require(p > q > 0, "comparison", where, p, q)
        self.count += 1
        if self.where is None or p*self.q < q*self.p:
            self.p, self.q, self.where = p, q, where

    def report(self, what):
        print(f"{what}: {self.count} comparisons. Tightest squared ratio "
              f"{self.p/self.q:.12g} at {self.where}", flush=True)


def audit_rows(start, stop, compare=False):
    if compare:
        # None of the calculations to be tested uses the original generators.
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
        from coefficients import eulerian, corrections
        ref_e = eulerian(stop)
        ref_c = {a: corrections(ref_e, a) for a in range(1, stop-2)}
        if start > 4:
            for a, gen in ref_c.items():
                for _ in range(max(0, start-a-3)):
                    next(gen)
    stars, pairs = MinRatio(), MinRatio()
    star_rows = pair_rows = 0
    for n in range(start, stop+1):
        e = uncut(n)
        require(sum(e) == factorial(n) and e == e[::-1], "uncut", n)
        if compare:
            require(e == ref_e[n], "Eulerian", n)
        # Traverse by increasing total size, then DECREASING outside count.
        for a in range(1, n-2):
            r = correction(n, a)
            c = n-1-a
            require(r[1] == 2**a-1 and min(r) >= 0 and not any(r[a+2:]), "support", n, a)
            if compare:
                cc, t = next(ref_c[a])
                require(cc == c and t == [u*factorial(c+1) for u in r], "T", n, a)
            # Remove the common factorial in (6), and compare the two neighbors
            # separately after cross cancellation. No roots or floats in tests.
            v = [(a+1)*x-2*n*y for x, y in zip(e, r)]
            require(min(v) > 0 and len(v) == n, "positive", n, a)
            star_rows += 1
            for k in range(1, n-1):
                center = v[k]**2
                stars.test(center*e[k-1], v[k-1]**2*e[k+1], n, a, k, "left")
                stars.test(center*e[k+1], v[k+1]**2*e[k-1], n, a, k, "right")
            # Generate a two-star row precisely when some second size b and
            # r=0,1 meet the hypotheses, excluding the redundant spare edge.
            if n < 10 or not any(1 <= n-2-a-spare <= a and n-2-a >= 2
                                 for spare in (0, 1)):
                continue
            pair_rows += 1
            p = [x-2*y for x, y in zip(e, r)]
            d = n-a-2
            for k in range(1, n-1):
                if 2*k < n:
                    m = k
                    first = (m+1)**d*cumulative(a+2, m-1)
                    second = a*cumulative(n, 2*m-1)
                else:
                    m = n-k
                    first = m**d*cumulative(a+2, m-1)
                    second = a*cumulative(n, 2*m-3)
                low = p[k]-2*(first+second)
                require(low > 0, "center", n, a, k)
                pairs.test(low*low, p[k-1]*p[k+1], n, a, k)
    status = "Recurrence arrays agree." if compare else "Additional orders beyond the finite proof."
    print(f"n={start}..{stop}. Star rows {star_rows}, two-star rows {pair_rows}. {status}")
    stars.report("Equation (6)")
    pairs.report("Equation (14)")
    if start == 4 and stop == 127:
        require((star_rows, stars.count, pair_rows, pairs.count) ==
                (7750, 1302000, 3835, 323497), "coverage")


def thresholds():
    f = Fraction
    # Verify the polynomial identity used for (9). The reduced expression
    # has degree at most 2 in each of m,t,c. Use four points per variable.
    for c in range(2, 6):
        for m in range(1, 5):
            for t in range(4):
                lhs = ((m-1)*((1-t)*(m+c-1)+(c+1)*t)
                       - t*(m+c-1)*((1-t)*(m+c)+(c+1)*t))
                rhs = ((1-t)**2*(m*m+(c-2)*m)
                       -(c-1)*(1+t*t)-(c*c-c+2)*t)
                require(lhs == rhs, "identity", c, m, t)
    for h in range(1, 12):
        eps = 129*f(h, h+1)**128
        require(eps < 1 and f(h*(h+2), (h+1)**2)**128 <
                f(103, 250)*(1-eps)**2, "edge", h)
    require(f(128, 378) < f(34, 100) and f(128, 500) < f(34, 100), "positive")
    h = 12
    require(f(128, 3*126)*(1+25*(1+f(4, 2)+1)/11**2) < 1, "c=2")
    tmax = 1+f(2, h)+f(4, 10**3)
    tmin = 1-f(2, h)-f(7, 11**2)-f(4, 10**3)
    require(f(128, 12*125)*(26*tmax-25*tmin) < f(119, 125), "c=3")
    for c in [7, 8, 9]:
        n = 128 if c < 9 else c+2
        require(f(4*c*n, (n-c)*2**(c-1)) < 1, "h<2c", c)
    require(f(12, 11)*(6+f(11, 11)+f(6, 121)) < 8, "c=4 product")
    require(1+f(26, 12)*8+f(25, 12)*f(21, 2) < 45, "c=4 margin")
    require(f(3, 2)**4 + f(25, 6)*(10*f(3, 2)**4+11) < 270, "c=5")
    for h in range(1, 64):
        w = comb(128+h, 128)
        z = f(w*w, (h+1)**64)+f(128*w**3, (h+1)**128)
        require(128**2*z < 1, "eq.16", h)
    for growth, base in [(1+f(7, 129), 2), (f(3, 2), 9)]:
        y = f(129, 128)*growth
        require(y**4 < base and y**3 < base, "eq.16 ratios")
    require(f(27, 4)**3 < 18**2 and 129**2*(f(27, 32)**129+
            129*f(18, 64)**129) < 1, "eq.16 tail")
    require((f(130, 129)**2*f(27, 32) < 1 and f(130, 129)**3*f(18, 64) < 1),
            "eq.16 tail ratios")
    print("Rational bounds and reduced polynomial identity passed", flush=True)


def negative_controls():
    # A zonotope shortcut would require every exposed 2-face to be centrally
    # symmetric. Check the triangle in K5 with the first edge deleted.
    weights = (3, 3, -2, -2, -2)
    sides = [i for i in range(1, 31) if i not in (3, 28)]
    scores = {i: sum(x for j, x in enumerate(weights) if (i >> j) & 1) for i in sides}
    require({i for i in sides if scores[i] == max(scores.values())} == {7, 11, 19},
            "exposed triangle")
    require(upper(5, 1) == [1, 24, 64, 26, 1], "nonpalindromic control")
    # Failure of the additive prediction outside the distance hypothesis.
    one = upper(6, 2)
    both = [u-2*v for u, v in zip(one, correction(6, 1))]
    require(both == [1, 49, 280, 292, 57, 1], "additive stress test")
    require(both != [1, 49, 274, 288, 57, 1], "compare with check_hulls.py")
    print("Geometry and separation controls passed", flush=True)


if __name__ == "__main__":
    negative_controls()
    thresholds()
    audit_rows(4, 127, compare=True)
    audit_rows(128, 131, compare=False)
