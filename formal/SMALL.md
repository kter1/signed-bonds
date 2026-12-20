# How the small inner polytopes are counted

The [preprint, Section 5.2](https://github.com/kter1/signed-bonds/releases/download/v1.0.0/signed-bonds-1.0.0.pdf) counts accepted classes. The [Lean calculation](BondCheck/Small.lean) counts rejected ones. This note derives the grouping used by Lean. It identifies which steps have formal proofs and which still rely on the mathematical argument.

## Orientation and the second test

Write $n=a+d+2$, with $a\ge1$ and $d\ge2$. At dilation $m$ the number of integer tuples in $[0,m]^n$ with minimum zero is $(m+1)^n-m^n$. Reflection and renormalization interchange the two orientations of the center difference. If the difference vanishes, all the tests hold at shift zero. Thus it suffices to subtract twice the number of rejections for center values $A>B$. Write $t=A-B$ and take $1\le t\le m$ and $0\le B\le m-t$.

Let $y_i=m-u_i$ be the deficits on the $a$ first leaves, $L=\min y_i$, $U=\sum y_i$. The $d$ outside potentials are $v_j$ with sum $V$ and maximum $w$. A tuple is normalized if $B=0$, some $y_i=m$, or some $v_j=0$.

If $U<t$ the second test fails. All deficits are less than $m$, and the number of choices of the first block is $\binom{t+a-1}{a}$ by stars and bars. For every $B>0$, subtract the $m^d$ positive outside tuples. The total for this case is

$$
\binom{t+a-1}{a}\big((m-t+1)(m+1)^d-(m-t)m^d\big).
$$

This is the term `low` in `reject`. It is zero in the empty range at dilation zero.

## A single threshold for the outside sum

Suppose $U\ge t$. In units of $a$ times the real shift, put

$$
s=\min\{a(m-A),aL,U-t\},\qquad q=a(m-w).
$$

The full upper endpoint is $\min(s,q)$. At a scaled shift $x$, the first and third tests are

$$
at\le aL+aV+(d-1)x,\qquad
a^2t\le aU+a(a-1)V+(ad-d-a)x.
$$

The third test is redundant for $a=1$. For $a,d\ge2$ its slope is nonnegative. The two tests are therefore easiest at the upper endpoint. [Shift.lean](BondCheck/Shift.lean) proves this over the reals in `real_endpoint` and verifies the unique shift $2/3$ in the paper's example.

One may omit $q$ when testing feasibility. If $q<s$, then $U\ge t+q$ and $aV+q\ge at$ since $w\le V$ and $t\le m$. These imply the first inequality at $q$. For $a\ge2$ the right side of the second is at least

$$
at+(a-1)(aV+dq)\ge a^2t.
$$

Solving both tests at $s$ for the nonnegative integer $V$ gives a lower threshold $v$. It is the maximum of zero and the two ceilings

$$
\left\lceil\frac{at-aL-(d-1)s}{a}\right\rceil,
\quad
\left\lceil\frac{a^2t-aU-(ad-d-a)s}{a(a-1)}\right\rceil,
$$

omitting the second when $a=1$. The theorem `shift_criterion` proves $V\ge v$ equivalent to the endpoint tests with the original cap. In particular the computation never rounds the real shift to an integer shift.

## Counting rejected tuples

Only $L<t$ can contribute. Otherwise $U\ge aL\ge at$, so shift zero works. Also $v\le t$ because $U\ge t$. Hence for $V<v$ all outside coordinates are already below $m$. For $v>0$ the number of outside tuples with $V<v$ is $\binom{v+d-1}{d}$. Among these, $\binom{v-1}{d}$ are strictly positive.

Fix $L$ and write $z=U-aL$. The first block after subtracting $L$ has length $a$, sum $z$, entries from zero to $m-L$, and at least one zero. Write $W(a,c,z)$ for the count of such blocks with cap $c$. Inclusion–exclusion gives the number without the zero requirement as

$$
\sum_{i=0}^{\min(a,\lfloor z/(c+1)\rfloor)}
 (-1)^i\binom ai\binom{z-i(c+1)+a-1}{a-1}.
$$

Subtract the positive blocks by lowering the cap by one and the sum by $a$, with the count zero when $c=0$ or $z<a$. The resulting $W$ is `withZero`. The number rejected at fixed $t,B,L,z$ for $U\ge t$, $v>0$ is

$$
W(a,m-L,z)\binom{v+d-1}{d}
-\mathbf 1_{B>0}\, W(a,m-L-1,z)\binom{v-1}{d}.
$$

The subtraction discards precisely the tuples with all original potentials positive. The loop in `rejectAt` uses $L<t\le m$, so the smaller cap is nonnegative. The two rejection cases are disjoint.

## Which counting steps have proofs?

The optional [Weights.lean](audit/Weights.lean) proof defines ordered tuples by a Cartesian product. The theorem `withZero_correct` proves the formula for $W(a,c,z)$ when $1\le a\le5$, $0\le c\le8$ and $0\le z\le40$. It checks the one-coordinate recurrence and then inducts on the tuple length. The theorem `outside_counts` proves the two binomial formulas for tuples of length $1\le r\le5$ with entries between zero and $c$ and sum less than $v$, for $1\le v\le c\le8$. These ranges suffice because $a+d+2\le9$, $a\ge1$, $d\ge2$, $m\le8$, $z\le am$ and $v\le t\le m$. The unrestricted count also applies in the low case with $r=a$ and $v=t$.

[Inner.lean](BondCheck/Inner.lean) recomputes all 68 counts, extracts the nine numerators using signed integers and checks the 50 interior comparisons. [Result.lean](BondCheck/Result.lean) proves that the signed extraction agrees with the natural-number row used for the comparison. The reflection argument, the assembly of the groups into a count of normalized classes and the identification of these classes with lattice points still require mathematical review.
