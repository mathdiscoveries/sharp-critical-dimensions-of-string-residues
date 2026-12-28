"""Recompute the critical dimensions at small levels, and numerical zeros of
the lowest coefficients at large levels, for the three residue families."""

from fractions import Fraction as Q
from math import ceil, exp, factorial, gamma, lgamma, log, pi, sin

from ouropen_emit import Emitter

EULER = 0.57721566490153286
ZETA2, ZETA3 = pi**2 / 6, 1.2020569031595942
LAST = {'P': 40, 'R': 20, 'S': 20}
RATE = {'P': 1, 'R': 2, 'S': 2}
POWERS = (2, 4, 8, 20)


# ------------------------------------------------------- exact small levels
def mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def rising(n, first, last):
    """The product of t + j over first <= j <= last, in powers of x."""
    out = [Q(1)]
    for j in range(first, last + 1):
        out = mul(out, [Q(2 * j - n, 2), Q(n, 2)])
    return out


def residue(family, n):
    """P_n, R_n or S_n for n >= 3 in powers of x, from the definition."""
    p = rising(n, 1, n - 1)
    if family == 'P':
        return p
    t, u = [Q(-n, 2), Q(n, 2)], [Q(-n, 2), Q(-n, 2)]
    # left = P_n / (t + 1), right = -P_n / (u + 1) since u + 1 = -(t + n - 1).
    left, right = rising(n, 2, n - 1), rising(n, 1, n - 2)
    parts = [(mul(mul(t, u), mul(p, p)), Q(-1, n + 1)),
             (mul(u, mul(left, p)), Q(-n)), (mul(t, mul(right, p)), Q(n))]
    out = [Q(0)] * (2 * n + 1)
    for poly, c in parts:
        for i, v in enumerate(poly):
            out[i] += c * v
    return mul(out, [Q(3), Q(0), Q(1)]) if family == 'S' else out


def spin(poly, lam, J):
    """The coefficient of the Gegenbauer polynomial of index J."""
    total, top = Q(0), (len(poly) - 1 - J) // 2
    for i in range(top + 1):
        m = J + 2 * i
        rise = Q(1)
        for r in range(J + i + 1):
            rise *= lam + r
        total += poly[m] * Q(factorial(m), 2**m * factorial(i)) * \
            (J + lam) / rise
    return total


def bracket(poly, low, steps=14):
    """Return lambda endpoints with lowest coefficient positive at lo and
    nonpositive at hi in the tested cases. The dimension is 2 lambda + 3."""
    lo = Q(1, 2)
    while spin(poly, lo + Q(1, 2), low) > 0:
        lo += Q(1, 2)
    hi = lo + Q(1, 2)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if spin(poly, mid, low) > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def hundred(out):
    """An exact bracket of the critical dimension of P at level 100."""
    poly = residue('P', 100)
    coefs = []
    for name, what, text in (('low', 'lower', '13.99378'),
                             ('high', 'upper', '13.99381')):
        lam = (Q(text) - 3) / 2
        coefs.append([spin(poly, lam, J) for J in range(1, 100, 2)])
        out.emit(f'Phundred{name}', text, tex=text,
                 note=f'Exact {what} bound for P at level 100')
    out.check('P 100', coefs[0][0] > 0 > coefs[1][0] and
              min(coefs[0][1:]) > 0 and min(coefs[1][1:]) > 0)
    # The lower end already lies above the critical dimension of level 101.
    out.check('P 101', spin(residue('P', 101),
                            (Q('13.99378') - 3) / 2, 0) < 0)


def limits(out, found):
    """Levels that the theorem and the middle-spin estimate exclude."""
    for family in LAST:
        gaps = {n: d - 2 * RATE[family] * log(n) - 6
                for (f, n), d in found.items() if f == family}
        last = max(n for n, gap in gaps.items() if gap > 0)
        # The brackets for d are far narrower than any of these gaps.
        out.check(f'gap {family}', min(map(abs, gaps.values())) > 1e-3)
        out.emit(f'over{family}', str(last), tex=str(last),
                 note=f'Last tested level at which the critical dimension of '
                 f'{family} exceeds 2k log n + 6')
    for name, n in (('first', 60), ('second', 120)):
        L, poly = log(n), residue('P', n)
        low, high = n**.5 * L / 40, n**.5 * L * L
        spins = [J for J in range(1, n, 2) if low <= J <= high]
        bad = [J for J in spins if spin(poly, Q(ceil(L + 1.5)), J) <= 0]
        out.check(f'middle {n}', len(bad) > 0)
        out.emit(f'middle{name}', str(n), tex=str(n),
                 note=f'Level of P at which {len(bad)} spins in the range of '
                 f'the middle-spin estimate, from {bad[0]} to {bad[-1]}, '
                 'have a coefficient that is not positive')


def small(out):
    """Table of the critical dimensions at small levels."""
    found = {}
    for family, last in LAST.items():
        for n in range(3, last + 1):
            poly = residue(family, n)
            low = (n - 1) % 2 if family == 'P' else 0
            lo, hi = bracket(poly, low)
            higher = range(low + 2, len(poly), 2)
            out.check(f'{family} {n}', spin(poly, lo, low) > 0 and
                      spin(poly, hi, low) <= 0 and
                      all(spin(poly, hi, J) > 0 for J in higher))
            ends = 2 * lo + 3, 2 * hi + 3
            # The critical dimension lies between the ends, so it rounds alike.
            out.check(f'rounding {family} {n}',
                      round(ends[0], 2) == round(ends[1], 2))
            found[family, n] = float(ends[1])
            text = f'{float(round(ends[1], 2)):.2f}'
            out.emit(f'{family}small{n}', text, tex=text,
                     note=f'Critical dimension of {family} at level {n}, '
                     f'above {ends[0]} and at most {ends[1]}')
    out.check('level three', spin(residue('P', 3), Q(7, 2), 0) == 0)
    for family in LAST:
        rows = [(d, n) for (f, n), d in found.items() if f == family]
        out.emit(f'{family}least', str(min(rows)[1]), tex=str(min(rows)[1]),
                 note='Tested level with the smallest critical dimension')
    for name, dim in (('Eleven', 11), ('Twelve', 12)):
        last = max(n for (f, n), d in found.items() if f == 'P' and d <= dim)
        out.emit(f'last{name}', str(last), tex=str(last),
                 note=f'Last tested level of P not positive in dimension {dim}')
    return found


# ------------------------------------------------------ large levels
def rgamma(z):
    """1/Gamma(z) for real z."""
    return 1 / gamma(z) if z >= .5 else gamma(1 - z) * sin(pi * z) / pi


def ratio(n, s):
    """Approximate n^s Gamma(n - s) / Gamma(n). For n >= 10^5 retain
    terms through n^(-2) in the logarithmic expansion."""
    if n < 1e5:
        return exp(lgamma(n - s) - lgamma(n) + s * log(n))
    return exp(s * (s + 1) / (2 * n) + s * (s + 1) * (2 * s + 1) /
               (12 * n * n))


def shape(family, n, s):
    """Approximate n^(k s) F(s) on the integration interval using ratio()
    with its large-n truncation."""
    p, a = ratio(n, s), rgamma(1 - s)
    if family == 'P':
        return p * a
    # rgamma(2 - s) / rgamma(1 - s) stands for 1 / (1 - s).
    value = p * p * (n * (n - s) * a * rgamma(2 - s) - a * a *
                     (s * (n - s) / (n + 1) + n * s / (n - 1 - s))) / n**2
    return value if family == 'R' else value * ((1 - 2 * s / n)**2 + 3) / 4


NODES = (0.1834346424956498, 0.525532409916329, 0.7966664774136267,
         0.9602898564975363)
MASS = (0.362683783378362, 0.3137066458778873, 0.2223810344533745,
        0.1012285362903763)


def lowest(family, n, D, low, pieces=280, end=14):
    """Approximate n^k times I_e by Gauss quadrature to min(n/2, end)."""
    a, k, L = (D - 2) / 2, RATE[family], log(n)
    top = min(n / 2, end)
    h, total = top / pieces, 0
    for i in range(pieces):
        for node, mass in zip(NODES, MASS):
            for sign in (-1, 1):
                s = h * (i + (1 + sign * node) / 2)
                w = (a - 1) * (log(s) + log(1 - s / n)) - k * L * (s - 1)
                x = 1 - 2 * s / n if low else 1
                total += mass * shape(family, n, s) * x * exp(w)
    return total * h / 2


def critical(family, n, low):
    """The zero of the lowest coefficient near its asymptotic value."""
    k, L = RATE[family], log(n)
    lo = 2 * k * (L + EULER) + 2
    hi = lo + 12 / L
    if not lowest(family, n, lo, low) > 0 > lowest(family, n, hi, low):
        raise ValueError(f'no sign change for {family} at n = {n}')
    for _ in range(34):
        mid = (lo + hi) / 2
        if lowest(family, n, mid, low) > 0:
            lo = mid
        else:
            hi = mid
    return lo


def large(out, found):
    """Numerical zeros and the two truncations at n = 10^2, ..., 10^20.

    Each zero is one change of sign near the asymptotic value. The integral
    is cut off at s = 14, and ratio() uses two terms of a series from
    n = 10^5 on. Earlier zeros and other spins are not examined, so this
    calculation does not show that the zeros are critical dimensions.
    """
    for family, n in (('P', 39), ('P', 40), ('R', 20), ('S', 20)):
        low = (n - 1) % 2 if family == 'P' else 0
        out.check(f'quadrature {family} {n}',
                  abs(critical(family, n, low) - found[family, n]) < 2e-4)
    for power in POWERS:
        n, L = 10.0**power, power * log(10)
        for family in 'PRS':
            k = RATE[family]
            value = critical(family, n, 1 if family == 'P' else 0)
            two = 2 * k * (L + EULER) + 2
            three = two + 2 * (ZETA2 + ZETA3) / L
            for name, v, what in (
                    ('', value, 'Numerical zero of the lowest coefficient'),
                    ('two', two, 'Two main terms of the expansion'),
                    ('three', three, 'Expansion with the 1/log n term')):
                text = f'{v:.3f}'
                out.emit(f'{family}large{name}{power}', text, tex=text,
                         note=f'{what} for {family} at level 10^{power}')
            out.check(f'order {family} {power}',
                      abs(value - three) * L * L < 10)
    twice = f'{2 * (ZETA2 + ZETA3):.3f}'
    out.emit('constant', twice, tex=twice,
             note='Twice the sum of zeta(2) and zeta(3)')
    level = exp(12 - EULER)
    out.emit('level26', f'{level:.0f}', tex=f'{level / 1e4:.1f}',
             note='exp(12 - gamma) in units of 10^4')
    old = exp(12 * EULER)
    out.emit('old26', f'{old:.0f}', tex=f'{old / 1e3:.1f}',
             note='exp(12 gamma) in units of 10^3')


def graphic(out):
    """The zeros at large levels that figures/critical.py plots.

    A second quadrature up to s = 28 instead of s = 14 must have its change
    of sign within 1e-6 of each zero.
    """
    points = [(f, 10.0**p, f'{f}plot{p}', f'10^{p}')
              for f in 'PR' for p in range(2, 13)]
    points.append(('P', 10.0**8 + 1, 'Pplotodd', '10^8 + 1'))
    for family, n, name, level in points:
        low = 1 if family == 'P' and name != 'Pplotodd' else 0
        zero = critical(family, n, low)
        below, above = (lowest(family, n, zero + h, low, 560, 28)
                        for h in (-1e-6, 1e-6))
        out.check(f'plot {name}', below > 0 > above)
        text = f'{zero:.4f}'
        out.emit(name, text, tex=text, note='Plotted numerical zero of the '
                 f'spin-{low} coefficient of {family} at level {level}')
    weights(out, zero)


def relative(J, lam, n, s):
    """Approximate the normalized Gegenbauer polynomial of index J at
    1 - 2s/n by terms 0 through 199 of the hypergeometric series."""
    total = term = 1.0
    for m in range(1, 200):
        term *= -(J - m + 1) * (J + 2 * lam + m - 1) / (m * (lam + m - .5)) \
            * s / n
        total += term
    return total


def weights(out, zero):
    """The weight of spin 40000 relative to spin 0 that the figure plots."""
    values = [relative(40000, (zero - 3) / 2, 10.0**8 + 1, i / 2)
              for i in range(5)]
    out.check('plot weight', values[0] == 1 and
              all(a > b > 0 for a, b in zip(values, values[1:])))
    for i, value in enumerate(values):
        text = f'{value:.4f}'
        out.emit(f'weightplot{i}', text, tex=text,
                 note=f'Plotted weight of spin 40000 at s = {i / 2}')


def algebra(out):
    """The two factorizations of R_n, exactly, at small levels."""
    for n in range(3, 11):
        r, p = residue('R', n), rising(n, 1, n - 1)
        a = rising(n, 2, n - 2)
        d = 4 * (n + 1)
        quartic = [Q(n**4, 4 * d) - Q(n * n * (n - 1), d) + Q(n**3, 2) - n * n,
                   Q(0), Q(n**3, 2) - Q(n**4, 2 * d) + Q(n * n * (n - 1), d),
                   Q(0), Q(n**4, 4 * d)]
        out.check(f'product {n}', r == mul(mul(p, a), quartic) and
                  min(quartic[::2]) > 0)
        first = mul([Q(n * (7 * n + 8), d), Q(0), Q(n * n, d)], mul(p, p))
        second = mul(p, a) + [Q(0)] * 4
        out.check(f'sum {n}', r == [x + n * (n - 1) * (n - 2) * y
                                    for x, y in zip(first, second)])


def main():
    out = Emitter()
    algebra(out)
    found = small(out)
    limits(out, found)
    large(out, found)
    hundred(out)
    graphic(out)
    out.save()


if __name__ == '__main__':
    main()
