"""Exact multivariate polynomial arithmetic with the inverse handling of Lean's `ring`.

`ring` (and therefore `linear_combination`, which ends with `ring1`) normalizes an
expression in a field as follows: `a / b = a * b⁻¹`; `(a * b)⁻¹ = a⁻¹ * b⁻¹`; numerals are
inverted exactly; the inverse of an atom is a new atom; the inverse of a sum is an atom of
its own (after the sum is normalized); and `a * a⁻¹` is NOT simplified to `1` (it is `0` when
`a = 0`). This module implements exactly that normal form, so a certificate passes here if
and only if `ring1` would accept the same identity (up to `ring`'s treatment of function
applications, which are atoms in both).
"""

from fractions import Fraction


def _merge(m1, m2):
    d = dict(m1)
    for k, e in m2:
        d[k] = d.get(k, 0) + e
        if d[k] == 0:
            del d[k]
    return tuple(sorted(d.items()))


def _inv_name(name):
    # `ring` treats the inverse of an atom as a new atom; we do not assume it simplifies
    # `(a⁻¹)⁻¹` back to `a`, so nested inverses stay distinct atoms (the stricter choice).
    return "1/" + name


class P:
    """A polynomial: a dict from monomials (sorted tuples of (atom, exponent)) to Fractions."""

    __slots__ = ("t",)

    def __init__(self, terms=None):
        self.t = {}
        if terms:
            for k, v in terms.items():
                if v != 0:
                    self.t[k] = Fraction(v)

    @staticmethod
    def const(x):
        return P({(): Fraction(x)})

    @staticmethod
    def var(name):
        return P({((name, 1),): Fraction(1)})

    def __add__(self, other):
        other = lift(other)
        r = dict(self.t)
        for k, v in other.t.items():
            r[k] = r.get(k, 0) + v
        return P(r)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.t.items()})

    def __sub__(self, other):
        return self + (-lift(other))

    def __rsub__(self, other):
        return lift(other) - self

    def __mul__(self, other):
        other = lift(other)
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in other.t.items():
                k = _merge(k1, k2)
                r[k] = r.get(k, 0) + v1 * v2
        return P(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        r = P.const(1)
        for _ in range(n):
            r = r * self
        return r

    def inv(self):
        if not self.t:
            return P()  # 0⁻¹ = 0
        if len(self.t) == 1:
            (mono, c), = self.t.items()
            r = P.const(Fraction(1) / c)
            for name, e in mono:
                if e > 0:
                    r = r * P.var(_inv_name(name)) ** e
                else:
                    r = r * P.var(name) ** (-e)
            return r
        return P.var("INV[" + self.key() + "]")

    def __truediv__(self, other):
        return self * lift(other).inv()

    def __rtruediv__(self, other):
        return lift(other) * self.inv()

    def key(self):
        items = sorted(self.t.items(), key=lambda kv: repr(kv[0]))
        return ";".join(f"{v}*{k}" for k, v in items)

    def is_zero(self):
        return not self.t

    def __repr__(self):
        if not self.t:
            return "0"
        return " + ".join(f"{v}*{'*'.join(f'{n}^{e}' for n, e in k) or '1'}" for k, v in self.t.items())


def lift(x):
    return x if isinstance(x, P) else P.const(x)


def V(names):
    """Create several variables at once: V('a b c') -> (P, P, P)."""
    return tuple(P.var(n) for n in names.split())


class Eq:
    """An equation lhs = rhs, used as a hypothesis or goal."""

    def __init__(self, lhs, rhs):
        self.lhs = lift(lhs)
        self.rhs = lift(rhs)

    def diff(self):
        return self.lhs - self.rhs


def combo(*terms):
    """Σ c_i (lhs_i − rhs_i) for pairs (c_i, Eq_i)."""
    r = P()
    for c, e in terms:
        r = r + lift(c) * e.diff()
    return r


FAILURES = []
COUNT = [0]


def check(name, goal, *terms):
    """Check a linear_combination certificate: goal.lhs − goal.rhs − Σ c_i (lhs_i − rhs_i) = 0."""
    COUNT[0] += 1
    r = goal.diff() - combo(*terms)
    if not r.is_zero():
        FAILURES.append(name)
        print(f"FAIL  {name}\n      residual: {r}")
    else:
        print(f"ok    {name}")


def check_zero(name, expr):
    """Check that an expression normalizes to zero (a `ring` identity)."""
    COUNT[0] += 1
    if not lift(expr).is_zero():
        FAILURES.append(name)
        print(f"FAIL  {name}\n      residual: {expr}")
    else:
        print(f"ok    {name}")


def reduce_inverse_pairs(G, names):
    """Write G = Σ_x c_x (x·x⁻¹ − 1) + R, where R has no monomial containing both x and x⁻¹.

    Returns (dict name -> c_x, R). If R = 0, the c_x give a `linear_combination` certificate
    built from `mul_inv_cancel₀ : x * x⁻¹ = 1`."""
    cs = {n: P() for n in names}
    R = G
    changed = True
    while changed:
        changed = False
        for n in names:
            ni = "1/" + n
            newR = P()
            for mono, coef in R.t.items():
                d = dict(mono)
                a, b = d.get(n, 0), d.get(ni, 0)
                k = min(a, b)
                if k == 0:
                    newR = newR + P({mono: coef})
                    continue
                changed = True
                d[n] = a - k
                d[ni] = b - k
                rest = P({tuple(sorted((kk, e) for kk, e in d.items() if e != 0)): coef})
                xxi = P.var(n) * P.var(ni)
                Sk = P()
                for j in range(k):
                    Sk = Sk + xxi ** j
                cs[n] = cs[n] + rest * Sk
                newR = newR + rest
            R = newR
    return cs, R


def to_lean(p, rename=None):
    """Print a polynomial as a Lean expression (inverse atoms as x⁻¹)."""
    rename = rename or {}
    if not p.t:
        return "0"
    parts = []
    for mono, coef in sorted(p.t.items(), key=lambda kv: repr(kv[0])):
        fac = []
        for name, e in mono:
            base = rename.get(name, name)
            if name.startswith("1/"):
                base = "(" + rename.get(name[2:], name[2:]) + ")⁻¹"
            fac.append(base if e == 1 else f"{base} ^ {e}")
        c = coef
        cstr = ""
        if c.denominator == 1:
            cstr = str(abs(c.numerator))
        else:
            cstr = f"({abs(c.numerator)} / {c.denominator})"
        body = " * ".join(([cstr] if (cstr != "1" or not fac) else []) + fac)
        parts.append(("- " if c < 0 else "+ ") + body)
    s = " ".join(parts)
    return s[2:] if s.startswith("+ ") else "-" + s[1:]


def drift_certificate(names_map, hyp_names):
    """The `linear_combination` certificate for the curvature form of the drift (`driftZ_geometric` and
    `driftΛ_geometric`), with the variable names of `names_map` and the nonzero hypotheses
    `hyp_names` = {"rho": "hρ'", "D": "hD'", "r": "hr'"}."""
    rho, D, r, dot, k, c1, c2, d1, d2 = V("rho D r dot kap c1 c2 d1 d2")
    lhs = (rho * D * r * k + ((d1 * (rho * (2 * D * r ** 2)) + rho * D * c1) / 2 * r ** 2
                              + (d2 * (rho * (2 * D * r ** 2)) + rho * D * c2) / 2 * dot) / (2 * r * (rho * D * r)))
    c_own, c_x = 2 * D * r ** 2, 2 * D * dot
    rhs = (P.const(1) / 4 * c1 + P.const(1) / 4 * (c_own / D) * d1 + P.const(1) / 4 * (c_x / c_own) * c2
           + P.const(1) / 4 * (c_x / D) * d2 + rho * k * (D * r))
    cs, R = reduce_inverse_pairs(lhs - rhs, ["rho", "D", "r"])
    lean = " +\n      ".join(f"({to_lean(cs[n], names_map)}) * mul_inv_cancel₀ {hyp_names[n]}"
                             for n in ("rho", "D", "r"))
    return R, lean
