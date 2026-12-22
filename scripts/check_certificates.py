"""Check the algebraic certificates of the Lean proofs with exact arithmetic.

Each `linear_combination e₁ * h₁ + … ` step in the Lean proofs asserts that
`goal.lhs − goal.rhs − Σ eᵢ (hᵢ.lhs − hᵢ.rhs)` is zero after `ring` normalization. This
script rebuilds these steps (all but a few one-line ones) and the `ring` identities behind the
chain-rule lemmas with the polynomial arithmetic of `poly.py`, which follows `ring`'s normal
form, and checks that the result is exactly zero. It also re-evaluates the numerical
counterexamples with exact fractions, all but `Bray2005.eq5_cross_term_nonzero`.

Run with `python3 scripts/check_certificates.py`. It needs only the Python standard library.
"""

import sys
from fractions import Fraction as Fr
from pathlib import Path

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")  # the report prints Greek letters

sys.path.insert(0, str(Path(__file__).resolve().parent))
from poly import P, V, Eq, check, check_zero, FAILURES, COUNT, lift  # noqa: E402


# --------------------------------------------------------------------------------------
# The pointwise framework of PDRM/Basic.lean
# --------------------------------------------------------------------------------------

class PJet:
    fields = ("v", "t", "x1", "x2", "x3", "xx1", "xx2", "xx3")

    def __init__(self, **kw):
        for f in self.fields:
            setattr(self, f, lift(kw.get(f, 0)))

    @staticmethod
    def sym(name):
        return PJet(**{f: P.var(f"{name}.{f}") for f in PJet.fields})


class MJet:
    fields = ("v", "Z", "L", "ZZ", "ZL", "LL")  # L stands for Λ

    def __init__(self, **kw):
        for f in self.fields:
            setattr(self, f, lift(kw.get(f, 0)))

    @staticmethod
    def sym(name):
        return MJet(**{f: P.var(f"{name}.{f}") for f in MJet.fields})


def dot(a, b):
    return a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3


def comp(F, Z, L):
    return PJet(
        v=F.v,
        t=F.Z * Z.t + F.L * L.t,
        x1=F.Z * Z.x1 + F.L * L.x1,
        x2=F.Z * Z.x2 + F.L * L.x2,
        x3=F.Z * Z.x3 + F.L * L.x3,
        xx1=F.ZZ * Z.x1 ** 2 + 2 * F.ZL * Z.x1 * L.x1 + F.LL * L.x1 ** 2 + F.Z * Z.xx1 + F.L * L.xx1,
        xx2=F.ZZ * Z.x2 ** 2 + 2 * F.ZL * Z.x2 * L.x2 + F.LL * L.x2 ** 2 + F.Z * Z.xx2 + F.L * L.xx2,
        xx3=F.ZZ * Z.x3 ** 2 + 2 * F.ZL * Z.x3 * L.x3 + F.LL * L.x3 ** 2 + F.Z * Z.xx3 + F.L * L.xx3,
    )


class Flow:
    def __init__(self, name="f"):
        self.rho = P.var(f"{name}.rho")
        self.D = P.var(f"{name}.D")
        self.u = [P.var(f"{name}.u{i}") for i in (1, 2, 3)]
        self.rD = [P.var(f"{name}.rD{i}") for i in (1, 2, 3)]

    def adv(self, p):
        return self.rho * p.t + self.rho * (self.u[0] * p.x1 + self.u[1] * p.x2 + self.u[2] * p.x3)

    def diff(self, p):
        return (self.rD[0] * p.x1 + self.rD[1] * p.x2 + self.rD[2] * p.x3
                + self.rho * self.D * (p.xx1 + p.xx2 + p.xx3))

    def diffWith(self, g, psi):
        return ((self.rD[0] * g.v + self.rho * self.D * g.x1) * psi.x1
                + (self.rD[1] * g.v + self.rho * self.D * g.x2) * psi.x2
                + (self.rD[2] * g.v + self.rho * self.D * g.x3) * psi.x3
                + self.rho * self.D * g.v * (psi.xx1 + psi.xx2 + psi.xx3))

    def chi(self, a, b):
        return 2 * self.D * dot(a, b)

    def mix(self, Z, L):
        return Mix(self.rho, self.chi(Z, Z), self.chi(Z, L), self.chi(L, L))


class Mix:
    def __init__(self, rho, cZZ, cZL, cLL):
        self.rho, self.cZZ, self.cZL, self.cLL = lift(rho), lift(cZZ), lift(cZL), lift(cLL)

    @staticmethod
    def sym(name="m"):
        return Mix(*(P.var(f"{name}.{s}") for s in ("rho", "cZZ", "cZL", "cLL")))

    def L(self, a):
        return self.rho * self.cZZ / 2 * a.ZZ + self.rho * self.cZL * a.ZL + self.rho * self.cLL / 2 * a.LL

    def B(self, a, b):
        return (self.rho * self.cZZ / 2 * (a.Z * b.Z) + self.rho * self.cZL / 2 * (a.Z * b.L + a.L * b.Z)
                + self.rho * self.cLL / 2 * (a.L * b.L))


def inv(x):
    return lift(x).inv()


f = Flow()
Z, L = PJet.sym("Z"), PJet.sym("L")
F, Y, T, CP, W = MJet.sym("F"), MJet.sym("Y"), MJet.sym("T"), MJet.sym("CP"), MJet.sym("W")
mx = f.mix(Z, L)

print("== Basic ==")
check_zero("adv_comp", f.adv(comp(F, Z, L)) - (F.Z * f.adv(Z) + F.L * f.adv(L)))
check_zero("diff_comp", f.diff(comp(F, Z, L)) - (F.Z * f.diff(Z) + F.L * f.diff(L) + mx.L(F)))
check_zero("dot_comp", f.rho * f.D * dot(comp(Y, Z, L), comp(T, Z, L)) - mx.B(Y, T))
g, psi = MJet.sym("g"), MJet.sym("psi")
check_zero("diffWith_comp",
           f.diffWith(comp(g, Z, L), comp(psi, Z, L))
           - (g.v * (psi.Z * f.diff(Z) + psi.L * f.diff(L) + mx.L(psi)) + mx.B(g, psi)))
check_zero("chi_sq_le key",
           f.chi(Z, Z) * f.chi(L, L) - f.chi(Z, L) ** 2
           - 4 * f.D ** 2 * ((Z.x1 * L.x2 - Z.x2 * L.x1) ** 2 + (Z.x1 * L.x3 - Z.x3 * L.x1) ** 2
                             + (Z.x2 * L.x3 - Z.x3 * L.x2) ** 2))
p_, q_ = V("p q")
check_zero("mix_quadratic_nonneg key",
           f.chi(Z, Z) * p_ ** 2 + 2 * f.chi(Z, L) * p_ * q_ + f.chi(L, L) * q_ ** 2
           - 2 * f.D * ((p_ * Z.x1 + q_ * L.x1) ** 2 + (p_ * Z.x2 + q_ * L.x2) ** 2
                        + (p_ * Z.x3 + q_ * L.x3) ** 2))

# Atoms for the transport terms of Z and Λ.
aZ, aL, dZ, dL = f.adv(Z), f.adv(L), f.diff(Z), f.diff(L)

print("== Mueller 2020, Section 2 (Equilibrium.lean) ==")
mdot, mdotL, mdotR, hm, cp = V("mdot mdotL mdotR hm cp")
hY = Eq(f.adv(comp(F, Z, L)), f.diff(comp(F, Z, L)) + mdot)
hZ = Eq(aZ, dZ)
h1 = Eq(f.adv(comp(F, Z, L)), F.Z * aZ + F.L * aL)
h2 = Eq(f.diff(comp(F, Z, L)), F.Z * dZ + F.L * dL + mx.L(F))
check("eq6", Eq(F.L * (aL - dL), mx.L(F) + mdot), (1, hY), (-1, h1), (1, h2), (-F.Z, hZ))

Hs, Hs2 = V("SUM_k_cpk_rhoD_dot SUM_k_cpk_B")  # the two sums, atoms
hT = Eq(f.adv(comp(T, Z, L)), f.diff(comp(T, Z, L)) - hm / cp
        + f.rho * f.D / cp * dot(comp(T, Z, L), comp(CP, Z, L)) + Hs)
hs = Eq(Hs, Hs2)
t1 = Eq(f.adv(comp(T, Z, L)), T.Z * aZ + T.L * aL)
t2 = Eq(f.diff(comp(T, Z, L)), T.Z * dZ + T.L * dL + mx.L(T))
t3 = Eq(f.rho * f.D * dot(comp(T, Z, L), comp(CP, Z, L)), mx.B(T, CP))
check("eq7", Eq(T.L * (aL - dL), mx.L(T) - hm / cp + 1 / cp * mx.B(T, CP) + Hs2),
      (1, hT), (-1, t1), (1, t2), (-T.Z, hZ), (1 / cp, t3), (1, hs))

# eq12_iff: after rw [hsrc, eq_div_iff], the right side is (aL − dL) * fR.Λ = L + mdotR.
fR = MJet.sym("fR")
r1 = Eq(f.adv(comp(fR, Z, L)), fR.Z * aZ + fR.L * aL)
r2 = Eq(f.diff(comp(fR, Z, L)), fR.Z * dZ + fR.L * dL + mx.L(fR))
hYR = Eq(f.adv(comp(fR, Z, L)), f.diff(comp(fR, Z, L)) + mdotR)
hLR = Eq((aL - dL) * fR.L, mx.L(fR) + mdotR)
check("eq12_iff (->)", hLR, (1, hYR), (-1, r1), (1, r2), (-fR.Z, hZ))
check("eq12_iff (<-)", hYR, (1, hLR), (1, r1), (-1, r2), (fR.Z, hZ))

h6 = Eq(Y.L * (aL - dL), mx.L(Y) + mdot)
hL = Eq(aL - dL, mdotL)
check("eq13", Eq(Y.L * mdotL, mx.L(Y) + mdot), (1, h6), (-Y.L, hL))
h7 = Eq(T.L * (aL - dL), mx.L(T) - hm / cp + 1 / cp * mx.B(T, CP) + Hs2)
check("eq14", Eq(T.L * mdotL, mx.L(T) - hm / cp + 1 / cp * mx.B(T, CP) + Hs2), (1, h7), (-T.L, hL))

m = Mix.sym()
lam, yeq, yeq1, yeq2, yu, yu1, yu2 = V("lam yeq yeq1 yeq2 yu yu1 yu2")


def linRef(lam, yeq, yeq1, yeq2, yu, yu1, yu2):
    return MJet(v=lam * (yeq - yu) + yu, Z=lam * (yeq1 - yu1) + yu1, L=yeq - yu,
                ZZ=lam * (yeq2 - yu2) + yu2, ZL=yeq1 - yu1, LL=0)


lr = linRef(lam, yeq, yeq1, yeq2, yu, yu1, yu2)
hsrc = Eq(lr.L * mdotL, m.L(lr) + mdotR)
g16 = Eq((yeq - yu) * mdotL, m.rho * m.cZZ / 2 * (lam * yeq2 + (1 - lam) * yu2) + m.rho * m.cZL * (yeq1 - yu1) + mdotR)
check("eq16_general", g16, (1, hsrc))
lr0 = linRef(lam, yeq, yeq1, yeq2, yu, yu1, 0)
g16_0 = Eq((yeq - yu) * mdotL, m.rho * m.cZZ / 2 * (lam * yeq2 + (1 - lam) * 0) + m.rho * m.cZL * (yeq1 - yu1) + mdotR)
p16 = Eq((yeq - yu) * mdotL, m.rho * m.cZZ / 2 * (yeq2 * lam) + m.rho * m.cZL * (yeq1 - yu1) + mdotR)
check("eq16_printed", p16, (1, g16_0))
x16 = Eq(m.rho * m.cZZ / 2 * ((1 - lam) * yu2), 0)
check("eq16_printed_iff (->)", x16, (1, p16), (-1, g16))
check("eq16_printed_iff (<-)", p16, (1, g16), (1, x16))
# counterexample values: m = (1,2,0,0), lam=0, yeq=1, yeq'=0, yeq''=0, yu=0, yu'=0, yu''=1, mR=0, mΛ=1
mc = Mix(1, 2, 0, 0)
lrc = linRef(lift(0), lift(1), lift(0), lift(0), lift(0), lift(0), lift(1))
check_zero("eq16 counterexample: reference holds", lrc.L * 1 - (mc.L(lrc) + 0))
assert not ((1 - 0) * 1 - (mc.rho * mc.cZZ / 2 * (0 * 0) + mc.rho * mc.cZL * (0 - 0) + 0)).is_zero()
print("ok    eq16 counterexample: printed fails")

c_, YL, YLL, fL, fLL = V("c YL YLL fL fLL")
hY23 = Eq(YL * mdotL, c_ * YLL + mdot)
hR23 = Eq(fL * mdotL, c_ * fLL + mdotR)
check("eq23_exact", Eq(c_ * (YL * fLL - YLL * fL), fL * mdot - YL * mdotR), (fL, hY23), (-YL, hR23))
hY23b = Eq(YL * mdotL, c_ * YLL)
hR23b = Eq(fL * mdotL, c_ * fLL)
e1 = Eq(c_ * (YL * fLL - YLL * fL), 0)
check("eq23_rearranged h1", e1, (fL, hY23b), (-YL, hR23b))
e2 = Eq(YL * fLL - YLL * fL, 0)
hinv_f = Eq(fL * inv(fL), 1)
check("eq23_rearranged", Eq(YL * (inv(fL) * fLL), YLL), (inv(fL), e2), (YLL, hinv_f))
hex23 = Eq(c_ * (YL * fLL - YLL * fL), fL * mdot - YL * mdotR)
hinv_c = Eq(c_ * inv(c_), 1)
check("eq23_limit hres", Eq(YL * (inv(fL) * fLL) - YLL, (fL * mdot - YL * mdotR) * inv(fL) * inv(c_)),
      (YLL, hinv_f), (-(YL * fLL * inv(fL) - YLL * fL * inv(fL)), hinv_c), (inv(fL) * inv(c_), hex23))

# eq24 with all dissipation rates zero
m0 = Mix(m.rho, 0, 0, 0)
check("eq24", Eq(Y.L * mdotR, fR.L * mdot),
      (fR.L, Eq(Y.L * mdotL, m0.L(Y) + mdot)), (-Y.L, Eq(fR.L * mdotL, m0.L(fR) + mdotR)))
rho_, = V("rho")
check_zero("eq25 (after rw)", YL * (mdotL / rho_) - YL * mdotL / rho_)

b_, bZ, bL = V("b bZ bL")
check_zero("eq27_28 (a)", f.chi(PJet(x1=b_ * Z.x1, x2=b_ * Z.x2, x3=b_ * Z.x3), PJet(x1=b_ * Z.x1, x2=b_ * Z.x2, x3=b_ * Z.x3)) - b_ ** 2 * f.chi(Z, Z))
check_zero("eq27_28 (b)", f.chi(Z, PJet(x1=b_ * Z.x1, x2=b_ * Z.x2, x3=b_ * Z.x3)) - b_ * f.chi(Z, Z))
bb = P.var("bb")
check("aligned_chiΛΛ_zero_iff hbb", Eq(bb * bb, 0), (1, Eq(bb ** 2, 0)))


def dZf(a, b):
    return a.Z + b * a.L


def dZ2f(a, b, bZ, bL):
    return a.ZZ + 2 * b * a.ZL + b ** 2 * a.LL + (bZ + b * bL) * a.L


a_ = MJet.sym("a")
gjet = MJet(v=dZf(a_, b_), Z=a_.ZZ + bZ * a_.L + b_ * a_.ZL, L=a_.ZL + bL * a_.L + b_ * a_.LL)
check_zero("dZ2_eq", dZf(gjet, b_) - dZ2f(a_, b_, bZ, bL))
ma = Mix(m.rho, m.cZZ, b_ * m.cZZ, b_ ** 2 * m.cZZ)
check("eq30", Eq(Y.L * (mdotL + m.rho * m.cZZ / 2 * (bZ + b_ * bL)), m.rho * m.cZZ / 2 * dZ2f(Y, b_, bZ, bL) + mdot),
      (1, Eq(Y.L * mdotL, ma.L(Y) + mdot)))
c2 = MJet.sym("c2")
check_zero("bilin_aligned", ma.B(a_, c2) - m.rho * m.cZZ / 2 * (dZf(a_, b_) * dZf(c2, b_)))
D2T, DT, DCP, S1, S2 = V("dZ2T dZT dZCP SUM1 SUM2")  # dZ2/dZ atoms as in the Lean goal
check_zero("eq31 hL (ring)", ma.L(T) - (m.rho * m.cZZ / 2 * dZ2f(T, b_, bZ, bL) - m.rho * m.cZZ / 2 * (bZ + b_ * bL) * T.L))
h31 = Eq(T.L * mdotL, ma.L(T) - hm / cp + 1 / cp * ma.B(T, CP) + S1)
hL31 = Eq(ma.L(T), m.rho * m.cZZ / 2 * D2T - m.rho * m.cZZ / 2 * (bZ + b_ * bL) * T.L)
hB31 = Eq(ma.B(T, CP), m.rho * m.cZZ / 2 * (DT * DCP))
hs31 = Eq(S1, S2)
check("eq31", Eq(T.L * (mdotL + m.rho * m.cZZ / 2 * (bZ + b_ * bL)),
                 m.rho * m.cZZ / 2 * D2T - hm / cp + 1 / cp * (m.rho * m.cZZ / 2 * (DT * DCP)) + S2),
      (1, h31), (1, hL31), (1 / cp, hB31), (1, hs31))

print("== Mueller 2020, Section 3 (Conditional.lean) ==")
K, Kc, Kl, Yc_, Q = (MJet.sym(n) for n in ("K", "Kc", "Kl", "Ys", "Q"))  # SJet fields reuse MJet
zeta, eta, a0, b0, c0, A, B, C = V("zeta eta a0 b0 c0 A B C")
# SJet: v z l zz zl ll -> MJet: v Z L ZZ ZL LL
check_zero("eq46_linear", 2 * (b0 * K.v + c0 * Kc.v) - (b0 * K.v + (a0 + b0 * zeta + c0 * eta) * K.Z)
           - (c0 * Kc.v + (a0 + b0 * zeta + c0 * eta) * Kc.L)
           - (b0 * K.v + c0 * Kc.v - (a0 + b0 * zeta + c0 * eta) * (K.Z + Kc.L)))


def h49(a, b, c):
    return Eq(A * (a + b * zeta + c * eta) + B * b + C * c,
              b * K.v + c * Kc.v - (a + b * zeta + c * eta) * (K.Z + Kc.L))


check("eq49 A", Eq(A, -(K.Z + Kc.L)), (1, h49(1, 0, 0)))
check("eq49 B", Eq(B, K.v), (1, h49(-zeta, 1, 0)))
check("eq49 C", Eq(C, Kc.v), (1, h49(-eta, 0, 1)))
Fs = MJet.sym("Fs")
check_zero("eq49_exact_for_manifold", 2 * (Fs.Z * K.v + Fs.L * Kc.v) - (Fs.Z * K.v + Fs.v * K.Z) - (Fs.L * Kc.v + Fs.v * Kc.L)
           - (-(K.Z + Kc.L) * Fs.v + K.v * Fs.Z + Kc.v * Fs.L))


def dJz(Y, K, Kc):
    return -(K.ZZ + Kc.ZL) * Y.v - (K.Z + Kc.L) * Y.Z + K.Z * Y.Z + K.v * Y.ZZ + Kc.Z * Y.L + Kc.v * Y.ZL


def dJe(Y, Kc, Kl):
    return -(Kc.ZL + Kl.LL) * Y.v - (Kc.Z + Kl.L) * Y.L + Kc.L * Y.Z + Kc.v * Y.ZL + Kl.L * Y.L + Kl.v * Y.LL


check_zero("eq51_mixing", dJz(Yc_, K, Kc) + dJe(Yc_, Kc, Kl) + Yc_.v * (K.ZZ + 2 * Kc.ZL + Kl.LL)
           - (K.v * Yc_.ZZ + 2 * Kc.v * Yc_.ZL + Kl.v * Yc_.LL))
rP, cZZ_, cZL_, cLL_ = V("rP cZZ cZL cLL")
check_zero("eq51_mixing_chi (after rw)", rP * cZZ_ / 2 * Yc_.ZZ + 2 * (rP * cZL_ / 2) * Yc_.ZL + rP * cLL_ / 2 * Yc_.LL
           - rP * (cZZ_ / 2 * Yc_.ZZ + cZL_ * Yc_.ZL + cLL_ / 2 * Yc_.LL))
check_zero("eq52_sources", -(Yc_.L * Q.v + Yc_.v * Q.L) + Yc_.v * Q.L + Yc_.L * Q.v)
mk, mL = V("mk mL")
check("eq55", Eq(Yc_.L * (rho_ * mL), rho_ * cZZ_ / 2 * Yc_.ZZ + rho_ * cZL_ * Yc_.ZL + rho_ * cLL_ / 2 * Yc_.LL + rho_ * mk),
      (rho_, Eq(0, mk - Yc_.L * mL + cZZ_ / 2 * Yc_.ZZ + cZL_ * Yc_.ZL + cLL_ / 2 * Yc_.LL)))
(y, yz, yl, yx, yzx, ylx, a1, ax, az, azx, c1, cx, cl, clx, Rx) = V(
    "y yz yl yx yzx ylx a1 ax az azx c1 cx cl clx Rx")
check_zero("eq52_molecular_combine",
           -((yzx * a1 + yz * ax) + (ylx * c1 + yl * cx) + Rx) + (yzx * a1 + yz * ax + yx * az + y * azx) - y * azx
           + (ylx * c1 + yl * cx + yx * cl + y * clx) - y * clx - (-Rx + yx * (az + cl)))
ff, fz, fl = V("ff fz fl")
check_zero("reference_molecular_cancel", -(fz * ax + fl * cx) + (fz * ax + ff * azx) - ff * azx + (fl * cx + ff * clx) - ff * clx)
assert Fr(1) == 0 + 0 * 0 + Fr(1, 1) + 0
print("ok    eq54_reference_term_nonzero (D* = 1)")

print("== Weak form (WeakForm.lean) ==")
# Abstract ring: model fields as atoms. d_j, dt, G are opaque maps; we check the final
# linear_combination steps with the relevant applications as atoms.
G0 = P.var("G0")
check("G_zero", Eq(G0, 0), (-1, Eq(G0, G0 + G0)))
evp, Fj, dFj, dZj, dLj, evz, evh = V("evp Fj dFj dZj dLj evz evh")
GX, GdF, dGpF = V("G[X] G[ev*dF] dj(G[ev*F])")
# h1 (ring after rw): d(ev*F) = (evz dZ + evh dL) F + ev dF
check_zero("cond_div_weak h1", (evz * dZj + evh * dLj) * Fj + evp * dFj
           - ((evz * (Fj * dZj) + evh * (Fj * dLj)) + evp * dFj))
check("cond_div_weak", Eq(GdF, dGpF - GX), (-1, Eq(dGpF, GX + GdF)))
d0, d1, d2, g0, g1, g2 = V("d0G d1G d2G GX0 GX1 GX2")
check_zero("cond_div_weak_sum (ring after rw)", (d0 - g0) + (d1 - g1) + (d2 - g2) - (d0 + d1 + d2 - (g0 + g1 + g2)))
rq, ru0, ru1, ru2, dtrq, d0r, d1r, d2r, dtZ, dtL = V("rq ru0 ru1 ru2 dt_rq d0_ru0 d1_ru1 d2_ru2 dtZ dtL")
Zs = V("dZ0 dZ1 dZ2")
Ls = V("dL0 dL1 dL2")
us = V("u0 u1 u2")
rho_w, Qw, MZ, ML, mLw = V("rho_w Q_w MZ ML mLw")
lhs_pt = ((evz * dtZ + evh * dtL) * (rho_w * Qw) + evp * dtrq
          + sum(((evz * Zs[j] + evh * Ls[j]) * (rho_w * us[j] * Qw) + evp * [d0r, d1r, d2r][j]) for j in range(3)))
rhs_pt = (evp * (dtrq + d0r + d1r + d2r)
          + Qw * (evz * (rho_w * dtZ + rho_w * (us[0] * Zs[0] + us[1] * Zs[1] + us[2] * Zs[2]))
                  + evh * (rho_w * dtL + rho_w * (us[0] * Ls[0] + us[1] * Ls[1] + us[2] * Ls[2]))))
check_zero("cond_transport_weak hpt (ring after rw)", lhs_pt - rhs_pt)
DT, D0, D1, D2, GE, GQ = V("dtG d0G d1G d2G GE GQ")
check("cond_transport_weak", Eq(GE, DT + D0 + D1 + D2 - GQ), (-1, Eq(DT + D0 + D1 + D2, GE + GQ)))
check("pdf_weak", Eq(DT + D0 + D1 + D2, GQ), (-1, Eq(0, DT + D0 + D1 + D2 - GQ)))
# variable_kernel_not_commuting: the two-point filter G f (x) = (f (x + x) + f (x - x))/2 applied to x^2
xq = P.var("x")
check_zero("variable_kernel_not_commuting h1 (ring)", ((xq + xq) ** 2 + (xq - xq) ** 2) / 2 - 2 * xq ** 2)
# d(G f)/dx at 1 is d(2x^2)/dx = 4x = 4; G(df/dx) at 1 is (2(1 + 1) + 2(1 - 1))/2 = 2
assert Fr(4 * 1) != Fr(2 * (1 + 1) + 2 * (1 - 1), 2)
print("ok    variable_kernel_not_commuting counterexample: 4 != 2")

print("== Mueller 2020, Section 4 (DifferentialDiffusion.lean) ==")
rho, D, Le, Yk, Wv, gY, gW, Vc = V("rho D Le Yk Wv gY gW Vc")
check_zero("eq57_split", -(-(rho * D / Le) * (gY + Yk / Wv * gW) + rho * Yk * Vc)
           - (rho * D * gY + (rho * D * (1 / Le - 1) * gY + rho * Yk * (D / Le * (1 / Wv) * gW - Vc))))
S, gk = V("S gk")
check_zero("eq57_sum_zero e", rho * D * (1 / Le - 1) * gk + rho * Yk * (D / Le * (1 / Wv) * gW - D * S)
           - (rho * D * (1 / Le * (gk + Yk / Wv * gW)) - rho * D * gk - rho * D * S * Yk))
check_zero("eq57_sum_zero final", rho * D * S - rho * D * 0 - rho * D * S * 1)
# counterexample: Σ_k 1 * (1/Le_k − 1) * g_k with Le = (1/2, 1), g = (1, −1)
val = sum(Fr(1) * (1 / Le_ - 1) * g_ for Le_, g_ in ((Fr(1, 2), 1), (Fr(1), -1)))
assert val == 1
print("ok    eq57_no_correction_counterexample (= 1)")

# drift identities (driftZ_geometric, driftΛ_geometric): spot-check at random rational points
# with true inverses, then check the linear_combination certificate below.
import random
random.seed(1)
for trial in range(200):
    rr = Fr(random.randint(1, 50), random.randint(1, 50))
    Dd = Fr(random.randint(1, 50), random.randint(1, 50))
    rh = Fr(random.randint(1, 50), random.randint(1, 50))
    dt_, kap, rcz, rcl, rdz, rdl = (Fr(random.randint(-50, 50), random.randint(1, 50)) for _ in range(6))
    MZv = (rh * Dd * rr * kap + ((rdz * (rh * (2 * Dd * rr ** 2)) + rh * Dd * rcz) / 2 * rr ** 2
                                  + (rdl * (rh * (2 * Dd * rr ** 2)) + rh * Dd * rcl) / 2 * dt_) / (2 * rr * (rh * Dd * rr)))
    cZZv, cZLv = 2 * Dd * rr ** 2, 2 * Dd * dt_
    drift = (Fr(1, 4) * rcz + Fr(1, 4) * (cZZv / Dd) * rdz + Fr(1, 4) * (cZLv / cZZv) * rcl
             + Fr(1, 4) * (cZLv / Dd) * rdl + rh * kap * (Dd * rr))  # sqrt(D * 2 D r^2 / 2) = D r
    assert MZv == drift, trial
print("ok    driftZ_geometric / driftΛ_geometric (200 exact random points)")
from poly import drift_certificate  # noqa: E402
_dd = (Path(__file__).resolve().parent.parent / "PDRM" / "Mueller2020" / "DifferentialDiffusion.lean").read_text(encoding="utf-8")
for _nm, _mp in (("driftZ_geometric", {"rho": "ρ", "D": "D", "r": "r", "dot": "dot", "kap": "κZ", "c1": "ρχZZ_Z",
                                       "c2": "ρχZZ_Λ", "d1": "ρD_Z", "d2": "ρD_Λ"}),
                 ("driftΛ_geometric", {"rho": "ρ", "D": "D", "r": "r", "dot": "dot", "kap": "κΛ", "c1": "ρχΛΛ_Λ",
                                       "c2": "ρχΛΛ_Z", "d1": "ρD_Λ", "d2": "ρD_Z"})):
    _R, _lean = drift_certificate(_mp, {"rho": "hρ'", "D": "hD'", "r": "hr'"})
    COUNT[0] += 1
    if _R.is_zero() and " ".join(_lean.split()) in " ".join(_dd.split()):
        print(f"ok    {_nm} certificate (exact, and present in the Lean file)")
    else:
        FAILURES.append(_nm)
        print(f"FAIL  {_nm} certificate")

# eq60: the big one. Sums enter as atoms S2, S3 (their termwise identities are checked below).
Lej, eps, g1j = MJet.sym("Le"), MJet.sym("eps"), MJet.sym("g1")
rho6, cZZ6, cZL6, cLL6 = V("rho6 cZZ6 cZL6 cLL6")
m6 = Mix(rho6, cZZ6, cZL6, cLL6)
S2, S3, SW2, SW3 = V("SUM_diffWith_g2 SUM_diffWith_g3 SUM_rhs2 SUM_rhs3")
bZ6, bL6, mdot6, mdotL6 = V("bZ6 bL6 mdot6 mdotL6")
YY, WW = comp(Y, Z, L), comp(W, Z, L)
diffY, advY = f.diff(YY), f.adv(YY)
# Lean statement: hY uses diffWith(ε∘, Y∘) and diffWith(g1∘, W∘) as atoms; after the rewrites
# they are replaced by their manifold forms (hε, hg1') with mix = m6 and drift = bZ6, bL6.
E_eps, E_g1 = V("DW_eps DW_g1")
hY6 = Eq(advY, diffY + E_eps + E_g1 - S2 - S3 + mdot6)
hadv = Eq(advY, Y.Z * aZ + Y.L * aL)
hdiff = Eq(diffY, Y.Z * dZ + Y.L * dL + m6.L(Y))
eps_sub = MJet(v=1 / Lej.v - 1, Z=-Lej.Z / Lej.v ** 2, L=-Lej.L / Lej.v ** 2)
hE = Eq(E_eps, eps_sub.v * (Y.Z * bZ6 + Y.L * bL6 + m6.L(Y)) + m6.B(eps_sub, Y))
g1_sub = MJet(v=Y.v / (Lej.v * W.v), Z=g1j.Z, L=g1j.L)
hG1 = Eq(E_g1, g1_sub.v * (W.Z * bZ6 + W.L * bL6 + m6.L(W)) + m6.B(g1_sub, W))
hs2 = Eq(S2, SW2)
hs3 = Eq(S3, SW3)
hZ6 = Eq(aZ, dZ)
hL6 = Eq(aL - dL, mdotL6)
rhs60 = (rho6 * cZZ6 / (2 * Lej.v) * Y.ZZ + rho6 * cZL6 / Lej.v * Y.ZL + rho6 * cLL6 / (2 * Lej.v) * Y.LL
         + mdot6
         + (1 / Lej.v - 1) * bZ6 * Y.Z
         + (1 / Lej.v - 1) * bL6 * Y.L
         - rho6 * cZZ6 / 2 * (1 / Lej.v ** 2) * Lej.Z * Y.Z
         - rho6 * cZL6 / 2 * (1 / Lej.v ** 2) * Lej.L * Y.Z
         - rho6 * cZL6 / 2 * (1 / Lej.v ** 2) * Lej.Z * Y.L
         - rho6 * cLL6 / 2 * (1 / Lej.v ** 2) * Lej.L * Y.L
         + rho6 * cZZ6 / (2 * Lej.v) * (Y.v / W.v) * W.ZZ + rho6 * cZL6 / Lej.v * (Y.v / W.v) * W.ZL
         + rho6 * cLL6 / (2 * Lej.v) * (Y.v / W.v) * W.LL
         + (Y.v / (Lej.v * W.v) * bZ6 + rho6 * cZZ6 / 2 * g1j.Z + rho6 * cZL6 / 2 * g1j.L) * W.Z
         + (Y.v / (Lej.v * W.v) * bL6 + rho6 * cZL6 / 2 * g1j.Z + rho6 * cLL6 / 2 * g1j.L) * W.L
         - SW2 - SW3)
check("eq60", Eq(Y.L * mdotL6, rhs60), (1, hY6), (-1, hadv), (1, hdiff), (1, hE), (1, hG1),
      (-1, hs2), (-1, hs3), (-Y.Z, hZ6), (-Y.L, hL6))
# termwise identities behind hs2 and hs3 (proved by `ring` inside Finset.sum_congr)
g2, Ym, Lem = MJet.sym("g2"), MJet.sym("Ym"), P.var("Lem")
g2s = MJet(v=Y.v / Lem, Z=g2.Z, L=g2.L)
term2_lhs = g2s.v * (Ym.Z * bZ6 + Ym.L * bL6 + m6.L(Ym)) + m6.B(g2s, Ym)
term2_rhs = (rho6 * cZZ6 / (2 * Lem) * Y.v * Ym.ZZ + rho6 * cZL6 / Lem * Y.v * Ym.ZL
             + rho6 * cLL6 / (2 * Lem) * Y.v * Ym.LL + Ym.Z * (Y.v / Lem) * bZ6 + Ym.L * (Y.v / Lem) * bL6
             + Ym.Z * (rho6 * cZZ6 / 2) * g2.Z + Ym.Z * (rho6 * cZL6 / 2) * g2.L
             + Ym.L * (rho6 * cZL6 / 2) * g2.Z + Ym.L * (rho6 * cLL6 / 2) * g2.L)
check_zero("eq60 hs2 termwise", term2_lhs - term2_rhs)
g3 = MJet.sym("g3")
g3s = MJet(v=Y.v * Ym.v / (W.v * Lem), Z=g3.Z, L=g3.L)
term3_lhs = g3s.v * (W.Z * bZ6 + W.L * bL6 + m6.L(W)) + m6.B(g3s, W)
term3_rhs = (rho6 * cZZ6 / (2 * Lem) * (Y.v * Ym.v / W.v) * W.ZZ + rho6 * cZL6 / Lem * (Y.v * Ym.v / W.v) * W.ZL
             + rho6 * cLL6 / (2 * Lem) * (Y.v * Ym.v / W.v) * W.LL + W.Z * (Y.v * Ym.v / (W.v * Lem)) * bZ6
             + W.L * (Y.v * Ym.v / (W.v * Lem)) * bL6 + W.Z * (rho6 * cZZ6 / 2) * g3.Z
             + W.Z * (rho6 * cZL6 / 2) * g3.L + W.L * (rho6 * cZL6 / 2) * g3.Z + W.L * (rho6 * cLL6 / 2) * g3.L)
check_zero("eq60 hs3 termwise", term3_lhs - term3_rhs)


def enthFlux(Yk_, W_, T_):
    return f.rho * f.D * (dot(Yk_, T_) + Yk_.v / W_.v * dot(W_, T_))


Ykj = MJet.sym("Ykj")
check_zero("enthFlux_comp", enthFlux(comp(Ykj, Z, L), WW, comp(T, Z, L)) - (mx.B(Ykj, T) + Ykj.v / W.v * mx.B(W, T)))
ck, ak, Lek, Ykv, Sm, Sc = V("ck ak Lek Ykv SUM_m_a_over_Le SUM_cY")
check_zero("enthalpy_flux_identity h1 termwise",
           ck / cp * (ak / Lek - Ykv * Sm) - (ck / cp * (ak / Lek) - ck * Ykv / cp * Sm))
check_zero("enthalpy_flux_identity h2 termwise", (ck / cp - 1) * (ak / Lek) - (ck / cp * (ak / Lek) - ak / Lek))
# enthalpy_flux_identity closes by rw [h1, h2, hsum, div_self hcp, one_mul]: no certificate.
Hk, H29, Hman = V("SUM_hT SUM_h29rhs SUM_man")
hT61 = Eq(f.adv(comp(T, Z, L)), f.diff(comp(T, Z, L)) - hm / cp
          + f.rho * f.D / cp * dot(comp(T, Z, L), comp(CP, Z, L)) + Hk)
check("eq61_corrected", Eq(T.L * mdotL, mx.L(T) - hm / cp + 1 / cp * mx.B(T, CP) + Hman),
      (1, hT61), (-1, t1), (1, t2), (-T.Z, hZ), (-T.L, hL), (1 / cp, t3), (1, Eq(Hk, H29)), (1, Eq(H29, Hman)))
Pp = P.var("SUM_printed")
hcor = Eq(T.L * mdotL, mx.L(T) - hm / cp + 1 / cp * mx.B(T, CP) + Hman)
hpr = Eq(T.L * mdotL, mx.L(T) - hm / cp + 1 / cp * mx.B(T, CP) + Pp)
check("eq61_printed_iff (->)", Eq(Hman, Pp), (1, hpr), (-1, hcor))
check("eq61_printed_iff (<-)", hpr, (1, hcor), (1, Eq(Hman, Pp)))
cpk, mm = P.var("cpk"), Mix.sym("mu")
Ykm = MJet.sym("Ykm")
check_zero("eq61_unity_Le e", (cpk / cp - 1) * (1 / lift(1)) * (mm.B(Ykm, T) + Ykm.v / W.v * mm.B(W, T))
           - ((cpk / cp - 1) * mm.B(Ykm, T) + mm.B(W, T) / W.v * (cpk * Ykm.v / cp - Ykm.v)))
# eq61 counterexample with exact fractions
mcx = Mix(1, 2, 0, 0)
Ys = [MJet(v=Fr(1, 2), Z=1), MJet(v=Fr(1, 2), Z=-1)]
Wc, Tc = MJet(v=1), MJet(Z=1)
cpks, Les = [1, 3], [Fr(1, 2), 1]
corr = sum((lift(cpks[k]) / 2 - 1) * (1 / lift(Les[k])) * (mcx.B(Ys[k], Tc) + Ys[k].v / Wc.v * mcx.B(Wc, Tc)) for k in range(2))
prin = sum((lift(cpks[k]) / 2 - 1) * mcx.B(Ys[k], Tc) for k in range(2))
check_zero("eq61_counterexample (difference = −1/2)", corr - prin + Fr(1, 2))
rr_, SS = V("r S")
check("temperature_diffusivity", Eq(T.L * mdotL, rr_ * mx.L(T) + (rr_ - 1) * (T.Z * dZ + T.L * dL) + SS),
      (1, Eq(f.adv(comp(T, Z, L)), rr_ * f.diff(comp(T, Z, L)) + SS)), (-1, t1), (rr_, t2), (-T.Z, hZ), (-T.L, hL))
R62 = (m.rho * m.cZZ / (2 * Le) * Y.ZZ + m.rho * m.cZL / Le * Y.ZL + m.rho * m.cLL / (2 * Le) * Y.LL
       + (1 / Le - 1) * bZ * Y.Z + (1 / Le - 1) * bL * Y.L + P.var("Tk") + mdot)
check("eq62", Eq(mdotL, 1 / Y.L * R62), (1 / Y.L, Eq(Y.L * mdotL, R62)), (-mdotL, Eq(inv(Y.L) * Y.L, 1)))

print("== Mueller 2020, Section 5 (DissipationModels.lean) ==")
Zst, Zv = V("Zst Zv")
Z1, Z2 = V("Z1 Z2")
check_zero("zmap_den_pos certificate", (1 - Zv) * Zst + Zv * (1 - Zst)
           - (Zst * (1 - Zst) + (1 - Zv) * Zst ** 2 + Zv * (1 - Zst) ** 2))
check_zero("zmap_Zst (after div_eq_one_iff_eq)", 2 * Zst * (1 - Zst) - ((1 - Zst) * Zst + Zst * (1 - Zst)))
check_zero("zmap_mem upper certificate",
           2 * ((1 - Zv) * Zst + Zv * (1 - Zst)) - 2 * Zv * (1 - Zst) - 2 * ((1 - Zv) * Zst))
Z1, Z2 = V("Z1 Z2")
den = (1 - Zv) * Zst + Zv * (1 - Zst)
check("zmap_mem e", Eq(2 * Zv * (1 - Zst) / den, 2 - 2 * ((1 - Zv) * Zst) / den), (2, Eq(den * inv(den), 1)))
d1_, d2_ = (1 - Z1) * Zst + Z1 * (1 - Zst), (1 - Z2) * Zst + Z2 * (1 - Zst)
check("zmap_strictMono e",
      Eq(2 * Z2 * (1 - Zst) / d2_ - 2 * Z1 * (1 - Zst) / d1_, 2 * (1 - Zst) * Zst * (Z2 - Z1) * inv(d1_) * inv(d2_)),
      (-(2 * (1 - Zst) * Z2 * inv(d2_)), Eq(d1_ * inv(d1_), 1)), (2 * (1 - Zst) * Z1 * inv(d1_), Eq(d2_ * inv(d2_), 1)))
check_zero("zmap_strictMono certificate",
           2 * Z2 * (1 - Zst) * ((1 - Z1) * Zst + Z1 * (1 - Zst)) - 2 * Z1 * (1 - Zst) * ((1 - Z2) * Zst + Z2 * (1 - Zst))
           - 2 * (Zst * (1 - Zst) * (Z2 - Z1)))
phi, Zs_ = V("phi Zs")
check("nguyen25 e", Eq(phi * Zs_ / (phi * Zs_ + 1 - Zs_) / Zs_, phi / (phi * Zs_ + 1 - Zs_)),
      (phi / (phi * Zs_ + 1 - Zs_), Eq(Zs_ * inv(Zs_), 1)))
dn = phi * Zs_ + 1 - Zs_
check("nguyen25 e2", Eq(phi / dn * dn, phi), (phi, Eq(dn * inv(dn), 1)))
check("nguyen25 e3", Eq(2 * dn * inv(dn), 2), (2, Eq(dn * inv(dn), 1)))
check_zero("nguyen25 e4", phi * inv(dn) - phi / dn)
assert Fr(38, 100) / Fr(1769, 10000) > 2
assert 2 * (1 - Fr(1769, 10000)) < Fr(28, 10) * (1 - 2 * Fr(1769, 10000))
assert 2 * (1 - Fr(1769, 10000)) < Fr(35, 10) * (1 - 2 * Fr(1769, 10000))
print("ok    nguyen25 numerical facts")
sa, sb, dZL_ = V("sqrt_a sqrt_b dZL")
aa, bbb = V("dZZ dLL")
check("eq65_exact h1", Eq(2 * f.D * aa * (2 * f.D * bbb), (2 * f.D * (sa * sb)) ** 2),
      (-4 * f.D ** 2 * sb ** 2, Eq(sa ** 2, aa)), (-4 * f.D ** 2 * aa, Eq(sb ** 2, bbb)))
check("eq65_exact", Eq(2 * f.D * dZL_, 2 * f.D * (sa * sb) * (dZL_ / (sa * sb))),
      (-(2 * f.D * dZL_), Eq((sa * sb) * inv(sa * sb), 1)))

print("== Novoselov 2021, Section 2.1 (Projection.lean) ==")
C = PJet.sym("C")
bN = P.var("bN")
perp = PJet(x1=C.x1 - bN * Z.x1, x2=C.x2 - bN * Z.x2, x3=C.x3 - bN * Z.x3)
hbN = Eq(bN * f.chi(Z, Z), f.chi(Z, C))
check("perp_orthogonal", Eq(f.chi(perp, Z), 0), (-1, hbN))
check("eq16", Eq(f.chi(perp, perp), f.chi(C, C) - bN ** 2 * f.chi(Z, Z)), (2 * bN, hbN))
cZC, cZZn = V("chiZC chiZZ")
check("eq16_ratio hb", Eq(cZC / cZZn * cZZn, cZC), (cZC, Eq(inv(cZZn) * cZZn, 1)))
check_zero("eq15_eq17 h", dot(Z, comp(F, Z, C)) - (F.Z * dot(Z, Z) + F.L * dot(Z, C)))
dZZ_, dZC_, dZgb = V("dotZZ dotZC dotZgb")
check("eq15_eq17", Eq((F.Z * dZZ_ + F.L * dZC_) / dZZ_, F.Z + dZC_ / dZZ_ * F.L), (F.Z, Eq(dZZ_ * inv(dZZ_), 1)))
DD, = V("Dn")
check("eq17_ratio", Eq(dZC_ / dZZ_, 2 * DD * dZC_ / (2 * DD * dZZ_)), (-(dZC_ / dZZ_), Eq(DD * inv(DD), 1)))
gb = PJet.sym("gb")
gg = PJet(x1=F.ZZ * Z.x1 + F.ZL * C.x1 + F.L * gb.x1 + bN * (F.ZL * Z.x1 + F.LL * C.x1),
          x2=F.ZZ * Z.x2 + F.ZL * C.x2 + F.L * gb.x2 + bN * (F.ZL * Z.x2 + F.LL * C.x2),
          x3=F.ZZ * Z.x3 + F.ZL * C.x3 + F.L * gb.x3 + bN * (F.ZL * Z.x3 + F.LL * C.x3))
check_zero("second_total h", dot(Z, gg) - ((F.ZZ + bN * F.ZL) * dot(Z, Z) + (F.ZL + bN * F.LL) * dot(Z, C) + F.L * dot(Z, gb)))
check("second_total", Eq(((F.ZZ + bN * F.ZL) * dZZ_ + (F.ZL + bN * F.LL) * dZC_ + F.L * dZgb) / dZZ_,
                         F.ZZ + 2 * bN * F.ZL + bN ** 2 * F.LL + dZgb / dZZ_ * F.L),
      (F.ZZ + 2 * bN * F.ZL + bN ** 2 * F.LL, Eq(dZZ_ * inv(dZZ_), 1)),
      (-(F.ZL + bN * F.LL) * inv(dZZ_), Eq(bN * dZZ_, dZC_)))
check_zero("eq19 (after simp)", 0 + 2 * bN * 0 + bN ** 2 * 0 + dZgb / dZZ_ * 1 - dZgb / dZZ_)
rN, cZZ, cZC2, cCC, bp, mC, mkN = V("rN cZZn cZCn cCCn bp mC mkN")
e18 = Eq(Y.L * (rN * cZZ / 2 * bp + mC), rN * cZZ / 2 * (Y.ZZ + 2 * bN * Y.ZL + bN ** 2 * Y.LL + bp * Y.L)
         + (rN * cCC / 2 - bN ** 2 * (rN * cZZ / 2)) * Y.LL + mkN)
e7 = Eq(Y.L * mC, rN * cZZ / 2 * Y.ZZ + rN * cZC2 * Y.ZL + rN * cCC / 2 * Y.LL + mkN)
hbb = Eq(bN * cZZ, cZC2)
check("eq18_iff_eq7 (->)", e7, (1, e18), (rN * Y.ZL, hbb))
check("eq18_iff_eq7 (<-)", e18, (1, e7), (-rN * Y.ZL, hbb))
check_zero("eq13_eq18 (after rw)", (Y.L * (mC + rN * cZZ / 2 * bp) - (rN * cZZ / 2 * (Y.ZZ + 2 * bN * Y.ZL + bN ** 2 * Y.LL + bp * Y.L)
                                    + rN * (cCC - bN ** 2 * cZZ) / 2 * Y.LL + mkN))
           - e18.diff())
d2C, mCs = V("d2C mCs")
check_zero("scholtissek22_eq_eq14", f.rho * f.D * dot(Z, Z) * d2C + mCs - (f.rho * f.chi(Z, Z) / 2 * d2C + mCs))
n1, n2 = PJet.sym("n1"), PJet.sym("n2")
aV, bV = V("aV bV")
vv = PJet(x1=aV * n1.x1 + bV * n2.x1, x2=aV * n1.x2 + bV * n2.x2, x3=aV * n1.x3 + bV * n2.x3)
check_zero("eq22 e1", dot(n1, vv) - (aV * dot(n1, n1) + bV * dot(n1, n2)))
check_zero("eq22 e2", dot(n2, vv) - (aV * dot(n1, n2) + bV * dot(n2, n2)))
cc = P.var("c12")
check_zero("eq22 (a)", aV * 1 + bV * cc - cc * (aV * cc + bV * 1) - aV * (1 - cc ** 2))
check_zero("eq22 (b)", aV * cc + bV * 1 - cc * (aV * 1 + bV * cc) - bV * (1 - cc ** 2))

print("== Novoselov 2021, Sections 2.2–3 (NonlinearReference.lean) ==")
lamN, YR, yeqN, yuN = V("lamN YR yeqN yuN")
check_zero("eq29_iff linear step", lamN * (yeqN - yuN) - (YR - yuN) + (YR - (lamN * (yeqN - yuN) + yuN)))
RR = P.var("R")
check("eq34/eq36", Eq(mdotL, 1 / Y.L * RR), (1 / Y.L, Eq(Y.L * mdotL, RR)), (-mdotL, Eq(inv(Y.L) * Y.L, 1)))
check("eq35", Eq(Y.L * mdotL, m.rho * m.cZZ / 2 * Y.ZZ + mdot), (1, Eq(Y.L * mdotL, Mix(m.rho, m.cZZ, 0, 0).L(Y) + mdot)))
xz = P.var("chiZL")
check("chiΛΛ_zero h3", Eq(xz * xz, 0), (1, Eq(xz ** 2, 0)))
mcN, Yn = Mix(1, 2, 0, 0), MJet(v=0, Z=0, L=1, ZZ=1, ZL=0, LL=0)
check_zero("conclusions counterexample (26) holds", Yn.L * 1 - (mcN.L(Yn) + 0))
assert not (Yn.L * 1 - (mcN.rho * mcN.cLL / 2 * Yn.LL + 0)).is_zero()
print("ok    conclusions counterexample (33) fails")
check_zero("eq39", (lamN * (yeq1 - yu1) + yu1) * Z.x1 + (yeq - yu) * 0 - (lamN * (yeq1 - yu1) + yu1) * Z.x1)
GY, GZ, gR, gZ_ = V("GY GZ gR gZv")
h40 = Eq(lamN * (yeq1 - yu1) * gZ_ + yu1 * gZ_, GY * gR + GZ * gZ_)
h40a = Eq(GY * gR, (lamN * (yeq1 - yu1) + yu1 - GZ) * gZ_)
check("eq40 h1", h40a, (-1, h40))
check("eq40", Eq(gR, inv(GY) * (lamN * (yeq1 - yu1) + yu1 - GZ) * gZ_), (inv(GY), h40a), (-gR, Eq(GY * inv(GY), 1)))

print("== Novoselov 2021, Section 4 (DissipationModels.lean) ==")
Zb = P.var("Zb")
check_zero("parabola_le certificate", Fr(1, 4) - Zb * (1 - Zb) - (Zb - Fr(1, 2)) ** 2)
check_zero("beta34_derivative", 2 * Zb * (1 - Zb) ** 3 - 3 * Zb ** 2 * (1 - Zb) ** 2 - Zb * (1 - Zb) ** 2 * (2 - 5 * Zb))
sq = (Zb - Fr(2, 5)) ** 2
cert = (Fr(27, 125) * sq * (1 - Zb) ** 3 + Fr(216, 125) * sq * Zb * (1 - Zb) ** 2
        + Fr(76, 125) * sq * Zb ** 2 * (1 - Zb) + Fr(12, 125) * sq * Zb ** 3)
check_zero("beta34_le certificate", (Fr(2, 5)) ** 2 * (Fr(3, 5)) ** 3 - Zb ** 2 * (1 - Zb) ** 3 - cert)
cref, fi, Pi = V("chiref f_i P_i")
check_zero("eq45 termwise", cref * fi * Pi - cref * (fi * Pi))
pE, qE = V("expx expmx")
sh, ch = V("sinh cosh")
check("tanh_mul", Eq(sh / ch * (pE + qE), pE - qE),
      (-2 * sh * inv(ch), Eq(ch, (pE + qE) / 2)), (2 * sh, Eq(ch * inv(ch), 1)), (2, Eq(sh, (pE - qE) / 2)))
rT, Xv = V("rT Xv")
check("exists_tanh_gt hXr", Eq((rT + 1) / (rT - 1) * (rT - 1), rT + 1), (rT + 1, Eq(inv(rT - 1) * (rT - 1), 1)))
# key: r(p − q) − (p + q) is the sum of the four parts below; the first is ≥ 0 by h1, the
# second is 0 by hXr, the third is > 0 by h2, and the last is r − 1 > 0.
lhs_key = rT * (pE - qE) - (pE + qE)
parts = ((pE * (rT - 1) - (Xv + 1) * (rT - 1)) + (Xv * (rT - 1) - (rT + 1)) + ((rT + 1) - qE * (rT + 1)) + (rT - 1))
check_zero("exists_tanh_gt key decomposition", lhs_key - parts)
tX = P.var("tanhX")
check("exists_tanh_gt h4", Eq(rT * tX * (pE + qE), rT * (pE - qE)), (rT, Eq(tX * (pE + qE), pE - qE)))
xh, Zs2 = V("xh Zst2")
check("alignment harg", Eq(2 * (Zs2 - 0), xh * (2 * Zs2 / xh)), (-(2 * Zs2), Eq(xh * inv(xh), 1)))

print("== References ==")
rhoP, Dp, Di, sig, LeP = V("rhoP Dp Di sig LeP")
check("P1_reaction_zone", Eq(rhoP * Di * sig ** 2, rhoP * (2 * Dp * sig ** 2) / (2 * LeP)),
      (-(rhoP * Di * sig ** 2), Eq(LeP * inv(LeP), 1)), (rhoP * sig ** 2 * inv(LeP), Eq(LeP * Di, Dp)))
Dh, gP, chiP = V("Dh gP chiP")
check("P1_outside", Eq((Dh + Di) * gP, chiP / (2 * LeP)),
      (-((Dh + Di) * gP), Eq(LeP * inv(LeP), 1)), (gP * inv(LeP), Eq(LeP * (Dh + Di), Dh)),
      (-Fr(1, 2) * inv(LeP), Eq(chiP, 2 * Dh * gP)))
check("P1_printed_differs h2", Eq(rhoP * chiP / (2 * LeP), 0), (1, Eq(rhoP * chiP / LeP, rhoP * chiP / (2 * LeP))))
check("P2_relative_difference", Eq((Dh + Di) / (Dh + Dp) - 1, (Di - Dp) / (Dh + Dp)),
      (1, Eq((Dh + Dp) * inv(Dh + Dp), 1)))
check_zero("effLe_sub_turbBranch", (Dh + Dp) / (Dh + Di) - Dh / (Dh + Di) - Dp / (Dh + Di))
check("effLe_sub_one", Eq((Dh + Dp) / (Dh + Di) - 1, (Dp - Di) / (Dh + Di)), (1, Eq((Dh + Di) * inv(Dh + Di), 1)))
YcL = MJet.sym("Yc")
check_zero("nguyen mixing_eq_L", f.rho * (f.D * dot(Z, Z)) * YcL.ZZ + 2 * (f.rho * (f.D * dot(Z, C))) * YcL.ZL
           + f.rho * (f.D * dot(C, C)) * YcL.LL - f.mix(Z, C).L(YcL))
SL = P.var("SUM_invLe_L")
rhoN, wZ, wL = V("rhoN wZ wL")
check("nguyen eq19_sum_constraint", Eq(SL, 0), (-1, Eq(rhoN * 0 + 0 * wZ + 0 * wL, SL + 0)))
mN = Mix(1, 2, 0, 0)
Yex = [MJet(v=Fr(1, 2), Z=1, ZZ=1), MJet(v=Fr(1, 2), Z=-1, ZZ=-1)]
Lex = [Fr(1, 2), Fr(1)]
tot = sum(1 / lift(Lex[i]) * mN.L(Yex[i]) for i in range(2))
check_zero("nguyen eq19 counterexample (Σ Le⁻¹ ℒ = 1)", tot - 1)
check_zero("bray eq5_operator", f.mix(Z, C).L(YcL) - (YcL.LL * (f.rho * (f.D * dot(C, C))) + YcL.ZZ * (f.rho * (f.D * dot(Z, Z)))
                                                       + 2 * (YcL.ZL * (f.rho * (f.D * dot(Z, C))))))
wB, Ab, Bb, Xb, LHSb = V("wB Ab Bb Xb LHSb")
hcB = Eq(LHSb, wB + Ab + Bb + 2 * Xb)
hpB = Eq(LHSb, wB + Ab + Bb + Xb)
check("bray eq5_printed_iff (->)", Eq(Xb, 0), (1, hpB), (-1, hcB))
check("bray eq5_printed_iff (<-)", hpB, (1, hcB), (1, Eq(Xb, 0)))
cB, YF0, ZvB, yE, yE1, yE2, wF, mLB, cZB, cZcB = V("cB YF0 ZvB yE yE1 yE2 wF mLB cZB cZcB")
mB = Mix.sym("mB")
lrB = linRef(cB, yE, yE1, yE2, YF0 * ZvB, YF0, lift(0))
check_zero("bray eq9_dYdc", lrB.L - (-(YF0 * ZvB - yE)))
NB = YF0 * ZvB - yE
h16B = Eq((yE - YF0 * ZvB) * mLB, mB.rho * (2 * cZB) / 2 * (cB * yE2 + (1 - cB) * 0) + mB.rho * (2 * cZcB) * (yE1 - YF0) + wF)
check("bray eq10_eq_mueller16", Eq(mLB, -wF / NB + 2 * (YF0 - yE1) / NB * (mB.rho * cZcB) - cB / NB * yE2 * (mB.rho * cZB)),
      (-inv(NB), h16B), (-mLB, Eq(NB * inv(NB), 1)))
rF, DF, cF, rDZ, rcZ = V("rF DF cF rDZ rcZ")
check("peters_3_139", Eq((rDZ * (rF * cF) + rF * DF * rcZ) / (4 * rF * DF), Fr(1, 4) * rcZ + Fr(1, 4) * (cF / DF) * rDZ),
      (Fr(1, 4) * rDZ * cF * inv(DF) + Fr(1, 4) * rcZ * DF * inv(DF), Eq(rF * inv(rF), 1)),
      (Fr(1, 4) * rcZ, Eq(DF * inv(DF), 1)))
sq_ = P.var("sqrt(D*chi/2)")
check_zero("driftZ_nonpremixed", (Fr(1, 4) * rcZ + Fr(1, 4) * (cF / DF) * rDZ + Fr(1, 4) * (0 / cF) * P.var("rcL")
                                  + Fr(1, 4) * (0 / DF) * P.var("rDL") + rF * P.var("kap") * sq_)
           - (Fr(1, 4) * rcZ + Fr(1, 4) * (cF / DF) * rDZ + rF * P.var("kap") * sq_))
rX, DX, rrX, kX = V("rX DX rrX kX")
check_zero("xuan18 (after rw)", rX * DX * rrX * kX - rX * kX * (DX * rrX))
check_zero("xuan18 square", DX * (2 * DX * rrX ** 2) / 2 - (DX * rrX) ** 2)

print("== Corrigendum.lean ==")
tZL, PZ, QL = V("tZL PZ QL")
check("pseudo_time_compatibility", Eq(PZ + QL, 0), (1, Eq(tZL, -QL)), (-1, Eq(tZL, PZ)))

print()
print(f"{COUNT[0]} symbolic checks, {len(FAILURES)} failures")
if FAILURES:
    print("FAILED:", ", ".join(FAILURES))
    sys.exit(1)
print("All certificates verified.")
