import Mathlib

/-!
# Pointwise framework

Equation numbers refer to M. E. Mueller, Combust. Flame 214 (2020) 287–305, cited as (M·),
and to A. G. Novoselov, B. A. Perry, M. E. Mueller, Combust. Flame 231 (2021) 111475.

Every step from the physical-space transport equations to the manifold equations in
Mueller (2020) and Novoselov, Perry & Mueller (2021) is, at each point of space and time,
an algebraic identity among values of fields and their derivatives. This file sets up that
pointwise description.

## Main results

* `MJet` — value and first and second partial derivatives of a function `F(Z, Λ)` on the
  manifold, at the current point `(Z, Λ)`.
* `PJet` — value, time derivative, gradient, and diagonal second derivatives of a scalar
  field at a point of space and time, in three space dimensions.
* `MJet.comp` — the space–time derivatives of the composite field `F(Z(x, t), Λ(x, t))`,
  from the chain rule (M4)–(M5). Apart from the derivatives in `WeakForm.lean` (abstract ones
  for conditional filtering, and Mathlib's `deriv` in one counterexample), this is the only
  differentiation in the project: the second-order chain rule, taken as the definition of the
  composite.
* `Flow` — density, diffusivity `D`, velocity, and the gradient of `ρD` at the point.
* `Flow.adv`, `Flow.diff`, `Flow.diffWith` — the convective terms `ρ ∂φ/∂t + ρ u·∇φ`, the
  diffusion term `∇·(ρD ∇φ)`, and the divergence `∇·(ρD g ∇ψ)` of a diffusive flux whose
  coefficient is `ρD` times a field `g`.
* `Flow.chi`, `Flow.mix` — the scalar dissipation rate `χ_φψ = 2D ∇φ·∇ψ` (M8), and the
  density and dissipation rates seen by the `(Z, Λ)` manifold.
* `Mix` — density and the three scalar dissipation rates (M8).
* `Mix.L`, `Mix.B` — the mixing operator `ℒ` (the right-hand side of (M6) without the
  source) and the gradient bilinear form `ℬ`.
* `Flow.adv_comp`, `Flow.diff_comp`, `Flow.dot_comp`, `Flow.diffWith_comp` — the chain-rule
  identities behind every coordinate transformation in the two papers.
* `Flow.chi_sq_le` — realizability of the dissipation rates (Cauchy–Schwarz),
  `χ_ZΛ² ≤ χ_ZZ χ_ΛΛ`, for any diffusivity.
* `Flow.mix_quadratic_nonneg` — the second-order part of the manifold operator is positive
  semidefinite for `D ≥ 0`.

## Notation

`Λ` is the generalized progress variable. Lean reserves `λ`, so the sample-space value of `Λ`
(written `λ` in the papers) is called `η` in the conditional-filtering files.
-/

noncomputable section

namespace PDRM

/-- Value and first and second partial derivatives of a function `F(Z, Λ)` on the manifold,
at one point of the manifold. -/
structure MJet where
  /-- the value `F` -/
  v : ℝ
  /-- `∂F/∂Z` -/
  Z : ℝ
  /-- `∂F/∂Λ` -/
  Λ : ℝ
  /-- `∂²F/∂Z²` -/
  ZZ : ℝ
  /-- `∂²F/∂Z∂Λ` -/
  ZΛ : ℝ
  /-- `∂²F/∂Λ²` -/
  ΛΛ : ℝ

/-- Value, time derivative, gradient, and diagonal second derivatives of a scalar field at a
point of space and time, in three space dimensions. -/
structure PJet where
  /-- the value -/
  v : ℝ
  /-- `∂/∂t` -/
  t : ℝ
  /-- `∂/∂x₁` -/
  x1 : ℝ
  /-- `∂/∂x₂` -/
  x2 : ℝ
  /-- `∂/∂x₃` -/
  x3 : ℝ
  /-- `∂²/∂x₁²` -/
  xx1 : ℝ
  /-- `∂²/∂x₂²` -/
  xx2 : ℝ
  /-- `∂²/∂x₃²` -/
  xx3 : ℝ

/-- Dot product of the gradients of two fields. -/
def PJet.dot (φ ψ : PJet) : ℝ := φ.x1 * ψ.x1 + φ.x2 * ψ.x2 + φ.x3 * ψ.x3

/-- Density and the three scalar dissipation rates at one point (Mueller Eq. 8). -/
structure Mix where
  /-- density `ρ` -/
  ρ : ℝ
  /-- `χ_ZZ` -/
  χZZ : ℝ
  /-- `χ_ZΛ` -/
  χZΛ : ℝ
  /-- `χ_ΛΛ` -/
  χΛΛ : ℝ

/-- Mixing operator, the right-hand side of Mueller Eq. (6) without the source:
`ℒ[a] = ρχ_ZZ/2 ∂²a/∂Z² + ρχ_ZΛ ∂²a/∂Z∂Λ + ρχ_ΛΛ/2 ∂²a/∂Λ²`. -/
def Mix.L (m : Mix) (a : MJet) : ℝ :=
  m.ρ * m.χZZ / 2 * a.ZZ + m.ρ * m.χZΛ * a.ZΛ + m.ρ * m.χΛΛ / 2 * a.ΛΛ

/-- Gradient bilinear form, `ℬ[a, b] = ρD ∇a·∇b` written on the manifold:
`ρχ_ZZ/2 a_Z b_Z + ρχ_ZΛ/2 (a_Z b_Λ + a_Λ b_Z) + ρχ_ΛΛ/2 a_Λ b_Λ`. -/
def Mix.B (m : Mix) (a b : MJet) : ℝ :=
  m.ρ * m.χZZ / 2 * (a.Z * b.Z) + m.ρ * m.χZΛ / 2 * (a.Z * b.Λ + a.Λ * b.Z)
    + m.ρ * m.χΛΛ / 2 * (a.Λ * b.Λ)

/-- Space–time derivatives of the composite field `F(Z(x, t), Λ(x, t))` by the chain rule
(Mueller Eqs. 4–5). The first derivatives are `∂F/∂Z ∇Z + ∂F/∂Λ ∇Λ`; the diagonal second
derivatives follow from applying the chain rule twice. -/
def MJet.comp (F : MJet) (Z Λ : PJet) : PJet where
  v := F.v
  t := F.Z * Z.t + F.Λ * Λ.t
  x1 := F.Z * Z.x1 + F.Λ * Λ.x1
  x2 := F.Z * Z.x2 + F.Λ * Λ.x2
  x3 := F.Z * Z.x3 + F.Λ * Λ.x3
  xx1 := F.ZZ * Z.x1 ^ 2 + 2 * F.ZΛ * Z.x1 * Λ.x1 + F.ΛΛ * Λ.x1 ^ 2
            + F.Z * Z.xx1 + F.Λ * Λ.xx1
  xx2 := F.ZZ * Z.x2 ^ 2 + 2 * F.ZΛ * Z.x2 * Λ.x2 + F.ΛΛ * Λ.x2 ^ 2
            + F.Z * Z.xx2 + F.Λ * Λ.xx2
  xx3 := F.ZZ * Z.x3 ^ 2 + 2 * F.ZΛ * Z.x3 * Λ.x3 + F.ΛΛ * Λ.x3 ^ 2
            + F.Z * Z.xx3 + F.Λ * Λ.xx3

/-- Local transport data at one point: density `ρ`, diffusivity `D`, velocity `u`, and the
gradient of `ρD`. In the differential-diffusion files `D` is the thermal diffusivity
`λ/(ρ c_p)`, which is also the diffusivity of `Z`, `Λ`, and `T`. -/
structure Flow where
  /-- density -/
  ρ : ℝ
  /-- diffusivity -/
  D : ℝ
  /-- velocity, component 1 -/
  u1 : ℝ
  /-- velocity, component 2 -/
  u2 : ℝ
  /-- velocity, component 3 -/
  u3 : ℝ
  /-- `∂(ρD)/∂x₁` -/
  ρD1 : ℝ
  /-- `∂(ρD)/∂x₂` -/
  ρD2 : ℝ
  /-- `∂(ρD)/∂x₃` -/
  ρD3 : ℝ

namespace Flow

/-- Convective terms `ρ ∂φ/∂t + ρ u·∇φ`. -/
def adv (f : Flow) (φ : PJet) : ℝ :=
  f.ρ * φ.t + f.ρ * (f.u1 * φ.x1 + f.u2 * φ.x2 + f.u3 * φ.x3)

/-- Diffusion term `∇·(ρD ∇φ)`. -/
def diff (f : Flow) (φ : PJet) : ℝ :=
  f.ρD1 * φ.x1 + f.ρD2 * φ.x2 + f.ρD3 * φ.x3 + f.ρ * f.D * (φ.xx1 + φ.xx2 + φ.xx3)

/-- `∇·(ρD g ∇ψ)`: divergence of a diffusive flux whose coefficient is `ρD` times a field `g`
(used for the differential-diffusion parts of the species flux). -/
def diffWith (f : Flow) (g ψ : PJet) : ℝ :=
  (f.ρD1 * g.v + f.ρ * f.D * g.x1) * ψ.x1 + (f.ρD2 * g.v + f.ρ * f.D * g.x2) * ψ.x2
    + (f.ρD3 * g.v + f.ρ * f.D * g.x3) * ψ.x3 + f.ρ * f.D * g.v * (ψ.xx1 + ψ.xx2 + ψ.xx3)

/-- Scalar dissipation rate `χ_φψ = 2D ∇φ·∇ψ` (Mueller Eq. 8). -/
def chi (f : Flow) (φ ψ : PJet) : ℝ := 2 * f.D * PJet.dot φ ψ

/-- Density and dissipation rates seen by the `(Z, Λ)` manifold. -/
def mix (f : Flow) (Z Λ : PJet) : Mix := ⟨f.ρ, f.chi Z Z, f.chi Z Λ, f.chi Λ Λ⟩

/-- Chain rule for the convective terms: `ρ DF/Dt = F_Z ρ DZ/Dt + F_Λ ρ DΛ/Dt`. -/
theorem adv_comp (f : Flow) (F : MJet) (Z Λ : PJet) :
    f.adv (F.comp Z Λ) = F.Z * f.adv Z + F.Λ * f.adv Λ := by
  simp only [adv, MJet.comp]
  ring

/-- Chain rule for the diffusion term:
`∇·(ρD ∇F) = F_Z ∇·(ρD ∇Z) + F_Λ ∇·(ρD ∇Λ) + ℒ[F]`. -/
theorem diff_comp (f : Flow) (F : MJet) (Z Λ : PJet) :
    f.diff (F.comp Z Λ) = F.Z * f.diff Z + F.Λ * f.diff Λ + (f.mix Z Λ).L F := by
  simp only [diff, MJet.comp, mix, chi, Mix.L, PJet.dot]
  ring

/-- Gradient products on the manifold: `ρD ∇a·∇b = ℬ[a, b]`. -/
theorem dot_comp (f : Flow) (a b : MJet) (Z Λ : PJet) :
    f.ρ * f.D * PJet.dot (a.comp Z Λ) (b.comp Z Λ) = (f.mix Z Λ).B a b := by
  simp only [PJet.dot, MJet.comp, mix, chi, Mix.B]
  ring

/-- Divergence of a flux `ρD g ∇ψ` on the manifold:
`∇·(ρD g ∇ψ) = g (ψ_Z ∇·(ρD∇Z) + ψ_Λ ∇·(ρD∇Λ) + ℒ[ψ]) + ℬ[g, ψ]`. -/
theorem diffWith_comp (f : Flow) (g ψ : MJet) (Z Λ : PJet) :
    f.diffWith (g.comp Z Λ) (ψ.comp Z Λ)
      = g.v * (ψ.Z * f.diff Z + ψ.Λ * f.diff Λ + (f.mix Z Λ).L ψ) + (f.mix Z Λ).B g ψ := by
  simp only [diffWith, diff, MJet.comp, mix, chi, Mix.L, Mix.B, PJet.dot]
  ring

/-- Realizability of the dissipation rates (Cauchy–Schwarz):
`χ_ZΛ² ≤ χ_ZZ χ_ΛΛ`, for any diffusivity. -/
theorem chi_sq_le (f : Flow) (Z Λ : PJet) :
    (f.chi Z Λ) ^ 2 ≤ f.chi Z Z * f.chi Λ Λ := by
  have key : f.chi Z Z * f.chi Λ Λ - (f.chi Z Λ) ^ 2
      = 4 * f.D ^ 2 * ((Z.x1 * Λ.x2 - Z.x2 * Λ.x1) ^ 2 + (Z.x1 * Λ.x3 - Z.x3 * Λ.x1) ^ 2
          + (Z.x2 * Λ.x3 - Z.x3 * Λ.x2) ^ 2) := by
    simp only [chi, PJet.dot]
    ring
  have hnn : 0 ≤ 4 * f.D ^ 2 * ((Z.x1 * Λ.x2 - Z.x2 * Λ.x1) ^ 2
      + (Z.x1 * Λ.x3 - Z.x3 * Λ.x1) ^ 2 + (Z.x2 * Λ.x3 - Z.x3 * Λ.x2) ^ 2) := by
    positivity
  linarith

/-- The second-order part of the manifold operator is positive semidefinite:
`χ_ZZ p² + 2χ_ZΛ p q + χ_ΛΛ q² = 2D |p∇Z + q∇Λ|² ≥ 0` for `D ≥ 0`. -/
theorem mix_quadratic_nonneg (f : Flow) (hD : 0 ≤ f.D) (Z Λ : PJet) (p q : ℝ) :
    0 ≤ f.chi Z Z * p ^ 2 + 2 * f.chi Z Λ * p * q + f.chi Λ Λ * q ^ 2 := by
  have key : f.chi Z Z * p ^ 2 + 2 * f.chi Z Λ * p * q + f.chi Λ Λ * q ^ 2
      = 2 * f.D * ((p * Z.x1 + q * Λ.x1) ^ 2 + (p * Z.x2 + q * Λ.x2) ^ 2
          + (p * Z.x3 + q * Λ.x3) ^ 2) := by
    simp only [chi, PJet.dot]
    ring
  rw [key]
  have h2 : 0 ≤ (p * Z.x1 + q * Λ.x1) ^ 2 + (p * Z.x2 + q * Λ.x2) ^ 2
      + (p * Z.x3 + q * Λ.x3) ^ 2 := by positivity
  have h3 : 0 ≤ 2 * f.D := by linarith
  exact mul_nonneg h3 h2

end Flow

end PDRM
