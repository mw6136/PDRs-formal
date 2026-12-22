import PDRM.Mueller2020.DifferentialDiffusion

/-!
# Differential-diffusion flamelet equations (Peters 2000; Pitsch & Peters 1998; Xuan et al. 2014)

Equation numbers refer to the works named below.

The drift brackets of Mueller's Eq. (60), with `χ_ZΛ = 0`, against the established
flamelet equations with differential diffusion:

* N. Peters, *Turbulent Combustion* (2000), Eqs. (3.139)–(3.140);
* H. Pitsch, N. Peters, *A consistent flamelet formulation for non-premixed combustion
  considering differential diffusion effects*, Combust. Flame 114 (1998) 26–40, Eq. (23);
* Y. Xuan, G. Blanquart, M. E. Mueller, *Modeling curvature effects in diffusion flames using
  a laminar flamelet model*, Combust. Flame 161 (2014) 1294–1309, Eqs. (17)–(18).

## Main results

* `driftZ_nonpremixed` — with `χ_ZΛ = 0` (the nonpremixed limit of the nonlinear reference of
  Novoselov et al. (2021), where `∇Λ = 0`) the bracket of Mueller's
  Eq. (60) reduces to a planar part, the bracket of Pitsch & Peters (1998), Eq. (23) (with
  `Le_Z = 1`), and of Xuan et al. (2014), Eq. (17), plus a curvature part, Xuan et al. (2014),
  Eq. (18).
* `peters_3_139` — Peters' planar drift `(1/(4ρD)) ∂(ρ²Dχ)/∂Z` is the planar part of the
  bracket of Mueller's Eq. (60), Peters (2000), Eq. (3.139).
* `xuan18` — the curvature term `ρD|∇Z| ∇·n` equals `ρκ (χD/2)^{1/2}` because
  `χ = 2D|∇Z|²`, Xuan et al. (2014), Eq. (18).
-/

noncomputable section

namespace PDRM

namespace Flamelets

open Mueller2020

/-- **Pitsch & Peters (1998), Eq. (23); Xuan et al. (2014), Eqs. (17)–(18).** In the
nonpremixed limit of the nonlinear reference of Novoselov et al. (2021), where `∇Λ = 0`, so that
`χ_ZΛ = 0`, the bracket of (60) reduces to
`¼ ∂(ρχ)/∂Z + ¼ (χ/D) ∂(ρD)/∂Z + ρκ_Z (Dχ/2)^{1/2}`: the planar part is Pitsch and Peters'
bracket (with `Le_Z = 1`) and Xuan et al.'s (17), the curvature part is Xuan et al.'s (18). -/
theorem driftZ_nonpremixed (ρ D χ ρχ_Z ρχ_Λ ρD_Z ρD_Λ κ : ℝ) :
    driftZ ρ D χ 0 ρχ_Z ρχ_Λ ρD_Z ρD_Λ κ
      = 1 / 4 * ρχ_Z + 1 / 4 * (χ / D) * ρD_Z + ρ * κ * Real.sqrt (D * χ / 2) := by
  unfold driftZ
  ring

/-- **Peters (2000), Eq. (3.139).** Peters writes the planar drift as
`(1/(4ρD)) ∂(ρ²Dχ)/∂Z`. With `ρ²Dχ = (ρD)(ρχ)` and the product rule, this is the planar part
of the bracket of (60). -/
theorem peters_3_139 (ρ D χ ρD_Z ρχ_Z : ℝ) (hρ : ρ ≠ 0) (hD : D ≠ 0) :
    (ρD_Z * (ρ * χ) + ρ * D * ρχ_Z) / (4 * ρ * D) = 1 / 4 * ρχ_Z + 1 / 4 * (χ / D) * ρD_Z := by
  linear_combination (1 / 4 * ρD_Z * χ * D⁻¹ + 1 / 4 * ρχ_Z * D * D⁻¹) * mul_inv_cancel₀ hρ
    + 1 / 4 * ρχ_Z * mul_inv_cancel₀ hD

/-- **Xuan et al. (2014), Eq. (18).** The curvature term `ρD|∇Z| ∇·n` equals
`ρκ (χD/2)^{1/2}` because `χ = 2D|∇Z|²`; `r = |∇Z|`. -/
theorem xuan18 (ρ D r κ : ℝ) (hD : 0 ≤ D) (hr : 0 ≤ r) :
    ρ * D * r * κ = ρ * κ * Real.sqrt (D * (2 * D * r ^ 2) / 2) := by
  rw [show D * (2 * D * r ^ 2) / 2 = (D * r) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hD hr)]
  ring

end Flamelets

end PDRM
