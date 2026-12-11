import PDRM.Mueller2020.Equilibrium

/-!
# Novoselov, Perry & Mueller (2021), Sections 2.2 and 3: generalized progress variable

Eqs. (23)–(40). The manifold equation (26) is Mueller's Eq. (13) and the source (28) is
Mueller's Eqs. (11)–(12) (see `PDRM.Mueller2020.eq12_iff` and `PDRM.Mueller2020.eq13`).

Contents:
* the linear reference (29) is Mueller's (15);
* the asymptotic limits (33)–(36), including the limit used for the nonlinear reference;
* the realizability argument showing that `χ_ΛΛ = 0` forces `χ_ZΛ = 0`, which is the
  nonpremixed limit (35), and the correction of the sentence in the Conclusions that calls it
  the premixed limit;
* the reference-species gradients (39) and (40) in the limit `∇Λ = 0`.
-/

noncomputable section

namespace PDRM

namespace Novoselov2021

open Mueller2020

/-! ## The linear reference: Eq. (29) -/

/-- **Eq. (29).** The normalized definition `Λ = (Y_R − Y_{R,u})/(Y_{R,eq} − Y_{R,u})` is
Mueller's linear reference (15), `Y_R = Λ (Y_{R,eq} − Y_{R,u}) + Y_{R,u}`. -/
theorem eq29_iff (lam YR yeq yu : ℝ) (h : yeq - yu ≠ 0) :
    lam = (YR - yu) / (yeq - yu) ↔ YR = lam * (yeq - yu) + yu := by
  rw [eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-! ## Asymptotic limits: Eqs. (33)–(36) -/

/-- **Eq. (33).** Premixed limit: with `χ_ZZ = χ_ZΛ = 0`, Eq. (26) reduces to
`∂Y/∂Λ ṁ_Λ = (ρχ_ΛΛ/2) ∂²Y/∂Λ² + ṁ_k`. -/
theorem eq33 (m : Mix) (Y : MJet) (mdot mdotΛ : ℝ) (hZZ : m.χZZ = 0) (hZΛ : m.χZΛ = 0)
    (h : Y.Λ * mdotΛ = m.L Y + mdot) :
    Y.Λ * mdotΛ = m.ρ * m.χΛΛ / 2 * Y.ΛΛ + mdot :=
  eq20 m Y mdot mdotΛ hZZ hZΛ h

/-- **Eq. (34).** In the premixed limit the source is
`ṁ_Λ = [(∂Y/∂Λ)⁻¹ ((ρχ_ΛΛ/2) ∂²Y/∂Λ² + ṁ_k)]_R`. -/
theorem eq34 (m : Mix) (YR : MJet) (mdotR mdotΛ : ℝ) (hR : YR.Λ ≠ 0)
    (h : YR.Λ * mdotΛ = m.ρ * m.χΛΛ / 2 * YR.ΛΛ + mdotR) :
    mdotΛ = 1 / YR.Λ * (m.ρ * m.χΛΛ / 2 * YR.ΛΛ + mdotR) := by
  have hinv := inv_mul_cancel₀ hR
  linear_combination (1 / YR.Λ) * h - mdotΛ * hinv

/-- **Eq. (35).** Nonpremixed limit of the nonlinear reference: with `χ_ΛΛ = χ_ZΛ = 0`,
Eq. (26) reduces to `∂Y/∂Λ ṁ_Λ = (ρχ_ZZ/2) ∂²Y/∂Z² + ṁ_k`, with the partial derivative in `Z`
at constant `Λ`. -/
theorem eq35 (m : Mix) (Y : MJet) (mdot mdotΛ : ℝ) (hΛΛ : m.χΛΛ = 0) (hZΛ : m.χZΛ = 0)
    (h : Y.Λ * mdotΛ = m.L Y + mdot) :
    Y.Λ * mdotΛ = m.ρ * m.χZZ / 2 * Y.ZZ + mdot := by
  simp only [Mix.L, hΛΛ, hZΛ] at h
  linear_combination h

/-- **Eq. (36).** In the nonpremixed limit the source is
`ṁ_Λ = [(∂Y/∂Λ)⁻¹ ((ρχ_ZZ/2) ∂²Y/∂Z² + ṁ_k)]_R`. -/
theorem eq36 (m : Mix) (YR : MJet) (mdotR mdotΛ : ℝ) (hR : YR.Λ ≠ 0)
    (h : YR.Λ * mdotΛ = m.ρ * m.χZZ / 2 * YR.ZZ + mdotR) :
    mdotΛ = 1 / YR.Λ * (m.ρ * m.χZZ / 2 * YR.ZZ + mdotR) := by
  have hinv := inv_mul_cancel₀ hR
  linear_combination (1 / YR.Λ) * h - mdotΛ * hinv

/-- **Eq. (36) on a steady flamelet.** If the reference satisfies the steady flamelet
equation (31), `0 = (ρχ_ZZ/2) ∂²Y_R/∂Z² + ṁ_R`, the source (36) is zero: the solutions of (31)
(the "S-curve") are the zeros of `ṁ_Λ`. -/
theorem eq36_on_flamelet (m : Mix) (YR : MJet) (mdotR mdotΛ : ℝ) (hR : YR.Λ ≠ 0)
    (h : YR.Λ * mdotΛ = m.ρ * m.χZZ / 2 * YR.ZZ + mdotR)
    (h31 : 0 = m.ρ * m.χZZ / 2 * YR.ZZ + mdotR) : mdotΛ = 0 := by
  rw [← h31] at h
  exact (mul_eq_zero.mp h).resolve_left hR

/-! ## Which limit has `χ_ΛΛ = 0`: Eqs. (35), (37)–(38), and the Conclusions -/

/-- **Realizability.** `χ_ΛΛ = 0` forces `χ_ZΛ = 0` (because `χ_ZΛ² ≤ χ_ZZ χ_ΛΛ`). So the
condition `χ_ΛΛ → 0` of (37) already implies (38). -/
theorem chiΛΛ_zero_imp_chiZΛ_zero (f : Flow) (Z Λ : PJet) (h : f.chi Λ Λ = 0) :
    f.chi Z Λ = 0 := by
  have hcs := f.chi_sq_le Z Λ
  rw [h, mul_zero] at hcs
  have h2 : f.chi Z Λ ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
  have h3 : f.chi Z Λ * f.chi Z Λ = 0 := by linear_combination h2
  exact mul_self_eq_zero.mp h3

/-- **`χ_ΛΛ = 0` is the nonpremixed limit.** At any point with `χ_ΛΛ = 0`, the manifold
equation (26) takes the nonpremixed form (35). -/
theorem chiΛΛ_zero_gives_eq35 (f : Flow) (Z Λ : PJet) (Y : MJet) (mdot mdotΛ : ℝ)
    (h0 : f.chi Λ Λ = 0) (h : Y.Λ * mdotΛ = (f.mix Z Λ).L Y + mdot) :
    Y.Λ * mdotΛ = f.ρ * f.chi Z Z / 2 * Y.ZZ + mdot :=
  eq35 (f.mix Z Λ) Y mdot mdotΛ h0 (chiΛΛ_zero_imp_chiZΛ_zero f Z Λ h0) h

/-- **Correction to the Conclusions of Novoselov et al. (2021).** The sentence "zero
generalized progress variable dissipation rate corresponds to premixed combustion" should
read "nonpremixed". Counterexample to the printed version: a manifold point with
`χ_ΛΛ = χ_ZΛ = 0` but `χ_ZZ = 2` (`ρ = 1`), where Eq. (26) holds and the premixed equation
(33) does not (`∂Y/∂Λ = ṁ_Λ = ∂²Y/∂Z² = 1`, all else zero). -/
theorem conclusions_premixed_counterexample :
    ∃ (m : Mix) (Y : MJet) (mdot mdotΛ : ℝ), m.χΛΛ = 0 ∧
      Y.Λ * mdotΛ = m.L Y + mdot ∧ Y.Λ * mdotΛ ≠ m.ρ * m.χΛΛ / 2 * Y.ΛΛ + mdot := by
  refine ⟨⟨1, 2, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0⟩, 0, 1, rfl, ?_, ?_⟩
  · simp only [Mix.L]
    norm_num
  · norm_num

/-- **The nonpremixed limit of a physical flow.** If `∇Λ = 0` at a point (the nonlinear
reference is constant on a nonpremixed flamelet), then `χ_ΛΛ = χ_ZΛ = 0`. -/
theorem gradΛ_zero (f : Flow) (Z Λ : PJet) (h1 : Λ.x1 = 0) (h2 : Λ.x2 = 0) (h3 : Λ.x3 = 0) :
    f.chi Λ Λ = 0 ∧ f.chi Z Λ = 0 := by
  simp only [Flow.chi, PJet.dot, h1, h2, h3]
  constructor <;> ring

/-! ## Reference-species gradients with `∇Λ = 0`: Eqs. (39) and (40) -/

/-- **Eq. (39).** Linear reference with `∇Λ = 0`:
`∇Y_R = [Λ (dY_{R,eq}/dZ − dY_{R,u}/dZ) + dY_{R,u}/dZ] ∇Z` (one component shown). -/
theorem eq39 (Z Λ : PJet) (lam yeq yeq' yeq'' yu yu' yu'' : ℝ) (h1 : Λ.x1 = 0) :
    ((linRef lam yeq yeq' yeq'' yu yu' yu'').comp Z Λ).x1
      = (lam * (yeq' - yu') + yu') * Z.x1 := by
  simp only [MJet.comp, linRef, h1]
  ring

/-- **Eq. (40).** Nonlinear reference with `∇Λ = 0`. The definition (32),
`Λ (Y_{R,eq} − Y_{R,u}) + Y_{R,u} = Y_R^NP(Y_R, Z)`, differentiated in one direction with
`∂Λ/∂x = 0`, reads `Λ (Y_eq′ − Y_u′) gZ + Y_u′ gZ = G_Y gR + G_Z gZ`, where `gR`, `gZ` are the
components of `∇Y_R`, `∇Z` and `G_Y`, `G_Z` the partial derivatives of `Y_R^NP`. Then
`gR = G_Y⁻¹ [Λ (Y_eq′ − Y_u′) + Y_u′ − G_Z] gZ`. -/
theorem eq40 (lam yeq' yu' GY GZ gR gZ : ℝ) (hGY : GY ≠ 0)
    (h : lam * (yeq' - yu') * gZ + yu' * gZ = GY * gR + GZ * gZ) :
    gR = GY⁻¹ * (lam * (yeq' - yu') + yu' - GZ) * gZ := by
  have h1 : GY * gR = (lam * (yeq' - yu') + yu' - GZ) * gZ := by
    linear_combination (-1 : ℝ) * h
  have hinv := mul_inv_cancel₀ hGY
  linear_combination GY⁻¹ * h1 - gR * hinv

end Novoselov2021

end PDRM
