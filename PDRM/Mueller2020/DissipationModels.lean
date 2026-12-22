import PDRM.Basic

/-!
# Dissipation-rate models (Mueller 2020, Section 5)

Equation numbers refer to M. E. Mueller, Combust. Flame 214 (2020) 287–305.

Eqs. (63)–(65). The model profiles use `exp[−2 (erfc⁻¹ x)²]`, which enters as an arbitrary
profile shape `g` (see the implementation notes). Everything below is about the arguments fed
to `g` and about the algebra of the models, which is where the content is:

* the mixture-fraction map in (64), `ζ(Z) = 2Z(1 − Z_st)/((1 − Z)Z_st + Z(1 − Z_st))`, sends
  `[0, 1]` into `[0, 2]` (the closure of `(0, 2)`, the domain of `erfc⁻¹`), the two streams to
  `0` and `2`, and `Z_st` to `1`, and is strictly increasing, so `χ_ΛΛ` peaks at `Z_st` and
  vanishes at both streams;
* Nguyen et al.'s argument `Z/Z_s` in their Eq. (25) leaves `[0, 2]` for `Z > 2Z_s`
  (corrigendum item G2);
* (65) is an exact identity for the cross-dissipation rate, and the constant-alignment model
  is realizable exactly when `|n_Z · n_Λ| ≤ 1`.

## Main results

* `chiZZModel` — the mixture-fraction dissipation-rate model with the profile shape `g`,
  `χ_ZZ(Z) = χ_ZZ,st g(2Z)/g(2Z_st)`, Eq. (63).
* `chiZZModel_at_Zst` — the model takes the reference value at the stoichiometric mixture
  fraction, Eq. (63).
* `zmap` — the argument of `erfc⁻¹` in the mixture-fraction factor of Eq. (64).
* `zmap_mem`, `zmap_Zst`, `zmap_zero`, `zmap_one` — on `[0, 1]` the map stays in `[0, 2]`,
  the closure of the domain `(0, 2)` of `erfc⁻¹`; it sends `Z_st` to `1`, the oxidizer stream
  to `0`, and the fuel stream to `2`.
* `zmap_strictMono` — the map is strictly increasing on `[0, 1]`, so `χ_ΛΛ` in Eq. (64) peaks
  at `Z_st` and nowhere else.
* `chiΛΛModel` — the generalized progress variable dissipation-rate model with the profile
  shape `g`, Eq. (64).
* `chiΛΛModel_ref`, `chiΛΛModel_le_at_Zst` — the reference value is taken at `Z = Z_st` and
  `Λ = 1/2`, and for fixed `Λ` the model is largest at `Z = Z_st`, Eq. (64).
* `nguyen25_arg_out_of_range` — the argument `Z/Z_s` of Nguyen et al. (2010), Eq. (25),
  exceeds `2` for their rich flame at `φ = 2.8` (corrigendum item G2).
* `nguyen25_arg_gt_two_iff`, `nguyen25_rich_cases` — `Z(φ)/Z_s > 2` exactly when
  `φ(1 − 2Z_s) > 2(1 − Z_s)`, which holds for both rich cases of Nguyen et al. (2010)
  (corrigendum item G2).
* `eq65_exact` — `χ_ZΛ = (χ_ZZ χ_ΛΛ)^{1/2} n_Z·n_Λ` at a point with nonzero gradients and
  `D > 0`, Eq. (65).
* `eq65_realizable_iff` — the modeled cross-dissipation rate is realizable exactly when the
  constant `n_Z·n_Λ` lies in `[−1, 1]`, Eq. (65).

## Implementation notes

Mathlib has no inverse complementary error function, so the profile shape enters as an
arbitrary function `g` (and `g 1 = 1`, the value at `erfc⁻¹(1) = 0`, is a hypothesis where it
is used).
-/

noncomputable section

namespace PDRM

namespace Mueller2020

/-! ### Eq. (63) -/

/-- Eq. (63) with the profile shape `g` (`g x = exp[−2 (erfc⁻¹ x)²]`):
`χ_ZZ(Z) = χ_ZZ,st g(2Z)/g(2Z_st)`. -/
def chiZZModel (g : ℝ → ℝ) (χst Zst Z : ℝ) : ℝ := χst * g (2 * Z) / g (2 * Zst)

/-- **Eq. (63).** The model takes the reference value at the stoichiometric mixture fraction. -/
theorem chiZZModel_at_Zst (g : ℝ → ℝ) (χst Zst : ℝ) (hg : g (2 * Zst) ≠ 0) :
    chiZZModel g χst Zst Zst = χst := by
  unfold chiZZModel
  rw [mul_div_assoc, div_self hg, mul_one]

/-! ### The mixture-fraction map of Eq. (64) -/

/-- The argument of `erfc⁻¹` in the mixture-fraction factor of (64). -/
def zmap (Zst Z : ℝ) : ℝ := 2 * Z * (1 - Zst) / ((1 - Z) * Zst + Z * (1 - Zst))

/-- The denominator of the map is positive on `[0, 1]`:
`(1 − Z)Z_st + Z(1 − Z_st) = Z_st(1 − Z_st) + (1 − Z)Z_st² + Z(1 − Z_st)²`. -/
theorem zmap_den_pos (Zst Z : ℝ) (h0 : 0 < Zst) (h1 : Zst < 1) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    0 < (1 - Z) * Zst + Z * (1 - Zst) := by
  nlinarith [mul_pos h0 (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hZ1) (sq_nonneg Zst),
    mul_nonneg hZ0 (sq_nonneg (1 - Zst))]

/-- The map sends the stoichiometric mixture fraction to `1`, where `erfc⁻¹(1) = 0` and the
profile is largest. -/
theorem zmap_Zst (Zst : ℝ) (h0 : 0 < Zst) (h1 : Zst < 1) : zmap Zst Zst = 1 := by
  have hden : (1 - Zst) * Zst + Zst * (1 - Zst) ≠ 0 :=
    (zmap_den_pos Zst Zst h0 h1 h0.le h1.le).ne'
  unfold zmap
  rw [div_eq_one_iff_eq hden]
  ring

/-- The oxidizer stream maps to `0`, where `erfc⁻¹ → +∞` and the profile vanishes. -/
theorem zmap_zero (Zst : ℝ) : zmap Zst 0 = 0 := by
  unfold zmap
  simp

/-- The fuel stream maps to `2`, where `erfc⁻¹ → −∞` and the profile vanishes. -/
theorem zmap_one (Zst : ℝ) (h1 : Zst < 1) : zmap Zst 1 = 2 := by
  have h : (1 : ℝ) - Zst ≠ 0 := sub_ne_zero.mpr h1.ne'
  unfold zmap
  rw [show (1 - 1 : ℝ) * Zst + 1 * (1 - Zst) = 1 - Zst by ring,
    show (2 : ℝ) * 1 * (1 - Zst) = 2 * (1 - Zst) by ring, mul_div_assoc, div_self h, mul_one]

/-- On `[0, 1]` the map stays in `[0, 2]`, the closure of the domain `(0, 2)` of `erfc⁻¹`; the
profile `exp[−2 (erfc⁻¹ x)²]` extends to the endpoints by continuity, with value 0. -/
theorem zmap_mem (Zst Z : ℝ) (h0 : 0 < Zst) (h1 : Zst < 1) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    0 ≤ zmap Zst Z ∧ zmap Zst Z ≤ 2 := by
  have hden := zmap_den_pos Zst Z h0 h1 hZ0 hZ1
  have hinv := mul_inv_cancel₀ hden.ne'
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h3 : 0 ≤ 1 - Zst := by linarith
  have e : zmap Zst Z = 2 - 2 * ((1 - Z) * Zst) / ((1 - Z) * Zst + Z * (1 - Zst)) := by
    unfold zmap
    linear_combination 2 * hinv
  have hq : 0 ≤ 2 * ((1 - Z) * Zst) / ((1 - Z) * Zst + Z * (1 - Zst)) :=
    div_nonneg (mul_nonneg h2 (mul_nonneg (sub_nonneg.2 hZ1) h0.le)) hden.le
  constructor
  · unfold zmap
    exact div_nonneg (mul_nonneg (mul_nonneg h2 hZ0) h3) hden.le
  · linarith

/-- The map is strictly increasing on `[0, 1]`, so it takes the value `1` only at `Z_st`:
`χ_ΛΛ` in (64) peaks at the stoichiometric mixture fraction and nowhere else. -/
theorem zmap_strictMono (Zst Z1 Z2 : ℝ) (h0 : 0 < Zst) (h1 : Zst < 1) (hZ1 : 0 ≤ Z1)
    (h12 : Z1 < Z2) (hZ2 : Z2 ≤ 1) : zmap Zst Z1 < zmap Zst Z2 := by
  have hd1 := zmap_den_pos Zst Z1 h0 h1 hZ1 (by linarith)
  have hd2 := zmap_den_pos Zst Z2 h0 h1 (by linarith) hZ2
  have hinv1 := mul_inv_cancel₀ hd1.ne'
  have hinv2 := mul_inv_cancel₀ hd2.ne'
  have e : zmap Zst Z2 - zmap Zst Z1
      = 2 * (1 - Zst) * Zst * (Z2 - Z1) * ((1 - Z1) * Zst + Z1 * (1 - Zst))⁻¹
        * ((1 - Z2) * Zst + Z2 * (1 - Zst))⁻¹ := by
    unfold zmap
    linear_combination (-(2 * (1 - Zst) * Z2 * ((1 - Z2) * Zst + Z2 * (1 - Zst))⁻¹)) * hinv1
      + 2 * (1 - Zst) * Z1 * ((1 - Z1) * Zst + Z1 * (1 - Zst))⁻¹ * hinv2
  have hpos : 0 < 2 * (1 - Zst) * Zst * (Z2 - Z1) * ((1 - Z1) * Zst + Z1 * (1 - Zst))⁻¹
      * ((1 - Z2) * Zst + Z2 * (1 - Zst))⁻¹ :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos (sub_pos.2 h1)) h0) (sub_pos.2 h12))
      (inv_pos.mpr hd1)) (inv_pos.mpr hd2)
  linarith

/-- Eq. (64) with the profile shape `g`. -/
def chiΛΛModel (g : ℝ → ℝ) (χref Zst Z lam : ℝ) : ℝ := χref * g (zmap Zst Z) * g (2 * lam)

/-- **Eq. (64).** The reference value is taken at `Z = Z_st` and `Λ = 1/2`, provided
`g 1 = 1` (that is, `exp[−2 (erfc⁻¹ 1)²] = 1`). -/
theorem chiΛΛModel_ref (g : ℝ → ℝ) (χref Zst : ℝ) (h0 : 0 < Zst) (h1 : Zst < 1)
    (hg : g 1 = 1) : chiΛΛModel g χref Zst Zst (1 / 2) = χref := by
  unfold chiΛΛModel
  rw [zmap_Zst Zst h0 h1, show (2 : ℝ) * (1 / 2) = 1 by norm_num, hg]
  ring

/-- **Eq. (64).** If `g ≤ g 1` everywhere (true for `exp[−2 (erfc⁻¹ x)²]`), then for fixed
`Λ` the model is largest at `Z = Z_st`. -/
theorem chiΛΛModel_le_at_Zst (g : ℝ → ℝ) (χref Zst Z lam : ℝ) (h0 : 0 < Zst) (h1 : Zst < 1)
    (hχ : 0 ≤ χref) (hmax : ∀ x, g x ≤ g 1) (hpos : 0 ≤ g (2 * lam)) :
    chiΛΛModel g χref Zst Z lam ≤ chiΛΛModel g χref Zst Zst lam := by
  unfold chiΛΛModel
  rw [zmap_Zst Zst h0 h1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax _) hχ) hpos

/-! ### Nguyen et al. (2010), Eq. (25): the argument leaves the domain of `erfc⁻¹` -/

/-- **Corrigendum G2 (Nguyen et al. 2010, Eq. (25)).** Their profile
`b(Z) = b_s exp[−2 (erfc⁻¹(Z/Z_s))²]` needs `Z/Z_s < 2`. With `Z_s = 0.1769` (their methane case), the rich flame at
`φ = 2.8` (`Z_R = 0.38`, their Section 3.1) has `Z/Z_s > 2`, outside the range of `erfc`. The
map of Eq. (64) does not have this problem (`zmap_mem`). -/
theorem nguyen25_arg_out_of_range : (2 : ℝ) < 0.38 / 0.1769 := by norm_num

/-- **Corrigendum G2, general form.** With `Z(φ) = φZ_s/(φZ_s + 1 − Z_s)`,
`Z(φ)/Z_s > 2` exactly when `φ(1 − 2Z_s) > 2(1 − Z_s)`. For `Z_s = 0.1769` that is
`φ > 2.55`, which includes the rich cases `φ = 2.8` and `3.5` of the paper. -/
theorem nguyen25_arg_gt_two_iff (φ Zs : ℝ) (h0 : 0 < Zs) (h1 : Zs < 1) (hφ : 0 < φ) :
    2 < φ * Zs / (φ * Zs + 1 - Zs) / Zs ↔ 2 * (1 - Zs) < φ * (1 - 2 * Zs) := by
  have hden : 0 < φ * Zs + 1 - Zs := by nlinarith [mul_pos hφ h0]
  have hZs : Zs ≠ 0 := h0.ne'
  have e : φ * Zs / (φ * Zs + 1 - Zs) / Zs = φ / (φ * Zs + 1 - Zs) := by
    linear_combination (φ / (φ * Zs + 1 - Zs)) * mul_inv_cancel₀ hZs
  rw [e]
  have hinv := mul_inv_cancel₀ hden.ne'
  have hi : 0 < (φ * Zs + 1 - Zs)⁻¹ := inv_pos.mpr hden
  have e2 : φ / (φ * Zs + 1 - Zs) * (φ * Zs + 1 - Zs) = φ := by
    linear_combination φ * hinv
  constructor
  · intro h
    have h3 := mul_lt_mul_of_pos_right h hden
    linarith
  · intro h
    have h3 : 2 * (φ * Zs + 1 - Zs) * (φ * Zs + 1 - Zs)⁻¹ < φ * (φ * Zs + 1 - Zs)⁻¹ :=
      mul_lt_mul_of_pos_right (by linarith) hi
    have e3 : 2 * (φ * Zs + 1 - Zs) * (φ * Zs + 1 - Zs)⁻¹ = 2 := by
      linear_combination 2 * hinv
    have e4 : φ * (φ * Zs + 1 - Zs)⁻¹ = φ / (φ * Zs + 1 - Zs) := by ring
    linarith

/-- The two rich cases of Nguyen et al. (`φ = 2.8` and `φ = 3.5`, `Z_s = 0.1769`) both put the
argument of `erfc⁻¹` above `2`. -/
theorem nguyen25_rich_cases :
    2 * (1 - (0.1769 : ℝ)) < 2.8 * (1 - 2 * 0.1769) ∧
    2 * (1 - (0.1769 : ℝ)) < 3.5 * (1 - 2 * 0.1769) := by
  constructor <;> norm_num

/-! ### Eq. (65): the cross-dissipation rate -/

/-- **Eq. (65), exact form.** At a point with nonzero gradients and `D > 0`,
`χ_ZΛ = (χ_ZZ χ_ΛΛ)^{1/2} n_Z·n_Λ`, where `n_Z·n_Λ = ∇Z·∇Λ/(|∇Z||∇Λ|)`. -/
theorem eq65_exact (f : Flow) (Z Λ : PJet) (hD : 0 < f.D) (hZ : 0 < PJet.dot Z Z)
    (hΛ : 0 < PJet.dot Λ Λ) :
    f.chi Z Λ = Real.sqrt (f.chi Z Z * f.chi Λ Λ)
      * (PJet.dot Z Λ / (Real.sqrt (PJet.dot Z Z) * Real.sqrt (PJet.dot Λ Λ))) := by
  have ha := Real.sq_sqrt hZ.le
  have hb := Real.sq_sqrt hΛ.le
  have h1 : f.chi Z Z * f.chi Λ Λ
      = (2 * f.D * (Real.sqrt (PJet.dot Z Z) * Real.sqrt (PJet.dot Λ Λ))) ^ 2 := by
    simp only [Flow.chi]
    linear_combination (-4 * f.D ^ 2 * Real.sqrt (PJet.dot Λ Λ) ^ 2) * ha
      + (-4 * f.D ^ 2 * PJet.dot Z Z) * hb
  have hnn : 0 ≤ 2 * f.D * (Real.sqrt (PJet.dot Z Z) * Real.sqrt (PJet.dot Λ Λ)) :=
    mul_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs : Real.sqrt (PJet.dot Z Z) * Real.sqrt (PJet.dot Λ Λ) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hZ).ne' (Real.sqrt_pos.mpr hΛ).ne'
  have hinv := mul_inv_cancel₀ hs
  rw [h1, Real.sqrt_sq hnn]
  simp only [Flow.chi]
  linear_combination (-(2 * f.D * PJet.dot Z Λ)) * hinv

/-- **Eq. (65), realizability.** With `P = χ_ZZ χ_ΛΛ > 0`, the modeled cross-dissipation rate
`P^{1/2} a` satisfies the Cauchy–Schwarz bound `χ_ZΛ² ≤ χ_ZZ χ_ΛΛ` (`Flow.chi_sq_le`) exactly
when `a² ≤ 1`. The constant `n_Z·n_Λ` given to PDRs must therefore lie in `[−1, 1]`. -/
theorem eq65_realizable_iff (P a : ℝ) (hP : 0 < P) :
    (Real.sqrt P * a) ^ 2 ≤ P ↔ a ^ 2 ≤ 1 := by
  have h : (Real.sqrt P * a) ^ 2 = P * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hP.le]
  rw [h]
  constructor
  · intro h1
    by_contra h2
    push_neg at h2
    have h3 : P * 1 < P * a ^ 2 := mul_lt_mul_of_pos_left h2 hP
    linarith
  · intro h1
    have h3 : P * a ^ 2 ≤ P * 1 := mul_le_mul_of_nonneg_left h1 hP.le
    linarith

end Mueller2020

end PDRM
