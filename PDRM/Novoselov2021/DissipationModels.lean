import PDRM.Mueller2020.DissipationModels

/-!
# Dissipation-rate models (Novoselov, Perry & Mueller 2021, Section 4)

Equation numbers refer to A. G. Novoselov, B. A. Perry, M. E. Mueller,
Combust. Flame 231 (2021) 111475.

The file treats Eqs. (41)–(50). Eq. (41) is Mueller's (63) and Eq. (44) is Mueller's (64)
(see `PDRM.Mueller2020.chiZZModel` and `PDRM.Mueller2020.chiΛΛModel`). It contains:

* the parabolic (42) and offset-beta (43) profiles: normalization at `Z_st`, the parabola as
  the beta profile with `α = β = 2` (footnote 5), and the location of the maxima (`1/2` and
  `2/5 < 1/2`);
* the deconvolution (45) for a discrete subfilter PDF;
* the decay factor `γ` of (46);
* the alignment model (47)–(50): sign pattern, and realizability exactly when `|s| ≤ 1`.

## Main results

* `parabolic`, `betaProfile` — the parabolic profile (42) and the offset beta profile (43),
  the latter with natural-number exponents `a = α − 1`, `b = β − 1`.
* `parabolic_at_Zst`, `betaProfile_at_Zst` — all profiles take the reference value at `Z_st`,
  Eqs. (42)–(43).
* `parabolic_eq_beta22` — the parabolic profile (42) is the beta profile (43) with
  `α = β = 2`, footnote 5.
* `parabola_le`, `beta34_le` — the parabola peaks at `Z = 1/2`, and on `[0, 1]` the shape
  `Z²(1 − Z)³` of the beta profile with `α = 3`, `β = 4` is largest at `Z = 2/5 < 1/2`,
  Eqs. (42)–(43).
* `eq45` — the deconvolution of the reference value, `χ_ΛΛ,ref = χ̃_ΛΛ / Σ f(Λ_i) P̃_i`,
  Eq. (45).
* `eq46_decay` — `γ > 2` makes the profile decay faster away from `Z_st` than the nominal
  profile (44), Eq. (46).
* `alignment` — the alignment model (48) with (49), `a = s tanh(2(Z_st − Z)/δ_Z)`.
* `alignment_sign` — for `s > 0` the gradients are aligned on the lean side and anti-aligned
  on the rich side, Eq. (48).
* `eq47_realizable` — the alignment is a cosine, in the form `χ_ZΛ² ≤ χ_ZZ χ_ΛΛ`
  (Cauchy–Schwarz), Eq. (47).
* `alignment_realizable_iff` — with `δ_Z` a free parameter, the model satisfies `|a| ≤ 1` at
  every `Z ∈ [0, 1]` for every `δ_Z > 0` exactly when `|s| ≤ 1`, Eqs. (48)–(50)
  (corrigendum item N2).
* `eq50_realizable` — with `|s| ≤ 1`, the modeled cross-dissipation rate obeys
  `χ_ZΛ² ≤ χ_ZZ χ_ΛΛ`, Eq. (50).

## Implementation notes

`tanh` is used through `tanh x = (eˣ − e⁻ˣ)/(eˣ + e⁻ˣ)`; only `Real.exp` facts are needed.
-/

noncomputable section

namespace PDRM

namespace Novoselov2021

/-! ### Eqs. (42) and (43) -/

/-- Parabolic profile (42), `χ_ZZ = χ_ZZ,st Z(1 − Z)/(Z_st(1 − Z_st))`. -/
def parabolic (χst Zst Z : ℝ) : ℝ := χst * (Z * (1 - Z)) / (Zst * (1 - Zst))

/-- Offset beta profile (43), `χ_ZZ = χ_ZZ,st Z^{α−1}(1 − Z)^{β−1}/(Z_st^{α−1}(1 − Z_st)^{β−1})`,
with natural-number exponents `a = α − 1`, `b = β − 1`. -/
def betaProfile (a b : ℕ) (χst Zst Z : ℝ) : ℝ :=
  χst * (Z ^ a * (1 - Z) ^ b) / (Zst ^ a * (1 - Zst) ^ b)

/-- **Eqs. (42)–(43).** All profiles take the reference value at `Z_st`. -/
theorem parabolic_at_Zst (χst Zst : ℝ) (h0 : Zst ≠ 0) (h1 : 1 - Zst ≠ 0) :
    parabolic χst Zst Zst = χst := by
  unfold parabolic
  rw [mul_div_assoc, div_self (mul_ne_zero h0 h1), mul_one]

theorem betaProfile_at_Zst (a b : ℕ) (χst Zst : ℝ) (h0 : Zst ≠ 0) (h1 : 1 - Zst ≠ 0) :
    betaProfile a b χst Zst Zst = χst := by
  unfold betaProfile
  rw [mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero a h0) (pow_ne_zero b h1)), mul_one]

/-- **Footnote 5.** The parabolic profile (42) is the beta profile (43) with `α = β = 2`. -/
theorem parabolic_eq_beta22 (χst Zst Z : ℝ) :
    parabolic χst Zst Z = betaProfile 1 1 χst Zst Z := by
  unfold parabolic betaProfile
  simp only [pow_one]

/-- **Eq. (42).** The parabola peaks at `Z = 1/2`: `Z(1 − Z) ≤ 1/4`. -/
theorem parabola_le (Z : ℝ) : Z * (1 - Z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Z - 1 / 2)]

/-- **Eq. (43), `α = 3`, `β = 4`.** The shape `Z²(1 − Z)³` has derivative
`Z(1 − Z)²(2 − 5Z)` (product rule, written out). -/
theorem beta34_derivative (Z : ℝ) :
    2 * Z * (1 - Z) ^ 3 - 3 * Z ^ 2 * (1 - Z) ^ 2 = Z * (1 - Z) ^ 2 * (2 - 5 * Z) := by
  ring

/-- **Eq. (43), `α = 3`, `β = 4`.** On `[0, 1]` the shape `Z²(1 − Z)³` is largest at
`Z = 2/5`, which is below `1/2` as the text says. Certificate:
`108/3125 − Z²(1 − Z)³ = (Z − 2/5)² q(Z)` with `q` a positive combination of the Bernstein
polynomials of degree three. -/
theorem beta34_le (Z : ℝ) (h0 : 0 ≤ Z) (h1 : Z ≤ 1) :
    Z ^ 2 * (1 - Z) ^ 3 ≤ (2 / 5) ^ 2 * (3 / 5) ^ 3 := by
  have a : 0 ≤ 1 - Z := by linarith
  nlinarith [mul_nonneg (sq_nonneg (Z - 2 / 5)) (pow_nonneg a 3),
    mul_nonneg (sq_nonneg (Z - 2 / 5)) (mul_nonneg h0 (pow_nonneg a 2)),
    mul_nonneg (sq_nonneg (Z - 2 / 5)) (mul_nonneg (pow_nonneg h0 2) a),
    mul_nonneg (sq_nonneg (Z - 2 / 5)) (pow_nonneg h0 3)]

/-! ### Eq. (45): deconvolution of the reference value -/

/-- **Eq. (45).** If `χ_ΛΛ = χ_ΛΛ,ref f(Λ)` with no local variation of `χ_ΛΛ,ref`, and the
filtered value is the PDF-weighted sum over `Λ` bins, then
`χ_ΛΛ,ref = χ̃_ΛΛ / Σ f(Λ_i) P̃_i`. (The integral form is the same linearity statement.) -/
theorem eq45 {ι : Type*} (s : Finset ι) (f P : ι → ℝ) (χref χbar : ℝ)
    (hbar : χbar = ∑ i ∈ s, χref * f i * P i) (hden : ∑ i ∈ s, f i * P i ≠ 0) :
    χref = χbar / ∑ i ∈ s, f i * P i := by
  have h : χbar = χref * ∑ i ∈ s, f i * P i := by
    rw [hbar, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [eq_div_iff hden, h]

/-! ### Eq. (46): the decay factor -/

/-- **Eq. (46).** With `u = erfc⁻¹(·)` of the mixture-fraction argument, the factor
`exp(−γ u²)` decreases as `γ` increases, so `γ > 2` makes the profile decay faster away from
`Z_st` than the nominal profile (44) (`γ = 2`). -/
theorem eq46_decay (u γ₁ γ₂ : ℝ) (h : γ₁ ≤ γ₂) :
    Real.exp (-γ₂ * u ^ 2) ≤ Real.exp (-γ₁ * u ^ 2) := by
  rw [Real.exp_le_exp]
  nlinarith [sq_nonneg u]

/-! ### Eqs. (47)–(50): the alignment model -/

/-- `tanh x · (eˣ + e⁻ˣ) = eˣ − e⁻ˣ`, from `tanh = sinh/cosh`, `2 sinh x = eˣ − e⁻ˣ`, and
`2 cosh x = eˣ + e⁻ˣ`. -/
theorem tanh_mul (x : ℝ) :
    Real.tanh x * (Real.exp x + Real.exp (-x)) = Real.exp x - Real.exp (-x) := by
  have hs := Real.sinh_eq x
  have hc := Real.cosh_eq x
  have hinv := mul_inv_cancel₀ (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  linear_combination (-2 * Real.sinh x * (Real.cosh x)⁻¹) * hc + 2 * Real.sinh x * hinv + 2 * hs

/-- `tanh` through exponentials: `tanh x = (eˣ − e⁻ˣ)/(eˣ + e⁻ˣ)`. -/
theorem tanh_eq_exp (x : ℝ) :
    Real.tanh x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
  (eq_div_iff (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne').mpr (tanh_mul x)

/-- `|tanh x| < 1`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  have hp := Real.exp_pos x
  have hq := Real.exp_pos (-x)
  have hden : 0 < Real.exp x + Real.exp (-x) := add_pos hp hq
  have ht := tanh_mul x
  rw [abs_lt]
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : Real.tanh x * (Real.exp x + Real.exp (-x))
        ≤ -1 * (Real.exp x + Real.exp (-x)) := mul_le_mul_of_nonneg_right hc hden.le
    linarith
  · by_contra hc
    push_neg at hc
    have h1 : 1 * (Real.exp x + Real.exp (-x))
        ≤ Real.tanh x * (Real.exp x + Real.exp (-x)) := mul_le_mul_of_nonneg_right hc hden.le
    linarith

/-- `tanh` is positive for positive arguments. -/
theorem tanh_pos (x : ℝ) (hx : 0 < x) : 0 < Real.tanh x := by
  have hden : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  have ht := tanh_mul x
  by_contra hc
  push_neg at hc
  have h1 : Real.tanh x * (Real.exp x + Real.exp (-x)) ≤ 0 * (Real.exp x + Real.exp (-x)) :=
    mul_le_mul_of_nonneg_right hc hden.le
  linarith

/-- `tanh` is negative for negative arguments. -/
theorem tanh_neg_of_neg (x : ℝ) (hx : x < 0) : Real.tanh x < 0 := by
  have hden : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  have hlt : Real.exp x < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  have ht := tanh_mul x
  by_contra hc
  push_neg at hc
  have h1 : 0 * (Real.exp x + Real.exp (-x)) ≤ Real.tanh x * (Real.exp x + Real.exp (-x)) :=
    mul_le_mul_of_nonneg_right hc hden.le
  linarith

/-- For `r > 1` there is an `x > 0` with `r tanh x > 1` (`tanh` comes arbitrarily close
to `1`). -/
theorem exists_tanh_gt (r : ℝ) (hr : 1 < r) : ∃ x : ℝ, 0 < x ∧ 1 < r * Real.tanh x := by
  have hr1 : 0 < r - 1 := by linarith
  have hX0 : 0 < (r + 1) / (r - 1) := div_pos (by linarith) hr1
  refine ⟨(r + 1) / (r - 1), hX0, ?_⟩
  set X := (r + 1) / (r - 1) with hX
  have hXr : X * (r - 1) = r + 1 := by
    rw [hX]
    linear_combination (r + 1) * inv_mul_cancel₀ hr1.ne'
  have hp1 : X + 1 ≤ Real.exp X := by
    have := Real.add_one_le_exp X
    linarith
  have hq0 : 0 < Real.exp (-X) := Real.exp_pos _
  have hpq : Real.exp X * Real.exp (-X) = 1 := by
    rw [← Real.exp_add]
    simp
  have hp_gt1 : 1 < Real.exp X := by linarith
  have hq1 : Real.exp (-X) < 1 := by nlinarith [mul_pos (sub_pos.2 hp_gt1) hq0, hpq]
  have h1 : (X + 1) * (r - 1) ≤ Real.exp X * (r - 1) := mul_le_mul_of_nonneg_right hp1 hr1.le
  have h2 : Real.exp (-X) * (r + 1) < 1 * (r + 1) :=
    mul_lt_mul_of_pos_right hq1 (by linarith)
  have key : Real.exp X + Real.exp (-X) < r * (Real.exp X - Real.exp (-X)) := by
    linarith
  have hden : 0 < Real.exp X + Real.exp (-X) := add_pos (by linarith) hq0
  have ht := tanh_mul X
  have h4 : r * Real.tanh X * (Real.exp X + Real.exp (-X))
      = r * (Real.exp X - Real.exp (-X)) := by linear_combination r * ht
  by_contra hc
  push_neg at hc
  have h3 : r * Real.tanh X * (Real.exp X + Real.exp (-X))
      ≤ 1 * (Real.exp X + Real.exp (-X)) := mul_le_mul_of_nonneg_right hc hden.le
  linarith

/-- The alignment model (48) with (49): `a = s tanh(2(Z_st − Z)/δ_Z)`, `δ_Z = Z_st(1 − Z_st)`
by default, though `δ_Z` is a free parameter in the paper. -/
def alignment (s Zst δ Z : ℝ) : ℝ := s * Real.tanh (2 * (Zst - Z) / δ)

/-- **Eq. (49).** `δ_Z = Z_st(1 − Z_st)` is positive for `0 < Z_st < 1`. -/
theorem deltaZ_pos (Zst : ℝ) (h0 : 0 < Zst) (h1 : Zst < 1) : 0 < Zst * (1 - Zst) :=
  mul_pos h0 (sub_pos.2 h1)

/-- **Eq. (48), sign pattern.** For `s > 0` the gradients are aligned (`a > 0`) on the lean
side and anti-aligned (`a < 0`) on the rich side: "back-supported" on both sides of `Z_st`. -/
theorem alignment_sign (s Zst δ Z : ℝ) (hs : 0 < s) (hδ : 0 < δ) :
    (Z < Zst → 0 < alignment s Zst δ Z) ∧ (Zst < Z → alignment s Zst δ Z < 0) := by
  unfold alignment
  constructor
  · intro hZ
    exact mul_pos hs (tanh_pos _ (div_pos (by linarith) hδ))
  · intro hZ
    exact mul_neg_of_pos_of_neg hs (tanh_neg_of_neg _ (div_neg_of_neg_of_pos (by linarith) hδ))

/-- **Eq. (47).** The alignment is a cosine: `a² ≤ 1` at every point, by Cauchy–Schwarz. In
the form used by (50): `χ_ZΛ² ≤ χ_ZZ χ_ΛΛ` (`PDRM.Flow.chi_sq_le`), and (50) is realizable at a
point exactly when `a² ≤ 1` (`PDRM.Mueller2020.eq65_realizable_iff`). -/
theorem eq47_realizable (f : Flow) (Z Λ : PJet) : (f.chi Z Λ) ^ 2 ≤ f.chi Z Z * f.chi Λ Λ :=
  f.chi_sq_le Z Λ

/-- **Eqs. (48)–(50), realizability (corrigendum item N2).** The modeled alignment must be a cosine,
`|a| ≤ 1`. With the transition thickness `δ_Z` a free parameter, as in the paper, the model
satisfies `|a| ≤ 1` at every `Z ∈ [0, 1]` for every `δ_Z > 0` exactly when `|s| ≤ 1`. The paper
uses `s = 1`, which is admissible; the text, which lets `s` be positive, zero, or negative,
needs this bound. -/
theorem alignment_realizable_iff (s Zst : ℝ) (h0 : 0 < Zst) :
    (∀ δ : ℝ, 0 < δ → ∀ Z : ℝ, 0 ≤ Z → Z ≤ 1 → |alignment s Zst δ Z| ≤ 1) ↔ |s| ≤ 1 := by
  constructor
  · intro h
    by_contra hs
    push_neg at hs
    obtain ⟨x, hx0, hx⟩ := exists_tanh_gt |s| hs
    have hδ : 0 < 2 * Zst / x := div_pos (by linarith) hx0
    have h1 := h (2 * Zst / x) hδ 0 le_rfl zero_le_one
    have harg : 2 * (Zst - 0) / (2 * Zst / x) = x := by
      rw [div_eq_iff hδ.ne']
      linear_combination (-(2 * Zst)) * mul_inv_cancel₀ hx0.ne'
    unfold alignment at h1
    rw [harg, abs_mul] at h1
    have h2 : |s| * Real.tanh x ≤ |s| * |Real.tanh x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    linarith
  · intro hs δ _ Z _ _
    unfold alignment
    rw [abs_mul]
    have ht := abs_tanh_lt_one (2 * (Zst - Z) / δ)
    nlinarith [abs_nonneg s, abs_nonneg (Real.tanh (2 * (Zst - Z) / δ))]

/-- **Eq. (50).** With `|s| ≤ 1`, the modeled cross-dissipation rate
`χ_ZΛ = a (χ_ZZ χ_ΛΛ)^{1/2}` obeys `χ_ZΛ² ≤ χ_ZZ χ_ΛΛ` for any `χ_ZZ χ_ΛΛ ≥ 0`. -/
theorem eq50_realizable (s Zst δ Z P : ℝ) (hs : |s| ≤ 1) (hP : 0 ≤ P) :
    (alignment s Zst δ Z * Real.sqrt P) ^ 2 ≤ P := by
  have ha : |alignment s Zst δ Z| ≤ 1 := by
    unfold alignment
    rw [abs_mul]
    have ht := abs_tanh_lt_one (2 * (Zst - Z) / δ)
    nlinarith [abs_nonneg s, abs_nonneg (Real.tanh (2 * (Zst - Z) / δ))]
  have ha2 : alignment s Zst δ Z ^ 2 ≤ 1 := by
    have h := abs_nonneg (alignment s Zst δ Z)
    have hsq : alignment s Zst δ Z ^ 2 = |alignment s Zst δ Z| ^ 2 := (sq_abs _).symm
    rw [hsq]
    nlinarith
  rw [mul_pow, Real.sq_sqrt hP]
  nlinarith

end Novoselov2021

end PDRM
