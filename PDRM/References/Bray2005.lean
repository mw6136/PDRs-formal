import PDRM.Mueller2020.Equilibrium

/-!
# The progress variable in partially premixed combustion (Bray, Domingo & Vervisch 2005)

Equation numbers refer to K. Bray, P. Domingo, L. Vervisch, Combust. Flame 141 (2005) 431–437.

The file shows:

* Eq. (5): the cross term needs a factor 2 (their Eq. (11) has it);
* the source below Eq. (12) needs a minus sign, `ω̇_c = −ω̇_F/(Y_F0 Z − Y_F^Eq)`;
* Eqs. (10)–(12) are Mueller's Eq. (16) with `Y_{R,u} = Y_F0 Z` and `χ = 2χ^B`. Because the
  unburned fuel profile is linear in `Z`, this is the case in which Mueller's printed (16)
  is exact (see the remark on (M16) in the corrigendum).

## Main results

* `eq5_operator` — the mixing terms in Bray's convention, with a factor 2 on the cross term,
  Eq. (5).
* `eq5` — the corrected Eq. (5), from the mixture-fraction equation (1) and the species
  equation (2) with `Y_i = Y(c, Z)` (corrigendum item B1).
* `eq5_printed_iff`, `eq5_cross_term_nonzero` — Eq. (5) as printed holds exactly when the
  cross term vanishes, which it does not in general (corrigendum item B1).
* `eq9_dYdc`, `source_sign` — for the progress variable of Eq. (9),
  `∂Y_F/∂c = −(Y_F0 Z − Y_F^Eq)`, so the printed source `ω̇_F/(Y_F0 Z − Y_F^Eq)` has the wrong
  sign whenever `ω̇_F ≠ 0` (corrigendum item B2).
* `eq10_eq_mueller16` — Eqs. (10)–(12) are Mueller's (16) with the reference of Eq. (9) and
  `χ = 2χ^B`.

## Notation

Bray et al. define dissipation rates without the factor 2, `χ^B = D ∇·∇`, so `χ^B = χ/2` in
Mueller's convention.

## References

* K. Bray, P. Domingo, L. Vervisch, *Role of the progress variable in models for partially
  premixed turbulent combustion*, Combust. Flame 141 (2005) 431–437.
-/

noncomputable section

namespace PDRM

namespace Bray2005

open Mueller2020

/-- **Eq. (5), mixing terms in Bray's convention.** The manifold operator is
`ρχ_c^B Y_cc + ρχ_Z^B Y_ZZ + 2ρχ_{Z,c}^B Y_cZ`, with a factor 2 on the cross term. -/
theorem eq5_operator (f : Flow) (Z c : PJet) (Y : MJet) :
    (f.mix Z c).L Y = Y.ΛΛ * (f.ρ * (f.D * PJet.dot c c)) + Y.ZZ * (f.ρ * (f.D * PJet.dot Z Z))
      + 2 * (Y.ZΛ * (f.ρ * (f.D * PJet.dot Z c))) := by
  simp only [Flow.mix, Flow.chi, Mix.L]
  ring

/-- **Eq. (5), corrected.** From the mixture-fraction equation (1) and the species equation
(2) with `Y_i = Y(c, Z)`:
`Y_c [ρ ∂c/∂t + ρu·∇c − ∇·(ρD∇c)] = ω̇ + Y_cc ρχ_c^B + Y_ZZ ρχ_Z^B + 2 Y_cZ ρχ_{Z,c}^B`. -/
theorem eq5 (f : Flow) (Z c : PJet) (Y : MJet) (w : ℝ)
    (hY : f.adv (Y.comp Z c) = f.diff (Y.comp Z c) + w) (hZ : f.adv Z = f.diff Z) :
    Y.Λ * (f.adv c - f.diff c) = w + Y.ΛΛ * (f.ρ * (f.D * PJet.dot c c))
      + Y.ZZ * (f.ρ * (f.D * PJet.dot Z Z)) + 2 * (Y.ZΛ * (f.ρ * (f.D * PJet.dot Z c))) := by
  have h := eq6 f Z c Y w hY hZ
  rw [eq5_operator] at h
  linear_combination h

/-- **Eq. (5) as printed** (cross term without the factor 2) holds exactly when the cross
term vanishes. -/
theorem eq5_printed_iff (f : Flow) (Z c : PJet) (Y : MJet) (w : ℝ)
    (hY : f.adv (Y.comp Z c) = f.diff (Y.comp Z c) + w) (hZ : f.adv Z = f.diff Z) :
    Y.Λ * (f.adv c - f.diff c) = w + Y.ΛΛ * (f.ρ * (f.D * PJet.dot c c))
        + Y.ZZ * (f.ρ * (f.D * PJet.dot Z Z)) + Y.ZΛ * (f.ρ * (f.D * PJet.dot Z c))
      ↔ Y.ZΛ * (f.ρ * (f.D * PJet.dot Z c)) = 0 := by
  have h := eq5 f Z c Y w hY hZ
  constructor
  · intro hp
    linear_combination hp - h
  · intro hx
    linear_combination h + hx

/-- The cross term is not zero in general: aligned unit gradients, `ρ = D = 1`, and
`∂²Y/∂c∂Z = 1`. -/
theorem eq5_cross_term_nonzero :
    ∃ (f : Flow) (Z c : PJet) (Y : MJet), Y.ZΛ * (f.ρ * (f.D * PJet.dot Z c)) ≠ 0 :=
  ⟨⟨1, 1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 1, 0⟩, by norm_num [PJet.dot]⟩

/-- **Eq. (9).** Bray's progress variable is Mueller's linear reference with the
equilibrium fuel mass fraction `Y_F^Eq` and the unburned value `Y_F0 Z`; its `c`-derivative
is `∂Y_F/∂c = Y_F^Eq − Y_F0 Z = −(Y_F0 Z − Y_F^Eq)`. -/
theorem eq9_dYdc (c YF0 Zv yeq yeq' yeq'' : ℝ) :
    (linRef c yeq yeq' yeq'' (YF0 * Zv) YF0 0).Λ = -(YF0 * Zv - yeq) := by
  show yeq - YF0 * Zv = -(YF0 * Zv - yeq)
  ring

/-- **Source sign.** The source in (5) is `ω̇_F/(∂Y_F/∂c) = ω̇_F/(−(Y_F0 Z − Y_F^Eq))`. It
differs from the printed `ω̇_F/(Y_F0 Z − Y_F^Eq)` whenever `ω̇_F ≠ 0`. -/
theorem source_sign (wF N : ℝ) (hN : N ≠ 0) (hw : wF ≠ 0) : wF / (-N) ≠ wF / N := by
  intro h
  rw [div_neg] at h
  have h2 : wF / N = 0 := by linarith
  rcases div_eq_zero_iff.mp h2 with h3 | h3
  · exact hw h3
  · exact hN h3

/-- **Eqs. (10)–(12) are Mueller's (16).** With the reference of Eq. (9) and `χ = 2χ^B`, the
source defined by Mueller's (11) is `ω̇_c + A − B`, where
`ω̇_c = −ω̇_F/(Y_F0 Z − Y_F^Eq)`, `A = 2(Y_F0 − dY_F^Eq/dZ)/(Y_F0 Z − Y_F^Eq) ρχ_{Z,c}^B`, and
`B = c/(Y_F0 Z − Y_F^Eq) d²Y_F^Eq/dZ² ρχ_Z^B`. -/
theorem eq10_eq_mueller16 (m : Mix) (c YF0 Zv yeq yeq' yeq'' wF mdotΛ χZB χZcB : ℝ)
    (hN : YF0 * Zv - yeq ≠ 0) (hZZ : m.χZZ = 2 * χZB) (hZc : m.χZΛ = 2 * χZcB)
    (hsrc : (linRef c yeq yeq' yeq'' (YF0 * Zv) YF0 0).Λ * mdotΛ
        = m.L (linRef c yeq yeq' yeq'' (YF0 * Zv) YF0 0) + wF) :
    mdotΛ = -wF / (YF0 * Zv - yeq) + 2 * (YF0 - yeq') / (YF0 * Zv - yeq) * (m.ρ * χZcB)
      - c / (YF0 * Zv - yeq) * yeq'' * (m.ρ * χZB) := by
  have h := eq16_general m c yeq yeq' yeq'' (YF0 * Zv) YF0 0 wF mdotΛ hsrc
  rw [hZZ, hZc] at h
  have hinv := mul_inv_cancel₀ hN
  linear_combination (-(YF0 * Zv - yeq)⁻¹) * h - mdotΛ * hinv

end Bray2005

end PDRM
