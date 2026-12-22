import PDRM.Basic

/-!
# Conventional progress variable (Novoselov, Perry & Mueller 2021, Section 2.1)

Equation numbers refer to A. G. Novoselov, B. A. Perry, M. E. Mueller,
Combust. Flame 231 (2021) 111475.

Eq. (7) is Mueller's Eq. (13) (see `PDRM.Mueller2020.eq13`). The file contains:

* the Gram–Schmidt direction of Eqs. (11)–(12), its orthogonality, and Eq. (16);
* the geometric total derivative (15) and its partial-derivative form (17), the second total
  derivative, and Eq. (19);
* the equivalence of the Scholtissek et al. form (13)/(18) and the Nguyen et al. form (7);
* the non-orthogonal projection (22).

## Main results

* `perp`, `perp_orthogonal` — the orthogonalized progress-variable gradient
  `∇C_⊥ = ∇C − b ∇Z`, orthogonal to `∇Z` when `b = χ_ZC/χ_ZZ`, Eqs. (11)–(12).
* `eq16`, `eq16_ratio` — the cross-dissipation rate is absorbed into the dissipation rate of
  the orthogonalized progress variable, `χ_{C⊥C⊥} = χ_CC − (χ_ZC/χ_ZZ)² χ_ZZ`, Eq. (16).
* `eq15_eq17`, `eq17_ratio` — the geometric total derivative `dY/dZ = ∇Z·∇Y/|∇Z|²` of
  `Y = F(Z, C)` equals `∂F/∂Z + (χ_ZC/χ_ZZ) ∂F/∂C`, Eqs. (15) and (17).
* `second_total` — the second total derivative
  `d²F/dZ² = F_ZZ + 2b F_ZC + b² F_CC + (db/dZ) F_C`, used in Eqs. (13) and (18).
* `eq19` — for the progress variable itself, `d²C/dZ² = d/dZ (χ_ZC/χ_ZZ)`, Eq. (19).
* `eq13_eq18`, `eq18_iff_eq7` — the Scholtissek et al. form (13), with (14), (16), and the
  second total derivative, gives Eq. (18), which holds exactly when the Nguyen et al.
  form (7) does.
* `scholtissek22_eq_eq14` — the modified source of Scholtissek et al. (2020), their Eq. (22),
  is Eq. (14).
* `eq22` — the bracketed coefficients of the non-orthogonal projection recover the
  components, so the projection reproduces the vector, Eq. (22).

## Implementation notes

The progress variable `C` plays the role of the second manifold coordinate, so the field `Λ`
of `MJet` holds `∂/∂C` here, and `PJet`s `Z`, `C` carry the gradients.

## References

* A. G. Novoselov, B. A. Perry, M. E. Mueller, *Two-dimensional manifold equations for
  multi-modal turbulent combustion: Nonpremixed combustion limit and scalar dissipation
  rates*, Combust. Flame 231 (2021) 111475.
-/

noncomputable section

namespace PDRM

namespace Novoselov2021

/-! ### The orthogonalized progress-variable gradient: Eqs. (11), (12), and (16) -/

/-- Gradient of the orthogonalized progress variable, `∇C_⊥ = ∇C − b ∇Z` (Eqs. 11–12, before
normalization), as a `PJet` whose time and second-derivative entries are unused. -/
def perp (Z C : PJet) (b : ℝ) : PJet :=
  ⟨0, 0, C.x1 - b * Z.x1, C.x2 - b * Z.x2, C.x3 - b * Z.x3, 0, 0, 0⟩

/-- **Eq. (12).** With `b = χ_ZC/χ_ZZ` (stated as `b χ_ZZ = χ_ZC`), the direction `∇C_⊥` is
orthogonal to `∇Z` (in the sense `2D ∇C_⊥·∇Z = 0`). -/
theorem perp_orthogonal (f : Flow) (Z C : PJet) (b : ℝ) (hb : b * f.chi Z Z = f.chi Z C) :
    f.chi (perp Z C b) Z = 0 := by
  simp only [Flow.chi, PJet.dot, perp] at hb ⊢
  linear_combination (-1 : ℝ) * hb

/-- **Eq. (16).** `χ_{C⊥C⊥} = χ_CC − (χ_ZC/χ_ZZ)² χ_ZZ`: the cross-dissipation rate is absorbed
into the dissipation rate of the orthogonalized progress variable. -/
theorem eq16 (f : Flow) (Z C : PJet) (b : ℝ) (hb : b * f.chi Z Z = f.chi Z C) :
    f.chi (perp Z C b) (perp Z C b) = f.chi C C - b ^ 2 * f.chi Z Z := by
  simp only [Flow.chi, PJet.dot, perp] at hb ⊢
  linear_combination 2 * b * hb

/-- **Eq. (16), with the ratio written out.** If `χ_ZZ ≠ 0`, then
`χ_{C⊥C⊥} = χ_CC − (χ_ZC/χ_ZZ)² χ_ZZ = χ_CC − χ_ZC²/χ_ZZ`. -/
theorem eq16_ratio (f : Flow) (Z C : PJet) (hZZ : f.chi Z Z ≠ 0) :
    f.chi (perp Z C (f.chi Z C / f.chi Z Z)) (perp Z C (f.chi Z C / f.chi Z Z))
      = f.chi C C - (f.chi Z C / f.chi Z Z) ^ 2 * f.chi Z Z := by
  exact eq16 f Z C _ (by linear_combination f.chi Z C * inv_mul_cancel₀ hZZ)

/-! ### Total derivative in mixture fraction: Eqs. (15), (17), and (19) -/

/-- **Eqs. (15) and (17).** The geometric total derivative `dY/dZ = ∇Z·∇Y/|∇Z|²` of a field
`Y = F(Z, C)` equals `∂F/∂Z + (∇Z·∇C/|∇Z|²) ∂F/∂C`. -/
theorem eq15_eq17 (Z C : PJet) (F : MJet) (hZ : PJet.dot Z Z ≠ 0) :
    PJet.dot Z (F.comp Z C) / PJet.dot Z Z = F.Z + PJet.dot Z C / PJet.dot Z Z * F.Λ := by
  have h : PJet.dot Z (F.comp Z C) = F.Z * PJet.dot Z Z + F.Λ * PJet.dot Z C := by
    simp only [PJet.dot, MJet.comp]
    ring
  have hinv := mul_inv_cancel₀ hZ
  rw [h]
  linear_combination F.Z * hinv

/-- **Eq. (17).** The coefficient in (17): `∇Z·∇C/|∇Z|² = χ_ZC/χ_ZZ` when `D ≠ 0`. -/
theorem eq17_ratio (f : Flow) (Z C : PJet) (hD : f.D ≠ 0) :
    PJet.dot Z C / PJet.dot Z Z = f.chi Z C / f.chi Z Z := by
  simp only [Flow.chi]
  linear_combination (-(PJet.dot Z C / PJet.dot Z Z)) * mul_inv_cancel₀ hD

/-- **Second total derivative (used in Eqs. 13 and 18).** Write `b` for the field
`∇Z·∇C/|∇Z|²`, `gb` for its gradient, and `g = ∂F/∂Z + b ∂F/∂C` for `dF/dZ` (Eq. 17). By the
product and chain rules, `∇g = F_ZZ ∇Z + F_ZC ∇C + F_C ∇b + b (F_ZC ∇Z + F_CC ∇C)`
(hypotheses `hg1`–`hg3`). Then
`d²F/dZ² = ∇Z·∇g/|∇Z|² = F_ZZ + 2b F_ZC + b² F_CC + (db/dZ) F_C`, with
`db/dZ = ∇Z·∇b/|∇Z|²`. -/
theorem second_total (Z C gb g : PJet) (F : MJet) (b : ℝ) (hZ : PJet.dot Z Z ≠ 0)
    (hb : b * PJet.dot Z Z = PJet.dot Z C)
    (hg1 : g.x1 = F.ZZ * Z.x1 + F.ZΛ * C.x1 + F.Λ * gb.x1 + b * (F.ZΛ * Z.x1 + F.ΛΛ * C.x1))
    (hg2 : g.x2 = F.ZZ * Z.x2 + F.ZΛ * C.x2 + F.Λ * gb.x2 + b * (F.ZΛ * Z.x2 + F.ΛΛ * C.x2))
    (hg3 : g.x3 = F.ZZ * Z.x3 + F.ZΛ * C.x3 + F.Λ * gb.x3 + b * (F.ZΛ * Z.x3 + F.ΛΛ * C.x3)) :
    PJet.dot Z g / PJet.dot Z Z
      = F.ZZ + 2 * b * F.ZΛ + b ^ 2 * F.ΛΛ + PJet.dot Z gb / PJet.dot Z Z * F.Λ := by
  have hinv := mul_inv_cancel₀ hZ
  have h : PJet.dot Z g = (F.ZZ + b * F.ZΛ) * PJet.dot Z Z + (F.ZΛ + b * F.ΛΛ) * PJet.dot Z C
      + F.Λ * PJet.dot Z gb := by
    simp only [PJet.dot]
    rw [hg1, hg2, hg3]
    ring
  rw [h]
  linear_combination (F.ZZ + 2 * b * F.ZΛ + b ^ 2 * F.ΛΛ) * hinv
    - (F.ZΛ + b * F.ΛΛ) * (PJet.dot Z Z)⁻¹ * hb

/-- **Eq. (19).** For the progress variable itself (`F = C`: `∂F/∂C = 1`, all other partial
derivatives zero), the first total derivative is `b` and the second is `db/dZ`:
`d²C/dZ² = d/dZ (χ_ZC/χ_ZZ)`. -/
theorem eq19 (Z C gb g : PJet) (b : ℝ) (hZ : PJet.dot Z Z ≠ 0)
    (hb : b * PJet.dot Z Z = PJet.dot Z C)
    (hg1 : g.x1 = gb.x1) (hg2 : g.x2 = gb.x2) (hg3 : g.x3 = gb.x3) :
    PJet.dot Z g / PJet.dot Z Z = PJet.dot Z gb / PJet.dot Z Z := by
  have h := second_total Z C gb g ⟨0, 0, 1, 0, 0, 0⟩ b hZ hb
    (show g.x1 = 0 * Z.x1 + 0 * C.x1 + 1 * gb.x1 + b * (0 * Z.x1 + 0 * C.x1) by
      rw [hg1]; ring)
    (show g.x2 = 0 * Z.x2 + 0 * C.x2 + 1 * gb.x2 + b * (0 * Z.x2 + 0 * C.x2) by
      rw [hg2]; ring)
    (show g.x3 = 0 * Z.x3 + 0 * C.x3 + 1 * gb.x3 + b * (0 * Z.x3 + 0 * C.x3) by
      rw [hg3]; ring)
  simp only at h
  rw [h]
  ring

/-! ### The Scholtissek et al. form and the Nguyen et al. form: Eqs. (13), (14), (18), (7) -/

/-- **Eqs. (18) and (7) are the same equation.** Eq. (18) is Eq. (13), the form of Scholtissek
et al. (their Eq. (27)), with the modified source (14), the total derivatives (17) and (19),
and the orthogonalized
dissipation rate (16) written out: `b = χ_ZC/χ_ZZ` (as `b χ_ZZ = χ_ZC`), `b' = d²C/dZ²`.
It holds exactly when Eq. (7), the form of Nguyen et al. (their Eq. (21), steady, with unity
Lewis numbers), holds. -/
theorem eq18_iff_eq7 (ρ χZZ χZC χCC b b' mC mk : ℝ) (Y : MJet) (hb : b * χZZ = χZC) :
    Y.Λ * (ρ * χZZ / 2 * b' + mC)
        = ρ * χZZ / 2 * (Y.ZZ + 2 * b * Y.ZΛ + b ^ 2 * Y.ΛΛ + b' * Y.Λ)
          + (ρ * χCC / 2 - b ^ 2 * (ρ * χZZ / 2)) * Y.ΛΛ + mk
      ↔ Y.Λ * mC = ρ * χZZ / 2 * Y.ZZ + ρ * χZC * Y.ZΛ + ρ * χCC / 2 * Y.ΛΛ + mk := by
  constructor
  · intro h
    linear_combination h + ρ * Y.ZΛ * hb
  · intro h
    linear_combination h - ρ * Y.ZΛ * hb

/-- **Eq. (13) gives Eq. (18).** Eq. (13), `∂Y/∂C ṁ_{C⊥} = (ρχ_ZZ/2) d²Y/dZ²
+ (ρχ_{C⊥C⊥}/2) ∂²Y/∂C² + ṁ_k`, with (14) `ṁ_{C⊥} = ṁ_C + (ρχ_ZZ/2) d²C/dZ²`, the second
total derivative, and (16), is Eq. (18). -/
theorem eq13_eq18 (ρ χZZ χCC χperp b b' mC mperp mk d2Y : ℝ) (Y : MJet)
    (h14 : mperp = mC + ρ * χZZ / 2 * b')
    (hd2 : d2Y = Y.ZZ + 2 * b * Y.ZΛ + b ^ 2 * Y.ΛΛ + b' * Y.Λ)
    (h16 : χperp = χCC - b ^ 2 * χZZ)
    (h13 : Y.Λ * mperp = ρ * χZZ / 2 * d2Y + ρ * χperp / 2 * Y.ΛΛ + mk) :
    Y.Λ * (ρ * χZZ / 2 * b' + mC)
      = ρ * χZZ / 2 * (Y.ZZ + 2 * b * Y.ZΛ + b ^ 2 * Y.ΛΛ + b' * Y.Λ)
        + (ρ * χCC / 2 - b ^ 2 * (ρ * χZZ / 2)) * Y.ΛΛ + mk := by
  rw [h14, hd2, h16] at h13
  linear_combination h13

/-- **Scholtissek et al. (2020), Eq. (22), is Eq. (14).** Their modified source
`ρD|∇Z|² ∂²Y_c/∂Z² + ω̇_c` is `(ρχ_ZZ/2) d²C/dZ² + ṁ_C` because `χ_ZZ = 2D|∇Z|²`. -/
theorem scholtissek22_eq_eq14 (f : Flow) (Z : PJet) (d2C mC : ℝ) :
    f.ρ * f.D * PJet.dot Z Z * d2C + mC = f.ρ * f.chi Z Z / 2 * d2C + mC := by
  simp only [Flow.chi]
  ring

/-! ### Non-orthogonal projection: Eq. (22) -/

/-- **Eq. (22).** Let `n₁`, `n₂` be unit vectors with `c = n₁·n₂`, `c² ≠ 1`, and let
`v = a n₁ + b n₂` (any gradient of a function of `Z` and `Λ` lies in their span). The
bracketed coefficients of (22),
`(n₁·v − c n₂·v)/(1 − c²)` and `(n₂·v − c n₁·v)/(1 − c²)`, recover `a` and `b`, so (22)
reproduces `v`. Vectors are stored as the gradient part of a `PJet`. -/
theorem eq22 (n1 n2 : PJet) (a b : ℝ) (h1 : PJet.dot n1 n1 = 1) (h2 : PJet.dot n2 n2 = 1)
    (hc : 1 - PJet.dot n1 n2 ^ 2 ≠ 0) :
    let v : PJet := ⟨0, 0, a * n1.x1 + b * n2.x1, a * n1.x2 + b * n2.x2,
      a * n1.x3 + b * n2.x3, 0, 0, 0⟩
    (PJet.dot n1 v - PJet.dot n1 n2 * PJet.dot n2 v) / (1 - PJet.dot n1 n2 ^ 2) = a ∧
    (PJet.dot n2 v - PJet.dot n1 n2 * PJet.dot n1 v) / (1 - PJet.dot n1 n2 ^ 2) = b := by
  intro v
  have e1 : PJet.dot n1 v = a * PJet.dot n1 n1 + b * PJet.dot n1 n2 := by
    simp only [v, PJet.dot]
    ring
  have e2 : PJet.dot n2 v = a * PJet.dot n1 n2 + b * PJet.dot n2 n2 := by
    simp only [v, PJet.dot]
    ring
  rw [e1, e2, h1, h2]
  constructor
  · rw [div_eq_iff hc]
    ring
  · rw [div_eq_iff hc]
    ring

end Novoselov2021

end PDRM
