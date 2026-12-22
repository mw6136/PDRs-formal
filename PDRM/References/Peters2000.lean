import PDRM.Basic

/-!
# Effective Lewis numbers (Peters 2000)

Equation numbers refer to N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000).

The file treats the premixed flamelet equations (2.278)–(2.292) of Sections 2.13–2.14 and
their nonpremixed counterparts (3.147)–(3.154) of Section 3.12:

* Corrigendum item P1: combining (2.278) and (2.285) with (2.289)–(2.291) gives the mixing
  coefficient `ρχ/(2 L̂e_i)`; (2.292) prints `ρχ/L̂e_i`.
* Corrigendum item P2: the filtered mixture fraction diffuses with `D̂ + D`, not `D̂ + D_i`
  (3.147); the relative difference is `(D_i − D)/(D̂ + D)`.
* The effective Lewis number of (2.291)/(3.153): with Peters' `χ̂ = 2D̂|∇Ĝ|²` ((2.289),
  (3.152)) the turbulent branch `D̂/(D̂ + D_i)` is exact, and it assigns `L̂e_i < 1` to a
  unity-Lewis species only because `χ̂` omits the molecular diffusivity. With
  `χ̂ = 2(D̂ + D)|∇Ĝ|²` instead, the single expression `L̂e_i = (D̂ + D)/(D̂ + D_i)` (`effLe`)
  covers both regions: it equals the molecular branch at `D̂ = 0` and gives `L̂e_i = 1` to a
  unity-Lewis species. This is a remark on the definition, not an error (see the remark on
  (2.291) and (3.153) in the corrigendum).

## Main results

* `P1_reaction_zone`, `P1_outside` — with (2.289) and (2.291), the coefficient of (2.278) in
  the thin reaction zone and the coefficient of (2.285) outside it are both `ρχ/(2 L̂e_i)`,
  so (2.290) holds with the factor 2 (corrigendum item P1).
* `P1_printed_differs` — the printed coefficient of (2.292), `ρχ/L̂e_i`, is twice that value
  whenever `ρχ ≠ 0` (corrigendum item P1).
* `P2_relative_difference` — the diffusivity `D̂ + D_i` of (3.147) differs from `D̂ + D` by the
  relative amount `(D_i − D)/(D̂ + D)` (corrigendum item P2).
* `effLe`, `turbBranch` — the single expression `L̂e_i = (D̂ + D)/(D̂ + D_i)` and the turbulent
  branch `D̂/(D̂ + D_i)` of (2.291) and (3.153).
* `effLe_laminar`, `effLe_unity` — `effLe` gives the molecular value `D/D_i` of (2.291) for
  `D̂ = 0`, and `L̂e_i = 1` to a unity-Lewis species for every `D̂`.
* `turbBranch_lt_one` — the turbulent branch gives a unity-Lewis species `L̂e_i < 1` whenever
  `D̂` is finite.
* `effLe_sub_turbBranch`, `effLe_sub_one` — the two expressions differ by `D/(D̂ + D_i)`,
  which vanishes only as `D̂ → ∞`, and `L̂e_i − 1 = (D − D_i)/(D̂ + D_i)`.
-/

noncomputable section

namespace PDRM

namespace Peters2000

/-! ### Corrigendum item P1: the factor `1/2` in (2.292) -/

/-- **Corrigendum P1, thin reaction zone.** The diffusion coefficient of (2.278) in `G`-space is
`ρ D_i σ²`. With `χ = 2Dσ²` (2.289) and `L̂e_i = D/D_i` (2.291, stated as `L̂e_i D_i = D`),
it equals `ρχ/(2 L̂e_i)`. -/
theorem P1_reaction_zone (ρ D Di σ Le : ℝ) (hLe0 : Le ≠ 0) (hLe : Le * Di = D) :
    ρ * Di * σ ^ 2 = ρ * (2 * D * σ ^ 2) / (2 * Le) := by
  linear_combination (-(ρ * Di * σ ^ 2)) * mul_inv_cancel₀ hLe0 + ρ * σ ^ 2 * Le⁻¹ * hLe

/-- **Corrigendum P1, outside the reaction zone.** In (2.285) the coefficient is
`ρ (D̂ + D_i)|∇Ĝ|²`. With `χ = 2D̂|∇Ĝ|²` (2.289) and `L̂e_i = D̂/(D̂ + D_i)` (2.291), (2.290)
holds with the factor 2: `(D̂ + D_i)|∇Ĝ|² = χ/(2 L̂e_i)`. `g` is `|∇Ĝ|²`. -/
theorem P1_outside (Dh Di g χ Le : ℝ) (hLe0 : Le ≠ 0) (hχ : χ = 2 * Dh * g)
    (hLe : Le * (Dh + Di) = Dh) : (Dh + Di) * g = χ / (2 * Le) := by
  linear_combination (-((Dh + Di) * g)) * mul_inv_cancel₀ hLe0 + g * Le⁻¹ * hLe
    - (1 / 2) * Le⁻¹ * hχ

/-- **Corrigendum P1, printed form.** The printed coefficient of (2.292), `ρχ/L̂e_i`, is twice
the coefficient that (2.278) and (2.285)–(2.290) give, whenever `ρχ ≠ 0`. -/
theorem P1_printed_differs (ρ χ Le : ℝ) (hρχ : ρ * χ ≠ 0) (hLe : Le ≠ 0) :
    ρ * χ / Le ≠ ρ * χ / (2 * Le) := by
  intro h
  have h2 : ρ * χ / (2 * Le) = 0 := by linear_combination h
  rcases div_eq_zero_iff.mp h2 with h3 | h3
  · exact hρχ h3
  · exact hLe (by linarith)

/-! ### Corrigendum item P2: the diffusivity in (3.147) -/

/-- **Corrigendum P2.** Giving the filtered mixture fraction the diffusivity `D̂ + D_i` (3.147)
instead of its own `D̂ + D` changes it by the relative amount `(D_i − D)/(D̂ + D)`, negligible
where `D̂ ≫ D, D_i` (where (3.153) is used). -/
theorem P2_relative_difference (Dh D Di : ℝ) (h : Dh + D ≠ 0) :
    (Dh + Di) / (Dh + D) - 1 = (Di - D) / (Dh + D) := by
  linear_combination mul_inv_cancel₀ h

/-! ### The effective Lewis number of (2.291) and (3.153) -/

/-- The effective Lewis number `L̂e_i = (D̂ + D)/(D̂ + D_i)`, which equals the molecular branch
of (2.291) and (3.153) at `D̂ = 0` and agrees with the turbulent branch as `D̂ → ∞`; it
presupposes `χ̂ = 2(D̂ + D)|∇Ĝ|²`. -/
def effLe (Dh D Di : ℝ) : ℝ := (Dh + D) / (Dh + Di)

/-- The turbulent branch of (2.291) and (3.153), `D̂/(D̂ + D_i)`. -/
def turbBranch (Dh Di : ℝ) : ℝ := Dh / (Dh + Di)

/-- **Effective Lewis number, thin reaction zone.** In the thin reaction zone (`D̂ = 0`),
`effLe` gives the molecular value `D/D_i` of (2.291). -/
theorem effLe_laminar (D Di : ℝ) : effLe 0 D Di = D / Di := by
  unfold effLe
  simp

/-- **Effective Lewis number, unity-Lewis species.** `effLe` gives `L̂e_i = 1` to a
unity-Lewis species (`D_i = D`) for every `D̂`. -/
theorem effLe_unity (Dh D : ℝ) (h : Dh + D ≠ 0) : effLe Dh D D = 1 := by
  unfold effLe
  exact div_self h

/-- **Turbulent branch, unity-Lewis species.** The turbulent branch gives a unity-Lewis
species `L̂e_i < 1` whenever `D̂` is finite. -/
theorem turbBranch_lt_one (Dh Di : ℝ) (hDh : 0 < Dh) (hDi : 0 < Di) :
    turbBranch Dh Di < 1 := by
  have hpos : 0 < Dh + Di := by linarith
  unfold turbBranch
  rw [div_lt_one hpos]
  linarith

/-- **Effective Lewis number and turbulent branch.** The turbulent branch is `effLe` without
`D` in the numerator:
`(D̂ + D)/(D̂ + D_i) − D̂/(D̂ + D_i) = D/(D̂ + D_i)`, which vanishes only as `D̂ → ∞`. -/
theorem effLe_sub_turbBranch (Dh D Di : ℝ) :
    effLe Dh D Di - turbBranch Dh Di = D / (Dh + Di) := by
  unfold effLe turbBranch
  ring

/-- **Effective Lewis number, large `D̂`.** `effLe` tends to unity as `D̂` grows:
`L̂e_i − 1 = (D − D_i)/(D̂ + D_i)`. -/
theorem effLe_sub_one (Dh D Di : ℝ) (h : Dh + Di ≠ 0) :
    effLe Dh D Di - 1 = (D - Di) / (Dh + Di) := by
  unfold effLe
  linear_combination mul_inv_cancel₀ h

end Peters2000

end PDRM
