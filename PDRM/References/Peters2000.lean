import PDRM.Basic

/-!
# Peters (2000): effective Lewis numbers (errata P1–P3)

N. Peters, *Turbulent Combustion*, Cambridge University Press (2000). Equation numbers refer
to that book: the premixed flamelet equations (2.278)–(2.292) of Sections 2.13–2.14 and their
nonpremixed counterparts (3.147)–(3.154).

* P1: combining (2.278), (2.285), and (2.290) gives the mixing coefficient `ρχ/(2 L̂e_i)`;
  (2.292) prints `ρχ/L̂e_i`.
* P2: the filtered mixture fraction diffuses with `D̂ + D`, not `D̂ + D_i` (3.147); the
  relative difference is `(D_i − D)/(D̂ + D)`.
* P3: the two branches of (2.291)/(3.153) are limits of the single expression
  `L̂e_i = (D̂ + D)/(D̂ + D_i)` (`effLe`); the turbulent branch `D̂/(D̂ + D_i)` assigns
  `L̂e_i < 1` to a unity-Lewis species, the single expression does not.
-/

noncomputable section

namespace PDRM

namespace Peters2000

/-! ## P1 -/

/-- **P1, thin reaction zone.** The diffusion coefficient of (2.278) in `G`-space is
`ρ D_i σ²`. With `χ = 2Dσ²` (2.289) and `L̂e_i = D/D_i` (2.291, stated as `L̂e_i D_i = D`),
it equals `ρχ/(2 L̂e_i)`. -/
theorem P1_reaction_zone (ρ D Di σ Le : ℝ) (hLe0 : Le ≠ 0) (hLe : Le * Di = D) :
    ρ * Di * σ ^ 2 = ρ * (2 * D * σ ^ 2) / (2 * Le) := by
  linear_combination (-(ρ * Di * σ ^ 2)) * mul_inv_cancel₀ hLe0 + ρ * σ ^ 2 * Le⁻¹ * hLe

/-- **P1, outside the reaction zone.** In (2.285) the coefficient is
`ρ (D̂ + D_i)|∇Ĝ|²`. With `χ = 2D̂|∇Ĝ|²` (2.289) and `L̂e_i = D̂/(D̂ + D_i)` (2.291), (2.290)
holds with the factor 2: `(D̂ + D_i)|∇Ĝ|² = χ/(2 L̂e_i)`. `g` is `|∇Ĝ|²`. -/
theorem P1_outside (Dh Di g χ Le : ℝ) (hLe0 : Le ≠ 0) (hχ : χ = 2 * Dh * g)
    (hLe : Le * (Dh + Di) = Dh) : (Dh + Di) * g = χ / (2 * Le) := by
  linear_combination (-((Dh + Di) * g)) * mul_inv_cancel₀ hLe0 + g * Le⁻¹ * hLe
    - (1 / 2) * Le⁻¹ * hχ

/-- **P1.** The printed coefficient of (2.292), `ρχ/L̂e_i`, is twice the coefficient that
(2.278) and (2.285)–(2.290) give, whenever `ρχ ≠ 0`. -/
theorem P1_printed_differs (ρ χ Le : ℝ) (hρχ : ρ * χ ≠ 0) (hLe : Le ≠ 0) :
    ρ * χ / Le ≠ ρ * χ / (2 * Le) := by
  intro h
  have h2 : ρ * χ / (2 * Le) = 0 := by linear_combination h
  rcases div_eq_zero_iff.mp h2 with h3 | h3
  · exact hρχ h3
  · exact hLe (by linarith)

/-! ## P2 -/

/-- **P2.** Giving the filtered mixture fraction the diffusivity `D̂ + D_i` (3.147) instead of
its own `D̂ + D` changes it by the relative amount `(D_i − D)/(D̂ + D)`, negligible where
`D̂ ≫ D, D_i` (where (3.153) is used). -/
theorem P2_relative_difference (Dh D Di : ℝ) (h : Dh + D ≠ 0) :
    (Dh + Di) / (Dh + D) - 1 = (Di - D) / (Dh + D) := by
  linear_combination mul_inv_cancel₀ h

/-! ## P3 -/

/-- The effective Lewis number `L̂e_i = (D̂ + D)/(D̂ + D_i)`, which has both branches of (2.291)
and (3.153) as limits. -/
def effLe (Dh D Di : ℝ) : ℝ := (Dh + D) / (Dh + Di)

/-- The turbulent branch of (2.291) and (3.153), `D̂/(D̂ + D_i)`. -/
def turbBranch (Dh Di : ℝ) : ℝ := Dh / (Dh + Di)

/-- **P3.** In the thin reaction zone (`D̂ = 0`), `effLe` gives the molecular value
`D/D_i` of (2.291). -/
theorem effLe_laminar (D Di : ℝ) : effLe 0 D Di = D / Di := by
  unfold effLe
  simp

/-- **P3.** `effLe` gives `L̂e_i = 1` to a unity-Lewis species (`D_i = D`) for every `D̂`. -/
theorem effLe_unity (Dh D : ℝ) (h : Dh + D ≠ 0) : effLe Dh D D = 1 := by
  unfold effLe
  exact div_self h

/-- **P3.** The turbulent branch gives a unity-Lewis species `L̂e_i < 1` whenever `D̂` is
finite. -/
theorem turbBranch_lt_one (Dh Di : ℝ) (hDh : 0 < Dh) (hDi : 0 < Di) :
    turbBranch Dh Di < 1 := by
  have hpos : 0 < Dh + Di := by linarith
  unfold turbBranch
  rw [div_lt_one hpos]
  linarith

/-- **P3.** The turbulent branch is `effLe` without `D` in the numerator:
`(D̂ + D)/(D̂ + D_i) − D̂/(D̂ + D_i) = D/(D̂ + D_i)`, which vanishes only as `D̂ → ∞`. -/
theorem effLe_sub_turbBranch (Dh D Di : ℝ) :
    effLe Dh D Di - turbBranch Dh Di = D / (Dh + Di) := by
  unfold effLe turbBranch
  ring

/-- **P3.** `effLe` tends to unity as `D̂` grows: `L̂e_i − 1 = (D − D_i)/(D̂ + D_i)`. -/
theorem effLe_sub_one (Dh D Di : ℝ) (h : Dh + Di ≠ 0) :
    effLe Dh D Di - 1 = (D - Di) / (Dh + Di) := by
  unfold effLe
  linear_combination mul_inv_cancel₀ h

end Peters2000

end PDRM
