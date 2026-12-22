import PDRM.Basic

/-!
# Equilibrium manifold with differential diffusion (Mueller 2020, Section 4)

Equation numbers refer to M. E. Mueller, Combust. Flame 214 (2020) 287–305.

The file treats Eqs. (56)–(62). It contains:

* the splitting of the Curtiss–Hirschfelder flux (57) into a unity-Lewis part and a
  differential-diffusion flux, and the zero net flux that the correction velocity enforces;
* the geometric (curvature) form of the drift brackets of (60);
* **Eq. (60) exactly as printed**, from the species equation (56)–(57);
* the temperature equation (61): the corrected form, the condition under which the printed
  form holds, and a counterexample (corrigendum item E1).

## Main results

* `eq57_split` — one gradient component of the Curtiss–Hirschfelder flux is a unity-Lewis
  flux plus the differential-diffusion flux `q_k`, Eqs. (56)–(57).
* `eq57_sum_zero` — with the correction velocity, the differential-diffusion fluxes sum to
  zero for any Lewis numbers, Eq. (57).
* `eq57_no_correction_counterexample` — without the correction-velocity terms the
  differential-diffusion fluxes need not sum to zero, as the paper says after Eq. (57).
* `driftZ`, `driftΛ` — the drift brackets multiplying `(1/Le_k − 1) ∂Y_k/∂Z` and
  `(1/Le_k − 1) ∂Y_k/∂Λ` in Eq. (60).
* `driftZ_geometric`, `driftΛ_geometric` — curvature form of the drift: `∇·(ρD∇Z)` and
  `∇·(ρD∇Λ)` equal the brackets of Eq. (60) when `ρD·ρχ_ZZ/2` and `ρD·ρχ_ΛΛ/2` are functions
  on the manifold (corrigendum item Q5).
* `eq60` — Eq. (60) exactly as printed, term for term, from the species equation (56)–(57).
* `eq62` — the reference-species equation (60) solved for the source term, Eq. (62).
* `eq61_corrected` — the corrected temperature equation, Eq. (61) (corrigendum item E1).
* `eq61_printed_iff` — the printed Eq. (61) holds exactly when the corrected and printed last
  groups agree (corrigendum item E1).
* `eq61_unity_Le` — with unity Lewis numbers the corrected and printed last groups coincide,
  so the printed Eq. (61) holds.
* `eq61_counterexample` — a two-species state in which the corrected and printed last groups
  of Eq. (61) differ by `−1/2` (corrigendum item E1).
* `temperature_diffusivity` — the drift-free form of Eq. (61) needs the `D` of `Z` and `Λ` to
  be the thermal diffusivity, as the unity Lewis number of `Z` makes it.

## Notation

`D` is the thermal diffusivity `λ/(ρ c_p)` (the diffusivity of `Z`, `Λ`, and `T`), and
`Le_k = D/D_k` (see `temperature_diffusivity`).
-/

noncomputable section

namespace PDRM

namespace Mueller2020

/-! ### The species flux: Eqs. (56)–(57) -/

/-- **Eqs. (56)–(57).** One gradient component of the
Curtiss–Hirschfelder flux with correction velocity `Vc`, `−ρ Y_k V_k`, is a unity-Lewis flux
`ρD ∂Y_k/∂x` plus the differential-diffusion flux
`q_k = ρD (1/Le_k − 1) ∂Y_k/∂x + ρ Y_k (D/(Le_k W) ∂W/∂x − Vc)`. -/
theorem eq57_split (ρ D Le Yk W gY gW Vc : ℝ) :
    -(-(ρ * D / Le) * (gY + Yk / W * gW) + ρ * Yk * Vc)
      = ρ * D * gY + (ρ * D * (1 / Le - 1) * gY + ρ * Yk * (D / Le * (1 / W) * gW - Vc)) := by
  ring

/-- **Eq. (57): the correction velocity conserves mass.** With
`Vc = D Σ_m (1/Le_m)(∂Y_m/∂x + (Y_m/W) ∂W/∂x)`, `Σ Y_k = 1`, and `Σ ∂Y_k/∂x = 0`, the
differential-diffusion fluxes sum to zero for any Lewis numbers. -/
theorem eq57_sum_zero {ι : Type*} (s : Finset ι) (ρ D W gW : ℝ) (Le Y g : ι → ℝ)
    (hY : ∑ k ∈ s, Y k = 1) (hg : ∑ k ∈ s, g k = 0) :
    ∑ k ∈ s, (ρ * D * (1 / Le k - 1) * g k
        + ρ * Y k * (D / Le k * (1 / W) * gW
          - D * ∑ m ∈ s, 1 / Le m * (g m + Y m / W * gW))) = 0 := by
  set S := ∑ m ∈ s, 1 / Le m * (g m + Y m / W * gW) with hS
  have e : ∀ k ∈ s, (ρ * D * (1 / Le k - 1) * g k
        + ρ * Y k * (D / Le k * (1 / W) * gW - D * S))
      = ρ * D * (1 / Le k * (g k + Y k / W * gW)) - ρ * D * g k - ρ * D * S * Y k := by
    intro k _
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hY, hg, ← hS]
  ring

/-- **Eq. (57), the correction velocity.** As the paper says after (57), the correction-velocity
terms are required for mass conservation: without them the differential-diffusion fluxes need
not sum to zero. Two species with `Le = (1/2, 1)`, uniform molar mass, `ρD = 1`, and gradients
`(1, −1)` (so that `Σ ∂Y_k/∂x = 0`) give `Σ ρD (1/Le_k − 1) ∂Y_k/∂x = 1`. -/
theorem eq57_no_correction_counterexample :
    ∑ k : Fin 2, (1 : ℝ) * (1 / (![1 / 2, 1] : Fin 2 → ℝ) k - 1) * (![1, -1] : Fin 2 → ℝ) k
      = 1 := by
  norm_num [Fin.sum_univ_two]

/-! ### Geometric form of the drift -/

/-- The drift bracket multiplying `(1/Le_k − 1) ∂Y_k/∂Z` in (60):
`¼ ∂(ρχ_ZZ)/∂Z + ¼ (χ_ZZ/D) ∂(ρD)/∂Z + ¼ (χ_ZΛ/χ_ZZ) ∂(ρχ_ZZ)/∂Λ + ¼ (χ_ZΛ/D) ∂(ρD)/∂Λ
+ ρ κ_Z (Dχ_ZZ/2)^{1/2}`. -/
def driftZ (ρ D χZZ χZΛ ρχZZ_Z ρχZZ_Λ ρD_Z ρD_Λ κZ : ℝ) : ℝ :=
  1 / 4 * ρχZZ_Z + 1 / 4 * (χZZ / D) * ρD_Z + 1 / 4 * (χZΛ / χZZ) * ρχZZ_Λ
    + 1 / 4 * (χZΛ / D) * ρD_Λ + ρ * κZ * Real.sqrt (D * χZZ / 2)

/-- The drift bracket multiplying `(1/Le_k − 1) ∂Y_k/∂Λ` in (60). -/
def driftΛ (ρ D χΛΛ χZΛ ρχΛΛ_Λ ρχΛΛ_Z ρD_Λ ρD_Z κΛ : ℝ) : ℝ :=
  1 / 4 * ρχΛΛ_Λ + 1 / 4 * (χΛΛ / D) * ρD_Λ + 1 / 4 * (χZΛ / χΛΛ) * ρχΛΛ_Z
    + 1 / 4 * (χZΛ / D) * ρD_Z + ρ * κΛ * Real.sqrt (D * χΛΛ / 2)

/-- **Curvature form of the drift (corrigendum item Q5).** Write
`M_Z = ∇·(ρD∇Z) = s κ_Z + n·∇s` with `s = ρD|∇Z|`, `n = ∇Z/|∇Z|`, and `κ_Z = ∇·n` (product
rule). If `g = s² = ρD·ρχ_ZZ/2` is a function on the manifold (`∇g = g_Z ∇Z + g_Λ ∇Λ`), then
`n·∇s = (g_Z r² + g_Λ ∇Z·∇Λ)/(2 r s)` with `r = |∇Z|`, and `M_Z` equals the bracket of (60).
Here `dot = ∇Z·∇Λ`, so `χ_ZZ = 2D r²` and `χ_ZΛ = 2D dot`. -/
theorem driftZ_geometric (ρ D r dot κZ MZ ρχZZ_Z ρχZZ_Λ ρD_Z ρD_Λ : ℝ)
    (hρ : 0 < ρ) (hD : 0 < D) (hr : 0 < r)
    (hM : MZ = ρ * D * r * κZ
        + ((ρD_Z * (ρ * (2 * D * r ^ 2)) + ρ * D * ρχZZ_Z) / 2 * r ^ 2
          + (ρD_Λ * (ρ * (2 * D * r ^ 2)) + ρ * D * ρχZZ_Λ) / 2 * dot) / (2 * r * (ρ * D * r))) :
    MZ = driftZ ρ D (2 * D * r ^ 2) (2 * D * dot) ρχZZ_Z ρχZZ_Λ ρD_Z ρD_Λ κZ := by
  have hsq : Real.sqrt (D * (2 * D * r ^ 2) / 2) = D * r := by
    rw [show D * (2 * D * r ^ 2) / 2 = (D * r) ^ 2 by ring]
    exact Real.sqrt_sq (mul_pos hD hr).le
  have hρ' : ρ ≠ 0 := hρ.ne'
  have hD' : D ≠ 0 := hD.ne'
  have hr' : r ≠ 0 := hr.ne'
  rw [hM]
  unfold driftZ
  rw [hsq]
  linear_combination
    ((1 / 4) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρχZZ_Z * r ^ 2 + (1 / 4) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρχZZ_Λ * dot + (1 / 2) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρD_Z * r ^ 4 + (1 / 2) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρD_Λ * dot * r ^ 2) * mul_inv_cancel₀ hρ' +
    ((1 / 4) * (r)⁻¹ ^ 2 * ρχZZ_Z * r ^ 2 + (1 / 2) * (r)⁻¹ ^ 2 * ρD_Z * r ^ 4 + (1 / 2) * (r)⁻¹ ^ 2 * ρD_Λ * dot * r ^ 2 - (1 / 2) * ρD_Z * r ^ 2 - (1 / 2) * ρD_Λ * dot) * mul_inv_cancel₀ hD' +
    ((1 / 4) * (r)⁻¹ * ρχZZ_Z * r + (1 / 2) * (r)⁻¹ * ρD_Z * r ^ 3 + (1 / 2) * (r)⁻¹ * ρD_Λ * dot * r + (1 / 4) * ρχZZ_Z + (1 / 2) * ρD_Z * r ^ 2 + (1 / 2) * ρD_Λ * dot) * mul_inv_cancel₀ hr'

/-- **Curvature form of the drift, `Λ` version.** The same identity with the roles of `Z` and `Λ`
exchanged: `M_Λ = ∇·(ρD∇Λ)` equals the bracket multiplying `(1/Le_k − 1) ∂Y_k/∂Λ` in (60)
when `ρD·ρχ_ΛΛ/2` is a function on the manifold. Here `r = |∇Λ|` and `dot = ∇Z·∇Λ`. -/
theorem driftΛ_geometric (ρ D r dot κΛ MΛ ρχΛΛ_Λ ρχΛΛ_Z ρD_Λ ρD_Z : ℝ)
    (hρ : 0 < ρ) (hD : 0 < D) (hr : 0 < r)
    (hM : MΛ = ρ * D * r * κΛ
        + ((ρD_Λ * (ρ * (2 * D * r ^ 2)) + ρ * D * ρχΛΛ_Λ) / 2 * r ^ 2
          + (ρD_Z * (ρ * (2 * D * r ^ 2)) + ρ * D * ρχΛΛ_Z) / 2 * dot) / (2 * r * (ρ * D * r))) :
    MΛ = driftΛ ρ D (2 * D * r ^ 2) (2 * D * dot) ρχΛΛ_Λ ρχΛΛ_Z ρD_Λ ρD_Z κΛ := by
  have hsq : Real.sqrt (D * (2 * D * r ^ 2) / 2) = D * r := by
    rw [show D * (2 * D * r ^ 2) / 2 = (D * r) ^ 2 by ring]
    exact Real.sqrt_sq (mul_pos hD hr).le
  have hρ' : ρ ≠ 0 := hρ.ne'
  have hD' : D ≠ 0 := hD.ne'
  have hr' : r ≠ 0 := hr.ne'
  rw [hM]
  unfold driftΛ
  rw [hsq]
  linear_combination
    ((1 / 4) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρχΛΛ_Λ * r ^ 2 + (1 / 4) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρχΛΛ_Z * dot + (1 / 2) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρD_Λ * r ^ 4 + (1 / 2) * (D)⁻¹ * (r)⁻¹ ^ 2 * D * ρD_Z * dot * r ^ 2) * mul_inv_cancel₀ hρ' +
    ((1 / 4) * (r)⁻¹ ^ 2 * ρχΛΛ_Λ * r ^ 2 + (1 / 2) * (r)⁻¹ ^ 2 * ρD_Λ * r ^ 4 + (1 / 2) * (r)⁻¹ ^ 2 * ρD_Z * dot * r ^ 2 - (1 / 2) * ρD_Λ * r ^ 2 - (1 / 2) * ρD_Z * dot) * mul_inv_cancel₀ hD' +
    ((1 / 4) * (r)⁻¹ * ρχΛΛ_Λ * r + (1 / 2) * (r)⁻¹ * ρD_Λ * r ^ 3 + (1 / 2) * (r)⁻¹ * ρD_Z * dot * r + (1 / 4) * ρχΛΛ_Λ + (1 / 2) * ρD_Λ * r ^ 2 + (1 / 2) * ρD_Z * dot) * mul_inv_cancel₀ hr'

/-! ### Eq. (60) as printed -/

/-- **Eq. (60), exactly as printed.** Species `k` with jet `Y`, Lewis number `Le` (a function on
the manifold), mixture molar mass `W`, and the species `Ym m` (all of them, `k` included) with
Lewis numbers `Lem m`. The physical species equation (56)–(57), written with its flux split into
`ρD∇Y_k + ρD ε_k ∇Y_k + ρD g1 ∇W − Σ_m ρD g2_m ∇Y_m − Σ_m ρD g3_m ∇W` where
`ε_k = 1/Le_k − 1`, `g1 = Y_k/(Le_k W)`, `g2_m = Y_k/Le_m`, `g3_m = Y_k Y_m/(W Le_m)`, together
with the equations for `Z` and `Λ` and the geometric drift `∇·(ρD∇Z) = bZ`,
`∇·(ρD∇Λ) = bΛ` (`bZ`, `bΛ` the brackets `driftZ`, `driftΛ`; see `driftZ_geometric`), gives (60)
term for term. `ε`, `g1`, `g2 m`, `g3 m` carry the derivatives written in (60) as
`∂/∂Z(Y_k/(Le_k W))` and so on. -/
theorem eq60 {ι : Type*} (s : Finset ι) (f : Flow) (Z Λ : PJet) (Y Le W ε g1 : MJet)
    (Ym g2 g3 : ι → MJet) (Lem : ι → ℝ) (ρ χZZ χZΛ χΛΛ bZ bΛ mdot mdotΛ : ℝ)
    (hmix : f.mix Z Λ = ⟨ρ, χZZ, χZΛ, χΛΛ⟩)
    (hMZ : f.diff Z = bZ) (hMΛ : f.diff Λ = bΛ)
    (hεv : ε.v = 1 / Le.v - 1) (hεZ : ε.Z = -Le.Z / Le.v ^ 2) (hεΛ : ε.Λ = -Le.Λ / Le.v ^ 2)
    (hg1 : g1.v = Y.v / (Le.v * W.v))
    (hg2 : ∀ m ∈ s, (g2 m).v = Y.v / Lem m)
    (hg3 : ∀ m ∈ s, (g3 m).v = Y.v * (Ym m).v / (W.v * Lem m))
    (hY : f.adv (Y.comp Z Λ) = f.diff (Y.comp Z Λ) + f.diffWith (ε.comp Z Λ) (Y.comp Z Λ)
        + f.diffWith (g1.comp Z Λ) (W.comp Z Λ)
        - (∑ m ∈ s, f.diffWith ((g2 m).comp Z Λ) ((Ym m).comp Z Λ))
        - (∑ m ∈ s, f.diffWith ((g3 m).comp Z Λ) (W.comp Z Λ)) + mdot)
    (hZ : f.adv Z = f.diff Z) (hΛ : f.adv Λ - f.diff Λ = mdotΛ) :
    Y.Λ * mdotΛ
      = ρ * χZZ / (2 * Le.v) * Y.ZZ + ρ * χZΛ / Le.v * Y.ZΛ + ρ * χΛΛ / (2 * Le.v) * Y.ΛΛ
        + mdot
        + (1 / Le.v - 1) * bZ * Y.Z
        + (1 / Le.v - 1) * bΛ * Y.Λ
        - ρ * χZZ / 2 * (1 / Le.v ^ 2) * Le.Z * Y.Z
        - ρ * χZΛ / 2 * (1 / Le.v ^ 2) * Le.Λ * Y.Z
        - ρ * χZΛ / 2 * (1 / Le.v ^ 2) * Le.Z * Y.Λ
        - ρ * χΛΛ / 2 * (1 / Le.v ^ 2) * Le.Λ * Y.Λ
        + ρ * χZZ / (2 * Le.v) * (Y.v / W.v) * W.ZZ + ρ * χZΛ / Le.v * (Y.v / W.v) * W.ZΛ
        + ρ * χΛΛ / (2 * Le.v) * (Y.v / W.v) * W.ΛΛ
        + (Y.v / (Le.v * W.v) * bZ + ρ * χZZ / 2 * g1.Z + ρ * χZΛ / 2 * g1.Λ) * W.Z
        + (Y.v / (Le.v * W.v) * bΛ + ρ * χZΛ / 2 * g1.Z + ρ * χΛΛ / 2 * g1.Λ) * W.Λ
        - (∑ m ∈ s, (ρ * χZZ / (2 * Lem m) * Y.v * (Ym m).ZZ
            + ρ * χZΛ / Lem m * Y.v * (Ym m).ZΛ
            + ρ * χΛΛ / (2 * Lem m) * Y.v * (Ym m).ΛΛ
            + (Ym m).Z * (Y.v / Lem m) * bZ + (Ym m).Λ * (Y.v / Lem m) * bΛ
            + (Ym m).Z * (ρ * χZZ / 2) * (g2 m).Z + (Ym m).Z * (ρ * χZΛ / 2) * (g2 m).Λ
            + (Ym m).Λ * (ρ * χZΛ / 2) * (g2 m).Z + (Ym m).Λ * (ρ * χΛΛ / 2) * (g2 m).Λ))
        - (∑ m ∈ s, (ρ * χZZ / (2 * Lem m) * (Y.v * (Ym m).v / W.v) * W.ZZ
            + ρ * χZΛ / Lem m * (Y.v * (Ym m).v / W.v) * W.ZΛ
            + ρ * χΛΛ / (2 * Lem m) * (Y.v * (Ym m).v / W.v) * W.ΛΛ
            + W.Z * (Y.v * (Ym m).v / (W.v * Lem m)) * bZ
            + W.Λ * (Y.v * (Ym m).v / (W.v * Lem m)) * bΛ
            + W.Z * (ρ * χZZ / 2) * (g3 m).Z + W.Z * (ρ * χZΛ / 2) * (g3 m).Λ
            + W.Λ * (ρ * χZΛ / 2) * (g3 m).Z + W.Λ * (ρ * χΛΛ / 2) * (g3 m).Λ)) := by
  have hadv := f.adv_comp Y Z Λ
  have hdiff := f.diff_comp Y Z Λ
  have hε := f.diffWith_comp ε Y Z Λ
  have hg1' := f.diffWith_comp g1 W Z Λ
  have hs2 : (∑ m ∈ s, f.diffWith ((g2 m).comp Z Λ) ((Ym m).comp Z Λ))
      = ∑ m ∈ s, (ρ * χZZ / (2 * Lem m) * Y.v * (Ym m).ZZ
            + ρ * χZΛ / Lem m * Y.v * (Ym m).ZΛ
            + ρ * χΛΛ / (2 * Lem m) * Y.v * (Ym m).ΛΛ
            + (Ym m).Z * (Y.v / Lem m) * bZ + (Ym m).Λ * (Y.v / Lem m) * bΛ
            + (Ym m).Z * (ρ * χZZ / 2) * (g2 m).Z + (Ym m).Z * (ρ * χZΛ / 2) * (g2 m).Λ
            + (Ym m).Λ * (ρ * χZΛ / 2) * (g2 m).Z + (Ym m).Λ * (ρ * χΛΛ / 2) * (g2 m).Λ) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [f.diffWith_comp, hMZ, hMΛ, hmix, hg2 m hm]
    simp only [Mix.L, Mix.B]
    ring
  have hs3 : (∑ m ∈ s, f.diffWith ((g3 m).comp Z Λ) (W.comp Z Λ))
      = ∑ m ∈ s, (ρ * χZZ / (2 * Lem m) * (Y.v * (Ym m).v / W.v) * W.ZZ
            + ρ * χZΛ / Lem m * (Y.v * (Ym m).v / W.v) * W.ZΛ
            + ρ * χΛΛ / (2 * Lem m) * (Y.v * (Ym m).v / W.v) * W.ΛΛ
            + W.Z * (Y.v * (Ym m).v / (W.v * Lem m)) * bZ
            + W.Λ * (Y.v * (Ym m).v / (W.v * Lem m)) * bΛ
            + W.Z * (ρ * χZZ / 2) * (g3 m).Z + W.Z * (ρ * χZΛ / 2) * (g3 m).Λ
            + W.Λ * (ρ * χZΛ / 2) * (g3 m).Z + W.Λ * (ρ * χΛΛ / 2) * (g3 m).Λ) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [f.diffWith_comp, hMZ, hMΛ, hmix, hg3 m hm]
    simp only [Mix.L, Mix.B]
    ring
  rw [hmix] at hdiff hε hg1'
  rw [hMZ, hMΛ] at hε hg1'
  simp only [Mix.L, Mix.B] at hdiff hε hg1'
  rw [hεv, hεZ, hεΛ] at hε
  rw [hg1] at hg1'
  linear_combination hY - hadv + hdiff + hε + hg1' - hs2 - hs3 - Y.Z * hZ - Y.Λ * hΛ

/-- **Eq. (62).** The reference-species equation (60) solved for the source term. `Tk`
collects the Lewis-number-variation, molar-mass, and correction-velocity terms of (60)
(Mueller's `𝒯_k`), and `bZ`, `bΛ` are the drift brackets. Requires `∂Y_R/∂Λ ≠ 0`. -/
theorem eq62 (m : Mix) (Y : MJet) (Le bZ bΛ Tk mdot mdotΛ : ℝ) (hYΛ : Y.Λ ≠ 0)
    (h : Y.Λ * mdotΛ = m.ρ * m.χZZ / (2 * Le) * Y.ZZ + m.ρ * m.χZΛ / Le * Y.ZΛ
        + m.ρ * m.χΛΛ / (2 * Le) * Y.ΛΛ + (1 / Le - 1) * bZ * Y.Z + (1 / Le - 1) * bΛ * Y.Λ
        + Tk + mdot) :
    mdotΛ = 1 / Y.Λ * (m.ρ * m.χZZ / (2 * Le) * Y.ZZ + m.ρ * m.χZΛ / Le * Y.ZΛ
        + m.ρ * m.χΛΛ / (2 * Le) * Y.ΛΛ + (1 / Le - 1) * bZ * Y.Z + (1 / Le - 1) * bΛ * Y.Λ
        + Tk + mdot) := by
  have hinv := inv_mul_cancel₀ hYΛ
  linear_combination (1 / Y.Λ) * h - mdotΛ * hinv

/-! ### Temperature: Eq. (61) and corrigendum item E1 -/

/-- `ρD (∇Y_k + (Y_k/W) ∇W)·∇T`: the Fickian-plus-molar-mass part of the enthalpy flux of
species `k` (before dividing by `Le_k`), in physical space. -/
def _root_.PDRM.Flow.enthFlux (f : Flow) (Yk W T : PJet) : ℝ :=
  f.ρ * f.D * (PJet.dot Yk T + Yk.v / W.v * PJet.dot W T)

/-- On the manifold, `ρD (∇Y_k + (Y_k/W) ∇W)·∇T = ℬ[Y_k, T] + (Y_k/W) ℬ[W, T]`. -/
theorem enthFlux_comp (f : Flow) (Yk W T : MJet) (Z Λ : PJet) :
    f.enthFlux (Yk.comp Z Λ) (W.comp Z Λ) (T.comp Z Λ)
      = (f.mix Z Λ).B Yk T + Yk.v / W.v * (f.mix Z Λ).B W T := by
  simp only [Flow.enthFlux, PJet.dot, MJet.comp, Flow.mix, Flow.chi, Mix.B]
  ring

/-- **Enthalpy flux.** The correction velocity turns `c_{p,k}/c_p` into
`c_{p,k}/c_p − 1`: with `Σ c_{p,k} Y_k = c_p`,
`Σ_k (c_{p,k}/c_p)(a_k/Le_k − Y_k Σ_m a_m/Le_m) = Σ_k (c_{p,k}/c_p − 1) a_k/Le_k`. -/
theorem enthalpy_flux_identity {ι : Type*} (s : Finset ι) (cp : ℝ) (c a Le Y : ι → ℝ)
    (hcp : cp ≠ 0) (hsum : ∑ k ∈ s, c k * Y k = cp) :
    ∑ k ∈ s, c k / cp * (a k / Le k - Y k * ∑ m ∈ s, a m / Le m)
      = ∑ k ∈ s, (c k / cp - 1) * (a k / Le k) := by
  have h1 : ∑ k ∈ s, c k / cp * (a k / Le k - Y k * ∑ m ∈ s, a m / Le m)
      = ∑ k ∈ s, c k / cp * (a k / Le k)
        - (∑ k ∈ s, c k * Y k) / cp * ∑ m ∈ s, a m / Le m := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have h2 : ∑ k ∈ s, (c k / cp - 1) * (a k / Le k)
      = ∑ k ∈ s, c k / cp * (a k / Le k) - ∑ m ∈ s, a m / Le m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [h1, h2, hsum, div_self hcp, one_mul]

/-- **Eq. (61), corrected (corrigendum item E1).** The hypothesis is the temperature
equation (58) with the Curtiss–Hirschfelder flux (57) inserted; `hm = Σ h_k ṁ_k`. Then
`∂T/∂Λ ṁ_Λ = ℒ[T] − hm/c_p + ℬ[T, c_p]/c_p
  + Σ_k (c_{p,k}/c_p − 1) Le_k⁻¹ (ℬ[Y_k, T] + (Y_k/W) ℬ[W, T])`. -/
theorem eq61_corrected {ι : Type*} (s : Finset ι) (f : Flow) (Z Λ : PJet) (T CP W : MJet)
    (Y : ι → MJet) (Le cpk : ι → ℝ) (cp hm mdotΛ : ℝ) (hcp : cp ≠ 0)
    (hsum : ∑ k ∈ s, cpk k * (Y k).v = cp)
    (hT : f.adv (T.comp Z Λ) = f.diff (T.comp Z Λ) - hm / cp
        + f.ρ * f.D / cp * PJet.dot (T.comp Z Λ) (CP.comp Z Λ)
        + (∑ k ∈ s, cpk k / cp
            * (f.enthFlux ((Y k).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ) / Le k
              - (Y k).v * ∑ m ∈ s, f.enthFlux ((Y m).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ)
                / Le m)))
    (hZ : f.adv Z = f.diff Z) (hΛ : f.adv Λ - f.diff Λ = mdotΛ) :
    T.Λ * mdotΛ = (f.mix Z Λ).L T - hm / cp + 1 / cp * (f.mix Z Λ).B T CP
      + (∑ k ∈ s, (cpk k / cp - 1) * (1 / Le k)
          * ((f.mix Z Λ).B (Y k) T + (Y k).v / W.v * (f.mix Z Λ).B W T)) := by
  have h29 : (∑ k ∈ s, cpk k / cp
        * (f.enthFlux ((Y k).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ) / Le k
          - (Y k).v * ∑ m ∈ s, f.enthFlux ((Y m).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ) / Le m))
      = ∑ k ∈ s, (cpk k / cp - 1)
          * (f.enthFlux ((Y k).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ) / Le k) :=
    enthalpy_flux_identity s cp cpk
      (fun k => f.enthFlux ((Y k).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ)) Le (fun k => (Y k).v)
      hcp hsum
  have hman : (∑ k ∈ s, (cpk k / cp - 1)
        * (f.enthFlux ((Y k).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ) / Le k))
      = ∑ k ∈ s, (cpk k / cp - 1) * (1 / Le k)
          * ((f.mix Z Λ).B (Y k) T + (Y k).v / W.v * (f.mix Z Λ).B W T) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [enthFlux_comp]
    ring
  have h1 := f.adv_comp T Z Λ
  have h2 := f.diff_comp T Z Λ
  have h3 := f.dot_comp T CP Z Λ
  linear_combination hT - h1 + h2 - T.Z * hZ - T.Λ * hΛ + 1 / cp * h3 + h29 + hman

/-- **Corrigendum E1.** Under the hypotheses of `eq61_corrected`, the printed (61) holds exactly
when the corrected and printed last groups agree. -/
theorem eq61_printed_iff {ι : Type*} (s : Finset ι) (f : Flow) (Z Λ : PJet) (T CP W : MJet)
    (Y : ι → MJet) (Le cpk : ι → ℝ) (cp hm mdotΛ : ℝ) (hcp : cp ≠ 0)
    (hsum : ∑ k ∈ s, cpk k * (Y k).v = cp)
    (hT : f.adv (T.comp Z Λ) = f.diff (T.comp Z Λ) - hm / cp
        + f.ρ * f.D / cp * PJet.dot (T.comp Z Λ) (CP.comp Z Λ)
        + (∑ k ∈ s, cpk k / cp
            * (f.enthFlux ((Y k).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ) / Le k
              - (Y k).v * ∑ m ∈ s, f.enthFlux ((Y m).comp Z Λ) (W.comp Z Λ) (T.comp Z Λ)
                / Le m)))
    (hZ : f.adv Z = f.diff Z) (hΛ : f.adv Λ - f.diff Λ = mdotΛ) :
    T.Λ * mdotΛ = (f.mix Z Λ).L T - hm / cp + 1 / cp * (f.mix Z Λ).B T CP
        + (∑ k ∈ s, (cpk k / cp - 1) * (f.mix Z Λ).B (Y k) T)
      ↔ (∑ k ∈ s, (cpk k / cp - 1) * (1 / Le k)
          * ((f.mix Z Λ).B (Y k) T + (Y k).v / W.v * (f.mix Z Λ).B W T))
        = ∑ k ∈ s, (cpk k / cp - 1) * (f.mix Z Λ).B (Y k) T := by
  have h := eq61_corrected s f Z Λ T CP W Y Le cpk cp hm mdotΛ hcp hsum hT hZ hΛ
  constructor
  · intro hp
    linear_combination hp - h
  · intro he
    linear_combination h + he

/-- **Eq. (61) with unity Lewis numbers.** If every `Le_k = 1`, `Σ Y_k = 1`, and
`Σ c_{p,k} Y_k = c_p`, the corrected and printed last groups coincide, so the printed (61)
holds in that case (`eq61_printed_iff` gives the general condition). -/
theorem eq61_unity_Le {ι : Type*} (s : Finset ι) (m : Mix) (T W : MJet) (Y : ι → MJet)
    (Le cpk : ι → ℝ) (cp : ℝ) (hcp : cp ≠ 0) (hLe : ∀ k ∈ s, Le k = 1)
    (hY : ∑ k ∈ s, (Y k).v = 1) (hsum : ∑ k ∈ s, cpk k * (Y k).v = cp) :
    (∑ k ∈ s, (cpk k / cp - 1) * (1 / Le k) * (m.B (Y k) T + (Y k).v / W.v * m.B W T))
      = ∑ k ∈ s, (cpk k / cp - 1) * m.B (Y k) T := by
  have e : ∀ k ∈ s, (cpk k / cp - 1) * (1 / Le k) * (m.B (Y k) T + (Y k).v / W.v * m.B W T)
      = (cpk k / cp - 1) * m.B (Y k) T
        + m.B W T / W.v * (cpk k * (Y k).v / cp - (Y k).v) := by
    intro k hk
    rw [hLe k hk]
    ring
  have hz : ∑ k ∈ s, (cpk k * (Y k).v / cp - (Y k).v) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, hY, div_self hcp, sub_self]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero,
    add_zero]

/-- Last group of (61) as printed. -/
def lastGroupPrinted {ι : Type*} (s : Finset ι) (m : Mix) (cp : ℝ) (cpk : ι → ℝ)
    (Y : ι → MJet) (T : MJet) : ℝ :=
  ∑ k ∈ s, (cpk k / cp - 1) * m.B (Y k) T

/-- Last group of (61) corrected (corrigendum item E1). -/
def lastGroupCorrected {ι : Type*} (s : Finset ι) (m : Mix) (cp : ℝ) (cpk Le : ι → ℝ)
    (Y : ι → MJet) (W T : MJet) : ℝ :=
  ∑ k ∈ s, (cpk k / cp - 1) * (1 / Le k) * (m.B (Y k) T + (Y k).v / W.v * m.B W T)

/-- **Corrigendum E1, counterexample.** Two species with `Y = (1/2, 1/2)`, `c_{p,k} = (1, 3)` (so
`c_p = 2`), `Le = (1/2, 1)`, uniform molar mass, `ρ = 1`, `χ_ZZ = 2`, `χ_ZΛ = χ_ΛΛ = 0`,
`∂T/∂Z = 1`, and `∂Y_k/∂Z = (1, −1)` (so `Σ ∂Y_k/∂Z = 0`). The corrected and printed last
groups of (61) differ by `−1/2`, so by `eq61_printed_iff` the printed (61) fails there. -/
theorem eq61_counterexample :
    lastGroupCorrected (Finset.univ : Finset (Fin 2)) ⟨1, 2, 0, 0⟩ 2 ![1, 3] ![1 / 2, 1]
        ![⟨1 / 2, 1, 0, 0, 0, 0⟩, ⟨1 / 2, -1, 0, 0, 0, 0⟩] ⟨1, 0, 0, 0, 0, 0⟩
        ⟨0, 1, 0, 0, 0, 0⟩
      - lastGroupPrinted (Finset.univ : Finset (Fin 2)) ⟨1, 2, 0, 0⟩ 2 ![1, 3]
        ![⟨1 / 2, 1, 0, 0, 0, 0⟩, ⟨1 / 2, -1, 0, 0, 0, 0⟩] ⟨0, 1, 0, 0, 0, 0⟩
      = -1 / 2 := by
  norm_num [lastGroupCorrected, lastGroupPrinted, Fin.sum_univ_two, Mix.B]

/-- **Section 4, the diffusivity `D`.** If temperature diffused with `r ρD` for a constant `r ≠ 1`
(that is, if the `D` of `Z` and `Λ` were not the thermal diffusivity), its manifold equation
would acquire the drift `(r − 1)(T_Z M_Z + T_Λ M_Λ)` and a rescaled mixing term; the
drift-free form of (61) needs `r = 1`. In `hT` the diffusion term is `r ∇·(ρD∇T)` and `S`
collects the other terms. -/
theorem temperature_diffusivity (f : Flow) (Z Λ : PJet) (T : MJet) (r S mdotΛ : ℝ)
    (hT : f.adv (T.comp Z Λ) = r * f.diff (T.comp Z Λ) + S)
    (hZ : f.adv Z = f.diff Z) (hΛ : f.adv Λ - f.diff Λ = mdotΛ) :
    T.Λ * mdotΛ = r * (f.mix Z Λ).L T + (r - 1) * (T.Z * f.diff Z + T.Λ * f.diff Λ) + S := by
  have h1 := f.adv_comp T Z Λ
  have h2 := f.diff_comp T Z Λ
  linear_combination hT - h1 + r * h2 - T.Z * hZ - T.Λ * hΛ

end Mueller2020

end PDRM
