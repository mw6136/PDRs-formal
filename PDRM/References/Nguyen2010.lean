import PDRM.Mueller2020.Equilibrium

/-!
# The Z–Y_c flamelet equations (Nguyen, Vervisch, Subramanian & Domingo 2010)

Equation numbers refer to P.-D. Nguyen, L. Vervisch, V. Subramanian, P. Domingo,
Combust. Flame 157 (2010) 43–61.

On the equations of Nguyen et al.:

* Their dissipation rates `χ_jk = (λ/ρc_p) ∇φ_j·∇φ_k` carry no factor 2; with that
  convention their mixing operator `Σ_jk ρχ_jk ∂²Y/∂φ_j∂φ_k` is Mueller's `ℒ`, so the
  unity-Lewis form of their species equation is Novoselov et al.'s Eq. (7).
* Their species equation (19) carries `1/Le_i` on the mixing term but no
  differential-diffusion drift or correction velocity. Summed over species it forces
  `Σ_i Le_i⁻¹ ℒ[Y_i] = 0`, which fails in general: the equations are not consistent with
  `Σ Y_i = 1` for non-unity Lewis numbers.
* Their statement (p. 47) that the nonpremixed limit corresponds to a small
  progress-variable dissipation rate is addressed by `PDRM.Mueller2020.aligned_chiΛΛ_zero_iff`
  (corrigendum item G1), and the domain problem of their Eq. (25) is in
  `PDRM.Mueller2020.nguyen25_arg_out_of_range` (corrigendum item G2).

## Main results

* `mixing_eq_L` — with `χ^N = D ∇·∇` (no factor 2), the mixing term of Nguyen et al. is
  Mueller's mixing operator `ℒ[Y]`.
* `eq19_sum_constraint` — Eq. (19) for the manifold coordinates `(Z, Y_c)`, summed over
  species with `Σ Y_i = 1` and `Σ ω̇_i = 0`, gives `Σ_i Le_i⁻¹ ℒ[Y_i] = 0` (corrigendum
  item G3).
* `Ycex` — a two-species state with `Σ Y_i = 1`, `Σ ∂Y_i/∂Z = 0`, and
  `∂²Y_i/∂Z² = (1, −1)`.
* `eq19_counterexample` — for `Ycex` with `Le = (1/2, 1)`, `ρ = 1`, and `χ_ZZ = 2`, no choice
  of time derivatives, sources with `Σ ω̇_i = 0`, and manifold velocities makes Eq. (19) hold
  for both species (corrigendum item G3).

## References

* P.-D. Nguyen, L. Vervisch, V. Subramanian, P. Domingo, *Multidimensional flamelet-generated
  manifolds for partially premixed combustion*, Combust. Flame 157 (2010) 43–61.
-/

noncomputable section

namespace PDRM

namespace Nguyen2010

/-- **Dissipation-rate convention.** With `χ^N = D ∇·∇` (no factor 2), the mixing term
`ρχ^N_ZZ Y_ZZ + 2ρχ^N_{ZY_c} Y_{ZY_c} + ρχ^N_{Y_cY_c} Y_{Y_cY_c}` of Nguyen et al. is Mueller's
mixing operator `ℒ[Y]`. -/
theorem mixing_eq_L (f : Flow) (Z Yc : PJet) (Y : MJet) :
    f.ρ * (f.D * PJet.dot Z Z) * Y.ZZ + 2 * (f.ρ * (f.D * PJet.dot Z Yc)) * Y.ZΛ
      + f.ρ * (f.D * PJet.dot Yc Yc) * Y.ΛΛ = (f.mix Z Yc).L Y := by
  simp only [Flow.mix, Flow.chi, Mix.L]
  ring

/-- **Eq. (19), summed over species.** Write Eq. (19) for two manifold coordinates `(Z, Y_c)`
as `ρ ∂Y_i/∂τ + ∂Y_i/∂Z ω̇_Z + ∂Y_i/∂Y_c ω̇_{Y_c} = Le_i⁻¹ ℒ[Y_i] + ω̇_i`. If `Σ Y_i = 1`
(so the derivatives of the sum vanish) and `Σ ω̇_i = 0`, summing gives
`Σ_i Le_i⁻¹ ℒ[Y_i] = 0`. -/
theorem eq19_sum_constraint {ι : Type*} (s : Finset ι) (m : Mix) (Y : ι → MJet)
    (Le Yτ ω : ι → ℝ) (ρ ωZ ωΛ : ℝ)
    (h19 : ∀ i ∈ s, ρ * Yτ i + (Y i).Z * ωZ + (Y i).Λ * ωΛ = 1 / Le i * m.L (Y i) + ω i)
    (hτ : ∑ i ∈ s, Yτ i = 0) (hZ : ∑ i ∈ s, (Y i).Z = 0) (hΛ : ∑ i ∈ s, (Y i).Λ = 0)
    (hω : ∑ i ∈ s, ω i = 0) :
    ∑ i ∈ s, 1 / Le i * m.L (Y i) = 0 := by
  have hsum := Finset.sum_congr rfl h19
  simp only [Finset.sum_add_distrib] at hsum
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hτ, hZ, hΛ, hω] at hsum
  linear_combination (-1 : ℝ) * hsum

/-- A two-species state with `Σ Y_i = 1`, `Σ ∂Y_i/∂Z = 0`, and `∂²Y_i/∂Z² = (1, −1)`. -/
def Ycex : Fin 2 → MJet := ![⟨1 / 2, 1, 0, 1, 0, 0⟩, ⟨1 / 2, -1, 0, -1, 0, 0⟩]

/-- **Eq. (19) is inconsistent with `Σ Y_i = 1`.** For the state `Ycex` with `Le = (1/2, 1)`,
`ρ = 1`, and `χ_ZZ = 2` (Mueller's convention), no choice of time derivatives, sources with
`Σ ω̇_i = 0`, and manifold velocities makes (19) hold for both species. -/
theorem eq19_counterexample (Yτ ω : Fin 2 → ℝ) (ρ ωZ ωΛ : ℝ) (hτ : ∑ i, Yτ i = 0)
    (hω : ∑ i, ω i = 0) :
    ¬ ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      ρ * Yτ i + (Ycex i).Z * ωZ + (Ycex i).Λ * ωΛ
        = 1 / (![1 / 2, 1] : Fin 2 → ℝ) i * (⟨1, 2, 0, 0⟩ : Mix).L (Ycex i) + ω i := by
  intro h
  have hZ : ∑ i, (Ycex i).Z = 0 := by norm_num [Ycex, Fin.sum_univ_two]
  have hΛ : ∑ i, (Ycex i).Λ = 0 := by norm_num [Ycex, Fin.sum_univ_two]
  have hc := eq19_sum_constraint Finset.univ ⟨1, 2, 0, 0⟩ Ycex ![1 / 2, 1] Yτ ω ρ ωZ ωΛ h hτ
    hZ hΛ hω
  norm_num [Ycex, Fin.sum_univ_two, Mix.L] at hc

end Nguyen2010

end PDRM
