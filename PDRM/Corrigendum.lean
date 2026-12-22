import PDRM.Mueller2020.Equilibrium
import PDRM.Mueller2020.Conditional
import PDRM.Mueller2020.WeakForm
import PDRM.Mueller2020.DifferentialDiffusion
import PDRM.Mueller2020.DissipationModels
import PDRM.Novoselov2021.Projection
import PDRM.Novoselov2021.NonlinearReference
import PDRM.Novoselov2021.DissipationModels
import PDRM.References.Peters2000
import PDRM.References.Nguyen2010
import PDRM.References.Bray2005
import PDRM.References.Flamelets

/-!
# Corrigendum: the remaining item and an index

Equation numbers refer to M. E. Mueller, Combust. Flame 214 (2020) 287–305, cited as (M·),
and to A. G. Novoselov, B. A. Perry, M. E. Mueller, Combust. Flame 231 (2021) 111475.

This file proves corrigendum item Q2, on when a solution of (M30) has a pseudo-time, whose
theorems do not belong to a single file of the formalization, and then lists, for every item
and remark of `CORRIGENDUM.md`, the theorems and definitions it cites. Each entry of the
index is an `example` that names the declaration, so a misspelled or missing name makes the
build fail. `CORRIGENDUM.md` and `corrigendum.pdf` give the same list in plain language.

Item labels follow `CORRIGENDUM.md`. For Mueller (2020), E marks an equation error and Q a
statement that needs qualification; N, P, B, and G label the items for Novoselov et al.
(2021), Peters (2000), Bray et al. (2005), and Nguyen et al. (2010). The P, B, and G entries
cite equations by the numbers of those works. Each work also has statements that were checked
and found correct and deserve a remark; their theorems are indexed too. The entries are
grouped by item, in the order of `CORRIGENDUM.md`; their order has no effect on the check.

## Main results

* `pseudo_time_compatibility` — corrigendum item Q2: a twice continuously differentiable
  pseudo-time `t(Z, Λ)` with `(∂t/∂Λ)_Z = ρ/ṁ*_Λ`, constant along `dΛ/dZ = b`, forces
  `∂P/∂Z + ∂Q/∂Λ = 0`, where `P = ρ/ṁ*_Λ` and `Q = bρ/ṁ*_Λ`.
* `no_pseudo_time` — corrigendum item Q2: where `∂P/∂Z + ∂Q/∂Λ ≠ 0`, no twice-differentiable
  pseudo-time exists, so a solution of (M30) with independently modeled `b` and `ṁ*_Λ` is not
  an unsteady flamelet there.
-/

noncomputable section

namespace PDRM

namespace Corrigendum

/-! ### Q2: when a solution of (M30) has a pseudo-time -/

/-- **Corrigendum Q2.** Suppose a pseudo-time `t(Z, Λ)` exists with `(∂t/∂Λ)_Z = ρ/ṁ*_Λ` and
`t` constant along `dΛ/dZ = b`, so that `∂t/∂Z = −bρ/ṁ*_Λ`. Write `P = ρ/ṁ*_Λ` and
`Q = bρ/ṁ*_Λ` as functions on the manifold. Differentiating `∂t/∂Λ = P` in `Z` and
`∂t/∂Z = −Q` in `Λ` gives two expressions for the single mixed partial that `MJet` stores (so
`t` is twice continuously differentiable), and these force `∂P/∂Z + ∂Q/∂Λ = 0`. -/
theorem pseudo_time_compatibility (t P Q : MJet) (hΛZ : t.ZΛ = P.Z) (hZΛ : t.ZΛ = -Q.Λ) :
    P.Z + Q.Λ = 0 := by
  linear_combination hZΛ - hΛZ

/-- **Corrigendum Q2, no pseudo-time.** Where `∂P/∂Z + ∂Q/∂Λ ≠ 0`, no twice-differentiable
pseudo-time exists, so a solution of (M30) with independently modeled `b` and `ṁ*_Λ` is not an
unsteady flamelet there. -/
theorem no_pseudo_time (P Q : MJet) (h : P.Z + Q.Λ ≠ 0) :
    ¬ ∃ t : MJet, t.ZΛ = P.Z ∧ t.ZΛ = -Q.Λ := by
  rintro ⟨t, h1, h2⟩
  exact h (by linear_combination h2 - h1)

/-! ### Index -/

/-! #### Mueller (2020), equation errors -/

-- E1 (M61): corrected form, condition for the printed form, unity-Lewis case, counterexample.
example := @Mueller2020.eq61_corrected
example := @Mueller2020.eq61_printed_iff
example := @Mueller2020.eq61_unity_Le
example := @Mueller2020.eq61_counterexample

/-! #### Mueller (2020), statements that need qualification -/

-- Q1 (Section 2.1): no reference has ∂f/∂Λ ≠ 0 at the streams; for (M15),
-- ∂f/∂Λ = Y_R,eq − Y_R,u.
example := @Mueller2020.linRef_Λ_eq_zero_iff
example := @Mueller2020.reference_source_undetermined
-- Q2 (Section 2.2.2): a pseudo-time exists only if ∂(ρ/ṁ*_Λ)/∂Z + ∂(bρ/ṁ*_Λ)/∂Λ = 0.
example := @pseudo_time_compatibility
example := @no_pseudo_time
example := @Mueller2020.eq30
example := @Mueller2020.eq34
-- Q3 ((M35)): a normalized kernel whose width varies with position need not commute with
-- differentiation; the commutation is an explicit assumption of FilterCalculus.
example := @Mueller2020.variable_kernel_not_commuting
example := @Mueller2020.twoPointFilter
example := @Mueller2020.FilterCalculus
-- Q4 (after (M52)): the "effective advection" terms combine with molecular diffusion into
-- physical-space diffusion of the conditional means.
example := @Mueller2020.eq52_molecular_combine
-- Q5 (Section 4): (M60) is correct; it needs ρχ_ZZ, ρχ_ΛΛ, and ρD as functions on the
-- manifold.
example := @Mueller2020.eq60
example := @Mueller2020.driftZ_geometric
example := @Mueller2020.driftΛ_geometric

/-! #### Mueller (2020), checked and found correct -/

-- (M4)–(M5): the chain rule for a presumed dependence Y_k = Y_k(Z, Λ).
example := @MJet.comp
-- (M16): exact for a linear unburned profile, as under the unity Lewis numbers of Section 2.
example := @Mueller2020.eq16_general
example := @Mueller2020.eq16_printed
example := @Mueller2020.eq16_printed_iff
example := @Mueller2020.eq16_printed_counterexample
-- (M20)–(M23): the chemical sources drop out of (M20) as χ_ΛΛ → ∞, which gives the rearranged
-- second expression of (M23).
example := @Mueller2020.eq23_exact
example := @Mueller2020.eq23_rearranged
example := @Mueller2020.eq23_limit
-- Section 2.2.1: the χ_ΛΛ term of (M22) vanishes exactly for a reference linear in Λ, as the
-- paper says of Bray et al. (2005).
example := @Mueller2020.eq22_mixing_term_zero_iff
example := @Mueller2020.linRef_ΛΛ
example := @Bray2005.eq10_eq_mueller16
-- (M54): the reference term vanishes exactly when the divergence of its conditional
-- turbulent flux does; it need not vanish outside the equilibrium limit.
example := @Mueller2020.eq54_reference_lagrangian
example := @Mueller2020.reference_molecular_cancel
example := @Mueller2020.eq54_reference_term_nonzero
-- (M57): the correction-velocity terms make the diffusive fluxes sum to zero.
example := @Mueller2020.eq57_sum_zero
example := @Mueller2020.eq57_no_correction_counterexample
-- Section 4: D is the thermal diffusivity; another temperature diffusivity adds a drift.
example := @Mueller2020.temperature_diffusivity
-- p. 297: the printed equations with non-unity Lewis numbers, (M60) (indexed under Q5) and
-- (M62).
example := @Mueller2020.eq62

/-! #### Novoselov et al. (2021) -/

-- N1 (Conclusions): zero χ_ΛΛ is the nonpremixed limit, not the premixed one.
example := @Novoselov2021.chiΛΛ_zero_imp_chiZΛ_zero
example := @Novoselov2021.chiΛΛ_zero_gives_eq35
example := @Novoselov2021.conclusions_premixed_counterexample
-- N2 (Eqs. (48)–(50)): the alignment model is realizable for every δ_Z exactly when |s| ≤ 1.
example := @Novoselov2021.alignment_realizable_iff
example := @Novoselov2021.eq50_realizable
example := @Novoselov2021.alignment_sign
-- Checked and found correct: Scholtissek et al.'s Eq. (22) is Eq. (14); Eq. (16).
example := @Novoselov2021.scholtissek22_eq_eq14
example := @Novoselov2021.eq16

/-! #### Peters (2000) -/

-- P1 ((2.292)): the factor 1/2 is missing.
example := @Peters2000.P1_reaction_zone
example := @Peters2000.P1_outside
example := @Peters2000.P1_printed_differs
-- P2 ((3.147)): the diffusivity of the filtered mixture fraction.
example := @Peters2000.P2_relative_difference
-- Checked and found correct: the effective Lewis number of (2.291) and (3.153).
example := @Peters2000.effLe_laminar
example := @Peters2000.effLe_unity
example := @Peters2000.turbBranch_lt_one
example := @Peters2000.effLe_sub_turbBranch
example := @Peters2000.effLe_sub_one
-- Checked and found correct: the planar drift (3.139)–(3.140) is the planar part of (M60).
example := @Flamelets.peters_3_139

/-! #### Bray et al. (2005) -/

-- B1 (Eq. (5)): the cross term needs a factor 2.
example := @Bray2005.eq5
example := @Bray2005.eq5_printed_iff
example := @Bray2005.eq5_cross_term_nonzero
-- B2 (after Eq. (12)): the sign of the progress-variable source.
example := @Bray2005.eq9_dYdc
example := @Bray2005.source_sign
-- Checked and found correct: Eqs. (10)–(12) are (M16); Bray2005.eq10_eq_mueller16 is indexed
-- under Section 2.2.1 above.

/-! #### Nguyen et al. (2010) -/

-- With their convention for the dissipation rates, their mixing operator is ℒ.
example := @Nguyen2010.mixing_eq_L
-- G1 (p. 47): a small progress-variable dissipation rate is not the nonpremixed limit.
example := @Mueller2020.aligned_chiΛΛ_zero_iff
-- G2 (Eq. (25)): the argument of erfc⁻¹ leaves (0, 2) for rich mixtures; the map in (M64)
-- avoids the problem.
example := @Mueller2020.nguyen25_arg_gt_two_iff
example := @Mueller2020.nguyen25_rich_cases
example := @Mueller2020.nguyen25_arg_out_of_range
example := @Mueller2020.zmap_mem
example := @Mueller2020.zmap_one
-- G3 (Eq. (19)): inconsistent with Σ Y_i = 1 for non-unity Lewis numbers.
example := @Nguyen2010.eq19_sum_constraint
example := @Nguyen2010.eq19_counterexample

end Corrigendum

end PDRM
