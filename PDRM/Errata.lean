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
# Errata: the remaining items and an index

This file proves the errata items that do not belong to a single section of the papers, and
then lists, for every erratum with mathematical content, the theorems that settle it. Each
entry of the index is an `example` that names the theorem, so a misspelled or missing name
makes the build fail. `ERRATA.md` and `docs/errata.pdf` give the same list in plain language.

Item labels follow `ERRATA.md`. For Mueller (2020), E marks an equation error and Q a
statement that needs qualification; N, P, B, and G label the items for Novoselov et al.
(2021), Peters (2000), Bray et al. (2005), and Nguyen et al. (2010).
-/

noncomputable section

namespace PDRM

namespace Errata

/-! ## E3: the source in (M56) -/

/-- **E3.** In (M56) the source is written `ρ ẇ_k`, while (M58) and (M60)–(M62) use `ṁ_k`.
The two agree when `ẇ_k = ṁ_k/ρ`. -/
theorem e3_source_notation (ρ mdot : ℝ) (hρ : ρ ≠ 0) : ρ * (mdot / ρ) = mdot := by
  linear_combination mdot * mul_inv_cancel₀ hρ

/-! ## Q4: when a solution of (M30) has a pseudo-time -/

/-- **Q4.** Suppose a pseudo-time `t(Z, Λ)` exists with `(∂t/∂Λ)_Z = ρ/ṁ*_Λ` and `t` constant
along `dΛ/dZ = b`, so that `∂t/∂Z = −bρ/ṁ*_Λ`. Write `P = ρ/ṁ*_Λ` and `Q = bρ/ṁ*_Λ` as
functions on the manifold. Differentiating `∂t/∂Λ = P` in `Z` and `∂t/∂Z = −Q` in `Λ` gives
two expressions for the single mixed partial that `MJet` stores (so `t` is twice continuously
differentiable), and these force `∂P/∂Z + ∂Q/∂Λ = 0`. -/
theorem q4_pseudo_time (t P Q : MJet) (hΛZ : t.ZΛ = P.Z) (hZΛ : t.ZΛ = -Q.Λ) :
    P.Z + Q.Λ = 0 := by
  linear_combination hZΛ - hΛZ

/-- **Q4, no pseudo-time.** Where `∂P/∂Z + ∂Q/∂Λ ≠ 0`, no twice-differentiable pseudo-time
exists, so a solution of (M30) with independently modeled `b` and `ṁ*_Λ` is not an unsteady
flamelet there. -/
theorem q4_no_pseudo_time (P Q : MJet) (h : P.Z + Q.Λ ≠ 0) :
    ¬ ∃ t : MJet, t.ZΛ = P.Z ∧ t.ZΛ = -Q.Λ := by
  rintro ⟨t, h1, h2⟩
  exact h (by linear_combination h2 - h1)

/-! ## Index -/

/-! ### Mueller (2020), equation errors -/

-- E1 (M61): corrected form, condition for the printed form, unity-Lewis case, counterexample.
example := @Mueller2020.eq61_corrected
example := @Mueller2020.eq61_printed_iff
example := @Mueller2020.eq61_unity_Le
example := @Mueller2020.eq61_counterexample
-- E2 (M23): the first expression needs the second derivative.
example := @Mueller2020.eq23_exact
example := @Mueller2020.eq23_rearranged
example := @Mueller2020.eq23_printed_counterexample
-- E3 (M56): notation.
example := @e3_source_notation
-- E4 (M16): general form, condition for the printed form, counterexample.
example := @Mueller2020.eq16_general
example := @Mueller2020.eq16_printed
example := @Mueller2020.eq16_printed_iff
example := @Mueller2020.eq16_printed_counterexample

/-! ### Mueller (2020), statements that need qualification -/

-- Q2: ∂f/∂Λ ≠ 0 is a property of f; it fails at the streams for (M15).
example := @Mueller2020.linRef_Λ_eq_zero_iff
example := @Mueller2020.q2_source_undetermined
-- Q3: the χ_ΛΛ term of (M22) vanishes identically for a linear reference.
example := @Mueller2020.eq22_mixing_term_zero_iff
example := @Mueller2020.linRef_ΛΛ
example := @Bray2005.eq10_eq_mueller16
-- Q4: a pseudo-time exists only if ∂(ρ/ṁ*_Λ)/∂Z + ∂(bρ/ṁ*_Λ)/∂Λ = 0.
example := @q4_pseudo_time
example := @q4_no_pseudo_time
example := @Mueller2020.eq30
example := @Mueller2020.eq34
-- Q5: the "effective advection" terms combine with molecular diffusion into
-- physical-space diffusion of the conditional means.
example := @Mueller2020.eq52_molecular_combine
-- Q6: (M60) is correct; it needs ρD·ρχ on the manifold; the correction velocity is needed.
example := @Mueller2020.eq60
example := @Mueller2020.driftZ_geometric
example := @Mueller2020.driftΛ_geometric
example := @Mueller2020.eq57_sum_zero
example := @Mueller2020.eq57_no_correction_counterexample
-- Q7: curvatures in the drift and coupling through the correction velocity.
example := @Mueller2020.eq62
-- Q8: D must be the thermal diffusivity.
example := @Mueller2020.temperature_diffusivity
-- Q9: a position-dependent kernel does not commute with differentiation.
example := @Mueller2020.q9_variable_kernel

/-! ### Mueller (2020), checked and found correct -/

-- (M54): the reference term vanishes exactly when the divergence of its conditional
-- turbulent flux does; it need not vanish outside the equilibrium limit.
example := @Mueller2020.eq54_reference_lagrangian
example := @Mueller2020.reference_molecular_cancel
example := @Mueller2020.eq54_reference_term_nonzero

/-! ### Novoselov et al. (2021) -/

-- N1 (Conclusions): zero χ_ΛΛ is the nonpremixed limit, not the premixed one.
example := @Novoselov2021.chiΛΛ_zero_imp_chiZΛ_zero
example := @Novoselov2021.chiΛΛ_zero_gives_eq35
example := @Novoselov2021.conclusions_premixed_counterexample
-- N2 (Eqs. 48–50): the alignment model is realizable for every δ_Z exactly when |s| ≤ 1.
example := @Novoselov2021.alignment_realizable_iff
example := @Novoselov2021.eq50_realizable
example := @Novoselov2021.alignment_sign

/-! ### Peters (2000) -/

-- P1: the factor 1/2 in (2.292).
example := @Peters2000.P1_reaction_zone
example := @Peters2000.P1_outside
example := @Peters2000.P1_printed_differs
-- P2: diffusivity of the filtered mixture fraction.
example := @Peters2000.P2_relative_difference
-- P3: the two branches of (2.291) as limits of one expression.
example := @Peters2000.effLe_laminar
example := @Peters2000.effLe_unity
example := @Peters2000.turbBranch_lt_one
example := @Peters2000.effLe_sub_turbBranch
example := @Peters2000.effLe_sub_one

/-! ### Bray et al. (2005) -/

-- B1: the cross term of (5) needs a factor 2.
example := @Bray2005.eq5
example := @Bray2005.eq5_printed_iff
example := @Bray2005.eq5_cross_term_nonzero
-- B2: the sign of the progress-variable source.
example := @Bray2005.eq9_dYdc
example := @Bray2005.source_sign

/-! ### Nguyen et al. (2010) -/

-- G1: (19) is inconsistent with Σ Y_i = 1 for non-unity Lewis numbers.
example := @Nguyen2010.eq19_sum_constraint
example := @Nguyen2010.eq19_counterexample
-- G2: the argument of erfc⁻¹ in (25) leaves (0, 2) for rich mixtures; the map in (M64)
-- avoids the problem.
example := @Mueller2020.nguyen25_arg_out_of_range
example := @Mueller2020.nguyen25_arg_gt_two_iff
example := @Mueller2020.nguyen25_rich_cases
example := @Mueller2020.zmap_mem
example := @Mueller2020.zmap_one
-- G3: a small progress-variable dissipation rate is not the nonpremixed limit.
example := @Mueller2020.aligned_chiΛΛ_zero_iff

end Errata

end PDRM
