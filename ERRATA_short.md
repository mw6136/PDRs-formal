# Errata

This file lists the errors found in Mueller (2020), Novoselov, Perry & Mueller (2021), and
the earlier work they build on, with the correction and the Lean theorem that settles each
one. The kinds of result are:

- **proof**: the corrected statement is proved from the paper's own hypotheses;
- **iff**: the exact condition under which the printed statement holds is proved;
- **counterexample**: a specific state is exhibited in which the printed statement fails.

Theorem names are given relative to the `PDRM` namespace (for example,
`Mueller2020.eq61_corrected` is in `PDRM/Mueller2020/DifferentialDiffusion.lean`). The file
`PDRM/Errata.lean` names every theorem below, so the list is checked by the build.

The labels for Mueller (2020) follow Section 9 of the notes *Non-Equilibrium
Generalized-Progress-Variable Manifolds with Differential Diffusion* (M. D. Walker); equation
numbers (M·) refer to Mueller (2020).

## Mueller (2020)

### Equation errors

| No. | Location | As printed | Correction | Lean |
|---|---|---|---|---|
| E1 | (M61), p. 297 | Last group `Σ_k (c_p,k/c_p − 1) ℬ[Y_k, T]`, with `ℬ[a, b] = ρχ_ZZ/2 a_Z b_Z + ρχ_ZΛ/2 (a_Z b_Λ + a_Λ b_Z) + ρχ_ΛΛ/2 a_Λ b_Λ` | `Σ_k (c_p,k/c_p − 1) Le_k⁻¹ (ℬ[Y_k, T] + (Y_k/W) ℬ[W, T])` (notes Eq. 6.2). The factor `1/Le_k` and the molar-mass gradient are missing; the printed form is right for unity Lewis numbers. | proof: `Mueller2020.eq61_corrected`; iff: `Mueller2020.eq61_printed_iff`; proof of the unity-Lewis case: `Mueller2020.eq61_unity_Le`; counterexample: `Mueller2020.eq61_counterexample` (two species, `Le = (1/2, 1)`: the two last groups differ by `−1/2`) |
| E2 | (M23), p. 291 | First expression `∂Y_k/∂Λ ṁ_Λ = (ρχ_ΛΛ/2) ∂Y_k/∂Λ` | `(ρχ_ΛΛ/2) ∂²Y_k/∂Λ²`, which is (M20) without `ṁ_k`. The rearranged second expression of (M23) is correct. | proof: `Mueller2020.eq23_exact`, `Mueller2020.eq23_rearranged`; counterexample: `Mueller2020.eq23_printed_counterexample` |
| E3 | (M56), p. 296 | Source `ρ ẇ_k` | `ṁ_k`, as in (M58) and (M60)–(M62); otherwise `ẇ_k` must be defined as `ṁ_k/ρ`. | notation only: `Errata.e3_source_notation` |
| E4 | (M16), p. 291 | `(ρχ_ZZ/2) (d²Y_R,eq/dZ²) Λ` | In general `(ρχ_ZZ/2) [Λ d²Y_R,eq/dZ² + (1 − Λ) d²Y_R,u/dZ²]`. The printed form assumes a linearly mixed unburned state (`d²Y_R,u/dZ² = 0`), true for unity Lewis numbers; the assumption should be stated. | proof: `Mueller2020.eq16_general`, `Mueller2020.eq16_printed` (under the assumption); iff: `Mueller2020.eq16_printed_iff`; counterexample: `Mueller2020.eq16_printed_counterexample` |

### Statements that need qualification

| No. | Location | Qualification | Lean |
|---|---|---|---|
| Q1 | (M4)–(M5), pp. 289–290 | The "coordinate transformation" `(t, x_j) → (Z, Λ)` cannot be invertible; (M4)–(M5) are the chain rule for a presumed dependence `Y_k = Y_k(Z, Λ)`. | none needed: every theorem here states the presumed dependence as a hypothesis (`MJet.comp`) |
| Q2 | Section 2.1, p. 290 | The requirement is `∂f/∂Λ ≠ 0`, a property of the chosen `f`. For (M15) it fails at `Z = 0` and `Z = 1`, where `Y_R,eq = Y_R,u`, and `ṁ_Λ` is a 0/0 limit there. | proof: `Mueller2020.linRef_Λ_eq_zero_iff`, `Mueller2020.q2_source_undetermined` |
| Q3 | Section 2.2.1, p. 291 | For a linear normalized progress variable (the definition attributed to Bray et al.) the `χ_ΛΛ` term vanishes identically, so Bray et al.'s statement is correct for that definition; the criticism applies only to nonlinear references. | iff: `Mueller2020.eq22_mixing_term_zero_iff`; proof: `Mueller2020.linRef_ΛΛ`, `Bray2005.eq10_eq_mueller16` |
| Q4 | Section 2.2.2, p. 292 | (M30)–(M31) are the unsteady flamelet equations for any family of unsteady flamelets. A solution with independently modeled `b` and `ṁ*_Λ` has a pseudo-time only if `∂(ρ/ṁ*_Λ)/∂Z + ∂(bρ/ṁ*_Λ)/∂Λ = 0` (notes Eq. 6.7). | proof: `Errata.q4_pseudo_time`; counterexample to the converse: `Errata.q4_no_pseudo_time`; (M30), (M34): `Mueller2020.eq30`, `Mueller2020.eq34` |
| Q5 | Text after (M52), p. 295 | Combined with molecular diffusion, the "effective advection" terms reduce to physical-space diffusion of the conditional means (notes Eq. 5.11). | proof: `Mueller2020.eq52_molecular_combine` |
| Q6 | Section 4, pp. 296–297 | (M60) is correct. In three dimensions it requires `ρχ_ZZ`, `ρχ_ΛΛ`, and `ρD` to be functions on the manifold, since their `Z` and `Λ` derivatives appear (the curvature identity uses that `ρD·ρχ_ZZ` and `ρD·ρχ_ΛΛ` are). The correction-velocity terms are required for `Σ Y_k = 1` whatever their size. | proof: `Mueller2020.eq60` (verbatim), `Mueller2020.driftZ_geometric`, `Mueller2020.driftΛ_geometric`, `Mueller2020.eq57_sum_zero`; counterexample without the correction velocity: `Mueller2020.eq57_no_correction_counterexample` |
| Q7 | Section 4, p. 297 | With differential diffusion the formulation needs the curvatures `κ_Z`, `κ_Λ` and derivatives of the dissipation rates, and `ṁ_Λ` couples to every species through the correction velocity. | proof: `Mueller2020.eq60`, `Mueller2020.eq62` |
| Q8 | Section 2 vs. Section 4 | For (M58), (M60), and (M61), `D` must be the thermal diffusivity `λ/(ρc_p)`, with `Le_k = D/D_k`. | proof: `Mueller2020.temperature_diffusivity` (any other ratio adds a drift) |
| Q9 | (M35), p. 293 | A kernel that varies with `(t, x_j)` does not commute with differentiation; (M43)–(M45) assume commutation. | counterexample: `Mueller2020.q9_variable_kernel`; the commutation is an explicit assumption in `Mueller2020.FilterCalculus` |

## Novoselov, Perry & Mueller (2021)

| No. | Location | As printed | Correction | Lean |
|---|---|---|---|---|
| N1 | Section 5 (Conclusions) | "zero generalized progress variable dissipation rate corresponds to premixed combustion" | "… corresponds to **nonpremixed** combustion". By realizability, `χ_ΛΛ = 0` forces `χ_ZΛ = 0`, and Eq. (26) becomes the nonpremixed Eq. (35), as Section 3.2.2 says. | proof: `Novoselov2021.chiΛΛ_zero_imp_chiZΛ_zero`, `Novoselov2021.chiΛΛ_zero_gives_eq35`; counterexample: `Novoselov2021.conclusions_premixed_counterexample` |
| N2 | Eqs. (48)–(50), Section 4.2 | `a = s tanh(2(Z_st − Z)/δ_Z)`, with `s` "positive, zero, or negative" | The alignment is a cosine (Eq. 47), so the model needs `|a| ≤ 1`. With `δ_Z` a free parameter, as in the paper, the model satisfies `|a| ≤ 1` on `[0, 1]` for every `δ_Z` exactly when `|s| ≤ 1`; the bound should be stated. The value used, `s = 1`, is admissible. | iff: `Novoselov2021.alignment_realizable_iff`; proof: `Novoselov2021.eq50_realizable`, and the sign pattern claimed in the text, `Novoselov2021.alignment_sign` |

Checked and found correct: Eq. (7) (Mueller's (13)); the orthogonalization (11)–(12) and
Eq. (16); the total derivative (15)/(17); the equivalence of (13)/(18) with (7); Eq. (19);
the projection (22); Eq. (29); the limits (33)–(36), including the zeros of `ṁ_Λ` on the
S-curve; the gradients (39)–(40); the profiles (41)–(46) (normalization at `Z_st`, footnote 5,
the maximum of the `α = 3`, `β = 4` profile at `Z = 2/5 < 1/2`, and the deconvolution (45)).
The description of Scholtissek et al. (2020) is accurate: their Eqs. (22) and (27) are
Eqs. (14) and (13) here, and the cross-dissipation rate enters through Eq. (16)
(`Novoselov2021.scholtissek22_eq_eq14`, `Novoselov2021.eq16`).

## Peters (2000), *Turbulent Combustion*

| No. | Location | Note | Lean |
|---|---|---|---|
| P1 | (2.292) | Reads `∂(ρχ L̂e_i⁻¹ ∂ψ_i/∂G)/∂G`. Combining (2.278) and (2.285) with (2.289)–(2.291) gives `∂(ρχ (2 L̂e_i)⁻¹ ∂ψ_i/∂G)/∂G`; the factor 1/2 is missing. | proof: `Peters2000.P1_reaction_zone`, `Peters2000.P1_outside`; counterexample: `Peters2000.P1_printed_differs` |
| P2 | (3.147) | Gives the filtered mixture fraction the diffusivity `D̂ + D_i`. A single mixture fraction diffuses with its own molecular diffusivity, `D̂ + D`; the relative difference `(D_i − D)/(D̂ + D)` is immaterial where (3.153) is used (`D̂ ≫ D, D_i`). | proof: `Peters2000.P2_relative_difference` |
| P3 | (2.291), (3.153) | The two branches are limits of `L̂e_i = (D̂ + D)/(D̂ + D_i)` (notes Eq. 7.4). The turbulent branch `D̂/(D̂ + D_i)` assigns `L̂e_i < 1` to a unity-Lewis species when `D̂` is finite; the single expression does not. | proof: `Peters2000.effLe_laminar`, `Peters2000.effLe_unity`, `Peters2000.turbBranch_lt_one`, `Peters2000.effLe_sub_turbBranch`, `Peters2000.effLe_sub_one` |

Peters' planar drift (3.139)–(3.140) agrees with the planar part of Mueller's (60):
`Flamelets.peters_3_139`.

## Bray, Domingo & Vervisch (2005)

Bray et al. define `χ = D ∇·∇`, without the factor 2 of Mueller (2020).

| No. | Location | As printed | Correction | Lean |
|---|---|---|---|---|
| B1 | Eq. (5) | Cross term `∂²Y_i/∂c∂Z ρχ_{Z,c}` | `2 ∂²Y_i/∂c∂Z ρχ_{Z,c}`. Their Eq. (11) for `A` has the factor 2, so (10)–(12) are right. | proof: `Bray2005.eq5`; iff: `Bray2005.eq5_printed_iff`; counterexample: `Bray2005.eq5_cross_term_nonzero` |
| B2 | Text after Eq. (12) | `ω̇_c = ω̇_F/(Y_F0 Z − Y_F^Eq)` | `ω̇_c = −ω̇_F/(Y_F0 Z − Y_F^Eq)`, because `∂Y_F/∂c = −(Y_F0 Z − Y_F^Eq)` for definition (9); this is the form used in their Eq. (19). | proof: `Bray2005.eq9_dYdc`; counterexample: `Bray2005.source_sign` |

Their Eqs. (10)–(12) are Mueller's (16) with `Y_R,u = Y_F0 Z` and `χ = 2χ^B`:
`Bray2005.eq10_eq_mueller16`.

## Nguyen, Vervisch, Subramanian & Domingo (2010)

Nguyen et al. define `χ_jk = (λ/ρc_p) ∇φ_j·∇φ_k`, without the factor 2; with that convention
their mixing operator is Mueller's `ℒ` (`Nguyen2010.mixing_eq_L`).

| No. | Location | Note | Lean |
|---|---|---|---|
| G1 | Eq. (19) | The species equation carries `1/Le_i` on the mixing term but no differential-diffusion drift or correction velocity. Summed over species it forces `Σ_i Le_i⁻¹ ℒ[Y_i] = 0`, so for non-unity Lewis numbers it is not consistent with `Σ Y_i = 1`. | proof: `Nguyen2010.eq19_sum_constraint`; counterexample: `Nguyen2010.eq19_counterexample` |
| G2 | Eq. (25) | `b(Z) = b_s exp[−2(erfc⁻¹(Z/Z_s))²]` needs `Z/Z_s < 2`, so it is defined only for `Z < 2Z_s = 0.354` and vanishes at `Z = 2Z_s`, not at the fuel stream as stated. The rich flames at `φ = 2.8` (`Z_R = 0.38`) and `φ = 3.5` are outside that range. Mueller's map in (64) sends `[0, 1]` onto `[0, 2]` and avoids the problem. | proof: `Mueller2020.nguyen25_arg_gt_two_iff`, `Mueller2020.nguyen25_rich_cases`, `Mueller2020.nguyen25_arg_out_of_range`; the fix: `Mueller2020.zmap_mem`, `Mueller2020.zmap_one` |
| G3 | p. 47 | The nonpremixed limit is said to correspond to a small progress-variable dissipation rate. On a nonpremixed flamelet the gradients are aligned, `χ_Yc = b² χ_Z`, which vanishes only if the progress variable does not vary across the flamelet (Mueller 2020, Section 2.2.2). | iff: `Mueller2020.aligned_chiΛΛ_zero_iff` |