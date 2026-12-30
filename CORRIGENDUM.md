# Corrigendum

This file lists the errors found in Mueller (2020), in Novoselov, Perry & Mueller (2021),
and in the earlier work they build on or compare against, with the correction and the Lean
theorem that settles each one, followed for each work by the statements that were checked and
found correct but deserve a remark. A typeset version is in [corrigendum.pdf](corrigendum.pdf)
(source: [corrigendum.tex](corrigendum.tex)). Cross-reference, notation, typographical, and
reference-list errors have no mathematical content; those in Mueller (2020) and in Novoselov,
Perry & Mueller (2021) are listed in [TYPOS.md](TYPOS.md).

Each item is settled in one of three ways:

- **proof**: the corrected statement, or the qualification, is proved from the paper's own
  hypotheses;
- **iff**: the condition under which the printed statement holds is proved, in both
  directions;
- **counterexample**: a specific state is exhibited in which the printed statement fails.

Errors are statements that are false as printed. Statements that need qualification are true
under a condition or in a sense that the paper does not state.

Theorem names are given relative to the `PDRM` namespace (for example,
`Mueller2020.eq61_corrected` is in `PDRM/Mueller2020/DifferentialDiffusion.lean`). The file
`PDRM/Corrigendum.lean` names every theorem below, so the list is checked by the build.

Equation numbers (M·) refer to Mueller (2020), and its page numbers are those of the journal
(287–305). For the other works, equation numbers are those of the work itself.

## Mueller (2020)

### Equation errors

| No. | Location | As printed | Correction | Lean |
| --- | --- | --- | --- | --- |
| E1 | (M61), p. 297 | Last group $`\sum_k\,(c_{p,k}/c_p - 1)\,\mathcal{B}[Y_k, T]`$, with the bilinear form $`\mathcal{B}`$ displayed below the table | The group displayed below the table, which follows from (M57)–(M58) with $`\lambda/c_p = \rho D`$. The factor $`1/\mathrm{Le}_k`$ and the molar-mass gradient are missing; the printed form is correct for unity Lewis numbers, and more generally exactly when the two last groups agree. | proof: `Mueller2020.eq61_corrected`; iff: `Mueller2020.eq61_printed_iff`; proof of the unity-Lewis case: `Mueller2020.eq61_unity_Le`; counterexample: `Mueller2020.eq61_counterexample` (two species with $`\mathrm{Le} = (1/2, 1)`$, for which the two last groups differ by $`-1/2`$) |

**E1.** The printed group uses the bilinear form

```math
\mathcal{B}[a, b] = \frac{\rho\chi_{ZZ}}{2}\,\frac{\partial a}{\partial Z}\,\frac{\partial b}{\partial Z} + \frac{\rho\chi_{Z\Lambda}}{2}\left(\frac{\partial a}{\partial Z}\,\frac{\partial b}{\partial \Lambda} + \frac{\partial a}{\partial \Lambda}\,\frac{\partial b}{\partial Z}\right) + \frac{\rho\chi_{\Lambda\Lambda}}{2}\,\frac{\partial a}{\partial \Lambda}\,\frac{\partial b}{\partial \Lambda} \;.
```

The corrected last group is

```math
\sum_k\, \left(\frac{c_{p,k}}{c_p} - 1\right) \frac{1}{\mathrm{Le}_k} \left(\mathcal{B}[Y_k, T] + \frac{Y_k}{W}\,\mathcal{B}[W, T]\right) \;.
```

### Statements that need qualification

| No. | Location | Statement | Qualification | Lean |
| --- | --- | --- | --- | --- |
| Q1 | Section 2.1, pp. 290–291 | "the only requirement … is that it vary monotonically … to avoid division by zero"; the partial derivative of the reference with respect to $`\Lambda`$ must "never be zero" (after (M16)) | No reference can meet the requirement $`\partial f/\partial \Lambda \neq 0`$ at $`Z = 0`$ and $`Z = 1`$: there the unburned and equilibrium states coincide, so a reference that varies monotonically from its unburned to its equilibrium value is constant in $`\Lambda`$. For (M15), $`\partial Y_R/\partial \Lambda = Y_{R,\mathrm{eq}} - Y_{R,\mathrm{u}}`$ vanishes at the two streams, and $`\dot{m}_\Lambda`$ is a $`0/0`$ limit there, as Bray et al. (2005) note for their Eq. (9). | proof: `Mueller2020.linRef_Λ_eq_zero_iff`, `Mueller2020.reference_source_undetermined` |
| Q2 | Section 2.2.2, p. 292 | (M30)–(M31) "are exactly the same as the 'unsteady' nonpremixed flamelet equations" | True for any family of unsteady flamelets, with $`\dot{m}^{\ast}_\Lambda = \rho\,(\partial \Lambda/\partial t)_Z`$ and $`b = (\partial \Lambda/\partial Z)_t`$. Conversely, a solution with independently modeled $`b`$ and $`\dot{m}^{\ast}_\Lambda`$ has a pseudo-time only if the compatibility condition displayed below the table holds. | proof: `Corrigendum.pseudo_time_compatibility`; no pseudo-time where the condition fails: `Corrigendum.no_pseudo_time`; (M30) and (M34): `Mueller2020.eq30`, `Mueller2020.eq34` |
| Q3 | (M35), p. 293 | Kernel $`G(x'_j - x_j; t, x_j)`$ | A kernel that varies with $`(t, x_j)`$ does not commute with differentiation in general, even when it is normalized; (M43)–(M45) assume commutation. | counterexample: `Mueller2020.variable_kernel_not_commuting` (the normalized two-point filter `Mueller2020.twoPointFilter`, whose width varies with position); the commutation is an explicit assumption of `Mueller2020.FilterCalculus` |
| Q4 | Text after (M52), p. 295 | The last four terms "represent an effective advection velocity in mixture fraction and generalized progress variable space" | Individually, yes; but combined with the fourth term (molecular diffusion), the sample-space advection cancels. Under first-order closure, the net effect is physical-space diffusion of the conditional means plus a drift proportional to their gradient, both of which vanish for spatially uniform conditional means. | proof: `Mueller2020.eq52_molecular_combine` |
| Q5 | Section 4, pp. 296–297 | (M60) as a general result | (M60) is correct. In three dimensions, it requires $`\rho\chi_{ZZ}`$, $`\rho\chi_{\Lambda\Lambda}`$, and $`\rho D`$ to be functions on the manifold, since their $`Z`$ and $`\Lambda`$ derivatives appear; the curvature form of the drift uses that $`(\rho D)(\rho\chi_{ZZ})`$ and $`(\rho D)(\rho\chi_{\Lambda\Lambda})`$ are. This should be stated. | proof: `Mueller2020.eq60` (as printed), `Mueller2020.driftZ_geometric`, `Mueller2020.driftΛ_geometric` |

**Q2.** The compatibility condition for a pseudo-time is

```math
\frac{\partial}{\partial Z}\left(\frac{\rho}{\dot{m}^{\ast}_\Lambda}\right) + \frac{\partial}{\partial \Lambda}\left(\frac{b\rho}{\dot{m}^{\ast}_\Lambda}\right) = 0 \;.
```

### Checked and found correct

The other equations of Mueller (2020) formalized in this project hold as printed. The
following statements were checked and found correct; they deserve a remark.

**(M4)–(M5), the "coordinate transformation".** The paper calls the change of variables
$`(t, x_j) \,⇾\, (Z, \Lambda)`$ a coordinate transformation and notes that it is functionally
equivalent to projecting the governing equations onto the two-dimensional space of $`Z`$ and
$`\Lambda`$ (p. 290), under the implicit assumptions listed in Section 3.2 (p. 295). Four
variables cannot be mapped invertibly onto two: (M4)–(M5) are the chain rule for a presumed
dependence $`Y_k = Y_k(Z, \Lambda)`$, and no time-like coordinate survives, which is what makes the
result an equilibrium manifold. Every theorem here states the presumed dependence as a
hypothesis (`MJet.comp`).

**(M16).** (M16) holds as printed in the setting of Section 2, where every species has unity
Lewis number (p. 289): the unburned two-stream mixture is then linear in $`Z`$, so
$`\mathrm{d}^2 Y_{R,\mathrm{u}}/\mathrm{d}Z^2 = 0`$. For a curved unburned profile, which
Section 2 excludes, the source term carries the additional term

```math
\frac{\rho\chi_{ZZ}}{2}\,(1 - \Lambda)\,\frac{\mathrm{d}^2 Y_{R,\mathrm{u}}}{\mathrm{d}Z^2} \;.
```

Lean: the general
form, `Mueller2020.eq16_general`; the printed form for a linear unburned profile,
`Mueller2020.eq16_printed`; iff `Mueller2020.eq16_printed_iff`; the general form differs from
the printed one for a curved unburned profile, `Mueller2020.eq16_printed_counterexample`.

**(M20)–(M23) and the limit $`\chi_{\Lambda\Lambda} \,⇾\, \infty`$.** In this limit, Mueller (2020)
drops the chemical sources $`\dot{m}_k`$ and $`\dot{m}_R`$ from (M20) and (M22) and obtains the
rearranged second expression of (M23). That is correct: the source terms are rightly lost in
this limit, which is no error. Eliminating $`\dot{m}_\Lambda`$ between (M20) for species $`k`$ and
the same equation for the reference species gives, exactly,

```math
c\left(\frac{\partial Y_k}{\partial \Lambda}\,\frac{\partial^2 Y_R}{\partial \Lambda^2}
- \frac{\partial^2 Y_k}{\partial \Lambda^2}\,\frac{\partial Y_R}{\partial \Lambda}\right)
= \frac{\partial Y_R}{\partial \Lambda}\,\dot{m}_k - \frac{\partial Y_k}{\partial \Lambda}\,\dot{m}_R \;,
\qquad c = \frac{\rho\chi_{\Lambda\Lambda}}{2} \;.
```

The residual of the rearranged expression,

```math
\frac{\partial Y_k}{\partial \Lambda}\left(\frac{\partial Y_R}{\partial \Lambda}\right)^{-1}\frac{\partial^2 Y_R}{\partial \Lambda^2} - \frac{\partial^2 Y_k}{\partial \Lambda^2} \;,
```

is therefore

```math
\frac{1}{c\,\partial Y_R/\partial \Lambda}\left(\frac{\partial Y_R}{\partial \Lambda}\,\dot{m}_k - \frac{\partial Y_k}{\partial \Lambda}\,\dot{m}_R\right) \;:
```

it is of order $`1/\chi_{\Lambda\Lambda}`$ and vanishes in the limit when the sources stay
bounded and $`\partial Y_R/\partial \Lambda`$ stays away from zero. The right-hand side of the
first expression of (M23) is printed with $`\partial Y_k/\partial \Lambda`$ where (M20) without
$`\dot{m}_k`$ has $`\partial^2 Y_k/\partial \Lambda^2`$; the rearranged expression shows that the
second derivative is meant. This typographical slip, item X5 of [TYPOS.md](TYPOS.md), is the
only error in (M23). Lean: proof of the exact relation, `Mueller2020.eq23_exact`; the
rearranged expression once the sources are dropped, `Mueller2020.eq23_rearranged`; the residual
tends to zero as $`\chi_{\Lambda\Lambda} \,⇾\, \infty`$, `Mueller2020.eq23_limit`.

**Section 2.2.1 and Bray et al. (2005).** The paper says that Bray et al. "incorrectly stated
that the first term in parentheses on the right-hand-side [of (M22)] is absent in the
asymptotic limit of premixed combustion, but this term disappears if and only if the reference
species varies linearly with the generalized progress variable". That is accurate: Bray et al.
make the statement after their Eq. (5) (p. 433), which uses their general definition (3), and
for a nonlinear reference the $`\chi_{\Lambda\Lambda}`$ term remains, as they concede on p. 434.
Lean: iff `Mueller2020.eq22_mixing_term_zero_iff`; for the linear reference (M15) the term
vanishes, `Mueller2020.linRef_ΛΛ`; with their linear definition (9), Bray et al.'s
Eqs. (10)–(12) are (M16), `Bray2005.eq10_eq_mueller16`.

**(M54) and the sentence after (M55).** The sentence says that the generalized Lagrangian
derivative of the reference species disappears from (M54) in the equilibrium limit. That is
correct: in that limit every generalized Lagrangian derivative is dropped. Outside it, with
the reference prescribed as a conditional mean ($`\widetilde{Y}_R = f(\zeta, \lambda)`$, so
$`\partial \widetilde{Y}_R/\partial t = 0`$ and $`\partial \widetilde{Y}_R/\partial x_j = 0`$) and
the molecular terms canceling at first order, the term reduces to the divergence of the
reference's conditional turbulent flux divided by $`\bar{\rho}\widetilde{P}`$. It vanishes
precisely when that divergence does, for example when $`Y_R = f(Z, \Lambda)`$ holds pointwise or
under gradient-transport closure of the flux, but not in general. Lean: iff
`Mueller2020.eq54_reference_lagrangian`; proof of the molecular cancellation for pointwise
$`Y_R = f(Z, \Lambda)`$: `Mueller2020.reference_molecular_cancel`; a state that satisfies the
other hypotheses and in which the term equals 1: `Mueller2020.eq54_reference_term_nonzero`.

**(M57).** As the paper says after (M57), the last two terms of the diffusion velocity ensure
that mass is conserved for any set of species Lewis numbers; the remark on p. 297 that the
corresponding terms of (M60) "are generally small" concerns their size, and the paper keeps
them in (M60) and (M62). Lean: with the correction terms the diffusive fluxes sum to zero,
`Mueller2020.eq57_sum_zero`; without them the sum can be nonzero,
`Mueller2020.eq57_no_correction_counterexample`.

**The diffusivity $`D`$ in Section 4.** Section 2 defines $`D`$ so that the species Lewis numbers
are unity (p. 289), so $`D = \lambda/(\rho c_p)`$, and Section 4 keeps the mixture fraction, with
diffusivity $`D`$, at unity Lewis number (p. 296). (M58)–(M61), with $`\mathrm{Le}_k = D/D_k`$, are
therefore consistent. Lean: a temperature diffusivity $`r\rho D`$ with $`r \neq 1`$ would add a drift,
`Mueller2020.temperature_diffusivity`.

**Non-unity Lewis numbers (p. 297).** The claim that the generalized progress variable
"can accommodate non-unity Lewis numbers without any of these issues" refers to the three
issues of earlier work listed in the preceding sentence (differential diffusion not
accommodated, defining a progress-variable diffusivity, and the normalizing quantity), none of
which arises in (M60)–(M62). The curvatures $`\kappa_Z`$ and $`\kappa_\Lambda`$, the derivatives of
the dissipation rates, and the coupling of $`\dot{m}_\Lambda`$ to every species through the
correction velocity are displayed by the paper itself. Lean: `Mueller2020.eq60`,
`Mueller2020.eq62` are the printed equations.

## Novoselov, Perry & Mueller (2021)

### Errors

| No. | Location | As printed | Correction | Lean |
| --- | --- | --- | --- | --- |
| N1 | Section 5 (Conclusions) | "zero generalized progress variable dissipation rate corresponds to premixed combustion" | "… corresponds to **nonpremixed** combustion". By realizability, $`\chi_{\Lambda\Lambda} = 0`$ forces $`\chi_{Z\Lambda} = 0`$, and Eq. (26) becomes the nonpremixed Eq. (35), as Section 3.2.2 says. | proof: `Novoselov2021.chiΛΛ_zero_imp_chiZΛ_zero`, `Novoselov2021.chiΛΛ_zero_gives_eq35`; counterexample: `Novoselov2021.conclusions_premixed_counterexample` |

### Statements that need qualification

| No. | Location | Statement | Qualification | Lean |
| --- | --- | --- | --- | --- |
| N2 | Eqs. (48)–(50), Section 4.2 | $`a = s\tanh[2(Z_\mathrm{st} - Z)/\delta_Z]`$, with $`s`$ positive, zero, or negative, and $`\delta_Z`$ "a free parameter in the model" | The alignment $`a`$ is the cosine of the angle between $`\nabla Z`$ and $`\nabla \Lambda`$ (Eq. 47), so the model must satisfy $`\lvert a\rvert \le 1`$. It satisfies $`\lvert a\rvert \le 1`$ at every $`Z`$ in $`[0, 1]`$ for every $`\delta_Z \gt 0`$ precisely when $`\lvert s\rvert \le 1`$, and then (50) satisfies $`\chi_{Z\Lambda}^2 \le \chi_{ZZ}\,\chi_{\Lambda\Lambda}`$. The bound should be stated, since $`s`$ is to be determined from LES or RANS data; the value used, $`s = 1`$, satisfies it. | iff: `Novoselov2021.alignment_realizable_iff`; proof: `Novoselov2021.eq50_realizable`; the sign pattern described in the text: `Novoselov2021.alignment_sign` |

### Checked and found correct

Eq. (7), which is (M13); the orthogonalization (11)–(12) and Eq. (16); the total derivative
(15)/(17); the equivalence of (13)/(18) with (7); Eq. (19); the projection (22); Eq. (29); the
limits (33)–(36), including the zeros of $`\dot{m}_\Lambda`$ on the S-curve; the gradients
(39)–(40); and the profiles (41)–(46) (normalization at $`Z_\mathrm{st}`$, footnote 5, the maximum
of the $`\alpha = 3`$, $`\beta = 4`$ profile at $`Z = 2/5 \lt 1/2`$, and the deconvolution (45)). The
description of Scholtissek et al. (2020) is accurate: their Eqs. (22) and (27) are Eqs. (14)
and (13) here, and the cross-dissipation rate enters through Eq. (16)
(`Novoselov2021.scholtissek22_eq_eq14`, `Novoselov2021.eq16`).

## Peters (2000), *Turbulent Combustion*

### Errors

| No. | Location | As printed | Correction | Lean |
| --- | --- | --- | --- | --- |
| P1 | (2.292) | Mixing term displayed below the table | The term displayed below the table, from (2.278) and (2.285) with (2.289)–(2.291); the factor $`1/2`$ is missing. | proof: `Peters2000.P1_reaction_zone`, `Peters2000.P1_outside`; proof that the printed form differs: `Peters2000.P1_printed_differs` |
| P2 | (3.147) | Diffusivity $`\widehat{D} + D_i`$ for the filtered mixture fraction | $`\widehat{D} + D`$: a single mixture fraction diffuses with its own molecular diffusivity. The relative difference, $`(D_i - D)/(\widehat{D} + D)`$, is immaterial where (3.153) is used ($`\widehat{D} \gg D, D_i`$). | proof: `Peters2000.P2_relative_difference` |

**P1.** The printed mixing term of (2.292) is

```math
\frac{\partial}{\partial G}\left(\frac{\rho\chi}{\widehat{\mathrm{Le}}_i}\,\frac{\partial\psi_i}{\partial G}\right) \;,
```

and the corrected one is

```math
\frac{\partial}{\partial G}\left(\frac{\rho\chi}{2\widehat{\mathrm{Le}}_i}\,\frac{\partial\psi_i}{\partial G}\right) \;.
```

### Checked and found correct

**(2.291) and (3.153), the effective Lewis number.** With Peters' filtered dissipation rate
$`\widehat{\chi} = 2\widehat{D}\,\lvert\nabla\widehat{G}\rvert^2`$ ((2.289), (3.152)), the turbulent
branch $`\widehat{\mathrm{Le}}_i = \widehat{D}/(\widehat{D} + D_i)`$ is exactly what (2.288)–(2.290)
and (3.151) require; a unity-Lewis species gets $`\widehat{\mathrm{Le}}_i = \widehat{D}/(\widehat{D} + D) \lt 1`$
only because $`\widehat{\chi}`$ omits the molecular diffusivity. If $`\widehat{\chi}`$ is instead
defined with the total diffusivity, $`\widehat{\chi} = 2(\widehat{D} + D)\,\lvert\nabla\widehat{G}\rvert^2`$,
one expression, $`\widehat{\mathrm{Le}}_i = (\widehat{D} + D)/(\widehat{D} + D_i)`$, covers both
regions: it equals the molecular branch $`D/D_i`$ at $`\widehat{D} = 0`$, differs from the turbulent
branch by $`D/(\widehat{D} + D_i)`$, and gives $`\widehat{\mathrm{Le}}_i = 1`$ to a unity-Lewis species.
This is a remark on the definition, not an error. Lean: `Peters2000.effLe_laminar`,
`Peters2000.effLe_unity`, `Peters2000.turbBranch_lt_one`, `Peters2000.effLe_sub_turbBranch`,
`Peters2000.effLe_sub_one`.

Peters' planar drift (3.139)–(3.140) agrees with the planar part of (M60):
`Flamelets.peters_3_139`.

## Bray, Domingo & Vervisch (2005)

Bray et al. define the dissipation rates without the factor 2 of Mueller (2020); for example,
$`\chi_{Z,c} = D\,(\nabla Z \cdot \nabla c)`$.

### Errors

| No. | Location | As printed | Correction | Lean |
| --- | --- | --- | --- | --- |
| B1 | Eq. (5) | Cross term $`(\partial^2 Y_i/\partial c\,\partial Z)\,\rho\chi_{Z,c}`$ | $`2\,(\partial^2 Y_i/\partial c\,\partial Z)\,\rho\chi_{Z,c}`$. Their Eq. (11) for $`A`$ has the factor 2, so (10)–(12) are right. | proof: `Bray2005.eq5`; iff: `Bray2005.eq5_printed_iff`; counterexample: `Bray2005.eq5_cross_term_nonzero` |
| B2 | Text after Eq. (12) | $`\dot{\omega}_c = \dot{\omega}_F/(Y_{F0}Z - Y_F^\mathrm{Eq})`$ | $`\dot{\omega}_c = -\dot{\omega}_F/(Y_{F0}Z - Y_F^\mathrm{Eq})`$, because $`\partial Y_F/\partial c = -(Y_{F0}Z - Y_F^\mathrm{Eq})`$ for definition (9); this is the form used in their Eq. (19). | proof: `Bray2005.eq9_dYdc`; proof that the printed sign is wrong: `Bray2005.source_sign` |

### Checked and found correct

Their Eqs. (10)–(12) are (M16) with $`Y_{R,\mathrm{u}} = Y_{F0}Z`$ and
$`\chi = 2\chi^\mathrm{B}`$, where $`\chi^\mathrm{B}`$ is their dissipation rate:
`Bray2005.eq10_eq_mueller16`.

## Nguyen, Vervisch, Subramanian & Domingo (2010)

Nguyen et al. define $`\chi_{jk} = [\lambda/(\rho c_p)]\,\nabla\phi_j \cdot \nabla\phi_k`$, without
the factor 2; with that convention their mixing operator is Mueller's $`\mathcal{L}`$
(`Nguyen2010.mixing_eq_L`).

### Errors

| No. | Location | As printed | Correction | Lean |
| --- | --- | --- | --- | --- |
| G1 | p. 47 | The nonpremixed limit is said to correspond to a small progress-variable dissipation rate | On a nonpremixed flamelet, the gradients are aligned, $`\chi_{Yc} = b^2\chi_Z`$, which vanishes only if the progress variable does not vary across the flamelet (Mueller 2020, Section 2.2.2). | iff: `Mueller2020.aligned_chiΛΛ_zero_iff` |
| G2 | Eq. (25) | $`b(Z) = b_s\exp\lbrace -2[\mathrm{erfc}^{-1}(Z/Z_s)]^2\rbrace`$, said to vanish at the fuel stream | The argument must satisfy $`Z/Z_s \lt 2`$, so the profile is defined only for $`Z \lt 2Z_s = 0.354`$ and vanishes at $`Z = 2Z_s`$, not at the fuel stream. The rich flames at $`\phi = 2.8`$ ($`Z_R = 0.38`$) and $`\phi = 3.5`$ are outside that range. Mueller's map in (M64) sends $`[0, 1]`$ into $`[0, 2]`$, with the fuel stream mapped to 2, and avoids the problem. | proof: `Mueller2020.nguyen25_arg_gt_two_iff`, `Mueller2020.nguyen25_rich_cases`, `Mueller2020.nguyen25_arg_out_of_range`; the fix: `Mueller2020.zmap_mem`, `Mueller2020.zmap_one` |

### Statements that need qualification

| No. | Location | Statement | Qualification | Lean |
| --- | --- | --- | --- | --- |
| G3 | Eq. (19) | Species equation with $`1/\mathrm{Le}_i`$ on the mixing term and no differential-diffusion drift or correction velocity | Summed over species, it forces $`\sum_i\,\mathrm{Le}_i^{-1}\,\mathcal{L}[Y_i] = 0`$, so for non-unity Lewis numbers it is not consistent with $`\sum_i\,Y_i = 1`$. The inconsistency is inherited from their Eq. (1), whose Fickian fluxes $`\rho D_i \nabla Y_i`$ carry no correction velocity; the drift of their Eq. (10) is neglected by the authors as a first approach (p. 45), and restoring it alone would not remove the inconsistency. | proof: `Nguyen2010.eq19_sum_constraint`; counterexample: `Nguyen2010.eq19_counterexample` |

## References

- M. E. Mueller, Physically-derived reduced-order manifold-based modeling for multi-modal
  turbulent combustion, Combust. Flame 214 (2020) 287–305.
  [doi:10.1016/j.combustflame.2020.01.004](https://doi.org/10.1016/j.combustflame.2020.01.004)
- A. G. Novoselov, B. A. Perry, M. E. Mueller, Two-dimensional manifold equations for
  multi-modal turbulent combustion: Nonpremixed combustion limit and scalar dissipation rates,
  Combust. Flame 231 (2021) 111475.
  [doi:10.1016/j.combustflame.2021.111475](https://doi.org/10.1016/j.combustflame.2021.111475)
- N. Peters, Turbulent Combustion, Cambridge University Press, Cambridge, 2000.
  [doi:10.1017/CBO9780511612701](https://doi.org/10.1017/CBO9780511612701)
- K. Bray, P. Domingo, L. Vervisch, Role of the progress variable in models for partially
  premixed turbulent combustion, Combust. Flame 141 (2005) 431–437.
  [doi:10.1016/j.combustflame.2005.01.017](https://doi.org/10.1016/j.combustflame.2005.01.017)
- P.-D. Nguyen, L. Vervisch, V. Subramanian, P. Domingo, Multidimensional flamelet-generated
  manifolds for partially premixed combustion, Combust. Flame 157 (2010) 43–61.
  [doi:10.1016/j.combustflame.2009.07.008](https://doi.org/10.1016/j.combustflame.2009.07.008)
- A. Scholtissek, S. Popp, S. Hartl, H. Olguin, P. Domingo, L. Vervisch, C. Hasse, Derivation
  and analysis of two-dimensional composition space equations for multi-regime combustion
  using orthogonal coordinates, Combust. Flame 218 (2020) 205–217.
  [doi:10.1016/j.combustflame.2020.05.011](https://doi.org/10.1016/j.combustflame.2020.05.011)
