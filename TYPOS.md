# Typographical and reference errors in Mueller (2020) and Novoselov, Perry & Mueller (2021)

This file lists the cross-reference, notation, typographical, grammatical, and reference-list
errors found in the two papers. They have no mathematical content and no Lean theorems. The
errors with mathematical content, and the theorems that settle them, are in
[CORRIGENDUM.md](CORRIGENDUM.md).

## Mueller (2020)

M. E. Mueller, *Physically-derived reduced-order manifold-based modeling for multi-modal
turbulent combustion*, Combust. Flame 214 (2020) 287–305,
[doi:10.1016/j.combustflame.2020.01.004](https://doi.org/10.1016/j.combustflame.2020.01.004).
Equation numbers (M·) refer to this paper, and page numbers are those of the journal
(287–305).

### Cross-reference and notation errors

| No. | Location | As printed | Correction |
| --- | --- | --- | --- |
| X1 | Before (M22), p. 291 | "The transport equation for the generalized progress variable $`\Lambda`$ (Eq. (6))" | Eq. (9) [or Eqs. (11)–(12)]; (M6) is the species equation. |
| X2 | Section 3.2, first bullet, p. 295 | "'primary closure hypothesis' in Eqs. (46) and (47)" | Eqs. (48)–(50); (M46)–(M47) are the unclosed fluxes. |
| X3 | (M43), (M44) | Subscript $`\widetilde{u}_{j,\lambda\zeta}`$ | $`\widetilde{u}_{j,\zeta\lambda}`$, the order used everywhere else, including (M51) and (M52) |
| X4 | (M46)–(M50) | Fluxes $`J_\zeta`$, $`J_\lambda`$, $`J`$ | They depend on the species: $`J_{\zeta,k}`$, $`J_{\lambda,k}`$. |
| X5 | (M23), first expression, p. 291 | Right-hand side $`(\rho\chi_{\Lambda\Lambda}/2)\,\partial Y_k/\partial \Lambda`$ | $`(\rho\chi_{\Lambda\Lambda}/2)\,\partial^2 Y_k/\partial \Lambda^2`$, which is (M20) without $`\dot{m}_k`$, as the rearranged second expression of (M23) requires. Dropping $`\dot{m}_k`$ in the limit $`\chi_{\Lambda\Lambda} \,⇾\, \infty`$ is correct; see "Checked and found correct" in [CORRIGENDUM.md](CORRIGENDUM.md). |
| X6 | (M56), p. 296 | Source $`\rho\,\dot{w}_k`$ | $`\dot{m}_k`$, the volumetric source of (M1), as in (M58) and (M60)–(M62); $`\dot{w}_k`$ is not defined in the paper. |

### Typographical and grammatical errors

| No. | Location | As printed | Correction |
| --- | --- | --- | --- |
| T1 | Abstract, p. 287 | "the relative ease at which" | "the relative ease with which" |
| T2 | Section 1, p. 287 | "due the nonlinear coupling" | "due to the nonlinear coupling" |
| T3 | Section 1, p. 287 | "models can divided into" | "models can be divided into" |
| T4 | Section 1, p. 288 | "in the the formulation" | "in the formulation" |
| T5 | Section 1, p. 289 | "this normalization address the issue" | "this normalization addresses the issue" |
| T6 | Section 2, p. 289 | "mass fractionsYk" | "mass fractions $`Y_k`$" |
| T7 | Section 2, p. 290 | "the spatial and temporal evolution of the generalized progress $`\Lambda`$ variable remains" | "the generalized progress variable $`\Lambda`$" |
| T8 | After (M15), p. 290 | $`Y_{R,\mathrm{u}}`$ "is the mass fraction of the reference species in the burned mixture" | "unburned mixture" |
| T9 | Section 2.2.1, p. 291 | "for the remainder for the manuscript" | "for the remainder of the manuscript" |
| T10 | Section 3, p. 293 | "coordination transformation approach" | "coordinate transformation approach" |
| T11 | Section 3.1, p. 293 | "results in the definition the density-weighted conditional filtering operation" | "results in the definition of the density-weighted conditional filtering operation" |
| T12 | Section 3.2, p. 295 | "Here, the conditionally filtered scalar dissipation rates so the conditionally filtered mass fractions and temperature can vary in physical space." | "Here, the conditionally filtered scalar dissipation rates can vary in physical space, so the conditionally filtered mass fractions and temperature can as well." |
| T13 | Section 3.2, p. 295 | "the unit squared" | "the unit square" |
| T14 | Section 4, p. 296 | "temperatures gradients" | "temperature gradients" |
| T15 | Section 4, p. 297 | "the first line is the same as two-dimensional manifold equations with unity Lewis numbers" | "the same as the two-dimensional manifold equations" |
| T16 | Section 5, p. 297 | "though a combination of Newton's method" | "through a combination of Newton's method" |
| T17 | Section 5, p. 297 | "reference value of the generalized progress variable dissipation at stoichiometric mixture fraction" | "… dissipation rate at stoichiometric mixture fraction" |
| T18 | Section 6.2, p. 300 | "so the flame igniting to the upper branch" | "so the flame ignites to the upper branch" |
| T19 | Section 6.2, p. 300 | "transport of heat radicals from the reaction zone" | "transport of heat and radicals from the reaction zone" |
| T20 | Section 6.2, p. 300 | "so the flame extinguishing" | "so the flame extinguishes" |
| T21 | Section 6.2, p. 300 | "The negative source term near thermodynamic equilibrium with negative generalized progress variable source term corresponds to" | "The negative source term near thermodynamic equilibrium corresponds to" |
| T22 | Section 6.2, p. 300 | "the mixture fraction dissipation exceeds the extinction limit" | "the mixture fraction dissipation rate exceeds the extinction limit" |
| T23 | Section 6.3, p. 301 | "becomes no more a nonnegative quantity" | "is no longer nonnegative" |
| T24 | Section 6.3, p. 301 | "aligned gradients … promote lean combustion and suppresses rich combustion" | "… and suppress rich combustion" |
| T25 | Section 6.3, p. 301 | "the source term increases and combustion promoted … the source term decreases and combustion suppressed" | "… and combustion is promoted … and combustion is suppressed" |
| T26 | Section 6.4, p. 302 | "the manifolds for asymptotically premixed and pseudo-nonpremixed are shown" | "… and pseudo-nonpremixed combustion are shown" |
| T27 | Section 6.4, p. 302 | "as the generalized progress variable dissipation rate increase" | "… dissipation rate increases" |
| T28 | Section 6.4, p. 302 | "a similar quantitative comparison between the pseudo-nonpremixed manifold under non-autoignitive conditions is apparent" | "… between the pseudo-nonpremixed manifolds under autoignitive and non-autoignitive conditions is apparent" |
| T29 | Section 6.4, p. 302 | "a fundamental qualitative difference between the pseudo-nonpremixed manifold under autoignitive conditions" | "… between the pseudo-nonpremixed manifolds under autoignitive and non-autoignitive conditions" |
| T30 | Section 6.4, p. 302 | "on the the underlying scalar dissipation rates" | "on the underlying scalar dissipation rates" |
| T31 | Section 6.5, p. 304 | "when gradients of the generalized progress variable goes to zero" | "… go to zero" |
| T32 | Section 7, p. 304 | "The generalized progress variable fully specified through the selection" | "The generalized progress variable is fully specified through the selection" |
| T33 | Section 7, p. 304 | "non-adiabicity" | "non-adiabaticity" |

### Reference-list errors

| No. | Location | As printed | Correction |
| --- | --- | --- | --- |
| R1 | Ref. [10] | "P.A. McMurthy" | "P.A. McMurtry" |
| R2 | Ref. [11] | "'one-dimensional turblence' simulation" | "one-dimensional turbulence" |

## Novoselov, Perry & Mueller (2021)

A. G. Novoselov, B. A. Perry, M. E. Mueller, *Two-dimensional manifold
equations for multi-modal turbulent combustion: Nonpremixed combustion limit and scalar
dissipation rates*, Combust. Flame 231 (2021) 111475,
[doi:10.1016/j.combustflame.2021.111475](https://doi.org/10.1016/j.combustflame.2021.111475).
Page numbers are those of the article.

### Typographical and grammatical errors

| No. | Location | As printed | Correction |
| --- | --- | --- | --- |
| Y1 | Section 2, p. 3 | "a brief overview overview is provided" | "a brief overview is provided" |
| Y2 | Section 4.1.1, p. 10 | "where the parabolic profiles becomes significantly different" | "where the parabolic profile becomes significantly different" |
