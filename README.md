# PDRs-formal: machine-checked derivations for physically-derived manifold models

[![Build](https://github.com/mw6136/PDRs-formal/actions/workflows/build.yml/badge.svg)](https://github.com/mw6136/PDRs-formal/actions/workflows/build.yml)

This repository checks, in the proof assistant [Lean 4](https://lean-lang.org) with the
[Mathlib](https://github.com/leanprover-community/mathlib4) library, the mathematical steps
of two papers on two-dimensional manifold models for multi-modal turbulent combustion:

- M. E. Mueller, *Physically-derived reduced-order manifold-based modeling for multi-modal
  turbulent combustion*, Combust. Flame 214 (2020) 287–305.
  [doi:10.1016/j.combustflame.2020.01.004](https://doi.org/10.1016/j.combustflame.2020.01.004)
- A. G. Novoselov, B. A. Perry, M. E. Mueller, *Two-dimensional manifold equations for
  multi-modal turbulent combustion: Nonpremixed combustion limit and scalar dissipation rates*,
  Combust. Flame 231 (2021) 111475.
  [doi:10.1016/j.combustflame.2021.111475](https://doi.org/10.1016/j.combustflame.2021.111475)

It also checks equations of earlier work that the two papers build on or compare against
(Peters 2000; Pitsch & Peters 1998; Bray et al. 2005; Nguyen et al. 2010; Xuan et al. 2014;
Scholtissek et al. 2020), and it proves the correction, or gives a counterexample, for every
error with mathematical content found along the way. These errors, their corrections, and
the theorem that settles each one are listed in the corrigendum,
[CORRIGENDUM.md](CORRIGENDUM.md), with a typeset version in [corrigendum.pdf](corrigendum.pdf).
Cross-reference, typographical, and reference-list errors in the two papers are listed
separately in [TYPOS.md](TYPOS.md). Equation numbers refer to the work under discussion; where
both papers are in play, Mueller (2020) is cited as (M23) and so on.

## Status

The whole project (14 modules) builds with Lean `v4.20.0` and Mathlib `v4.20.0`, with no
errors and no warnings, and its sources contain no `sorry`, `admit` or `axiom`; the CI workflow
(see "Building") rebuilds it on every push, fails if a Lean file contains `sorry` or `admit`,
and re-checks the algebraic certificates with exact arithmetic (see "Scripts"). Lean
statements contain, as hypotheses, definitions, or conclusions, Eqs. (1)–(20), (22)–(32),
(34), (43)–(46), and (48)–(65) of Mueller (2020), and Eqs. (1), (3), (5)–(8), (11)–(19),
(22)–(29), and (31)–(50) of Novoselov et al. (2021), counting those that restate Mueller's
equations; "Coverage" lists them file by file, with the equations of the earlier work. The
equations that no Lean statement contains, and those formalized only in part, are listed under
"What is not formalized".

## Building

### On GitHub

`.github/workflows/build.yml` runs on every push and pull request, and can be started by hand
from the Actions tab. Its first job installs the Lean version named in `lean-toolchain`,
downloads Mathlib's precompiled files (`lake exe cache get`), so that Mathlib itself is not
rebuilt, and compiles every file of the project (`lake build`). A red X there means that a
proof did not go through: the first line of that step's log that says "error" shows where. The
second job runs `scripts/check_certificates.py` and fails if a `.lean` file contains the word
`sorry` or `admit` (comments included).

### Locally

From the root of the repository:

```sh
# install elan: https://github.com/leanprover/elan (or the Lean 4 extension for VS Code,
# which installs it)
lake exe cache get   # downloads Mathlib's compiled files (several GB)
lake build
python3 scripts/check_certificates.py   # the exact-arithmetic re-check (see "Scripts")
```

### Versions

`lean-toolchain` pins Lean `v4.20.0`, and `lakefile.toml` pins Mathlib to the matching tag
`v4.20.0` (June 2025). `lake-manifest.json` pins every dependency, Mathlib included, to an exact
commit (Mathlib `v4.20.0` at commit `c2119485`), so that every later build uses the same
revisions instead of resolving them again. If `lake exe cache get` cannot find prebuilt files
for that release, `lake build` compiles Mathlib from source, which takes hours. To move to a
newer release, change both pins to the same version, run `lake update`, and commit the updated
`lake-manifest.json` so that later builds stay reproducible; newer Mathlib releases rename
lemmas from time to time, so expect to fix some proofs.

## Layout

| Path | Sections | Contents |
| --- | --- | --- |
| `PDRM.lean` | — | The root module `PDRM`, which imports the 14 modules below |
| `PDRM/Basic.lean` | Mueller (2020), Section 2 | The pointwise framework: jets (`MJet`, `PJet`), the chain rule `MJet.comp`, the transport operators, the mixing operator $`\mathcal{L}`$ and the bilinear form $`\mathcal{B}`$, realizability of the dissipation rates |
| `PDRM/Mueller2020/Equilibrium.lean` | Mueller (2020), Section 2 | Equilibrium manifold with unity Lewis numbers: coordinate transformation, generalized progress variable, linear and weighted references, premixed, homogeneous, and nonpremixed limits (items Q1 and G1) |
| `PDRM/Mueller2020/WeakForm.lean` | Mueller (2020), Section 3 | Conditional filtering in weak form, the transport equation (43) of the subfilter PDF, and a variable-width filter that does not commute with differentiation (item Q3) |
| `PDRM/Mueller2020/Conditional.lean` | Mueller (2020), Section 3 | Sample-space algebra of conditional filtering: primary closure hypothesis, sample-space mixing operator, sources, equilibrium limit, generalized Lagrangian derivative (item Q4) |
| `PDRM/Mueller2020/DifferentialDiffusion.lean` | Mueller (2020), Section 4 | Flux splitting and correction velocity, the curvature form of the drift (item Q5), Eq. (60) as printed, Eq. (61) corrected (item E1) |
| `PDRM/Mueller2020/DissipationModels.lean` | Mueller (2020), Section 5 | Dissipation-rate models (63)–(65), the mixture-fraction map of (64), and the domain of Nguyen et al.'s Eq. (25) (item G2) |
| `PDRM/Novoselov2021/Projection.lean` | Novoselov et al. (2021), Section 2.1 | Conventional progress variable: orthogonalization, total derivatives, the Scholtissek et al. and Nguyen et al. forms, non-orthogonal projection |
| `PDRM/Novoselov2021/NonlinearReference.lean` | Novoselov et al. (2021), Sections 2.2–3 | Generalized progress variable: linear and nonlinear references, asymptotic limits, the limit $`\chi_{\Lambda\Lambda} = 0`$ (item N1), reference gradients |
| `PDRM/Novoselov2021/DissipationModels.lean` | Novoselov et al. (2021), Section 4 | Dissipation-rate profiles, deconvolution, decay factor, the alignment model and its realizability (item N2) |
| `PDRM/References/Peters2000.lean` | Peters (2000), Sections 2.13–2.14 and 3.12 | Effective Lewis numbers: items P1–P2 and the remark on (2.291) and (3.153) |
| `PDRM/References/Flamelets.lean` | Peters (2000), Section 3.11; Pitsch & Peters (1998); Xuan et al. (2014) | The drift of (M60) against the differential-diffusion flamelet equations |
| `PDRM/References/Bray2005.lean` | Bray et al. (2005) | Eq. (5), the source sign, and Eqs. (10)–(12) as (M16) (items B1–B2) |
| `PDRM/References/Nguyen2010.lean` | Nguyen et al. (2010) | The dissipation-rate convention, and Eq. (19) and its inconsistency with $`\sum_i\,Y_i = 1`$ (item G3) |
| `PDRM/Corrigendum.lean` | — | Item Q2 (pseudo-time) and the index of every theorem the corrigendum cites |
| `CORRIGENDUM.md` | — | The corrigendum in plain language |
| `TYPOS.md` | — | Cross-reference, notation, typographical, and reference-list errors in the two papers |
| `corrigendum.tex`, `corrigendum.pdf` | — | The corrigendum, typeset |
| `scripts/` | — | The scripts described under "Scripts": `check_certificates.py`, the exact-arithmetic re-check, and `poly.py`, its polynomial arithmetic |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | — | Lean `v4.20.0` and Mathlib `v4.20.0`; the exact commit of Mathlib and of each of its dependencies |
| `.github/workflows/build.yml` | — | The CI workflow |

## Conventions

### What "formalized" means here

Every derivation in the two papers is, at each point of space and time, an algebraic
identity among values of fields and their derivatives. The project works at that level:

- `MJet` holds the value and the first and second partial derivatives of a function
  $`F(Z, \Lambda)`$ on the manifold; `PJet` holds the value, time derivative, gradient, and
  diagonal second derivatives of a field in physical space.
- `MJet.comp` is the chain rule (Mueller Eqs. (4)–(5)), taken as the definition of the field
  $`F(Z(x, t), \Lambda(x, t))`$. Apart from the derivatives of the weak-form file (abstract ones,
  and Mathlib's `deriv` in the counterexample `Mueller2020.variable_kernel_not_commuting`), it
  is the only differentiation in the project.
- The physical transport equations enter as **hypotheses**. A theorem such as `eq13` says:
  *if* the species and the coordinates obey these transport equations at a point, *then* the
  manifold equation holds there. Modeling assumptions (closures, presumed dependence on the
  manifold, dissipation-rate models) therefore appear as explicit hypotheses in the
  statements, so a reader can see exactly what each result rests on.

Lean checks every logical step. A statement that compiles is proved; nothing is taken on
trust except Lean's kernel and Mathlib.

### Reading a theorem

A theorem looks like this:

```lean
theorem eq13 (f : Flow) (Z Λ : PJet) (Y : MJet) (mdot mdotΛ : ℝ)
    (hY : f.adv (Y.comp Z Λ) = f.diff (Y.comp Z Λ) + mdot)
    (hZ : f.adv Z = f.diff Z) (hΛ : f.adv Λ - f.diff Λ = mdotΛ) :
    Y.Λ * mdotΛ = (f.mix Z Λ).L Y + mdot := by
  ...
```

Read it as: for any flow state `f`, coordinate fields `Z` and `Λ`, and species `Y` that is a
function on the manifold, if the species equation (`hY`), the mixture-fraction equation
(`hZ`), and the progress-variable equation (`hΛ`) hold at a point, then, at that point,

```math
\frac{\partial Y}{\partial \Lambda}\,\dot{m}_\Lambda = \mathcal{L}[Y] + \dot{m} \;.
```

Everything after `:= by` is the proof, which Lean checks. `f.adv` is
$`\rho\,\partial/\partial t + \rho\,\mathbf{u} \cdot \nabla`$, `f.diff` is
$`\nabla \cdot (\rho D\,\nabla\,\cdot\,)`$, and $`\mathcal{L}`$ (`Mix.L`) is the mixing operator

```math
\mathcal{L} = \frac{\rho\chi_{ZZ}}{2}\,\frac{\partial^2}{\partial Z^2} + \rho\chi_{Z\Lambda}\,\frac{\partial^2}{\partial Z\,\partial \Lambda} + \frac{\rho\chi_{\Lambda\Lambda}}{2}\,\frac{\partial^2}{\partial \Lambda^2} \;.
```

Notation is defined in `PDRM/Basic.lean`.

## Coverage

| Paper | Equations | File |
| --- | --- | --- |
| Mueller (2020), Section 2 | (4)–(5) and (8): the chain rule and the scalar dissipation rates, with the mixing operator of (6) | `PDRM/Basic.lean` |
| Mueller (2020), Section 2 | (1)–(3) as hypotheses; (6)–(7), (9)–(20), (22)–(32), (34): coordinate transformation, generalized progress variable, linear and weighted references, premixed, homogeneous, and nonpremixed limits | `PDRM/Mueller2020/Equilibrium.lean` |
| Mueller (2020), Section 3 | (43), in weak form: conditional divergence and transport, and the transport equation of the subfilter PDF | `PDRM/Mueller2020/WeakForm.lean` |
| Mueller (2020), Section 3 | (44)–(46), (48)–(55): primary closure hypothesis and its forced coefficients, sample-space mixing operator, sources, equilibrium limit, generalized Lagrangian derivative | `PDRM/Mueller2020/Conditional.lean` |
| Mueller (2020), Section 4 | (56)–(62): flux splitting, correction velocity, the curvature form of the drift, Eq. (60) as printed, term for term, Eq. (61) corrected | `PDRM/Mueller2020/DifferentialDiffusion.lean` |
| Mueller (2020), Section 5 | (63)–(65): dissipation-rate models | `PDRM/Mueller2020/DissipationModels.lean` |
| Novoselov et al. (2021), Section 2.1 | (7), (11)–(19), (22): orthogonalized progress variable, total derivatives, equivalence of the Scholtissek et al. and Nguyen et al. forms, non-orthogonal projection | `PDRM/Novoselov2021/Projection.lean` |
| Novoselov et al. (2021), Sections 2.2–3 | (26), (29), (31)–(40): linear and nonlinear references, asymptotic limits, reference gradients | `PDRM/Novoselov2021/NonlinearReference.lean` |
| Novoselov et al. (2021), Section 4 | (41)–(50): dissipation-rate profiles, deconvolution, alignment model | `PDRM/Novoselov2021/DissipationModels.lean` |
| Peters (2000), Sections 2.13–2.14 and 3.12 | (2.278), (2.285), (2.289)–(2.292), (3.147), (3.152)–(3.153): items P1–P2 and the effective Lewis number | `PDRM/References/Peters2000.lean` |
| Peters (2000), Section 3.11; Pitsch & Peters (1998); Xuan et al. (2014) | Peters (3.139)–(3.140), Pitsch & Peters (23), Xuan et al. (17)–(18): the drift of (M60) with $`\chi_{Z\Lambda} = 0`$ | `PDRM/References/Flamelets.lean` |
| Bray et al. (2005) | (5), (9)–(12), with (1)–(2) as hypotheses | `PDRM/References/Bray2005.lean` |
| Nguyen et al. (2010) | (19) and the dissipation-rate convention; (25) is in `PDRM/Mueller2020/DissipationModels.lean`, and the steady unity-Lewis form of (21) is Novoselov et al.'s (7) | `PDRM/References/Nguyen2010.lean` |
| Scholtissek et al. (2020) | (22) and (27), which are Novoselov et al.'s (14) and (13) | `PDRM/Novoselov2021/Projection.lean` |
| Corrigendum | item Q2 (when a solution of (M30) has a pseudo-time), and the index of every theorem the corrigendum cites | `PDRM/Corrigendum.lean` |

Equation numbers are those of each work. Each row lists the equations that the statements of
the file contain, as hypotheses, definitions, or conclusions, as its docstrings cite them.
Novoselov et al. restate several of Mueller's equations, which his theorems cover: their (1),
(3), (5)–(6), and (8) are his (1), (12), (4)–(5), and (8) with the conventional progress
variable $`C`$ in place of $`\Lambda`$, and their (23)–(25), (27), and (28) are his (12), (4)–(5),
(10), and (11). The equations that no Lean statement contains, and those formalized only in
part, are listed under "What is not formalized".

## Corrigendum

[CORRIGENDUM.md](CORRIGENDUM.md) gives each item in full: the printed text, the correction or
qualification, and the Lean theorems that settle it. [corrigendum.pdf](corrigendum.pdf) is the
same list, typeset (source: [corrigendum.tex](corrigendum.tex)), and `PDRM/Corrigendum.lean`
names every theorem the corrigendum cites, so a missing or renamed theorem makes the build fail.
E1, N1, P1–P2, B1–B2, and G1–G2 are errors, statements that are false as printed; Q1–Q5, N2,
and G3 are statements that need qualification. The items, in the order of each work, with Lean
names relative to the namespace `PDRM`:

| Item | Location | Summary | Lean |
| --- | --- | --- | --- |
| E1 | Mueller (2020), (M61), p. 297 | The last group of the temperature equation lacks the factor $`1/\mathrm{Le}_k`$ and the molar-mass gradient; the printed form holds for unity Lewis numbers. | `Mueller2020.eq61_corrected`, `Mueller2020.eq61_printed_iff`, `Mueller2020.eq61_unity_Le`, `Mueller2020.eq61_counterexample` |
| Q1 | Mueller (2020), Section 2.1 | No reference that varies monotonically from unburned to equilibrium has $`\partial f/\partial \Lambda \neq 0`$ at $`Z = 0`$ and $`Z = 1`$, where $`\dot{m}_\Lambda`$ is then a $`0/0`$ limit. | `Mueller2020.linRef_Λ_eq_zero_iff`, `Mueller2020.reference_source_undetermined` |
| Q2 | Mueller (2020), Section 2.2.2 | With independently modeled $`b`$ and $`\dot{m}^{\ast}_\Lambda`$, a solution of (M30)–(M31) has a pseudo-time, as an unsteady flamelet does, only if a compatibility condition holds, displayed under Q2 in [CORRIGENDUM.md](CORRIGENDUM.md). | `Corrigendum.pseudo_time_compatibility`, `Corrigendum.no_pseudo_time`, `Mueller2020.eq30`, `Mueller2020.eq34` |
| Q3 | Mueller (2020), (M35), p. 293 | A normalized kernel that varies with position need not commute with differentiation, which (M43)–(M45) assume. | `Mueller2020.variable_kernel_not_commuting`, `Mueller2020.twoPointFilter`, `Mueller2020.FilterCalculus` |
| Q4 | Mueller (2020), text after (M52), p. 295 | The "effective advection" terms combine with molecular diffusion into physical-space diffusion of the conditional means plus a drift. | `Mueller2020.eq52_molecular_combine` |
| Q5 | Mueller (2020), Section 4 | (M60) is correct, but it needs $`\rho\chi_{ZZ}`$, $`\rho\chi_{\Lambda\Lambda}`$, and $`\rho D`$ to be functions on the manifold. | `Mueller2020.eq60`, `Mueller2020.driftZ_geometric`, `Mueller2020.driftΛ_geometric` |
| N1 | Novoselov et al. (2021), Section 5 | Zero $`\chi_{\Lambda\Lambda}`$ corresponds to nonpremixed, not premixed, combustion. | `Novoselov2021.chiΛΛ_zero_imp_chiZΛ_zero`, `Novoselov2021.chiΛΛ_zero_gives_eq35`, `Novoselov2021.conclusions_premixed_counterexample` |
| N2 | Novoselov et al. (2021), Eqs. (48)–(50) | The alignment model satisfies $`\lvert a\rvert \le 1`$ for every $`\delta_Z \gt 0`$ exactly when $`\lvert s\rvert \le 1`$; the bound should be stated. | `Novoselov2021.alignment_realizable_iff`, `Novoselov2021.eq50_realizable`, `Novoselov2021.alignment_sign` |
| P1 | Peters (2000), (2.292) | The factor $`1/2`$ of the mixing term is missing. | `Peters2000.P1_reaction_zone`, `Peters2000.P1_outside`, `Peters2000.P1_printed_differs` |
| P2 | Peters (2000), (3.147) | The filtered mixture fraction diffuses with $`\widehat{D} + D`$, not $`\widehat{D} + D_i`$. | `Peters2000.P2_relative_difference` |
| B1 | Bray et al. (2005), Eq. (5) | The cross term needs a factor 2. | `Bray2005.eq5`, `Bray2005.eq5_printed_iff`, `Bray2005.eq5_cross_term_nonzero` |
| B2 | Bray et al. (2005), text after Eq. (12) | The progress-variable source needs a minus sign. | `Bray2005.eq9_dYdc`, `Bray2005.source_sign` |
| G1 | Nguyen et al. (2010), p. 47 | A small progress-variable dissipation rate is not the nonpremixed limit. | `Mueller2020.aligned_chiΛΛ_zero_iff` |
| G2 | Nguyen et al. (2010), Eq. (25) | The profile is defined only for $`Z \lt 2Z_s`$, which excludes the rich flames; the map of (M64) avoids the problem. | `Mueller2020.nguyen25_arg_gt_two_iff`, `Mueller2020.nguyen25_rich_cases`, `Mueller2020.nguyen25_arg_out_of_range`, `Mueller2020.zmap_mem`, `Mueller2020.zmap_one` |
| G3 | Nguyen et al. (2010), Eq. (19) | For non-unity Lewis numbers, the species equation is inconsistent with $`\sum_i\,Y_i = 1`$. | `Nguyen2010.eq19_sum_constraint`, `Nguyen2010.eq19_counterexample` |

For each work, CORRIGENDUM.md also records the statements that were checked and found correct
but deserve a remark. Among them is the limit $`\chi_{\Lambda\Lambda} \,⇾\, \infty`$ of (M23): the
chemical sources are rightly lost in that limit, which is no error (`Mueller2020.eq23_limit`),
and the only error in (M23) is a typographical slip, item X5 of [TYPOS.md](TYPOS.md): its first
expression prints $`\partial Y_k/\partial \Lambda`$ where $`\partial^2 Y_k/\partial \Lambda^2`$ is
meant. [TYPOS.md](TYPOS.md) lists the errors without mathematical content in both papers
(items X1–X6, T1–T33, R1–R2, and Y1–Y2).

## What is not formalized

- **Closures and models are assumed, not derived.** The primary closure hypothesis, first-order
  conditional closure, gradient transport, and the dissipation-rate profiles are hypotheses
  or definitions. The project proves what follows from them, and in several places that
  their form is forced (for example `eq49_coefficients`) or that a stated property holds
  (for example `zmap_mem`).
- **Conditional filtering is formalized in weak form.** The definitions of conditional
  filtering in Mueller (2020), Eqs. (35)–(42), with delta functions and the subfilter PDF, are
  replaced by integration against test functions (`WeakForm.lean`), in which the transport
  equation (43) of the subfilter PDF is proved (`Mueller2020.pdf_weak`).
  The pointwise (strong) forms need a smooth, positive subfilter PDF, which is not formalized.
- **Section 3 of Mueller (2020) is formalized term by term.** The sample-space algebra behind
  (44)–(55) is proved one group of terms at a time: the mixing terms
  (`Mueller2020.eq51_mixing`), the source terms (`Mueller2020.eq52_sources`), molecular
  diffusion with the "effective advection" terms (`Mueller2020.eq52_molecular_combine`), and
  the reference term of (54) (`Mueller2020.eq54_reference_lagrangian`); none of (44), (45),
  and (51)–(54) is stated as a single equation. The exact flux (46) is evaluated for a scalar
  linear in $`Z`$ and $`\Lambda`$ and for $`Y = F(Z, \Lambda)`$, the coefficients forced by the
  closure are derived for the flux (49) but not for (50), which is used as printed, and the
  unclosed flux (47) is not stated.
- **Other equations not stated.** Mueller (2020): the temperature equation (21) of the
  premixed limit and the transport equation (33) of $`\Lambda`$ in the nonpremixed limit.
  Novoselov et al. (2021): the definitions (2) and (4) of the conventional progress variable
  and its source as linear combinations of species; the orthogonal decomposition (9) and the
  unit vectors (10), (20), and (21) (`Novoselov2021.eq22` holds for any two unit vectors in the
  plane of the gradients and contains (9) as the case $`n_1 \cdot n_2 = 0`$, but states neither
  separately); and the flame index (30) of Knudsen and Pitsch. Of the earlier work, only the
  equations listed under "Coverage" are formalized.
- **No analysis of solutions.** Existence, uniqueness, and the numerical solutions computed
  with PDRs are outside the scope, as are statements about figures and DNS data.
- **Special functions.** Mathlib has no inverse complementary error function, so the profile
  $`\exp\lbrace -2\,[\mathrm{erfc}^{-1}(x)]^2\rbrace`$ enters as an abstract function; the results
  concern its arguments and the algebra around it.
- **Typographical errors** in the papers have no mathematical content to check; they are
  listed in [TYPOS.md](TYPOS.md) without Lean theorems.

## Scripts

`scripts/check_certificates.py` is a second, independent check. It recomputes, with exact
rational arithmetic, the algebraic identities that the Lean proofs hand to the
`linear_combination` and `ring` tactics (all but a few one-line steps), using the same normal
form as `ring` (the inverse of a sum is a new symbol; $`x \cdot x^{-1}`$ is not simplified). It
also re-evaluates the numerical counterexamples, all but `Bray2005.eq5_cross_term_nonzero`; on
the current sources it performs 133 symbolic checks, with no failures. It needs only Python
(`scripts/poly.py` supplies the polynomial arithmetic) and runs in the same GitHub workflow as
the Lean build:

```sh
python3 scripts/check_certificates.py
```

## Citation

### References

- M. E. Mueller, Physically-derived reduced-order manifold-based modeling for multi-modal
  turbulent combustion, Combust. Flame 214 (2020) 287–305.
  [doi:10.1016/j.combustflame.2020.01.004](https://doi.org/10.1016/j.combustflame.2020.01.004)
- A. G. Novoselov, B. A. Perry, M. E. Mueller, Two-dimensional manifold equations for
  multi-modal turbulent combustion: Nonpremixed combustion limit and scalar dissipation rates,
  Combust. Flame 231 (2021) 111475.
  [doi:10.1016/j.combustflame.2021.111475](https://doi.org/10.1016/j.combustflame.2021.111475)

The references of the earlier work that the corrigendum cites are listed at the end of
[CORRIGENDUM.md](CORRIGENDUM.md). The other two, whose equations `PDRM/References/Flamelets.lean`
checks, are:

- H. Pitsch, N. Peters, A consistent flamelet formulation for non-premixed combustion
  considering differential diffusion effects, Combust. Flame 114 (1998) 26–40.
  [doi:10.1016/S0010-2180(98)00278-2](https://doi.org/10.1016/S0010-2180(98)00278-2)
- Y. Xuan, G. Blanquart, M. E. Mueller, Modeling curvature effects in diffusion flames using a
  laminar flamelet model, Combust. Flame 161 (2014) 1294–1309.
  [doi:10.1016/j.combustflame.2013.10.028](https://doi.org/10.1016/j.combustflame.2013.10.028)

### BibTeX

```bibtex
@article{Mueller2020,
  author  = {Mueller, Michael E.},
  title   = {Physically-derived reduced-order manifold-based modeling for multi-modal
             turbulent combustion},
  journal = {Combustion and Flame},
  volume  = {214},
  pages   = {287--305},
  year    = {2020},
  doi     = {10.1016/j.combustflame.2020.01.004}
}

@article{Novoselov2021,
  author  = {Novoselov, Alex G. and Perry, Bruce A. and Mueller, Michael E.},
  title   = {Two-dimensional manifold equations for multi-modal turbulent combustion:
             Nonpremixed combustion limit and scalar dissipation rates},
  journal = {Combustion and Flame},
  volume  = {231},
  pages   = {111475},
  year    = {2021},
  doi     = {10.1016/j.combustflame.2021.111475}
}
```
