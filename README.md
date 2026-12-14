![Build](https://github.com/mw6136/PDRs-formal/actions/workflows/build.yml/badge.svg)

# PDRs-formal: machine-checked derivations for physically-derived manifold models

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

It also checks the equations of earlier work that the two papers build on or compare against
(Peters 2000; Pitsch & Peters 1998; Bray et al. 2005; Nguyen et al. 2010; Xuan et al. 2014;
Scholtissek et al. 2020), and it proves the correction, or gives a counterexample, for every
erratum with mathematical content found along the way. The errata, their corrections, and
the theorem that settles each one are listed in [ERRATA.md](ERRATA.md), with a typeset version
in [docs/errata.pdf](docs/errata.pdf). Cross-reference, typographical, and reference-list
errors in Mueller (2020) are listed separately in [TYPOS.md](TYPOS.md).

To build the project on GitHub without installing anything, follow
[GITHUB_SETUP.md](GITHUB_SETUP.md).

## What "formalized" means here

Every derivation in the two papers is, at each point of space and time, an algebraic
identity among values of fields and their derivatives. The project works at that level:

- `MJet` holds the value and the first and second partial derivatives of a function
  `F(Z, Λ)` on the manifold; `PJet` holds the value, time derivative, gradient, and second
  derivatives of a field in physical space.
- `MJet.comp` is the chain rule (Mueller Eqs. 4–5), taken as the definition of the field
  `F(Z(x, t), Λ(x, t))`. Apart from the abstract derivatives of the weak-form file, it is the
  only calculus in the project.
- The physical transport equations enter as **hypotheses**. A theorem such as `eq13` says:
  *if* the species and the coordinates obey these transport equations at a point, *then* the
  manifold equation holds there. Modeling assumptions (closures, presumed dependence on the
  manifold, dissipation-rate models) therefore appear as explicit hypotheses in the
  statements, so a reader can see exactly what each result rests on.

Lean checks every logical step. A statement that compiles is proved; nothing is taken on
trust except Lean's kernel and Mathlib.

## What is covered

| Paper | Equations | File |
|---|---|---|
| Mueller (2020), Section 2 | (6)–(7), (9)–(34): coordinate transformation, generalized progress variable, linear and weighted references, premixed, homogeneous, and nonpremixed limits | `PDRM/Mueller2020/Equilibrium.lean` |
| Mueller (2020), Section 3 | (43)–(55): primary closure hypothesis and its forced coefficients, sample-space mixing operator, sources, equilibrium limit | `PDRM/Mueller2020/Conditional.lean`, `PDRM/Mueller2020/WeakForm.lean` |
| Mueller (2020), Section 4 | (56)–(62): flux splitting, correction velocity, Eq. (60) as printed, term for term, the curvature form of the drift, Eq. (61) corrected | `PDRM/Mueller2020/DifferentialDiffusion.lean` |
| Mueller (2020), Section 5 | (63)–(65): dissipation-rate models | `PDRM/Mueller2020/DissipationModels.lean` |
| Novoselov et al. (2021), Section 2.1 | (7), (11)–(22): orthogonalized progress variable, total derivatives, equivalence of the Scholtissek et al. and Nguyen et al. forms, non-orthogonal projection | `PDRM/Novoselov2021/Projection.lean` |
| Novoselov et al. (2021), Sections 2.2–3 | (26)–(40): linear and nonlinear references, asymptotic limits, reference gradients | `PDRM/Novoselov2021/NonlinearReference.lean` |
| Novoselov et al. (2021), Section 4 | (41)–(50): dissipation-rate profiles, deconvolution, alignment model | `PDRM/Novoselov2021/DissipationModels.lean` |
| Peters (2000), Bray et al. (2005), Nguyen et al. (2010), Pitsch & Peters (1998), Xuan et al. (2014) | the equations the two papers compare against | `PDRM/References/` |
| Errata | items without a natural home, and an index of all errata | `PDRM/Errata.lean` |

## What is not covered

- **Closures and models are assumed, not derived.** The primary closure hypothesis, first-order
  conditional closure, gradient transport, and the dissipation-rate profiles are hypotheses
  or definitions. The project proves what follows from them, and in several places that
  their form is forced (for example `eq49_coefficients`) or that a stated property holds
  (for example `zmap_mem`).
- **Conditional filtering is formalized in weak form.** The delta-function definitions of
  Mueller (2020) are replaced by integration against test functions (`WeakForm.lean`). The
  pointwise (strong) forms need a smooth, positive subfilter PDF, which is not formalized.
- **No analysis of solutions.** Existence, uniqueness, and the numerical solutions computed
  with PDRs are outside the scope, as are statements about figures and DNS data.
- **Special functions.** Mathlib has no inverse complementary error function, so the profile
  `exp[−2 (erfc⁻¹ x)²]` enters as an abstract function; the results concern its arguments and
  the algebra around it.
- **Typographical errors** in the papers have no mathematical content to check; they are
  listed in [TYPOS.md](TYPOS.md) without Lean theorems.

## A second, independent check

`scripts/check_certificates.py` recomputes, with exact rational arithmetic, every algebraic
identity that the Lean proofs hand to the `linear_combination` and `ring` tactics, using the
same normal form as `ring` (the inverse of a sum is a new symbol; `x · x⁻¹` is not
simplified). It also re-evaluates every numerical counterexample. It needs only Python and runs
in the same GitHub workflow as the Lean build:

```
python3 scripts/check_certificates.py
```

## Repository layout

```
PDRM.lean                       imports everything
PDRM/Basic.lean                 jets, the chain rule, transport operators
PDRM/Mueller2020/               the 2020 paper, by section
PDRM/Novoselov2021/             the 2021 paper, by section
PDRM/References/                Peters, Bray et al., Nguyen et al., flamelet papers
PDRM/Errata.lean                remaining errata and an index of all of them
ERRATA.md                       the errata in plain language
TYPOS.md                        cross-reference and typographical errors in Mueller (2020)
docs/errata.tex, errata.pdf     the errata, typeset
GITHUB_SETUP.md                 how to build this on GitHub, step by step
scripts/                        the exact-arithmetic re-check
lakefile.toml, lean-toolchain   Lean 4.20.0 and the matching Mathlib release
.github/workflows/build.yml     the automatic build
```

## Building on your own computer (optional)

1. Install [elan](https://github.com/leanprover/elan) (or the Lean 4 extension for VS Code,
   which installs it).
2. In this folder, run `lake exe cache get` (downloads Mathlib's precompiled files), then
   `lake build`.

## Reading a theorem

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
(`hZ`), and the progress-variable equation (`hΛ`) hold at a point, then
`∂Y/∂Λ ṁ_Λ = ℒ[Y] + ṁ` there. Everything after `:= by` is the proof, which Lean checks.
`f.adv` is `ρ ∂/∂t + ρu·∇`, `f.diff` is `∇·(ρD∇·)`, and `ℒ` (`Mix.L`) is the mixing operator
`ρχ_ZZ/2 ∂²/∂Z² + ρχ_ZΛ ∂²/∂Z∂Λ + ρχ_ΛΛ/2 ∂²/∂Λ²`. Notation is defined in `PDRM/Basic.lean`.
