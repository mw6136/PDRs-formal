import Mathlib

/-!
# Conditional filtering in weak form (Mueller 2020, Section 3)

Equation numbers refer to M. E. Mueller, Combust. Flame 214 (2020) 287–305.

Mueller (2020) defines conditional filtering with delta functions (Eqs. (35)–(37)).
Integrated against a smooth test function `φ(ζ, η)`, every identity among conditionally
filtered quantities becomes an identity among ordinary filtered fields, and the delta
functions drop out: `∫∫ φ Q̄_ζη P̄ dζ dη = G[φ(Z, Λ) Q]`, with `G` the filter.

The setting below assumes only what the derivations use:

* fields form a commutative ring `A` with derivations `∂/∂t` and `∂/∂x_j` (Leibniz rule);
* the filter `G` is additive and commutes with the derivatives;
* composing a test function with `(Z, Λ)` obeys the chain rule.

From these, the conditional-divergence and conditional-transport identities, and with
`Q = 1` the transport equation of the subfilter PDF (Eq. (43)), follow in weak form. The
strong (pointwise in `(ζ, η)`) forms in the papers additionally need a smooth, positive
subfilter PDF.

## Main results

* `FilterCalculus` — the algebraic setting for conditional filtering in weak form.
* `cond_div_weak`, `cond_div_weak_sum` — conditional divergence in weak form, in one
  direction and summed over the three directions.
* `cond_transport_weak` — conditional transport in weak form, for any field `Q`.
* `pdf_weak` — the transport equation of the density-weighted subfilter PDF, tested against
  `φ`, Eq. (43) in weak form.
* `twoPointFilter`, `variable_kernel_not_commuting` — a normalized filter whose kernel varies
  with position need not commute with differentiation, which (43)–(45) assume (corrigendum
  item Q3).
-/

namespace PDRM

namespace Mueller2020

/-- Algebraic setting for conditional filtering in weak form. `ev φ` is the field
`φ(Z(x, t), Λ(x, t))`; `dζ φ` and `dη φ` are the sample-space derivatives of the test
function `φ`. -/
structure FilterCalculus (A T : Type*) [CommRing A] where
  /-- spatial derivatives `∂/∂x_j` -/
  d : Fin 3 → A → A
  /-- time derivative -/
  dt : A → A
  d_add : ∀ j f g, d j (f + g) = d j f + d j g
  d_mul : ∀ j f g, d j (f * g) = d j f * g + f * d j g
  dt_add : ∀ f g, dt (f + g) = dt f + dt g
  dt_mul : ∀ f g, dt (f * g) = dt f * g + f * dt g
  /-- the filter -/
  G : A → A
  G_add : ∀ f g, G (f + g) = G f + G g
  /-- the filter commutes with spatial derivatives -/
  G_d : ∀ j f, G (d j f) = d j (G f)
  /-- the filter commutes with the time derivative -/
  G_dt : ∀ f, G (dt f) = dt (G f)
  /-- composition of a test function with `(Z, Λ)` -/
  ev : T → A
  /-- `∂φ/∂ζ` -/
  dζ : T → T
  /-- `∂φ/∂η` -/
  dη : T → T
  /-- the mixture fraction -/
  Z : A
  /-- the generalized progress variable -/
  Λ : A
  /-- chain rule in space -/
  chain : ∀ j φ, d j (ev φ) = ev (dζ φ) * d j Z + ev (dη φ) * d j Λ
  /-- chain rule in time -/
  chain_t : ∀ φ, dt (ev φ) = ev (dζ φ) * dt Z + ev (dη φ) * dt Λ

variable {A T : Type*} [CommRing A]

/-- The filter of zero is zero. -/
theorem FilterCalculus.G_zero (S : FilterCalculus A T) : S.G 0 = 0 := by
  have h := S.G_add 0 0
  rw [add_zero] at h
  linear_combination (-1 : A) * h

/-- **Conditional divergence, weak form, one direction.**
`G[φ ∂F/∂x_j] = ∂/∂x_j G[φ F] − G[φ_ζ F ∂Z/∂x_j + φ_η F ∂Λ/∂x_j]`. -/
theorem cond_div_weak (S : FilterCalculus A T) (j : Fin 3) (φ : T) (F : A) :
    S.G (S.ev φ * S.d j F)
      = S.d j (S.G (S.ev φ * F))
        - S.G (S.ev (S.dζ φ) * (F * S.d j S.Z) + S.ev (S.dη φ) * (F * S.d j S.Λ)) := by
  have h1 : S.d j (S.ev φ * F)
      = (S.ev (S.dζ φ) * (F * S.d j S.Z) + S.ev (S.dη φ) * (F * S.d j S.Λ))
        + S.ev φ * S.d j F := by
    rw [S.d_mul, S.chain]
    ring
  have h2 := congrArg S.G h1
  rw [S.G_add, S.G_d] at h2
  linear_combination (-1 : A) * h2

/-- **Conditional divergence, weak form.** Summing the three directions. With
`F_j = ρD ∂Z/∂x_j` this is the weak form of the conditional drift identity. -/
theorem cond_div_weak_sum (S : FilterCalculus A T) (φ : T) (F : Fin 3 → A) :
    S.G (S.ev φ * (S.d 0 (F 0) + S.d 1 (F 1) + S.d 2 (F 2)))
      = S.d 0 (S.G (S.ev φ * F 0)) + S.d 1 (S.G (S.ev φ * F 1)) + S.d 2 (S.G (S.ev φ * F 2))
        - (S.G (S.ev (S.dζ φ) * (F 0 * S.d 0 S.Z) + S.ev (S.dη φ) * (F 0 * S.d 0 S.Λ))
          + S.G (S.ev (S.dζ φ) * (F 1 * S.d 1 S.Z) + S.ev (S.dη φ) * (F 1 * S.d 1 S.Λ))
          + S.G (S.ev (S.dζ φ) * (F 2 * S.d 2 S.Z) + S.ev (S.dη φ) * (F 2 * S.d 2 S.Λ))) := by
  have e : S.ev φ * (S.d 0 (F 0) + S.d 1 (F 1) + S.d 2 (F 2))
      = S.ev φ * S.d 0 (F 0) + S.ev φ * S.d 1 (F 1) + S.ev φ * S.d 2 (F 2) := by ring
  rw [e, S.G_add (S.ev φ * S.d 0 (F 0) + S.ev φ * S.d 1 (F 1)) (S.ev φ * S.d 2 (F 2)),
    S.G_add (S.ev φ * S.d 0 (F 0)) (S.ev φ * S.d 1 (F 1)),
    cond_div_weak S 0 φ (F 0), cond_div_weak S 1 φ (F 1), cond_div_weak S 2 φ (F 2)]
  ring

/-- **Conditional transport, weak form.** With `ρ ∂Z/∂t + ρ u·∇Z = M_Z` and
`ρ ∂Λ/∂t + ρ u·∇Λ = M_Λ + ṁ_Λ`, for any field `Q`:
`G[φ (∂(ρQ)/∂t + ∇·(ρuQ))] = ∂/∂t G[φρQ] + ∇·G[φρuQ] − G[Q (φ_ζ M_Z + φ_η (M_Λ + ṁ_Λ))]`. -/
theorem cond_transport_weak (S : FilterCalculus A T) (φ : T) (ρ Q MZ MΛ mΛ : A) (u : Fin 3 → A)
    (hZ : ρ * S.dt S.Z + ρ * (u 0 * S.d 0 S.Z + u 1 * S.d 1 S.Z + u 2 * S.d 2 S.Z) = MZ)
    (hΛ : ρ * S.dt S.Λ + ρ * (u 0 * S.d 0 S.Λ + u 1 * S.d 1 S.Λ + u 2 * S.d 2 S.Λ)
        = MΛ + mΛ) :
    S.G (S.ev φ * (S.dt (ρ * Q) + S.d 0 (ρ * u 0 * Q) + S.d 1 (ρ * u 1 * Q)
        + S.d 2 (ρ * u 2 * Q)))
      = S.dt (S.G (S.ev φ * (ρ * Q))) + S.d 0 (S.G (S.ev φ * (ρ * u 0 * Q)))
        + S.d 1 (S.G (S.ev φ * (ρ * u 1 * Q))) + S.d 2 (S.G (S.ev φ * (ρ * u 2 * Q)))
        - S.G (Q * (S.ev (S.dζ φ) * MZ + S.ev (S.dη φ) * (MΛ + mΛ))) := by
  have hpt : S.dt (S.ev φ * (ρ * Q)) + S.d 0 (S.ev φ * (ρ * u 0 * Q))
        + S.d 1 (S.ev φ * (ρ * u 1 * Q)) + S.d 2 (S.ev φ * (ρ * u 2 * Q))
      = S.ev φ * (S.dt (ρ * Q) + S.d 0 (ρ * u 0 * Q) + S.d 1 (ρ * u 1 * Q)
          + S.d 2 (ρ * u 2 * Q))
        + Q * (S.ev (S.dζ φ) * MZ + S.ev (S.dη φ) * (MΛ + mΛ)) := by
    rw [S.dt_mul (S.ev φ) (ρ * Q), S.d_mul 0 (S.ev φ) (ρ * u 0 * Q),
      S.d_mul 1 (S.ev φ) (ρ * u 1 * Q), S.d_mul 2 (S.ev φ) (ρ * u 2 * Q),
      S.chain_t, S.chain 0, S.chain 1, S.chain 2, ← hZ, ← hΛ]
    ring
  have h2 := congrArg S.G hpt
  simp only [S.G_add, S.G_d, S.G_dt] at h2
  linear_combination (-1 : A) * h2

/-- **Mueller Eq. (43), weak form.** `cond_transport_weak` with `Q = 1` and continuity
`∂ρ/∂t + ∇·(ρu) = 0` gives the transport equation of the density-weighted subfilter PDF,
tested against `φ`. -/
theorem pdf_weak (S : FilterCalculus A T) (φ : T) (ρ MZ MΛ mΛ : A) (u : Fin 3 → A)
    (hc : S.dt ρ + S.d 0 (ρ * u 0) + S.d 1 (ρ * u 1) + S.d 2 (ρ * u 2) = 0)
    (hZ : ρ * S.dt S.Z + ρ * (u 0 * S.d 0 S.Z + u 1 * S.d 1 S.Z + u 2 * S.d 2 S.Z) = MZ)
    (hΛ : ρ * S.dt S.Λ + ρ * (u 0 * S.d 0 S.Λ + u 1 * S.d 1 S.Λ + u 2 * S.d 2 S.Λ)
        = MΛ + mΛ) :
    S.dt (S.G (S.ev φ * ρ)) + S.d 0 (S.G (S.ev φ * (ρ * u 0)))
        + S.d 1 (S.G (S.ev φ * (ρ * u 1))) + S.d 2 (S.G (S.ev φ * (ρ * u 2)))
      = S.G (S.ev (S.dζ φ) * MZ + S.ev (S.dη φ) * (MΛ + mΛ)) := by
  have h := cond_transport_weak S φ ρ 1 MZ MΛ mΛ u hZ hΛ
  simp only [mul_one, one_mul] at h
  rw [hc, mul_zero, S.G_zero] at h
  linear_combination (-1 : A) * h

/-- The two-point filter `G f (x) = (f (x + h x) + f (x − h x))/2`. Its kernel
`(δ(x′ − x − h x) + δ(x′ − x + h x))/2` has total weight 1, so constants are left unchanged, and
its half-width `h x` may vary with position. -/
noncomputable def twoPointFilter (h : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + h x) + f (x - h x)) / 2

/-- **Corrigendum Q3.** A filter whose kernel varies with position need not commute with
differentiation, which (43)–(45) assume. Example: the normalized two-point filter
`twoPointFilter` with the position-dependent half-width `h x = x`. It maps the constant 1 to 1,
but for `f x = x²` it gives `d(G f)/dx = 4` and `G(df/dx) = 2` at `x = 1`. -/
theorem variable_kernel_not_commuting :
    (∀ x, twoPointFilter id (fun _ => 1) x = 1) ∧
      deriv (twoPointFilter id (fun x => x ^ 2)) 1
        ≠ twoPointFilter id (deriv (fun x => x ^ 2)) 1 := by
  refine ⟨fun x => by norm_num [twoPointFilter], ?_⟩
  have h1 : twoPointFilter id (fun x : ℝ => x ^ 2) = fun x => 2 * x ^ 2 := by
    funext x
    simp only [twoPointFilter, id]
    ring
  have h2 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  have h3 : deriv (fun x : ℝ => 2 * x ^ 2) 1 = 4 := by
    simp
    norm_num
  rw [h1, h2, h3]
  norm_num [twoPointFilter]

end Mueller2020

end PDRM
