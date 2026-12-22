import PDRM.Basic

/-!
# Non-equilibrium manifold by conditional filtering (Mueller 2020, Section 3)

Equation numbers refer to M. E. Mueller, Combust. Flame 214 (2020) 287–305.

Sample-space algebra of Eqs. (44)–(55). At a sample point `(ζ, η)` (`η` is the sample-space
value of `Λ`), a conditionally filtered quantity is described by its value and its first and
second sample-space derivatives (`SJet`).

The file covers the primary closure hypothesis and why its coefficients are forced
(Eqs. (46) and (48)–(49); the closed flux (50) is used as printed, and the unclosed flux
(47), the counterpart of (46) in `η`, is not stated), the cancellation that turns the closed
fluxes into the sample-space mixing operator (Eq. (51)), the source terms under first-order
closure (Eqs. (51)–(53)), the equilibrium limit (Eq. (55)), the closure being exact when
`Y = F(Z, Λ)`, the combination of molecular diffusion with the "effective advection" terms
(corrigendum item Q4), and the generalized Lagrangian derivative of the reference species in
(54).

## Main results

* `SJet` — value and first and second sample-space derivatives of a conditional quantity at
  one sample point `(ζ, η)`.
* `eq46_linear` — the exact flux of Eq. (46) for a scalar linear in `(Z, Λ)`.
* `eq49_coefficients` — Eqs. (48)–(49): a closed flux linear in the conditional mean and its
  sample-space gradient, required to be exact for every scalar linear in `Z` and `Λ`, has
  its coefficients forced to those of Eq. (49).
* `eq49_exact_for_manifold` — if `Y = F(Z, Λ)` exactly, the exact flux (46) equals the closed
  flux (49) with `Ỹ = F`.
* `eq51_mixing`, `eq51_mixing_chi` — the closed fluxes leave only the second-order
  sample-space mixing operator, also written with density weighting, Eq. (51).
* `eq52_sources` — under first-order closure the source terms leave `−∂Ỹ/∂η ⟨ṁ_Λ|ζη⟩P̄`,
  Eqs. (51)–(52).
* `eq55` — dropping the generalized Lagrangian derivative in (53) gives the equilibrium
  manifold equation (13) for conditional means, Eqs. (53) and (55).
* `eq52_molecular_combine` — molecular diffusion and the four "effective advection" terms of
  (52) combine into physical-space diffusion of the conditional mean plus a drift
  (corrigendum item Q4).
* `reference_molecular_cancel` — for a reference `Y_R = f(Z, Λ)` pointwise, the molecular
  terms of its generalized Lagrangian derivative cancel, Eq. (54).
* `eq54_reference_lagrangian` — for a reference prescribed only as a conditional mean, the
  reference term of Eq. (54) vanishes exactly when the divergence of its conditional
  turbulent flux does.
* `eq54_reference_term_nonzero` — the reference term of Eq. (54) need not vanish outside the
  equilibrium limit.

## Notation

`K = ⟨ρχ_ZZ|ζη⟩P̄/2`, `Kc = ⟨ρχ_ZΛ|ζη⟩P̄/2`, `Kl = ⟨ρχ_ΛΛ|ζη⟩P̄/2`; with density weighting
these are `ρ̄ χ̃ P̃/2` (Eqs. (39)–(41)).
-/

noncomputable section

namespace PDRM

namespace Mueller2020

/-- Value and first and second sample-space derivatives of a conditional quantity at one
sample point `(ζ, η)`; `z` stands for `∂/∂ζ` and `l` for `∂/∂η`. -/
structure SJet where
  /-- the value -/
  v : ℝ
  /-- `∂/∂ζ` -/
  z : ℝ
  /-- `∂/∂η` -/
  l : ℝ
  /-- `∂²/∂ζ²` -/
  zz : ℝ
  /-- `∂²/∂ζ∂η` -/
  zl : ℝ
  /-- `∂²/∂η²` -/
  ll : ℝ

/-! ### Primary closure hypothesis: Eqs. (46)–(50) -/

/-- **Eq. (46) for a scalar linear in `(Z, Λ)`.** For `Y = a + bZ + cΛ`, on the conditioning
surface `Y = a + bζ + cη`, so `G = 2⟨ρD ∇Y·∇Z|ζη⟩P̄ = 2(b K + c Kc)`,
`∂/∂ζ (⟨ρYχ_ZZ|ζη⟩P̄/2) = b K + (a + bζ + cη) ∂K/∂ζ`, and
`∂/∂η (⟨ρYχ_ZΛ|ζη⟩P̄/2) = c Kc + (a + bζ + cη) ∂Kc/∂η`. The exact flux (46) is then
`b K + c Kc − (a + bζ + cη)(∂K/∂ζ + ∂Kc/∂η)`. -/
theorem eq46_linear (K Kc : SJet) (ζ η a b c G Q1z Q2l : ℝ)
    (hG : G = 2 * (b * K.v + c * Kc.v))
    (hQ1 : Q1z = b * K.v + (a + b * ζ + c * η) * K.z)
    (hQ2 : Q2l = c * Kc.v + (a + b * ζ + c * η) * Kc.l) :
    G - Q1z - Q2l = b * K.v + c * Kc.v - (a + b * ζ + c * η) * (K.z + Kc.l) := by
  rw [hG, hQ1, hQ2]
  ring

/-- **Eqs. (48)–(49).** If the flux is assumed linear in the conditional mean and its
sample-space gradient, `J_ζ = A Ỹ + B ∂Ỹ/∂ζ + C ∂Ỹ/∂η`, and is required to be exact for
every scalar linear in `Z` and `Λ` (linearity of mixing), the coefficients are forced:
`A = −(∂K/∂ζ + ∂Kc/∂η)`, `B = K`, `C = Kc`, which is Eq. (49). -/
theorem eq49_coefficients (K Kc : SJet) (ζ η A B C : ℝ)
    (h : ∀ a b c : ℝ, A * (a + b * ζ + c * η) + B * b + C * c
        = b * K.v + c * Kc.v - (a + b * ζ + c * η) * (K.z + Kc.l)) :
    A = -(K.z + Kc.l) ∧ B = K.v ∧ C = Kc.v := by
  have h1 := h 1 0 0
  have h2 := h (-ζ) 1 0
  have h3 := h (-η) 0 1
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

/-- **The closure is exact on a manifold.** If `Y = F(Z, Λ)` exactly, the exact flux (46) equals the
closed flux (49) with `Ỹ = F`: here `G = 2⟨ρD ∇Y·∇Z|ζη⟩P̄ = 2(F_ζ K + F_η Kc)`,
`⟨ρYχ_ZZ|ζη⟩P̄/2 = F K`, and `⟨ρYχ_ZΛ|ζη⟩P̄/2 = F Kc`. -/
theorem eq49_exact_for_manifold (F K Kc : SJet) (G Q1z Q2l : ℝ)
    (hG : G = 2 * (F.z * K.v + F.l * Kc.v))
    (hQ1 : Q1z = F.z * K.v + F.v * K.z)
    (hQ2 : Q2l = F.l * Kc.v + F.v * Kc.l) :
    G - Q1z - Q2l = -(K.z + Kc.l) * F.v + K.v * F.z + Kc.v * F.l := by
  rw [hG, hQ1, hQ2]
  ring

/-! ### Combination with the PDF equation: Eqs. (44), (45), (51) -/

/-- `∂J_ζ/∂ζ` for the closed flux (49), `J_ζ = −(∂K/∂ζ + ∂Kc/∂η) Ỹ + K ∂Ỹ/∂ζ + Kc ∂Ỹ/∂η`,
by the product rule. -/
def dJζ (Y K Kc : SJet) : ℝ :=
  -(K.zz + Kc.zl) * Y.v - (K.z + Kc.l) * Y.z + K.z * Y.z + K.v * Y.zz + Kc.z * Y.l
    + Kc.v * Y.zl

/-- `∂J_η/∂η` for the closed flux (50), `J_η = −(∂Kc/∂ζ + ∂Kl/∂η) Ỹ + Kc ∂Ỹ/∂ζ + Kl ∂Ỹ/∂η`. -/
def dJη (Y Kc Kl : SJet) : ℝ :=
  -(Kc.zl + Kl.ll) * Y.v - (Kc.z + Kl.l) * Y.l + Kc.l * Y.z + Kc.v * Y.zl + Kl.l * Y.l
    + Kl.v * Y.ll

/-- **Eq. (51), mixing terms.** The sample-space divergence of the closed fluxes in (45),
minus `Ỹ` times the mixing terms of the PDF equation (44), leaves only the second-order
mixing operator; every first-derivative term cancels. -/
theorem eq51_mixing (Y K Kc Kl : SJet) :
    dJζ Y K Kc + dJη Y Kc Kl + Y.v * (K.zz + 2 * Kc.zl + Kl.ll)
      = K.v * Y.zz + 2 * Kc.v * Y.zl + Kl.v * Y.ll := by
  simp only [dJζ, dJη]
  ring

/-- **Eq. (51) with density weighting.** With `K = ρ̄P̃ χ̃_ZZ/2`, `Kc = ρ̄P̃ χ̃_ZΛ/2`, and
`Kl = ρ̄P̃ χ̃_ΛΛ/2`, the result is `ρ̄P̃ (χ̃_ZZ/2 Ỹ_ζζ + χ̃_ZΛ Ỹ_ζη + χ̃_ΛΛ/2 Ỹ_ηη)`. -/
theorem eq51_mixing_chi (Y K Kc Kl : SJet) (ρP χZZ χZΛ χΛΛ : ℝ)
    (hK : K.v = ρP * χZZ / 2) (hKc : Kc.v = ρP * χZΛ / 2) (hKl : Kl.v = ρP * χΛΛ / 2) :
    dJζ Y K Kc + dJη Y Kc Kl + Y.v * (K.zz + 2 * Kc.zl + Kl.ll)
      = ρP * (χZZ / 2 * Y.zz + χZΛ * Y.zl + χΛΛ / 2 * Y.ll) := by
  rw [eq51_mixing, hK, hKc, hKl]
  ring

/-- **Eqs. (51)–(52), source terms.** With first-order closure
`⟨Y ṁ_Λ|ζη⟩ = Ỹ ⟨ṁ_Λ|ζη⟩`, the `Λ`-source term of (45), minus `Ỹ` times
that of (44), is `−∂Ỹ/∂η ⟨ṁ_Λ|ζη⟩P̄`. `Q` is the sample-space jet of `⟨ṁ_Λ|ζη⟩P̄` and
`YQl = ∂/∂η (⟨Y ṁ_Λ|ζη⟩P̄)`. -/
theorem eq52_sources (Y Q : SJet) (YQl : ℝ) (hC3 : YQl = Y.l * Q.v + Y.v * Q.l) :
    -YQl + Y.v * Q.l = -(Y.l * Q.v) := by
  rw [hC3]
  ring

/-- **Eqs. (53) and (55).** Dropping the generalized Lagrangian derivative in (53) and
multiplying by `ρ` gives the equilibrium manifold equation (13) for conditional means.
`mk = ṁ_k/ρ` and `mΛ = ṁ_Λ/ρ` are the first-order-closed specific sources. -/
theorem eq55 (ρ χZZ χZΛ χΛΛ mk mΛ : ℝ) (Y : SJet)
    (h : 0 = mk - Y.l * mΛ + χZZ / 2 * Y.zz + χZΛ * Y.zl + χΛΛ / 2 * Y.ll) :
    Y.l * (ρ * mΛ) = ρ * χZZ / 2 * Y.zz + ρ * χZΛ * Y.zl + ρ * χΛΛ / 2 * Y.ll + ρ * mk := by
  linear_combination ρ * h

/-! ### The generalized Lagrangian derivative -/

/-- **Corrigendum Q4.** Under first-order closure (`Y = Ỹ(ζ, η; x, t)` on
the conditioning surface) the fourth to eighth terms of (52) — molecular diffusion and the
four "effective advection" terms — combine into physical-space diffusion of the conditional
mean plus a drift `(∂a/∂ζ + ∂c/∂η) ∂Ỹ/∂x`. One direction `x_j`; `a = ⟨ρD ∂Z/∂x_j|ζη⟩P̄`,
`c = ⟨ρD ∂Λ/∂x_j|ζη⟩P̄`, `R = ⟨ρD|ζη⟩P̄ ∂Ỹ/∂x_j`; suffixes `z`, `l`, `x` are `∂/∂ζ`, `∂/∂η`,
`∂/∂x_j`. The individual "advection" terms do not survive in aggregate. -/
theorem eq52_molecular_combine (Y Yz Yl Yx Yzx Ylx a ax az azx c cx cl clx Rx : ℝ) :
    -((Yzx * a + Yz * ax) + (Ylx * c + Yl * cx) + Rx)
      + (Yzx * a + Yz * ax + Yx * az + Y * azx) - Y * azx
      + (Ylx * c + Yl * cx + Yx * cl + Y * clx) - Y * clx
      = -Rx + Yx * (az + cl) := by
  ring

/-- **Eq. (54), molecular terms of the reference.** If the reference is a function of the
manifold coordinates pointwise, `Y_R = f(Z, Λ)` with `f` independent of `(x, t)`, the
molecular terms of the generalized Lagrangian derivative of the reference cancel. Per
direction: `∂/∂x_j ⟨ρD ∂Y_R/∂x_j⟩P̄ = f_ζ a_x + f_η c_x`,
`∂²/∂x_j∂ζ ⟨ρD Y_R ∂Z/∂x_j⟩P̄ = f_ζ a_x + f a_ζx`, and likewise for `Λ`. -/
theorem reference_molecular_cancel (f fz fl ax azx cx clx : ℝ) :
    -(fz * ax + fl * cx) + (fz * ax + f * azx) - f * azx + (fl * cx + f * clx) - f * clx = 0 := by
  ring

/-- **Eq. (54), the reference term.** With the reference prescribed only as a conditional mean,
`Ỹ_R = f(ζ, η)` (so `∂Ỹ_R/∂t = ∂Ỹ_R/∂x = 0`), and the molecular terms at first order, the
generalized Lagrangian derivative of the reference in (54) equals the divergence of its
conditional turbulent flux divided by `ρ̄P̃`. It therefore vanishes exactly when that
divergence does: under (i) `Y_R = f(Z, Λ)` pointwise (no conditional fluctuation) or
(ii) gradient-transport closure of the flux (proportional to `∂Ỹ_R/∂x = 0`), but not in
general. -/
theorem eq54_reference_lagrangian (P Yt Yx u Fx M Dstar : ℝ) (hP : P ≠ 0)
    (hYt : Yt = 0) (hYx : Yx = 0) (hM : M = 0)
    (hD : Dstar = Yt + u * Yx + Fx / P + M) :
    Dstar = 0 ↔ Fx = 0 := by
  rw [hD, hYt, hYx, hM]
  constructor
  · intro h0
    have h1 : Fx / P = 0 := by linarith
    exact (div_eq_zero_iff.mp h1).resolve_right hP
  · intro h0
    rw [h0, zero_div]
    ring

/-- **Eq. (54), the reference term need not vanish.** The hypotheses of
`eq54_reference_lagrangian` (a prescribed reference, with the molecular terms at first order)
are consistent with a nonzero divergence of the reference's conditional turbulent flux, and
then the term is nonzero: here it equals 1. Outside the equilibrium limit, the term can be
dropped only where that divergence vanishes. -/
theorem eq54_reference_term_nonzero :
    ∃ P Yt Yx u Fx M Dstar : ℝ, P ≠ 0 ∧ Yt = 0 ∧ Yx = 0 ∧ M = 0 ∧
      Dstar = Yt + u * Yx + Fx / P + M ∧ Dstar ≠ 0 :=
  ⟨1, 0, 0, 0, 1, 0, 1, one_ne_zero, rfl, rfl, rfl, by norm_num, one_ne_zero⟩

end Mueller2020

end PDRM
