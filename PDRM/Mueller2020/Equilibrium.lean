import PDRM.Basic

/-!
# Equilibrium manifold, unity Lewis numbers (Mueller 2020, Section 2)

Equation numbers refer to M. E. Mueller, Combust. Flame 214 (2020) 287–305.

Every theorem is a pointwise statement: the hypotheses are the physical transport equations
at one point of space and time, and the chain rule enters only through `MJet.comp` (see
`PDRM.Basic`).

The file covers Eqs. (6)–(7) (coordinate transformation), (9)–(14) (generalized progress
variable and closed manifold equations), (15)–(16) (linear reference), (17)–(19) (weighted
reference), (20) and (22)–(25) (premixed and homogeneous limits), and (26)–(32) and (34)
(nonpremixed limit). The temperature equation (21) of the premixed limit and the transport
equation (33) of `Λ` in the nonpremixed limit are not stated separately.

## Main results

* `eq6`, `eq7` — the coordinate transformation of the species and temperature equations; for
  a species, `∂F/∂Λ [ρ ∂Λ/∂t + ρ u·∇Λ − ∇·(ρD∇Λ)] = ℒ[F] + ṁ`, Eqs. (6)–(7).
* `eq12_iff` — with `Λ` defined through a reference species `Y_R = f_R(Z, Λ)`,
  `∂f_R/∂Λ ≠ 0`, and `ṁ_Λ` defined by (11), the reference-species equation holds exactly when
  `Λ` obeys its transport equation (12), Eqs. (9)–(12).
* `eq13`, `eq14` — the closed manifold equations, `∂Y/∂Λ ṁ_Λ = ℒ[Y] + ṁ` for every species
  whose mass fraction is a function on the manifold, and the closed temperature equation,
  Eqs. (13)–(14).
* `linRef`, `linRef_Λ_eq_zero_iff`, `reference_source_undetermined` — the linear reference
  (15); its `∂Y_R/∂Λ = Y_eq − Y_u` vanishes at the streams, and where `∂f/∂Λ = 0` the reference
  equation does not determine `ṁ_Λ` (corrigendum item Q1).
* `eq16_general`, `eq16_printed` — the source of the linear reference in general, and in the
  printed form when the unburned profile is a linear mix of the streams (`Y_u'' = 0`, as
  under the unity Lewis numbers of Section 2), Eq. (16).
* `eq16_printed_iff`, `eq16_printed_counterexample` — the printed Eq. (16) holds exactly when
  the omitted term `ρχ_ZZ/2 (1 − Λ) Y_u''` vanishes, and fails for a curved unburned profile,
  which Section 2 excludes (see the remark on (M16) in the corrigendum).
* `eq19` — for a weighted reference `Y_R^W = Σ a_k(Z, Λ) Y_k`,
  `ṁ_Λ (∂f_W/∂Λ − Σ Y_k ∂a_k/∂Λ) = Σ a_k (ℒ[Y_k] + ṁ_k)`, Eq. (19).
* `eq20`, `eq22_mixing_term_zero_iff` — in the premixed limit the manifold equation is
  one-dimensional in `Λ`, Eq. (20), and the mixing contribution to the source vanishes
  exactly for a reference linear in `Λ`, Eq. (22), as the paper says of Bray et al. (2005).
* `eq23_exact`, `eq23_rearranged`, `eq23_limit` — the exact relation obtained by eliminating
  `ṁ_Λ` in the premixed limit, the rearranged second expression of Eq. (23) once the sources
  are dropped, and the limit `χ_ΛΛ → ∞`, in which the chemical sources drop out of (20) as
  the paper states.
* `eq24`, `eq25` — in the homogeneous limit `∂Y/∂Λ ṁ_R = ∂f/∂Λ ṁ_k`, and `Λ` is a rescaled
  pseudo-time, Eqs. (24)–(25).
* `eq27_28`, `aligned_chiΛΛ_zero_iff` — with `∇Λ = b ∇Z`, `χ_ΛΛ = b² χ_ZZ` and
  `χ_ZΛ = b χ_ZZ`, Eqs. (27)–(28), so `χ_ΛΛ = 0` only if `b = 0` (corrigendum item G1).
* `eq30`, `eq31`, `eq34` — the nonpremixed limit `∂Y/∂Λ ṁ*_Λ = (ρχ_ZZ/2) d²Y/dZ² + ṁ`, the
  closed temperature equation in that limit, and the steady flamelet equation on the branch
  `ṁ*_Λ = 0`, Eqs. (30)–(32) and (34).

## References

* M. E. Mueller, *Physically-derived reduced-order manifold-based modeling for multi-modal
  turbulent combustion*, Combust. Flame 214 (2020) 287–305.
-/

noncomputable section

namespace PDRM

namespace Mueller2020

open Flow

/-! ### Coordinate transformation: Eqs. (6) and (7) -/

/-- **Eq. (6).** A species obeying the unity-Lewis equation (1), whose mass fraction is a
function `F(Z, Λ)`, with `Z` a conserved scalar obeying (3) with the same diffusivity:
`∂F/∂Λ [ρ ∂Λ/∂t + ρ u·∇Λ − ∇·(ρD∇Λ)] = ℒ[F] + ṁ`. -/
theorem eq6 (f : Flow) (Z Λ : PJet) (F : MJet) (mdot : ℝ)
    (hY : f.adv (F.comp Z Λ) = f.diff (F.comp Z Λ) + mdot)
    (hZ : f.adv Z = f.diff Z) :
    F.Λ * (f.adv Λ - f.diff Λ) = (f.mix Z Λ).L F + mdot := by
  have h1 := f.adv_comp F Z Λ
  have h2 := f.diff_comp F Z Λ
  linear_combination hY - h1 + h2 - F.Z * hZ

/-- **Eq. (7).** Temperature on the manifold. The hypothesis is Eq. (2) with `λ/c_p = ρD`;
`hm` stands for `Σ_k h_k ṁ_k`, `cp` for `c_p`, `CP` for `c_p` as a function on the
manifold, and `cpk k` for `c_{p,k}`. -/
theorem eq7 {ι : Type*} (s : Finset ι) (f : Flow) (Z Λ : PJet) (T CP : MJet)
    (Y : ι → MJet) (cp hm : ℝ) (cpk : ι → ℝ)
    (hT : f.adv (T.comp Z Λ) = f.diff (T.comp Z Λ) - hm / cp
        + f.ρ * f.D / cp * PJet.dot (T.comp Z Λ) (CP.comp Z Λ)
        + (∑ k ∈ s, cpk k / cp * (f.ρ * f.D * PJet.dot ((Y k).comp Z Λ) (T.comp Z Λ))))
    (hZ : f.adv Z = f.diff Z) :
    T.Λ * (f.adv Λ - f.diff Λ) = (f.mix Z Λ).L T - hm / cp + 1 / cp * (f.mix Z Λ).B T CP
        + (∑ k ∈ s, cpk k / cp * (f.mix Z Λ).B (Y k) T) := by
  have hs : (∑ k ∈ s, cpk k / cp * (f.ρ * f.D * PJet.dot ((Y k).comp Z Λ) (T.comp Z Λ)))
      = ∑ k ∈ s, cpk k / cp * (f.mix Z Λ).B (Y k) T := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [f.dot_comp (Y k) T Z Λ]
  have h1 := f.adv_comp T Z Λ
  have h2 := f.diff_comp T Z Λ
  have h3 := f.dot_comp T CP Z Λ
  linear_combination hT - h1 + h2 - T.Z * hZ + 1 / cp * h3 + hs

/-! ### The generalized progress variable: Eqs. (9)–(14) -/

/-- **Eqs. (9)–(12).** Define `Λ` pointwise through a reference
species, `Y_R = f_R(Z, Λ)` with `∂f_R/∂Λ ≠ 0`, and define `ṁ_Λ` by Eq. (11). Then the
reference-species equation holds exactly when `Λ` obeys its transport equation (12). No
assumption about the other species is used. -/
theorem eq12_iff (f : Flow) (Z Λ : PJet) (fR : MJet) (mdotR mdotΛ : ℝ)
    (hZ : f.adv Z = f.diff Z) (hfR : fR.Λ ≠ 0)
    (hsrc : mdotΛ = ((f.mix Z Λ).L fR + mdotR) / fR.Λ) :
    f.adv (fR.comp Z Λ) = f.diff (fR.comp Z Λ) + mdotR ↔ f.adv Λ - f.diff Λ = mdotΛ := by
  have h1 := f.adv_comp fR Z Λ
  have h2 := f.diff_comp fR Z Λ
  rw [hsrc, eq_div_iff hfR]
  constructor
  · intro hY
    linear_combination hY - h1 + h2 - fR.Z * hZ
  · intro hΛ
    linear_combination hΛ + h1 - h2 + fR.Z * hZ

/-- **Eq. (13).** With `Λ` obeying (12), every species whose mass fraction is a function on
the manifold satisfies the closed manifold equation `∂Y/∂Λ ṁ_Λ = ℒ[Y] + ṁ`. -/
theorem eq13 (f : Flow) (Z Λ : PJet) (Y : MJet) (mdot mdotΛ : ℝ)
    (hY : f.adv (Y.comp Z Λ) = f.diff (Y.comp Z Λ) + mdot)
    (hZ : f.adv Z = f.diff Z) (hΛ : f.adv Λ - f.diff Λ = mdotΛ) :
    Y.Λ * mdotΛ = (f.mix Z Λ).L Y + mdot := by
  have h := eq6 f Z Λ Y mdot hY hZ
  linear_combination h - Y.Λ * hΛ

/-- **Eq. (14).** The closed temperature equation. -/
theorem eq14 {ι : Type*} (s : Finset ι) (f : Flow) (Z Λ : PJet) (T CP : MJet)
    (Y : ι → MJet) (cp hm mdotΛ : ℝ) (cpk : ι → ℝ)
    (hT : f.adv (T.comp Z Λ) = f.diff (T.comp Z Λ) - hm / cp
        + f.ρ * f.D / cp * PJet.dot (T.comp Z Λ) (CP.comp Z Λ)
        + (∑ k ∈ s, cpk k / cp * (f.ρ * f.D * PJet.dot ((Y k).comp Z Λ) (T.comp Z Λ))))
    (hZ : f.adv Z = f.diff Z) (hΛ : f.adv Λ - f.diff Λ = mdotΛ) :
    T.Λ * mdotΛ = (f.mix Z Λ).L T - hm / cp + 1 / cp * (f.mix Z Λ).B T CP
        + (∑ k ∈ s, cpk k / cp * (f.mix Z Λ).B (Y k) T) := by
  have h := eq7 s f Z Λ T CP Y cp hm cpk hT hZ
  linear_combination h - T.Λ * hΛ

/-! ### The linear reference: Eqs. (15)–(16) -/

/-- The linear reference (15), `Y_R = Λ (Y_eq(Z) − Y_u(Z)) + Y_u(Z)`, at the point
`Λ = lam`. The arguments are the values and first two `Z`-derivatives of the equilibrium
and unburned reference profiles. -/
def linRef (lam yeq yeq' yeq'' yu yu' yu'' : ℝ) : MJet where
  v := lam * (yeq - yu) + yu
  Z := lam * (yeq' - yu') + yu'
  Λ := yeq - yu
  ZZ := lam * (yeq'' - yu'') + yu''
  ZΛ := yeq' - yu'
  ΛΛ := 0

/-- The linear reference is linear in `Λ`: `∂²Y_R/∂Λ² = 0`. -/
theorem linRef_ΛΛ (lam yeq yeq' yeq'' yu yu' yu'' : ℝ) :
    (linRef lam yeq yeq' yeq'' yu yu' yu'').ΛΛ = 0 := rfl

/-- **Corrigendum Q1.** For the linear reference, `∂Y_R/∂Λ = Y_eq − Y_u`, which vanishes
exactly where the equilibrium and unburned values coincide (at the streams, `Z = 0` and
`Z = 1`). -/
theorem linRef_Λ_eq_zero_iff (lam yeq yeq' yeq'' yu yu' yu'' : ℝ) :
    (linRef lam yeq yeq' yeq'' yu yu' yu'').Λ = 0 ↔ yeq = yu := by
  show yeq - yu = 0 ↔ yeq = yu
  exact sub_eq_zero

/-- **Corrigendum Q1.** Where `∂f/∂Λ = 0` the reference equation does not determine
`ṁ_Λ`: if `ℒ[f] + ṁ_R = 0` every value satisfies it, and otherwise none does. The formula
`ṁ_Λ = (ℒ[f] + ṁ_R)/(∂f/∂Λ)` is then a `0/0` limit. (Lean defines `x/0 = 0`, so the
formula would silently return `0`; the theorems in this project always carry `∂f/∂Λ ≠ 0`
as a hypothesis where they divide by it.) -/
theorem reference_source_undetermined (fΛ L mR : ℝ) (hf : fΛ = 0) :
    ((∀ mΛ : ℝ, fΛ * mΛ = L + mR) ↔ L + mR = 0) ∧
    (L + mR ≠ 0 → ∀ mΛ : ℝ, fΛ * mΛ ≠ L + mR) := by
  subst hf
  constructor
  · constructor
    · intro h
      have h0 := h 0
      linarith
    · intro h mΛ
      rw [h, zero_mul]
  · intro h mΛ h'
    apply h
    rw [← h', zero_mul]

/-- **Eq. (16), general form.** For the linear reference, the source defined by (11) satisfies
`(Y_eq − Y_u) ṁ_Λ = ρχ_ZZ/2 [Λ Y_eq'' + (1 − Λ) Y_u''] + ρχ_ZΛ (Y_eq' − Y_u') + ṁ_R`. -/
theorem eq16_general (m : Mix) (lam yeq yeq' yeq'' yu yu' yu'' mdotR mdotΛ : ℝ)
    (hsrc : (linRef lam yeq yeq' yeq'' yu yu' yu'').Λ * mdotΛ
        = m.L (linRef lam yeq yeq' yeq'' yu yu' yu'') + mdotR) :
    (yeq - yu) * mdotΛ = m.ρ * m.χZZ / 2 * (lam * yeq'' + (1 - lam) * yu'')
        + m.ρ * m.χZΛ * (yeq' - yu') + mdotR := by
  simp only [linRef, Mix.L] at hsrc
  linear_combination hsrc

/-- **Eq. (16) as printed.** When the unburned reference profile is a linear mix of the two
streams (`Y_u'' = 0`, true for unity Lewis numbers), the printed form holds. -/
theorem eq16_printed (m : Mix) (lam yeq yeq' yeq'' yu yu' yu'' mdotR mdotΛ : ℝ)
    (hsrc : (linRef lam yeq yeq' yeq'' yu yu' yu'').Λ * mdotΛ
        = m.L (linRef lam yeq yeq' yeq'' yu yu' yu'') + mdotR)
    (hlin : yu'' = 0) :
    (yeq - yu) * mdotΛ = m.ρ * m.χZZ / 2 * (yeq'' * lam) + m.ρ * m.χZΛ * (yeq' - yu')
        + mdotR := by
  have h := eq16_general m lam yeq yeq' yeq'' yu yu' yu'' mdotR mdotΛ hsrc
  rw [hlin] at h
  linear_combination h

/-- **Eq. (16), when the printed form holds.** The printed Eq. (16) holds exactly when the
omitted term `ρχ_ZZ/2 (1 − Λ) Y_u''` vanishes, as it does under the unity Lewis numbers of
Section 2. -/
theorem eq16_printed_iff (m : Mix) (lam yeq yeq' yeq'' yu yu' yu'' mdotR mdotΛ : ℝ)
    (hsrc : (linRef lam yeq yeq' yeq'' yu yu' yu'').Λ * mdotΛ
        = m.L (linRef lam yeq yeq' yeq'' yu yu' yu'') + mdotR) :
    (yeq - yu) * mdotΛ = m.ρ * m.χZZ / 2 * (yeq'' * lam) + m.ρ * m.χZΛ * (yeq' - yu')
        + mdotR ↔ m.ρ * m.χZZ / 2 * ((1 - lam) * yu'') = 0 := by
  have h := eq16_general m lam yeq yeq' yeq'' yu yu' yu'' mdotR mdotΛ hsrc
  constructor
  · intro hp
    linear_combination hp - h
  · intro h0
    linear_combination h + h0

/-- **Eq. (16), a curved unburned profile.** Section 2 excludes this case (with unity Lewis
numbers the unburned profile is linear in `Z`); outside it the general form is needed. With
a curved unburned profile (`Y_u'' = 1`) at
`Λ = 0`, `ρ = 1`, `χ_ZZ = 2`, the source required by the reference species (`ṁ_Λ = 1`)
does not satisfy the printed Eq. (16), which would give `ṁ_Λ = 0`. -/
theorem eq16_printed_counterexample :
    ∃ (m : Mix) (lam yeq yeq' yeq'' yu yu' yu'' mdotR mdotΛ : ℝ),
      (linRef lam yeq yeq' yeq'' yu yu' yu'').Λ * mdotΛ
          = m.L (linRef lam yeq yeq' yeq'' yu yu' yu'') + mdotR ∧
      (yeq - yu) * mdotΛ ≠ m.ρ * m.χZZ / 2 * (yeq'' * lam) + m.ρ * m.χZΛ * (yeq' - yu')
          + mdotR := by
  refine ⟨⟨1, 2, 0, 0⟩, 0, 1, 0, 0, 0, 0, 1, 0, 1, ?_, ?_⟩
  · simp only [linRef, Mix.L]
    norm_num
  · norm_num

/-! ### Weighted reference: Eqs. (17)–(19) -/

/-- **Eq. (19).** Weighted reference `Y_R^W = Σ a_k(Z, Λ) Y_k = f_W(Z, Λ)`. If each species in
the sum obeys the closed manifold equation (13), then
`ṁ_Λ (∂f_W/∂Λ − Σ Y_k ∂a_k/∂Λ) = Σ a_k (ℒ[Y_k] + ṁ_k)`. The hypothesis `hW` is the product
rule for `∂f_W/∂Λ`. -/
theorem eq19 {ι : Type*} (s : Finset ι) (m : Mix) (Y a : ι → MJet) (mdot : ι → ℝ)
    (fWΛ mdotΛ : ℝ)
    (hW : fWΛ = ∑ k ∈ s, ((a k).Λ * (Y k).v + (a k).v * (Y k).Λ))
    (hk : ∀ k ∈ s, (Y k).Λ * mdotΛ = m.L (Y k) + mdot k) :
    mdotΛ * (fWΛ - ∑ k ∈ s, (Y k).v * (a k).Λ)
      = ∑ k ∈ s, (a k).v * (m.L (Y k) + mdot k) := by
  have h1 : fWΛ - ∑ k ∈ s, (Y k).v * (a k).Λ = ∑ k ∈ s, (a k).v * (Y k).Λ := by
    rw [hW, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk' => ?_)
  rw [← hk k hk']
  ring

/-! ### Premixed and homogeneous limits: Eqs. (20) and (22)–(25) -/

/-- **Premixed limit, Section 2.2.1.** If `∇Z = 0` at the point, then `χ_ZZ = χ_ZΛ = 0`. -/
theorem premixed_chi (f : Flow) (Z Λ : PJet) (h1 : Z.x1 = 0) (h2 : Z.x2 = 0)
    (h3 : Z.x3 = 0) : f.chi Z Z = 0 ∧ f.chi Z Λ = 0 := by
  simp only [Flow.chi, PJet.dot, h1, h2, h3]
  constructor <;> ring

/-- **Eq. (20).** With `χ_ZZ = χ_ZΛ = 0` the manifold equation is one-dimensional in `Λ`. -/
theorem eq20 (m : Mix) (Y : MJet) (mdot mdotΛ : ℝ) (hZZ : m.χZZ = 0) (hZΛ : m.χZΛ = 0)
    (h : Y.Λ * mdotΛ = m.L Y + mdot) :
    Y.Λ * mdotΛ = m.ρ * m.χΛΛ / 2 * Y.ΛΛ + mdot := by
  simp only [Mix.L, hZZ, hZΛ] at h
  linear_combination h

/-- **Eq. (22).** In the premixed limit the mixing contribution to the source,
`(ρχ_ΛΛ/2) ∂²f/∂Λ²` (divided by `∂f/∂Λ`), vanishes exactly when `∂²f/∂Λ² = 0`, i.e. for a
reference linear in `Λ`, as the paper says in its remark on Bray et al. (2005). For the linear
normalized progress variable it therefore vanishes identically (see `linRef_ΛΛ`). -/
theorem eq22_mixing_term_zero_iff (ρ χΛΛ fΛΛ : ℝ) (hρ : ρ ≠ 0) (hχ : χΛΛ ≠ 0) :
    ρ * χΛΛ / 2 * fΛΛ = 0 ↔ fΛΛ = 0 := by
  have hc : ρ * χΛΛ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hρ hχ) two_ne_zero
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hc
  · intro h
    rw [h, mul_zero]

/-- **Eq. (23), exact form.** In the premixed limit, eliminating `ṁ_Λ` between the equations
for species `k` and the reference gives, with `c = ρχ_ΛΛ/2`,
`c (∂Y/∂Λ ∂²f/∂Λ² − ∂²Y/∂Λ² ∂f/∂Λ) = ∂f/∂Λ ṁ_k − ∂Y/∂Λ ṁ_R`.
Dividing by `c ∂f/∂Λ`, the right-hand side is `O(1/χ_ΛΛ)`, so as `χ_ΛΛ → ∞` the rearranged
second expression of (23) holds: `∂Y/∂Λ (∂f/∂Λ)⁻¹ ∂²f/∂Λ² = ∂²Y/∂Λ²` (see `eq23_limit`). -/
theorem eq23_exact (c YΛ YΛΛ fΛ fΛΛ mdot mdotR mdotΛ : ℝ)
    (hY : YΛ * mdotΛ = c * YΛΛ + mdot) (hR : fΛ * mdotΛ = c * fΛΛ + mdotR) :
    c * (YΛ * fΛΛ - YΛΛ * fΛ) = fΛ * mdot - YΛ * mdotR := by
  linear_combination fΛ * hY - YΛ * hR

/-- **Eq. (23), second expression.** When the chemical sources are negligible against the
mixing term (`χ_ΛΛ → ∞`), the first expression of (23), `∂Y/∂Λ ṁ_Λ = (ρχ_ΛΛ/2) ∂²Y/∂Λ²`
(Eq. (20) without `ṁ_k`), together with the same equation for the reference, gives the
rearranged second expression of (23): `∂Y/∂Λ (∂f/∂Λ)⁻¹ ∂²f/∂Λ² = ∂²Y/∂Λ²`. Here
`c = ρχ_ΛΛ/2`. (The first expression is printed with `∂Y/∂Λ` in place of `∂²Y/∂Λ²` on the
right; the rearranged expression shows that the second derivative is meant. This
typographical slip is item X5 of `TYPOS.md`.) -/
theorem eq23_rearranged (c YΛ YΛΛ fΛ fΛΛ mdotΛ : ℝ) (hc : c ≠ 0) (hf : fΛ ≠ 0)
    (hY : YΛ * mdotΛ = c * YΛΛ) (hR : fΛ * mdotΛ = c * fΛΛ) :
    YΛ * (fΛ⁻¹ * fΛΛ) = YΛΛ := by
  have h1 : c * (YΛ * fΛΛ - YΛΛ * fΛ) = 0 := by linear_combination fΛ * hY - YΛ * hR
  have h2 : YΛ * fΛΛ - YΛΛ * fΛ = 0 := (mul_eq_zero.mp h1).resolve_left hc
  have hinv := mul_inv_cancel₀ hf
  linear_combination fΛ⁻¹ * h2 + YΛΛ * hinv

/-- **Eq. (23), the limit `χ_ΛΛ → ∞`.** Let the premixed-limit equation (20) hold for species
`k` and for the reference at every value of `c = ρχ_ΛΛ/2`, with derivatives and sources that
may depend on `c`. If the source combination `∂f/∂Λ ṁ_k − ∂Y/∂Λ ṁ_R` stays bounded and
`|∂f/∂Λ|` stays away from zero, the residual of the rearranged second expression of (23),
`∂Y/∂Λ (∂f/∂Λ)⁻¹ ∂²f/∂Λ² − ∂²Y/∂Λ²`, tends to zero as `c → ∞`. The chemical sources therefore
drop out of (20) in this limit, as the paper states, and (23) is the limiting equation. -/
theorem eq23_limit (YΛ YΛΛ fΛ fΛΛ mdot mdotR mdotΛ : ℝ → ℝ) (M δ : ℝ) (hδ : 0 < δ)
    (hY : ∀ c, YΛ c * mdotΛ c = c * YΛΛ c + mdot c)
    (hR : ∀ c, fΛ c * mdotΛ c = c * fΛΛ c + mdotR c)
    (hf : ∀ c, δ ≤ |fΛ c|) (hM : ∀ c, |fΛ c * mdot c - YΛ c * mdotR c| ≤ M) :
    Filter.Tendsto (fun c => YΛ c * ((fΛ c)⁻¹ * fΛΛ c) - YΛΛ c) Filter.atTop (nhds 0) := by
  have bound : ∀ c, 0 < c → |YΛ c * ((fΛ c)⁻¹ * fΛΛ c) - YΛΛ c| ≤ M / δ * c⁻¹ := by
    intro c hc
    have hfpos : 0 < |fΛ c| := lt_of_lt_of_le hδ (hf c)
    have hf0 : fΛ c ≠ 0 := abs_pos.mp hfpos
    have hex := eq23_exact c (YΛ c) (YΛΛ c) (fΛ c) (fΛΛ c) (mdot c) (mdotR c) (mdotΛ c)
      (hY c) (hR c)
    have hinvf := mul_inv_cancel₀ hf0
    have hinvc := mul_inv_cancel₀ hc.ne'
    have hres : YΛ c * ((fΛ c)⁻¹ * fΛΛ c) - YΛΛ c
        = (fΛ c * mdot c - YΛ c * mdotR c) * (fΛ c)⁻¹ * c⁻¹ := by
      linear_combination YΛΛ c * hinvf
        - (YΛ c * fΛΛ c * (fΛ c)⁻¹ - YΛΛ c * fΛ c * (fΛ c)⁻¹) * hinvc
        + (fΛ c)⁻¹ * c⁻¹ * hex
    rw [hres, abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos hc]
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM c)
    have h1 : |fΛ c|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hf c)
    calc |fΛ c * mdot c - YΛ c * mdotR c| * |fΛ c|⁻¹ * c⁻¹ ≤ M * δ⁻¹ * c⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hc.le)
          exact mul_le_mul (hM c) h1 (inv_nonneg.mpr (abs_nonneg _)) hM0
      _ = M / δ * c⁻¹ := by rw [div_eq_mul_inv]
  have hlim : Filter.Tendsto (fun c : ℝ => M / δ * c⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (M / δ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_gt_atTop 0] with c hc
  rw [Real.norm_eq_abs]
  exact bound c hc

/-- **Eqs. (24)–(25), homogeneous limit.** With all dissipation rates zero, the manifold
equations for species `k` and the reference give `∂Y/∂Λ ṁ_R = ∂f/∂Λ ṁ_k`. -/
theorem eq24 (m : Mix) (Y fR : MJet) (mdot mdotR mdotΛ : ℝ)
    (h0 : m.χZZ = 0) (h1 : m.χZΛ = 0) (h2 : m.χΛΛ = 0)
    (hY : Y.Λ * mdotΛ = m.L Y + mdot) (hR : fR.Λ * mdotΛ = m.L fR + mdotR) :
    Y.Λ * mdotR = fR.Λ * mdot := by
  simp only [Mix.L, h0, h1, h2] at hY hR
  linear_combination fR.Λ * hY - Y.Λ * hR

/-- **Eq. (25).** In the homogeneous limit `Λ` is a rescaled pseudo-time: with
`dΛ/dτ = ṁ_Λ/ρ`, the species obey `dY/dτ = ṁ/ρ`. -/
theorem eq25 (ρ YΛ mdot mdotΛ dΛdτ : ℝ) (h : YΛ * mdotΛ = mdot) (hτ : dΛdτ = mdotΛ / ρ) :
    YΛ * dΛdτ = mdot / ρ := by
  rw [hτ, ← h]
  ring

/-! ### Nonpremixed limit: Eqs. (26)–(32) and (34) -/

/-- Alignment of the gradients, `∇Λ = b ∇Z` (Eq. 26). -/
def Aligned (Z Λ : PJet) (b : ℝ) : Prop :=
  Λ.x1 = b * Z.x1 ∧ Λ.x2 = b * Z.x2 ∧ Λ.x3 = b * Z.x3

/-- **Eqs. (27)–(28).** With `∇Λ = b ∇Z`: `χ_ΛΛ = b² χ_ZZ` and `χ_ZΛ = b χ_ZZ`. -/
theorem eq27_28 (f : Flow) (Z Λ : PJet) (b : ℝ) (h : Aligned Z Λ b) :
    f.chi Λ Λ = b ^ 2 * f.chi Z Z ∧ f.chi Z Λ = b * f.chi Z Z := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Flow.chi, PJet.dot, h1, h2, h3]
  constructor <;> ring

/-- **Corrigendum G1 (Nguyen et al. 2010, p. 47).** Along a nonpremixed flamelet the
progress-variable gradient is aligned with `∇Z` (Mueller 2020, Section 2.2.2), so
`χ_ΛΛ = b² χ_ZZ`: with `χ_ZZ ≠ 0` it vanishes only if `b = 0`, i.e. only if the progress
variable does not vary across the flamelet. Setting `χ_ΛΛ = 0` is therefore not the
nonpremixed limit for a progress variable that varies with `Z`. -/
theorem aligned_chiΛΛ_zero_iff (χZZ b : ℝ) (hZZ : χZZ ≠ 0) :
    b ^ 2 * χZZ = 0 ↔ b = 0 := by
  constructor
  · intro h
    have hb2 : b ^ 2 = 0 := (mul_eq_zero.mp h).resolve_right hZZ
    have hbb : b * b = 0 := by linear_combination hb2
    exact mul_self_eq_zero.mp hbb
  · intro h
    rw [h]
    ring

/-- Total derivative along the alignment, `da/dZ = ∂a/∂Z + b ∂a/∂Λ` (Eq. 29). -/
def dZ (a : MJet) (b : ℝ) : ℝ := a.Z + b * a.Λ

/-- Second total derivative, `d²a/dZ² = a_ZZ + 2b a_ZΛ + b² a_ΛΛ + (db/dZ) a_Λ` with
`db/dZ = b_Z + b b_Λ`. -/
def dZ2 (a : MJet) (b bZ bΛ : ℝ) : ℝ :=
  a.ZZ + 2 * b * a.ZΛ + b ^ 2 * a.ΛΛ + (bZ + b * bΛ) * a.Λ

/-- `dZ2` is the total derivative of the total derivative: the function
`g = ∂a/∂Z + b ∂a/∂Λ` has partial derivatives `g_Z = a_ZZ + b_Z a_Λ + b a_ZΛ` and
`g_Λ = a_ZΛ + b_Λ a_Λ + b a_ΛΛ`, and `dg/dZ = d²a/dZ²`. -/
theorem dZ2_eq (a : MJet) (b bZ bΛ : ℝ) :
    dZ ⟨dZ a b, a.ZZ + bZ * a.Λ + b * a.ZΛ, a.ZΛ + bΛ * a.Λ + b * a.ΛΛ, 0, 0, 0⟩ b
      = dZ2 a b bZ bΛ := by
  simp only [dZ, dZ2]
  ring

/-- **Eqs. (30) and (32).** In the nonpremixed limit the closed manifold equation becomes
`∂Y/∂Λ ṁ*_Λ = (ρχ_ZZ/2) d²Y/dZ² + ṁ` with `ṁ*_Λ = ṁ_Λ + (ρχ_ZZ/2) db/dZ`. -/
theorem eq30 (m : Mix) (Y : MJet) (b bZ bΛ mdot mdotΛ : ℝ)
    (hΛΛ : m.χΛΛ = b ^ 2 * m.χZZ) (hZΛ : m.χZΛ = b * m.χZZ)
    (h : Y.Λ * mdotΛ = m.L Y + mdot) :
    Y.Λ * (mdotΛ + m.ρ * m.χZZ / 2 * (bZ + b * bΛ))
      = m.ρ * m.χZZ / 2 * dZ2 Y b bZ bΛ + mdot := by
  simp only [Mix.L, hΛΛ, hZΛ] at h
  simp only [dZ2]
  linear_combination h

/-- Under the alignment, `ℬ[a, c] = (ρχ_ZZ/2) (da/dZ)(dc/dZ)`. -/
theorem bilin_aligned (m : Mix) (a c : MJet) (b : ℝ)
    (hΛΛ : m.χΛΛ = b ^ 2 * m.χZZ) (hZΛ : m.χZΛ = b * m.χZZ) :
    m.B a c = m.ρ * m.χZZ / 2 * (dZ a b * dZ c b) := by
  simp only [Mix.B, dZ, hΛΛ, hZΛ]
  ring

/-- **Eq. (31).** The closed temperature equation (14) in the nonpremixed limit. -/
theorem eq31 {ι : Type*} (s : Finset ι) (m : Mix) (T CP : MJet) (Y : ι → MJet)
    (b bZ bΛ cp hm mdotΛ : ℝ) (cpk : ι → ℝ)
    (hΛΛ : m.χΛΛ = b ^ 2 * m.χZZ) (hZΛ : m.χZΛ = b * m.χZZ)
    (h : T.Λ * mdotΛ = m.L T - hm / cp + 1 / cp * m.B T CP
        + (∑ k ∈ s, cpk k / cp * m.B (Y k) T)) :
    T.Λ * (mdotΛ + m.ρ * m.χZZ / 2 * (bZ + b * bΛ))
      = m.ρ * m.χZZ / 2 * dZ2 T b bZ bΛ - hm / cp
        + 1 / cp * (m.ρ * m.χZZ / 2 * (dZ T b * dZ CP b))
        + (∑ k ∈ s, cpk k / cp * (m.ρ * m.χZZ / 2 * (dZ (Y k) b * dZ T b))) := by
  have hs : (∑ k ∈ s, cpk k / cp * m.B (Y k) T)
      = ∑ k ∈ s, cpk k / cp * (m.ρ * m.χZZ / 2 * (dZ (Y k) b * dZ T b)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [bilin_aligned m (Y k) T b hΛΛ hZΛ]
  have hB := bilin_aligned m T CP b hΛΛ hZΛ
  have hL : m.L T = m.ρ * m.χZZ / 2 * dZ2 T b bZ bΛ
      - m.ρ * m.χZZ / 2 * (bZ + b * bΛ) * T.Λ := by
    simp only [Mix.L, dZ2, hΛΛ, hZΛ]
    ring
  linear_combination h + hL + 1 / cp * hB + hs

/-- **Eq. (34).** On the steady branch (`ṁ*_Λ = 0`) the steady flamelet equation holds:
`0 = (ρχ_ZZ/2) d²Y/dZ² + ṁ`. -/
theorem eq34 (m : Mix) (Y : MJet) (b bZ bΛ mdot mdotΛ : ℝ)
    (hΛΛ : m.χΛΛ = b ^ 2 * m.χZZ) (hZΛ : m.χZΛ = b * m.χZZ)
    (h : Y.Λ * mdotΛ = m.L Y + mdot)
    (hstar : mdotΛ + m.ρ * m.χZZ / 2 * (bZ + b * bΛ) = 0) :
    0 = m.ρ * m.χZZ / 2 * dZ2 Y b bZ bΛ + mdot := by
  have h' := eq30 m Y b bZ bΛ mdot mdotΛ hΛΛ hZΛ h
  rw [hstar, mul_zero] at h'
  exact h'

end Mueller2020

end PDRM
