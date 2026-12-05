module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19824.WindSwitchFronts

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Doubled-Domain Boundary Value Problem and Phase Condition

Formalization of Section 7 (`\label{spatialy dependent bv problem}`, eqs. (25)–(26)) of
Chandrasekhar, Jones, Barker, and Linn (`arXiv:2410.19824v1`): folding the wind-switch traveling
wave problem onto `(0, ∞)` as a doubled-domain two-point boundary value problem (`IsDoubledBVPSol`),
the phase condition `phase(γ) = γ u₂`, strict monotonicity of `γ(c)`, and the endpoint limits of
`u_c(0)`, `γ(c)`, and `u_c'(0)` as `c → (ĉ + β)⁺` and `c → (ĉ + α)⁻`.

## Main declarations

* Doubled-domain BVP (Section 7, eq. (26)): `Papers.arxiv_2410_19824.IsDoubledBVPSol`,
  `isDoubledBVPSol_def`, `isDoubledBVPSol_iff`, `isWindSwitchFront_iff_exists_doubledBVP`.
* Phase condition & endpoint limits (Section 7, eq. (25)): `phaseCondition`, `phaseCondition_def`,
  `phaseCondition_apply`, `isWindSwitchFront_phase_mem_Ioo`,
  `windSwitchFront_phase_strictMono_of_gt`, `tendsto_windSwitchFront_zero_at_endpoints`,
  `tendsto_windSwitchFront_phase_at_endpoints`, `tendsto_windSwitchFront_deriv_zero_at_endpoints`.

## Source correspondence

* Section 7, eq. (25): `phaseCondition*`,
  `isWindSwitchFront_phase_mem_Ioo`, `windSwitchFront_phase_strictMono_of_gt`,
  `tendsto_windSwitchFront_zero_at_endpoints`, `tendsto_windSwitchFront_phase_at_endpoints`,
  `tendsto_windSwitchFront_deriv_zero_at_endpoints`.
* Section 7, eq. (26): `IsDoubledBVPSol*`, `isWindSwitchFront_iff_exists_doubledBVP`.

## Formalization Notes

* Eq. (26) (`\label{6}`, `main.tex:504, 506`) prints `s₀' = -(c - w(z)) u₀ - f(u₀)` and
  `s₁' = (c - w(z)) u₁ + f(u₁)` with `u₀, u₁` in place of the velocity components `s₀, s₁`; the
  true folded first-order system has `-(c - β) s₀ - f(u₀)` and `(c - α) s₁ + f(u₁)`.
* Section 7 (`main.tex:498`) states that fixing `u(0) = phase(γ)` places the fireline (`u'` maximum)
  at `z = 0`; when the wind switch is fixed at `z = 0`, `u(0) = phase(γ)` specifies the wind-switch
  temperature, which coincides with the fireline only when `zF = 0` (`d = 0`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Doubled-Domain Two-Point Boundary Value Problem (Section 7, eq. (26)) -/

section DoubledBVP

/-- Doubled-domain two-point boundary value problem solution `(u₀, s₀, u₁, s₁, c)` on `(0, ∞)`
obtained by folding `z > 0` (`u₀(z) = u(z)`, `s₀(z) = u'(z)`) and `z < 0` (`u₁(z) = u(-z)`,
`s₁(z) = u'(-z)`), with repaired velocity-damping terms `-(c - β) s₀` and `(c - α) s₁`, matching
conditions `u₀(0) = u₁(0)`, `s₀(0) = s₁(0)`, `c' = 0`, and asymptotic boundary conditions at `+∞`
(eq. (26)). -/
def IsDoubledBVPSol (f : ℝ → ℝ) (u₂ α β : ℝ) (u₀ s₀ u₁ s₁ c : ℝ → ℝ) : Prop :=
  ContinuousOn u₀ (Ici 0) ∧ ContinuousOn s₀ (Ici 0) ∧
    ContinuousOn u₁ (Ici 0) ∧ ContinuousOn s₁ (Ici 0) ∧
    (∀ z ∈ Ioi (0 : ℝ),
      HasDerivAt u₀ (s₀ z) z ∧
      HasDerivAt s₀ (-(c z - β) * s₀ z - f (u₀ z)) z ∧
      HasDerivAt u₁ (-s₁ z) z ∧
      HasDerivAt s₁ ((c z - α) * s₁ z + f (u₁ z)) z ∧
      HasDerivAt c 0 z) ∧
    u₀ 0 = u₁ 0 ∧ s₀ 0 = s₁ 0 ∧
    (∀ z ∈ Ici (0 : ℝ), u₀ z ∈ Ioo 0 u₂ ∧ 0 < s₀ z ∧ u₁ z ∈ Ioo 0 u₂ ∧ 0 < s₁ z) ∧
    Tendsto u₁ atTop (𝓝 0) ∧ Tendsto s₁ atTop (𝓝 0) ∧
    Tendsto u₀ atTop (𝓝 u₂) ∧ Tendsto s₀ atTop (𝓝 0)

theorem isDoubledBVPSol_def (f : ℝ → ℝ) (u₂ α β : ℝ) (u₀ s₀ u₁ s₁ c : ℝ → ℝ) :
    IsDoubledBVPSol f u₂ α β u₀ s₀ u₁ s₁ c =
      (ContinuousOn u₀ (Ici 0) ∧ ContinuousOn s₀ (Ici 0) ∧
        ContinuousOn u₁ (Ici 0) ∧ ContinuousOn s₁ (Ici 0) ∧
        (∀ z ∈ Ioi (0 : ℝ),
          HasDerivAt u₀ (s₀ z) z ∧
          HasDerivAt s₀ (-(c z - β) * s₀ z - f (u₀ z)) z ∧
          HasDerivAt u₁ (-s₁ z) z ∧
          HasDerivAt s₁ ((c z - α) * s₁ z + f (u₁ z)) z ∧
          HasDerivAt c 0 z) ∧
        u₀ 0 = u₁ 0 ∧ s₀ 0 = s₁ 0 ∧
        (∀ z ∈ Ici (0 : ℝ), u₀ z ∈ Ioo 0 u₂ ∧ 0 < s₀ z ∧ u₁ z ∈ Ioo 0 u₂ ∧ 0 < s₁ z) ∧
        Tendsto u₁ atTop (𝓝 0) ∧ Tendsto s₁ atTop (𝓝 0) ∧
        Tendsto u₀ atTop (𝓝 u₂) ∧ Tendsto s₀ atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isDoubledBVPSol_iff {f : ℝ → ℝ} {u₂ α β : ℝ} {u₀ s₀ u₁ s₁ c : ℝ → ℝ} :
    IsDoubledBVPSol f u₂ α β u₀ s₀ u₁ s₁ c ↔
      ContinuousOn u₀ (Ici 0) ∧ ContinuousOn s₀ (Ici 0) ∧
        ContinuousOn u₁ (Ici 0) ∧ ContinuousOn s₁ (Ici 0) ∧
        (∀ z ∈ Ioi (0 : ℝ),
          HasDerivAt u₀ (s₀ z) z ∧
          HasDerivAt s₀ (-(c z - β) * s₀ z - f (u₀ z)) z ∧
          HasDerivAt u₁ (-s₁ z) z ∧
          HasDerivAt s₁ ((c z - α) * s₁ z + f (u₁ z)) z ∧
          HasDerivAt c 0 z) ∧
        u₀ 0 = u₁ 0 ∧ s₀ 0 = s₁ 0 ∧
        (∀ z ∈ Ici (0 : ℝ), u₀ z ∈ Ioo 0 u₂ ∧ 0 < s₀ z ∧ u₁ z ∈ Ioo 0 u₂ ∧ 0 < s₁ z) ∧
        Tendsto u₁ atTop (𝓝 0) ∧ Tendsto s₁ atTop (𝓝 0) ∧
        Tendsto u₀ atTop (𝓝 u₂) ∧ Tendsto s₀ atTop (𝓝 0) := Iff.rfl

private lemma hasDerivWithinAt_Ici_of_continuousOn {φ φ' : ℝ → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) (hφ' : ContinuousOn φ' (Ici 0))
    (hd : ∀ z > (0 : ℝ), HasDerivAt φ (φ' z) z) :
    HasDerivWithinAt φ (φ' 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    ((hφ' 0 self_mem_Ici).mono (Ioi_subset_Ici_self)) ε hε
  refine nhdsWithin_mono 0 (s := Ici 0 \ {0}) (t := Ioi 0)
    (fun _ hz ↦ lt_of_le_of_ne hz.1 (Ne.symm hz.2)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.1
    (hφ.mono fun x hx ↦ hx.1) fun x hx ↦ (hd x hx.1).differentiableAt.differentiableWithinAt
  rw [slope_def_field, ← hsl, (hd ξ hξ.1).deriv]
  refine hδ_lim hξ.1 ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; linarith [hz.2, hξ.2]

/-- **Equivalence with the doubled-domain two-point BVP (Section 7, eq. (26))**: `(c, u)` is a
wind-switch traveling front iff folding `u` across `z = 0` yields a solution `(u₀, s₀, u₁, s₁)`
of `IsDoubledBVPSol`. -/
theorem isWindSwitchFront_iff_exists_doubledBVP {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ} :
    IsWindSwitchFront f u₂ α β c u ↔
      ∃ u₀ s₀ u₁ s₁ : ℝ → ℝ,
        IsDoubledBVPSol f u₂ α β u₀ s₀ u₁ s₁ (fun _ ↦ c) ∧
        ∀ z : ℝ, u z = if z ≤ 0 then u₁ (-z) else u₀ z := by
  constructor
  · intro hu
    obtain ⟨hdiff, hcd, hL, hR, hmem, hdpos, hbot, htop, hdbot, hdtop⟩ :=
      isWindSwitchFront_iff.mp hu
    refine ⟨u, deriv u, fun z ↦ u (-z), fun z ↦ deriv u (-z),
      ⟨hdiff.continuous.continuousOn, hcd.continuousOn,
        (hdiff.continuous.comp continuous_neg).continuousOn,
        (hcd.comp continuous_neg).continuousOn,
        fun z hz ↦ ⟨(hR z hz).1, (hR z hz).2,
          ((hL (-z) (neg_lt_zero.mpr hz)).1.comp z (hasDerivAt_id z).neg).congr_deriv (by ring),
          ((hL (-z) (neg_lt_zero.mpr hz)).2.comp z (hasDerivAt_id z).neg).congr_deriv (by ring),
          hasDerivAt_const z c⟩,
        by simp, by simp,
        fun z _ ↦ ⟨hmem z, hdpos z, hmem (-z), hdpos (-z)⟩,
        hbot.comp tendsto_neg_atTop_atBot, hdbot.comp tendsto_neg_atTop_atBot,
        htop, hdtop⟩,
      fun z ↦ by by_cases hz : z ≤ 0 <;> simp [hz]⟩
  · rintro ⟨u₀, s₀, u₁, s₁, hbvp, hu_eq⟩
    obtain ⟨hcu₀, hcs₀, hcu₁, hcs₁, hode, hm_u, hm_s, hpos, hu₁_top, hs₁_top, hu₀_top, hs₀_top⟩ :=
      isDoubledBVPSol_iff.mp hbvp
    let S : ℝ → ℝ := fun z ↦ if z ≤ 0 then s₁ (-z) else s₀ z
    have hu_Iic : ∀ z ≤ (0 : ℝ), u z = u₁ (-z) := fun z hz ↦ by
      rw [hu_eq, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    have hu_Ici : ∀ z ≥ (0 : ℝ), u z = u₀ z := fun z hz ↦ by
      rw [hu_eq]; by_cases h0 : z ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, le_antisymm h0 hz, neg_zero, hm_u]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
    have hhd : ∀ z : ℝ, HasDerivAt u (S z) z := fun z ↦ by
      rcases lt_trichotomy z 0 with hneg | rfl | hpos_z
      · have h1 : HasDerivAt (fun t ↦ u₁ (-t)) (s₁ (-z)) z :=
          ((hode (-z) (neg_pos.mpr hneg)).2.2.1.comp z (hasDerivAt_id z).neg).congr_deriv (by ring)
        simpa [S, hneg.le] using h1.congr_of_eventuallyEq
          (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦ hu_Iic t ht.le)
      · simp only [S, le_rfl, ↓reduceIte, neg_zero]
        have h1R := hasDerivWithinAt_Ici_of_continuousOn hcu₁ hcs₁.neg
          (fun r hr ↦ (hode r hr).2.2.1)
        have hneg0 : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Iic 0) 0 :=
          ((hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt).congr_deriv (by simp)
        have h1L : HasDerivWithinAt (fun t ↦ u₁ (-t)) (s₁ 0) (Iic 0) 0 := by
          have h1R' : HasDerivWithinAt u₁ (-s₁ 0) (Ici 0) (0 : ℝ) := by simpa using h1R
          have hc : HasDerivWithinAt (fun t : ℝ ↦ u₁ (-t)) (-s₁ 0 * -1) (Iic 0) 0 :=
            HasDerivWithinAt.comp_of_eq (0 : ℝ) h1R' hneg0
              (fun (x : ℝ) hx ↦ Set.mem_Ici.mpr (by linarith [show x ≤ (0 : ℝ) from hx]))
              neg_zero.symm
          exact hc.congr_deriv (by ring)
        have hL := h1L.congr (fun x hx ↦ hu_Iic x hx) (hu_Iic 0 le_rfl)
        have hR : HasDerivWithinAt u (s₁ 0) (Ici 0) 0 := hm_s ▸
          (hasDerivWithinAt_Ici_of_continuousOn hcu₀ hcs₀ (fun r hr ↦ (hode r hr).1)).congr
            (fun x hx ↦ hu_Ici x hx) (hu_Ici 0 le_rfl)
        simpa [Iic_union_Ici] using hL.union hR
      · simpa [S, not_le.mpr hpos_z] using (hode z hpos_z).1.congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds hpos_z) fun t ht ↦ hu_Ici t ht.le)
    have hdu : deriv u = S := funext fun z ↦ (hhd z).deriv
    have hS_eq : S = fun z ↦ if z ≤ 0 then s₁ (max (-z) 0) else s₀ (max z 0) := funext fun z ↦ by
      by_cases hz : z ≤ 0
      · simp [S, hz]
      · simp [S, hz, max_eq_left (not_le.mp hz).le]
    have hS_cont : Continuous S := by
      rw [hS_eq]
      exact Continuous.if_le
        (hcs₁.comp_continuous (continuous_neg.max continuous_const) fun z ↦ le_max_right _ _)
        (hcs₀.comp_continuous (continuous_id.max continuous_const) fun z ↦ le_max_right _ _)
        continuous_id continuous_const fun z hz ↦ by simp [hz, hm_s]
    refine ⟨fun z ↦ (hhd z).differentiableAt, hdu ▸ hS_cont,
      fun z hz ↦ ⟨by rw [hdu]; exact hhd z, ?_⟩, fun z hz ↦ ⟨by rw [hdu]; exact hhd z, ?_⟩,
      fun z ↦ ?_, fun z ↦ ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hdu]
      have h1 : HasDerivAt (fun t ↦ s₁ (-t)) (-(c - α) * s₁ (-z) - f (u₁ (-z))) z :=
        ((hode (-z) (neg_pos.mpr hz)).2.2.2.1.comp z (hasDerivAt_id z).neg).congr_deriv (by ring)
      simpa [S, hz.le, hu_Iic z hz.le] using h1.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hz) fun t ht ↦ by simp [ht.le])
    · rw [hdu]
      simpa [S, not_le.mpr hz, hu_Ici z hz.le] using (hode z hz).2.1.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦ by simp [not_le.mpr ht])
    · by_cases hz : z ≤ 0
      · rw [hu_Iic z hz]; exact (hpos (-z) (neg_nonneg.mpr hz)).2.2.1
      · rw [hu_Ici z (not_le.mp hz).le]; exact (hpos z (not_le.mp hz).le).1
    · rw [hdu]; dsimp [S]; by_cases hz : z ≤ 0
      · simp only [hz, ↓reduceIte]; exact (hpos (-z) (neg_nonneg.mpr hz)).2.2.2
      · simp only [hz, ↓reduceIte]; exact (hpos z (not_le.mp hz).le).2.1
    · exact (hu₁_top.comp tendsto_neg_atBot_atTop).congr'
        ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ (hu_Iic z hz).symm)
    · exact hu₀_top.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun z hz ↦ (hu_Ici z hz).symm)
    · rw [hdu]
      exact (hs₁_top.comp tendsto_neg_atBot_atTop).congr'
        ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ by simp [S, hz])
    · rw [hdu]
      exact hs₀_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ by
        simp [S, not_le.mpr hz])

end DoubledBVP

/-! ### 2. Phase Condition and Endpoint Limits of the Switch Temperature (Section 7, eq. (25)) -/

section PhaseConditionAndEndpoints

/-- Phase condition value `phase(γ) = γ u₂ + (1 - γ) 0 = γ u₂` fixing the temperature at the
wind-switch boundary `z = 0` for `γ ∈ (0, 1)` (eq. (25)). -/
def phaseCondition (u₂ γ : ℝ) : ℝ := γ * u₂

theorem phaseCondition_def (u₂ γ : ℝ) : phaseCondition u₂ γ = γ * u₂ := rfl

@[simp, grind =]
theorem phaseCondition_apply (u₂ γ : ℝ) : phaseCondition u₂ γ = γ * u₂ := rfl

/-- For any wind-switch front connecting `0` to `u₂ > 0`, the normalized switch phase
`γ = u(0) / u₂` lies in `(0, 1)`. -/
theorem isWindSwitchFront_phase_mem_Ioo {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hu₂ : 0 < u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    u 0 / u₂ ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (hu.2.2.2.2.1 0).1 hu₂, (div_lt_one hu₂).mpr (hu.2.2.2.2.1 0).2⟩

/-- **Strict monotonicity of Type 1 switch phase `γ(c) = u_c(0) / u₂` in wave speed `c`**
(`β < α`, Section 7, eq. (25)). -/
theorem windSwitchFront_phase_strictMono_of_gt {f : ℝ → ℝ} {u₁ u₂ α β c₁ c₂ : ℝ} {u v : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α) (hc : c₁ < c₂)
    (hu : IsWindSwitchFront f u₂ α β c₁ u) (hv : IsWindSwitchFront f u₂ α β c₂ v) :
    u 0 / u₂ < v 0 / u₂ :=
  (div_lt_div_iff_of_pos_right (hf.1.trans hf.2.1)).mpr
    (windSwitchFront_zero_strictMono_of_gt hf hαβ hc hu hv)

private lemma deriv_eq_mul_left_of_eqOn {u₂ : ℝ} {u vL : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hvL : Differentiable ℝ vL)
    (heq : ∀ z ≤ (0 : ℝ), u z = u₂ * vL z) {z : ℝ} (hz : z ≤ 0) :
    deriv u z = u₂ * deriv vL z :=
  (((hu z).hasDerivAt.hasDerivWithinAt (s := Iic z)).derivWithin
    (uniqueDiffWithinAt_Iic z)).symm.trans
    ((((hvL z).hasDerivAt.const_mul u₂).hasDerivWithinAt.congr
      (fun x (hx : x ∈ Iic z) ↦ heq x (hx.trans hz)) (heq z hz)).derivWithin
      (uniqueDiffWithinAt_Iic z))

private lemma deriv_eq_mul_right_of_eqOn {u₂ : ℝ} {u wR : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hwR : Differentiable ℝ wR)
    (heq : ∀ z ≥ (0 : ℝ), u z = u₂ * ODE.reflectWave wR z) {z : ℝ} (hz : 0 ≤ z) :
    deriv u z = u₂ * deriv wR (-z) := by
  have h1 := (((hu z).hasDerivAt.hasDerivWithinAt (s := Ici z)).derivWithin
    (uniqueDiffWithinAt_Ici z)).symm
  have h2 :=
    ((ODE.hasDerivAt_reflectWave (hwR (-z)).hasDerivAt).const_mul u₂).hasDerivWithinAt.congr
      (fun x (hx : x ∈ Ici z) ↦ heq x (hz.trans hx)) (heq z hz)
  exact h1.trans (h2.derivWithin (uniqueDiffWithinAt_Ici z))

private lemma phaseVelocityProfile_zero_local {g : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (_hu : ODE.IsUnstableSaddleBranch g c u) : ODE.phaseVelocityProfile u 0 = 0 := by
  rw [ODE.phaseVelocityProfile_def]; exact dite_eq_right fun ⟨s, hs, hsu⟩ ↦ (hs s le_rfl).1.ne' hsu

private lemma continuousOn_phaseVelocity_Icc_sub {g : ℝ → ℝ} {c b : ℝ} {vL : ℝ → ℝ}
    (hvL : ODE.IsUnstableSaddleBranch g c vL)
    (hvL_im : Ioc (0 : ℝ) b ⊆ vL '' ODE.saddleRisingDomain vL) :
    ContinuousOn (ODE.phaseVelocityProfile vL) (Icc 0 b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (ODE.tendsto_phaseVelocityProfile_zero hvL) ε hε
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hpos'
    · simpa [phaseVelocityProfile_zero_local hvL] using hε
    · rw [phaseVelocityProfile_zero_local hvL]; exact hδ_lim hpos' hdist
  · exact (ODE.hasDerivAt_phaseVelocityProfile hvL.sol
      (hvL_im ⟨hpos, hx.2⟩)).continuousAt.continuousWithinAt

private lemma hasDerivWithinAt_Iic_of_limit_local {φ φ' : ℝ → ℝ} {L : ℝ}
    (hcont : Continuous φ) (hd : ∀ z < (0 : ℝ), HasDerivAt φ (φ' z) z)
    (hlim : Tendsto φ' (𝓝[Iio 0] 0) (𝓝 L)) : HasDerivWithinAt φ L (Iic 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine nhdsWithin_mono 0 (s := Iic 0 \ {0}) (t := Iio 0) (fun _ hz ↦ lt_of_le_of_ne hz.1 hz.2) ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with z hz
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.2 hcont.continuousOn
    fun x hx ↦ (hd x hx.2).differentiableAt.differentiableWithinAt
  rw [slope_def_field, show (φ z - φ 0) / (z - 0) = (φ 0 - φ z) / (0 - z) by ring, ← hsl,
    (hd ξ hξ.2).deriv]
  refine hδ_lim hξ.2 ?_
  rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]; linarith [hz.1, hξ.1]

private lemma extend_left_branch_local {g : ℝ → ℝ} {K : ℝ≥0}
    (hg_cont : Continuous g) (hLip : LipschitzWith K g) (c₁ : ℝ) {v : ℝ → ℝ}
    (hv_diff : Differentiable ℝ v) (hv_c1 : Continuous (deriv v))
    (hv_sol : ODE.IsDampedSecondOrderSolutionOn g c₁ v (Iio 0))
    (hv_pos : ∀ z ≤ (0 : ℝ), 0 < v z ∧ 0 < deriv v z)
    (hv_bot : Tendsto v atBot (𝓝 0)) (hdv_bot : Tendsto (deriv v) atBot (𝓝 0)) :
    let vL : ℝ → ℝ := fun z ↦ (ODE.dampedGlobalFlow g hLip c₁ (v 0, deriv v 0) z).1
    ODE.IsUnstableSaddleBranch g c₁ vL ∧ (∀ z ≤ (0 : ℝ), vL z = v z) ∧
      v 0 ∈ vL '' ODE.saddleRisingDomain vL ∧ ODE.phaseVelocityProfile vL (v 0) = deriv v 0 := by
  intro vL; let γ := ODE.dampedGlobalFlow g hLip c₁ (v 0, deriv v 0)
  have hvL_sol := ODE.isDampedSecondOrderSolution_dampedGlobalFlow_fst g hLip c₁ (v 0, deriv v 0)
  have hdvL := ODE.deriv_dampedGlobalFlow_fst g hLip c₁ (v 0, deriv v 0)
  have hvL0 : vL 0 = v 0 := by simp [vL]
  let y : ℝ → ℝ × ℝ := fun z ↦ (v z, deriv v z)
  have hdv_Iic : HasDerivWithinAt (deriv v) (-c₁ * deriv v 0 - g (v 0)) (Iic 0) 0 :=
    hasDerivWithinAt_Iic_of_limit_local hv_c1 (fun z hz ↦ (hv_sol z hz).2)
      (((tendsto_const_nhds (x := -c₁)).mul
        (hv_c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
        ((hg_cont.comp hv_diff.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hy_ic : ∀ z ∈ Iic (0 : ℝ),
      HasDerivWithinAt y (ODE.dampedPlanarField g c₁ (y z)) (Iic 0) z := fun z hz ↦
    (eq_or_lt_of_le hz).elim (fun h ↦ h ▸ (hv_diff 0).hasDerivAt.hasDerivWithinAt.prodMk hdv_Iic)
      (fun hlt ↦ (hv_sol z hlt).1.hasDerivWithinAt.prodMk (hv_sol z hlt).2.hasDerivWithinAt)
  have hy_eq : ∀ z ≤ (0 : ℝ), y z = γ z := fun z hz ↦ by
    have hgr := (TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) (ε := 0)
      (right_mem_Icc.mpr hz)
      (fun s hs ↦ ((hy_ic s hs.2).mono (fun _ (hx : _ ∈ Icc z 0) ↦ hx.2)).fun_sub
        (ODE.hasDerivAt_dampedGlobalFlow g hLip c₁ (v 0, deriv v 0) s).hasDerivWithinAt)
      (by simp [y])
      (fun s _ ↦ show ‖ODE.dampedPlanarField g c₁ (y s) - ODE.dampedPlanarField g c₁ (γ s)‖ ≤
          ((max 1 (‖c₁‖₊ + K) : ℝ≥0) : ℝ) * ‖y s - γ s‖ + 0 by
        rw [add_zero]
        simpa [dist_eq_norm] using (ODE.lipschitzWith_dampedPlanarField hLip c₁).dist_le_mul _ _)
      z (left_mem_Icc.mpr hz)).trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity) le_rfl)
    simp only [zero_mul] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hvL_eq : ∀ z ≤ (0 : ℝ), vL z = v z := fun z hz ↦ (congrArg Prod.fst (hy_eq z hz)).symm
  have h0_dom : (0 : ℝ) ∈ ODE.saddleRisingDomain vL := fun t ht ↦ by
    rw [hvL_eq t ht, hdvL t, ← (congrArg Prod.snd (hy_eq t ht))]; exact hv_pos t ht
  refine ⟨⟨hvL_sol,
      hv_bot.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ (hvL_eq z hz).symm),
      hdv_bot.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ by
        rw [hdvL z, ← (congrArg Prod.snd (hy_eq z hz))]),
      0, fun z hz ↦ h0_dom z hz⟩, hvL_eq, ⟨0, h0_dom, hvL0⟩, ?_⟩
  rw [← hvL0, ODE.phaseVelocityProfile_eq_deriv hvL_sol.differentiable h0_dom]; simp [hdvL]

private lemma saddleBranches_of_front {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    let gExt := ODE.compactBistableExt (rescaledReaction f u₂)
    ∃ vL wR : ℝ → ℝ, ODE.IsUnstableSaddleBranch gExt (c - α) vL ∧
      ODE.IsUnstableSaddleBranch (ODE.reflectBistable gExt) (-(c - β)) wR ∧
      (∀ z ≤ (0 : ℝ), u z = u₂ * vL z) ∧ (∀ z ≥ (0 : ℝ), u z = u₂ * ODE.reflectWave wR z) ∧
      u 0 / u₂ ∈ vL '' ODE.saddleRisingDomain vL ∧
      1 - u 0 / u₂ ∈ wR '' ODE.saddleRisingDomain wR ∧
      ODE.phaseVelocityProfile vL (u 0 / u₂) = deriv u 0 / u₂ ∧
      ODE.phaseVelocityProfile vL (u 0 / u₂) = ODE.phaseVelocityProfile wR (1 - u 0 / u₂) := by
  intro gExt; have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  have hg_cb := isCompactIntervalBistable_rescaledReaction hf
  have hgExt := ODE.isAlleeBistableNonlinearity_compactBistableExt hg_cb
  obtain ⟨K, hLip⟩ := ODE.exists_lipschitzWith_compactBistableExt hg_cb.contDiffOn
  obtain ⟨hdiff, hcd, hL, hR, hmem, hdpos, hbot, htop, hdbot, hdtop⟩ := isWindSwitchFront_iff.mp hu
  let v : ℝ → ℝ := fun z ↦ u z / u₂
  have hv_diff : Differentiable ℝ v := fun z ↦ (hdiff z).div_const u₂
  have hdv : deriv v = fun z ↦ deriv u z / u₂ := funext fun z ↦ by dsimp [v]; rw [deriv_div_const]
  have hv_c1 : Continuous (deriv v) := by rw [hdv]; exact hcd.div_const u₂
  have hv_mem : ∀ z : ℝ, v z ∈ Ioo (0 : ℝ) 1 := fun z ↦
    ⟨div_pos (hmem z).1 hu₂, (div_lt_one hu₂).mpr (hmem z).2⟩
  have hv_dpos : ∀ z : ℝ, 0 < deriv v z := fun z ↦ by rw [hdv]; exact div_pos (hdpos z) hu₂
  have hv_sol : ∀ {d : ℝ} {S : Set ℝ}, ODE.IsDampedSecondOrderSolutionOn f d u S →
      ODE.IsDampedSecondOrderSolutionOn gExt d v S := fun hS z hz ↦ by
    obtain ⟨h1, h2⟩ := hS z hz; refine ⟨by rw [hdv]; exact h1.div_const u₂, ?_⟩
    rw [hdv]; refine (h2.div_const u₂).congr_deriv ?_
    have hge := ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
      ⟨(hv_mem z).1.le, (hv_mem z).2.le⟩
    dsimp [gExt] at hge ⊢; rw [hge]; dsimp [v]; rw [mul_div_cancel₀ _ hu₂.ne']; ring
  obtain ⟨hvL_br, hvL_eq, hvL_mem, hvL_val⟩ := extend_left_branch_local
    hgExt.2.2.1.continuous hLip (c - α) hv_diff hv_c1 (hv_sol hL)
    (fun z _ ↦ ⟨(hv_mem z).1, hv_dpos z⟩) (by simpa [v] using hbot.div_const u₂)
    (by rw [hdv]; simpa using hdbot.div_const u₂)
  let w : ℝ → ℝ := ODE.reflectWave v
  have hw_diff : Differentiable ℝ w := fun z ↦
    ((hv_diff (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).const_sub 1 |>.differentiableAt
  have hdw : deriv w = fun z ↦ deriv v (-z) := funext fun z ↦ ODE.deriv_reflectWave (hv_diff (-z))
  have hw_solL :
      ODE.IsDampedSecondOrderSolutionOn (ODE.reflectBistable gExt) (-(c - β)) w (Iio 0) :=
    fun z hz ↦ by
      obtain ⟨h1, h2⟩ := hv_sol hR (-z) (neg_pos.mpr hz)
      rw [hdw]; refine ⟨ODE.hasDerivAt_reflectWave h1, ?_⟩
      refine (h2.comp z (hasDerivAt_id z).neg).congr_deriv ?_
      simp only [ODE.reflectBistable_apply, ODE.reflectWave_apply, w, sub_sub_cancel]; ring
  obtain ⟨hwR_br, hwR_eq, hwR_mem, hwR_val⟩ := extend_left_branch_local
    (ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr hgExt).2.2.1.continuous
    (ODE.lipschitzWith_reflectBistable_iff.mpr hLip) (-(c - β)) hw_diff
    (by rw [hdw]; exact hv_c1.comp continuous_neg) hw_solL
    (fun z _ ↦ ⟨sub_pos.mpr (hv_mem (-z)).2, by rw [hdw]; exact hv_dpos (-z)⟩)
    (by simpa [w, ODE.reflectWave_def, div_self hu₂.ne'] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (htop.div_const u₂ |>.comp tendsto_neg_atBot_atTop))
    (by rw [hdw, hdv]; simpa [Function.comp_def] using
      (hdtop.div_const u₂).comp tendsto_neg_atBot_atTop)
  have hw0 : w 0 = 1 - u 0 / u₂ := by simp [w, v, ODE.reflectWave_apply]
  refine ⟨_, _, hvL_br, hwR_br,
    fun z hz ↦ by have h := hvL_eq z hz; dsimp only at h; rw [h]; dsimp [v]; field_simp [hu₂.ne'],
    fun z hz ↦ by
      have h := hwR_eq (-z) (neg_nonpos.mpr hz); dsimp only at h
      have hwz : w (-z) = 1 - u z / u₂ := by simp [w, v, ODE.reflectWave_apply]
      rw [ODE.reflectWave_apply, h, hwz, sub_sub_cancel, mul_div_cancel₀ _ hu₂.ne'],
    hvL_mem, by rwa [← hw0], by simpa [v, hdv] using hvL_val, ?_⟩
  rw [hvL_val, ← hw0, hwR_val, hdw, hdv]; simp

private lemma Ioc_one_subset_image_of_damping_lt_local {g : ℝ → ℝ} {η d cHat : ℝ} {K : ℝ≥0}
    {U u : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hU : ODE.IsBistableTravelingWave g cHat U) (hd : d < cHat)
    (hu : ODE.IsUnstableSaddleBranch g d u) :
    Ioc (0 : ℝ) 1 ⊆ u '' ODE.saddleRisingDomain u := by
  obtain ⟨hη0, hη1, hcd, hg0, _, hg1, _, _, _, _, hd0, _, _⟩ :=
    ODE.isAlleeBistableNonlinearity_iff.mp hg
  have hcb := ODE.isCompactIntervalBistable_of_isAlleeBistableNonlinearity hg
  have hU_im := hU.image_saddleRisingDomain_eq_Ioo
  have h1_mem : (1 : ℝ) ∈ u '' ODE.saddleRisingDomain u := by
    by_contra h1_not
    have hlt_one : ∀ x ∈ u '' ODE.saddleRisingDomain u, x < 1 := by
      rintro x ⟨s, hs, rfl⟩; by_contra hge
      obtain ⟨sL, hsL_le, hsL_lt⟩ :=
        ((eventually_le_atBot s).and
          (hu.tendsto_atBot.eventually (Iio_mem_nhds zero_lt_one))).exists
      obtain ⟨t, ht, htu⟩ := intermediate_value_Icc hsL_le hu.sol.continuous.continuousOn
        ⟨hsL_lt.le, not_lt.mp hge⟩
      exact h1_not ⟨t, ODE.saddleRisingDomain_lower hs ht.2, htu⟩
    by_cases huniv : ODE.saddleRisingDomain u = univ
    · have hmono : StrictMono u := by
        have := ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable
        rwa [huniv, strictMonoOn_univ] at this
      have hbdd : BddAbove (range u) :=
        ⟨1, by rintro _ ⟨s, rfl⟩; exact (hlt_one _ ⟨s, by rw [huniv]; trivial, rfl⟩).le⟩
      set M := ⨆ s, u s
      have htop : Tendsto u atTop (𝓝 M) := tendsto_atTop_ciSup hmono.monotone hbdd
      have hM_ge : η ≤ M := not_lt.mp fun hlt ↦ by
        have hM_pos : 0 < M :=
          ((by rw [huniv]; trivial : (0 : ℝ) ∈ ODE.saddleRisingDomain u) 0 le_rfl).1.trans_le
            (le_ciSup hbdd 0)
        obtain ⟨s, _, hsu⟩ :=
          ODE.Ioo_subset_image_saddleRisingDomain_of_allee hg hLip hu ⟨hM_pos, hlt⟩
        linarith [hmono (lt_add_one s), le_ciSup hbdd (s + 1)]
      have hM_le : M ≤ 1 := ciSup_le fun s ↦ (hlt_one _ ⟨s, by rw [huniv]; trivial, rfl⟩).le
      choose ξ hξ_mem hξ_d using fun n : ℕ ↦
        exists_deriv_eq_slope u (by linarith : (n : ℝ) < (n : ℝ) + 1)
          hu.sol.continuous.continuousOn hu.sol.differentiable.differentiableOn
      have hξ_top : Tendsto ξ atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
      have hξ_dlim : Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
        simpa using ((htop.comp (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).sub
          (htop.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by
            dsimp [Function.comp_def]; rw [hξ_d n]; ring
      rcases lt_or_eq_of_le hM_le with hM_lt1 | hM_eq1
      · have hM_in : M ∈ Ioo (0 : ℝ) 1 := ⟨hη0.trans_le hM_ge, hM_lt1⟩
        have hp_lim := (ODE.hasDerivAt_phaseVelocityProfile hU.sol
          (hU_im.symm ▸ hM_in)).continuousAt.tendsto.comp (htop.comp hξ_top)
        have hge_ev : ∀ᶠ n in atTop, ODE.phaseVelocityProfile U (u (ξ n)) ≤ deriv u (ξ n) := by
          filter_upwards [(htop.comp hξ_top).eventually (Ioo_mem_nhds hM_in.1 hM_in.2)] with n hn
          have hn_dom : ξ n ∈ ODE.saddleRisingDomain u := by rw [huniv]; trivial
          rw [← ODE.phaseVelocityProfile_eq_deriv hu.sol.differentiable hn_dom]
          exact (ODE.phaseVelocity_lt_of_damping_lt hcd hg0 hd0 hd hu hU.isUnstableSaddleBranch
            ⟨ξ n, hn_dom, rfl⟩ (hU_im.symm ▸ hn) (u (ξ n)) ⟨hn.1, le_rfl⟩).le
        linarith [le_of_tendsto_of_tendsto hp_lim hξ_dlim hge_ev,
          ODE.phaseVelocityProfile_pos hU.sol.differentiable (hU_im.symm ▸ hM_in)]
      · have htop1 : Tendsto u atTop (𝓝 1) := by rwa [hM_eq1] at htop
        have hE_lim : Tendsto (fun n ↦ ODE.dampedMechanicalEnergy g (u (ξ n)) (deriv u (ξ n)))
            atTop (𝓝 (ODE.dampedPotential g 1)) := by
          simpa [ODE.dampedMechanicalEnergy_def, Function.comp_def] using
            ((hξ_dlim.pow 2).div_const 2).add
              ((ODE.continuous_dampedPotential hcd.continuous).continuousAt.tendsto.comp
                (htop1.comp hξ_top))
        have hd_top : Tendsto (deriv u) atTop (𝓝 0) := by
          have hsq : Tendsto (fun s ↦ (deriv u s) ^ 2 / 2) atTop (𝓝 0) := by
            have hE_top : Tendsto (fun s ↦ ODE.dampedMechanicalEnergy g (u s) (deriv u s))
                atTop (𝓝 (ODE.dampedPotential g 1)) := by
              rcases le_or_gt 0 d with hd0_nn | hd0_neg
              · have hant := ODE.antitone_dampedMechanicalEnergy hcd.continuous hd0_nn hu.sol
                have hge : ∀ s,
                    ODE.dampedPotential g 1 ≤ ODE.dampedMechanicalEnergy g (u s) (deriv u s) :=
                  fun s ↦ le_of_tendsto hE_lim
                    ((hξ_top.eventually (Ici_mem_atTop s)).mono fun n hn ↦ hant hn)
                have ht := tendsto_atTop_ciInf hant
                  ⟨ODE.dampedPotential g 1, by rintro _ ⟨s, rfl⟩; exact hge s⟩
                rwa [tendsto_nhds_unique (ht.comp hξ_top) hE_lim] at ht
              · have hmonoE : Monotone (fun s ↦ ODE.dampedMechanicalEnergy g (u s) (deriv u s)) :=
                  fun s₁ s₂ hs ↦ by
                    have hsub := ODE.dampedMechanicalEnergy_sub_eq hcd.continuous hu.sol s₁ s₂
                    have hint : 0 ≤ ∫ r in s₁..s₂, (deriv u r) ^ 2 :=
                      intervalIntegral.integral_nonneg hs fun r _ ↦ sq_nonneg (deriv u r)
                    nlinarith
                have hle : ∀ s,
                    ODE.dampedMechanicalEnergy g (u s) (deriv u s) ≤ ODE.dampedPotential g 1 :=
                  fun s ↦ ge_of_tendsto hE_lim
                    ((hξ_top.eventually (Ici_mem_atTop s)).mono fun n hn ↦ hmonoE hn)
                have ht := tendsto_atTop_ciSup hmonoE
                  ⟨ODE.dampedPotential g 1, by rintro _ ⟨s, rfl⟩; exact hle s⟩
                rwa [tendsto_nhds_unique (ht.comp hξ_top) hE_lim] at ht
            simpa [ODE.dampedMechanicalEnergy_def, Function.comp_def] using
              hE_top.sub
                ((ODE.continuous_dampedPotential hcd.continuous).continuousAt.tendsto.comp htop1)
          exact Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hsq (ε ^ 2 / 2)
            (by positivity)).mono fun s hs ↦ by
              rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hs
              rw [dist_zero_right, Real.norm_eq_abs]
              nlinarith [sq_abs (deriv u s), abs_nonneg (deriv u s)]
        have hwave : ODE.IsBistableTravelingWave g d u :=
          ⟨⟨hu.sol, fun s ↦ ⟨((by rw [huniv]; trivial : s ∈ ODE.saddleRisingDomain u) s le_rfl).1,
              hlt_one _ ⟨s, by rw [huniv]; trivial, rfl⟩⟩, hu.tendsto_atBot, htop1⟩,
            fun s ↦ ((by rw [huniv]; trivial : s ∈ ODE.saddleRisingDomain u) s le_rfl).2,
            hu.tendsto_deriv_atBot, hd_top⟩
        linarith [ODE.eq_bistableWaveSpeed_of_isBistableTravelingWave hcb hwave,
          ODE.eq_bistableWaveSpeed_of_isBistableTravelingWave hcb hU]
    · obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
      have hdom_bdd : BddAbove (ODE.saddleRisingDomain u) := by
        obtain ⟨r, hr⟩ : (ODE.saddleRisingDomain u)ᶜ.Nonempty := nonempty_compl.mpr huniv
        exact ⟨r, fun s hs ↦ not_lt.mp fun hgt ↦ hr (ODE.saddleRisingDomain_lower hs hgt.le)⟩
      set sMax := sSup (ODE.saddleRisingDomain u)
      have hIio : Iio sMax ⊆ ODE.saddleRisingDomain u := fun t ht ↦ by
        obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ ht
        exact ODE.saddleRisingDomain_lower hr htr.le
      have hnot_mem : sMax ∉ ODE.saddleRisingDomain u := fun hmem ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
          (ODE.isOpen_saddleRisingDomain hu.sol.continuous hu.sol.continuous_deriv) sMax hmem
        linarith [le_csSup hdom_bdd (hball (a := sMax + δ / 2) (by
          rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith))]
      have hle_sMax : ∀ r < sMax, u r ≤ u sMax := fun r hr ↦
        le_of_tendsto_of_tendsto tendsto_const_nhds
          ((hu.sol.continuous.continuousAt (x := sMax)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio sMax)))
          (eventually_of_mem (Ioo_mem_nhdsLT hr) fun _ ht' ↦
            (ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable
              (hIio hr) (hIio ht'.2) ht'.1).le)
      have hdu_zero : deriv u sMax = 0 := le_antisymm
        (not_lt.mp fun hpos ↦ hnot_mem fun t ht ↦ (eq_or_lt_of_le ht).elim
          (fun h ↦ h ▸ ⟨(hIio (sub_one_lt sMax) _ le_rfl).1.trans_le
            (hle_sMax _ (sub_one_lt sMax)), hpos⟩)
          (fun h ↦ hIio h t le_rfl))
        (ge_of_tendsto ((hu.sol.continuous_deriv.continuousAt (x := sMax)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio sMax)))
          (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hIio ht t le_rfl).2.le))
      have hu_sMax_pos : 0 < u sMax :=
        (hIio (sub_one_lt sMax) _ le_rfl).1.trans_le (hle_sMax _ (sub_one_lt sMax))
      have hu_sMax_le : u sMax ≤ 1 := le_of_tendsto
        ((hu.sol.continuous.continuousAt (x := sMax)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio sMax)))
        (eventually_of_mem (Ioo_mem_nhdsLT (sub_one_lt sMax)) fun t ht ↦
          (hlt_one _ ⟨t, hIio ht.2, rfl⟩).le)
      have hu_sMax_lt : u sMax < 1 := lt_of_le_of_ne hu_sMax_le fun heq ↦ by
        have hueq := ODE.eq_of_isDampedSecondOrderSolution hLip hu.sol
          (ODE.isDampedSecondOrderSolution_const d hg1) (s₀ := sMax) heq (by simp [hdu_zero])
        linarith [tendsto_nhds_unique hu.tendsto_atBot
          (by rw [hueq]; exact tendsto_const_nhds : Tendsto u atBot (𝓝 1))]
      have hu_sMax_in : u sMax ∈ Ioo (0 : ℝ) 1 := ⟨hu_sMax_pos, hu_sMax_lt⟩
      have hp_lim := (ODE.hasDerivAt_phaseVelocityProfile hU.sol
        (hU_im.symm ▸ hu_sMax_in)).continuousAt.tendsto.comp
        ((hu.sol.continuous.continuousAt (x := sMax)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio sMax)))
      have hdu_lim : Tendsto (deriv u) (𝓝[<] sMax) (𝓝 0) :=
        hdu_zero ▸ hu.sol.continuous_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hge_ev : ∀ᶠ s in 𝓝[<] sMax, ODE.phaseVelocityProfile U (u s) ≤ deriv u s := by
        filter_upwards [(hu.sol.continuous.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio sMax))).eventually (Ioo_mem_nhds hu_sMax_pos hu_sMax_lt),
          Ioo_mem_nhdsLT (sub_one_lt sMax)] with s hs_u hs_s
        rw [← ODE.phaseVelocityProfile_eq_deriv hu.sol.differentiable (hIio hs_s.2)]
        exact (ODE.phaseVelocity_lt_of_damping_lt hcd hg0 hd0 hd hu hU.isUnstableSaddleBranch
          ⟨s, hIio hs_s.2, rfl⟩ (hU_im.symm ▸ hs_u) (u s) ⟨hs_u.1, le_rfl⟩).le
      linarith [le_of_tendsto_of_tendsto hp_lim hdu_lim hge_ev,
        ODE.phaseVelocityProfile_pos hU.sol.differentiable (hU_im.symm ▸ hu_sMax_in)]
  exact ODE.Ioc_subset_image_saddleRisingDomain hu h1_mem

private lemma exists_uniform_phaseVelocity_lip_on_Icc {g : ℝ → ℝ} {η dMax b : ℝ} {K : ℝ≥0}
    (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hb_gt : η < b) (hb_le : b ≤ 1)
    {uMax : ℝ → ℝ} (huMax : ODE.IsUnstableSaddleBranch g dMax uMax)
    (huMax_im : Ioc (0 : ℝ) b ⊆ uMax '' ODE.saddleRisingDomain uMax) :
    ∃ C > 0, ∀ {d₁ d₂ : ℝ} {u₁ u₂ : ℝ → ℝ}, d₁ ≤ dMax → d₂ ≤ dMax →
      ODE.IsUnstableSaddleBranch g d₁ u₁ → ODE.IsUnstableSaddleBranch g d₂ u₂ →
      (Ioc (0 : ℝ) b ⊆ u₁ '' ODE.saddleRisingDomain u₁) →
      (Ioc (0 : ℝ) b ⊆ u₂ '' ODE.saddleRisingDomain u₂) →
      ∀ x ∈ Icc (0 : ℝ) b,
        |ODE.phaseVelocityProfile u₁ x - ODE.phaseVelocityProfile u₂ x| ≤ C * |d₁ - d₂| := by
  obtain ⟨hη0, hη1, hcd, hg0, _, _, _, _, _, _, hd0, _, _⟩ :=
    ODE.isAlleeBistableNonlinearity_iff.mp hg
  have hpMax_cont := continuousOn_phaseVelocity_Icc_sub huMax huMax_im
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hb_gt.le) (hpMax_cont.mono (Icc_subset_Icc_left hη0.le))
  set m := ODE.phaseVelocityProfile uMax xMin
  have hm_pos : 0 < m := ODE.phaseVelocityProfile_pos huMax.sol.differentiable
    (huMax_im ⟨hη0.trans_le hxMin_mem.1, hxMin_mem.2⟩)
  obtain ⟨xG, _, hxG_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb_gt.le)
    (hcd.continuous.norm.continuousOn.mono (Icc_subset_Icc_left hη0.le))
  set Mg := ‖g xG‖
  let Kgr : ℝ := Mg / m ^ 2 + 1
  have hKgr : 0 < Kgr := by positivity
  refine ⟨(1 + 1 / Kgr) * Real.exp Kgr + 1, by positivity,
    fun {d₁ d₂ u₁ u₂} hd₁ hd₂ hu₁ hu₂ hu₁_im hu₂_im x hx ↦ ?_⟩
  let p₁ := ODE.phaseVelocityProfile u₁
  let p₂ := ODE.phaseVelocityProfile u₂
  have hp₁_cont := continuousOn_phaseVelocity_Icc_sub hu₁ hu₁_im
  have hp₂_cont := continuousOn_phaseVelocity_Icc_sub hu₂ hu₂_im
  have h_le_eta : ∀ y ∈ Icc (0 : ℝ) η, |p₁ y - p₂ y| ≤ |d₁ - d₂| := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp [p₁, p₂, phaseVelocityProfile_zero_local hu₁, phaseVelocityProfile_zero_local hu₂]
    · rcases eq_or_lt_of_le hy.2 with hy_eq | hyη
      · rw [hy_eq]
        have hne : (𝓝[Ioo (0 : ℝ) η] η).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hη0.ne]
          exact right_mem_Icc.mpr hη0.le
        exact le_of_tendsto_of_tendsto
          (((hp₁_cont η ⟨hη0.le, hb_gt.le⟩).sub
              (hp₂_cont η ⟨hη0.le, hb_gt.le⟩)).norm.tendsto.mono_left
            (nhdsWithin_mono η fun z (hz : z ∈ Ioo 0 η) ↦ ⟨hz.1.le, hz.2.le.trans hb_gt.le⟩))
          tendsto_const_nhds (eventually_of_mem self_mem_nhdsWithin fun z hz ↦
            (ODE.abs_sub_phaseVelocity_le hg hLip hu₁ hu₂ hz).trans
              (mul_le_of_le_one_right (abs_nonneg _) (hz.2.le.trans hη1.le)))
      · exact (ODE.abs_sub_phaseVelocity_le hg hLip hu₁ hu₂ ⟨hy0, hyη⟩).trans
          (mul_le_of_le_one_right (abs_nonneg _) (hyη.le.trans hη1.le))
  rcases le_or_gt x η with hx_le | hx_gt
  · exact (h_le_eta x ⟨hx.1, hx_le⟩).trans (by
      have h1 : (1 : ℝ) ≤ (1 + 1 / Kgr) * Real.exp Kgr + 1 := by
        nlinarith [Real.one_le_exp hKgr.le, div_pos one_pos hKgr]
      nlinarith [abs_nonneg (d₁ - d₂)])
  · have hm_le : ∀ y ∈ Icc η b, m ≤ p₁ y ∧ m ≤ p₂ y := fun y hy ↦ by
      have hym : m ≤ ODE.phaseVelocityProfile uMax y := hxMin_min hy
      have hy_im := huMax_im ⟨hη0.trans_le hy.1, hy.2⟩
      have hle : ∀ {d : ℝ} {w : ℝ → ℝ}, d ≤ dMax → ODE.IsUnstableSaddleBranch g d w →
          (Ioc (0 : ℝ) b ⊆ w '' ODE.saddleRisingDomain w) →
          ODE.phaseVelocityProfile uMax y ≤ ODE.phaseVelocityProfile w y := fun {d w} hd hw hw_im ↦
        (eq_or_lt_of_le hd).elim
          (fun h ↦ by
            obtain ⟨τ, hτ, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch hg hLip
              (h ▸ huMax) hw
            rw [show w = fun s ↦ uMax (s + τ) from funext hτ,
              ODE.phaseVelocityProfile_translate huMax.sol.differentiable])
          (fun hlt ↦ (ODE.phaseVelocity_lt_of_damping_lt hcd hg0 hd0 hlt hw huMax
            (hw_im ⟨hη0.trans_le hy.1, hy.2⟩) hy_im y ⟨hη0.trans_le hy.1, le_rfl⟩).le)
      exact ⟨hym.trans (hle hd₁ hu₁ hu₁_im), hym.trans (hle hd₂ hu₂ hu₂_im)⟩
    let φ : ℝ → ℝ := fun y ↦ p₁ y - p₂ y
    let φ' : ℝ → ℝ := fun y ↦ (d₂ - d₁) + g y * (p₁ y - p₂ y) / (p₁ y * p₂ y)
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := φ) (f' := φ')
      (left_mem_Icc.mpr hb_gt.le)
      (fun y hy ↦ by
        have hy_im1 := hu₁_im ⟨hη0.trans_le hy.1, hy.2⟩
        have hy_im2 := hu₂_im ⟨hη0.trans_le hy.1, hy.2⟩
        have hp1_pos := ODE.phaseVelocityProfile_pos hu₁.sol.differentiable hy_im1
        have hp2_pos := ODE.phaseVelocityProfile_pos hu₂.sol.differentiable hy_im2
        exact (((ODE.hasDerivAt_phaseVelocityProfile hu₁.sol hy_im1).sub
          (ODE.hasDerivAt_phaseVelocityProfile hu₂.sol hy_im2)).congr_deriv (by
            dsimp [p₁, p₂, φ']; field_simp [hp1_pos.ne', hp2_pos.ne']; ring)).hasDerivWithinAt)
      (by simpa [φ, Real.norm_eq_abs] using h_le_eta η ⟨hη0.le, le_rfl⟩)
      (fun y hy ↦ by
        obtain ⟨hp1_ge, hp2_ge⟩ := hm_le y hy
        have hpos_m2 : 0 < m ^ 2 := sq_pos_of_pos hm_pos
        have hpos_prod : 0 < p₁ y * p₂ y :=
          mul_pos (hm_pos.trans_le hp1_ge) (hm_pos.trans_le hp2_ge)
        have hprod : m ^ 2 ≤ p₁ y * p₂ y := by
          calc m ^ 2 = m * m := sq m
            _ ≤ p₁ y * p₂ y := mul_le_mul hp1_ge hp2_ge hm_pos.le (hm_pos.trans_le hp1_ge).le
        have hfrac : |g y * (p₁ y - p₂ y) / (p₁ y * p₂ y)| ≤ Kgr * |p₁ y - p₂ y| := by
          rw [abs_div, abs_mul, abs_of_pos hpos_prod, div_le_iff₀ hpos_prod]
          have h1 : |g y| * |p₁ y - p₂ y| ≤ Mg * |p₁ y - p₂ y| :=
            mul_le_mul_of_nonneg_right (hxG_max hy) (abs_nonneg _)
          have hmg : Mg = (Mg / m ^ 2) * m ^ 2 := (div_mul_cancel₀ Mg hpos_m2.ne').symm
          have hle_k : (Mg / m ^ 2) * |p₁ y - p₂ y| ≤ (Mg / m ^ 2 + 1) * |p₁ y - p₂ y| :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
          have h2 : Mg * |p₁ y - p₂ y| ≤ (Mg / m ^ 2 + 1) * |p₁ y - p₂ y| * (p₁ y * p₂ y) := by
            calc Mg * |p₁ y - p₂ y|
                = (Mg / m ^ 2) * |p₁ y - p₂ y| * m ^ 2 := by
                  conv_lhs => rw [hmg]
                  ring
              _ ≤ (Mg / m ^ 2 + 1) * |p₁ y - p₂ y| * (p₁ y * p₂ y) :=
                  mul_le_mul hle_k hprod hpos_m2.le (by positivity)
          exact h1.trans h2
        dsimp [φ, φ']
        calc |(d₂ - d₁) + g y * (p₁ y - p₂ y) / (p₁ y * p₂ y)|
            ≤ |d₂ - d₁| + |g y * (p₁ y - p₂ y) / (p₁ y * p₂ y)| := abs_add_le _ _
          _ ≤ |d₁ - d₂| + Kgr * |p₁ y - p₂ y| := by rw [abs_sub_comm d₂ d₁]; linarith [hfrac]
          _ = Kgr * |p₁ y - p₂ y| + |d₁ - d₂| := add_comm _ _)
      x ⟨hx_gt.le, hx.2⟩
    rw [abs_of_pos (sub_pos.mpr hx_gt)] at hgr
    have hexp_le : Real.exp (Kgr * (x - η)) ≤ Real.exp Kgr :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hKgr.le (by linarith [hx.2, hb_le]))
    have hgr_bd : gronwallBound |d₁ - d₂| Kgr |d₁ - d₂| (x - η) ≤
        ((1 + 1 / Kgr) * Real.exp Kgr + 1) * |d₁ - d₂| := by
      dsimp [gronwallBound]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKgr.ne']
      have h1 : (|d₁ - d₂| + |d₁ - d₂| / Kgr) * Real.exp (Kgr * (x - η)) ≤
          (1 + 1 / Kgr) * Real.exp Kgr * |d₁ - d₂| := by
        have heq : |d₁ - d₂| + |d₁ - d₂| / Kgr = (1 + 1 / Kgr) * |d₁ - d₂| := by ring
        rw [heq]
        calc (1 + 1 / Kgr) * |d₁ - d₂| * Real.exp (Kgr * (x - η))
            = (1 + 1 / Kgr) * Real.exp (Kgr * (x - η)) * |d₁ - d₂| := by ring
          _ ≤ (1 + 1 / Kgr) * Real.exp Kgr * |d₁ - d₂| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (abs_nonneg _)
      have h2 : 0 ≤ |d₁ - d₂| / Kgr := div_nonneg (abs_nonneg _) hKgr.le
      nlinarith [abs_nonneg (d₁ - d₂)]
    simpa [φ, Real.norm_eq_abs] using hgr.trans hgr_bd

private lemma phaseVelocityProfile_wave_le_of_damping_le {g : ℝ → ℝ} {η d cHat x : ℝ} {K : ℝ≥0}
    {U w : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hU : ODE.IsBistableTravelingWave g cHat U) (hd : d ≤ cHat)
    (hw : ODE.IsUnstableSaddleBranch g d w) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ODE.phaseVelocityProfile U x ≤ ODE.phaseVelocityProfile w x ∧
      (d < cHat → ODE.phaseVelocityProfile U x < ODE.phaseVelocityProfile w x) := by
  obtain ⟨_, _, hcd, hg0, _, _, _, _, _, _, hd0, _, _⟩ :=
    ODE.isAlleeBistableNonlinearity_iff.mp hg
  have hlt_of : d < cHat → ODE.phaseVelocityProfile U x < ODE.phaseVelocityProfile w x :=
    fun hlt ↦ ODE.phaseVelocity_lt_of_damping_lt hcd hg0 hd0 hlt hw hU.isUnstableSaddleBranch
      (Ioc_one_subset_image_of_damping_lt_local hg hLip hU hlt hw ⟨hx.1, hx.2.le⟩)
      (hU.image_saddleRisingDomain_eq_Ioo.symm ▸ hx) x ⟨hx.1, le_rfl⟩
  refine ⟨(eq_or_lt_of_le hd).elim (fun h ↦ by
    obtain ⟨τ, hτ, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch hg hLip
      (h ▸ hU.isUnstableSaddleBranch) hw
    rw [show w = fun s ↦ U (s + τ) from funext hτ,
      ODE.phaseVelocityProfile_translate hU.sol.differentiable])
    (fun hlt ↦ (hlt_of hlt).le), hlt_of⟩

private lemma not_exists_endpoint_velocity_match {g : ℝ → ℝ} {η cHat dL dR bR : ℝ} {K : ℝ≥0}
    {U : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hU : ODE.IsBistableTravelingWave g cHat U)
    (hdL : dL < cHat) (hdR : dR = -cHat)
    (hbR_gt : 1 - η < bR) (hbR_lt : bR < 1)
    {dLSeq dRSeq xSeq : ℕ → ℝ} {vLSeq wRSeq : ℕ → ℝ → ℝ}
    (hdL_lim : Tendsto dLSeq atTop (𝓝 dL)) (hdR_lim : Tendsto dRSeq atTop (𝓝 dR))
    (hdL_lt : ∀ n, dLSeq n < cHat) (hdR_lt : ∀ n, dRSeq n < -cHat)
    (hvL_br : ∀ n, ODE.IsUnstableSaddleBranch g (dLSeq n) (vLSeq n))
    (hwR_br : ∀ n, ODE.IsUnstableSaddleBranch (ODE.reflectBistable g) (dRSeq n) (wRSeq n))
    (hx_mem : ∀ n, xSeq n ∈ Icc (1 - bR) 1)
    (hmatch : ∀ n, ODE.phaseVelocityProfile (vLSeq n) (xSeq n) =
      ODE.phaseVelocityProfile (wRSeq n) (1 - xSeq n)) : False := by
  obtain ⟨_, hη1, _, _, _, _, _, _, _, _, _, _, _⟩ := ODE.isAlleeBistableNonlinearity_iff.mp hg
  have hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr hg
  have hLipRef := ODE.lipschitzWith_reflectBistable_iff.mpr hLip
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hxStar_lim⟩ := isCompact_Icc.tendsto_subseq hx_mem
  have hxStar_pos : 0 < xStar := (sub_pos.mpr hbR_lt).trans_le hxStar_mem.1
  let dMaxL : ℝ := (dL + cHat) / 2
  let dMaxR : ℝ := -cHat
  have hdMaxL_lt : dMaxL < cHat := by dsimp [dMaxL]; linarith
  have hdMaxR_le : dMaxR ≤ -cHat := le_rfl
  obtain ⟨uMaxL, huMaxL⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz hg hLip dMaxL
  obtain ⟨uMaxR, huMaxR⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz hgRef hLipRef dMaxR
  obtain ⟨vLStar, hvLStar⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz hg hLip dL
  obtain ⟨wRStar, hwRStar⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz hgRef hLipRef dR
  have hwRStar_im : Ioc (0 : ℝ) bR ⊆ wRStar '' ODE.saddleRisingDomain wRStar := by
    obtain ⟨τ, hτ, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch hgRef hLipRef
      (hdR ▸ hU.reflect.isUnstableSaddleBranch) hwRStar
    have him : wRStar '' ODE.saddleRisingDomain wRStar = Ioo (0 : ℝ) 1 := by
      rw [show wRStar = fun s ↦ ODE.reflectWave U (s + τ) from funext hτ]
      ext y
      simp only [mem_image, ODE.saddleRisingDomain_translate hU.reflect.sol.differentiable]
      exact ⟨fun ⟨s, hs, hsu⟩ ↦ hU.reflect.image_saddleRisingDomain_eq_Ioo ▸ ⟨s + τ, hs, hsu⟩,
        fun hy ↦ let ⟨s, hs, hsu⟩ := hU.reflect.image_saddleRisingDomain_eq_Ioo ▸ hy
          ⟨s - τ, by simpa using hs, by simpa using hsu⟩⟩
    rw [him]; exact fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbR_lt⟩
  have huMaxR_im : Ioc (0 : ℝ) bR ⊆ uMaxR '' ODE.saddleRisingDomain uMaxR := by
    obtain ⟨τ, hτ, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch hgRef hLipRef
      hU.reflect.isUnstableSaddleBranch huMaxR
    have him : uMaxR '' ODE.saddleRisingDomain uMaxR = Ioo (0 : ℝ) 1 := by
      rw [show uMaxR = fun s ↦ ODE.reflectWave U (s + τ) from funext hτ]
      ext y
      simp only [mem_image, ODE.saddleRisingDomain_translate hU.reflect.sol.differentiable]
      exact ⟨fun ⟨s, hs, hsu⟩ ↦ hU.reflect.image_saddleRisingDomain_eq_Ioo ▸ ⟨s + τ, hs, hsu⟩,
        fun hy ↦ let ⟨s, hs, hsu⟩ := hU.reflect.image_saddleRisingDomain_eq_Ioo ▸ hy
          ⟨s - τ, by simpa using hs, by simpa using hsu⟩⟩
    rw [him]; exact fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbR_lt⟩
  obtain ⟨CL, _, hLipL⟩ := exists_uniform_phaseVelocity_lip_on_Icc hg hLip hη1 le_rfl huMaxL
    (Ioc_one_subset_image_of_damping_lt_local hg hLip hU hdMaxL_lt huMaxL)
  obtain ⟨CR, _, hLipR⟩ := exists_uniform_phaseVelocity_lip_on_Icc hgRef hLipRef hbR_gt hbR_lt.le
    huMaxR huMaxR_im
  have hN : ∀ᶠ n in atTop, dLSeq (φ n) ≤ dMaxL ∧ dRSeq (φ n) ≤ dMaxR := by
    have h1 : ∀ᶠ n in atTop, dLSeq (φ n) ≤ dMaxL :=
      ((hdL_lim.comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds (by dsimp [dMaxL]; linarith : dL < dMaxL))).mono fun _ h ↦ h.le
    have h2 : ∀ᶠ n in atTop, dRSeq (φ n) ≤ dMaxR :=
      .of_forall fun n ↦ (hdR_lt (φ n)).le
    exact h1.and h2
  have hdL_le_max : dL ≤ dMaxL := by dsimp [dMaxL]; linarith
  have hdR_le_max : dR ≤ dMaxR := hdR.le
  have hdiffL : Tendsto (fun n ↦
      |ODE.phaseVelocityProfile vLStar (xSeq (φ n)) -
        ODE.phaseVelocityProfile (vLSeq (φ n)) (xSeq (φ n))|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _)
      (hN.mono fun n hn ↦ hLipL hdL_le_max hn.1 hvLStar (hvL_br (φ n))
        (Ioc_one_subset_image_of_damping_lt_local hg hLip hU hdL hvLStar)
        (Ioc_one_subset_image_of_damping_lt_local hg hLip hU (hdL_lt (φ n)) (hvL_br (φ n)))
        (xSeq (φ n)) ⟨(sub_nonneg.mpr hbR_lt.le).trans (hx_mem (φ n)).1, (hx_mem (φ n)).2⟩)
      (by
        have hlim : Tendsto (fun n ↦ CL * |dL - dLSeq (φ n)|) atTop (𝓝 (CL * |dL - dL|)) :=
          ((tendsto_const_nhds (x := dL)).sub
            (hdL_lim.comp hφ_mono.tendsto_atTop)).abs.const_mul CL
        rw [sub_self, abs_zero, mul_zero] at hlim
        exact hlim)
  have hdiffR : Tendsto (fun n ↦
      |ODE.phaseVelocityProfile wRStar (1 - xSeq (φ n)) -
        ODE.phaseVelocityProfile (wRSeq (φ n)) (1 - xSeq (φ n))|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _)
      (hN.mono fun n hn ↦ hLipR hdR_le_max hn.2 hwRStar (hwR_br (φ n)) hwRStar_im
        ((Ioc_subset_Ioc_right hbR_lt.le).trans
          (Ioc_one_subset_image_of_damping_lt_local hgRef hLipRef hU.reflect
            (hdR_lt (φ n)) (hwR_br (φ n))))
        (1 - xSeq (φ n)) ⟨sub_nonneg.mpr (hx_mem (φ n)).2, by linarith [(hx_mem (φ n)).1]⟩)
      (by
        have hlim : Tendsto (fun n ↦ CR * |dR - dRSeq (φ n)|) atTop (𝓝 (CR * |dR - dR|)) :=
          ((tendsto_const_nhds (x := dR)).sub
            (hdR_lim.comp hφ_mono.tendsto_atTop)).abs.const_mul CR
        rw [sub_self, abs_zero, mul_zero] at hlim
        exact hlim)
  have hpL_lim : Tendsto (fun n ↦ ODE.phaseVelocityProfile vLStar (xSeq (φ n)))
      atTop (𝓝 (ODE.phaseVelocityProfile vLStar xStar)) :=
    ((continuousOn_phaseVelocity_Icc_sub hvLStar
      (Ioc_one_subset_image_of_damping_lt_local hg hLip hU hdL hvLStar) xStar
      ⟨hxStar_pos.le, hxStar_mem.2⟩).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxStar_lim
        (.of_forall fun n ↦ ⟨(sub_nonneg.mpr hbR_lt.le).trans (hx_mem (φ n)).1, (hx_mem (φ n)).2⟩))
  have hpR_lim : Tendsto (fun n ↦ ODE.phaseVelocityProfile wRStar (1 - xSeq (φ n)))
      atTop (𝓝 (ODE.phaseVelocityProfile wRStar (1 - xStar))) :=
    ((continuousOn_phaseVelocity_Icc_sub hwRStar hwRStar_im
      (1 - xStar) ⟨sub_nonneg.mpr hxStar_mem.2, by linarith [hxStar_mem.1]⟩).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hxStar_lim)
        (.of_forall fun n ↦ ⟨sub_nonneg.mpr (hx_mem (φ n)).2, by linarith [(hx_mem (φ n)).1]⟩))
  have h1 : Tendsto (fun n ↦ ODE.phaseVelocityProfile (vLSeq (φ n)) (xSeq (φ n)))
      atTop (𝓝 (ODE.phaseVelocityProfile vLStar xStar)) := by
    have hsub : Tendsto (fun n ↦
        ODE.phaseVelocityProfile vLStar (xSeq (φ n)) -
          ODE.phaseVelocityProfile (vLSeq (φ n)) (xSeq (φ n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiffL)
    simpa using hpL_lim.sub hsub
  have h2 : Tendsto (fun n ↦ ODE.phaseVelocityProfile (wRSeq (φ n)) (1 - xSeq (φ n)))
      atTop (𝓝 (ODE.phaseVelocityProfile wRStar (1 - xStar))) := by
    have hsub : Tendsto (fun n ↦
        ODE.phaseVelocityProfile wRStar (1 - xSeq (φ n)) -
          ODE.phaseVelocityProfile (wRSeq (φ n)) (1 - xSeq (φ n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiffR)
    simpa using hpR_lim.sub hsub
  simp_rw [hmatch] at h1
  have heq : ODE.phaseVelocityProfile vLStar xStar = ODE.phaseVelocityProfile wRStar (1 - xStar) :=
    tendsto_nhds_unique h1 h2
  rcases lt_or_eq_of_le hxStar_mem.2 with hxStar_lt1 | hxStar_eq1
  · have hxStar_ioo : xStar ∈ Ioo (0 : ℝ) 1 := ⟨hxStar_pos, hxStar_lt1⟩
    have hpHat_refl : ODE.phaseVelocityProfile (ODE.reflectWave U) (1 - xStar) =
        ODE.phaseVelocityProfile U xStar := by
      obtain ⟨s, hs, hsu⟩ := hU.image_saddleRisingDomain_eq_Ioo ▸ hxStar_ioo
      have hs_ref : -s ∈ ODE.saddleRisingDomain (ODE.reflectWave U) := by
        rw [hU.reflect.saddleRisingDomain_eq_univ]; trivial
      rw [← show ODE.reflectWave U (-s) = 1 - xStar by simp [ODE.reflectWave_apply, hsu],
        ODE.phaseVelocityProfile_eq_deriv hU.reflect.sol.differentiable hs_ref,
        ODE.deriv_reflectWave (hU.sol.differentiable _), neg_neg, ← hsu,
        ODE.phaseVelocityProfile_eq_deriv hU.sol.differentiable hs]
    obtain ⟨_, hL_gt⟩ := phaseVelocityProfile_wave_le_of_damping_le hg hLip hU hdL.le hvLStar
      hxStar_ioo
    obtain ⟨τ, hτ, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch hgRef hLipRef
      (hdR ▸ hU.reflect.isUnstableSaddleBranch) hwRStar
    have hR_eq : ODE.phaseVelocityProfile wRStar (1 - xStar) =
        ODE.phaseVelocityProfile (ODE.reflectWave U) (1 - xStar) := by
      rw [show wRStar = fun s ↦ ODE.reflectWave U (s + τ) from funext hτ,
        ODE.phaseVelocityProfile_translate hU.reflect.sol.differentiable]
    have hlt := hL_gt hdL
    linarith [hlt, hR_eq, hpHat_refl, heq]
  · rw [hxStar_eq1, sub_self, phaseVelocityProfile_zero_local hwRStar] at heq
    linarith [ODE.phaseVelocityProfile_pos hvLStar.sol.differentiable
      (Ioc_one_subset_image_of_damping_lt_local hg hLip hU hdL hvLStar
        (right_mem_Ioc.mpr zero_lt_one))]

/-- **Endpoint limits of the switch temperature `u_c(0)` (Section 7, eq. (25), Section 8)**:
when `β < α`, `u_c(0) → 0` as `c → (ĉ + β)⁺` and `u_c(0) → u₂` as `c → (ĉ + α)⁻`. -/
theorem tendsto_windSwitchFront_zero_at_endpoints {f : ℝ → ℝ} {u₁ u₂ α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : ∀ c ∈ Ioo (constWindSpeed f u₁ u₂ + β) (constWindSpeed f u₁ u₂ + α),
      IsWindSwitchFront f u₂ α β c (u c)) :
    Tendsto (fun c ↦ u c 0) (𝓝[>] (constWindSpeed f u₁ u₂ + β)) (𝓝 0) ∧
    Tendsto (fun c ↦ u c 0) (𝓝[<] (constWindSpeed f u₁ u₂ + α)) (𝓝 u₂) := by
  let cHat := constWindSpeed f u₁ u₂
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  have hsub_pos : 0 < α - β := sub_pos.mpr hαβ
  let gExt := ODE.compactBistableExt (rescaledReaction f u₂)
  have hg_cb := isCompactIntervalBistable_rescaledReaction hf
  have hgExt := ODE.isAlleeBistableNonlinearity_compactBistableExt hg_cb
  obtain ⟨K, hLip⟩ := ODE.exists_lipschitzWith_compactBistableExt hg_cb.contDiffOn
  have hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr hgExt
  have hLipRef := ODE.lipschitzWith_reflectBistable_iff.mpr hLip
  have hUHat := (ODE.isBistableTravelingWave_bistableWaveProfile hg_cb).congr_of_eqOn
    (fun x hx ↦ (ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
      ⟨hx.1.le, hx.2.le⟩).symm)
  refine ⟨?_, ?_⟩
  · have hStep : ∀ ε > 0, ∃ c₀ ∈ Ioo (cHat + β) (cHat + α), u c₀ 0 < ε := by
      intro ε hε; by_contra hno; push Not at hno
      let cSeq : ℕ → ℝ := fun n ↦ cHat + β + (α - β) / ((n : ℝ) + 2)
      have hcSeq_mem : ∀ n : ℕ, cSeq n ∈ Ioo (cHat + β) (cHat + α) := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv : (α - β) / ((n : ℝ) + 2) < α - β := (div_lt_iff₀ hn).mpr (by nlinarith)
        exact ⟨by dsimp [cSeq]; linarith [div_pos hsub_pos hn], by dsimp [cSeq]; linarith⟩
      have hcSeq_lim : Tendsto cSeq atTop (𝓝 (cHat + β)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (α - β) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [cSeq] using tendsto_const_nhds.add h0
      let a : ℝ := min (ε / u₂) ((u₁ / u₂) / 2)
      have ha_pos : 0 < a := lt_min (div_pos hε hu₂) (half_pos (div_pos hf.1 hu₂))
      have ha_lt_eta : a < u₁ / u₂ :=
        (min_le_right _ _).trans_lt (half_lt_self (div_pos hf.1 hu₂))
      have ha_lt1 : a < 1 := ha_lt_eta.trans ((div_lt_one hu₂).mpr hf.2.1)
      have hbr : ∀ n : ℕ, ∃ vL wR,
          ODE.IsUnstableSaddleBranch gExt (cSeq n - α) vL ∧
          ODE.IsUnstableSaddleBranch (ODE.reflectBistable gExt) (-(cSeq n - β)) wR ∧
          ODE.phaseVelocityProfile vL (u (cSeq n) 0 / u₂) =
            ODE.phaseVelocityProfile wR (1 - u (cSeq n) 0 / u₂) := fun n ↦ by
        obtain ⟨vL, wR, hvL, hwR, _, _, _, _, _, hmatch⟩ :=
          saddleBranches_of_front hf (hu (cSeq n) (hcSeq_mem n))
        exact ⟨vL, wR, hvL, hwR, hmatch⟩
      exact not_exists_endpoint_velocity_match hgExt hLip hUHat
        (dL := cHat + β - α) (dR := -cHat) (bR := 1 - a)
        (by change cHat + β - α < cHat; linarith) rfl (by linarith) (by linarith)
        (hcSeq_lim.sub (tendsto_const_nhds (x := α)))
        (by simpa using (hcSeq_lim.sub (tendsto_const_nhds (x := β))).neg)
        (fun n ↦ by change cSeq n - α < cHat; linarith [(hcSeq_mem n).2])
        (fun n ↦ by change -(cSeq n - β) < -cHat; linarith [(hcSeq_mem n).1])
        (fun n ↦ (hbr n).choose_spec.choose_spec.1)
        (fun n ↦ (hbr n).choose_spec.choose_spec.2.1)
        (fun n ↦ ⟨by
          have h1 : a ≤ u (cSeq n) 0 / u₂ :=
            (min_le_left _ _).trans
              ((div_le_div_iff_of_pos_right hu₂).mpr (hno (cSeq n) (hcSeq_mem n)))
          rw [sub_sub_cancel]; exact h1,
          ((div_lt_one hu₂).mpr ((hu (cSeq n) (hcSeq_mem n)).2.2.2.2.1 0).2).le⟩)
        (fun n ↦ (hbr n).choose_spec.choose_spec.2.2)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨c₀, hc₀_mem, hc₀_lt⟩ := hStep ε hε
    filter_upwards [Ioo_mem_nhdsGT hc₀_mem.1] with c hc
    have hc_mem : c ∈ Ioo (cHat + β) (cHat + α) := ⟨hc.1, hc.2.trans hc₀_mem.2⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ((hu c hc_mem).2.2.2.2.1 0).1]
    exact (windSwitchFront_zero_strictMono_of_gt hf hαβ hc.2 (hu c hc_mem) (hu c₀ hc₀_mem)).trans
      hc₀_lt
  · have hStep : ∀ ε > 0, ∃ c₀ ∈ Ioo (cHat + β) (cHat + α), u₂ - ε < u c₀ 0 := by
      intro ε hε; by_contra hno; push Not at hno
      let cSeq : ℕ → ℝ := fun n ↦ cHat + α - (α - β) / ((n : ℝ) + 2)
      have hcSeq_mem : ∀ n : ℕ, cSeq n ∈ Ioo (cHat + β) (cHat + α) := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv : (α - β) / ((n : ℝ) + 2) < α - β := (div_lt_iff₀ hn).mpr (by nlinarith)
        exact ⟨by dsimp [cSeq]; linarith, by dsimp [cSeq]; linarith [div_pos hsub_pos hn]⟩
      have hcSeq_lim : Tendsto cSeq atTop (𝓝 (cHat + α)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (α - β) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [cSeq] using tendsto_const_nhds.sub h0
      let a : ℝ := min (ε / u₂) ((1 - u₁ / u₂) / 2)
      have ha_pos : 0 < a := lt_min (div_pos hε hu₂)
        (half_pos (sub_pos.mpr ((div_lt_one hu₂).mpr hf.2.1)))
      have ha_lt_ref : a < 1 - u₁ / u₂ :=
        (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr ((div_lt_one hu₂).mpr hf.2.1)))
      have ha_lt1 : a < 1 := ha_lt_ref.trans (sub_lt_self 1 (div_pos hf.1 hu₂))
      have hbr : ∀ n : ℕ, ∃ wR vL,
          ODE.IsUnstableSaddleBranch (ODE.reflectBistable gExt) (-(cSeq n - β)) wR ∧
          ODE.IsUnstableSaddleBranch gExt (cSeq n - α) vL ∧
          ODE.phaseVelocityProfile wR (1 - u (cSeq n) 0 / u₂) =
            ODE.phaseVelocityProfile vL (1 - (1 - u (cSeq n) 0 / u₂)) := fun n ↦ by
        obtain ⟨vL, wR, hvL, hwR, _, _, _, _, _, hmatch⟩ :=
          saddleBranches_of_front hf (hu (cSeq n) (hcSeq_mem n))
        exact ⟨wR, vL, hwR, hvL, by rw [sub_sub_cancel]; exact hmatch.symm⟩
      have hUHat_ref_eq : ODE.reflectBistable (ODE.reflectBistable gExt) = gExt :=
        ODE.reflectBistable_reflectBistable gExt
      exact not_exists_endpoint_velocity_match hgRef hLipRef hUHat.reflect
        (dL := -(cHat + α - β)) (dR := -(-cHat)) (bR := 1 - a)
        (by change -(cHat + α - β) < -cHat; linarith) rfl
        (by linarith) (by linarith)
        (by simpa using (hcSeq_lim.sub (tendsto_const_nhds (x := β))).neg)
        (by simpa using hcSeq_lim.sub (tendsto_const_nhds (x := α)))
        (fun n ↦ by change -(cSeq n - β) < -cHat; linarith [(hcSeq_mem n).1])
        (fun n ↦ by change cSeq n - α < -(-cHat); linarith [(hcSeq_mem n).2])
        (fun n ↦ (hbr n).choose_spec.choose_spec.1)
        (fun n ↦ by have h2 := (hbr n).choose_spec.choose_spec.2.1; rwa [hUHat_ref_eq])
        (fun n ↦ ⟨by
          have h1 : u (cSeq n) 0 / u₂ ≤ 1 - a := by
            rw [div_le_iff₀ hu₂]
            calc u (cSeq n) 0 ≤ u₂ - ε := hno (cSeq n) (hcSeq_mem n)
              _ = (1 - ε / u₂) * u₂ := by field_simp [hu₂.ne']
              _ ≤ (1 - a) * u₂ := mul_le_mul_of_nonneg_right
                  (sub_le_sub_left (min_le_left (ε / u₂) ((1 - u₁ / u₂) / 2)) 1) hu₂.le
          rw [sub_sub_cancel]; exact le_sub_comm.mp h1,
          sub_le_self 1 (div_pos ((hu (cSeq n) (hcSeq_mem n)).2.2.2.2.1 0).1 hu₂).le⟩)
        (fun n ↦ (hbr n).choose_spec.choose_spec.2.2)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨c₀, hc₀_mem, hc₀_gt⟩ := hStep ε hε
    filter_upwards [Ioo_mem_nhdsLT hc₀_mem.2] with c hc
    have hc_mem : c ∈ Ioo (cHat + β) (cHat + α) := ⟨hc₀_mem.1.trans hc.1, hc.2⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ((hu c hc_mem).2.2.2.2.1 0).2), neg_sub]
    linarith [windSwitchFront_zero_strictMono_of_gt hf hαβ hc.1 (hu c₀ hc₀_mem) (hu c hc_mem)]

/-- **Endpoint limits of the normalized switch phase `γ(c) = u_c(0) / u₂` (eq. (25))**:
`γ(c) → 0` as `c → (ĉ + β)⁺` and `γ(c) → 1` as `c → (ĉ + α)⁻`. -/
theorem tendsto_windSwitchFront_phase_at_endpoints {f : ℝ → ℝ} {u₁ u₂ α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : ∀ c ∈ Ioo (constWindSpeed f u₁ u₂ + β) (constWindSpeed f u₁ u₂ + α),
      IsWindSwitchFront f u₂ α β c (u c)) :
    Tendsto (fun c ↦ u c 0 / u₂) (𝓝[>] (constWindSpeed f u₁ u₂ + β)) (𝓝 0) ∧
    Tendsto (fun c ↦ u c 0 / u₂) (𝓝[<] (constWindSpeed f u₁ u₂ + α)) (𝓝 1) := by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  obtain ⟨hL, hR⟩ := tendsto_windSwitchFront_zero_at_endpoints hf hαβ hu
  exact ⟨by simpa using hL.div_const u₂, by simpa [div_self hu₂.ne'] using hR.div_const u₂⟩

/-- **Endpoint limits of the switch slope `u_c'(0)`**: as `c → (ĉ + β)⁺` or `c → (ĉ + α)⁻`,
the wind switch moves into the asymptotic tails where `u_c'(0) → 0`. -/
theorem tendsto_windSwitchFront_deriv_zero_at_endpoints {f : ℝ → ℝ} {u₁ u₂ α β : ℝ}
    {u : ℝ → ℝ → ℝ} (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : ∀ c ∈ Ioo (constWindSpeed f u₁ u₂ + β) (constWindSpeed f u₁ u₂ + α),
      IsWindSwitchFront f u₂ α β c (u c)) :
    Tendsto (fun c ↦ deriv (u c) 0) (𝓝[>] (constWindSpeed f u₁ u₂ + β)) (𝓝 0) ∧
    Tendsto (fun c ↦ deriv (u c) 0) (𝓝[<] (constWindSpeed f u₁ u₂ + α)) (𝓝 0) := by
  let cHat := constWindSpeed f u₁ u₂
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  let gExt := ODE.compactBistableExt (rescaledReaction f u₂)
  have hg_cb := isCompactIntervalBistable_rescaledReaction hf
  have hgExt := ODE.isAlleeBistableNonlinearity_compactBistableExt hg_cb
  obtain ⟨K, hLip⟩ := ODE.exists_lipschitzWith_compactBistableExt hg_cb.contDiffOn
  have hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr hgExt
  have hUHat := (ODE.isBistableTravelingWave_bistableWaveProfile hg_cb).congr_of_eqOn
    (fun x hx ↦ (ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
      ⟨hx.1.le, hx.2.le⟩).symm)
  obtain ⟨hγL, hγR⟩ := tendsto_windSwitchFront_phase_at_endpoints hf hαβ hu
  refine ⟨?_, ?_⟩
  · obtain ⟨vLStar, hvLStar⟩ :=
      ODE.exists_isUnstableSaddleBranch_of_lipschitz hgExt hLip (cHat + β - α)
    have hvLStar_im := Ioc_one_subset_image_of_damping_lt_local hgExt hLip hUHat
      (by linarith : cHat + β - α < cHat) hvLStar
    have hlim_star : Tendsto (fun c ↦ u₂ * ODE.phaseVelocityProfile vLStar (u c 0 / u₂))
        (𝓝[>] (cHat + β)) (𝓝 0) := by
      have hwithin : Tendsto (fun c ↦ u c 0 / u₂) (𝓝[>] (cHat + β)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγL
          (eventually_of_mem (Ioo_mem_nhdsGT (by linarith : cHat + β < cHat + α)) fun c hc ↦
            div_pos ((hu c hc).2.2.2.2.1 0).1 hu₂)
      simpa using ((ODE.tendsto_phaseVelocityProfile_zero hvLStar).comp hwithin).const_mul u₂
    refine squeeze_zero_norm' ?_ hlim_star
    filter_upwards [Ioo_mem_nhdsGT (by linarith : cHat + β < cHat + α)] with c hc
    rw [Real.norm_eq_abs, abs_of_pos ((hu c hc).2.2.2.2.2.1 0)]
    obtain ⟨vL_c, _, hvL_c, _, _, _, hvL_mem, _, hvL_val, _⟩ :=
      saddleBranches_of_front hf (hu c hc)
    have hderiv_eq := (div_eq_iff hu₂.ne').mp hvL_val.symm
    rw [hderiv_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (ODE.phaseVelocity_lt_of_damping_lt hgExt.2.2.1 hgExt.2.2.2.1
      hgExt.2.2.2.2.2.2.2.2.2.2.1 (by linarith [hc.1])
      hvLStar hvL_c
      (hvLStar_im ⟨div_pos ((hu c hc).2.2.2.2.1 0).1 hu₂,
        ((div_lt_one hu₂).mpr ((hu c hc).2.2.2.2.1 0).2).le⟩)
      hvL_mem (u c 0 / u₂) ⟨div_pos ((hu c hc).2.2.2.2.1 0).1 hu₂, le_rfl⟩).le hu₂.le
  · have hLipRef := ODE.lipschitzWith_reflectBistable_iff.mpr hLip
    obtain ⟨wRStar, hwRStar⟩ :=
      ODE.exists_isUnstableSaddleBranch_of_lipschitz hgRef hLipRef (-(cHat + α - β))
    have hwRStar_im := Ioc_one_subset_image_of_damping_lt_local hgRef hLipRef hUHat.reflect
      (by change -(cHat + α - β) < -cHat; linarith) hwRStar
    have hlim_ref : Tendsto (fun c ↦ u₂ * ODE.phaseVelocityProfile wRStar (1 - u c 0 / u₂))
        (𝓝[<] (cHat + α)) (𝓝 0) := by
      have hwithin : Tendsto (fun c ↦ 1 - u c 0 / u₂) (𝓝[<] (cHat + α)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hγR)
          (eventually_of_mem (Ioo_mem_nhdsLT (by linarith : cHat + β < cHat + α)) fun c hc ↦
            sub_pos.mpr ((div_lt_one hu₂).mpr ((hu c hc).2.2.2.2.1 0).2))
      simpa using ((ODE.tendsto_phaseVelocityProfile_zero hwRStar).comp hwithin).const_mul u₂
    refine squeeze_zero_norm' ?_ hlim_ref
    filter_upwards [Ioo_mem_nhdsLT (by linarith : cHat + β < cHat + α)] with c hc
    rw [Real.norm_eq_abs, abs_of_pos ((hu c hc).2.2.2.2.2.1 0)]
    obtain ⟨_, wR_c, _, hwR_c, _, _, _, hwR_mem, hvL_val, hmatch⟩ :=
      saddleBranches_of_front hf (hu c hc)
    have hderiv_eq := (div_eq_iff hu₂.ne').mp (hvL_val.symm.trans hmatch)
    rw [hderiv_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (ODE.phaseVelocity_lt_of_damping_lt hgRef.2.2.1 hgRef.2.2.2.1
      hgRef.2.2.2.2.2.2.2.2.2.2.1 (by have hc2 : c < cHat + α := hc.2; linarith)
      hwRStar hwR_c
      (hwRStar_im ⟨sub_pos.mpr ((div_lt_one hu₂).mpr ((hu c hc).2.2.2.2.1 0).2),
        sub_le_self 1 (div_pos ((hu c hc).2.2.2.2.1 0).1 hu₂).le⟩)
      hwR_mem (1 - u c 0 / u₂)
      ⟨sub_pos.mpr ((div_lt_one hu₂).mpr ((hu c hc).2.2.2.2.1 0).2), le_rfl⟩).le hu₂.le

end PhaseConditionAndEndpoints

end Papers.arxiv_2410_19824
