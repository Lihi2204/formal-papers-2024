module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_03409.ForcedOscillator

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Input-to-State Stability and Parameter Sensitivity of Forced Bistable Oscillators

This module formalizes Theorem 2 and the $\sigma$-sensitivity discussion of
Section III-B from Yuzhen Qin, Ahmed El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel
van Gerven, *"Analytical Characterization of Epileptic Dynamics in a Bistable System"*
(`arXiv:2404.03409v1`):

1. **Barrier and exponential ISS comparison lemmas** (`le_of_hasDerivWithinAt_nonpos_in_band`,
   `le_max_mul_exp_of_hasDerivWithinAt_le_above_barrier`,
   `sq_div_inputSupNorm_lt_sub_bistableGamma`, `norm_sq_le_max_of_forced_ode`):
   forward trapping inside $\mathcal{B}_\mu = \{z : \|z\|^2 < a - \gamma_\mu\}$ and exponential
   decay outside the input-proportional ultimate bound.
2. **Theorem 2: Forward invariance of $\mathcal{B}_\mu$, explicit
   input-to-state stability, and existential $\mathcal{KL}$ formulation via `ODE.IsClassKL`**
   (`mem_issBall_of_forced_ode`, `norm_le_max_exp_of_forced_ode`,
   `norm_le_exp_add_inputSupNorm`, `theo_ISS_explicit`, `theo_ISS`).
3. **Parameter sensitivity in $\sigma$ and nonzero-input non-vacuity witness**
   (`issInputThreshold`, `sub_bistableGamma_strictAnti_sigma`, `issBall_ssubset_of_sigma_lt`,
   `issInputThreshold_strictAnti_sigma`, `forced_bistable_nonzero_input_witness`).

## Main declarations (in `Papers.arxiv_2404_03409`)

* `le_of_hasDerivWithinAt_nonpos_in_band`, `le_max_mul_exp_of_hasDerivWithinAt_le_above_barrier`
* `norm_sq_le_max_of_forced_ode`, `mem_issBall_of_forced_ode`,
  `norm_le_max_exp_of_forced_ode`, `norm_le_exp_add_inputSupNorm`,
  `theo_ISS_explicit`, `theo_ISS`
* `issInputThreshold`, `bistableGamma_strictMono_sigma`, `sub_bistableGamma_strictAnti_sigma`,
  `issBall_ssubset_of_sigma_lt`, `issInputThreshold_strictAnti_sigma`,
  `forced_bistable_nonzero_input_witness`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section III-B, Theorem 2 `\label{Theo_ISS}`, Equations `\eqref{bound_initial}`,
  `\eqref{bound_inputs}`, `\eqref{input_to_state}` (lines 270–285):
  `mem_issBall_of_forced_ode`, `norm_le_exp_add_inputSupNorm`,
  `theo_ISS_explicit`, `theo_ISS`.
* Section III-B, Proof of Theorem 2 (lines 294–322):
  `le_of_hasDerivWithinAt_nonpos_in_band`,
  `le_max_mul_exp_of_hasDerivWithinAt_le_above_barrier`,
  `norm_sq_le_max_of_forced_ode`,
  `norm_le_max_exp_of_forced_ode`.
* Section III-B, Role of $\sigma$ in ISS margins (line 324):
  `sub_bistableGamma_strictAnti_sigma`, `issBall_ssubset_of_sigma_lt`,
  `issInputThreshold_strictAnti_sigma`.

## Formalization Notes

* Line 315 omits $\sup_{t \ge 0} \|u(t)\|$ in the numerator of the threshold condition (recorded in
  `Papers.arxiv_2404_03409.ForcedOscillator`).
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Barrier Comparison and Input-to-State Stability -/

/-- **Local-band upper-barrier invariance on `[0, ∞)`**: if `V : ℝ → ℝ` is continuous on `[0, ∞)`
with right-hand derivative `V'`, starts at `V 0 ≤ B` where `B < R`, and satisfies `V' s ≤ 0`
whenever `B ≤ V s ≤ R`, then `V t ≤ B` for all `t ≥ 0`. -/
theorem le_of_hasDerivWithinAt_nonpos_in_band {V V' : ℝ → ℝ} {B R : ℝ}
    (hBR : B < R)
    (hV : ContinuousOn V (Ici 0))
    (hVd : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 ≤ B)
    (hdec : ∀ s ∈ Ici 0, B ≤ V s → V s ≤ R → V' s ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : V t ≤ B := by
  by_contra hnot
  rw [not_le] at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | V s ≤ B}
  have hVt : ContinuousOn V (Icc 0 t) := hV.mono Icc_subset_Ici_self
  have hS_closed : IsClosed S := hVt.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, hV0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_lt : t₀ < t :=
    lt_of_le_of_ne ht₀_mem.1.2 (fun h ↦ hnot.not_ge (h ▸ ht₀_mem.2))
  have hgt : ∀ s ∈ Ioc t₀ t, B < V s := fun s hs ↦ by
    by_contra hle
    exact hs.1.not_ge
      (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hge : ∀ s ∈ Ico t₀ t, B ≤ V s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with heq | hlt
    · rw [← heq]
      by_contra hlt_B
      rw [not_le] at hlt_B
      have hcont : ContinuousWithinAt V (Icc t₀ t) t₀ :=
        (hVt t₀ ht₀_mem.1).mono (Icc_subset_Icc ht₀_mem.1.1 le_rfl)
      obtain ⟨δ, hδ, hVδ⟩ :=
        Metric.continuousWithinAt_iff.mp hcont (B - V t₀) (sub_pos.mpr hlt_B)
      let u : ℝ := min t (t₀ + δ / 2)
      have hu_gt : t₀ < u := lt_min ht₀_lt (by linarith)
      have hu_le : u ≤ t := min_le_left t (t₀ + δ / 2)
      have hu_dist : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
        linarith [min_le_right t (t₀ + δ / 2)]
      have hVu := hVδ ⟨hu_gt.le, hu_le⟩ hu_dist
      rw [Real.dist_eq] at hVu
      have hVu_lt : V u < B := by linarith [(abs_lt.mp hVu).2]
      exact (hgt u ⟨hu_gt, hu_le⟩).not_gt hVu_lt
    · exact (hgt s ⟨hlt, hs.2.le⟩).le
  have hcont_R : ContinuousWithinAt V (Icc t₀ t) t₀ :=
    (hVt t₀ ht₀_mem.1).mono (Icc_subset_Icc ht₀_mem.1.1 le_rfl)
  obtain ⟨δ, hδ, hVδ⟩ :=
    Metric.continuousWithinAt_iff.mp hcont_R (R - B) (sub_pos.mpr hBR)
  let t₁ : ℝ := min t (t₀ + δ / 2)
  have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have ht₁_le : t₁ ≤ t := min_le_left t (t₀ + δ / 2)
  have hle_R : ∀ s ∈ Ico t₀ t₁, V s ≤ R := fun s hs ↦ by
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, min_le_right t (t₀ + δ / 2)]
    have hVs := hVδ ⟨hs.1, hs.2.le.trans ht₁_le⟩ hdist
    rw [Real.dist_eq] at hVs
    linarith [(abs_lt.mp hVs).2, ht₀_mem.2]
  have hle_end := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hVt.mono (Icc_subset_Icc ht₀_mem.1.1 ht₁_le))
    (fun s hs ↦ hVd s (ht₀_mem.1.1.trans hs.1))
    (fun s hs ↦ by
      simpa using hdec s (ht₀_mem.1.1.trans hs.1)
        (hge s ⟨hs.1, hs.2.trans_le ht₁_le⟩) (hle_R s hs))
    ⟨ht₁_gt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle_end
  linarith [ht₀_mem.2, hgt t₁ ⟨ht₁_gt, ht₁_le⟩]

/-- **Above-barrier exponential decay comparison on `[0, ∞)`**: if `V : ℝ → ℝ` is continuous on
`[0, ∞)` with right-hand derivative `V'`, `0 ≤ c`, `0 ≤ B`, and `V' s ≤ -c * V s` whenever
`B ≤ V s`, then `V t ≤ max (V 0 * exp (-c * t)) B` for all `t ≥ 0`. -/
theorem le_max_mul_exp_of_hasDerivWithinAt_le_above_barrier {V V' : ℝ → ℝ} {c B : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hV : ContinuousOn V (Ici 0))
    (hVd : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici s) s)
    (hdec : ∀ s ∈ Ici 0, B ≤ V s → V' s ≤ -c * V s)
    {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ max (V 0 * Real.exp (-c * t)) B := by
  by_contra hnot
  rw [not_le, max_lt_iff] at hnot
  rcases hnot with ⟨hnot_exp, hnot_B⟩
  let S : Set ℝ := {s ∈ Icc 0 t | V s ≤ B}
  have hVt : ContinuousOn V (Icc 0 t) := hV.mono Icc_subset_Ici_self
  by_cases hS : S.Nonempty
  · have hS_closed : IsClosed S := hVt.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS hS_bdd
    have ht₀_lt : t₀ < t :=
      lt_of_le_of_ne ht₀_mem.1.2 (fun h ↦ hnot_B.not_ge (h ▸ ht₀_mem.2))
    have hgt : ∀ s ∈ Ioc t₀ t, B < V s := fun s hs ↦ by
      by_contra hle
      exact hs.1.not_ge
        (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
    have hge : ∀ s ∈ Ico t₀ t, B ≤ V s := fun s hs ↦ by
      rcases hs.1.eq_or_lt with heq | hlt
      · rw [← heq]
        by_contra hlt_B
        rw [not_le] at hlt_B
        have hcont : ContinuousWithinAt V (Icc t₀ t) t₀ :=
          (hVt t₀ ht₀_mem.1).mono (Icc_subset_Icc ht₀_mem.1.1 le_rfl)
        obtain ⟨δ, hδ, hVδ⟩ :=
          Metric.continuousWithinAt_iff.mp hcont (B - V t₀) (sub_pos.mpr hlt_B)
        let u : ℝ := min t (t₀ + δ / 2)
        have hu_gt : t₀ < u := lt_min ht₀_lt (by linarith)
        have hu_le : u ≤ t := min_le_left t (t₀ + δ / 2)
        have hu_dist : dist u t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
          linarith [min_le_right t (t₀ + δ / 2)]
        have hVu := hVδ ⟨hu_gt.le, hu_le⟩ hu_dist
        rw [Real.dist_eq] at hVu
        have hVu_lt : V u < B := by linarith [(abs_lt.mp hVu).2]
        exact (hgt u ⟨hu_gt, hu_le⟩).not_gt hVu_lt
      · exact (hgt s ⟨hlt, hs.2.le⟩).le
    have hle_end := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := c)
      (hVt.mono (Icc_subset_Icc ht₀_mem.1.1 le_rfl))
      (fun s hs ↦ hVd s (ht₀_mem.1.1.trans hs.1))
      (fun s hs ↦ hdec s (ht₀_mem.1.1.trans hs.1) (hge s hs))
      ⟨ht₀_lt.le, le_rfl⟩
    have hexp_le : Real.exp (-(c * (t - t₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (sub_nonneg.mpr ht₀_lt.le)))
    have hVt_le_B : V t ≤ B := by
      calc V t ≤ V t₀ * Real.exp (-(c * (t - t₀))) := hle_end
        _ ≤ B * 1 := mul_le_mul ht₀_mem.2 hexp_le (Real.exp_nonneg _) hB
        _ = B := mul_one B
    exact hnot_B.not_ge hVt_le_B
  · have hge : ∀ s ∈ Ico 0 t, B ≤ V s := fun s hs ↦ by
      by_contra hlt_B
      exact hS ⟨s, ⟨hs.1, hs.2.le⟩, (not_le.mp hlt_B).le⟩
    have hle_end := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := c)
      hVt (fun s hs ↦ hVd s hs.1) (fun s hs ↦ hdec s hs.1 (hge s hs)) ⟨ht, le_rfl⟩
    rw [sub_zero, ← neg_mul] at hle_end
    exact hnot_exp.not_ge hle_end

/-- Under the input condition `inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ)`,
the squared input-to-state radius `(inputSupNorm u / ((1 - ε) * μ * |σ|)) ^ 2` is strictly less
than `a - bistableGamma a b σ μ`. -/
theorem sq_div_inputSupNorm_lt_sub_bistableGamma {a b σ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0))
    (hu_lt : inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ)) :
    (inputSupNorm u / ((1 - ε) * μ * |σ|)) ^ 2 < a - bistableGamma a b σ μ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have habs : 0 < |σ| := abs_pos.mpr hσ_high.ne
  have hdenom : 0 < (1 - ε) * μ * |σ| := mul_pos (mul_pos h1ε hμ.1) habs
  have hR_pos : 0 < a - bistableGamma a b σ μ :=
    sub_bistableGamma_pos ha hb hσ_high hμ.2
  have hdiv_lt : inputSupNorm u / ((1 - ε) * μ * |σ|) < √(a - bistableGamma a b σ μ) :=
    (div_lt_iff₀ hdenom).mpr (by linarith)
  have hdiv_nn : 0 ≤ inputSupNorm u / ((1 - ε) * μ * |σ|) :=
    div_nonneg (inputSupNorm_nonneg hu_bdd) hdenom.le
  calc (inputSupNorm u / ((1 - ε) * μ * |σ|)) ^ 2
      < √(a - bistableGamma a b σ μ) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_nonneg hdiv_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hdiv_lt)
    _ = a - bistableGamma a b σ μ := Real.sq_sqrt hR_pos.le

/-- Uniform squared-norm bound for forced bistable trajectories: for all `t ≥ 0`,
$$\|z(t)\|^2 \le \max\!\left(\|z_0\|^2,
  \left(\frac{\sup_{s \ge 0}\|u(s)\|}{(1 - \varepsilon)\mu|\sigma|}\right)^2\right)
  < a - \gamma_\mu.$$ -/
theorem norm_sq_le_max_of_forced_ode {ω a b σ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {u z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ u) z₀ z)
    (hz₀ : z₀ ∈ issBall a b σ μ)
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0))
    (hu_lt : inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ^ 2 ≤ max (‖z₀‖ ^ 2) ((inputSupNorm u / ((1 - ε) * μ * |σ|)) ^ 2) ∧
      max (‖z₀‖ ^ 2) ((inputSupNorm u / ((1 - ε) * μ * |σ|)) ^ 2) <
        a - bistableGamma a b σ μ := by
  let B : ℝ := max (‖z₀‖ ^ 2) ((inputSupNorm u / ((1 - ε) * μ * |σ|)) ^ 2)
  let R : ℝ := a - bistableGamma a b σ μ
  have hBR : B < R :=
    max_lt (mem_issBall_iff.mp hz₀)
      (sq_div_inputSupNorm_lt_sub_bistableGamma ha hb hσ_high hμ hε hu_bdd hu_lt)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have habs : 0 < |σ| := abs_pos.mpr hσ_high.ne
  have hdenom : 0 < (1 - ε) * μ * |σ| := mul_pos (mul_pos h1ε hμ.1) habs
  have hdiv_nn : 0 ≤ inputSupNorm u / ((1 - ε) * μ * |σ|) :=
    div_nonneg (inputSupNorm_nonneg hu_bdd) hdenom.le
  have hV_cont : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Ici 0) :=
    (continuous_norm.pow 2).comp_continuousOn hz.continuousOn
  have hVd : ∀ s ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2)
        (2 * (‖z s‖ ^ 2 * radialGain a b σ (‖z s‖ ^ 2) + ⟪z s, u s⟫_ℝ)) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_norm_sq_of_forced (hz.hasDerivWithinAt_Ici hs)
  have hdec : ∀ s ∈ Ici 0, B ≤ ‖z s‖ ^ 2 → ‖z s‖ ^ 2 ≤ R →
      2 * (‖z s‖ ^ 2 * radialGain a b σ (‖z s‖ ^ 2) + ⟪z s, u s⟫_ℝ) ≤ 0 := by
    intro s hs hBs hRs
    have hsq_ge : (inputSupNorm u / ((1 - ε) * μ * |σ|)) ^ 2 ≤ ‖z s‖ ^ 2 :=
      (le_max_right _ _).trans hBs
    have hnorm_ge : inputSupNorm u / ((1 - ε) * μ * |σ|) ≤ ‖z s‖ := by
      have habs_le := sq_le_sq.mp hsq_ge
      rwa [abs_of_nonneg hdiv_nn, abs_of_nonneg (norm_nonneg (z s))] at habs_le
    have hlyap :=
      lyapunovDeriv_le_neg_of_norm_ge hb hσ_low hσ_high hμ hε hu_bdd hs hRs hnorm_ge
    linarith [hlyap.1, hlyap.2]
  have hV0 : ‖z 0‖ ^ 2 ≤ B := by
    rw [hz.apply_zero]
    exact le_max_left _ _
  exact ⟨le_of_hasDerivWithinAt_nonpos_in_band hBR hV_cont hVd hV0 hdec ht, hBR⟩

/-- Forward invariance of $\mathcal{B}_\mu$ for the forced bistable oscillator: starting at
`z₀ ∈ issBall a b σ μ` with bounded input satisfying the threshold bound, `z t ∈ issBall a b σ μ`
for all `t ≥ 0`. -/
theorem mem_issBall_of_forced_ode {ω a b σ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {u z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ u) z₀ z)
    (hz₀ : z₀ ∈ issBall a b σ μ)
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0))
    (hu_lt : inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ))
    {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ issBall a b σ μ := by
  have h :=
    norm_sq_le_max_of_forced_ode ha hb hσ_low hσ_high hμ hε hz hz₀ hu_bdd hu_lt ht
  exact mem_issBall_iff.mpr (h.1.trans_lt h.2)

/-- Maximum-form input-to-state stability bound for the forced bistable oscillator: for all
`t ≥ 0`,
$$\|z(t)\| \le \max\!\left(\|z_0\| e^{-\varepsilon \mu |\sigma| t},
  \frac{\sup_{s \ge 0}\|u(s)\|}{(1 - \varepsilon)\mu|\sigma|}\right).$$ -/
theorem norm_le_max_exp_of_forced_ode {ω a b σ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {u z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ u) z₀ z)
    (hz₀ : z₀ ∈ issBall a b σ μ)
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0))
    (hu_lt : inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤
      max (‖z₀‖ * Real.exp (-(ε * μ * |σ|) * t))
        (inputSupNorm u / ((1 - ε) * μ * |σ|)) := by
  let rate : ℝ := ε * μ * |σ|
  let ρ : ℝ := inputSupNorm u / ((1 - ε) * μ * |σ|)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have habs : 0 < |σ| := abs_pos.mpr hσ_high.ne
  have hdenom : 0 < (1 - ε) * μ * |σ| := mul_pos (mul_pos h1ε hμ.1) habs
  have hrate_pos : 0 < rate := mul_pos (mul_pos hε.1 hμ.1) habs
  have hρ_nn : 0 ≤ ρ := div_nonneg (inputSupNorm_nonneg hu_bdd) hdenom.le
  have hV_cont : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Ici 0) :=
    (continuous_norm.pow 2).comp_continuousOn hz.continuousOn
  have hVd : ∀ s ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2)
        (2 * (‖z s‖ ^ 2 * radialGain a b σ (‖z s‖ ^ 2) + ⟪z s, u s⟫_ℝ)) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_norm_sq_of_forced (hz.hasDerivWithinAt_Ici hs)
  have hdec : ∀ s ∈ Ici 0, ρ ^ 2 ≤ ‖z s‖ ^ 2 →
      2 * (‖z s‖ ^ 2 * radialGain a b σ (‖z s‖ ^ 2) + ⟪z s, u s⟫_ℝ) ≤
        -(2 * rate) * ‖z s‖ ^ 2 := by
    intro s hs hρs
    have hmem : z s ∈ issBall a b σ μ :=
      mem_issBall_of_forced_ode ha hb hσ_low hσ_high hμ hε hz hz₀ hu_bdd hu_lt hs
    have hnorm_ge : ρ ≤ ‖z s‖ := by
      have habs_le := sq_le_sq.mp hρs
      rwa [abs_of_nonneg hρ_nn, abs_of_nonneg (norm_nonneg (z s))] at habs_le
    have hlyap :=
      (lyapunovDeriv_le_neg_of_norm_ge hb hσ_low hσ_high hμ hε hu_bdd hs
        (mem_issBall_iff.mp hmem).le hnorm_ge).1
    dsimp [rate]
    linarith
  have hsq_le := le_max_mul_exp_of_hasDerivWithinAt_le_above_barrier
    (mul_nonneg zero_le_two hrate_pos.le) (sq_nonneg ρ) hV_cont hVd hdec ht
  rw [hz.apply_zero] at hsq_le
  have hexp_sq :
      ‖z₀‖ ^ 2 * Real.exp (-(2 * rate) * t) = (‖z₀‖ * Real.exp (-rate * t)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hexp_sq] at hsq_le
  have hkl_nn : 0 ≤ ‖z₀‖ * Real.exp (-rate * t) :=
    mul_nonneg (norm_nonneg z₀) (Real.exp_nonneg _)
  have hmax_nn : 0 ≤ max (‖z₀‖ * Real.exp (-rate * t)) ρ := le_max_of_le_left hkl_nn
  have hsq_max :
      max ((‖z₀‖ * Real.exp (-rate * t)) ^ 2) (ρ ^ 2) ≤
        (max (‖z₀‖ * Real.exp (-rate * t)) ρ) ^ 2 := by
    refine max_le ?_ ?_
    · exact sq_le_sq.mpr (by
        rw [abs_of_nonneg hkl_nn, abs_of_nonneg hmax_nn]
        exact le_max_left _ _)
    · exact sq_le_sq.mpr (by
        rw [abs_of_nonneg hρ_nn, abs_of_nonneg hmax_nn]
        exact le_max_right _ _)
  have habs_le := sq_le_sq.mp (hsq_le.trans hsq_max)
  rwa [abs_of_nonneg (norm_nonneg (z t)), abs_of_nonneg hmax_nn] at habs_le

/-- Explicit input-to-state stability bound with exponential class-$\mathcal{KL}$ witness
$\beta(r, t) = r e^{-\varepsilon \mu |\sigma| t}$: for any `z₀ ∈ issBall a b σ μ` and any
bounded input `u` satisfying `inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ)`,
$$\|z(t)\| \le \|z_0\| e^{-\varepsilon \mu |\sigma| t} +
  \frac{1}{(1 - \varepsilon)\mu|\sigma|} \sup_{s \ge 0} \|u(s)\|$$
for all `t ≥ 0`. -/
theorem norm_le_exp_add_inputSupNorm {ω a b σ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {u z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ u) z₀ z)
    (hz₀ : z₀ ∈ issBall a b σ μ)
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0))
    (hu_lt : inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤
      ‖z₀‖ * Real.exp (-(ε * μ * |σ|) * t) + 1 / ((1 - ε) * μ * |σ|) * inputSupNorm u := by
  have hmax :=
    norm_le_max_exp_of_forced_ode ha hb hσ_low hσ_high hμ hε hz hz₀ hu_bdd hu_lt ht
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have habs : 0 < |σ| := abs_pos.mpr hσ_high.ne
  have hdenom : 0 < (1 - ε) * μ * |σ| := mul_pos (mul_pos h1ε hμ.1) habs
  have hkl_nn : 0 ≤ ‖z₀‖ * Real.exp (-(ε * μ * |σ|) * t) :=
    mul_nonneg (norm_nonneg z₀) (Real.exp_nonneg _)
  have hρ_nn : 0 ≤ inputSupNorm u / ((1 - ε) * μ * |σ|) :=
    div_nonneg (inputSupNorm_nonneg hu_bdd) hdenom.le
  rw [one_div_mul_eq_div]
  exact hmax.trans (max_le (le_add_of_nonneg_right hρ_nn) (le_add_of_nonneg_left hkl_nn))

/-- Explicit input-to-state stability bound matching `norm_le_exp_add_inputSupNorm`. -/
theorem theo_ISS_explicit {ω a b σ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {u z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ u) z₀ z)
    (hz₀ : z₀ ∈ issBall a b σ μ)
    (hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0))
    (hu_lt : inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤
      ‖z₀‖ * Real.exp (-(ε * μ * |σ|) * t) + 1 / ((1 - ε) * μ * |σ|) * inputSupNorm u :=
  norm_le_exp_add_inputSupNorm ha hb hσ_low hσ_high hμ hε hz hz₀ hu_bdd hu_lt ht

/-- **Input-to-State Stability of the Forced Bistable Oscillator**: in the regime
`-a ^ 2 * b < σ < 0` (`a, b > 0`), for any `μ ∈ (0, 1)` and `ε ∈ (0, 1)`, there exists a
canonical class-$\mathcal{KL}$ function `β : ℝ → ℝ → ℝ` (`ODE.IsClassKL β`) such that for every
initial condition `z₀ ∈ issBall a b σ μ` and every bounded input `u` with
`inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ)`, every forced trajectory `z`
satisfies
$$\|z(t)\| \le \beta(\|z_0\|, t) + \frac{1}{(1 - \varepsilon)\mu|\sigma|} \sup_{s \ge 0}\|u(s)\|$$
for all `t ≥ 0`. -/
theorem theo_ISS {ω a b σ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0)
    (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1) :
    ∃ β : ℝ → ℝ → ℝ,
      ODE.IsClassKL β ∧
      ∀ (z₀ : EuclideanSpace ℝ (Fin 2)) (u z : ℝ → EuclideanSpace ℝ (Fin 2)),
        ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ u) z₀ z →
        z₀ ∈ issBall a b σ μ →
        BddAbove ((fun t ↦ ‖u t‖) '' Ici 0) →
        inputSupNorm u < (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ) →
        ∀ t ≥ 0,
          ‖z t‖ ≤ β ‖z₀‖ t + 1 / ((1 - ε) * μ * |σ|) * inputSupNorm u := by
  have habs : 0 < |σ| := abs_pos.mpr hσ_high.ne
  have hrate_pos : 0 < ε * μ * |σ| := mul_pos (mul_pos hε.1 hμ.1) habs
  have hkl : ODE.IsClassKL (fun r t ↦ r * Real.exp (-(ε * μ * |σ|) * t)) := by
    simpa only [one_mul] using ODE.isClassKL_mul_exp one_pos hrate_pos
  refine ⟨fun r t ↦ r * Real.exp (-(ε * μ * |σ|) * t), hkl, ?_⟩
  intro z₀ u z hz hz₀ hu_bdd hu_lt t ht
  exact norm_le_exp_add_inputSupNorm ha hb hσ_low hσ_high hμ hε hz hz₀ hu_bdd hu_lt ht

/-! ## 2. Parameter Sensitivity in $\sigma$ and Non-Vacuity Witness -/

/-- The upper bound $(1 - \varepsilon) \mu |\sigma| \sqrt{a - \gamma_\mu}$ on admissible input
perturbations for input-to-state stability. -/
noncomputable def issInputThreshold (a b σ μ ε : ℝ) : ℝ :=
  (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ)

/-- Defining equality for `issInputThreshold`. -/
theorem issInputThreshold_def (a b σ μ ε : ℝ) :
    issInputThreshold a b σ μ ε = (1 - ε) * μ * |σ| * √(a - bistableGamma a b σ μ) :=
  rfl

/-- Strict monotonicity of $\gamma_\mu$ with respect to $\sigma$: for fixed `b > 0` and
`μ ∈ (0, 1)`, if `-a ^ 2 * b < σ₁ < σ₂ < 0`, then
`bistableGamma a b σ₁ μ < bistableGamma a b σ₂ μ`. -/
theorem bistableGamma_strictMono_sigma {a b σ₁ σ₂ μ : ℝ}
    (hb : 0 < b) (hμ : μ ∈ Ioo 0 1)
    (hσ₁ : -a ^ 2 * b < σ₁) (hσ₁₂ : σ₁ < σ₂) (hσ₂ : σ₂ < 0) :
    bistableGamma a b σ₁ μ < bistableGamma a b σ₂ μ := by
  rw [bistableGamma_def, bistableGamma_def]
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hσ₁_neg : σ₁ < 0 := hσ₁₂.trans hσ₂
  have hlow₁ : -a ^ 2 * b < (1 - μ) * σ₁ :=
    neg_sq_mul_lt_one_sub_mul hσ₁ hσ₁_neg hμ
  have hdiv_low : -a ^ 2 < (1 - μ) * σ₁ / b := by
    rw [lt_div_iff₀ hb]
    linarith
  have hrad₁_pos : 0 < a ^ 2 + (1 - μ) * σ₁ / b := by linarith
  have hdiv_lt : (1 - μ) * σ₁ / b < (1 - μ) * σ₂ / b :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hσ₁₂ h1μ) hb
  exact Real.sqrt_lt_sqrt hrad₁_pos.le (by linarith)

/-- Decreasing $\sigma$ strictly enlarges $a - \gamma_\mu$: for fixed `b > 0` and `μ ∈ (0, 1)`, if
`-a ^ 2 * b < σ₁ < σ₂ < 0`, then $a - \gamma_\mu(\sigma_2) < a - \gamma_\mu(\sigma_1)$. -/
theorem sub_bistableGamma_strictAnti_sigma {a b σ₁ σ₂ μ : ℝ}
    (hb : 0 < b) (hμ : μ ∈ Ioo 0 1)
    (hσ₁ : -a ^ 2 * b < σ₁) (hσ₁₂ : σ₁ < σ₂) (hσ₂ : σ₂ < 0) :
    a - bistableGamma a b σ₂ μ < a - bistableGamma a b σ₁ μ :=
  sub_lt_sub_left (bistableGamma_strictMono_sigma hb hμ hσ₁ hσ₁₂ hσ₂) a

/-- Decreasing $\sigma$ strictly enlarges the initial-condition ball $\mathcal{B}_\mu$: for fixed
`a, b > 0` and `μ ∈ (0, 1)`, if `-a ^ 2 * b < σ₁ < σ₂ < 0`, then
$\mathcal{B}_\mu(\sigma_2) \subsetneq \mathcal{B}_\mu(\sigma_1)$. -/
theorem issBall_ssubset_of_sigma_lt {a b σ₁ σ₂ μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : μ ∈ Ioo 0 1)
    (hσ₁ : -a ^ 2 * b < σ₁) (hσ₁₂ : σ₁ < σ₂) (hσ₂ : σ₂ < 0) :
    issBall a b σ₂ μ ⊂ issBall a b σ₁ μ := by
  have hlt := sub_bistableGamma_strictAnti_sigma hb hμ hσ₁ hσ₁₂ hσ₂
  have hpos₂ : 0 < a - bistableGamma a b σ₂ μ :=
    sub_bistableGamma_pos ha hb hσ₂ hμ.2
  rw [ssubset_iff_subset_not_subset]
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [mem_issBall_iff] at hz ⊢
    exact hz.trans hlt
  · intro hsub
    let w : EuclideanSpace ℝ (Fin 2) := planarCol √(a - bistableGamma a b σ₂ μ) 0
    have hw_sq : ‖w‖ ^ 2 = a - bistableGamma a b σ₂ μ := by
      simp [w, Real.sq_sqrt hpos₂.le]
    have hw₁ : w ∈ issBall a b σ₁ μ := by
      rw [mem_issBall_iff, hw_sq]
      exact hlt
    have hw₂ : w ∈ issBall a b σ₂ μ := hsub hw₁
    rw [mem_issBall_iff, hw_sq] at hw₂
    exact lt_irrefl _ hw₂

/-- Decreasing $\sigma$ strictly increases the admissible input perturbation bound: for fixed
`a, b > 0` and `μ, ε ∈ (0, 1)`, if `-a ^ 2 * b < σ₁ < σ₂ < 0`, then
$$(1 - \varepsilon)\mu|\sigma_2|\sqrt{a - \gamma_\mu(\sigma_2)}
  < (1 - \varepsilon)\mu|\sigma_1|\sqrt{a - \gamma_\mu(\sigma_1)}.$$ -/
theorem issInputThreshold_strictAnti_sigma {a b σ₁ σ₂ μ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : μ ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    (hσ₁ : -a ^ 2 * b < σ₁) (hσ₁₂ : σ₁ < σ₂) (hσ₂ : σ₂ < 0) :
    (1 - ε) * μ * |σ₂| * √(a - bistableGamma a b σ₂ μ) <
      (1 - ε) * μ * |σ₁| * √(a - bistableGamma a b σ₁ μ) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hcoef : 0 < (1 - ε) * μ := mul_pos h1ε hμ.1
  have hσ₁_neg : σ₁ < 0 := hσ₁₂.trans hσ₂
  have habs_lt : |σ₂| < |σ₁| := by
    rw [abs_of_neg hσ₂, abs_of_neg hσ₁_neg]
    exact neg_lt_neg hσ₁₂
  have hpos₂ : 0 < a - bistableGamma a b σ₂ μ :=
    sub_bistableGamma_pos ha hb hσ₂ hμ.2
  have hsub_lt := sub_bistableGamma_strictAnti_sigma hb hμ hσ₁ hσ₁₂ hσ₂
  have hsqrt_pos₂ : 0 < √(a - bistableGamma a b σ₂ μ) := Real.sqrt_pos.mpr hpos₂
  have hsqrt_lt : √(a - bistableGamma a b σ₂ μ) < √(a - bistableGamma a b σ₁ μ) :=
    Real.sqrt_lt_sqrt hpos₂.le hsub_lt
  have hprod_lt :
      |σ₂| * √(a - bistableGamma a b σ₂ μ) < |σ₁| * √(a - bistableGamma a b σ₁ μ) :=
    mul_lt_mul habs_lt hsqrt_lt.le hsqrt_pos₂ (abs_nonneg σ₁)
  calc (1 - ε) * μ * |σ₂| * √(a - bistableGamma a b σ₂ μ)
      = ((1 - ε) * μ) * (|σ₂| * √(a - bistableGamma a b σ₂ μ)) := by ring
    _ < ((1 - ε) * μ) * (|σ₁| * √(a - bistableGamma a b σ₁ μ)) :=
        mul_lt_mul_of_pos_left hprod_lt hcoef
    _ = (1 - ε) * μ * |σ₁| * √(a - bistableGamma a b σ₁ μ) := by ring

/-- Concrete nonzero-input witness demonstrating joint satisfiability of the input-to-state
stability hypotheses at `ω = 1`, `a = 1`, `b = 1`, `σ = -1 / 2`, `μ = 1 / 2`, `ε = 1 / 2`, with
equilibrium state `z(t) ≡ planarCol (1 / 64) 0` sustained by the constant nonzero perturbation
`u(t) ≡ -bistableVectorField 1 1 1 (-1 / 2) (planarCol (1 / 64) 0)`. -/
theorem forced_bistable_nonzero_input_witness :
    let ω : ℝ := 1; let a : ℝ := 1; let b : ℝ := 1
    let σ : ℝ := -1 / 2; let μ : ℝ := 1 / 2; let ε : ℝ := 1 / 2
    0 < a ∧ 0 < b ∧ -a ^ 2 * b < σ ∧ σ < 0 ∧ μ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
      ∃ z₀ : EuclideanSpace ℝ (Fin 2), ∃ u z : ℝ → EuclideanSpace ℝ (Fin 2),
        u 0 ≠ 0 ∧ 0 < inputSupNorm u ∧
        ODE.IsGlobalODESolutionIci (forcedBistableVectorField ω a b σ u) z₀ z ∧
        z₀ ∈ issBall a b σ μ ∧
        BddAbove ((fun t ↦ ‖u t‖) '' Ici 0) ∧
        inputSupNorm u < issInputThreshold a b σ μ ε ∧
        (∀ t ≥ 0, z t ∈ issBall a b σ μ) ∧
        (∀ t ≥ 0,
          ‖z t‖ ≤
            ‖z₀‖ * Real.exp (-(ε * μ * |σ|) * t) + 1 / ((1 - ε) * μ * |σ|) * inputSupNorm u) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by constructor <;> norm_num,
    by constructor <;> norm_num, ?_⟩
  let w₀ : EuclideanSpace ℝ (Fin 2) := planarCol (1 / 64) 0
  let u₀ : EuclideanSpace ℝ (Fin 2) := -bistableVectorField 1 1 1 (-1 / 2) w₀
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₀
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ w₀
  have hu0_coord1 : u₀ 1 = -1 / 64 := by
    dsimp [u₀, w₀]
    norm_num
  have hu0_ne : u 0 ≠ 0 := fun h ↦ by
    have h1 : u 0 1 = 0 := by simp [h]
    change u₀ 1 = 0 at h1
    linarith [hu0_coord1]
  have hu_bdd : BddAbove ((fun t ↦ ‖u t‖) '' Ici 0) :=
    ⟨‖u₀‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hsup_eq : inputSupNorm u = ‖u₀‖ := by
    rw [inputSupNorm_def]
    have himg : ((fun t ↦ ‖u t‖) '' Ici 0) = {‖u₀‖} := by
      ext x
      simp only [u, mem_image, mem_Ici, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, le_rfl, hx.symm⟩⟩
    rw [himg, csSup_singleton]
  have hsup_pos : 0 < inputSupNorm u := by
    rw [hsup_eq]
    exact norm_pos_iff.mpr hu0_ne
  have hz_traj : ODE.IsGlobalODESolutionIci (forcedBistableVectorField 1 1 1 (-1 / 2) u) w₀ z := by
    refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_⟩
    have hvf : forcedBistableVectorField 1 1 1 (-1 / 2) u t (z t) = 0 := by
      rw [forcedBistableVectorField_def]
      change bistableVectorField 1 1 1 (-1 / 2) w₀ + -bistableVectorField 1 1 1 (-1 / 2) w₀ = 0
      exact add_neg_cancel _
    rw [hvf]
    exact hasDerivWithinAt_const t (Ici 0) w₀
  have hgamma_lt : bistableGamma 1 1 (-1 / 2) (1 / 2) < 7 / 8 := by
    rw [bistableGamma_def]
    have hrad : (1 : ℝ) ^ 2 + (1 - 1 / 2) * (-1 / 2) / 1 = 3 / 4 := by norm_num
    rw [hrad]
    calc √(3 / 4) < √((7 / 8 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 7 / 8 := Real.sqrt_sq (by norm_num)
  have hsub_gt : 1 / 8 < 1 - bistableGamma 1 1 (-1 / 2) (1 / 2) := by linarith
  have hz0_mem : w₀ ∈ issBall 1 1 (-1 / 2) (1 / 2) := by
    rw [mem_issBall_iff]
    have hw_sq : ‖w₀‖ ^ 2 = (1 / 64 : ℝ) ^ 2 := by
      change ‖planarCol (1 / 64) 0‖ ^ 2 = (1 / 64 : ℝ) ^ 2
      rw [norm_planarCol_sq]
      norm_num
    linarith
  have hu0_norm_lt : ‖u₀‖ < 1 / 32 := by
    have hu0_sq : ‖u₀‖ ^ 2 < (1 / 32 : ℝ) ^ 2 := by
      have hsq : ‖u₀‖ ^ 2 = u₀ 0 ^ 2 + u₀ 1 ^ 2 := norm_sq_eq_add_sq u₀
      have hc0 : u₀ 0 =
          -(1 / 64 * (-1 / 2 + 2 * 1 * 1 * ((1 / 64 : ℝ) ^ 2 + 0 ^ 2) -
            1 * ((1 / 64 : ℝ) ^ 2 + 0 ^ 2) ^ 2)) := by
        dsimp [u₀, w₀]
        ring
      rw [hsq, hc0, hu0_coord1]
      norm_num
    have hlt := sq_lt_sq.mp hu0_sq
    rwa [abs_of_nonneg (norm_nonneg u₀), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at hlt
  have hthresh_gt : 1 / 32 < issInputThreshold 1 1 (-1 / 2) (1 / 2) (1 / 2) := by
    rw [issInputThreshold_def]
    have hsqrt_gt : 1 / 4 < √(1 - bistableGamma 1 1 (-1 / 2) (1 / 2)) := by
      calc (1 / 4 : ℝ) = √((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < √(1 - bistableGamma 1 1 (-1 / 2) (1 / 2)) :=
            Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hcoef : (1 - (1 / 2 : ℝ)) * (1 / 2) * |-1 / 2| = 1 / 8 := by norm_num
    rw [hcoef]
    linarith
  have hu_lt : inputSupNorm u < issInputThreshold 1 1 (-1 / 2) (1 / 2) (1 / 2) :=
    hsup_eq.symm ▸ hu0_norm_lt.trans hthresh_gt
  have hu_lt' : inputSupNorm u <
      (1 - 1 / 2) * (1 / 2) * |-1 / 2| * √(1 - bistableGamma 1 1 (-1 / 2) (1 / 2)) := by
    rwa [issInputThreshold_def] at hu_lt
  refine ⟨w₀, u, z, hu0_ne, hsup_pos, hz_traj, hz0_mem, hu_bdd, hu_lt, ?_, ?_⟩
  · intro t ht
    exact mem_issBall_of_forced_ode (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
      hz_traj hz0_mem hu_bdd hu_lt' ht
  · intro t ht
    exact theo_ISS_explicit (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num)
      hz_traj hz0_mem hu_bdd hu_lt' ht

end Papers.arxiv_2404_03409
