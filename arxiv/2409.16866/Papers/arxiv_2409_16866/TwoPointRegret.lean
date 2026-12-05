module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.TwoPointConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_16866.OnePointRegret

/-!
# Two-Point Risk-Averse Learning Dynamic Regret Bounds

This module formalizes the dynamic regret analysis of the two-point zeroth-order risk-averse
learning algorithm with delayed feedback (Algorithm 2) in S. Wang, Z. Wang, S. Hirche, and
K. H. Johansson, *Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`), under
standard Lean axioms. Rate comparisons with Algorithm 1 and common-random-samples bounds (Remark 4
and polynomial-sampling specializations of Eq. `(6)`) are treated separately.

## Main declarations

- `Papers.«arxiv-2409.16866».twoPoint_expected_symm`: antithetic spherical symmetry of expected
  two-point dynamic regret.
- `Papers.«arxiv-2409.16866».twoPoint_expectedDynamicRegret_le`,
  `Papers.«arxiv-2409.16866».twoPoint_dynamicRegret_highProb_le`: explicit finite-sample expected
  and `1 - γ` high-probability dynamic regret bounds (`γ ∈ (0, 1]`) for arbitrary `0 < δ < r` and
  `0 < η`, using `cumulativeDelay delays` (`D_T`) without horizon-delay restrictions.
- `Papers.«arxiv-2409.16866».twoPointRegretConst`,
  `Papers.«arxiv-2409.16866».twoPointRegretConst_def`,
  `Papers.«arxiv-2409.16866».sqrt_log_eight_le`,
  `Papers.«arxiv-2409.16866».theorem_twoPoint_general`,
  `Papers.«arxiv-2409.16866».theorem_twoPoint`: problem-dependent Theorem 2 constant, general
  `P_T ≥ 0` high-probability rate bound with `S = √(1 + dBar * P_T + dBar)`, and Theorem 2
  (`1 ≤ P_T`, `1 ≤ dBar`, `S = √(1 + dBar * P_T)`) high-probability dynamic regret bound.

## Source correspondence

Corresponds to `3two-point.tex` in `arXiv:2409.16866v3`:
- `3two-point.tex:92-146` (`\label{eq:DR 2}`, `\label{theorem:two-point}`,
  `\label{eq:two-point simplified path bound}`): two-point dynamic regret and Theorem 2.
- `3two-point.tex:147-397` (`\label{eq:two-point nonasymptotic bound}`): finite-sample expected
  and `1 - γ` non-asymptotic bounds, general `P_T ≥ 0` bound (`3two-point.tex:390-397`), and
  Theorem 2 specialization (`1 ≤ P_T`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Antithetic Spherical Symmetry and Measurability Helpers -/

section AntitheticSymmetry

private lemma twoPointSampleMap_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T : ℕ} (hd : 1 ≤ d) {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {m : Fin T → ℕ}
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (m t) → Ξ}
    (hu_meas : ∀ t, Measurable (fun ω ↦ u ω t))
    (hu_law : ∀ t, μ.map (fun ω ↦ u ω t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ₁_meas : ∀ t i, Measurable (fun ω ↦ ξ₁ ω t i))
    (hξ₁_law : ∀ t i, μ.map (fun ω ↦ ξ₁ ω t i) = P)
    (hξ₁_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₁ ω t i) μ)
    (hξ₂_meas : ∀ t i, Measurable (fun ω ↦ ξ₂ ω t i))
    (hξ₂_law : ∀ t i, μ.map (fun ω ↦ ξ₂ ω t i) = P)
    (hξ₂_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₂ ω t i) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.IndepFun (fun ω ↦ ξ₁ ω t) (fun ω ↦ ξ₂ ω t) μ)
    (hu_batch_indep : ∀ t,
      ProbabilityTheory.IndepFun (fun ω ↦ u ω t) (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) μ)
    (hslot_indep :
      ProbabilityTheory.iIndepFun (fun t ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) μ) :
    let Φ : Ω → twoPointSampleSpace d T Ξ m := fun ω t ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))
    Measurable Φ ∧ μ.map Φ = twoPointProductMeasure d P m := by
  have hΦ_meas : Measurable (fun (ω : Ω) (t : Fin T) ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) :=
    measurable_pi_iff.mpr fun t ↦ (hu_meas t).prodMk
      ((measurable_pi_iff.mpr (hξ₁_meas t)).prodMk (measurable_pi_iff.mpr (hξ₂_meas t)))
  exact ⟨hΦ_meas, map_eq_twoPointProductMeasure hd hu_meas hu_law hξ₁_meas hξ₁_law hξ₁_indep
    hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep hu_batch_indep hslot_indep⟩

private lemma twoPointSample_update_proj {d T : ℕ} {Ξ : Type*} {m : Fin T → ℕ}
    (w : twoPointSampleSpace d T Ξ m) (s : Fin T) (z : twoPointSlotSpace d Ξ (m s)) :
    (fun q ↦ (Function.update w s z q).1) = Function.update (fun q ↦ (w q).1) s z.1 ∧
    (fun q ↦ (Function.update w s z q).2.1) = Function.update (fun q ↦ (w q).2.1) s z.2.1 ∧
    (fun q ↦ (Function.update w s z q).2.2) = Function.update (fun q ↦ (w q).2.2) s z.2.2 := by
  refine ⟨funext fun q ↦ ?_, funext fun q ↦ ?_, funext fun q ↦ ?_⟩ <;>
    by_cases hq : q = s <;>
    [ (subst hq; simp); simp [hq]; (subst hq; simp); simp [hq]; (subst hq; simp); simp [hq] ]

private lemma twoPointSample_piFinSuccAbove_update {d N : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {m : Fin (N + 1) → ℕ} (s : Fin (N + 1))
    (z z₀ : twoPointSlotSpace d Ξ (m s))
    (rest : ∀ j : Fin N, twoPointSlotSpace d Ξ (m (s.succAbove j))) :
    let αSlot : Fin (N + 1) → Type _ := fun q ↦ twoPointSlotSpace d Ξ (m q)
    let w := (MeasurableEquiv.piFinSuccAbove αSlot s).symm (z, rest)
    let w₀ := (MeasurableEquiv.piFinSuccAbove αSlot s).symm (z₀, rest)
    (fun q ↦ (w q).1) = Function.update (fun q ↦ (w₀ q).1) s z.1 ∧
    (fun q ↦ (w q).2.1) = Function.update (fun q ↦ (w₀ q).2.1) s z.2.1 ∧
    (fun q ↦ (w q).2.2) = Function.update (fun q ↦ (w₀ q).2.2) s z.2.2 := by
  intro αSlot w w₀
  have h := piFinSuccAbove_symm_eq_update (α := αSlot) s z z₀ rest
  change w = Function.update w₀ s z at h; rw [h]; exact twoPointSample_update_proj w₀ s z

private lemma measurable_twoPointDynamicRegret_prod {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U : ℝ} {L₀ : ℝ≥0} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)) := by
  have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0 hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  simp only [twoPointDynamicRegret_def]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (((hm.2.2.2.2.1 t).add (hm.2.2.2.2.2.1 t)).div_const 2).sub measurable_const

private lemma abs_twoPointDynamicRegret_le {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U : ℝ} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    |twoPointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂| ≤ (2 * U) * (T : ℝ) := by
  rw [twoPointDynamicRegret_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t : Fin T,
        |(cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ t) +
            cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ t)) / 2 -
          cvarCost P α (J t) (xStar t.val)|
      ≤ ∑ _t : Fin T, (2 * U) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hp := twoPointPlayedPlus_mem_X (α := α) (η := η) hX_cl hX_conv hball hr hδ0 hδr
          hx₀ m delays J u ξ₁ ξ₂ t
        have hm := twoPointPlayedMinus_mem_X (α := α) (η := η) hX_cl hX_conv hball hr hδ0 hδr
          hx₀ m delays J u ξ₁ ξ₂ t
        have h1 := abs_cvarCost_le (P := P) hU hα (hJ_meas t _ hp).aemeasurable
          (Filter.Eventually.of_forall (hJ_bound t _ hp))
        have h2 := abs_cvarCost_le (P := P) hU hα (hJ_meas t _ hm).aemeasurable
          (Filter.Eventually.of_forall (hJ_bound t _ hm))
        have h3 := abs_cvarCost_le (P := P) hU hα
          (hJ_meas t _ (hxStar t.val t.isLt)).aemeasurable
          (Filter.Eventually.of_forall (hJ_bound t _ (hxStar t.val t.isLt)))
        rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
    _ = (2 * U) * (T : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]

private lemma sum_virtualToReal_le_univ {T : ℕ} (delays : Fin T → ℕ) {g : Fin T → ℝ}
    (hg : ∀ t, 0 ≤ g t) :
    (∑ τ : Fin (totalArrivals delays), g (virtualToReal delays τ)) ≤ ∑ t : Fin T, g t := by
  calc ∑ τ : Fin (totalArrivals delays), g (virtualToReal delays τ)
      = ∑ t ∈ Finset.univ.image (virtualToReal delays), g t :=
        (Finset.sum_image fun _ _ _ _ h ↦ virtualToReal_injective delays h).symm
    _ ≤ ∑ t : Fin T, g t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ hg t

/-- Symmetry of expected two-point dynamic regret: by negation invariance of the uniform sphere
distribution and independence of `x_t` from `u_t`, the expected two-point dynamic regret equals
the expected regret evaluated along the positive perturbed actions `x_t + δ u_t`. -/
theorem twoPoint_expected_symm {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {r δ α η U : ℝ} (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ : Ξ, |J t x ξ| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ) X)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (m t) → Ξ}
    (hu_meas : ∀ t, Measurable (fun ω ↦ u ω t))
    (hu_law : ∀ t, μ.map (fun ω ↦ u ω t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ₁_meas : ∀ t i, Measurable (fun ω ↦ ξ₁ ω t i))
    (hξ₁_law : ∀ t i, μ.map (fun ω ↦ ξ₁ ω t i) = P)
    (hξ₁_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₁ ω t i) μ)
    (hξ₂_meas : ∀ t i, Measurable (fun ω ↦ ξ₂ ω t i))
    (hξ₂_law : ∀ t i, μ.map (fun ω ↦ ξ₂ ω t i) = P)
    (hξ₂_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₂ ω t i) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.IndepFun (fun ω ↦ ξ₁ ω t) (fun ω ↦ ξ₂ ω t) μ)
    (hu_batch_indep : ∀ t,
      ProbabilityTheory.IndepFun (fun ω ↦ u ω t) (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) μ)
    (hslot_indep :
      ProbabilityTheory.iIndepFun (fun t ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) μ) :
    (∫ ω, twoPointDynamicRegret P X r δ α η x₀ m delays J xStar (u ω) (ξ₁ ω) (ξ₂ ω) ∂μ) =
      ∫ ω, (∑ t : Fin T, (cvarCost P α (J t)
          (twoPointPlayedPlus X r δ α η x₀ m delays J (u ω) (ξ₁ ω) (ξ₂ ω) t) -
        cvarCost P α (J t) (xStar t.val))) ∂μ := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let E := EuclideanSpace ℝ (Fin d); let μS := TauCeti.Probability.uniformSphereMeasure E
  let ℙ₂ := twoPointProductMeasure d P m
  have : IsProbabilityMeasure ℙ₂ := isProbabilityMeasure_twoPointProductMeasure hd P m
  let Φ : Ω → twoPointSampleSpace d T Ξ m := fun ω t ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))
  obtain ⟨hΦ_meas, hΦ_map⟩ := twoPointSampleMap_eq hd hu_meas hu_law hξ₁_meas hξ₁_law hξ₁_indep
    hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep hu_batch_indep hslot_indep
  obtain ⟨hC_lip, hC_bound⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  have hm_all := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0 hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  have hm_plus := hm_all.2.2.2.2.1; have hm_minus := hm_all.2.2.2.2.2.1
  have hint_plus (t : Fin T) : Integrable (fun w : twoPointSampleSpace d T Ξ m ↦
      cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) ℙ₂ :=
    (integrable_const U).mono' (hm_plus t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs]; exact hC_bound t _ (twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr
          hδ0 hδr hx₀ m delays J _ _ _ t))
  have hint_minus (t : Fin T) : Integrable (fun w : twoPointSampleSpace d T Ξ m ↦
      cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) ℙ₂ :=
    (integrable_const U).mono' (hm_minus t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs]; exact hC_bound t _ (twoPointPlayedMinus_mem_X hX_cl hX_conv hball
          hr hδ0 hδr hx₀ m delays J _ _ _ t))
  have hmapL := integral_map hΦ_meas.aemeasurable (f := fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2))
    (by
      rw [hΦ_map]; simp only [twoPointDynamicRegret_def]
      exact (Finset.measurable_sum Finset.univ fun t _ ↦
        (((hm_plus t).add (hm_minus t)).div_const 2).sub measurable_const).aestronglyMeasurable)
  have hmapR := integral_map hΦ_meas.aemeasurable (f := fun w : twoPointSampleSpace d T Ξ m ↦
      ∑ t : Fin T, (cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) -
        cvarCost P α (J t) (xStar t.val)))
    (by
      rw [hΦ_map]; exact (Finset.measurable_sum Finset.univ fun t _ ↦
        (hm_plus t).sub measurable_const).aestronglyMeasurable)
  rw [hΦ_map] at hmapL hmapR
  change (∫ ω, twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
    (fun s ↦ (Φ ω s).1) (fun s ↦ (Φ ω s).2.1) (fun s ↦ (Φ ω s).2.2) ∂μ) =
    ∫ ω, (∑ t : Fin T, (cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
      (fun s ↦ (Φ ω s).1) (fun s ↦ (Φ ω s).2.1) (fun s ↦ (Φ ω s).2.2) t) -
      cvarCost P α (J t) (xStar t.val))) ∂μ
  rw [← hmapL, ← hmapR]
  simp only [twoPointDynamicRegret_def]
  rw [integral_finsetSum Finset.univ (f := fun (t : Fin T) (w : twoPointSampleSpace d T Ξ m) ↦
        ((cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) +
          cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)) / 2 -
          cvarCost P α (J t) (xStar t.val)))
      (fun t _ ↦ (((hint_plus t).add (hint_minus t)).div_const 2).sub (integrable_const _)),
    integral_finsetSum Finset.univ (f := fun (t : Fin T) (w : twoPointSampleSpace d T Ξ m) ↦
        (cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t) -
          cvarCost P α (J t) (xStar t.val)))
      (fun t _ ↦ (hint_plus t).sub (integrable_const _))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let fPlus : twoPointSampleSpace d T Ξ m → ℝ := fun w ↦
    cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)
  let fMinus : twoPointSampleSpace d T Ξ m → ℝ := fun w ↦
    cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t)
  have havg_int : Integrable (fun w ↦ (fPlus w + fMinus w) / 2) ℙ₂ :=
    ((hint_plus t).add (hint_minus t)).div_const 2
  rw [integral_sub (f := fun w ↦ (fPlus w + fMinus w) / 2)
      (g := fun _ ↦ cvarCost P α (J t) (xStar t.val)) havg_int (integrable_const _),
    integral_sub (f := fPlus) (g := fun _ ↦ cvarCost P α (J t) (xStar t.val))
      (hint_plus t) (integrable_const _),
    integral_div (μ := ℙ₂) (2 : ℝ) (fun w ↦ fPlus w + fMinus w),
    integral_add (f := fPlus) (g := fMinus) (hint_plus t) (hint_minus t)]
  suffices hslot : (∫ w, fMinus w ∂ℙ₂) = ∫ w, fPlus w ∂ℙ₂ by rw [hslot]; ring
  cases T with
  | zero => exact t.elim0
  | succ N =>
    let ν : ∀ s : Fin (N + 1), Measure (twoPointSlotSpace d Ξ (m s)) := fun s ↦
      μS.prod ((Measure.pi fun _ : Fin (m s) ↦ P).prod (Measure.pi fun _ : Fin (m s) ↦ P))
    have : ∀ s, IsProbabilityMeasure (ν s) := fun s ↦ inferInstance
    let μRest := Measure.pi fun j : Fin N ↦ ν (t.succAbove j)
    let αSlot : Fin (N + 1) → Type _ := fun s ↦ twoPointSlotSpace d Ξ (m s)
    let e := (MeasurableEquiv.piFinSuccAbove αSlot t).symm
    have hℙ₂ : ℙ₂ = Measure.pi ν := by simp [ℙ₂, twoPointProductMeasure_def, ν, μS, E]
    have he_mp : MeasurePreserving e ((ν t).prod μRest) ℙ₂ := by
      rw [hℙ₂]; exact (measurePreserving_piFinSuccAbove ν t).symm
    obtain ⟨z₀, _⟩ : (Set.univ : Set (twoPointSlotSpace d Ξ (m t))).Nonempty :=
      nonempty_of_measure_ne_zero (by simp : (ν t) Set.univ ≠ 0)
    let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
      Subtype.map negE fun u hu ↦ by simpa using hu
    rw [← he_mp.integral_comp' (g := fMinus), ← he_mp.integral_comp' (g := fPlus)]
    dsimp only [fMinus, fPlus]
    have hint_m_e : Integrable (fun x : αSlot t × ((j : Fin N) → αSlot (t.succAbove j)) ↦
        cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J
          (fun s ↦ (e x s).1) (fun s ↦ (e x s).2.1) (fun s ↦ (e x s).2.2) t))
        ((ν t).prod μRest) := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr (hint_minus t)
    have hint_p_e : Integrable (fun x : αSlot t × ((j : Fin N) → αSlot (t.succAbove j)) ↦
        cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J
          (fun s ↦ (e x s).1) (fun s ↦ (e x s).2.1) (fun s ↦ (e x s).2.2) t))
        ((ν t).prod μRest) := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr (hint_plus t)
    rw [integral_prod_symm _ hint_m_e, integral_prod_symm _ hint_p_e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun rest ↦ ?_)
    let xBase := twoPointIterate X r δ α η x₀ m delays J
      (fun s ↦ (e (z₀, rest) s).1) (fun s ↦ (e (z₀, rest) s).2.1)
      (fun s ↦ (e (z₀, rest) s).2.2) t.val
    have hxBase_mem : xBase ∈ shrunkenSet X r δ :=
      twoPointIterate_mem_shrunkenSet hX_cl hX_conv hball hr hx₀ m delays J _ _ _ t.isLt.le
    have hx_inv (z : twoPointSlotSpace d Ξ (m t)) : twoPointIterate X r δ α η x₀ m delays J
        (fun s ↦ (e (z, rest) s).1) (fun s ↦ (e (z, rest) s).2.1)
        (fun s ↦ (e (z, rest) s).2.2) t.val = xBase := by
      obtain ⟨hu_eq, h1_eq, h2_eq⟩ := twoPointSample_piFinSuccAbove_update t z z₀ rest
      rw [hu_eq, h1_eq, h2_eq]
      exact twoPointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ _ t z.1 z.2.1 z.2.2
        (Nat.le_add_right _ _) t.isLt.le
    have heval_t (z : twoPointSlotSpace d Ξ (m t)) : (e (z, rest) t).1 = z.1 :=
      congrArg (fun p ↦ p.1.1)
        ((MeasurableEquiv.piFinSuccAbove αSlot t).apply_symm_apply (z, rest))
    have hcp : Continuous (fun u₀ : Metric.sphere (0 : E) 1 ↦
        cvarCost P α (J t) (xBase + δ • (u₀ : E))) :=
      (hC_lip t).continuousOn.comp_continuous
        ((continuous_subtype_val.const_smul δ).const_add xBase)
        fun u₀ ↦ add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hxBase_mem
          (norm_eq_of_mem_sphere u₀).le
    have hcm : Continuous (fun u₀ : Metric.sphere (0 : E) 1 ↦
        cvarCost P α (J t) (xBase - δ • (u₀ : E))) :=
      (hC_lip t).continuousOn.comp_continuous
        (continuous_const.sub (continuous_subtype_val.const_smul δ))
        fun u₀ ↦ sub_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hxBase_mem
          (norm_eq_of_mem_sphere u₀).le
    simp_rw [twoPointPlayedMinus_def, twoPointPlayedPlus_def, hx_inv, heval_t]
    have hint_p : Integrable (fun z : twoPointSlotSpace d Ξ (m t) ↦
        cvarCost P α (J t) (xBase + δ • (z.1 : E))) (ν t) :=
      (integrable_const (μ := ν t) U).mono'
        (hcp.measurable.comp measurable_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact hC_bound t _ (add_smul_mem_of_mem_shrunkenSet hX_conv hball
            hr hδ0 hδr hxBase_mem (norm_eq_of_mem_sphere z.1).le))
    have hint_m : Integrable (fun z : twoPointSlotSpace d Ξ (m t) ↦
        cvarCost P α (J t) (xBase - δ • (z.1 : E))) (ν t) :=
      (integrable_const (μ := ν t) U).mono'
        (hcm.measurable.comp measurable_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact hC_bound t _ (sub_smul_mem_of_mem_shrunkenSet hX_conv hball
            hr hδ0 hδr hxBase_mem (norm_eq_of_mem_sphere z.1).le))
    dsimp only [ν] at hint_p hint_m ⊢
    rw [integral_prod _ hint_m, integral_prod _ hint_p]
    simp only [integral_const, probReal_univ, one_smul]
    have hmap := integral_map (μ := μS) (φ := negS)
      (negE.continuous.subtype_map _).measurable.aemeasurable hcp.aestronglyMeasurable
    rw [negE.map_uniformSphereMeasure] at hmap; rw [hmap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ ↦ ?_)
    have hcoe : ((negS u₀ : Metric.sphere (0 : E) 1) : E) = -(u₀ : E) := rfl
    dsimp only; rw [hcoe, smul_neg, sub_eq_add_neg]

end AntitheticSymmetry

/-! ### 2. Finite-Sample Expected and High-Probability Dynamic Regret Bounds -/

section FiniteSampleBounds

/-- Finite-sample expected dynamic regret bound for Algorithm 2 (`arXiv:2409.16866v3`). -/
theorem twoPoint_expectedDynamicRegret_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (m t) → Ξ}
    (hd : 1 ≤ d) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hη : 0 < η) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hx₀ : x₀ ∈ shrunkenSet X r δ)
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (fun ω ↦ u ω t))
    (hu_law : ∀ t, μ.map (fun ω ↦ u ω t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ₁_meas : ∀ t i, Measurable (fun ω ↦ ξ₁ ω t i))
    (hξ₁_law : ∀ t i, μ.map (fun ω ↦ ξ₁ ω t i) = P)
    (hξ₁_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₁ ω t i) μ)
    (hξ₂_meas : ∀ t i, Measurable (fun ω ↦ ξ₂ ω t i))
    (hξ₂_law : ∀ t i, μ.map (fun ω ↦ ξ₂ ω t i) = P)
    (hξ₂_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₂ ω t i) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.IndepFun (fun ω ↦ ξ₁ ω t) (fun ω ↦ ξ₂ ω t) μ)
    (hu_batch_indep : ∀ t,
      ProbabilityTheory.IndepFun (fun ω ↦ u ω t) (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) μ)
    (hslot_indep :
      ProbabilityTheory.iIndepFun (fun t ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) μ) :
    ∫ ω, twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (u ω) (ξ₁ ω) (ξ₂ ω) ∂μ ≤
      (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) +
      2 * U * (dBar : ℝ) +
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
      ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
        Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
          ∑ t : Fin T, (64 * U ^ 2 / α) / Real.sqrt (m t : ℝ)) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
        (2 * η) +
      η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) +
      ∑ t : Fin T,
        (8 * (d : ℝ) * U * D_x / (α * δ) +
          16 * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) / Real.sqrt (m t : ℝ) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let ℙ₂ := twoPointProductMeasure d P m
  have : IsProbabilityMeasure ℙ₂ := isProbabilityMeasure_twoPointProductMeasure hd P m
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hcum_nn : 0 ≤ cumulativeDelay delays := cumulativeDelay_nonneg delays
  obtain ⟨hΦ_meas_raw, hΦ_map_raw⟩ := twoPointSampleMap_eq hd hu_meas hu_law hξ₁_meas hξ₁_law
    hξ₁_indep hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep hu_batch_indep hslot_indep
  let Φ : Ω → twoPointSampleSpace d T Ξ m := fun ω t ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))
  have hΦ_meas : Measurable Φ := hΦ_meas_raw
  have hΦ_map : μ.map Φ = ℙ₂ := hΦ_map_raw
  let regProd : twoPointSampleSpace d T Ξ m → ℝ := fun w ↦
    twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)
  have hreg_meas : Measurable regProd := measurable_twoPointDynamicRegret_prod hX_cl hX_conv hball
    hr hδ0.le hδr hα hU hx₀ m delays xStar hJ_meas hJ_bound hJ_lip
  have hmap_eq : (∫ ω, twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (u ω) (ξ₁ ω) (ξ₂ ω) ∂μ) = ∫ w, regProd w ∂ℙ₂ := by
    change (∫ ω, regProd (Φ ω) ∂μ) = ∫ w, regProd w ∂ℙ₂
    rw [← hΦ_map, integral_map hΦ_meas.aemeasurable hreg_meas.aestronglyMeasurable]
  rw [hmap_eq]
  have hm_all := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr
    hα hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  let err : Fin T → twoPointSampleSpace d T Ξ m → ℝ := fun t w ↦
    twoPointSlotError P X r δ α η x₀ m delays J
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t
  have herr_nn (t : Fin T) (w) : 0 ≤ err t w :=
    twoPointSlotError_nonneg P X r δ α η x₀ m delays J _ _ _ t
  have herr_le (t : Fin T) (w) : err t w ≤ 4 * U :=
    twoPointSlotError_le_four_mul hX_cl hX_conv hball hr hδ0.le hδr hα hU hx₀ m delays hm_pos
      hJ_meas hJ_bound _ _ _ t
  have herr_int (t : Fin T) : Integrable (err t) ℙ₂ :=
    Integrable.of_bound (hm_all.2.2.2.2.2.2 t).aestronglyMeasurable (4 * U)
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (herr_nn t w)]; exact herr_le t w)
  have herr_sq_int (t : Fin T) : Integrable (fun w ↦ err t w ^ 2) ℙ₂ :=
    Integrable.of_bound ((hm_all.2.2.2.2.2.2 t).pow_const 2).aestronglyMeasurable ((4 * U) ^ 2)
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (herr_nn t w) (herr_le t w) 2)
  have hsqrt_err_int : Integrable (fun w ↦ Real.sqrt (∑ t : Fin T, err t w ^ 2)) ℙ₂ := by
    refine Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun t _ ↦
        (hm_all.2.2.2.2.2.2 t).pow_const 2).sqrt).aestronglyMeasurable
      (Real.sqrt ((T : ℝ) * (4 * U) ^ 2))
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ t : Fin T, err t w ^ 2
        ≤ ∑ _t : Fin T, (4 * U) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (herr_nn t w) (herr_le t w) 2
      _ = (T : ℝ) * (4 * U) ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmart_int : Integrable (fun w : twoPointSampleSpace d T Ξ m ↦
      ∑ τ : Fin (totalArrivals delays), twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w)
      ℙ₂ := by
    refine integrable_finsetSum Finset.univ fun τ _ ↦ ?_
    have hmb := twoPointMartTerm_meas_bdd_zero (P := P) (η := η) hd hX_cl hX_conv hball hr hδ0 hδr
      hα hU hD_x hx₀ m delays hJ_meas hJ_bound hJ_lip hxStar τ
    exact Integrable.of_bound hmb.1.aestronglyMeasurable ((1 + (d : ℝ)) * (L₀ : ℝ) * D_x)
      (Filter.Eventually.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hmb.2.1 w)
  have hreg_int : Integrable regProd ℙ₂ :=
    Integrable.of_bound hreg_meas.aestronglyMeasurable ((2 * U) * (T : ℝ))
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs]
        exact abs_twoPointDynamicRegret_le (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr
          hα hU hx₀ m delays hxStar hJ_meas hJ_bound _ _ _)
  let detConst : ℝ :=
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) +
    2 * U * (dBar : ℝ) +
    (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
    (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) / (2 * η) +
    η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ)
  let csCoeff : ℝ := ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
    Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays)
  let linCoeff : ℝ := (d : ℝ) * D_x / (2 * δ)
  let quadCoeff : ℝ := η * (d : ℝ) ^ 2 / (4 * δ ^ 2)
  let rhsProd : twoPointSampleSpace d T Ξ m → ℝ := fun w ↦
    detConst + csCoeff * Real.sqrt (∑ t : Fin T, err t w ^ 2) +
      (∑ t : Fin T, linCoeff * err t w) + (∑ t : Fin T, quadCoeff * err t w ^ 2) +
      ∑ τ : Fin (totalArrivals delays), twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w
  have hcs_int : Integrable (fun w ↦ csCoeff * Real.sqrt (∑ t : Fin T, err t w ^ 2)) ℙ₂ :=
    hsqrt_err_int.const_mul csCoeff
  have hlin_int : Integrable (fun w ↦ ∑ t : Fin T, linCoeff * err t w) ℙ₂ :=
    integrable_finsetSum Finset.univ fun t _ ↦ (herr_int t).const_mul _
  have hquad_int : Integrable (fun w ↦ ∑ t : Fin T, quadCoeff * err t w ^ 2) ℙ₂ :=
    integrable_finsetSum Finset.univ fun t _ ↦ (herr_sq_int t).const_mul _
  have hdet_cs_int : Integrable
      (fun w ↦ detConst + csCoeff * Real.sqrt (∑ t : Fin T, err t w ^ 2)) ℙ₂ :=
    (integrable_const detConst).add hcs_int
  have hdet_lin_int : Integrable
      (fun w ↦ detConst + csCoeff * Real.sqrt (∑ t : Fin T, err t w ^ 2) +
        ∑ t : Fin T, linCoeff * err t w) ℙ₂ :=
    hdet_cs_int.add hlin_int
  have hdet_quad_int : Integrable
      (fun w ↦ detConst + csCoeff * Real.sqrt (∑ t : Fin T, err t w ^ 2) +
        ∑ t : Fin T, linCoeff * err t w + ∑ t : Fin T, quadCoeff * err t w ^ 2) ℙ₂ :=
    hdet_lin_int.add hquad_int
  have hrhs_int : Integrable rhsProd ℙ₂ := hdet_quad_int.add hmart_int
  have hpt : ∀ w, regProd w ≤ rhsProd w := fun w ↦ by
    have hdet := twoPointDynamicRegret_le_deterministic (P := P) hd hX_cl hX_conv hball hr hδ0 hδr
      hη hD_x hα hU hx₀ m hd_le hJ_meas hJ_bound hJ_conv hJ_lip hxStar
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)
    have hsum_lin := sum_virtualToReal_le_univ delays (fun t ↦ herr_nn t w)
    have hsum_sq := sum_virtualToReal_le_univ delays (fun t ↦ sq_nonneg (err t w))
    have hcs_pt : ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
          Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
            ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2) ≤
        csCoeff * Real.sqrt (∑ t : Fin T, err t w ^ 2) := by
      have hsq_le : Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
            ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2) ≤
          Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays) *
            Real.sqrt (∑ t : Fin T, err t w ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
      exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by
        dsimp only [csCoeff]; ring)
    have hmart_eq : twoPointMartingaleSum P X r δ α η x₀ m delays J xStar
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) =
        ∑ τ : Fin (totalArrivals delays),
          twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w := by
      rw [twoPointMartingaleSum_apply]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [twoPointMartTerm_apply, twoPointSlotGrad_def]
    have hlin_mul : (linCoeff * ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w) ≤
        ∑ t : Fin T, linCoeff * err t w := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_lin (by positivity)
    have hquad_mul : (quadCoeff *
          ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2) ≤
        ∑ t : Fin T, quadCoeff * err t w ^ 2 := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    dsimp only [regProd, rhsProd, detConst, linCoeff, quadCoeff]
    change twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) ≤ _ at hdet
    dsimp only [err] at hcs_pt hlin_mul hquad_mul
    rw [hmart_eq] at hdet; linarith
  refine (integral_mono hreg_int hrhs_int hpt).trans ?_
  change (∫ w, detConst + csCoeff * Real.sqrt (∑ t : Fin T, err t w ^ 2) +
      ∑ t : Fin T, linCoeff * err t w + ∑ t : Fin T, quadCoeff * err t w ^ 2 +
      ∑ τ : Fin (totalArrivals delays),
        twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w ∂ℙ₂) ≤ _
  rw [integral_add hdet_quad_int hmart_int, integral_add hdet_lin_int hquad_int,
    integral_add hdet_cs_int hlin_int, integral_add (integrable_const detConst) hcs_int,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_twoPointMartingale_prod_eq_zero (P := P) (η := η) hd hX_conv hX_cl hball hr hδ0 hδr
      hα hU hD_x hx₀ m delays hxStar hJ_meas hJ_bound hJ_lip, add_zero,
    integral_finsetSum Finset.univ fun t _ ↦ (herr_int t).const_mul _,
    integral_finsetSum Finset.univ fun t _ ↦ (herr_sq_int t).const_mul _]
  have hcs_bound : csCoeff * (∫ w, Real.sqrt (∑ t : Fin T, err t w ^ 2) ∂ℙ₂) ≤
      ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
        Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
          ∑ t : Fin T, (64 * U ^ 2 / α) / Real.sqrt (m t : ℝ)) := by
    have hsqrt_int := integral_sqrt_sum_sq_twoPointSlotError_prod_le (P := P) (η := η) (m := m)
      (delays := delays) hd hX_conv hX_cl hball hr hδ0 hδr hα hU hx₀ hm_pos hJ_meas hJ_bound
      hJ_lip
    have hcs_nn : 0 ≤ csCoeff := by dsimp only [csCoeff]; positivity
    exact (mul_le_mul_of_nonneg_left hsqrt_int hcs_nn).trans_eq (by
      dsimp only [csCoeff]; rw [mul_assoc, ← Real.sqrt_mul (by positivity)])
  have hsum_bound : (∑ t : Fin T, ∫ w, linCoeff * err t w ∂ℙ₂) +
        ∑ t : Fin T, ∫ w, quadCoeff * err t w ^ 2 ∂ℙ₂ ≤
      ∑ t : Fin T, (8 * (d : ℝ) * U * D_x / (α * δ) +
        16 * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) / Real.sqrt (m t : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    have h1 := integral_twoPointSlotError_prod_le (P := P) (η := η) (m := m) (delays := delays)
      hd hX_conv hX_cl hball hr hδ0 hδr hα hU hx₀ hm_pos hJ_meas hJ_bound hJ_lip t
    have h2 := integral_sq_twoPointSlotError_prod_le (P := P) (η := η) (m := m) (delays := delays)
      hd hX_conv hX_cl hball hr hδ0 hδr hα hU hx₀ hm_pos hJ_meas hJ_bound hJ_lip t
    have hlin_nn : 0 ≤ linCoeff := by dsimp only [linCoeff]; positivity
    have hquad_nn : 0 ≤ quadCoeff := by dsimp only [quadCoeff]; positivity
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 hlin_nn)
      (mul_le_mul_of_nonneg_left h2 hquad_nn)).trans_eq (by dsimp only [linCoeff, quadCoeff]; ring)
  dsimp only [detConst]; linarith [hcs_bound, hsum_bound]

/-- Finite-sample high-probability dynamic regret bound for Algorithm 2 (`≥ 1 - γ` confidence
for `γ ∈ (0, 1]`, `arXiv:2409.16866v3`). -/
theorem twoPoint_dynamicRegret_highProb_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (m t) → Ξ}
    (hd : 1 ≤ d) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) (hη : 0 < η) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 ≤ c)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hxStar : ∀ t < T, xStar t ∈ X)
    (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (fun ω ↦ u ω t))
    (hu_law : ∀ t, μ.map (fun ω ↦ u ω t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ₁_meas : ∀ t i, Measurable (fun ω ↦ ξ₁ ω t i))
    (hξ₁_law : ∀ t i, μ.map (fun ω ↦ ξ₁ ω t i) = P)
    (hξ₁_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₁ ω t i) μ)
    (hξ₂_meas : ∀ t i, Measurable (fun ω ↦ ξ₂ ω t i))
    (hξ₂_law : ∀ t i, μ.map (fun ω ↦ ξ₂ ω t i) = P)
    (hξ₂_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₂ ω t i) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.IndepFun (fun ω ↦ ξ₁ ω t) (fun ω ↦ ξ₂ ω t) μ)
    (hu_batch_indep : ∀ t,
      ProbabilityTheory.IndepFun (fun ω ↦ u ω t) (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) μ)
    (hslot_indep :
      ProbabilityTheory.iIndepFun (fun t ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) μ) :
    1 - γ ≤ μ.real {ω |
      twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
          (u ω) (ξ₁ ω) (ξ₂ ω) ≤
        (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) +
        2 * U * (dBar : ℝ) +
        (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
        (18 * (L₀ : ℝ) * (d : ℝ) * U / α) * (η / δ) *
          Real.sqrt (c * (dBar : ℝ) * cumulativeDelay delays * Real.log (8 * (T : ℝ) / γ)) *
          (T : ℝ) ^ ((2 - a) / 4) +
        (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
          (2 * η) +
        η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) +
        (18 * c * (d : ℝ) * U * D_x / (α * δ) +
          36 * c * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) *
          Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
        (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ))} := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let ℙ₂ := twoPointProductMeasure d P m
  have : IsProbabilityMeasure ℙ₂ := isProbabilityMeasure_twoPointProductMeasure hd P m
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hcum_nn : 0 ≤ cumulativeDelay delays := cumulativeDelay_nonneg delays
  obtain ⟨hΦ_meas, hΦ_map⟩ := twoPointSampleMap_eq hd hu_meas hu_law hξ₁_meas hξ₁_law
    hξ₁_indep hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep hu_batch_indep hslot_indep
  let Φ : Ω → twoPointSampleSpace d T Ξ m := fun ω t ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))
  set B : ℝ := _
  have hreg_meas := measurable_twoPointDynamicRegret_prod (P := P) (η := η) hX_cl hX_conv hball hr
    hδ0.le hδr hα hU hx₀ m delays xStar hJ_meas hJ_bound hJ_lip
  let badProd : Set (twoPointSampleSpace d T Ξ m) :=
    {w | B < twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)}
  have hbad_meas : MeasurableSet badProd := measurableSet_lt measurable_const hreg_meas
  have hreal_eq : μ.real {ω | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (u ω) (ξ₁ ω) (ξ₂ ω) ≤ B} = 1 - ℙ₂.real badProd := by
    let goodProd : Set (twoPointSampleSpace d T Ξ m) :=
      {w | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) ≤ B}
    have hgood_meas : MeasurableSet goodProd := measurableSet_le hreg_meas measurable_const
    have hcompl : goodProd = badProdᶜ := by ext w; simp [goodProd, badProd, not_lt]
    rw [show {ω | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar (u ω) (ξ₁ ω) (ξ₂ ω) ≤ B} =
        Φ ⁻¹' goodProd from rfl, measureReal_def, ← Measure.map_apply hΦ_meas hgood_meas, hΦ_map,
      ← measureReal_def, hcompl, measureReal_compl hbad_meas, probReal_univ]
  rw [hreal_eq]
  suffices hbad_le : ℙ₂.real badProd ≤ γ by linarith
  cases T with
  | zero =>
    have hB_nn : 0 ≤ B := by
      dsimp only [B]; have hα_pos := hα.1; have hPT := comparatorPathLength_nonneg 0 xStar
      positivity
    have hempty : badProd = ∅ := Set.eq_empty_of_forall_notMem fun w hw ↦ by
      have h0 : twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
          (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) = 0 := by
        simp [twoPointDynamicRegret_def]
      change B < _ at hw; linarith
    rw [hempty, measureReal_empty]; exact hγ.1.le
  | succ N =>
    have hT_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    let thr (t : Fin (N + 1)) : ℝ :=
      (36 * U / α) * Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))
    let err (t : Fin (N + 1)) (w : twoPointSampleSpace d (N + 1) Ξ m) : ℝ :=
      twoPointSlotError P X r δ α η x₀ m delays J
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) t
    let Eks : Set (twoPointSampleSpace d (N + 1) Ξ m) :=
      {w | ∃ t : Fin (N + 1), thr t < err t w}
    let Emart : Set (twoPointSampleSpace d (N + 1) Ξ m) :=
      {w | (1 + (d : ℝ)) * (L₀ : ℝ) * D_x *
          Real.sqrt (2 * ((N + 1 : ℕ) : ℝ) * Real.log (2 / γ)) <
        ∑ τ : Fin (totalArrivals delays),
          twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w}
    have hlog_nn : 0 ≤ Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) :=
      Real.log_nonneg ((one_le_div hγ.1).mpr (by nlinarith [hγ.2, hT_ge1]))
    have hsub : badProd ⊆ Eks ∪ Emart := by
      intro w hw; by_contra hmem
      simp only [Set.mem_union, Eks, Emart, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hmem
      have hks_le (t : Fin (N + 1)) : err t w ≤ thr t := hmem.1 t
      have hmart_le := hmem.2
      have hdet := twoPointDynamicRegret_le_deterministic (P := P) hd hX_cl hX_conv hball hr hδ0
        hδr hη hD_x hα hU hx₀ m hd_le hJ_meas hJ_bound hJ_conv hJ_lip hxStar
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)
      have herr_nn (t : Fin (N + 1)) : 0 ≤ err t w :=
        twoPointSlotError_nonneg P X r δ α η x₀ m delays J _ _ _ t
      have herr_four (t : Fin (N + 1)) : err t w ≤ 4 * U :=
        twoPointSlotError_le_four_mul hX_cl hX_conv hball hr hδ0.le hδr hα hU hx₀ m delays hm_pos
          hJ_meas hJ_bound _ _ _ t
      have hthr_sum : (∑ t : Fin (N + 1), thr t) ≤
          (36 * c * U / α) * Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) := by
        have hsplit : (∑ t : Fin (N + 1), thr t) = (36 * U / α) *
            Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ∑ t : Fin (N + 1), 1 / Real.sqrt (m t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [thr]
          rw [show Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)) =
              (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) / (m t : ℝ) by ring,
            Real.sqrt_div (div_nonneg hlog_nn zero_le_two), one_div, div_eq_mul_inv]; ring
        rw [hsplit]; have hα_pos := hα.1
        exact (mul_le_mul_of_nonneg_left hsamp (by positivity)).trans_eq (by ring)
      have herr_sum : (∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w) ≤
          (36 * c * U / α) * Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) :=
        ((sum_virtualToReal_le_univ delays herr_nn).trans
          (Finset.sum_le_sum fun t _ ↦ hks_le t)).trans hthr_sum
      have herr_sq_sum_lin : (∑ τ : Fin (totalArrivals delays),
          err (virtualToReal delays τ) w ^ 2) ≤
          (144 * c * U ^ 2 / α) * Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) := by
        calc ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2
            ≤ ∑ t : Fin (N + 1), err t w ^ 2 :=
              sum_virtualToReal_le_univ delays fun t ↦ sq_nonneg (err t w)
          _ ≤ ∑ t : Fin (N + 1), (4 * U) * thr t := Finset.sum_le_sum fun t _ ↦ by
              rw [sq]; exact (mul_le_mul_of_nonneg_right (herr_four t) (herr_nn t)).trans
                (mul_le_mul_of_nonneg_left (hks_le t) (by positivity))
          _ ≤ _ := by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hthr_sum
              (by positivity)).trans_eq (by ring)
      have herr_sq_sum_cs : (∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2) ≤
          (36 * U / α) ^ 2 * (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            c * ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) := by
        have hinv_m (t : Fin (N + 1)) : 1 / (m t : ℝ) ≤ 1 / Real.sqrt (m t : ℝ) := by
          have hm_ge1 : (1 : ℝ) ≤ (m t : ℝ) := by exact_mod_cast hm_pos t
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
            ((Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩)
        have hthr_sq_sum : (∑ t : Fin (N + 1), thr t ^ 2) ≤
            (36 * U / α) ^ 2 * (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
              c * ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) := by
          have hsplit2 : (∑ t : Fin (N + 1), thr t ^ 2) =
              (36 * U / α) ^ 2 * (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
                ∑ t : Fin (N + 1), 1 / (m t : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hm_r : 0 < (m t : ℝ) := Nat.cast_pos.mpr (hm_pos t)
            dsimp only [thr]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; ring
          rw [hsplit2]
          exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun t _ ↦ hinv_m t).trans hsamp)
            (by positivity)).trans_eq (by ring)
        exact ((sum_virtualToReal_le_univ delays fun t ↦ sq_nonneg (err t w)).trans
          (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (herr_nn t) (hks_le t) 2)).trans
          hthr_sq_sum
      have hcs_term : ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
            Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
              ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2) ≤
          (18 * (L₀ : ℝ) * (d : ℝ) * U / α) * (η / δ) *
            Real.sqrt (c * (dBar : ℝ) * cumulativeDelay delays *
              Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ)) *
            ((N + 1 : ℕ) : ℝ) ^ ((2 - a) / 4) := by
        have hα_pos := hα.1
        have hrad_le : 2 * (dBar : ℝ) * cumulativeDelay delays *
              ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2 ≤
            (36 * U / α) ^ 2 * (c * (dBar : ℝ) * cumulativeDelay delays *
              Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ)) * ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) :=
          (mul_le_mul_of_nonneg_left herr_sq_sum_cs
            (by positivity : 0 ≤ 2 * (dBar : ℝ) * cumulativeDelay delays)).trans_eq (by ring)
        have hsqrt_eq : Real.sqrt ((36 * U / α) ^ 2 * (c * (dBar : ℝ) * cumulativeDelay delays *
              Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ)) * ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2)) =
            (36 * U / α) * Real.sqrt (c * (dBar : ℝ) * cumulativeDelay delays *
              Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ)) * ((N + 1 : ℕ) : ℝ) ^ ((2 - a) / 4) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity),
            show Real.sqrt (((N + 1 : ℕ) : ℝ) ^ (1 - a / 2)) = ((N + 1 : ℕ) : ℝ) ^ ((2 - a) / 4)
              by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),
                show (1 - a / 2) * (1 / 2 : ℝ) = (2 - a) / 4 by ring]]
        exact (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hrad_le).trans_eq hsqrt_eq) (by positivity)).trans_eq (by ring)
      have hmart_eq : twoPointMartingaleSum P X r δ α η x₀ m delays J xStar
            (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2) =
          ∑ τ : Fin (totalArrivals delays),
            twoPointMartTerm P X r δ α η x₀ m delays J xStar τ w := by
        rw [twoPointMartingaleSum_apply]
        exact Finset.sum_congr rfl fun τ _ ↦ by rw [twoPointMartTerm_apply, twoPointSlotGrad_def]
      have hlin : ((d : ℝ) * D_x / (2 * δ)) *
            ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ≤
          (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
            Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) :=
        (mul_le_mul_of_nonneg_left herr_sum (by positivity)).trans_eq (by ring)
      have hquad : (η * (d : ℝ) ^ 2 / (4 * δ ^ 2)) *
            ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) w ^ 2 ≤
          (36 * c * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) *
            Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) :=
        (mul_le_mul_of_nonneg_left herr_sq_sum_lin (by positivity)).trans_eq (by ring)
      change B < _ at hw; dsimp only [err, B] at hw hcs_term hlin hquad hmart_le
      rw [hmart_eq] at hdet; linarith
    have hks_tail := measureReal_ks_twoPoint_exists_prod_le (P := P) (η := η) (delays := delays) hd
      hX_conv hX_cl hball hr hδ0 hδr hα hU hγ hx₀ hm_pos hJ_meas hJ_bound hJ_lip
    have hmart_tail := measureReal_twoPointMartingale_prod_ge_le (P := P) (η := η) (m := m)
      (delays := delays) hd hX_conv hX_cl hball hr hδ0 hδr hα hU hD_x hγ hx₀ hxStar hJ_meas
      hJ_bound hJ_lip
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

end FiniteSampleBounds

/-! ### 3. Tuned High-Probability Dynamic Regret Rates (Theorem 2) -/

section TunedRatesTheorem2

/-- Problem-dependent constant factor in Theorem 2 (`arXiv:2409.16866v3`), depending only on `d`,
`r`, `α`, `U`, `L₀`, `D_x`, and `c` (independent of `T`, `D_T`, `dBar`, `P_T`, `a`, and `γ`). -/
def twoPointRegretConst (d : ℕ) (r α U : ℝ) (L₀ : ℝ≥0) (D_x c : ℝ) : ℝ :=
  (3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
    18 * Real.sqrt c * (L₀ : ℝ) * (d : ℝ) * U / α +
    (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 +
    18 * c * (d : ℝ) * U * D_x / α +
    36 * c * (d : ℝ) ^ 2 * U ^ 2 / α +
    2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x

lemma twoPointRegretConst_def (d : ℕ) (r α U : ℝ) (L₀ : ℝ≥0) (D_x c : ℝ) :
    twoPointRegretConst d r α U L₀ D_x c =
      (3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
        18 * Real.sqrt c * (L₀ : ℝ) * (d : ℝ) * U / α +
        (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 +
        18 * c * (d : ℝ) * U * D_x / α +
        36 * c * (d : ℝ) ^ 2 * U ^ 2 / α +
        2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x := by
  rfl

/-- Logarithmic confidence-factor bounds relating `√(log(8 T / γ) / 2)`, `√(log(8 T / γ))`, and
`√(2 log(2 / γ))` to `1 + √(log(8 T / γ))` when `1 ≤ T` and `γ ∈ (0, 1]`. -/
lemma sqrt_log_eight_le {T : ℕ} {γ : ℝ} (hT1 : 1 ≤ T) (hγ : γ ∈ Set.Ioc 0 1) :
    0 ≤ Real.log (8 * (T : ℝ) / γ) ∧
    Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) ≤ 1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ)) ∧
    Real.sqrt (Real.log (8 * (T : ℝ) / γ)) ≤ 1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ)) ∧
    Real.sqrt (2 * Real.log (2 / γ)) ≤ 2 * (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) := by
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hlog8 : 0 ≤ Real.log (8 * (T : ℝ) / γ) :=
    Real.log_nonneg ((one_le_div hγ.1).mpr (by nlinarith [hγ.2, hT_ge1]))
  have h1 : Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) ≤
      1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ)) :=
    (Real.sqrt_le_sqrt (half_le_self hlog8)).trans (by linarith)
  have h2 : Real.sqrt (Real.log (8 * (T : ℝ) / γ)) ≤
      1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ)) := by linarith
  have hlog28 : Real.log (2 / γ) ≤ Real.log (8 * (T : ℝ) / γ) :=
    Real.log_le_log (div_pos zero_lt_two hγ.1)
      (div_le_div_of_nonneg_right (by linarith [hT_ge1]) hγ.1.le)
  have h3 : Real.sqrt (2 * Real.log (2 / γ)) ≤
      2 * (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    calc Real.sqrt (2 * Real.log (2 / γ))
        = Real.sqrt 2 * Real.sqrt (Real.log (2 / γ)) := Real.sqrt_mul zero_le_two _
      _ ≤ 2 * Real.sqrt (Real.log (8 * (T : ℝ) / γ)) :=
          mul_le_mul hsq2 (Real.sqrt_le_sqrt hlog28) (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 2 * (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) := by linarith
  exact ⟨hlog8, h1, h2, h3⟩

private lemma twoPoint_rate_eta_T_le {T dBar : ℕ} (hT1 : 1 ≤ T) {a D S : ℝ}
    (hD_nn : 0 ≤ D) (hS_pos : 0 < S) :
    ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S * (T : ℝ) ≤
      ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hT_half_le_TD : (T : ℝ) ^ (1 / 2 : ℝ) ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hT_pos.le (by linarith) (by norm_num)
  have hTD_neg : ((T : ℝ) + D) ^ (-1 / 2 : ℝ) ≤ (T : ℝ) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (by norm_num)
  have h1 : ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S * (T : ℝ) ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S := by
    calc ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S * (T : ℝ)
        ≤ ((T : ℝ) ^ (-1 / 2 : ℝ) * (T : ℝ)) * S :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hTD_neg hT_pos.le) hS_pos.le).trans_eq' (by ring)
      _ = (T : ℝ) ^ (1 / 2 : ℝ) * S := by
          nth_rw 2 [← Real.rpow_one (T : ℝ)]
          rw [← Real.rpow_add hT_pos, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      _ ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S := mul_le_mul_of_nonneg_right hT_half_le_TD hS_pos.le
  have hT_1ma4_nn : 0 ≤ (T : ℝ) ^ (1 - a / 4) := Real.rpow_nonneg hT_pos.le _
  have hdBar_nn : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg dBar
  rw [add_mul]
  linarith only [h1, mul_nonneg hT_1ma4_nn hS_pos.le, hdBar_nn]

private lemma twoPoint_rate_det_le {d T dBar : ℕ} (hT1 : 1 ≤ T)
    {r U D_x a D P_T S : ℝ} {L₀ : ℝ≥0}
    (hU : 0 ≤ U) (hD_x_nn : 0 ≤ D_x) (hr : 0 < r) (hD_nn : 0 ≤ D)
    (hS_ge1 : 1 ≤ S) (hP_le_S : (max 1 (2 * dBar) : ℝ) * P_T ≤ 2 * S ^ 2) :
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    let M : ℝ := ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ)
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * D +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) +
      η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) ≤
      ((3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
        (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) * M := by
  intro δ η M
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hTD_pos : 0 < (T : ℝ) + D := by linarith
  have hS_pos : 0 < S := by linarith
  have hη0 : 0 < η := mul_pos (Real.rpow_pos_of_pos hTD_pos _) hS_pos
  have hT_1ma4_nn : 0 ≤ (T : ℝ) ^ (1 - a / 4) := Real.rpow_nonneg hT_pos.le _
  have hTD_half_nn : 0 ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hTD_pos.le _
  have hdBar_nn : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg dBar
  have hT_1ma4_le_M : (T : ℝ) ^ (1 - a / 4) * S ≤ M := by
    dsimp only [M]; rw [add_mul]; linarith only [mul_nonneg hTD_half_nn hS_pos.le, hdBar_nn]
  have hTD_half_le_M : ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S ≤ M := by
    dsimp only [M]; rw [add_mul]; linarith only [mul_nonneg hT_1ma4_nn hS_pos.le, hdBar_nn]
  have hdBar_le_M : (dBar : ℝ) ≤ M := by
    dsimp only [M]; linarith only [mul_nonneg (add_nonneg hT_1ma4_nn hTD_half_nn) hS_pos.le]
  have hterm1 : (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) ≤ ((3 + D_x / r) * (L₀ : ℝ)) * M := by
    have hδT : δ * (T : ℝ) = (T : ℝ) ^ (1 - a / 4) * S := by
      dsimp only [δ]; rw [mul_assoc, mul_comm S (T : ℝ), ← mul_assoc]
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, show -a / 4 + 1 = 1 - a / 4 by ring]
    have hle := mul_le_mul_of_nonneg_left hT_1ma4_le_M
      (mul_nonneg (add_nonneg (by norm_num : (0 : ℝ) ≤ 3) (div_nonneg hD_x_nn hr.le)) L₀.coe_nonneg)
    simpa [← hδT, mul_assoc, mul_comm, mul_left_comm] using hle
  have hterm2 : 2 * U * (dBar : ℝ) ≤ (2 * U) * M := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdBar_le_M (mul_nonneg zero_le_two hU)
  have hterm3 : (L₀ : ℝ) ^ 2 * (d : ℝ) * η * D ≤ ((L₀ : ℝ) ^ 2 * (d : ℝ)) * M := by
    have h1 : ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * D ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) := by
      calc ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * D
          ≤ ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * ((T : ℝ) + D) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hTD_pos.le _)
        _ = ((T : ℝ) + D) ^ (1 / 2 : ℝ) := by
            nth_rw 2 [← Real.rpow_one ((T : ℝ) + D)]
            rw [← Real.rpow_add hTD_pos, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have hηD : η * D ≤ M :=
      ((mul_le_mul_of_nonneg_right h1 hS_pos.le).trans_eq' (by dsimp only [η]; ring)).trans
        hTD_half_le_M
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left hηD (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg d))
  have hterm5 : (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) ≤
      ((3 * D_x ^ 2 + 4 * D_x) / 2) * M := by
    have h1S2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS_ge1
    have hnum : 3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T ≤
        (3 * D_x ^ 2 + 4 * D_x) * S ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hP_le_S (mul_nonneg zero_le_two hD_x_nn)
      have h1 := mul_le_mul_of_nonneg_left h1S2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg D_x))
      linarith only [hmul, h1]
    have hη_inv : S ^ 2 / η = ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S := by
      dsimp only [η]; rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hTD_pos.le]
      field_simp [hS_pos.ne']
    calc (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η)
        ≤ ((3 * D_x ^ 2 + 4 * D_x) * S ^ 2) / (2 * η) :=
          div_le_div_of_nonneg_right hnum (mul_nonneg zero_le_two hη0.le)
      _ = ((3 * D_x ^ 2 + 4 * D_x) / 2) * (((T : ℝ) + D) ^ (1 / 2 : ℝ) * S) := by
          rw [← hη_inv]; ring
      _ ≤ ((3 * D_x ^ 2 + 4 * D_x) / 2) * M :=
          mul_le_mul_of_nonneg_left hTD_half_le_M
            (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (mul_nonneg (by norm_num) hD_x_nn)) zero_le_two)
  have hterm6 : η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) ≤ ((L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) * M := by
    have hle := mul_le_mul_of_nonneg_left
      (twoPoint_rate_eta_T_le (dBar := dBar) (a := a) hT1 hD_nn hS_pos)
      (mul_nonneg (sq_nonneg (L₀ : ℝ)) (sq_nonneg (d : ℝ)))
    simpa [η, M, mul_assoc, mul_comm, mul_left_comm] using hle
  calc _ ≤ ((3 + D_x / r) * (L₀ : ℝ)) * M + (2 * U) * M + ((L₀ : ℝ) ^ 2 * (d : ℝ)) * M +
        ((3 * D_x ^ 2 + 4 * D_x) / 2) * M + ((L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) * M := by
          linarith only [hterm1, hterm2, hterm3, hterm5, hterm6]
    _ = _ := by ring

private lemma twoPoint_rate_stoch_le {d T dBar : ℕ} (hT1 : 1 ≤ T)
    {α U D_x γ a c D S : ℝ} {L₀ : ℝ≥0}
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hD_x_nn : 0 ≤ D_x)
    (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 ≤ c) (hD_nn : 0 ≤ D)
    (hS_ge1 : 1 ≤ S) (hdBar_le_S2 : (dBar : ℝ) ≤ S ^ 2) :
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    let Lf : ℝ := 1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))
    let M : ℝ := ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ)
    (18 * (L₀ : ℝ) * (d : ℝ) * U / α) * (η / δ) *
        Real.sqrt (c * (dBar : ℝ) * D * Real.log (8 * (T : ℝ) / γ)) * (T : ℝ) ^ ((2 - a) / 4) +
      (18 * c * (d : ℝ) * U * D_x / (α * δ) +
        36 * c * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) *
        Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
      (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      (18 * Real.sqrt c * (L₀ : ℝ) * (d : ℝ) * U / α +
        18 * c * (d : ℝ) * U * D_x / α + 36 * c * (d : ℝ) ^ 2 * U ^ 2 / α +
        2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) * Lf * M := by
  intro δ η Lf M
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hTD_pos : 0 < (T : ℝ) + D := by linarith
  have hS_pos : 0 < S := by linarith
  have hη0 : 0 < η := mul_pos (Real.rpow_pos_of_pos hTD_pos _) hS_pos
  have ⟨_, hsqrt_half_le, hsqrt8_le, hsqrt2_le⟩ := sqrt_log_eight_le hT1 hγ
  have hLf_nn : 0 ≤ Lf := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hT_1ma4_nn : 0 ≤ (T : ℝ) ^ (1 - a / 4) := Real.rpow_nonneg hT_pos.le _
  have hTD_half_nn : 0 ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hTD_pos.le _
  have hdBar_nn : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg dBar
  have hM_nn : 0 ≤ M :=
    add_nonneg (mul_nonneg (add_nonneg hT_1ma4_nn hTD_half_nn) hS_pos.le) hdBar_nn
  have hT_1ma4_le_M : (T : ℝ) ^ (1 - a / 4) * S ≤ M := by
    dsimp only [M]; rw [add_mul]; linarith only [mul_nonneg hTD_half_nn hS_pos.le, hdBar_nn]
  have hTD_half_le_M : ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S ≤ M := by
    dsimp only [M]; rw [add_mul]; linarith only [mul_nonneg hT_1ma4_nn hS_pos.le, hdBar_nn]
  have h1S : 1 / S ≤ S :=
    (one_div_le_one_div_of_le zero_lt_one hS_ge1).trans (by simpa using hS_ge1)
  have hT_half_le_TD : (T : ℝ) ^ (1 / 2 : ℝ) ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hT_pos.le (by linarith) (by norm_num)
  have hηT : η * (T : ℝ) ≤ M := twoPoint_rate_eta_T_le (dBar := dBar) hT1 hD_nn hS_pos
  have hterm4 : (18 * (L₀ : ℝ) * (d : ℝ) * U / α) * (η / δ) *
      Real.sqrt (c * (dBar : ℝ) * D * Real.log (8 * (T : ℝ) / γ)) * (T : ℝ) ^ ((2 - a) / 4) ≤
      (18 * Real.sqrt c * (L₀ : ℝ) * (d : ℝ) * U / α) * Lf * M := by
    have hsqrt_dBar : Real.sqrt (dBar : ℝ) ≤ S := (Real.sqrt_le_iff).mpr ⟨hS_pos.le, hdBar_le_S2⟩
    have hD_prod_le1 : Real.sqrt D * ((T : ℝ) + D) ^ (-1 / 2 : ℝ) ≤ 1 := by
      have h1 : Real.sqrt D ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
      calc Real.sqrt D * ((T : ℝ) + D) ^ (-1 / 2 : ℝ)
          ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) * ((T : ℝ) + D) ^ (-1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTD_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hTD_pos, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num,
            Real.rpow_zero]
    have hratio : η / δ = ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * (T : ℝ) ^ (a / 4) := by
      dsimp only [η, δ]; rw [show -a / 4 = -(a / 4) by ring, Real.rpow_neg hT_pos.le]
      field_simp [hS_pos.ne']
    have hrp_half : (T : ℝ) ^ (a / 4) * (T : ℝ) ^ ((2 - a) / 4) = (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hsqrt_split : Real.sqrt (c * (dBar : ℝ) * D * Real.log (8 * (T : ℝ) / γ)) =
        Real.sqrt c * Real.sqrt (dBar : ℝ) * Real.sqrt D * Real.sqrt (Real.log (8 * (T : ℝ) / γ))
          := by
      rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hc hdBar_nn) hD_nn),
        Real.sqrt_mul (mul_nonneg hc hdBar_nn), Real.sqrt_mul hc]
    have hprod_le : (η / δ) * Real.sqrt (c * (dBar : ℝ) * D * Real.log (8 * (T : ℝ) / γ)) *
          (T : ℝ) ^ ((2 - a) / 4) ≤ Real.sqrt c * Lf * M := by
      calc (η / δ) * Real.sqrt (c * (dBar : ℝ) * D * Real.log (8 * (T : ℝ) / γ)) *
            (T : ℝ) ^ ((2 - a) / 4)
          = Real.sqrt c * Real.sqrt (Real.log (8 * (T : ℝ) / γ)) *
              (Real.sqrt D * ((T : ℝ) + D) ^ (-1 / 2 : ℝ)) *
              ((T : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (dBar : ℝ)) := by
            rw [hratio, hsqrt_split, show ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * (T : ℝ) ^ (a / 4) *
              (Real.sqrt c * Real.sqrt (dBar : ℝ) * Real.sqrt D *
                Real.sqrt (Real.log (8 * (T : ℝ) / γ))) * (T : ℝ) ^ ((2 - a) / 4) =
              Real.sqrt c * Real.sqrt (Real.log (8 * (T : ℝ) / γ)) *
                (Real.sqrt D * ((T : ℝ) + D) ^ (-1 / 2 : ℝ)) *
                (((T : ℝ) ^ (a / 4) * (T : ℝ) ^ ((2 - a) / 4)) * Real.sqrt (dBar : ℝ)) by ring,
              hrp_half]
        _ ≤ Real.sqrt c * Lf * 1 * (((T : ℝ) + D) ^ (1 / 2 : ℝ) * S) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt8_le (Real.sqrt_nonneg _))
              hD_prod_le1 (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hTD_pos.le _))
              (mul_nonneg (Real.sqrt_nonneg _) hLf_nn))
              (mul_le_mul hT_half_le_TD hsqrt_dBar (Real.sqrt_nonneg _) hTD_half_nn)
              (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.sqrt_nonneg _))
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hLf_nn) zero_le_one)
        _ ≤ Real.sqrt c * Lf * M := by rw [mul_one]; gcongr
    have hcoeff_nn : 0 ≤ 18 * (L₀ : ℝ) * (d : ℝ) * U / α :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) L₀.coe_nonneg)
        (Nat.cast_nonneg d)) hU) hα.1.le
    exact (mul_le_mul_of_nonneg_left hprod_le hcoeff_nn).trans_eq' (by ring) |>.trans_eq (by ring)
  have hterm7 : (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
      Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) ≤
      (18 * c * (d : ℝ) * U * D_x / α) * Lf * M := by
    have hrp_diff : (T : ℝ) ^ (1 - a / 2) / (T : ℝ) ^ (-a / 4) = (T : ℝ) ^ (1 - a / 4) := by
      rw [show -a / 4 = -(a / 4) by ring, Real.rpow_neg hT_pos.le, div_inv_eq_mul,
        ← Real.rpow_add hT_pos]
      congr 1; ring
    have hpow : (T : ℝ) ^ (1 - a / 2) / δ ≤ M := by
      calc (T : ℝ) ^ (1 - a / 2) / δ
          = (T : ℝ) ^ (1 - a / 4) * (1 / S) := by dsimp only [δ]; rw [← hrp_diff]; ring
        _ ≤ (T : ℝ) ^ (1 - a / 4) * S := mul_le_mul_of_nonneg_left h1S hT_1ma4_nn
        _ ≤ M := hT_1ma4_le_M
    have hα_nn : 0 ≤ 18 * c * (d : ℝ) * U * D_x / α :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc)
        (Nat.cast_nonneg d)) hU) hD_x_nn) hα.1.le
    have hδ0 : 0 < δ := mul_pos (Real.rpow_pos_of_pos hT_pos _) hS_pos
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_half_le hα_nn) hpow
      (div_nonneg (Real.rpow_nonneg hT_pos.le _) hδ0.le)
      (mul_nonneg hα_nn hLf_nn)).trans_eq' (by ring)
  have hterm8 : (36 * c * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) *
      Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) ≤
      (36 * c * (d : ℝ) ^ 2 * U ^ 2 / α) * Lf * M := by
    have hfac : η * (T : ℝ) ^ (1 - a / 2) / δ ^ 2 ≤ M := by
      have hrp2 : ((T : ℝ) ^ (-a / 4)) ^ 2 = (T : ℝ) ^ (-(a / 2)) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hT_pos.le]; congr 1; ring
      have hrpT : (T : ℝ) ^ (1 - a / 2) / (T : ℝ) ^ (-(a / 2)) = (T : ℝ) := by
        rw [Real.rpow_neg hT_pos.le, div_inv_eq_mul, ← Real.rpow_add hT_pos,
          show 1 - a / 2 + a / 2 = 1 by ring, Real.rpow_one]
      have hsq_eq : η * (T : ℝ) ^ (1 - a / 2) / δ ^ 2 = (η * (T : ℝ)) * (1 / S ^ 2) := by
        dsimp only [δ]; rw [mul_pow, hrp2, ← div_div, mul_div_assoc, hrpT]; field_simp [hS_pos.ne']
      have h1S2_le : 1 / S ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hS_pos)).mpr (one_le_pow₀ hS_ge1)
      rw [hsq_eq]; exact (mul_le_of_le_one_right (mul_nonneg hη0.le hT_pos.le) h1S2_le).trans hηT
    have hα_nn : 0 ≤ 36 * c * (d : ℝ) ^ 2 * U ^ 2 / α :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _))
        (sq_nonneg _)) hα.1.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_half_le hα_nn) hfac
      (div_nonneg (mul_nonneg hη0.le (Real.rpow_nonneg hT_pos.le _)) (sq_nonneg δ))
      (mul_nonneg hα_nn hLf_nn)).trans_eq' (by ring)
  have hterm9 : (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      (2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) * Lf * M := by
    have hsqrt_split : Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) =
        Real.sqrt (T : ℝ) * Real.sqrt (2 * Real.log (2 / γ)) := by
      rw [show 2 * (T : ℝ) * Real.log (2 / γ) = (T : ℝ) * (2 * Real.log (2 / γ)) by ring,
        Real.sqrt_mul hT_pos.le]
    have hT_half_M : Real.sqrt (T : ℝ) ≤ M := by
      rw [Real.sqrt_eq_rpow]
      exact (hT_half_le_TD.trans (le_mul_of_one_le_right hTD_half_nn hS_ge1)).trans hTD_half_le_M
    have hc9 : 0 ≤ (1 + (d : ℝ)) * (L₀ : ℝ) * D_x :=
      mul_nonneg (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg d)) L₀.coe_nonneg) hD_x_nn
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hT_half_M hsqrt2_le (Real.sqrt_nonneg _) hM_nn)
      hc9).trans_eq' (by rw [hsqrt_split]) |>.trans_eq (by ring)
  have hcoeff_split : (18 * c * (d : ℝ) * U * D_x / (α * δ) +
        36 * c * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) *
        Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) =
      (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
        Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
      (36 * c * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) *
        Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) := by ring
  rw [hcoeff_split]
  calc _ ≤ (18 * Real.sqrt c * (L₀ : ℝ) * (d : ℝ) * U / α) * Lf * M +
        (18 * c * (d : ℝ) * U * D_x / α) * Lf * M + (36 * c * (d : ℝ) ^ 2 * U ^ 2 / α) * Lf * M +
        (2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) * Lf * M := by
          linarith only [hterm4, hterm7, hterm8, hterm9]
    _ = _ := by ring

private lemma twoPoint_rate_algebra {d T dBar : ℕ} (hT1 : 1 ≤ T)
    {r α U D_x γ a c D P_T S : ℝ} {L₀ : ℝ≥0}
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hD_x_nn : 0 ≤ D_x) (hr : 0 < r)
    (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 ≤ c) (hD_nn : 0 ≤ D)
    (hS_ge1 : 1 ≤ S) (hdBar_le_S2 : (dBar : ℝ) ≤ S ^ 2)
    (hP_le_S : (max 1 (2 * dBar) : ℝ) * P_T ≤ 2 * S ^ 2) :
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) +
      2 * U * (dBar : ℝ) +
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * D +
      (18 * (L₀ : ℝ) * (d : ℝ) * U / α) * (η / δ) *
        Real.sqrt (c * (dBar : ℝ) * D * Real.log (8 * (T : ℝ) / γ)) * (T : ℝ) ^ ((2 - a) / 4) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) +
      η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) +
      (18 * c * (d : ℝ) * U * D_x / (α * δ) +
        36 * c * (d : ℝ) ^ 2 * U ^ 2 * η / (α * δ ^ 2)) *
        Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
      (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      twoPointRegretConst d r α U L₀ D_x c *
        (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) *
        (((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ)) := by
  intro δ η
  let Lf : ℝ := 1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))
  let M : ℝ := ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ)
  have hdet := twoPoint_rate_det_le (d := d) (dBar := dBar) (P_T := P_T) hT1 hU hD_x_nn hr
    hD_nn hS_ge1 hP_le_S (a := a) (L₀ := L₀)
  have hstoch := twoPoint_rate_stoch_le (d := d) (dBar := dBar) hT1 hα hU hD_x_nn hγ hc hD_nn
    hS_ge1 hdBar_le_S2 (a := a) (L₀ := L₀)
  have hLf_ge1 : 1 ≤ Lf := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hdet_coeff_nn : 0 ≤ (3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
      (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 := by positivity
  have hM_nn : 0 ≤ M := add_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg T) _) (Real.rpow_nonneg (by linarith : 0 ≤ (T : ℝ) + D) _))
    (by linarith)) (Nat.cast_nonneg dBar)
  have hdet_Lf : ((3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
        (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) * M ≤
      ((3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
        (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) * Lf * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM_nn hLf_ge1) hdet_coeff_nn
  calc _ ≤ (((3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
          (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) * Lf * M) +
        ((18 * Real.sqrt c * (L₀ : ℝ) * (d : ℝ) * U / α +
          18 * c * (d : ℝ) * U * D_x / α + 36 * c * (d : ℝ) ^ 2 * U ^ 2 / α +
          2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) * Lf * M) := by
          dsimp only [δ, η, Lf, M] at *; linarith only [hdet.trans hdet_Lf, hstoch]
    _ = twoPointRegretConst d r α U L₀ D_x c * Lf * M := by rw [twoPointRegretConst_def]; ring

/-- **Theorem 2 (general `P_T ≥ 0` form, `3two-point.tex:390-397`)**: for all `P_T ≥ 0` and
`1 ≤ dBar` (without assuming `1 ≤ P_T` or `3 * dBar ≤ T`), choosing
`δ = T^(-a / 4) √(1 + dBar * P_T + dBar)` and `η = (T + D_T)^(-1 / 2) √(1 + dBar * P_T + dBar)`
yields high-probability dynamic regret
`≤ C · (1 + √(log(8 T / γ))) · ((T^(1 - a / 4) + (T + D_T)^(1 / 2)) √(1 + dBar * P_T + dBar) +
dBar)` with probability at least `1 - γ`. -/
theorem theorem_twoPoint_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (m t) → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r)
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x)
    (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar + (dBar : ℝ)) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar + (dBar : ℝ))))
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (fun ω ↦ u ω t))
    (hu_law : ∀ t, μ.map (fun ω ↦ u ω t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ₁_meas : ∀ t i, Measurable (fun ω ↦ ξ₁ ω t i))
    (hξ₁_law : ∀ t i, μ.map (fun ω ↦ ξ₁ ω t i) = P)
    (hξ₁_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₁ ω t i) μ)
    (hξ₂_meas : ∀ t i, Measurable (fun ω ↦ ξ₂ ω t i))
    (hξ₂_law : ∀ t i, μ.map (fun ω ↦ ξ₂ ω t i) = P)
    (hξ₂_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₂ ω t i) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.IndepFun (fun ω ↦ ξ₁ ω t) (fun ω ↦ ξ₂ ω t) μ)
    (hu_batch_indep : ∀ t,
      ProbabilityTheory.IndepFun (fun ω ↦ u ω t) (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) μ)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar + (dBar : ℝ))
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    1 - γ ≤ μ.real {ω | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (u ω) (ξ₁ ω) (ξ₂ ω) ≤ twoPointRegretConst d r α U L₀ D_x c * (1 + Real.sqrt
      (Real.log (8 * (T : ℝ) / γ))) * (((T : ℝ) ^ (1 - a / 4) +
      ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ))} := by
  let D : ℝ := cumulativeDelay delays
  let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar + (dBar : ℝ))
  have hPT_nn := comparatorPathLength_nonneg T xStar
  have hS_arg : 1 ≤ 1 + (dBar : ℝ) * comparatorPathLength T xStar + (dBar : ℝ) := by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) dBar) hPT_nn, Nat.cast_nonneg (α := ℝ) dBar]
  have hS_ge1 : 1 ≤ S := Real.one_le_sqrt.mpr hS_arg
  have hmax : (max 1 (2 * dBar) : ℝ) = 2 * (dBar : ℝ) := by
    exact_mod_cast (by omega : max 1 (2 * dBar) = 2 * dBar)
  have hdBar_le_S2 : (dBar : ℝ) ≤ S ^ 2 := by
    dsimp only [S]; rw [Real.sq_sqrt (by linarith only [hS_arg])]
    linarith only [mul_nonneg (Nat.cast_nonneg dBar) hPT_nn]
  have hP_le_S : (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar ≤ 2 * S ^ 2 := by
    dsimp only [S]; rw [Real.sq_sqrt (by linarith only [hS_arg]), hmax]
    nlinarith only [Nat.cast_nonneg (α := ℝ) dBar]
  have hD_nn : 0 ≤ D := cumulativeDelay_nonneg delays
  have hδ0 : 0 < (T : ℝ) ^ (-a / 4) * S :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT1) _) (by linarith)
  have hη0 : 0 < ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S := mul_pos (Real.rpow_pos_of_pos (by
    linarith [horizon_add_cumulativeDelay_ge_one delays hT1]) _) (by linarith)
  have hD_x_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hc := nonneg_of_sum_inv_sqrt_le hT1 hsamp
  have hhp := twoPoint_dynamicRegret_highProb_le (P := P) hd hX_conv hX_cl hball hr hδ0 hδ_lt
    hη0 hα hU hD_x hγ hc hx₀ hxStar hm_pos hsamp hd_le hJ_meas hJ_bound hJ_conv hJ_lip
    hu_meas hu_law hξ₁_meas hξ₁_law hξ₁_indep hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep
    hu_batch_indep hslot_indep (a := a)
  exact hhp.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans
    (twoPoint_rate_algebra hT1 hα hU hD_x_nn hr hγ hc hD_nn hS_ge1 hdBar_le_S2 hP_le_S))

/-- **Theorem 2 (`\label{theorem:two-point}`, `arXiv:2409.16866v3`)**: when `1 ≤ dBar` and
`1 ≤ P_T`, choosing `δ = T^(-a / 4) √(1 + dBar * P_T)` and
`η = (T + D_T)^(-1 / 2) √(1 + dBar * P_T)` yields high-probability dynamic regret
`≤ C · (1 + √(log(8 T / γ))) · ((T^(1 - a / 4) + (T + D_T)^(1 / 2)) √(1 + dBar * P_T) + dBar)`
with probability at least `1 - γ`. -/
theorem theorem_twoPoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (m t) → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hPT : 1 ≤ comparatorPathLength T xStar)
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r)
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x)
    (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (fun ω ↦ u ω t))
    (hu_law : ∀ t, μ.map (fun ω ↦ u ω t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ₁_meas : ∀ t i, Measurable (fun ω ↦ ξ₁ ω t i))
    (hξ₁_law : ∀ t i, μ.map (fun ω ↦ ξ₁ ω t i) = P)
    (hξ₁_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₁ ω t i) μ)
    (hξ₂_meas : ∀ t i, Measurable (fun ω ↦ ξ₂ ω t i))
    (hξ₂_law : ∀ t i, μ.map (fun ω ↦ ξ₂ ω t i) = P)
    (hξ₂_indep : ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ ξ₂ ω t i) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.IndepFun (fun ω ↦ ξ₁ ω t) (fun ω ↦ ξ₂ ω t) μ)
    (hu_batch_indep : ∀ t,
      ProbabilityTheory.IndepFun (fun ω ↦ u ω t) (fun ω ↦ (ξ₁ ω t, ξ₂ ω t)) μ)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u ω t, (ξ₁ ω t, ξ₂ ω t))) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    1 - γ ≤ μ.real {ω | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (u ω) (ξ₁ ω) (ξ₂ ω) ≤ twoPointRegretConst d r α U L₀ D_x c * (1 + Real.sqrt
      (Real.log (8 * (T : ℝ) / γ))) * (((T : ℝ) ^ (1 - a / 4) +
      ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ))} := by
  let D : ℝ := cumulativeDelay delays
  let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
  have hS_arg : 1 ≤ 1 + (dBar : ℝ) * comparatorPathLength T xStar :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg dBar) (comparatorPathLength_nonneg T xStar))
  have hS_ge1 : 1 ≤ S := Real.one_le_sqrt.mpr hS_arg
  have hmax : (max 1 (2 * dBar) : ℝ) = 2 * (dBar : ℝ) := by
    exact_mod_cast (by omega : max 1 (2 * dBar) = 2 * dBar)
  have hdBar_le_S2 : (dBar : ℝ) ≤ S ^ 2 := by
    dsimp only [S]; rw [Real.sq_sqrt (by linarith only [hS_arg])]
    have hmul : (dBar : ℝ) ≤ (dBar : ℝ) * comparatorPathLength T xStar := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) dBar, hPT]
    linarith only [hmul]
  have hP_le_S : (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar ≤ 2 * S ^ 2 := by
    dsimp only [S]; rw [Real.sq_sqrt (by linarith only [hS_arg]), hmax]; nlinarith only
  have hD_nn : 0 ≤ D := cumulativeDelay_nonneg delays
  have hδ0 : 0 < (T : ℝ) ^ (-a / 4) * S :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT1) _) (by linarith)
  have hη0 : 0 < ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S := mul_pos (Real.rpow_pos_of_pos (by
    linarith [horizon_add_cumulativeDelay_ge_one delays hT1]) _) (by linarith)
  have hD_x_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hc := nonneg_of_sum_inv_sqrt_le hT1 hsamp
  have hhp := twoPoint_dynamicRegret_highProb_le (P := P) hd hX_conv hX_cl hball hr hδ0 hδ_lt
    hη0 hα hU hD_x hγ hc hx₀ hxStar hm_pos hsamp hd_le hJ_meas hJ_bound hJ_conv hJ_lip
    hu_meas hu_law hξ₁_meas hξ₁_law hξ₁_indep hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep
    hu_batch_indep hslot_indep (a := a)
  exact hhp.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans
    (twoPoint_rate_algebra hT1 hα hU hD_x_nn hr hγ hc hD_nn hS_ge1 hdBar_le_S2 hP_le_S))

end TunedRatesTheorem2

end Papers.arxiv_2409_16866
