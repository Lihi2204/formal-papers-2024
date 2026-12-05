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

public import Papers.arxiv_2409_16866.TwoPointRegret

import PaperLib.Statistics.Nonparametric.KolmogorovSmirnovTail
import Papers.arxiv_2409_16866.OnePointRegret

/-!
# Two-Point Common-Sample Rates, Polynomial Sampling, and One-Point Comparisons

This module completes the formalization of Section 3 (`3two-point.tex`) in S. Wang, Z. Wang,
S. Hirche, and K. H. Johansson, *Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`),
under standard Lean axioms. It proves the common-random-samples high-probability bounds (Remark 4),
polynomial sampling specializations of Theorem 2 (`m_t = ⌈b (T - t)^a⌉`, Eq. `(6)`), and unified
spatial/delay comparisons with Algorithm 1 (Remark 5).

## Main declarations

- **Remark 4 (`3two-point.tex:419-440`)**: `twoPointCommonRegretConst`,
  `twoPointCommonRegretConst_def`, `twoPointCommonRegretConst_le_twoPointRegretConst`,
  `twoPoint_common_dynamicRegret_highProb_le`, `remark_commonRandomSamples`.
- **Polynomial Sampling (`3one-point.tex:52-55`, `3two-point.tex:127-140`)**:
  `theorem_twoPoint_poly_general` (`P_T ≥ 0`), `theorem_twoPoint_poly` (`1 ≤ P_T`).
- **Remark 5 (`3two-point.tex:442-459`)**: `remark_twoPoint_dominates_onePoint_ge_one`,
  `remark_twoPoint_dominates_onePoint_lt_one`, `remark_twoPoint_le_conservative_onePoint_lt_one`,
  `remark_twoPoint_delay_exponent_le`, `remark_twoPoint_delay_exponent_lt`,
  `remark_twoPoint_horizon_exponent_lt`, `remark_twoPoint_boundedDelay_horizon_order`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Common Random Samples High-Probability Bounds (Remark 4) -/

section CommonRandomSamples

/-- Problem-dependent constant factor for two-point learning with common random samples (Remark 4,
`3two-point.tex:419-440`), omitting the delayed empirical-error cross and quadratic variance terms
from `twoPointRegretConst`. -/
def twoPointCommonRegretConst (d : ℕ) (r α U : ℝ) (L₀ : ℝ≥0) (D_x c : ℝ) : ℝ :=
  (3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
    (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2 +
    18 * c * (d : ℝ) * U * D_x / α +
    2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x

lemma twoPointCommonRegretConst_def (d : ℕ) (r α U : ℝ) (L₀ : ℝ≥0) (D_x c : ℝ) :
    twoPointCommonRegretConst d r α U L₀ D_x c =
      (3 + D_x / r) * (L₀ : ℝ) + 2 * U + (L₀ : ℝ) ^ 2 * (d : ℝ) +
        (3 * D_x ^ 2 + 4 * D_x) / 2 + (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2 +
        18 * c * (d : ℝ) * U * D_x / α +
        2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x := by
  rfl

/-- `twoPointCommonRegretConst` is bounded above by `twoPointRegretConst` whenever `0 < α`,
`0 ≤ U`, and `0 ≤ c`. -/
theorem twoPointCommonRegretConst_le_twoPointRegretConst (d : ℕ) (r : ℝ) {α U : ℝ} (hα : 0 < α)
    (hU : 0 ≤ U) (L₀ : ℝ≥0) (D_x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    twoPointCommonRegretConst d r α U L₀ D_x c ≤ twoPointRegretConst d r α U L₀ D_x c := by
  rw [twoPointCommonRegretConst_def, twoPointRegretConst_def]
  have h1 : 0 ≤ 18 * Real.sqrt c * (L₀ : ℝ) * (d : ℝ) * U / α := by positivity
  have h2 : 0 ≤ 36 * c * (d : ℝ) ^ 2 * U ^ 2 / α := by positivity
  linarith [half_le_self (by positivity : (0 : ℝ) ≤ (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2)]

private def dupCommonSample {d T : ℕ} {Ξ : Type*} {m : Fin T → ℕ}
    (ω : OnePointSampleSpace d T Ξ m) : twoPointSampleSpace d T Ξ m :=
  fun s ↦ ((ω s).1, ((ω s).2, (ω s).2))

private lemma measurable_dupCommonSample {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {m : Fin T → ℕ} : Measurable (dupCommonSample (d := d) (T := T) (Ξ := Ξ) (m := m)) :=
  measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply s).fst.prodMk
    ((measurable_pi_apply s).snd.prodMk (measurable_pi_apply s).snd)

private lemma dupCommonSample_update {d T : ℕ} {Ξ : Type*} {m : Fin T → ℕ}
    (ω : OnePointSampleSpace d T Ξ m) (s : Fin T) (z : OnePointSlotSpace d Ξ (m s)) :
    dupCommonSample (Function.update ω s z) =
      Function.update (dupCommonSample ω) s (z.1, (z.2, z.2)) := by
  funext q; rcases eq_or_ne q s with rfl | hq <;> [simp [dupCommonSample]; simp [dupCommonSample,
    hq]]

private lemma measurable_twoPointCommon_dynamicRegret {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U : ℝ} {L₀ : ℝ≥0} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    Measurable (fun ω : OnePointSampleSpace d T Ξ m ↦
      twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2)) := by
  have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0 hδr hα
    hU hx₀ m delays hJ_meas hJ_bound hJ_lip
  have hreg : Measurable (fun w : twoPointSampleSpace d T Ξ m ↦
      twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun s ↦ (w s).1) (fun s ↦ (w s).2.1) (fun s ↦ (w s).2.2)) := by
    simp only [twoPointDynamicRegret_def]
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      (((hm.2.2.2.2.1 t).add (hm.2.2.2.2.2.1 t)).div_const 2).sub measurable_const
  exact hreg.comp measurable_dupCommonSample

private lemma measureReal_common_batch_empErr_gt_le {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {α U δ_KS : ℝ} (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hδ : δ_KS ∈ Set.Ioc 0 1)
    {f : Ξ → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ ξ₀ : Ξ, |f ξ₀| ≤ U) :
    (Measure.pi fun _ : Fin k ↦ P).real {ξt : Fin k → Ξ |
      (18 * U / α) * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ))) <
        |empiricalCvar α (fun i ↦ f (ξt i)) - cvar P α f|} ≤ δ_KS := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μBatch : Measure (Fin k → Ξ) := Measure.pi fun _ : Fin k ↦ P
  have hsub : {ξt : Fin k → Ξ |
        (18 * U / α) * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ))) <
          |empiricalCvar α (fun i ↦ f (ξt i)) - cvar P α f|} ⊆
      {ξt : Fin k → Ξ |
        9 * Real.sqrt (Real.log (2 / δ_KS) / (2 * (Fintype.card (Fin k) : ℝ))) ≤
          ProbabilityTheory.kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ f (ξt i)) : Measure ℝ)
            (P.map f)} := by
    intro ξt hξt
    have hcvar := abs_empiricalCvar_sub_cvar_le (P := P) hk hα hf_meas.aemeasurable hf_bound ξt
    rw [empiricalSampleMeasure_of_pos hk] at hcvar; rw [Fintype.card_fin]
    rcases eq_or_lt_of_le hU with rfl | hU_pos
    · simp only [Set.mem_ofPred_eq, mul_zero, zero_div, zero_mul] at hξt hcvar; linarith
    · refine le_of_lt ((mul_lt_mul_iff_right₀ (div_pos (mul_pos zero_lt_two hU_pos) hα.1)).mp ?_)
      exact ((show (2 * U / α) * (9 * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ)))) =
        (18 * U / α) * Real.sqrt (Real.log (2 / δ_KS) / (2 * (k : ℝ))) by ring).trans_lt
          hξt).trans_le hcvar
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr ‹_›
  exact (measureReal_mono hsub).trans
    (ProbabilityTheory.measureReal_kolmogorovSmirnovDist_rv_ge_sqrt_log_le
      (fun i ↦ hf_meas.comp (measurable_pi_apply i))
      (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k ↦ P) (X := fun _ ↦ f)
        fun _ ↦ hf_meas.aemeasurable)
      (fun i ↦ by
        change Measure.map (f ∘ fun ξt : Fin k → Ξ ↦ ξt i) μBatch = _
        rw [← Measure.map_map hf_meas (measurable_pi_apply i),
          (measurePreserving_eval (fun _ : Fin k ↦ P) i).map_eq]) hδ)

private lemma twoPointCommonPlayed_piFinSuccAbove_const {d n : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin (n + 1) → ℕ)
    (J : Fin (n + 1) → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (t : Fin (n + 1)) (ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξt ξ₀ : Fin (m t) → Ξ)
    (w : ∀ j : Fin n, OnePointSlotSpace d Ξ (m (t.succAbove j))) :
    let e := MeasurableEquiv.piFinSuccAbove (fun q ↦ OnePointSlotSpace d Ξ (m q)) t
    twoPointPlayedPlus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, ξt), w) r').1)
      (fun r' ↦ (e.symm ((ut, ξt), w) r').2) (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t =
    twoPointPlayedPlus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1)
      (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t ∧
    twoPointPlayedMinus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, ξt), w) r').1)
      (fun r' ↦ (e.symm ((ut, ξt), w) r').2) (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t =
    twoPointPlayedMinus X r δ α η x₀ m delays J (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1)
      (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2)
      (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t := by
  intro e
  have hupd := piFinSuccAbove_symm_eq_update
    (α := fun q ↦ OnePointSlotSpace d Ξ (m q)) t (ut, ξt) (ut, ξ₀) w
  have hu_eq : (fun r' ↦ (e.symm ((ut, ξt), w) r').1) =
      Function.update (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1) t ut := funext fun r' ↦ by
    rw [hupd]; rcases eq_or_ne r' t with rfl | h
    · simp only [Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hξ_eq : (fun r' ↦ (e.symm ((ut, ξt), w) r').2) =
      Function.update (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t ξt := funext fun r' ↦ by
    rw [hupd]; rcases eq_or_ne r' t with rfl | h
    · simp only [Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hfst (x : Fin (m t) → Ξ) : (e.symm ((ut, x), w) t).1 = ut :=
    congrArg (fun q : OnePointSlotSpace d Ξ (m t) × _ ↦ q.1.1) (e.apply_symm_apply ((ut, x), w))
  have hiter : twoPointIterate X r δ α η x₀ m delays J
      (fun r' ↦ (e.symm ((ut, ξt), w) r').1) (fun r' ↦ (e.symm ((ut, ξt), w) r').2)
      (fun r' ↦ (e.symm ((ut, ξt), w) r').2) t.val =
      twoPointIterate X r δ α η x₀ m delays J
        (fun r' ↦ (e.symm ((ut, ξ₀), w) r').1) (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2)
        (fun r' ↦ (e.symm ((ut, ξ₀), w) r').2) t.val := by
    rw [hu_eq, hξ_eq]
    exact twoPointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ _ t ut ξt ξt
      (Nat.le_add_right _ _) t.isLt.le
  exact ⟨by simp only [twoPointPlayedPlus_def, hiter, hfst],
    by simp only [twoPointPlayedMinus_def, hiter, hfst]⟩

private lemma measureReal_onePoint_query_tail_le {d n : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {α U γ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hγ : γ ∈ Set.Ioc 0 1) {m : Fin (n + 1) → ℕ} (hm_pos : ∀ s, 0 < m s)
    {J : Fin (n + 1) → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ s : Fin (n + 1), ∀ x ∈ X, Measurable (J s x))
    (hJ_bound : ∀ s : Fin (n + 1), ∀ x ∈ X, ∀ ξ₀ : Ξ, |J s x ξ₀| ≤ U)
    {L₀ : ℝ≥0} (hJ_lip : ∀ s : Fin (n + 1), ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J s x ξ₀) X)
    {r : ℝ} (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r)
    (t : Fin (n + 1)) (zFn : OnePointSampleSpace d (n + 1) Ξ m → EuclideanSpace ℝ (Fin d))
    (hz_meas : Measurable zFn) (hz_mem : ∀ ω, zFn ω ∈ X)
    (hz_const : ∀ ut ξt ξ₀ w,
      zFn ((MeasurableEquiv.piFinSuccAbove (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm
        ((ut, ξt), w)) =
      zFn ((MeasurableEquiv.piFinSuccAbove (fun q ↦ OnePointSlotSpace d Ξ (m q)) t).symm
        ((ut, ξ₀), w))) :
    let thr : ℝ := (18 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))
    (onePointProdMeasure (d := d) P m).real
      {ω : OnePointSampleSpace d (n + 1) Ξ m |
        thr < |empiricalCvar α (fun i ↦ J t (zFn ω) ((ω t).2 i)) - cvarCost P α (J t) (zFn ω)|} ≤
      γ / (4 * ((n + 1 : ℕ) : ℝ)) := by
  intro thr
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have : Nonempty Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have : Nonempty (Fin (m t)) := ⟨⟨0, hm_pos t⟩⟩
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let αSlot : Fin (n + 1) → Type _ := fun q ↦ OnePointSlotSpace d Ξ (m q)
  let νSlot : ∀ q : Fin (n + 1), Measure (αSlot q) :=
    fun q ↦ μS.prod (Measure.pi fun _ : Fin (m q) ↦ P)
  have _ (q : Fin (n + 1)) : IsProbabilityMeasure (νSlot q) := by dsimp [νSlot]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove αSlot t
  have hemp : Measurable (empiricalCvar (m := m t) α) :=
    (lipschitzWith_empiricalCvar (m := m t) hα).continuous.measurable
  obtain ⟨hC_lip, _⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  let S : Set (OnePointSampleSpace d (n + 1) Ξ m) :=
    {ω | thr < |empiricalCvar α (fun i ↦ J t (zFn ω) ((ω t).2 i)) - cvarCost P α (J t) (zFn ω)|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((hemp.comp (measurable_pi_iff.mpr fun i ↦
      (measurable_cost_on_subtype hball hr (hJ_meas t) (hJ_lip t)).comp
        ((hz_meas.subtype_mk (h := hz_mem)).prodMk
          ((measurable_pi_apply i).comp (measurable_pi_apply t).snd)))).sub
      (((hC_lip t).continuousOn.comp_continuous continuous_subtype_val
        (fun x : ↥X ↦ x.2)).measurable.comp (hz_meas.subtype_mk (h := hz_mem)))))
  have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hT1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [onePointProdMeasure_def, ← MeasureTheory.integral_indicator_one hS]
  refine (integral_piFinSuccAbove_slot_le νSlot t 1 (γ / (4 * ((n + 1 : ℕ) : ℝ)))
    (measurable_one.indicator hS) (fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω])
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun w ↦ ?_).trans_eq rfl
  have hint_zt : Integrable (fun zt : αSlot t ↦ S.indicator 1 (e.symm (zt, w)))
      (μS.prod (Measure.pi fun _ : Fin (m t) ↦ P)) :=
    Integrable.of_bound ((measurable_one.indicator hS).comp
      (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun zt ↦ by
        rw [Real.norm_eq_abs]; by_cases hz : e.symm (zt, w) ∈ S <;> simp [hz])
  change ∫ zt : αSlot t, S.indicator 1 (e.symm (zt, w))
    ∂(μS.prod (Measure.pi fun _ : Fin (m t) ↦ P)) ≤ _
  rw [integral_prod _ hint_zt]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ut ↦
      integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrable_const (γ / (4 * ((n + 1 : ℕ) : ℝ))))
    (Filter.Eventually.of_forall fun ut ↦ ?_)).trans_eq (by simp [probReal_univ])
  let ξ₀ : Fin (m t) → Ξ := fun _ ↦ Classical.arbitrary Ξ
  let z := zFn (e.symm ((ut, ξ₀), w))
  let S_slice : Set (Fin (m t) → Ξ) :=
    {ξt | thr < |empiricalCvar α (fun i ↦ J t z (ξt i)) - cvarCost P α (J t) z|}
  have hS_slice : MeasurableSet S_slice := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hemp.comp (measurable_pi_iff.mpr fun i ↦
      (hJ_meas t z (hz_mem _)).comp (measurable_pi_apply i))).sub measurable_const))
  dsimp only
  rw [show (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) (e.symm ((ut, x), w))) =
      S_slice.indicator (1 : (Fin (m t) → Ξ) → ℝ) from funext fun ξt ↦ by
        have hcomp : (e.symm ((ut, ξt), w) t).2 = ξt :=
          congrArg (fun q : αSlot t × _ ↦ q.1.2) (e.apply_symm_apply ((ut, ξt), w))
        simp only [S, S_slice, Set.indicator_apply, Set.mem_ofPred_eq, hcomp]
        dsimp only [z, e, αSlot]; rw [hz_const ut ξt ξ₀ w]; simp only [Pi.one_apply],
    MeasureTheory.integral_indicator_one hS_slice]
  have hks := measureReal_common_batch_empErr_gt_le (P := P) (hm_pos t) hα hU
    (δ_KS := γ / (4 * ((n + 1 : ℕ) : ℝ)))
    ⟨div_pos hγ.1 (by positivity), (div_le_one (by positivity)).mpr (by nlinarith [hγ.2, hT1])⟩
    (hJ_meas t z (hz_mem _)) (hJ_bound t z (hz_mem _))
  rwa [show 2 / (γ / (4 * ((n + 1 : ℕ) : ℝ))) = 8 * ((n + 1 : ℕ) : ℝ) / γ by
    field_simp [hT_pos.ne', hγ.1.ne']; ring, ← cvarCost_apply] at hks

private lemma measureReal_ks_twoPointCommon_exists_prod_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U γ : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hγ : γ ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ shrunkenSet X r δ) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    (onePointProdMeasure (d := d) P m).real
      {ω : OnePointSampleSpace d T Ξ m | ∃ t : Fin T,
        (36 * U / α) * Real.sqrt (Real.log (8 * (T : ℝ) / γ) / (2 * (m t : ℝ))) <
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) t} ≤
      γ / 2 := by
  cases T with
  | zero =>
    have hempty : {ω : OnePointSampleSpace d 0 Ξ m | ∃ t : Fin 0,
        (36 * U / α) * Real.sqrt (Real.log (8 * ((0 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨t, _⟩ ↦ t.elim0
    rw [hempty, measureReal_empty]; linarith [hγ.1]
  | succ n =>
    let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
    let μ₁ := onePointProdMeasure (d := d) P m
    have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_onePointProdMeasure hd P m
    have hm := measurable_twoPointSample_all (P := P) (η := η) hX_cl hX_conv hball hr hδ0.le hδr
      hα hU hx₀ m delays hJ_meas hJ_bound hJ_lip
    let thr (t : Fin (n + 1)) : ℝ :=
      (18 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))
    let Eks (t : Fin (n + 1)) : Set (OnePointSampleSpace d (n + 1) Ξ m) :=
      {ω | (36 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
        twoPointSlotError P X r δ α η x₀ m delays J
          (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) t}
    have hslot_le (t : Fin (n + 1)) : μ₁.real (Eks t) ≤ γ / (2 * ((n + 1 : ℕ) : ℝ)) := by
      let zP (ω : OnePointSampleSpace d (n + 1) Ξ m) := twoPointPlayedPlus X r δ α η x₀ m delays J
        (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) t
      let zM (ω : OnePointSampleSpace d (n + 1) Ξ m) := twoPointPlayedMinus X r δ α η x₀ m delays J
        (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) t
      let EP := {ω | thr t < |empiricalCvar α (fun i ↦ J t (zP ω) ((ω t).2 i)) -
        cvarCost P α (J t) (zP ω)|}
      let EM := {ω | thr t < |empiricalCvar α (fun i ↦ J t (zM ω) ((ω t).2 i)) -
        cvarCost P α (J t) (zM ω)|}
      have hP := measureReal_onePoint_query_tail_le (P := P) hd hα hU hγ hm_pos hJ_meas hJ_bound
        hJ_lip hball hr t zP ((hm.2.2.1 t).comp measurable_dupCommonSample)
        (fun _ ↦ twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays J _ _ _ t)
        fun ut ξt ξ₀ w ↦
          (twoPointCommonPlayed_piFinSuccAbove_const X r δ α η x₀ m delays J t ut ξt ξ₀ w).1
      have hM := measureReal_onePoint_query_tail_le (P := P) hd hα hU hγ hm_pos hJ_meas hJ_bound
        hJ_lip hball hr t zM ((hm.2.2.2.1 t).comp measurable_dupCommonSample)
        (fun _ ↦ twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays J _ _ _ t)
        fun ut ξt ξ₀ w ↦
          (twoPointCommonPlayed_piFinSuccAbove_const X r δ α η x₀ m delays J t ut ξt ξ₀ w).2
      calc μ₁.real (Eks t) ≤ μ₁.real (EP ∪ EM) := measureReal_mono fun ω hω ↦ by
            rw [Set.mem_ofPred_eq, twoPointSlotError_apply, show (36 * U / α) *
              Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) = 2 * thr t by
                dsimp only [thr]; ring] at hω
            by_contra hmem; simp only [Set.mem_union, EP, EM, Set.mem_ofPred_eq, not_or,
              not_lt] at hmem; dsimp only [zP, zM] at hmem; linarith
        _ ≤ μ₁.real EP + μ₁.real EM := measureReal_union_le _ _
        _ ≤ γ / (4 * ((n + 1 : ℕ) : ℝ)) + γ / (4 * ((n + 1 : ℕ) : ℝ)) := add_le_add hP hM
        _ = γ / (2 * ((n + 1 : ℕ) : ℝ)) := by ring
    have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show {ω : OnePointSampleSpace d (n + 1) Ξ m | ∃ t : Fin (n + 1),
        (36 * U / α) * Real.sqrt (Real.log (8 * ((n + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ))) <
          twoPointSlotError P X r δ α η x₀ m delays J
            (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) t} =
        ⋃ t : Fin (n + 1), Eks t by ext ω; simp [Eks]]
    calc μ₁.real (⋃ t : Fin (n + 1), Eks t)
        ≤ ∑ t : Fin (n + 1), μ₁.real (Eks t) := by
          simpa using measureReal_iUnion_fintype_le (μ := μ₁) Eks
      _ ≤ ∑ _t : Fin (n + 1), γ / (2 * ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ hslot_le t
      _ = γ / 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hT_pos.ne']

private def twoPointCommonMartTerm {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (τ : Fin (totalArrivals delays))
    (ω : OnePointSampleSpace d T Ξ m) : ℝ :=
  twoPointMartTerm P X r δ α η x₀ m delays J xStar τ (dupCommonSample ω)

private lemma twoPointMartTerm_update_indep_batches {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (τ : Fin (totalArrivals delays))
    (w : twoPointSampleSpace d T Ξ m) (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (b₁ b₂ c₁ c₂ : Fin (m (virtualToReal delays τ)) → Ξ) :
    twoPointMartTerm P X r δ α η x₀ m delays J xStar τ
        (Function.update w (virtualToReal delays τ) (u₀, (b₁, b₂))) =
      twoPointMartTerm P X r δ α η x₀ m delays J xStar τ
        (Function.update w (virtualToReal delays τ) (u₀, (c₁, c₂))) := by
  let s := virtualToReal delays τ
  have hx (p : (Fin (m s) → Ξ) × (Fin (m s) → Ξ)) :
      twoPointIterate X r δ α η x₀ m delays J (fun q ↦ (Function.update w s (u₀, p) q).1)
        (fun q ↦ (Function.update w s (u₀, p) q).2.1)
        (fun q ↦ (Function.update w s (u₀, p) q).2.2) s.val =
      twoPointIterate X r δ α η x₀ m delays J (fun q ↦ (w q).1) (fun q ↦ (w q).2.1)
        (fun q ↦ (w q).2.2) s.val := by
    rw [show (fun q ↦ (Function.update w s (u₀, p) q).1) = Function.update (fun q ↦ (w q).1) s u₀
        from funext fun q ↦ by rcases eq_or_ne q s with rfl | hq <;> [simp; simp [hq]],
      show (fun q ↦ (Function.update w s (u₀, p) q).2.1) = Function.update (fun q ↦ (w q).2.1) s p.1
        from funext fun q ↦ by rcases eq_or_ne q s with rfl | hq <;> [simp; simp [hq]],
      show (fun q ↦ (Function.update w s (u₀, p) q).2.2) = Function.update (fun q ↦ (w q).2.2) s p.2
        from funext fun q ↦ by rcases eq_or_ne q s with rfl | hq <;> [simp; simp [hq]]]
    exact twoPointSlotUpdate_invariant X r δ α η x₀ m delays J _ _ _ s u₀ p.1 p.2
      (Nat.le_add_right _ _) s.isLt.le
  have hv (p : (Fin (m s) → Ξ) × (Fin (m s) → Ξ)) :
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays (twoPointSlotGrad X r δ α η x₀ m delays J
        (fun q ↦ (Function.update w s (u₀, p) q).1)
        (fun q ↦ (Function.update w s (u₀, p) q).2.1)
        (fun q ↦ (Function.update w s (u₀, p) q).2.2)) τ.val =
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays (twoPointSlotGrad X r δ α η x₀ m delays J
        (fun q ↦ (w q).1) (fun q ↦ (w q).2.1) (fun q ↦ (w q).2.2)) τ.val := by
    refine virtualProjSeq_twoPoint_congr X r δ α η x₀ m delays J τ.isLt.le fun j hj _ ↦ ?_
    have hj_ne : virtualToReal delays ⟨j, hj⟩ ≠ s := fun h ↦ by
      have := congrArg Fin.val (virtualToReal_injective delays h); change j = τ.val at this; omega
    exact ⟨congrArg (fun q ↦ q.1) (Function.update_of_ne hj_ne _ w),
      congrArg (fun q ↦ q.2.1) (Function.update_of_ne hj_ne _ w),
      congrArg (fun q ↦ q.2.2) (Function.update_of_ne hj_ne _ w)⟩
  rw [twoPointMartTerm_apply, twoPointMartTerm_apply, hx (b₁, b₂), hx (c₁, c₂),
    hv (b₁, b₂), hv (c₁, c₂)]
  simp only [Function.update_self]

private lemma measureReal_twoPointCommonMartingale_prod_ge_le {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x γ : ℝ} {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (hxStar : ∀ t < T, xStar t ∈ X)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X) :
    (onePointProdMeasure (d := d) P m).real
      {ω : OnePointSampleSpace d T Ξ m |
        (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) <
          ∑ τ : Fin (totalArrivals delays),
            twoPointCommonMartTerm P X r δ α η x₀ m delays J xStar τ ω} ≤
      γ / 2 := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have : Nonempty Ξ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hdiam
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let νSlot : ∀ t : Fin T, Measure (OnePointSlotSpace d Ξ (m t)) :=
    fun t ↦ μS.prod (Measure.pi fun _ : Fin (m t) ↦ P)
  have _ (t : Fin T) : IsProbabilityMeasure (νSlot t) := by dsimp [νSlot]; infer_instance
  have hmb (τ : Fin (totalArrivals delays)) :=
    twoPointMartTerm_meas_bdd_zero (P := P) (η := η) hd hX_cl hX_conv hball hr hδ0 hδr hα hU
      hdiam hx₀ m delays hJ_meas hJ_bound hJ_lip hxStar τ
  have h_zero (τ : Fin (totalArrivals delays)) (ω : OnePointSampleSpace d T Ξ m) :
      ∫ z, twoPointCommonMartTerm P X r δ α η x₀ m delays J xStar τ
          (Function.update ω (virtualToReal delays τ) z) ∂νSlot (virtualToReal delays τ) = 0 := by
    set s := virtualToReal delays τ
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos s).ne'
    subst hN
    let w := dupCommonSample ω
    let αSlot : Fin (N + 1) → Type _ := fun q ↦ twoPointSlotSpace d Ξ (m q)
    let e := MeasurableEquiv.piFinSuccAbove αSlot s
    let rest : ∀ j : Fin N, αSlot (s.succAbove j) := fun j ↦ w (s.succAbove j)
    let b₀ : Fin (m s) → Ξ := fun _ ↦ Classical.arbitrary Ξ
    let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u₀ ↦
      twoPointMartTerm P X r δ α η x₀ m delays J xStar τ (Function.update w s (u₀, (b₀, b₀)))
    have hg_meas : Measurable g := by
      have heq : g = fun u₀ ↦
          twoPointMartTerm P X r δ α η x₀ m delays J xStar τ (e.symm ((u₀, (b₀, b₀)), rest)) := by
        ext u₀; have hw_eq : e.symm (w s, rest) = w := e.symm_apply_apply w
        rw [piFinSuccAbove_symm_eq_update (α := αSlot) s (u₀, (b₀, b₀)) (w s) rest, hw_eq]
      rw [heq]; exact (hmb τ).1.comp (e.symm.measurable.comp
        ((measurable_id.prodMk measurable_const).prodMk measurable_const))
    have hg_bnd : ∀ u₀, |g u₀| ≤ (1 + (d : ℝ)) * (L₀ : ℝ) * D_x := fun u₀ ↦ (hmb τ).2.1 _
    have htwo := (hmb τ).2.2.2 w
    have hfn2 : (fun z' : twoPointSlotSpace d Ξ (m s) ↦
        twoPointMartTerm P X r δ α η x₀ m delays J xStar τ (Function.update w s z')) =
        fun z' ↦ g z'.1 := funext fun z' ↦
      twoPointMartTerm_update_indep_batches P X r δ α η x₀ m delays J xStar τ w z'.1
        z'.2.1 z'.2.2 b₀ b₀
    have hint2 : Integrable (fun z' : twoPointSlotSpace d Ξ (m s) ↦ g z'.1)
        (μS.prod ((Measure.pi fun _ : Fin (m s) ↦ P).prod (Measure.pi fun _ : Fin (m s) ↦ P))) :=
      Integrable.of_bound (hg_meas.comp measurable_fst).aestronglyMeasurable
        ((1 + (d : ℝ)) * (L₀ : ℝ) * D_x)
        (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hg_bnd z.1)
    rw [hfn2, integral_prod _ hint2] at htwo
    dsimp only [νSlot]
    have hfn1 : (fun z : OnePointSlotSpace d Ξ (m s) ↦
        twoPointCommonMartTerm P X r δ α η x₀ m delays J xStar τ (Function.update ω s z)) =
        fun z ↦ g z.1 := funext fun z ↦ by
      dsimp only [twoPointCommonMartTerm, g]; rw [dupCommonSample_update]
      exact twoPointMartTerm_update_indep_batches P X r δ α η x₀ m delays J xStar τ w z.1
        z.2 z.2 b₀ b₀
    have hint1 : Integrable (fun z : OnePointSlotSpace d Ξ (m s) ↦ g z.1)
        (μS.prod (Measure.pi fun _ : Fin (m s) ↦ P)) :=
      Integrable.of_bound (hg_meas.comp measurable_fst).aestronglyMeasurable
        ((1 + (d : ℝ)) * (L₀ : ℝ) * D_x)
        (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hg_bnd z.1)
    rw [hfn1, integral_prod _ hint1]
    simpa [integral_const, probReal_univ, one_smul] using htwo
  have htail := measureReal_sum_of_causal_ge_le νSlot (virtualToReal delays)
    (twoPointCommonMartTerm P X r δ α η x₀ m delays J xStar)
    (B := (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) (γ' := γ / 2)
    (mul_nonneg (mul_nonneg (by positivity) (NNReal.coe_nonneg L₀)) hD_nn)
    (totalArrivals_le_horizon delays) ⟨div_pos hγ.1 zero_lt_two, by linarith [hγ.2]⟩
    (fun τ ↦ (hmb τ).1.comp measurable_dupCommonSample)
    (fun τ ω ↦ (hmb τ).2.1 (dupCommonSample ω))
    (fun τ k hk hkt ω z ↦ by
      dsimp only [twoPointCommonMartTerm]; rw [dupCommonSample_update]
      exact (hmb τ).2.2.1 k hk hkt (dupCommonSample ω) (z.1, (z.2, z.2)))
    h_zero
  rw [onePointProdMeasure_def]; rwa [one_div_div] at htail

/-- Finite-sample high-probability dynamic regret bound for Algorithm 2 with common random samples
(`ξ₁ = ξ, ξ₂ = ξ`, Remark 4, `3two-point.tex:419-440`), achieving confidence `≥ 1 - γ` for
`γ ∈ (0, 1]` without the delayed empirical-error cross term or quadratic empirical-error variance
term. -/
theorem twoPoint_common_dynamicRegret_highProb_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ}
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
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    1 - γ ≤ μ.real {ω |
      twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
          (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) (fun t i ↦ ξ t i ω) ≤
        (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) +
        2 * U * (dBar : ℝ) +
        (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
        (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) /
          (2 * η) +
        (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * (T : ℝ) +
        (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
          Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
        (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ))} := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let μ₁ := onePointProdMeasure (d := d) P m
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_onePointProdMeasure hd P m
  have hD_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  let Φ : Ω → OnePointSampleSpace d T Ξ m := fun ω t ↦ (u t ω, fun i ↦ ξ t i ω)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun t ↦
    (hu_meas t).prodMk (measurable_pi_iff.mpr (hξ_meas t))
  set B : ℝ := _
  have hreg_meas := measurable_twoPointCommon_dynamicRegret (P := P) (η := η) hX_cl hX_conv
    hball hr hδ0.le hδr hα hU hx₀ m delays xStar hJ_meas hJ_bound hJ_lip
  let badProd := {ω : OnePointSampleSpace d T Ξ m | B < twoPointDynamicRegret P X r δ α η x₀ m
    delays J xStar (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2)}
  let goodProd := {ω : OnePointSampleSpace d T Ξ m | twoPointDynamicRegret P X r δ α η x₀ m
    delays J xStar (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) ≤ B}
  have hreal_eq : μ.real {ω | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) (fun t i ↦ ξ t i ω) ≤ B} = 1 - μ₁.real badProd := by
    have hcompl : goodProd = badProdᶜ := by ext ω; simp [goodProd, badProd, not_lt]
    rw [show {ω | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
        (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) (fun t i ↦ ξ t i ω) ≤ B} = Φ ⁻¹' goodProd from rfl,
      measureReal_def,
      ← Measure.map_apply hΦ_meas (s := goodProd) (measurableSet_le hreg_meas measurable_const),
      map_eq_onePointProdMeasure hu_meas hξ_meas hu_law hξ_law hslot_indep huξ_indep hbatch_indep,
      ← measureReal_def, hcompl, measureReal_compl (measurableSet_lt measurable_const hreg_meas),
      probReal_univ]
  rw [hreal_eq]; suffices hbad_le : μ₁.real badProd ≤ γ by linarith
  cases T with
  | zero =>
    have hB_nn : 0 ≤ B := by
      dsimp only [B]; have := hα.1; have := cumulativeDelay_nonneg delays
      have := comparatorPathLength_nonneg 0 xStar
      have := Real.rpow_nonneg (Nat.cast_nonneg 0) (1 - a / 2); positivity
    have hempty : badProd = ∅ := Set.eq_empty_of_forall_notMem fun ω (hω : B < _) ↦ by
      simp only [twoPointDynamicRegret_def, Finset.univ_eq_empty, Finset.sum_empty] at hω; linarith
    rw [hempty, measureReal_empty]; exact hγ.1.le
  | succ N =>
    have hT_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    let thr (t : Fin (N + 1)) : ℝ :=
      (36 * U / α) * Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)))
    let err (t : Fin (N + 1)) (ω : OnePointSampleSpace d (N + 1) Ξ m) : ℝ :=
      twoPointSlotError P X r δ α η x₀ m delays J
        (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) t
    let Eks := {ω : OnePointSampleSpace d (N + 1) Ξ m | ∃ t : Fin (N + 1), thr t < err t ω}
    let Emart := {ω : OnePointSampleSpace d (N + 1) Ξ m |
      (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * ((N + 1 : ℕ) : ℝ) * Real.log (2 / γ)) <
        ∑ τ : Fin (totalArrivals delays),
          twoPointCommonMartTerm P X r δ α η x₀ m delays J xStar τ ω}
    have hlog_nn : 0 ≤ Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) :=
      Real.log_nonneg ((one_le_div hγ.1).mpr (by nlinarith [hγ.2, hT_ge1]))
    have hsub : badProd ⊆ Eks ∪ Emart := by
      intro ω hω; by_contra hmem
      simp only [Set.mem_union, Eks, Emart, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hmem
      have hdet := twoPointDynamicRegret_common_le_deterministic (P := P) hd hX_cl hX_conv hball
        hr hδ0 hδr hη hD_x hα hU hx₀ m hm_pos hd_le hJ_meas hJ_bound hJ_conv hJ_lip hxStar
        (fun s ↦ (ω s).1) (fun s ↦ (ω s).2)
      have herr_sum : (∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) ω) ≤
          (36 * c * U / α) * Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2) := by
        have hsplit : (∑ t : Fin (N + 1), thr t) = (36 * U / α) *
            Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
            ∑ t : Fin (N + 1), 1 / Real.sqrt (m t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; dsimp only [thr]
          rw [show Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / (2 * (m t : ℝ)) =
              (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) / (m t : ℝ) by ring,
            Real.sqrt_div (div_nonneg hlog_nn zero_le_two), one_div, div_eq_mul_inv]; ring
        calc ∑ τ : Fin (totalArrivals delays), err (virtualToReal delays τ) ω
            = ∑ t ∈ Finset.univ.image (virtualToReal delays), err t ω :=
              (Finset.sum_image fun _ _ _ _ h ↦ virtualToReal_injective delays h).symm
          _ ≤ ∑ t : Fin (N + 1), err t ω := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun t _ _ ↦
                twoPointSlotError_nonneg P X r δ α η x₀ m delays J _ _ _ t
          _ ≤ ∑ t : Fin (N + 1), thr t := Finset.sum_le_sum fun t _ ↦ hmem.1 t
          _ ≤ _ := by rw [hsplit]; have := hα.1; exact (mul_le_mul_of_nonneg_left hsamp
              (by positivity)).trans_eq (by ring)
      have hmart_eq : twoPointMartingaleSum P X r δ α η x₀ m delays J xStar
            (fun s ↦ (ω s).1) (fun s ↦ (ω s).2) (fun s ↦ (ω s).2) =
          ∑ τ : Fin (totalArrivals delays),
            twoPointCommonMartTerm P X r δ α η x₀ m delays J xStar τ ω := by
        rw [twoPointMartingaleSum_apply]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
        dsimp only [twoPointCommonMartTerm]; rw [twoPointMartTerm_apply, twoPointSlotGrad_def]; rfl
      have hlin := (mul_le_mul_of_nonneg_left herr_sum (show 0 ≤ (d : ℝ) * D_x / (2 * δ) by
        positivity)).trans_eq (by ring : ((d : ℝ) * D_x / (2 * δ)) * ((36 * c * U / α) *
          Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) *
          ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2)) = (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
          Real.sqrt (Real.log (8 * ((N + 1 : ℕ) : ℝ) / γ) / 2) * ((N + 1 : ℕ) : ℝ) ^ (1 - a / 2))
      change B < _ at hω; have hmart_le := hmem.2
      dsimp only [err, B] at hω hlin hmart_le; rw [hmart_eq] at hdet; linarith
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
      linarith [measureReal_ks_twoPointCommon_exists_prod_le (P := P) (η := η) (delays := delays)
        hd hX_conv hX_cl hball hr hδ0 hδr hα hU hγ hx₀ hm_pos hJ_meas hJ_bound hJ_lip,
        measureReal_twoPointCommonMartingale_prod_ge_le (P := P) (η := η) (m := m)
        (delays := delays) hd hX_conv hX_cl hball hr hδ0 hδr hα hU hD_x hγ hx₀ hxStar hJ_meas
        hJ_bound hJ_lip]))

private lemma twoPoint_common_rate_algebra {d T dBar : ℕ} (hT1 : 1 ≤ T)
    {r α U D_x γ a c D P_T S : ℝ} {L₀ : ℝ≥0}
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hD_x_nn : 0 ≤ D_x) (hr : 0 < r)
    (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 ≤ c) (hD_nn : 0 ≤ D)
    (hS_ge1 : 1 ≤ S) (hP_le_S : (max 1 (2 * dBar) : ℝ) * P_T ≤ 2 * S ^ 2) :
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * D +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) +
      (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * (T : ℝ) +
      (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
        Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
      (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      twoPointCommonRegretConst d r α U L₀ D_x c *
        (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) *
        (((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ)) := by
  intro δ η
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hTD_pos : 0 < (T : ℝ) + D := by linarith
  have hS_pos : 0 < S := by linarith
  let Lf : ℝ := 1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))
  let M : ℝ := ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ)
  have ⟨_, hsqrt_half_le, _, hsqrt2_le⟩ := sqrt_log_eight_le hT1 hγ
  have hLf1 : 1 ≤ Lf := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hT1_M : (T : ℝ) ^ (1 - a / 4) * S ≤ M := by
    dsimp only [M]; rw [add_mul]; have : (0 : ℝ) ≤ dBar :=
      dBar.cast_nonneg; linarith [show 0 ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S by positivity]
  have hTD_M : ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S ≤ M := by
    dsimp only [M]; rw [add_mul]; have : (0 : ℝ) ≤ dBar :=
      dBar.cast_nonneg; linarith [show 0 ≤ (T : ℝ) ^ (1 - a / 4) * S by positivity]
  have hlm {x : ℝ} (hx : x ≤ M) : x ≤ Lf * M := hx.trans (le_mul_of_one_le_left hM_nn hLf1)
  have hterm1 : (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) ≤ ((3 + D_x / r) * (L₀ : ℝ)) * Lf * M := by
    have hδT : δ * (T : ℝ) = (T : ℝ) ^ (1 - a / 4) * S := by
      dsimp only [δ]; rw [mul_assoc, mul_comm S, ← mul_assoc]; nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, show -a / 4 + 1 = 1 - a / 4 by ring]
    exact ((mul_le_mul_of_nonneg_left (hlm (hδT.le.trans hT1_M)) (show 0 ≤
      (3 + D_x / r) * (L₀ : ℝ) by positivity)).trans_eq' (by ring)).trans_eq (by ring)
  have hterm2 : 2 * U * (dBar : ℝ) ≤ (2 * U) * Lf * M :=
    (mul_le_mul_of_nonneg_left (hlm (by dsimp only [M]; linarith [show 0 ≤
      ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S by positivity])) (show 0 ≤
        2 * U by positivity)).trans_eq (by ring)
  have hterm3 : (L₀ : ℝ) ^ 2 * (d : ℝ) * η * D ≤ ((L₀ : ℝ) ^ 2 * (d : ℝ)) * Lf * M := by
    have hηD : η * D ≤ Lf * M := hlm <| calc
      η * D = ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * D * S := by dsimp only [η]; ring
        _ ≤ ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * ((T : ℝ) + D) * S := by gcongr; linarith
        _ = ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S := by
          nth_rw 2 [← Real.rpow_one ((T : ℝ) + D)]; rw [← Real.rpow_add hTD_pos, show (-1 / 2 : ℝ) +
            1 = 1 / 2 by norm_num]
        _ ≤ M := hTD_M
    exact ((mul_le_mul_of_nonneg_left hηD (show 0 ≤
      (L₀ : ℝ) ^ 2 * (d : ℝ) by positivity)).trans_eq' (by ring)).trans_eq (by ring)
  have hterm4 : (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) ≤
      ((3 * D_x ^ 2 + 4 * D_x) / 2) * Lf * M := by
    have hnum : 3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T ≤
      (3 * D_x ^ 2 + 4 * D_x) * S ^ 2 := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n :=
        2) hS_ge1) (by positivity : 0 ≤ 3 * D_x ^ 2)
      have := mul_le_mul_of_nonneg_left hP_le_S (mul_nonneg zero_le_two hD_x_nn); linarith
    calc _ ≤ ((3 * D_x ^ 2 + 4 * D_x) * S ^ 2) / (2 * η) :=
      div_le_div_of_nonneg_right hnum (by dsimp only [η]; positivity)
      _ = ((3 * D_x ^ 2 + 4 * D_x) / 2) * (((T : ℝ) + D) ^ (1 / 2 : ℝ) * S) := by
          dsimp only [η]; rw [show (-1 / 2 : ℝ) =
            -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hTD_pos.le]; field_simp [hS_pos.ne']
      _ ≤ ((3 * D_x ^ 2 + 4 * D_x) / 2) * (Lf * M) :=
        mul_le_mul_of_nonneg_left (hlm hTD_M) (by positivity)
      _ = _ := by ring
  have hT_half_TD : (T : ℝ) ^ (1 / 2 : ℝ) ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hT_pos.le (by linarith) (by norm_num)
  have hterm5 : (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * (T : ℝ) ≤
    ((L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * Lf * M := by
    have hηT : η * (T : ℝ) ≤ Lf * M := hlm <| calc
      η * (T : ℝ) = ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * (T : ℝ) * S := by dsimp only [η]; ring
        _ ≤ (T : ℝ) ^ (-1 / 2 : ℝ) * (T : ℝ) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hT_pos (by linarith : (T : ℝ) ≤
              (T : ℝ) + D) (by norm_num : (-1 / 2 : ℝ) ≤ 0)) hT_pos.le) hS_pos.le
        _ = (T : ℝ) ^ (1 / 2 : ℝ) * S := by
          nth_rw 2 [← Real.rpow_one (T : ℝ)]; rw [← Real.rpow_add hT_pos, show (-1 / 2 : ℝ) + 1 =
            1 / 2 by norm_num]
        _ ≤ ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S := mul_le_mul_of_nonneg_right hT_half_TD hS_pos.le
        _ ≤ M := hTD_M
    exact ((mul_le_mul_of_nonneg_left hηT (show 0 ≤ (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2 by
      positivity)).trans_eq' (by ring)).trans_eq (by ring)
  have hterm6 : (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
      Real.sqrt (Real.log (8 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) ≤
      (18 * c * (d : ℝ) * U * D_x / α) * Lf * M := by
    have hpow : (T : ℝ) ^ (1 - a / 2) / δ ≤ M := calc
      (T : ℝ) ^ (1 - a / 2) / δ = (T : ℝ) ^ (1 - a / 4) * (1 / S) := by
          dsimp only [δ]; rw [← show (T : ℝ) ^ (1 - a / 2) / (T : ℝ) ^ (-a / 4) =
            (T : ℝ) ^ (1 - a / 4) by rw [show -a / 4 = -(a / 4) by ring, Real.rpow_neg hT_pos.le,
              div_inv_eq_mul, ← Real.rpow_add hT_pos]; congr 1; ring]; ring
      _ ≤ (T : ℝ) ^ (1 - a / 4) * S := by
        gcongr; exact (one_div_le_one_div_of_le zero_lt_one hS_ge1).trans (by simpa using hS_ge1)
      _ ≤ M := hT1_M
    have := hα.1
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_half_le (show 0 ≤
      18 * c * (d : ℝ) * U * D_x / α by positivity)) hpow (by positivity)
        (by positivity)).trans_eq' (by ring)
  have hterm7 : (1 + (d : ℝ)) * (L₀ : ℝ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      (2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) * Lf * M := by
    have hT_half_M : Real.sqrt (T : ℝ) ≤ M := by
      rw [Real.sqrt_eq_rpow]
      exact (hT_half_TD.trans (le_mul_of_one_le_right (by positivity) hS_ge1)).trans hTD_M
    calc _ = ((1 + (d : ℝ)) * (L₀ : ℝ) * D_x) *
          (Real.sqrt (T : ℝ) * Real.sqrt (2 * Real.log (2 / γ))) := by
          rw [show 2 * (T : ℝ) * Real.log (2 / γ) =
            (T : ℝ) * (2 * Real.log (2 / γ)) by ring, Real.sqrt_mul hT_pos.le]
      _ ≤ ((1 + (d : ℝ)) * (L₀ : ℝ) * D_x) * (M * (2 * Lf)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hT_half_M hsqrt2_le (Real.sqrt_nonneg _) hM_nn) (by positivity)
      _ = _ := by ring
  calc _ ≤ ((3 + D_x / r) * (L₀ : ℝ)) * Lf * M + (2 * U) * Lf * M +
        ((L₀ : ℝ) ^ 2 * (d : ℝ)) * Lf * M + ((3 * D_x ^ 2 + 4 * D_x) / 2) * Lf * M +
        ((L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * Lf * M + (18 * c * (d : ℝ) * U * D_x / α) * Lf * M +
        (2 * (1 + (d : ℝ)) * (L₀ : ℝ) * D_x) * Lf * M := by
          linarith only [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7]
    _ = twoPointCommonRegretConst d r α U L₀ D_x c * Lf * M := by
      rw [twoPointCommonRegretConst_def]; ring

/-- **Remark 4 (`\label{remark:common random samples}`, `3two-point.tex:419-440`)**: when both
perturbed actions share common random samples `ξ`, Algorithm 2 with `1 ≤ dBar`,
`δ = T^(-a / 4) √(1 + dBar * P_T)`, and `η = (T + D_T)^(-1 / 2) √(1 + dBar * P_T)` achieves
high-probability dynamic regret
`≤ C_common · (1 + √(log(8 T / γ))) · ((T^(1 - a / 4) + (T + D_T)^(1 / 2)) √(1 + dBar * P_T) +
dBar)` with probability at least `1 - γ` for every `P_T ≥ 0` (without requiring `1 ≤ P_T` or
inflating `S` by `+ dBar`). -/
theorem remark_commonRandomSamples {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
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
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S
    1 - γ ≤ μ.real {ω | twoPointDynamicRegret P X r δ α η x₀ m delays J xStar
      (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) (fun t i ↦ ξ t i ω) ≤
      twoPointCommonRegretConst d r α U L₀ D_x c *
        (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) *
        (((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ))} := by
  let D : ℝ := cumulativeDelay delays
  let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
  have hPT_nn := comparatorPathLength_nonneg T xStar
  have hS_ge1 : 1 ≤ S :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg dBar) hPT_nn))
  have hP_le_S : (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar ≤ 2 * S ^ 2 := by
    have hmax := max_one_two_dBar_mul_le_two_one_add (dBar := dBar) hPT_nn
    rwa [max_eq_right (Nat.one_le_cast.mpr hdBar)] at hmax
  have hδ0 : 0 < (T : ℝ) ^ (-a / 4) * S :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT1) _) (by linarith)
  have hη0 : 0 < ((T : ℝ) + D) ^ (-1 / 2 : ℝ) * S := mul_pos (Real.rpow_pos_of_pos (by
    linarith [horizon_add_cumulativeDelay_ge_one delays hT1]) _) (by linarith)
  have hc := nonneg_of_sum_inv_sqrt_le hT1 hsamp
  exact (twoPoint_common_dynamicRegret_highProb_le (P := P) hd hX_conv hX_cl hball hr hδ0 hδ_lt
    hη0 hα hU hD_x hγ hc hx₀ hxStar hm_pos hsamp hd_le hJ_meas hJ_bound hJ_conv hJ_lip hu_meas
    hξ_meas hu_law hξ_law hslot_indep huξ_indep hbatch_indep (a := a)).trans
    (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans (twoPoint_common_rate_algebra hT1 hα hU
      (diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x) hr hγ hc
      (cumulativeDelay_nonneg delays) hS_ge1 hP_le_S))

end CommonRandomSamples

/-! ### 2. Polynomial Batch-Sampling Specializations (Theorem 2) -/

section PolynomialSampling

/-- **Theorem 2 (general `P_T ≥ 0`, polynomial sampling schedule)**: when `1 ≤ dBar`, `0 < b`,
and `0 ≤ a < 2`, instantiating Algorithm 2 with `m_t = ⌈b (T - t)^a⌉`
(`polySamplingSchedule b a T`) yields high-probability dynamic regret
`≤ C(b, a) · (1 + √(log(8 T / γ))) · ((T^(1 - a / 4) + (T + D_T)^(1 / 2)) √(1 + dBar * P_T +
dBar) + dBar)` with `c = 1 / (√b * (1 - a / 2))`. -/
theorem theorem_twoPoint_poly_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ b a : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (polySamplingSchedule b a T t) → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hb : 0 < b)
    (ha0 : 0 ≤ a) (ha2 : a < 2) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar + (dBar : ℝ)) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar + (dBar : ℝ))))
    (hxStar : ∀ t < T, xStar t ∈ X) (hd_le : ∀ t : Fin T, delays t ≤ dBar)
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
    let c : ℝ := 1 / (Real.sqrt b * (1 - a / 2))
    1 - γ ≤ μ.real {ω | twoPointDynamicRegret P X r δ α η x₀ (polySamplingSchedule b a T)
      delays J xStar (u ω) (ξ₁ ω) (ξ₂ ω) ≤ twoPointRegretConst d r α U L₀ D_x c *
      (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) * (((T : ℝ) ^ (1 - a / 4) +
      ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ))} :=
  theorem_twoPoint_general hd hT1 hdBar hX_conv hX_cl hball hr hα hU hD_x hγ hδ_lt hx₀ hxStar
    (polySamplingSchedule_pos hb a) (sum_inv_sqrt_polySamplingSchedule_le hb ha0 ha2 T)
    hd_le hJ_meas hJ_bound hJ_conv hJ_lip hu_meas hu_law hξ₁_meas hξ₁_law hξ₁_indep
    hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep hu_batch_indep hslot_indep

/-- **Theorem 2 (`1 ≤ P_T`, polynomial sampling schedule)**: when `1 ≤ dBar`, `1 ≤ P_T`,
`0 < b`, and `0 ≤ a < 2`, instantiating Algorithm 2 with `m_t = ⌈b (T - t)^a⌉`
(`polySamplingSchedule b a T`) yields high-probability dynamic regret
`≤ C(b, a) · (1 + √(log(8 T / γ))) · ((T^(1 - a / 4) + (T + D_T)^(1 / 2)) √(1 + dBar * P_T) +
dBar)` with `c = 1 / (√b * (1 - a / 2))`. -/
theorem theorem_twoPoint_poly {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ b a : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Ω → Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₂ : Ω → ∀ t : Fin T, Fin (polySamplingSchedule b a T t) → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hPT : 1 ≤ comparatorPathLength T xStar)
    (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hb : 0 < b)
    (ha0 : 0 ≤ a) (ha2 : a < 2) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X) (hd_le : ∀ t : Fin T, delays t ≤ dBar)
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
    let c : ℝ := 1 / (Real.sqrt b * (1 - a / 2))
    1 - γ ≤ μ.real {ω | twoPointDynamicRegret P X r δ α η x₀ (polySamplingSchedule b a T)
      delays J xStar (u ω) (ξ₁ ω) (ξ₂ ω) ≤ twoPointRegretConst d r α U L₀ D_x c *
      (1 + Real.sqrt (Real.log (8 * (T : ℝ) / γ))) * (((T : ℝ) ^ (1 - a / 4) +
      ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ))} :=
  theorem_twoPoint hd hT1 hdBar hPT hX_conv hX_cl hball hr hα hU hD_x hγ hδ_lt hx₀ hxStar
    (polySamplingSchedule_pos hb a) (sum_inv_sqrt_polySamplingSchedule_le hb ha0 ha2 T)
    hd_le hJ_meas hJ_bound hJ_conv hJ_lip hu_meas hu_law hξ₁_meas hξ₁_law hξ₁_indep
    hξ₂_meas hξ₂_law hξ₂_indep hbatch_indep hu_batch_indep hslot_indep

end PolynomialSampling

/-! ### 3. Algorithm 2 vs. Algorithm 1 Comparison (Remark 5) -/

section Remark5

/-- **Remark 5 (`a ≥ 1` rate domination)**: when `1 ≤ a`, Algorithm 2's unified spatial/delay rate
`(T^(1 - a / 4) + (T + D)^(1 / 2)) S + dBar` is dominated by `2 ((T + D)^(3 / 4) S + dBar)`,
matching the Theorem 1(2) regret order of Algorithm 1. -/
theorem remark_twoPoint_dominates_onePoint_ge_one {T dBar : ℕ} (hT1 : 1 ≤ T) {D a S : ℝ}
    (hD : 0 ≤ D) (ha1 : 1 ≤ a) (hS : 0 ≤ S) :
    ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ) ≤
      2 * (((T : ℝ) + D) ^ (3 / 4 : ℝ) * S + (dBar : ℝ)) := by
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have h1 : (T : ℝ) ^ (1 - a / 4) ≤ ((T : ℝ) + D) ^ (3 / 4 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)).trans
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
  have h2 : ((T : ℝ) + D) ^ (1 / 2 : ℝ) ≤ ((T : ℝ) + D) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg dBar
  nlinarith

/-- **Remark 5 (`0 < a < 1` exact Theorem 1 domination)**: for `0 < a < 1`, under the standing
parameter feasibility `δ = T^(-a / 4) S ≤ r`, Algorithm 2's unified spatial/delay rate
`(T^(1 - a / 4) + (T + D)^(1 / 2)) S + dBar` is dominated (up to `max 3 (1 + 2 r)`) by Theorem
1(1)'s exact regret order
`((T^(1 - a / 4) + (T + D)^(3 a / 4)) S + (T + D)^(-3 a / 4) T^(a / 4) D + dBar)` for all
`D ≥ 0`. -/
theorem remark_twoPoint_dominates_onePoint_lt_one {T dBar : ℕ} (hT1 : 1 ≤ T) {D a r S : ℝ}
    (hD : 0 ≤ D) (ha0 : 0 < a) (ha1 : a < 1) (hS : 0 ≤ S) (hδ : (T : ℝ) ^ (-a / 4) * S ≤ r) :
    ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ) ≤
      max 3 (1 + 2 * r) *
        (((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S +
          ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D + (dBar : ℝ)) := by
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hTD1 : (1 : ℝ) ≤ (T : ℝ) + D := by linarith
  have hTD_pos : 0 < (T : ℝ) + D := by linarith
  have hC1 : (1 : ℝ) ≤ max 3 (1 + 2 * r) := le_trans (by norm_num) (le_max_left _ _)
  set A : ℝ := ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S
  set B : ℝ := ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have htermA : (T : ℝ) ^ (1 - a / 4) * S ≤ A := by
    dsimp only [A]; rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
  have hAB : ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S ≤
      max 3 (1 + 2 * r) * (A + B) := by
    by_cases hDT : D ≤ (T : ℝ)
    · have hsqrt2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hTD_le : ((T : ℝ) + D) ^ (1 / 2 : ℝ) ≤ 2 * (T : ℝ) ^ (1 - a / 4) := calc
        ((T : ℝ) + D) ^ (1 / 2 : ℝ) ≤ (2 * (T : ℝ)) ^ (1 / 2 : ℝ) := by gcongr; linarith
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hT_pos.le
        _ ≤ 2 * (T : ℝ) ^ (1 - a / 4) := mul_le_mul hsqrt2
            (Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)) (by positivity) (by norm_num)
      have h3 : ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S ≤ 3 * (A + B) := by
        have := mul_le_mul_of_nonneg_right hTD_le hS; linarith [htermA, hB_nn]
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hA_nn hB_nn))
    · have hTD : (T : ℝ) < D := not_le.mp hDT
      by_cases ha23 : 2 / 3 ≤ a
      · have h1 : ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S ≤ 1 * (A + B) := by
          have := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hTD1 (by linarith : (1 / 2 : ℝ) ≤ 3 * a / 4)) hS
          dsimp only [A]; linarith [hB_nn]
        exact h1.trans (mul_le_mul_of_nonneg_right hC1 (add_nonneg hA_nn hB_nn))
      · have ha_lt23 : a < 2 / 3 := not_le.mp ha23
        have hS_le : S ≤ r * (T : ℝ) ^ (a / 4) := calc
          S = ((T : ℝ) ^ (-a / 4) * S) * (T : ℝ) ^ (a / 4) := by
              rw [mul_comm _ S, mul_assoc, ← Real.rpow_add hT_pos,
                show -a / 4 + a / 4 = 0 by ring, Real.rpow_zero, mul_one]
          _ ≤ r * (T : ℝ) ^ (a / 4) := by gcongr
        have hTD_half : ((T : ℝ) + D) ^ (1 / 2 : ℝ) ≤ 2 * ((T : ℝ) + D) ^ (-3 * a / 4) * D := calc
          ((T : ℝ) + D) ^ (1 / 2 : ℝ) ≤ ((T : ℝ) + D) ^ (1 - 3 * a / 4) :=
            Real.rpow_le_rpow_of_exponent_le hTD1 (by linarith [ha_lt23])
          _ = ((T : ℝ) + D) ^ (-3 * a / 4) * ((T : ℝ) + D) := by
              conv_rhs => rhs; rw [← Real.rpow_one ((T : ℝ) + D)]
              rw [← Real.rpow_add hTD_pos, show -3 * a / 4 + 1 = 1 - 3 * a / 4 by ring]
          _ ≤ ((T : ℝ) + D) ^ (-3 * a / 4) * (2 * D) := by gcongr; linarith [hTD]
          _ = 2 * ((T : ℝ) + D) ^ (-3 * a / 4) * D := by ring
        have htermB : ((T : ℝ) + D) ^ (1 / 2 : ℝ) * S ≤ (2 * r) * B :=
          (mul_le_mul hTD_half hS_le hS (by positivity)).trans_eq (by dsimp only [B]; ring)
        have hcomb : ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S ≤
            1 * A + (2 * r) * B := by rw [add_mul]; exact add_le_add (by linarith [htermA]) htermB
        have hC2r : 2 * r ≤ max 3 (1 + 2 * r) := le_trans (by linarith) (le_max_right _ _)
        exact hcomb.trans (by rw [mul_add]; gcongr)
  calc _ ≤ max 3 (1 + 2 * r) * (A + B) + max 3 (1 + 2 * r) * (dBar : ℝ) :=
        add_le_add hAB (le_mul_of_one_le_left (Nat.cast_nonneg dBar) hC1)
    _ = max 3 (1 + 2 * r) * (A + B + (dBar : ℝ)) := by ring

/-- **Remark 5 (`0 < a < 1` conservative Remark 1 comparison)**: for `0 < a < 1`, Algorithm 2's
unified spatial/delay rate `(T^(1 - a / 4) + (T + D)^(1 / 2)) S + dBar` is also dominated by
`2 ((T + D)^(1 - a / 4) S + dBar)`, matching Remark 1's conservative one-point rate order. -/
theorem remark_twoPoint_le_conservative_onePoint_lt_one {T dBar : ℕ} (hT1 : 1 ≤ T) {D a S : ℝ}
    (hD : 0 ≤ D) (ha0 : 0 < a) (ha1 : a < 1) (hS : 0 ≤ S) :
    ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ) ≤
      2 * (((T : ℝ) + D) ^ (1 - a / 4) * S + (dBar : ℝ)) := by
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have h1 := Real.rpow_le_rpow (by linarith) (by linarith : (T : ℝ) ≤ (T : ℝ) + D)
    (by linarith : 0 ≤ 1 - a / 4)
  have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (T : ℝ) + D)
    (by linarith : (1 / 2 : ℝ) ≤ 1 - a / 4)
  have : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg dBar
  nlinarith

/-- **Remark 5 (cumulative-delay exponent non-strict domination)**: for all `a : ℝ`, Algorithm 2's
cumulative-delay exponent `1 / 2` is strictly smaller than Algorithm 1's unified exponent
`1 - min 1 a / 4`, yielding `(T + D)^(1 / 2) ≤ (T + D)^(1 - min 1 a / 4)` whenever `1 ≤ T + D`. -/
theorem remark_twoPoint_delay_exponent_le {T : ℕ} (hT1 : 1 ≤ T) {D : ℝ} (hD : 0 ≤ D) (a : ℝ) :
    (1 / 2 : ℝ) ≤ 1 - min 1 a / 4 ∧
      ((T : ℝ) + D) ^ (1 / 2 : ℝ) ≤ ((T : ℝ) + D) ^ (1 - min 1 a / 4) := by
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  exact ⟨by linarith [min_le_left (1 : ℝ) a],
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left (1 : ℝ) a])⟩

/-- **Remark 5 (cumulative-delay exponent strict domination)**: whenever `1 < T + D` (e.g. `1 ≤ T`
and `0 < D`, or `2 ≤ T` and `0 ≤ D`), Algorithm 2's cumulative-delay factor `(T + D)^(1 / 2)` is
strictly smaller than Algorithm 1's `(T + D)^(1 - min 1 a / 4)` for every `a : ℝ`. -/
theorem remark_twoPoint_delay_exponent_lt {T : ℕ} {D : ℝ} (hTD : 1 < (T : ℝ) + D) (a : ℝ) :
    (1 / 2 : ℝ) < 1 - min 1 a / 4 ∧
      ((T : ℝ) + D) ^ (1 / 2 : ℝ) < ((T : ℝ) + D) ^ (1 - min 1 a / 4) :=
  ⟨by linarith [min_le_left (1 : ℝ) a],
    Real.rpow_lt_rpow_of_exponent_lt hTD (by linarith [min_le_left (1 : ℝ) a])⟩

/-- **Remark 5 (strict horizon-exponent improvement for `1 < a`)**: when `1 < a` and `1 < T`,
Algorithm 2's horizon exponent `1 - a / 4` is strictly smaller than Algorithm 1's saturated
exponent `3 / 4`, yielding `T ^ (1 - a / 4) < T ^ (3 / 4)`. -/
theorem remark_twoPoint_horizon_exponent_lt {T : ℕ} (hT2 : 2 ≤ T) {a : ℝ} (ha1 : 1 < a) :
    1 - a / 4 < (3 / 4 : ℝ) ∧ (T : ℝ) ^ (1 - a / 4) < (T : ℝ) ^ (3 / 4 : ℝ) :=
  ⟨by linarith,
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < T)) (by linarith)⟩

/-- **Remark 5 (bounded-delay horizon order)**: under `delays t ≤ dBar`, `1 ≤ T`, and `a ≤ 2`,
the cumulative virtual delay satisfies `D_T ≤ 2 * dBar * T` and Algorithm 2's spatial/delay rate
factor reduces to `(1 + √(1 + 2 * dBar)) * T^(1 - a / 4) * S + dBar`, approaching
`O(√(T * (1 + dBar * P_T)))` as `a → 2⁻` when `dBar` is independent of `T`. -/
theorem remark_twoPoint_boundedDelay_horizon_order {T dBar : ℕ} (hT1 : 1 ≤ T)
    {delays : Fin T → ℕ} (hd_le : ∀ t : Fin T, delays t ≤ dBar) {a S : ℝ} (ha2 : a ≤ 2)
    (hS : 0 ≤ S) :
    ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + cumulativeDelay delays) ^ (1 / 2 : ℝ)) * S + (dBar : ℝ) ≤
      (1 + Real.sqrt (1 + 2 * (dBar : ℝ))) * (T : ℝ) ^ (1 - a / 4) * S + (dBar : ℝ) := by
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hD_le : cumulativeDelay delays ≤ 2 * (dBar : ℝ) * (T : ℝ) :=
    (cumulativeDelay_le_two_mul_totalArrivals hd_le).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (totalArrivals_le_horizon delays))
        (by positivity))
  have hhalf_le : ((T : ℝ) + cumulativeDelay delays) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (1 + 2 * (dBar : ℝ)) * (T : ℝ) ^ (1 - a / 4) := calc
    ((T : ℝ) + cumulativeDelay delays) ^ (1 / 2 : ℝ)
        ≤ ((1 + 2 * (dBar : ℝ)) * (T : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow
          (by linarith [cumulativeDelay_nonneg delays]) (by linarith) (by norm_num)
    _ = Real.sqrt (1 + 2 * (dBar : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by linarith), Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt (1 + 2 * (dBar : ℝ)) * (T : ℝ) ^ (1 - a / 4) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)) (Real.sqrt_nonneg _)
  nlinarith

end Remark5

end Papers.arxiv_2409_16866
