module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Yao's Minimax Principle and Confidence Amplification for Non-Adaptive Testers

This module proves Yao's minimax principle (`thm:yao-minimax`, `prelims.tex:96-101`) for
arbitrary-probability-space randomized non-adaptive convexity and tolerant convexity testers,
together with two-distribution distinguishability reductions (`yao_two_distributions`) and 45-fold
majority-vote confidence amplification (`RandNonAdaptiveAlg.amplify45`) used in Sections 5 and 6 to
handle promise distributions that satisfy the close/far guarantee with probability $\ge 1/2$.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_17958

/-- Correctness of a deterministic non-adaptive algorithm on instance $K$ for the
$(\varepsilon_1, \varepsilon_2)$-tolerant testing promise (`prelims.tex:94`): outputs `true` if
$\mathrm{dist}(K, \mathcal{P}_{\mathrm{conv}}) \le \varepsilon_1$, outputs `false` if
$\mathrm{dist}(K, \mathcal{P}_{\mathrm{conv}}) \ge \varepsilon_2$, and is vacuously correct when
$\varepsilon_1 < \mathrm{dist}(K, \mathcal{P}_{\mathrm{conv}}) < \varepsilon_2$. -/
@[expose]
def IsCorrectTolerant {n q : ℕ} (ε₁ ε₂ : ℝ) (A : DetNonAdaptiveAlg n q)
    (K : Set (Euc n)) : Prop :=
  (distToConvex K ≤ ε₁ → A.evalSet K = true) ∧
    (ε₂ ≤ distToConvex K → A.evalSet K = false)

/-- Fubini bridge for non-adaptive algorithms: averaging `P.real {ω ∈ G | A.run r = b}` over
`r ~ A.coin` equals integrating `G.indicator (coin-prob of b)` over `ω ~ P`. -/
theorem integral_coin_evalSet_eq {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (inst : Ω → Set (Euc n))
    (hinst : Measurable fun p : Ω × Euc n ↦ @decide (p.2 ∈ inst p.1) (Classical.propDecidable _))
    {G : Set Ω} (hGm : MeasurableSet G) (b : Bool) :
    ∫ r, P.real {ω | ω ∈ G ∧ (A.run r).evalSet (inst ω) = b} ∂A.coin =
      ∫ ω, G.indicator (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst ω') = b}) ω ∂P := by
  let E : Set (A.State × Ω) := {p | p.2 ∈ G ∧ (A.run p.1).evalSet (inst p.2) = b}
  have hEm : MeasurableSet E :=
    (hGm.preimage measurable_snd).inter
      ((A.measurable_evalSet_prod hinst) (measurableSet_singleton b))
  have h1 : ∫⁻ r, P {ω | (r, ω) ∈ E} ∂A.coin = (A.coin.prod P) E :=
    (Measure.prod_apply hEm).symm
  have h2 : ∫⁻ ω, A.coin {r | (r, ω) ∈ E} ∂P = (A.coin.prod P) E :=
    (Measure.prod_apply_symm hEm).symm
  have hi1 : ∫ r, P.real {ω | (r, ω) ∈ E} ∂A.coin = ((A.coin.prod P) E).toReal := by
    simp only [measureReal_def]
    exact (integral_toReal (measurable_measure_prodMk_left hEm).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans (congrArg ENNReal.toReal h1)
  have hi2 : ∫ ω, G.indicator (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst ω') = b}) ω ∂P =
      ((A.coin.prod P) E).toReal := by
    have heq : (fun ω ↦ G.indicator
        (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst ω') = b}) ω) =
        fun ω ↦ (A.coin {r | (r, ω) ∈ E}).toReal := by
      funext ω
      by_cases hω : ω ∈ G <;> simp [E, hω, measureReal_def]
    rw [heq]
    exact (integral_toReal (measurable_measure_prodMk_right hEm).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans (congrArg ENNReal.toReal h2)
  exact hi1.trans hi2.symm

/-- **Yao's Principle (`thm:yao-minimax`, `prelims.tex:96-101`)**: if `P` is a probability
distribution over instances `inst` partitioned into measurable close, far, and intermediate sets
(`Gyes`, `Gno`, and `(Gyes ∪ Gno)ᶜ`) such that every $q$-query deterministic non-adaptive algorithm
is correct on `inst ω` with probability at most $c < 2/3$, then no $q$-query randomized
non-adaptive algorithm is an $(\varepsilon_1, \varepsilon_2)$-tolerant convexity tester. -/
theorem yao_minimax {n q : ℕ} {ε₁ ε₂ c : ℝ} (hε : ε₁ < ε₂) (hc : c < 2 / 3)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (inst : Ω → Set (Euc n))
    (hinst : Measurable fun p : Ω × Euc n ↦ @decide (p.2 ∈ inst p.1) (Classical.propDecidable _))
    {Gyes Gno : Set Ω} (hGyes : MeasurableSet Gyes) (hGno : MeasurableSet Gno)
    (hyes : ∀ ω, distToConvex (inst ω) ≤ ε₁ ↔ ω ∈ Gyes)
    (hno : ∀ ω, ε₂ ≤ distToConvex (inst ω) ↔ ω ∈ Gno)
    (hdet : ∀ A₀ : DetNonAdaptiveAlg n q,
      P.real {ω | IsCorrectTolerant ε₁ ε₂ A₀ (inst ω)} ≤ c) :
    ¬ ∃ A : RandNonAdaptiveAlg n q, IsNonAdaptiveTolerantConvexityTester A ε₁ ε₂ := by
  rintro ⟨A, hA⟩
  have hdisj : Disjoint Gyes Gno := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    linarith [(hyes ω).2 h1, (hno ω).2 h2]
  let Gmid : Set Ω := (Gyes ∪ Gno)ᶜ
  have hGmid : MeasurableSet Gmid := (hGyes.union hGno).compl
  let f1 : A.State → ℝ := fun r ↦ P.real {ω | ω ∈ Gyes ∧ (A.run r).evalSet (inst ω) = true}
  let f2 : A.State → ℝ := fun r ↦ P.real {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst ω) = false}
  let f3 : A.State → ℝ := fun _ ↦ P.real Gmid
  have hf1m : Measurable f1 := by
    unfold f1; simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      ((hGyes.preimage measurable_snd).inter
        ((A.measurable_evalSet_prod hinst) (measurableSet_singleton true))))
  have hf2m : Measurable f2 := by
    unfold f2; simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      ((hGno.preimage measurable_snd).inter
        ((A.measurable_evalSet_prod hinst) (measurableSet_singleton false))))
  have hf1i : Integrable f1 A.coin :=
    Integrable.of_bound hf1m.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hf2i : Integrable f2 A.coin :=
    Integrable.of_bound hf2m.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hf3i : Integrable f3 A.coin := integrable_const _
  have hsub (r : A.State) : f1 r + f2 r + f3 r ≤
      P.real {ω | IsCorrectTolerant ε₁ ε₂ (A.run r) (inst ω)} := by
    have hsec : Measurable fun ω ↦ (A.run r).evalSet (inst ω) :=
      (A.measurable_evalSet_prod hinst).comp (measurable_const.prodMk measurable_id)
    have hm2 : MeasurableSet {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst ω) = false} :=
      hGno.inter (hsec (measurableSet_singleton false))
    have hd12 : Disjoint {ω | ω ∈ Gyes ∧ (A.run r).evalSet (inst ω) = true}
        {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst ω) = false} :=
      Disjoint.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1) hdisj
    have hd123 : Disjoint ({ω | ω ∈ Gyes ∧ (A.run r).evalSet (inst ω) = true} ∪
        {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst ω) = false}) Gmid := by
      rw [Set.disjoint_left]
      rintro ω (h | h) hmid
      · exact hmid (Or.inl h.1)
      · exact hmid (Or.inr h.1)
    rw [show f1 r + f2 r + f3 r =
        P.real (({ω | ω ∈ Gyes ∧ (A.run r).evalSet (inst ω) = true} ∪
          {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst ω) = false}) ∪ Gmid) by
        rw [measureReal_union hd123 hGmid, measureReal_union hd12 hm2]]
    refine measureReal_mono ?_
    rintro ω ((⟨h1, h2⟩ | ⟨h1, h2⟩) | hmid)
    · exact ⟨fun _ ↦ h2, fun hfar ↦ False.elim (by linarith [(hyes ω).2 h1])⟩
    · exact ⟨fun hcl ↦ False.elim (by linarith [(hno ω).2 h1]), fun _ ↦ h2⟩
    · exact ⟨fun hcl ↦ False.elim (hmid (Or.inl ((hyes ω).1 hcl))),
        fun hfar ↦ False.elim (hmid (Or.inr ((hno ω).1 hfar)))⟩
  have hi1 : 2 / 3 * P.real Gyes ≤ ∫ r, f1 r ∂A.coin := by
    rw [show ∫ r, f1 r ∂A.coin = _ from integral_coin_evalSet_eq A P inst hinst hGyes true,
      ← integral_indicator_one hGyes, ← integral_const_mul]
    have hgi : Integrable (fun ω ↦ Gyes.indicator
        (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst ω') = true}) ω) P := by
      have hm : Measurable fun ω ↦ A.coin.real {r | (A.run r).evalSet (inst ω) = true} := by
        simp only [measureReal_def]
        exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right
          ((A.measurable_evalSet_prod hinst) (measurableSet_singleton true)))
      exact (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)).indicator hGyes
    refine integral_mono (((integrable_const _).indicator hGyes).const_mul _) hgi fun ω ↦ ?_
    by_cases hω : ω ∈ Gyes
    · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one]
      exact hA.1 (inst ω) ((hyes ω).2 hω)
    · simp [hω]
  have hi2 : 2 / 3 * P.real Gno ≤ ∫ r, f2 r ∂A.coin := by
    rw [show ∫ r, f2 r ∂A.coin = _ from integral_coin_evalSet_eq A P inst hinst hGno false,
      ← integral_indicator_one hGno, ← integral_const_mul]
    have hgi : Integrable (fun ω ↦ Gno.indicator
        (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst ω') = false}) ω) P := by
      have hm : Measurable fun ω ↦ A.coin.real {r | (A.run r).evalSet (inst ω) = false} := by
        simp only [measureReal_def]
        exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right
          ((A.measurable_evalSet_prod hinst) (measurableSet_singleton false)))
      exact (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)).indicator hGno
    refine integral_mono (((integrable_const _).indicator hGno).const_mul _) hgi fun ω ↦ ?_
    by_cases hω : ω ∈ Gno
    · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one]
      exact hA.2 (inst ω) ((hno ω).2 hω)
    · simp [hω]
  have hi3 : ∫ r, f3 r ∂A.coin = P.real Gmid := by
    simp [f3]
  have htot : P.real Gyes + P.real Gno + P.real Gmid = 1 := by
    have hu1 : P.real (Gyes ∪ Gno) = P.real Gyes + P.real Gno :=
      measureReal_union hdisj hGno
    have hu2 : P.real ((Gyes ∪ Gno) ∪ Gmid) = P.real (Gyes ∪ Gno) + P.real Gmid :=
      measureReal_union disjoint_compl_right hGmid
    have huniv : (Gyes ∪ Gno) ∪ Gmid = univ := union_compl_self _
    linarith [hu1, hu2, show P.real ((Gyes ∪ Gno) ∪ Gmid) = 1 by rw [huniv, probReal_univ]]
  have hsum_int : 2 / 3 ≤ ∫ r, ((f1 r + f2 r) + f3 r) ∂A.coin := by
    have h12 : Integrable (fun r ↦ f1 r + f2 r) A.coin := hf1i.add hf2i
    rw [integral_add h12 hf3i, integral_add hf1i hf2i, hi3]
    have hmid_nn : 0 ≤ P.real Gmid := measureReal_nonneg
    linarith
  obtain ⟨r₀, hr₀⟩ := exists_ge_integral_prob A.coin ((hf1i.add hf2i).add hf3i)
  have hr₀' : ∫ r, ((f1 r + f2 r) + f3 r) ∂A.coin ≤ f1 r₀ + f2 r₀ + f3 r₀ := hr₀
  have hc_le : 2 / 3 ≤ c :=
    (hsum_int.trans hr₀').trans ((hsub r₀).trans (hdet (A.run r₀)))
  linarith

/-- **Two-distribution Yao distinguishing lemma**: if `A` accepts every instance in `Gyes` with
probability at least `α` and rejects every instance in `Gno` with probability at least `α`, then
some deterministic $q$-query non-adaptive algorithm `A₀` satisfies
`Pyes[accept] - Pno[accept] ≥ (pYes + pNo) * α - 1` (without requiring measurability of
`distToConvex`). -/
theorem yao_two_distributions {n q : ℕ} {α pYes pNo : ℝ} (hα : 0 ≤ α)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Pyes : Measure Ω₁) [IsProbabilityMeasure Pyes]
    (Pno : Measure Ω₂) [IsProbabilityMeasure Pno]
    (inst₁ : Ω₁ → Set (Euc n)) (inst₂ : Ω₂ → Set (Euc n))
    (hinst₁ : Measurable fun p : Ω₁ × Euc n ↦ @decide (p.2 ∈ inst₁ p.1) (Classical.propDecidable _))
    (hinst₂ : Measurable fun p : Ω₂ × Euc n ↦ @decide (p.2 ∈ inst₂ p.1) (Classical.propDecidable _))
    {Gyes : Set Ω₁} {Gno : Set Ω₂} (hGyes : MeasurableSet Gyes) (hGno : MeasurableSet Gno)
    (hpYes : pYes ≤ Pyes.real Gyes) (hpNo : pNo ≤ Pno.real Gno)
    (A : RandNonAdaptiveAlg n q)
    (hAcc : ∀ ω ∈ Gyes, α ≤ A.acceptProb (inst₁ ω))
    (hRej : ∀ ω ∈ Gno, α ≤ A.rejectProb (inst₂ ω)) :
    ∃ A₀ : DetNonAdaptiveAlg n q,
      (pYes + pNo) * α - 1 ≤
        Pyes.real {ω | A₀.evalSet (inst₁ ω) = true} -
          Pno.real {ω | A₀.evalSet (inst₂ ω) = true} := by
  let fy : A.State → ℝ := fun r ↦ Pyes.real {ω | (A.run r).evalSet (inst₁ ω) = true}
  let fn : A.State → ℝ := fun r ↦ Pno.real {ω | (A.run r).evalSet (inst₂ ω) = true}
  let fyG : A.State → ℝ := fun r ↦ Pyes.real {ω | ω ∈ Gyes ∧ (A.run r).evalSet (inst₁ ω) = true}
  let fnG : A.State → ℝ := fun r ↦ Pno.real {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst₂ ω) = false}
  have hfym : Measurable fy := by
    unfold fy; simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      ((A.measurable_evalSet_prod hinst₁) (measurableSet_singleton true)))
  have hfnm : Measurable fn := by
    unfold fn; simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      ((A.measurable_evalSet_prod hinst₂) (measurableSet_singleton true)))
  have hfyGm : Measurable fyG := by
    unfold fyG; simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      ((hGyes.preimage measurable_snd).inter
        ((A.measurable_evalSet_prod hinst₁) (measurableSet_singleton true))))
  have hfnGm : Measurable fnG := by
    unfold fnG; simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      ((hGno.preimage measurable_snd).inter
        ((A.measurable_evalSet_prod hinst₂) (measurableSet_singleton false))))
  have hfyi : Integrable fy A.coin :=
    Integrable.of_bound hfym.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hfni : Integrable fn A.coin :=
    Integrable.of_bound hfnm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hfyGi : Integrable fyG A.coin :=
    Integrable.of_bound hfyGm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hfnGi : Integrable fnG A.coin :=
    Integrable.of_bound hfnGm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hy_int : pYes * α ≤ ∫ r, fy r ∂A.coin := by
    have hle : ∫ r, fyG r ∂A.coin ≤ ∫ r, fy r ∂A.coin :=
      integral_mono hfyGi hfyi fun r ↦ measureReal_mono fun _ h ↦ h.2
    refine le_trans ?_ hle
    rw [show ∫ r, fyG r ∂A.coin = _ from integral_coin_evalSet_eq A Pyes inst₁ hinst₁ hGyes true]
    have hgi : Integrable (fun ω ↦ Gyes.indicator
        (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst₁ ω') = true}) ω) Pyes := by
      have hm : Measurable fun ω ↦ A.coin.real {r | (A.run r).evalSet (inst₁ ω) = true} := by
        simp only [measureReal_def]
        exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right
          ((A.measurable_evalSet_prod hinst₁) (measurableSet_singleton true)))
      exact (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)).indicator hGyes
    calc pYes * α ≤ Pyes.real Gyes * α := mul_le_mul_of_nonneg_right hpYes hα
      _ = ∫ ω, α * Gyes.indicator (1 : Ω₁ → ℝ) ω ∂Pyes := by
          rw [integral_const_mul, integral_indicator_one hGyes, mul_comm]
      _ ≤ ∫ ω, Gyes.indicator
          (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst₁ ω') = true}) ω ∂Pyes :=
          integral_mono (((integrable_const _).indicator hGyes).const_mul _) hgi fun ω ↦ by
            by_cases hω : ω ∈ Gyes
            · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one]
              exact hAcc ω hω
            · simp [hω]
  have hn_int : ∫ r, fn r ∂A.coin ≤ 1 - pNo * α := by
    have hpt (r : A.State) : fn r + fnG r ≤ 1 := by
      have hsec : Measurable fun ω ↦ (A.run r).evalSet (inst₂ ω) :=
        (A.measurable_evalSet_prod hinst₂).comp (measurable_const.prodMk measurable_id)
      have hm2 : MeasurableSet {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst₂ ω) = false} :=
        hGno.inter (hsec (measurableSet_singleton false))
      have hdis : Disjoint {ω | (A.run r).evalSet (inst₂ ω) = true}
          {ω | ω ∈ Gno ∧ (A.run r).evalSet (inst₂ ω) = false} := by
        rw [Set.disjoint_left]
        rintro ω h1 ⟨-, h2⟩
        rw [h1] at h2
        exact Bool.noConfusion h2
      rw [← measureReal_union hdis hm2]
      exact measureReal_le_one
    have hsum_le : ∫ r, fn r ∂A.coin + ∫ r, fnG r ∂A.coin ≤ 1 := by
      rw [← integral_add hfni hfnGi]
      exact (integral_mono (hfni.add hfnGi) (integrable_const 1) hpt).trans_eq (by simp)
    have hfnG_lb : pNo * α ≤ ∫ r, fnG r ∂A.coin := by
      rw [show ∫ r, fnG r ∂A.coin = _ from integral_coin_evalSet_eq A Pno inst₂ hinst₂ hGno false]
      have hgi : Integrable (fun ω ↦ Gno.indicator
          (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst₂ ω') = false}) ω) Pno := by
        have hm : Measurable fun ω ↦ A.coin.real {r | (A.run r).evalSet (inst₂ ω) = false} := by
          simp only [measureReal_def]
          exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right
            ((A.measurable_evalSet_prod hinst₂) (measurableSet_singleton false)))
        exact (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)).indicator hGno
      calc pNo * α ≤ Pno.real Gno * α := mul_le_mul_of_nonneg_right hpNo hα
        _ = ∫ ω, α * Gno.indicator (1 : Ω₂ → ℝ) ω ∂Pno := by
            rw [integral_const_mul, integral_indicator_one hGno, mul_comm]
        _ ≤ ∫ ω, Gno.indicator
            (fun ω' ↦ A.coin.real {r | (A.run r).evalSet (inst₂ ω') = false}) ω ∂Pno :=
            integral_mono (((integrable_const _).indicator hGno).const_mul _) hgi fun ω ↦ by
              by_cases hω : ω ∈ Gno
              · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one]
                exact hRej ω hω
              · simp [hω]
    linarith
  obtain ⟨r₀, hr₀⟩ := exists_ge_integral_prob A.coin (hfyi.sub hfni)
  have hr₀' : ∫ r, (fy r - fn r) ∂A.coin ≤ fy r₀ - fn r₀ := hr₀
  rw [integral_sub hfyi hfni] at hr₀'
  exact ⟨A.run r₀, by linarith⟩

/-! ### 45-fold non-adaptive majority-vote confidence amplification -/

/-- Majority vote over 45 independent runs of a $q$-query non-adaptive algorithm, yielding a
$(45 q)$-query non-adaptive algorithm whose error probability on any measurable instance where `A`
succeeds with probability $\ge 2/3$ is at most $\frac{45}{256} < 0.18$ (success $\ge \frac{211}{256}
> 0.824$). -/
@[expose]
noncomputable def RandNonAdaptiveAlg.amplify45 {n q : ℕ}
    (A : RandNonAdaptiveAlg n q) : RandNonAdaptiveAlg n (45 * q) where
  State := Fin 45 → A.State
  instMeas := inferInstance
  coin := Measure.pi fun _ : Fin 45 ↦ A.coin
  isProb := inferInstance
  run ω :=
    { queries := fun idx ↦
        let p := finProdFinEquiv.symm idx
        (A.run (ω p.1)).queries p.2
      decideOut := fun resp ↦
        decide (23 ≤ (Finset.univ.filter fun j : Fin 45 ↦
          (A.run (ω j)).decideOut fun i ↦ resp (finProdFinEquiv (j, i))).card) }
  measurable_queries idx := by
    let p := finProdFinEquiv.symm idx
    exact (A.measurable_queries p.2).comp (measurable_pi_apply p.1)
  measurable_decideOut resp := by
    have hj : ∀ j : Fin 45, Measurable fun ω : Fin 45 → A.State ↦
        (A.run (ω j)).decideOut fun i ↦ resp (finProdFinEquiv (j, i)) := fun j ↦
      (A.measurable_decideOut _).comp (measurable_pi_apply j)
    have hvec : Measurable fun ω : Fin 45 → A.State ↦
        fun j : Fin 45 ↦ (A.run (ω j)).decideOut fun i ↦ resp (finProdFinEquiv (j, i)) :=
      Measurable.of_eval hj
    let fMaj : (Fin 45 → Bool) → Bool := fun v ↦
      decide (23 ≤ (Finset.univ.filter fun j : Fin 45 ↦ v j = true).card)
    have hfMaj : Measurable fMaj := measurable_of_countable fMaj
    exact hfMaj.comp hvec

/-- Chebyshev bound on 45 independent $\{0, 1\}$ Bernoulli trials of success probability $\ge 2/3$:
at least 23 trials succeed with probability at least $1 - \frac{45}{256} = \frac{211}{256}$. -/
private theorem bernoulli45_majority_prob_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hEm : MeasurableSet E) (hp : 2 / 3 ≤ μ.real E) :
    211 / 256 ≤ (Measure.pi fun _ : Fin 45 ↦ μ).real
      {ω : Fin 45 → Ω |
        23 ≤ (@Finset.filter _ (fun j : Fin 45 ↦ ω j ∈ E) (Classical.decPred _) Finset.univ).card}
      := by
  classical
  let P := Measure.pi fun _ : Fin 45 ↦ μ
  let p : ℝ := μ.real E
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  let X : Fin 45 → (Fin 45 → Ω) → ℝ :=
    fun j ω ↦ E.indicator (1 : Ω → ℝ) (ω j) - p
  have hXm (j : Fin 45) : Measurable (X j) :=
    ((measurable_const.indicator hEm).comp (measurable_pi_apply j)).sub measurable_const
  have hX_abs_le (j : Fin 45) (ω : Fin 45 → Ω) : |X j ω| ≤ 2 := by
    by_cases h : ω j ∈ E
    · simp only [X, h, indicator_of_mem, Pi.one_apply, abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp only [X, h, not_false_eq_true, indicator_of_notMem, zero_sub, abs_neg,
        abs_of_nonneg hp0]
      linarith
  have hXi (j : Fin 45) : Integrable (X j) P :=
    Integrable.of_bound (hXm j).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hX_abs_le j ω)
  have hXsq_i (j : Fin 45) : Integrable (fun ω ↦ (X j ω) ^ 2) P :=
    Integrable.of_bound ((hXm j).pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [hX_abs_le j ω, abs_nonneg (X j ω)])
  have hmean (j : Fin 45) : ∫ ω, X j ω ∂P = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 45 ↦ μ) j
    have hmap := (integral_map (μ := P) (φ := fun ω : Fin 45 → Ω ↦ ω j)
      (f := fun a : Ω ↦ E.indicator (1 : Ω → ℝ) a - p)
      (measurable_pi_apply j).aemeasurable
      (((measurable_const.indicator hEm).sub measurable_const).aestronglyMeasurable)).symm
    refine hmap.trans ?_
    have h1_int : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hEm
    rw [hmp.map_eq, integral_sub h1_int (integrable_const p),
      integral_indicator_one hEm, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp [p]
  have hvar (j : Fin 45) : ∫ ω, (X j ω) ^ 2 ∂P ≤ 1 / 4 := by
    have hmp := measurePreserving_eval (fun _ : Fin 45 ↦ μ) j
    have hmap := (integral_map (μ := P) (φ := fun ω : Fin 45 → Ω ↦ ω j)
      (f := fun a : Ω ↦ (E.indicator (1 : Ω → ℝ) a - p) ^ 2)
      (measurable_pi_apply j).aemeasurable
      ((((measurable_const.indicator hEm).sub measurable_const).pow_const 2).aestronglyMeasurable)
      ).symm
    rw [hmap, hmp.map_eq]
    have hexp (a : Ω) : (E.indicator (1 : Ω → ℝ) a - p) ^ 2 =
        (1 - 2 * p) * E.indicator (1 : Ω → ℝ) a + p ^ 2 := by
      by_cases ha : a ∈ E
      · simp [ha]; ring
      · simp [ha]
    simp_rw [hexp]
    rw [integral_add (((integrable_const _).indicator hEm).const_mul _) (integrable_const _),
      integral_const_mul, integral_indicator_one hEm, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    change (1 - 2 * p) * p + p ^ 2 ≤ 1 / 4
    nlinarith [sq_nonneg (p - 1 / 2)]
  have horth (i j : Fin 45) (hij : i ≠ j) : ∫ ω, X i ω * X j ω ∂P = 0 := by
    have hind : IndepFun (X i) (X j) P := by
      have hbase : iIndepFun (fun k (ω : Fin 45 → Ω) ↦ ω k) P :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      have hcomp := hbase.comp (fun _ a ↦ E.indicator (1 : Ω → ℝ) a - p)
        fun _ ↦ (measurable_const.indicator hEm).sub measurable_const
      exact hcomp.indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral (hXm i).aestronglyMeasurable
      (hXm j).aestronglyMeasurable, hmean i, zero_mul]
  let S : (Fin 45 → Ω) → ℝ := fun ω ↦ ∑ j : Fin 45, X j ω
  have hSsq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    have hSm : Measurable S := Finset.measurable_sum _ fun j _ ↦ hXm j
    exact Integrable.of_bound (hSm.pow_const 2).aestronglyMeasurable (90 ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hb : |S ω| ≤ 90 := by
          calc |∑ j : Fin 45, X j ω|
              ≤ ∑ j : Fin 45, |X j ω| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin 45, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hX_abs_le j ω
            _ = 90 := by norm_num
        nlinarith [abs_nonneg (S ω)])
  have hSsq_le : ∫ ω, (S ω) ^ 2 ∂P ≤ 45 / 4 := by
    have hexp (ω : Fin 45 → Ω) : (S ω) ^ 2 = ∑ i : Fin 45, ∑ j : Fin 45, X i ω * X j ω := by
      dsimp [S]
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hij_i (i j : Fin 45) : Integrable (fun ω ↦ X i ω * X j ω) P :=
      Integrable.of_bound ((hXm i).mul (hXm j)).aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hX_abs_le i ω, hX_abs_le j ω, abs_nonneg (X i ω), abs_nonneg (X j ω)])
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_i i j]
    calc ∑ i : Fin 45, ∫ ω, ∑ j : Fin 45, X i ω * X j ω ∂P
        = ∑ i : Fin 45, ∑ j : Fin 45, ∫ ω, X i ω * X j ω ∂P :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hij_i i j
      _ = ∑ i : Fin 45, ∫ ω, (X i ω) ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [sq]
          · exact fun j _ hji ↦ horth i j hji.symm
          · simp
      _ ≤ ∑ _ : Fin 45, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hvar i
      _ = 45 / 4 := by norm_num
  let Fail : Set (Fin 45 → Ω) :=
    {ω | (Finset.univ.filter fun j : Fin 45 ↦ ω j ∈ E).card < 23}
  have hcnt_eq : ∀ ω : Fin 45 → Ω, ∑ j : Fin 45, E.indicator (1 : Ω → ℝ) (ω j) =
      ((Finset.univ.filter fun j : Fin 45 ↦ ω j ∈ E).card : ℝ) := fun ω ↦ by
    calc ∑ j : Fin 45, E.indicator (1 : Ω → ℝ) (ω j)
        = ∑ j : Fin 45, if ω j ∈ E then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by by_cases h : ω j ∈ E <;> simp [h]
      _ = ((Finset.univ.filter fun j : Fin 45 ↦ ω j ∈ E).card : ℝ) := by simp
  have hFailm : MeasurableSet Fail := by
    let cnt : (Fin 45 → Ω) → ℝ :=
      fun ω ↦ ∑ j : Fin 45, E.indicator (1 : Ω → ℝ) (ω j)
    have hcntm : Measurable cnt :=
      Finset.measurable_sum _ fun j _ ↦
        (measurable_const.indicator hEm).comp (measurable_pi_apply j)
    have heq : Fail = {ω | cnt ω ≤ 22} := by
      ext ω
      simp only [Fail, mem_ofPred_eq, cnt, hcnt_eq ω]
      exact ⟨fun h ↦ by exact_mod_cast Nat.le_of_lt_succ h,
        fun h ↦ by exact_mod_cast Nat.lt_succ_of_le (by exact_mod_cast h)⟩
    rw [heq]
    exact measurableSet_le hcntm measurable_const
  have hcheb : 64 * P.real Fail ≤ ∫ ω, (S ω) ^ 2 ∂P := by
    rw [← integral_indicator_one hFailm, ← integral_const_mul]
    refine integral_mono (((integrable_const _).indicator hFailm).const_mul _) hSsq_int fun ω ↦ ?_
    by_cases hω : ω ∈ Fail
    · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one]
      have hcnt : ∑ j : Fin 45, E.indicator (1 : Ω → ℝ) (ω j) ≤ 22 := by
        rw [hcnt_eq ω]
        exact_mod_cast Nat.le_of_lt_succ hω
      have hS_sum : S ω = (∑ j : Fin 45, E.indicator (1 : Ω → ℝ) (ω j)) - 45 * p := by
        simp [S, X, Finset.sum_sub_distrib]
      have hgap : S ω ≤ -8 := by linarith
      nlinarith
    · simp only [hω, not_false_eq_true, indicator_of_notMem, mul_zero]
      exact sq_nonneg _
  have hFail_le : P.real Fail ≤ 45 / 256 := by linarith
  have hcompl : {ω : Fin 45 → Ω |
      23 ≤ (Finset.univ.filter fun j : Fin 45 ↦ ω j ∈ E).card} = Failᶜ := by
    ext ω
    simp [Fail]
  rw [hcompl, probReal_compl_eq_one_sub hFailm]
  linarith

theorem RandNonAdaptiveAlg.acceptProb_amplify45_ge {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    {K : Set (Euc n)} (hK : MeasurableSet K) (hp : 2 / 3 ≤ A.acceptProb K) :
    211 / 256 ≤ A.amplify45.acceptProb K := by
  classical
  have hEm : MeasurableSet {r : A.State | (A.run r).evalSet K = true} :=
    (A.measurable_evalSet_of_measurableSet hK) (measurableSet_singleton true)
  have h := bernoulli45_majority_prob_ge A.coin hEm hp
  refine h.trans_eq ?_
  rw [RandNonAdaptiveAlg.acceptProb_eq_measureReal]
  simp only [amplify45]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  conv_rhs => rw [DetNonAdaptiveAlg.evalSet_eq]
  simp only [decide_eq_true_eq]
  refine Iff.of_eq (congrArg (23 ≤ ·) (congrArg Finset.card ?_))
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [DetNonAdaptiveAlg.evalSet_eq]

theorem RandNonAdaptiveAlg.rejectProb_amplify45_ge {n q : ℕ} (A : RandNonAdaptiveAlg n q)
    {K : Set (Euc n)} (hK : MeasurableSet K) (hp : 2 / 3 ≤ A.rejectProb K) :
    211 / 256 ≤ A.amplify45.rejectProb K := by
  classical
  have hEm : MeasurableSet {r : A.State | (A.run r).evalSet K = false} :=
    (A.measurable_evalSet_of_measurableSet hK) (measurableSet_singleton false)
  have h := bernoulli45_majority_prob_ge A.coin hEm hp
  refine h.trans ?_
  rw [RandNonAdaptiveAlg.rejectProb_eq_measureReal]
  simp only [amplify45]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  rw [DetNonAdaptiveAlg.evalSet_eq]
  simp only [decide_eq_false_iff_not, not_le]
  let S_true := Finset.univ.filter fun j : Fin 45 ↦ (A.run (ω j)).evalSet K = true
  let S_false := Finset.univ.filter fun j : Fin 45 ↦ (A.run (ω j)).evalSet K = false
  have hdisj : Disjoint S_true S_false := Finset.disjoint_left.2 fun j h1 h2 ↦ by
    simp only [S_true, S_false, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hle45 : S_true.card + S_false.card ≤ 45 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have heq : (Finset.univ.filter fun j : Fin 45 ↦
      ((A.run (ω j)).decideOut fun i ↦ decide
        ((A.run (ω (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1)).queries
          (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 ∈ K)) = true) = S_true := by
    ext j
    simp only [S_true, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [DetNonAdaptiveAlg.evalSet_eq]
  rw [heq]
  have hω' : 23 ≤ S_false.card := by convert hω using 2
  omega

end Papers.arxiv_2410_17958
