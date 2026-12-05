module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2402_15603.LaplaceBounds
public import Papers.arxiv_2402_15603.PointwiseBounds

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Sample Empirical Concentration, Variance Bounds, and Sample Measurability

Formalizes the finite-sample Hoeffding concentration bounds, variance / $L^1$ estimation-error
bounds, and sample-and-noise measurability lemmas from Theorem 3 (`\label{alg2WHP}`, lines
442–472 / 1068–1120) and Proposition 4 (`\label{alg2Exp}`, lines 486–504 / 1218–1249) of Hrad
Ghoukasian and Shahab Asoodeh, *Differentially Private Fair Binary Classifications*
(`arXiv:2402.15603v2`), under standard Lean axioms.

## Main declarations

- `sampleMeasure`, `isProbabilityMeasure_sampleMeasure`, `v2FairnessQuantile`,
  `v2FairnessQuantile_eq_prop`, `v2FairnessMean`, `v2FairnessMean_eq_prop`.
- `measureReal_abs_empiricalPosRate_sub_ge_le`, `probLe_abs_empiricalPosRate_sub_subPosProb`,
  `probLe_sample_and_laplace_error_sum`.
- `measurable_empiricalPosRate_sample`, `integrable_abs_empiricalPosRate_sub_subPosProb`,
  `integral_abs_empiricalPosRate_sub_subPosProb_le`, `integral_sample_and_laplace_error_sum_le`.
- `measurable_randStatParityGap_privateFairClassifier_sample`,
  `measurable_randTotalDisagreeProb_privateFairClassifier_sample`, `measurable_alg2ErrStar_sample`,
  `measurable_randStatParityGap_privateFairClassifier_jointSample`,
  `measurable_randTotalDisagreeProb_privateFairClassifier_jointSample`,
  `measurable_alg2ErrStar_jointSample`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_15603

section SampleMeasureAndBounds

/-- Product probability measure $(\mu_0)^{\otimes n_0} \otimes (\mu_1)^{\otimes n_1}$ over
independent i.i.d. subgroup datasets $(D_0, D_1) \in \mathcal{X}^{n_0} \times \mathcal{X}^{n_1}$. -/
noncomputable def sampleMeasure {X : Type*} [MeasurableSpace X]
    (μ₀ μ₁ : Measure X) (n₀ n₁ : ℕ) : Measure ((Fin n₀ → X) × (Fin n₁ → X)) :=
  (Measure.pi fun _ : Fin n₀ ↦ μ₀).prod (Measure.pi fun _ : Fin n₁ ↦ μ₁)

/-- Unfolding formula for `sampleMeasure`. -/
lemma sampleMeasure_def {X : Type*} [MeasurableSpace X] (μ₀ μ₁ : Measure X) (n₀ n₁ : ℕ) :
    sampleMeasure μ₀ μ₁ n₀ n₁ =
      (Measure.pi fun _ : Fin n₀ ↦ μ₀).prod (Measure.pi fun _ : Fin n₁ ↦ μ₁) := by rfl

/-- If $\mu_0, \mu_1$ are probability measures, then `sampleMeasure μ₀ μ₁ n₀ n₁` is a probability
measure. -/
theorem isProbabilityMeasure_sampleMeasure {X : Type*} [MeasurableSpace X]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (n₀ n₁ : ℕ) :
    IsProbabilityMeasure (sampleMeasure μ₀ μ₁ n₀ n₁) := by
  rw [sampleMeasure_def]; infer_instance

/-- High-probability fairness bound from Theorem 3 (`\label{alg2WHP}`, lines 451 and 1115). -/
noncomputable def v2FairnessQuantile (n₀ n₁ : ℕ) (ε₀ ε₁ η : ℝ) : ℝ :=
  Real.log (4 / η) / ((n₀ : ℝ) * ε₀) + Real.log (4 / η) / ((n₁ : ℝ) * ε₁) +
    Real.sqrt (Real.log (8 / η) * (1 / (2 * (n₀ : ℝ)))) +
    Real.sqrt (Real.log (8 / η) * (1 / (2 * (n₁ : ℝ))))

/-- Unfolding formula for `v2FairnessQuantile`. -/
lemma v2FairnessQuantile_def (n₀ n₁ : ℕ) (ε₀ ε₁ η : ℝ) :
    v2FairnessQuantile n₀ n₁ ε₀ ε₁ η =
      Real.log (4 / η) / ((n₀ : ℝ) * ε₀) + Real.log (4 / η) / ((n₁ : ℝ) * ε₁) +
        Real.sqrt (Real.log (8 / η) * (1 / (2 * (n₀ : ℝ)))) +
        Real.sqrt (Real.log (8 / η) * (1 / (2 * (n₁ : ℝ)))) := by rfl

/-- Proportional-split form of `v2FairnessQuantile` when $n_0 = n \theta$,
$n_1 = n (1 - \theta)$. -/
lemma v2FairnessQuantile_eq_prop {n₀ n₁ n : ℕ} {θ ε₀ ε₁ η : ℝ}
    (hn₀ : (n₀ : ℝ) = (n : ℝ) * θ) (hn₁ : (n₁ : ℝ) = (n : ℝ) * (1 - θ)) :
    v2FairnessQuantile n₀ n₁ ε₀ ε₁ η =
      Real.log (4 / η) / ((n : ℝ) * θ * ε₀) + Real.log (4 / η) / ((n : ℝ) * (1 - θ) * ε₁) +
        Real.sqrt (Real.log (8 / η) * (1 / (2 * (n : ℝ) * θ))) +
        Real.sqrt (Real.log (8 / η) * (1 / (2 * (n : ℝ) * (1 - θ)))) := by
  rw [v2FairnessQuantile_def, hn₀, hn₁, ← mul_assoc 2, ← mul_assoc 2]

/-- Expected fairness bound from Proposition 4 (`\label{alg2Exp}`, lines 490 and 1243). -/
noncomputable def v2FairnessMean (n₀ n₁ : ℕ) (ε₀ ε₁ : ℝ) : ℝ :=
  1 / ((n₀ : ℝ) * ε₀) + 1 / ((n₁ : ℝ) * ε₁) +
    Real.sqrt (1 / (4 * (n₀ : ℝ))) + Real.sqrt (1 / (4 * (n₁ : ℝ)))

/-- Unfolding formula for `v2FairnessMean`. -/
lemma v2FairnessMean_def (n₀ n₁ : ℕ) (ε₀ ε₁ : ℝ) :
    v2FairnessMean n₀ n₁ ε₀ ε₁ =
      1 / ((n₀ : ℝ) * ε₀) + 1 / ((n₁ : ℝ) * ε₁) +
        Real.sqrt (1 / (4 * (n₀ : ℝ))) + Real.sqrt (1 / (4 * (n₁ : ℝ))) := by rfl

/-- Proportional-split form of `v2FairnessMean` when $n_0 = n \theta$, $n_1 = n (1 - \theta)$. -/
lemma v2FairnessMean_eq_prop {n₀ n₁ n : ℕ} {θ ε₀ ε₁ : ℝ}
    (hn₀ : (n₀ : ℝ) = (n : ℝ) * θ) (hn₁ : (n₁ : ℝ) = (n : ℝ) * (1 - θ)) :
    v2FairnessMean n₀ n₁ ε₀ ε₁ =
      1 / ((n : ℝ) * θ * ε₀) + 1 / ((n : ℝ) * (1 - θ) * ε₁) +
        Real.sqrt (1 / (4 * (n : ℝ) * θ)) + Real.sqrt (1 / (4 * (n : ℝ) * (1 - θ))) := by
  rw [v2FairnessMean_def, hn₀, hn₁, ← mul_assoc 4, ← mul_assoc 4]

end SampleMeasureAndBounds

section ConcentrationAndMeasurability

variable {X : Type*} [MeasurableSpace X]

private def boolInd (h : X → Bool) (x : X) : ℝ := if h x then 1 else 0

private lemma measurable_boolInd {h : X → Bool} (hh : Measurable h) : Measurable (boolInd h) :=
  Measurable.ite (hh (MeasurableSet.singleton true)) measurable_const measurable_const

omit [MeasurableSpace X] in
private lemma boolInd_mem_Icc (h : X → Bool) (x : X) : boolInd h x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boolInd; split_ifs <;> norm_num

private lemma integral_boolInd (μ : Measure X) {h : X → Bool} (hh : Measurable h) :
    ∫ x, boolInd h x ∂μ = subPosProb μ h := by
  have hmeas : MeasurableSet {x : X | h x = true} := hh (MeasurableSet.singleton true)
  have hEq : boolInd h = Set.indicator {x : X | h x = true} 1 := by
    ext x; unfold boolInd; by_cases hx : h x = true <;> simp [Set.indicator, hx]
  rw [hEq, integral_indicator_one hmeas, subPosProb_def]

private lemma integral_eval_pi (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
    {f : X → ℝ} (hf : Measurable f) (i : Fin m) :
    ∫ D : Fin m → X, f (D i) ∂(Measure.pi fun _ : Fin m ↦ μ) = ∫ x, f x ∂μ := by
  have hmap := integral_map (μ := Measure.pi fun _ : Fin m ↦ μ)
    (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable
  rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq] at hmap
  exact hmap.symm

private lemma memLp_boolInd (μ : Measure X) [IsProbabilityMeasure μ]
    {h : X → Bool} (hh : Measurable h) : MemLp (boolInd h) 2 μ := by
  refine MemLp.of_bound (measurable_boolInd hh).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx := boolInd_mem_Icc h x
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

private lemma measureReal_sum_centered_ge_le_of_Icc (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] {f : X → ℝ} (hf : Measurable f) {a b t : ℝ} (hba : b - a = 1)
    (hIcc : ∀ x, f x ∈ Set.Icc a b) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ μ).real
        {D : Fin m → X | (m : ℝ) * t ≤ ∑ i : Fin m, (f (D i) - ∫ x, f x ∂μ)} ≤
      Real.exp (-2 * (m : ℝ) * t ^ 2) := by
  let P : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  have hind : iIndepFun (fun (i : Fin m) (D : Fin m → X) ↦ f (D i) - ∫ x, f x ∂μ) P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m ↦ μ)
      (X := fun _ x ↦ f x - ∫ y, f y ∂μ) (fun _ ↦ (hf.sub measurable_const).aemeasurable)
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (fun D : Fin m → X ↦ f (D i) - ∫ x, f x ∂μ)
        ((‖b - a‖₊ / 2) ^ 2) P := fun i _ ↦ by
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P)
      (X := fun D : Fin m → X ↦ f (D i)) (a := a) (b := b)
      (hf.comp (measurable_pi_apply i)).aemeasurable
      (Filter.Eventually.of_forall fun D ↦ hIcc (D i))
    rwa [show (∫ D : Fin m → X, f (D i) ∂P) = ∫ x, f x ∂μ from integral_eval_pi μ hf i] at hsg
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine (ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hind hsubG (mul_nonneg hm_pos.le ht)).trans_eq ?_
  congr 1
  have hnorm : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (1 / 4 : ℝ) := by rw [hba]; norm_num
  rw [NNReal.coe_sum]
  simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne']; ring

/-- Two-sided finite-sample Hoeffding inequality for `empiricalPosRate` (Appendix A, lines
1070–1078): $\mathbb{P}_{D \sim \mu^{\otimes m}}(|\bar{\alpha}(D) - \alpha| \ge t) \le
2 e^{-2 m t^2}$ for $m \ge 1$ and $t \ge 0$. -/
theorem measureReal_abs_empiricalPosRate_sub_ge_le (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] (h : X → Bool) (hh : Measurable h) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ μ).real
        {D : Fin m → X | t ≤ |empiricalPosRate D h - subPosProb μ h|} ≤
      2 * Real.exp (-2 * (m : ℝ) * t ^ 2) := by
  let P : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hint_pos : ∫ x, boolInd h x ∂μ = subPosProb μ h := integral_boolInd μ hh
  have hint_neg : ∫ x, -boolInd h x ∂μ = -subPosProb μ h := by rw [integral_neg, hint_pos]
  let A := {D : Fin m → X | (m : ℝ) * t ≤ ∑ i : Fin m, (boolInd h (D i) - ∫ x, boolInd h x ∂μ)}
  let B := {D : Fin m → X | (m : ℝ) * t ≤ ∑ i : Fin m, (-boolInd h (D i) - ∫ x, -boolInd h x ∂μ)}
  have hsub : {D : Fin m → X | t ≤ |empiricalPosRate D h - subPosProb μ h|} ⊆ A ∪ B := by
    intro D hD
    rw [Set.mem_ofPred_eq, le_abs] at hD
    have hsum : ∑ i : Fin m, (boolInd h (D i) - subPosProb μ h) =
        (m : ℝ) * (empiricalPosRate D h - subPosProb μ h) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, empiricalPosRate_def]
      change (∑ i : Fin m, boolInd h (D i)) - (m : ℝ) * subPosProb μ h =
        (m : ℝ) * ((∑ i : Fin m, boolInd h (D i)) / (m : ℝ) - subPosProb μ h)
      field_simp [hm_pos.ne']
    rcases hD with hpos | hneg
    · refine Or.inl ?_
      change (m : ℝ) * t ≤ ∑ i : Fin m, (boolInd h (D i) - ∫ x, boolInd h x ∂μ)
      rw [hint_pos, hsum]; exact mul_le_mul_of_nonneg_left hpos hm_pos.le
    · refine Or.inr ?_
      change (m : ℝ) * t ≤ ∑ i : Fin m, (-boolInd h (D i) - ∫ x, -boolInd h x ∂μ)
      have hneg_sum : ∑ i : Fin m, (-boolInd h (D i) - (-subPosProb μ h)) =
          -(∑ i : Fin m, (boolInd h (D i) - subPosProb μ h)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hint_neg, hneg_sum, hsum, ← mul_neg]; exact mul_le_mul_of_nonneg_left hneg hm_pos.le
  have hA := measureReal_sum_centered_ge_le_of_Icc (m := m) μ (measurable_boolInd hh)
    (a := 0) (b := 1) (by norm_num) (boolInd_mem_Icc h) ht
  have hB := measureReal_sum_centered_ge_le_of_Icc (m := m) μ (f := fun x ↦ -boolInd h x)
    (measurable_boolInd hh).neg (a := -1) (b := 0) (by norm_num) (fun x ↦ by
      have hx := boolInd_mem_Icc h x; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩) ht
  calc
    P.real {D : Fin m → X | t ≤ |empiricalPosRate D h - subPosProb μ h|}
      ≤ P.real (A ∪ B) := measureReal_mono hsub
    _ ≤ P.real A + P.real B := measureReal_union_le A B
    _ ≤ Real.exp (-2 * (m : ℝ) * t ^ 2) + Real.exp (-2 * (m : ℝ) * t ^ 2) := add_le_add hA hB
    _ = 2 * Real.exp (-2 * (m : ℝ) * t ^ 2) := by ring

/-- High-probability Hoeffding quantile bound for `empiricalPosRate` (Appendix A, lines
1080–1091): $|\bar{\alpha}(D) - \alpha| \le_\delta \sqrt{\log(2 / \delta) / (2 m)}$. -/
theorem probLe_abs_empiricalPosRate_sub_subPosProb (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] (h : X → Bool) (hh : Measurable h) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ProbLe (Measure.pi fun _ : Fin m ↦ μ) δ
      (fun D : Fin m → X ↦ |empiricalPosRate D h - subPosProb μ h|)
      (fun _ ↦ Real.sqrt (Real.log (2 / δ) * (1 / (2 * (m : ℝ))))) := by
  let t : ℝ := Real.sqrt (Real.log (2 / δ) * (1 / (2 * (m : ℝ))))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hrad : 0 ≤ Real.log (2 / δ) * (1 / (2 * (m : ℝ))) := mul_nonneg hlog (by positivity)
  have hsub : {D : Fin m → X | t < |empiricalPosRate D h - subPosProb μ h|} ⊆
      {D : Fin m → X | t ≤ |empiricalPosRate D h - subPosProb μ h|} := fun _ hD ↦
    le_of_lt (Set.mem_ofPred_eq.mp hD)
  rw [probLe_iff]
  calc
    (Measure.pi fun _ : Fin m ↦ μ).real
        {D : Fin m → X | t < |empiricalPosRate D h - subPosProb μ h|}
      ≤ (Measure.pi fun _ : Fin m ↦ μ).real
          {D : Fin m → X | t ≤ |empiricalPosRate D h - subPosProb μ h|} := measureReal_mono hsub
    _ ≤ 2 * Real.exp (-2 * (m : ℝ) * t ^ 2) :=
        measureReal_abs_empiricalPosRate_sub_ge_le μ h hh (Real.sqrt_nonneg _)
    _ = δ := by
        have hexp : -2 * (m : ℝ) * t ^ 2 = -Real.log (2 / δ) := by
          rw [Real.sq_sqrt hrad]; field_simp [hm_pos.ne']
        rw [hexp, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0)]; field_simp [hδ0.ne']

/-- Combined four-term finite-sample and Laplace noise quantile bound (Appendix A, Equation
`\label{eq:laplace_upper_bound}`, lines 1105–1116) via union bound with budget $\eta / 4$ per
error term. -/
theorem probLe_sample_and_laplace_error_sum (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ η : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ProbLe ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) η
      (fun q ↦ |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|)
      (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) := by
  let P₀ : Measure (Fin n₀ → X) := Measure.pi fun _ : Fin n₀ ↦ μ₀
  let P₁ : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ μ₁
  let Q₀ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₀))
  let Q₁ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₁))
  let P := (P₀.prod P₁).prod (Q₀.prod Q₁)
  have hb₀ : 0 < 1 / ((n₀ : ℝ) * ε₀) :=
    one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n₀)) hε₀)
  have hb₁ : 0 < 1 / ((n₁ : ℝ) * ε₁) :=
    one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n₁)) hε₁)
  have _ : IsProbabilityMeasure Q₀ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb₀ 0
  have _ : IsProbabilityMeasure Q₁ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb₁ 0
  have hη4_pos : 0 < η / 4 := by linarith
  have hη4_le : η / 4 ≤ 1 := by linarith
  let t₀ := Real.sqrt (Real.log (8 / η) * (1 / (2 * (n₀ : ℝ))))
  let t₁ := Real.sqrt (Real.log (8 / η) * (1 / (2 * (n₁ : ℝ))))
  let s₀ := Real.log (4 / η) / ((n₀ : ℝ) * ε₀)
  let s₁ := Real.log (4 / η) / ((n₁ : ℝ) * ε₁)
  let E₀ : Set (Fin n₀ → X) := {D₀ | t₀ < |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀|}
  let E₁ : Set (Fin n₁ → X) := {D₁ | t₁ < |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁|}
  let L₀ : Set ℝ := {l₀ | s₀ < |l₀|}
  let L₁ : Set ℝ := {l₁ | s₁ < |l₁|}
  let A₀ : Set (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) := (E₀ ×ˢ Set.univ) ×ˢ Set.univ
  let A₁ : Set (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) := (Set.univ ×ˢ E₁) ×ˢ Set.univ
  let B₀ : Set (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) := Set.univ ×ˢ (L₀ ×ˢ Set.univ)
  let B₁ : Set (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) := Set.univ ×ˢ (Set.univ ×ˢ L₁)
  have hsub : {q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) |
        v2FairnessQuantile n₀ n₁ ε₀ ε₁ η <
          |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
            |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|} ⊆
        ((A₀ ∪ A₁) ∪ B₀) ∪ B₁ := by
    intro q hq
    rw [Set.mem_ofPred_eq, v2FairnessQuantile_def] at hq
    by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨hA₀, hA₁⟩, hB₀⟩, hB₁⟩
    have he₀ : |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| ≤ t₀ :=
      not_lt.mp fun hlt ↦ hA₀ ⟨⟨hlt, trivial⟩, trivial⟩
    have he₁ : |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| ≤ t₁ :=
      not_lt.mp fun hlt ↦ hA₁ ⟨⟨trivial, hlt⟩, trivial⟩
    have hl₀ : |q.2.1| ≤ s₀ := not_lt.mp fun hlt ↦ hB₀ ⟨trivial, ⟨hlt, trivial⟩⟩
    have hl₁ : |q.2.2| ≤ s₁ := not_lt.mp fun hlt ↦ hB₁ ⟨trivial, ⟨trivial, hlt⟩⟩
    dsimp [t₀, t₁, s₀, s₁] at he₀ he₁ hl₀ hl₁; linarith
  have hE₀ : P₀.real E₀ ≤ η / 4 := by
    have h := (probLe_iff _ _ _ _).mp
      (probLe_abs_empiricalPosRate_sub_subPosProb (m := n₀) μ₀ h₀ hh₀ hη4_pos hη4_le)
    rwa [show (2 : ℝ) / (η / 4) = 8 / η by ring] at h
  have hE₁ : P₁.real E₁ ≤ η / 4 := by
    have h := (probLe_iff _ _ _ _).mp
      (probLe_abs_empiricalPosRate_sub_subPosProb (m := n₁) μ₁ h₁ hh₁ hη4_pos hη4_le)
    rwa [show (2 : ℝ) / (η / 4) = 8 / η by ring] at h
  have hL₀ : Q₀.real L₀ ≤ η / 4 := by
    have h := (probLe_iff _ _ _ _).mp (probLe_abs_laplaceMeasure hb₀ hη4_pos hη4_le)
    rwa [show Real.log (1 / (η / 4)) * (1 / ((n₀ : ℝ) * ε₀)) = s₀ by
      dsimp [s₀]; rw [show (1 : ℝ) / (η / 4) = 4 / η by ring, mul_one_div]] at h
  have hL₁ : Q₁.real L₁ ≤ η / 4 := by
    have h := (probLe_iff _ _ _ _).mp (probLe_abs_laplaceMeasure hb₁ hη4_pos hη4_le)
    rwa [show Real.log (1 / (η / 4)) * (1 / ((n₁ : ℝ) * ε₁)) = s₁ by
      dsimp [s₁]; rw [show (1 : ℝ) / (η / 4) = 4 / η by ring, mul_one_div]] at h
  rw [probLe_iff, sampleMeasure_def, laplacePairMeasure_def]
  change P.real {q | v2FairnessQuantile n₀ n₁ ε₀ ε₁ η <
      |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|} ≤ η
  have hcyl : P.real (((A₀ ∪ A₁) ∪ B₀) ∪ B₁) ≤
      P₀.real E₀ + P₁.real E₁ + Q₀.real L₀ + Q₁.real L₁ := by
    have hu : P.real (((A₀ ∪ A₁) ∪ B₀) ∪ B₁) ≤ P.real A₀ + P.real A₁ + P.real B₀ + P.real B₁ := by
      linarith [measureReal_union_le (μ := P) ((A₀ ∪ A₁) ∪ B₀) B₁,
        measureReal_union_le (μ := P) (A₀ ∪ A₁) B₀, measureReal_union_le (μ := P) A₀ A₁]
    have heq : P.real A₀ + P.real A₁ + P.real B₀ + P.real B₁ =
        P₀.real E₀ + P₁.real E₁ + Q₀.real L₀ + Q₁.real L₁ := by
      simp only [P, A₀, A₁, B₀, B₁, MeasureTheory.measureReal_def, Measure.prod_prod, measure_univ,
        mul_one, one_mul]
    linarith
  exact (measureReal_mono hsub).trans (hcyl.trans (by linarith))

/-- Sample measurability of $D \mapsto \mathrm{empiricalPosRate}\,D\,h$ on $\mathcal{X}^m$. -/
theorem measurable_empiricalPosRate_sample {m : ℕ} (h : X → Bool) (hh : Measurable h) :
    Measurable (fun D : Fin m → X ↦ empiricalPosRate D h) := by
  simp_rw [empiricalPosRate_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_boolInd hh).comp (measurable_pi_apply i)).div_const _

/-- Integrability of $D \mapsto |\mathrm{empiricalPosRate}\,D\,h - \mathrm{subPosProb}\,\mu\,h|$
under $\mu^{\otimes m}$. -/
theorem integrable_abs_empiricalPosRate_sub_subPosProb (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} (h : X → Bool) (hh : Measurable h) :
    Integrable (fun D : Fin m → X ↦ |empiricalPosRate D h - subPosProb μ h|)
      (Measure.pi fun _ : Fin m ↦ μ) := by
  refine Integrable.of_bound
    (((measurable_empiricalPosRate_sample h hh).sub measurable_const).norm).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun D ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_sub_le_one_of_Icc (empiricalPosRate_mem_Icc D h) (subPosProb_mem_Icc μ h)

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (P : Measure α) (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ a, ∑ i ∈ s, g i a ∂P = ∑ i ∈ s, ∫ a, g i a ∂P := by
  classical
  have hsum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (g i) P) →
      Integrable (fun a ↦ ∑ i ∈ t, g i a) P := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have h1 : Integrable (g i) P := ht i (Finset.mem_insert_self i t)
      have h2 : Integrable (fun a ↦ ∑ k ∈ t, g k a) P :=
        ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk)
      have hEq : (fun a ↦ ∑ k ∈ insert i t, g k a) = fun a ↦ g i a + ∑ k ∈ t, g k a :=
        funext fun a ↦ Finset.sum_insert hi
      rw [hEq]
      exact h1.add h2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : Integrable (g i) P := hg i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun a ↦ ∑ k ∈ s, g k a) P :=
      hsum s fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add h1 h2, ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)]

private lemma integral_empiricalPosRate_pi (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] (h : X → Bool) (hh : Measurable h) :
    ∫ D : Fin m → X, empiricalPosRate D h ∂(Measure.pi fun _ : Fin m ↦ μ) = subPosProb μ h := by
  let P : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hint_coord : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun D : Fin m → X ↦ boolInd h (D i)) P := fun i _ ↦
    Integrable.of_bound ((measurable_boolInd hh).comp (measurable_pi_apply i)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun D ↦ by
        have hx := boolInd_mem_Icc h (D i)
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hEq : (fun D : Fin m → X ↦ empiricalPosRate D h) =
      fun D : Fin m → X ↦ (∑ i : Fin m, boolInd h (D i)) / (m : ℝ) := by
    ext D; rw [empiricalPosRate_def]; rfl
  rw [hEq, integral_div]
  have hsum : ∫ D : Fin m → X, ∑ i : Fin m, boolInd h (D i) ∂P =
      ∑ i : Fin m, ∫ D : Fin m → X, boolInd h (D i) ∂P :=
    integral_finset_sum_real P Finset.univ hint_coord
  change (∫ D : Fin m → X, ∑ i : Fin m, boolInd h (D i) ∂P) / (m : ℝ) = subPosProb μ h
  rw [hsum, Finset.sum_congr rfl fun i _ ↦
    (integral_eval_pi μ (measurable_boolInd hh) i).trans (integral_boolInd μ hh)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne']

/-- Variance-based $L^1$ estimation error bound (Appendix A, lines 1218–1233):
$\mathbb{E}_{D \sim \mu^{\otimes m}}[|\bar{\alpha}(D) - \alpha|] \le \sqrt{1 / (4 m)}$. -/
theorem integral_abs_empiricalPosRate_sub_subPosProb_le (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] (h : X → Bool) (hh : Measurable h) :
    ∫ D : Fin m → X, |empiricalPosRate D h - subPosProb μ h| ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      Real.sqrt (1 / (4 * (m : ℝ))) := by
  let P : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  let f : (Fin m → X) → ℝ := fun D ↦ empiricalPosRate D h
  let g : (Fin m → X) → ℝ := fun D ↦ f D - subPosProb μ h
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hf_meas : Measurable f := measurable_empiricalPosRate_sample h hh
  have hint_abs : Integrable (fun D ↦ |g D|) P :=
    integrable_abs_empiricalPosRate_sub_subPosProb μ h hh
  have hint_sq : Integrable (fun D ↦ g D ^ 2) P := by
    refine Integrable.of_bound ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun D ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |g D| ≤ 1 :=
      abs_sub_le_one_of_Icc (empiricalPosRate_mem_Icc D h) (subPosProb_mem_Icc μ h)
    nlinarith [abs_nonneg (g D), sq_abs (g D)]
  let c : ℝ := ∫ D, |g D| ∂P
  have hcs : c ^ 2 ≤ ∫ D, g D ^ 2 ∂P := by
    have h0 : 0 ≤ ∫ D, (|g D| - c) ^ 2 ∂P := integral_nonneg fun D ↦ sq_nonneg _
    have hexp : (fun D ↦ (|g D| - c) ^ 2) = fun D ↦ (g D ^ 2 - (2 * c) * |g D|) + c ^ 2 := by
      ext D; rw [sub_sq, sq_abs]; ring
    have h1 : Integrable (fun D ↦ (2 * c) * |g D|) P := hint_abs.const_mul (2 * c)
    have h2 : Integrable (fun D ↦ g D ^ 2 - (2 * c) * |g D|) P := hint_sq.sub h1
    rw [hexp, integral_add h2 (integrable_const (c ^ 2)), integral_sub hint_sq h1,
      integral_const_mul, integral_const] at h0
    simp only [probReal_univ, smul_eq_mul, one_mul] at h0
    dsimp [c] at h0 ⊢; linarith
  have hvar_eq : ∫ D, g D ^ 2 ∂P = variance f P := by
    rw [ProbabilityTheory.variance_eq_integral hf_meas.aemeasurable,
      integral_empiricalPosRate_pi μ h hh]
  have hf_eq : f = fun D ↦ (m : ℝ)⁻¹ * (∑ i : Fin m, fun D' : Fin m → X ↦ boolInd h (D' i)) D := by
    ext D; simp only [f, empiricalPosRate_def, boolInd, div_eq_inv_mul, Finset.sum_apply]
  have hvar_le : variance f P ≤ 1 / (4 * (m : ℝ)) := by
    rw [hf_eq, ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_sum_pi (fun _ : Fin m ↦ memLp_boolInd μ hh)]
    have hv : variance (boolInd h) μ ≤ (1 / 4 : ℝ) := by
      have h1 := ProbabilityTheory.variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1)
        (X := boolInd h) (Filter.Eventually.of_forall (boolInd_mem_Icc h))
        (measurable_boolInd hh).aemeasurable
      norm_num at h1; exact h1
    have hsum_le : ∑ _i : Fin m, variance (boolInd h) μ ≤ (m : ℝ) * (1 / 4 : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ hv).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hm_pos.ne'])
  exact Real.le_sqrt_of_sq_le (hcs.trans (hvar_eq.trans_le hvar_le))

private lemma integral_prod_comp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) (P₂ : Measure β) [IsProbabilityMeasure P₂]
    {f : α → ℝ} (hf : Measurable f) : ∫ p : α × β, f p.1 ∂(P₁.prod P₂) = ∫ x, f x ∂P₁ := by
  have hmap := (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable
    (μ := P₁.prod P₂)).symm
  rw [hmap]; change ∫ x, f x ∂(P₁.prod P₂).fst = ∫ x, f x ∂P₁; rw [Measure.fst_prod]

private lemma integral_prod_comp_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) (P₂ : Measure β) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : β → ℝ} (hf : Measurable f) : ∫ p : α × β, f p.2 ∂(P₁.prod P₂) = ∫ y, f y ∂P₂ := by
  have hmap := (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable
    (μ := P₁.prod P₂)).symm
  rw [hmap]; change ∫ y, f y ∂(P₁.prod P₂).snd = ∫ y, f y ∂P₂; rw [Measure.snd_prod]

/-- Combined expected estimation-and-Laplace error bound (Appendix A, Proposition 4, lines
1210–1243): $\mathbb{E}[|e_0| + |e_1| + |L_0| + |L_1|] \le \mathrm{v2FairnessMean}$. -/
theorem integral_sample_and_laplace_error_sum_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, (|empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|)
      ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) ≤
      v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  let P₀ : Measure (Fin n₀ → X) := Measure.pi fun _ : Fin n₀ ↦ μ₀
  let P₁ : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ μ₁
  let PS := sampleMeasure μ₀ μ₁ n₀ n₁
  let PL := laplacePairMeasure n₀ n₁ ε₀ ε₁
  have _ : IsProbabilityMeasure PS := isProbabilityMeasure_sampleMeasure μ₀ μ₁ n₀ n₁
  have _ : IsProbabilityMeasure PL := isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have hint_e₀ : Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀|) (PS.prod PL) := by
    have hS : Integrable (fun D : (Fin n₀ → X) × (Fin n₁ → X) ↦
        |empiricalPosRate D.1 h₀ - subPosProb μ₀ h₀|) PS := by
      rw [show PS = P₀.prod P₁ from sampleMeasure_def μ₀ μ₁ n₀ n₁]
      exact (integrable_abs_empiricalPosRate_sub_subPosProb μ₀ h₀ hh₀).comp_fst P₁
    exact hS.comp_fst PL
  have hint_e₁ : Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁|) (PS.prod PL) := by
    have hS : Integrable (fun D : (Fin n₀ → X) × (Fin n₁ → X) ↦
        |empiricalPosRate D.2 h₁ - subPosProb μ₁ h₁|) PS := by
      rw [show PS = P₀.prod P₁ from sampleMeasure_def μ₀ μ₁ n₀ n₁]
      exact (integrable_abs_empiricalPosRate_sub_subPosProb μ₁ h₁ hh₁).comp_snd P₀
    exact hS.comp_fst PL
  have hint_e01 : Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁|) (PS.prod PL) := hint_e₀.add hint_e₁
  have hint_L : Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      |q.2.1| + |q.2.2|) (PS.prod PL) :=
    (integrable_abs_add_abs_laplacePairMeasure hε₀ hε₁).comp_snd PS
  have hreassoc : (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
        |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
          |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|) =
      fun q ↦ (|empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁|) + (|q.2.1| + |q.2.2|) := funext fun _ ↦ by
    ring
  change ∫ q, (|empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
      |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|) ∂(PS.prod PL) ≤
    v2FairnessMean n₀ n₁ ε₀ ε₁
  rw [hreassoc, integral_add hint_e01 hint_L, integral_add hint_e₀ hint_e₁]
  have hm₀ : Measurable (fun D₀ : Fin n₀ → X ↦ |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀|) :=
    ((measurable_empiricalPosRate_sample h₀ hh₀).sub measurable_const).norm
  have hm₁ : Measurable (fun D₁ : Fin n₁ → X ↦ |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁|) :=
    ((measurable_empiricalPosRate_sample h₁ hh₁).sub measurable_const).norm
  have hmL : Measurable (fun l : ℝ × ℝ ↦ |l.1| + |l.2|) :=
    ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd)).measurable
  have he₀_eq : ∫ q, |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| ∂(PS.prod PL) =
      ∫ D₀, |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| ∂P₀ := by
    rw [integral_prod_comp_fst PS PL
        (f := fun D : (Fin n₀ → X) × (Fin n₁ → X) ↦
          |empiricalPosRate D.1 h₀ - subPosProb μ₀ h₀|)
        (hm₀.comp measurable_fst),
      show PS = P₀.prod P₁ from sampleMeasure_def μ₀ μ₁ n₀ n₁, integral_prod_comp_fst P₀ P₁ hm₀]
  have he₁_eq : ∫ q, |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| ∂(PS.prod PL) =
      ∫ D₁, |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| ∂P₁ := by
    rw [integral_prod_comp_fst PS PL
        (f := fun D : (Fin n₀ → X) × (Fin n₁ → X) ↦
          |empiricalPosRate D.2 h₁ - subPosProb μ₁ h₁|)
        (hm₁.comp measurable_snd),
      show PS = P₀.prod P₁ from sampleMeasure_def μ₀ μ₁ n₀ n₁, integral_prod_comp_snd P₀ P₁ hm₁]
  have hL_eq : ∫ q, (|q.2.1| + |q.2.2|) ∂(PS.prod PL) = laplaceNoiseMean n₀ n₁ ε₀ ε₁ := by
    rw [integral_prod_comp_snd PS PL hmL]; exact integral_abs_add_abs_laplacePairMeasure hε₀ hε₁
  rw [he₀_eq, he₁_eq, hL_eq, laplaceNoiseMean_def, v2FairnessMean_def]
  dsimp [P₀, P₁]
  linarith [integral_abs_empiricalPosRate_sub_subPosProb_le (m := n₀) μ₀ h₀ hh₀,
    integral_abs_empiricalPosRate_sub_subPosProb_le (m := n₁) μ₁ h₁ hh₁]

private lemma measurable_restrictGroup_joint {Θ : Type*} [MeasurableSpace Θ]
    {eval : Θ → X × Bool → Bool} (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    (a : Bool) : Measurable (fun p : Θ × X ↦ restrictGroup (eval p.1) a p.2) := by
  simp_rw [restrictGroup_apply]
  exact heval.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := a))))

private lemma measurable_noisyPosRate_jointSample {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {evala : Θ → X → Bool} (hevala : Measurable (fun p : Θ × X ↦ evala p.1 p.2)) :
    Measurable (fun p : (Θ × (Fin m → X)) × ℝ ↦ noisyPosRate p.1.2 (evala p.1.1) p.2) := by
  have hemp : Measurable (fun p : Θ × (Fin m → X) ↦ empiricalPosRate p.2 (evala p.1)) := by
    simp_rw [empiricalPosRate_def]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const (m : ℝ)
    have hi : Measurable (fun p : Θ × (Fin m → X) ↦ evala p.1 (p.2 i)) :=
      hevala.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact Measurable.ite (hi (MeasurableSet.singleton true)) measurable_const measurable_const
  simp_rw [noisyPosRate_def]
  exact measurable_projUnit.comp ((hemp.comp measurable_fst).add measurable_snd)

private lemma measurable_postProcess_gap {Ω : Type*} [MeasurableSpace Ω]
    {α β αT βT : Ω → ℝ} (hα : Measurable α) (hβ : Measurable β)
    (hαT : Measurable αT) (hβT : Measurable βT) :
    Measurable (fun q ↦
      |(if βT q ≤ αT q then α q * ((αT q + βT q) / (2 * αT q))
        else α q + (1 - α q) * ((βT q - αT q) / (2 * (1 - αT q)))) -
       (if βT q ≤ αT q then β q + (1 - β q) * ((αT q - βT q) / (2 * (1 - βT q)))
        else β q * ((αT q + βT q) / (2 * βT q)))|) := by
  have hS : MeasurableSet {q : Ω | βT q ≤ αT q} := measurableSet_le hβT hαT
  refine continuous_abs.measurable.comp
    (Measurable.sub (Measurable.ite hS ?_ ?_) (Measurable.ite hS ?_ ?_))
  · exact hα.mul ((hαT.add hβT).div (measurable_const.mul hαT))
  · exact hα.add ((measurable_const.sub hα).mul
      ((hβT.sub hαT).div (measurable_const.mul (measurable_const.sub hαT))))
  · exact hβ.add ((measurable_const.sub hβ).mul
      ((hαT.sub hβT).div (measurable_const.mul (measurable_const.sub hβT))))
  · exact hβ.mul ((hαT.add hβT).div (measurable_const.mul hβT))

private lemma measurable_postProcess_disagree {Ω : Type*} [MeasurableSpace Ω]
    {α β αT βT : Ω → ℝ} (hα : Measurable α) (hβ : Measurable β)
    (hαT : Measurable αT) (hβT : Measurable βT) :
    Measurable (fun q ↦
      (if βT q ≤ αT q then α q * (1 - (αT q + βT q) / (2 * αT q))
        else (1 - α q) * ((βT q - αT q) / (2 * (1 - αT q)))) +
       (if βT q ≤ αT q then (1 - β q) * ((αT q - βT q) / (2 * (1 - βT q)))
        else β q * (1 - (αT q + βT q) / (2 * βT q)))) := by
  have hS : MeasurableSet {q : Ω | βT q ≤ αT q} := measurableSet_le hβT hαT
  refine Measurable.add (Measurable.ite hS ?_ ?_) (Measurable.ite hS ?_ ?_)
  · exact hα.mul (measurable_const.sub ((hαT.add hβT).div (measurable_const.mul hαT)))
  · exact (measurable_const.sub hα).mul
      ((hβT.sub hαT).div (measurable_const.mul (measurable_const.sub hαT)))
  · exact (measurable_const.sub hβ).mul
      ((hαT.sub hβT).div (measurable_const.mul (measurable_const.sub hβT)))
  · exact hβ.mul (measurable_const.sub ((hαT.add hβT).div (measurable_const.mul hβT)))

private lemma measurable_jointSample_subPosProb {Θ : Type*} [MeasurableSpace Θ]
    (μa : Measure X) [SFinite μa] {n₀ n₁ : ℕ} {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2)) (a : Bool) :
    Measurable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      subPosProb μa (restrictGroup (eval q.1) a)) :=
  (measurable_subPosProb_of_joint μa (eval := fun θ ↦ restrictGroup (eval θ) a)
    (measurable_restrictGroup_joint heval a)).comp measurable_fst

private lemma measurable_jointSample_noisy₀ {Θ : Type*} [MeasurableSpace Θ] {n₀ n₁ : ℕ}
    {eval : Θ → X × Bool → Bool} (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2)) :
    Measurable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      noisyPosRate q.2.1.1 (restrictGroup (eval q.1) false) q.2.2.1) :=
  (measurable_noisyPosRate_jointSample (m := n₀) (evala := fun θ ↦ restrictGroup (eval θ) false)
    (measurable_restrictGroup_joint heval false)).comp
    ((measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_jointSample_noisy₁ {Θ : Type*} [MeasurableSpace Θ] {n₀ n₁ : ℕ}
    {eval : Θ → X × Bool → Bool} (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2)) :
    Measurable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      noisyPosRate q.2.1.2 (restrictGroup (eval q.1) true) q.2.2.2) :=
  (measurable_noisyPosRate_jointSample (m := n₁) (evala := fun θ ↦ restrictGroup (eval θ) true)
    (measurable_restrictGroup_joint heval true)).comp
    ((measurable_fst.prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- Joint measurability of `randStatParityGap` in `(θ, ((D₀, D₁), (l₀, l₁)))`. -/
theorem measurable_randStatParityGap_privateFairClassifier_jointSample {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2)) :
    Measurable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      randStatParityGap μ₀ μ₁
        (privateFairClassifier q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)) := by
  convert measurable_postProcess_gap (measurable_jointSample_subPosProb μ₀ heval false)
    (measurable_jointSample_subPosProb μ₁ heval true)
    (measurable_jointSample_noisy₀ heval) (measurable_jointSample_noisy₁ heval) using 1
  ext q
  have hh₀ : Measurable (restrictGroup (eval q.1) false) :=
    (measurable_restrictGroup_joint heval false).comp measurable_prodMk_left
  have hh₁ : Measurable (restrictGroup (eval q.1) true) :=
    (measurable_restrictGroup_joint heval true).comp measurable_prodMk_left
  rw [randStatParityGap_def, privateFairClassifier_def,
    randGroupPosProb_postProcessFair_false_eq μ₀ _ _ hh₀ (noisyPosRate_mem_Icc q.2.1.2 _ q.2.2.2),
    randGroupPosProb_postProcessFair_true_eq μ₁ _ _ hh₁ (noisyPosRate_mem_Icc q.2.1.1 _ q.2.2.1)]

/-- Joint measurability of `randTotalDisagreeProb` in `(θ, ((D₀, D₁), (l₀, l₁)))`. -/
theorem measurable_randTotalDisagreeProb_privateFairClassifier_jointSample {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2)) :
    Measurable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      randTotalDisagreeProb μ₀ μ₁
        (privateFairClassifier q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)) := by
  convert measurable_postProcess_disagree (measurable_jointSample_subPosProb μ₀ heval false)
    (measurable_jointSample_subPosProb μ₁ heval true)
    (measurable_jointSample_noisy₀ heval) (measurable_jointSample_noisy₁ heval) using 1
  ext q
  have hh₀ : Measurable (restrictGroup (eval q.1) false) :=
    (measurable_restrictGroup_joint heval false).comp measurable_prodMk_left
  have hh₁ : Measurable (restrictGroup (eval q.1) true) :=
    (measurable_restrictGroup_joint heval true).comp measurable_prodMk_left
  rw [randTotalDisagreeProb_def, privateFairClassifier_def,
    randSubDisagreeProb_postProcessFair_false_eq μ₀ _ _ hh₀
      (noisyPosRate_mem_Icc q.2.1.2 _ q.2.2.2),
    randSubDisagreeProb_postProcessFair_true_eq μ₁ _ _ hh₁
      (noisyPosRate_mem_Icc q.2.1.1 _ q.2.2.1)]

/-- Joint measurability of `alg2ErrStar` in `(θ, ((D₀, D₁), (l₀, l₁)))`. -/
theorem measurable_alg2ErrStar_jointSample {Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2)) :
    Measurable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
        (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2) := by
  have hα := measurable_jointSample_subPosProb (n₀ := n₀) (n₁ := n₁) μ₀ heval false
  have hβ := measurable_jointSample_subPosProb (n₀ := n₀) (n₁ := n₁) μ₁ heval true
  have hγ := measurable_randStatParityGap_privateFairClassifier_jointSample μ₀ μ₁
    (n₀ := n₀) (n₁ := n₁) heval
  convert (measurable_const (a := (0 : ℝ))).max ((hα.sub hβ).norm.sub hγ) using 1
  ext q
  have hh₀ : Measurable (restrictGroup (eval q.1) false) :=
    (measurable_restrictGroup_joint heval false).comp measurable_prodMk_left
  have hh₁ : Measurable (restrictGroup (eval q.1) true) :=
    (measurable_restrictGroup_joint heval true).comp measurable_prodMk_left
  rw [alg2ErrStar_def]
  exact errStar_eq_max_zero_sub μ₀ μ₁ _ _ hh₀ hh₁ (randStatParityGap_nonneg μ₀ μ₁ _)

private lemma measurable_combineDecoupled_const {h₀ h₁ : X → Bool}
    (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun p : PUnit.{1} × (X × Bool) ↦ combineDecoupled h₀ h₁ p.2) := by
  simp_rw [combineDecoupled_def]
  exact Measurable.ite ((measurable_snd.comp measurable_snd) (MeasurableSet.singleton true))
    (hh₁.comp (measurable_fst.comp measurable_snd)) (hh₀.comp (measurable_fst.comp measurable_snd))

/-- Sample-and-noise measurability of `randStatParityGap` in `((D₀, D₁), (l₀, l₁))`. -/
theorem measurable_randStatParityGap_privateFairClassifier_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ}
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      randStatParityGap μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2)) := by
  simpa [Function.comp_def, restrictGroup_combineDecoupled_false,
    restrictGroup_combineDecoupled_true] using
    (measurable_randStatParityGap_privateFairClassifier_jointSample μ₀ μ₁ (n₀ := n₀) (n₁ := n₁)
      (eval := fun (_ : PUnit.{1}) ↦ combineDecoupled h₀ h₁)
      (measurable_combineDecoupled_const hh₀ hh₁)).comp
      ((measurable_const (a := PUnit.unit)).prodMk measurable_id)

/-- Sample-and-noise measurability of `randTotalDisagreeProb` in `((D₀, D₁), (l₀, l₁))`. -/
theorem measurable_randTotalDisagreeProb_privateFairClassifier_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ}
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁) := by
  simpa [Function.comp_def, restrictGroup_combineDecoupled_false,
    restrictGroup_combineDecoupled_true] using
    (measurable_randTotalDisagreeProb_privateFairClassifier_jointSample μ₀ μ₁ (n₀ := n₀) (n₁ := n₁)
      (eval := fun (_ : PUnit.{1}) ↦ combineDecoupled h₀ h₁)
      (measurable_combineDecoupled_const hh₀ hh₁)).comp
      ((measurable_const (a := PUnit.unit)).prodMk measurable_id)

/-- Sample-and-noise measurability of `alg2ErrStar` in `((D₀, D₁), (l₀, l₁))`. -/
theorem measurable_alg2ErrStar_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ}
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2) := by
  simpa [Function.comp_def, restrictGroup_combineDecoupled_false,
    restrictGroup_combineDecoupled_true] using
    (measurable_alg2ErrStar_jointSample μ₀ μ₁ (n₀ := n₀) (n₁ := n₁)
      (eval := fun (_ : PUnit.{1}) ↦ combineDecoupled h₀ h₁)
      (measurable_combineDecoupled_const hh₀ hh₁)).comp
      ((measurable_const (a := PUnit.unit)).prodMk measurable_id)

end ConcentrationAndMeasurability

end Papers.arxiv_2402_15603
