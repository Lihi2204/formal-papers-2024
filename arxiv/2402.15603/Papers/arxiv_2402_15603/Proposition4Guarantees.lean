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

public import Papers.arxiv_2402_15603.EmpiricalConcentration

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition 4: Expected Fairness and Utility Guarantees for Algorithm 2

Formalizes Proposition 4 (`\label{alg2Exp}`, lines 486–504, Appendix A lines 1183–1250) of Hrad
Ghoukasian and Shahab Asoodeh, *Differentially Private Fair Binary Classifications*
(`arXiv:2402.15603v2`, `second_version_arXiv_new_template.tex`), under standard Lean axioms, at
fixed datasets and classifiers, over finite-sample and Laplace-noise randomness, and jointly over
classifier-parameter, finite-sample, and Laplace-noise randomness:

1. **Fixed-dataset integrability and Laplace-noise expectation bounds**:
   - Fixed-dataset, fixed-classifier integrability and expectation bounds retaining
     $|e_0| + |e_1|$ (`integrable_randStatParityGap_privateFairClassifier`,
     `integrable_randTotalDisagreeProb_privateFairClassifier`, `integrable_alg2ErrStar`,
     `integral_randStatParityGap_privateFairClassifier_le`,
     `integral_randTotalDisagreeProb_sub_alg2ErrStar_le`,
     `integral_randTotalDisagreeProb_privateFairClassifier_le`, `*_le_of_eq`).
2. **Sample-and-noise integrability and expectation bounds**:
   - Fixed-classifier integrability and expectation bounds over
     `(sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)`
     (`integrable_randStatParityGap_privateFairClassifier_sample`,
     `integrable_randTotalDisagreeProb_privateFairClassifier_sample`,
     `integrable_alg2ErrStar_sample`,
     `integral_randStatParityGap_privateFairClassifier_sample_le`,
     `integral_randTotalDisagreeProb_sub_alg2ErrStar_sample_le`,
     `integral_randTotalDisagreeProb_privateFairClassifier_sample_le`).
3. **Joint parameter-sample-noise guarantees and Proposition 4**:
   - Single-`Θ` joint integrability and Fubini expectation bounds over
     `P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))`
     (`integrable_*_jointSample`, `integral_*_jointSample_le`).
   - Combined Proposition 4 in general, proportional-split, fixed-classifier, and conditional
     feature-marginal forms (`proposition4_guarantees`, `proposition4_guarantees_prop`,
     `proposition4_guarantees_fixed`, `proposition4_guarantees_joint`,
     `proposition4_guarantees_joint_prop`).

## Main declarations

- `Papers.arxiv_2402_15603.integrable_randStatParityGap_privateFairClassifier`,
  `Papers.arxiv_2402_15603.integrable_randTotalDisagreeProb_privateFairClassifier`,
  `Papers.arxiv_2402_15603.integrable_alg2ErrStar`,
  `Papers.arxiv_2402_15603.integrable_randStatParityGap_privateFairClassifier_sample`,
  `Papers.arxiv_2402_15603.integrable_randTotalDisagreeProb_privateFairClassifier_sample`,
  `Papers.arxiv_2402_15603.integrable_alg2ErrStar_sample`,
  `Papers.arxiv_2402_15603.integrable_randStatParityGap_privateFairClassifier_jointSample`,
  `Papers.arxiv_2402_15603.integrable_randTotalDisagreeProb_privateFairClassifier_jointSample`,
  `Papers.arxiv_2402_15603.integrable_alg2ErrStar_jointSample`: integrability lemmas.
- `Papers.arxiv_2402_15603.integral_randStatParityGap_privateFairClassifier_le`,
  `Papers.arxiv_2402_15603.integral_randTotalDisagreeProb_sub_alg2ErrStar_le`,
  `Papers.arxiv_2402_15603.integral_randTotalDisagreeProb_privateFairClassifier_le`,
  `Papers.arxiv_2402_15603.integral_randStatParityGap_privateFairClassifier_sample_le`,
  `Papers.arxiv_2402_15603.integral_randTotalDisagreeProb_sub_alg2ErrStar_sample_le`,
  `Papers.arxiv_2402_15603.integral_randTotalDisagreeProb_privateFairClassifier_sample_le`,
  `Papers.arxiv_2402_15603.integral_randStatParityGap_privateFairClassifier_jointSample_le`,
  `Papers.arxiv_2402_15603.integral_randTotalDisagreeProb_sub_alg2ErrStar_jointSample_le`,
  `Papers.arxiv_2402_15603.integral_randTotalDisagreeProb_privateFairClassifier_jointSample_le`:
  expected fairness and utility inequalities.
- `Papers.arxiv_2402_15603.proposition4_guarantees`,
  `Papers.arxiv_2402_15603.proposition4_guarantees_prop`,
  `Papers.arxiv_2402_15603.proposition4_guarantees_fixed`,
  `Papers.arxiv_2402_15603.proposition4_guarantees_joint`,
  `Papers.arxiv_2402_15603.proposition4_guarantees_joint_prop`: Proposition 4.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section III-B, Proposition 4 (`\label{alg2Exp}`, lines 486–504) and Appendix A
    (lines 1183–1250).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

section Proposition4

variable {X : Type*} [MeasurableSpace X]

private lemma randStatParityGap_le_two (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (h : ℝ → X × Bool → Bool) :
    ‖randStatParityGap μ₀ μ₁ h‖ ≤ 2 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have h0_le : randGroupPosProb μ₀ h false ≤ 1 := by
    rw [randGroupPosProb_def]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h1_le : randGroupPosProb μ₁ h true ≤ 1 := by
    rw [randGroupPosProb_def]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h0_nn : 0 ≤ randGroupPosProb μ₀ h false := by
    rw [randGroupPosProb_def]; exact measureReal_nonneg
  have h1_nn : 0 ≤ randGroupPosProb μ₁ h true := by
    rw [randGroupPosProb_def]; exact measureReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (randStatParityGap_nonneg μ₀ μ₁ h), randStatParityGap_def]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0_nn, abs_of_nonneg h1_nn]; linarith)

private lemma randTotalDisagreeProb_le_two (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (h : ℝ → X × Bool → Bool) (h₀ h₁ : X → Bool) :
    ‖randTotalDisagreeProb μ₀ μ₁ h h₀ h₁‖ ≤ 2 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [Real.norm_eq_abs, abs_of_nonneg (randTotalDisagreeProb_nonneg μ₀ μ₁ h h₀ h₁),
    randTotalDisagreeProb_def, randSubDisagreeProb_def, randSubDisagreeProb_def]
  have h0 :
      (μ₀.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : X × ℝ | h p.2 (p.1, false) ≠ h₀ p.1} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h1 :
      (μ₁.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : X × ℝ | h p.2 (p.1, true) ≠ h₁ p.1} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  linarith

private lemma alg2ErrStar_le_two (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (l : ℝ × ℝ) :
    ‖alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l‖ ≤ 2 := by
  have hIcc := errStar_mem_Icc_of_nonneg μ₀ μ₁ h₀ h₁
    (randStatParityGap_nonneg μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l))
  rw [alg2ErrStar_def, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
  exact hIcc.2

private lemma measurable_restrictGroup_of_joint {Θ : Type*} [MeasurableSpace Θ]
    {eval : Θ → X × Bool → Bool} (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    (θ : Θ) (a : Bool) : Measurable (restrictGroup (eval θ) a) := by
  have hEq : restrictGroup (eval θ) a = fun x : X ↦ eval θ (x, a) := by
    ext x; exact restrictGroup_apply (eval θ) a x
  rw [hEq]
  exact heval.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

private lemma isProbabilityMeasure_sampleProdLaplace (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    IsProbabilityMeasure ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) := by
  have _ : IsProbabilityMeasure (sampleMeasure μ₀ μ₁ n₀ n₁) :=
    isProbabilityMeasure_sampleMeasure μ₀ μ₁ n₀ n₁
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  infer_instance

private lemma integral_prod_le_const_of_forall {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ : Measure α) [IsProbabilityMeasure P₁] (P₂ : Measure β)
    [IsProbabilityMeasure P₂] {f : α × β → ℝ} {c : ℝ}
    (hf : Integrable f (P₁.prod P₂)) (h : ∀ x : α, ∫ y, f (x, y) ∂P₂ ≤ c) :
    ∫ p, f p ∂(P₁.prod P₂) ≤ c := by
  have hle : ∫ p, f p ∂(P₁.prod P₂) ≤ ∫ _ : α × β, c ∂(P₁.prod P₂) :=
    integral_prod_le_of_forall P₁ P₂ hf (integrable_const c) fun x ↦ by
      simpa [integral_const, probReal_univ, one_smul] using h x
  simpa [integral_const, probReal_univ, one_smul] using hle

private lemma integrable_sample_and_laplace_error_sum (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    Integrable
      (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
        |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
          |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|)
      ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) := by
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
  have hint_L : Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      |q.2.1| + |q.2.2|) (PS.prod PL) :=
    (integrable_abs_add_abs_laplacePairMeasure hε₀ hε₁).comp_snd PS
  have hEq : (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
        |empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
          |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|) =
      fun q ↦ (|empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁|) + (|q.2.1| + |q.2.2|) :=
    funext fun _ ↦ by ring
  rw [hEq]
  exact (hint_e₀.add hint_e₁).add hint_L

/-! ### Fixed-dataset, fixed-classifier integrability and Laplace-noise expectations -/

/-- Integrability of `randStatParityGap` of `privateFairClassifier` under any finite measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_randStatParityGap_privateFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    Integrable
      (fun l : ℝ × ℝ ↦
        randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l)) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_randStatParityGap_privateFairClassifier μ₀ μ₁
      D₀ D₁ h₀ h₁ hh₀ hh₁).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ randStatParityGap_le_two μ₀ μ₁ _)

/-- Integrability of `randTotalDisagreeProb` of `privateFairClassifier` under any finite measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_randTotalDisagreeProb_privateFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    Integrable
      (fun l : ℝ × ℝ ↦
        randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_randTotalDisagreeProb_privateFairClassifier μ₀ μ₁
      D₀ D₁ h₀ h₁ hh₀ hh₁).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ randTotalDisagreeProb_le_two μ₀ μ₁ _ h₀ h₁)

/-- Integrability of `alg2ErrStar` under any finite measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_alg2ErrStar (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    Integrable (fun l : ℝ × ℝ ↦ alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁).aestronglyMeasurable
    (ae_of_all _ fun l ↦ alg2ErrStar_le_two μ₀ μ₁ D₀ D₁ h₀ h₁ l)

/-- **Proposition 4, Part 1 (Fixed-dataset expected fairness guarantee)** (`\label{alg2Exp}`,
Appendix A lines 1198–1212). -/
theorem integral_randStatParityGap_privateFairClassifier_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ l, randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l)
        ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) ≤
      |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
        |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
        laplaceNoiseMean n₀ n₁ ε₀ ε₁ := by
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  let e := |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
    |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁|
  have hint_lhs :=
    integrable_randStatParityGap_privateFairClassifier μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁
      (laplacePairMeasure n₀ n₁ ε₀ ε₁)
  have hint_noise := integrable_abs_add_abs_laplacePairMeasure (n₀ := n₀) (n₁ := n₁) hε₀ hε₁
  calc
    ∫ l, randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l)
        ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁)
      ≤ ∫ l, (e + (|l.1| + |l.2|)) ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
        integral_mono hint_lhs ((integrable_const e).add hint_noise) fun l ↦ by
          have h := randStatParityGap_privateFairClassifier_le_abs_err_add_noise μ₀ μ₁ D₀ D₁ h₀ h₁
            hh₀ hh₁ l
          dsimp [e]; linarith
    _ = e + ∫ l, (|l.1| + |l.2|) ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) := by
        rw [integral_add (integrable_const e) hint_noise, integral_const, probReal_univ, one_smul]
    _ = e + laplaceNoiseMean n₀ n₁ ε₀ ε₁ := by
        rw [integral_abs_add_abs_laplacePairMeasure hε₀ hε₁]

/-- **Proposition 4, Part 2 (Fixed-dataset utility difference form)** (`\label{alg2Exp}`,
Appendix A lines 1202–1212). -/
theorem integral_randTotalDisagreeProb_sub_alg2ErrStar_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ l, (randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁ -
        alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l) ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) ≤
      (5 / 2 : ℝ) *
        (|empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
          |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
          laplaceNoiseMean n₀ n₁ ε₀ ε₁) := by
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  let e := |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
    |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁|
  have hint_lhs :=
    (integrable_randTotalDisagreeProb_privateFairClassifier μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁
      (laplacePairMeasure n₀ n₁ ε₀ ε₁)).sub
      (integrable_alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ (laplacePairMeasure n₀ n₁ ε₀ ε₁))
  have hint_noise := integrable_abs_add_abs_laplacePairMeasure (n₀ := n₀) (n₁ := n₁) hε₀ hε₁
  calc
    ∫ l, (randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁ -
        alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l) ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁)
      ≤ ∫ l, ((5 / 2 : ℝ) * (e + (|l.1| + |l.2|))) ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
        integral_mono hint_lhs (((integrable_const e).add hint_noise).const_mul (5 / 2 : ℝ))
          fun l ↦ by
            have h := randTotalDisagreeProb_sub_alg2ErrStar_le_noise μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ l
            dsimp [e]; linarith
    _ = (5 / 2 : ℝ) * (e + ∫ l, (|l.1| + |l.2|) ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁)) := by
        rw [integral_const_mul, integral_add (integrable_const e) hint_noise, integral_const,
          probReal_univ, one_smul]
    _ = (5 / 2 : ℝ) * (e + laplaceNoiseMean n₀ n₁ ε₀ ε₁) := by
        rw [integral_abs_add_abs_laplacePairMeasure hε₀ hε₁]

/-- **Proposition 4, Part 2 (Fixed-dataset expected utility guarantee)** (`\label{alg2Exp}`,
Appendix A lines 1202–1212). -/
theorem integral_randTotalDisagreeProb_privateFairClassifier_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ l, randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁
        ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) ≤
      (∫ l, alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁)) +
        (5 / 2 : ℝ) *
          (|empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
            |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
            laplaceNoiseMean n₀ n₁ ε₀ ε₁) := by
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have hsub := integral_randTotalDisagreeProb_sub_alg2ErrStar_le μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁
  have hint_dis :=
    integrable_randTotalDisagreeProb_privateFairClassifier μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁
      (laplacePairMeasure n₀ n₁ ε₀ ε₁)
  have hint_err :=
    integrable_alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ (laplacePairMeasure n₀ n₁ ε₀ ε₁)
  rw [integral_sub hint_dis hint_err] at hsub
  linarith

/-- **Proposition 4, Part 1 (Zero-estimation-error form, fixed dataset and classifiers)**. -/
theorem integral_randStatParityGap_privateFairClassifier_le_of_eq (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (hα : empiricalPosRate D₀ h₀ = subPosProb μ₀ h₀)
    (hβ : empiricalPosRate D₁ h₁ = subPosProb μ₁ h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ l, randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l)
        ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) ≤
      laplaceNoiseMean n₀ n₁ ε₀ ε₁ := by
  have h := integral_randStatParityGap_privateFairClassifier_le μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁
  simpa [hα, hβ] using h

/-- **Proposition 4, Part 2 (Zero-estimation-error form, fixed dataset and classifiers)**. -/
theorem integral_randTotalDisagreeProb_privateFairClassifier_le_of_eq (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (hα : empiricalPosRate D₀ h₀ = subPosProb μ₀ h₀)
    (hβ : empiricalPosRate D₁ h₁ = subPosProb μ₁ h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ l, randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁
        ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁) ≤
      (∫ l, alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l ∂(laplacePairMeasure n₀ n₁ ε₀ ε₁)) +
        (5 / 2 : ℝ) * laplaceNoiseMean n₀ n₁ ε₀ ε₁ := by
  have h :=
    integral_randTotalDisagreeProb_privateFairClassifier_le μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁
  simpa [hα, hβ] using h

/-! ### Sample-and-noise integrability and expectation bounds (fixed classifier) -/

/-- Sample-and-noise integrability of `randStatParityGap` under any finite measure on
`((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)`. -/
theorem integrable_randStatParityGap_privateFairClassifier_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ}
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (ν : Measure (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ))) [IsFiniteMeasure ν] :
    Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      randStatParityGap μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2)) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_randStatParityGap_privateFairClassifier_sample μ₀ μ₁
      h₀ h₁ hh₀ hh₁).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ randStatParityGap_le_two μ₀ μ₁ _)

/-- Sample-and-noise integrability of `randTotalDisagreeProb` under any finite measure on
`((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)`. -/
theorem integrable_randTotalDisagreeProb_privateFairClassifier_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ}
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (ν : Measure (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ))) [IsFiniteMeasure ν] :
    Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_randTotalDisagreeProb_privateFairClassifier_sample μ₀ μ₁
      h₀ h₁ hh₀ hh₁).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ randTotalDisagreeProb_le_two μ₀ μ₁ _ h₀ h₁)

/-- Sample-and-noise integrability of `alg2ErrStar` under any finite measure on
`((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)`. -/
theorem integrable_alg2ErrStar_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {n₀ n₁ : ℕ}
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (ν : Measure (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ))) [IsFiniteMeasure ν] :
    Integrable (fun q : ((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ) ↦
      alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_alg2ErrStar_sample μ₀ μ₁ h₀ h₁ hh₀ hh₁).aestronglyMeasurable
    (ae_of_all _ fun q ↦ alg2ErrStar_le_two μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2)

/-- **Proposition 4, Part 1 (Fixed-classifier sample-and-noise fairness guarantee)**
(`\label{alg2Exp}`, line 490, Appendix A line 1243): taking expectations over both the i.i.d.
post-processing sample `(D₀, D₁) ~ μ₀^⊗n₀ ⊗ μ₁^⊗n₁` and Laplace noise `(L₀, L₁)`,
$$\mathbb{E}[\Delta_{SP}(h^*_{\varepsilon',\delta',\mathrm{Fair}})] \le
  \frac{1}{n_0 \varepsilon_0} + \frac{1}{n_1 \varepsilon_1} +
  \sqrt{\frac{1}{4 n_0}} + \sqrt{\frac{1}{4 n_1}}.$$ -/
theorem integral_randStatParityGap_privateFairClassifier_sample_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randStatParityGap μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2)
        ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) ≤
      v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  have _ := isProbabilityMeasure_sampleProdLaplace (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ hε₀ hε₁
  have hint_lhs := integrable_randStatParityGap_privateFairClassifier_sample μ₀ μ₁ h₀ h₁ hh₀ hh₁
    ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))
  have hint_err := integrable_sample_and_laplace_error_sum (n₀ := n₀) (n₁ := n₁)
    μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁
  exact (integral_mono hint_lhs hint_err fun q ↦
      randStatParityGap_privateFairClassifier_le_abs_err_add_noise
        μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ hh₀ hh₁ q.2).trans
    (integral_sample_and_laplace_error_sum_le μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁)

/-- **Proposition 4, Part 2 (Fixed-classifier sample-and-noise utility difference form)**
(`\label{alg2Exp}`, Appendix A lines 1202–1248). -/
theorem integral_randTotalDisagreeProb_sub_alg2ErrStar_sample_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, (randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁ -
        alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2)
        ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) ≤
      (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  have _ := isProbabilityMeasure_sampleProdLaplace (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ hε₀ hε₁
  let ν := (sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)
  have hint_lhs :=
    (integrable_randTotalDisagreeProb_privateFairClassifier_sample μ₀ μ₁ h₀ h₁ hh₀ hh₁ ν).sub
      (integrable_alg2ErrStar_sample μ₀ μ₁ h₀ h₁ hh₀ hh₁ ν)
  have hint_err := integrable_sample_and_laplace_error_sum (n₀ := n₀) (n₁ := n₁)
    μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁
  calc
    ∫ q, (randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁ -
        alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2) ∂ν
      ≤ ∫ q, (5 / 2 : ℝ) * (|empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
          |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|) ∂ν :=
        integral_mono hint_lhs (hint_err.const_mul (5 / 2 : ℝ)) fun q ↦
          randTotalDisagreeProb_sub_alg2ErrStar_le_noise μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ hh₀ hh₁ q.2
    _ = (5 / 2 : ℝ) * ∫ q, (|empiricalPosRate q.1.1 h₀ - subPosProb μ₀ h₀| +
          |empiricalPosRate q.1.2 h₁ - subPosProb μ₁ h₁| + |q.2.1| + |q.2.2|) ∂ν :=
        integral_const_mul _ _
    _ ≤ (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ :=
        mul_le_mul_of_nonneg_left
          (integral_sample_and_laplace_error_sum_le μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁) (by norm_num)

/-- **Proposition 4, Part 2 (Fixed-classifier sample-and-noise expected utility guarantee)**
(`\label{alg2Exp}`, lines 494–498, Appendix A lines 1245–1249). -/
theorem integral_randTotalDisagreeProb_privateFairClassifier_sample_le (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁
        ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) ≤
      (∫ q, alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2
          ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) +
        (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  have _ := isProbabilityMeasure_sampleProdLaplace (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ hε₀ hε₁
  let ν := (sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)
  have hsub := integral_randTotalDisagreeProb_sub_alg2ErrStar_sample_le
    (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁
  have hint_dis :=
    integrable_randTotalDisagreeProb_privateFairClassifier_sample μ₀ μ₁ h₀ h₁ hh₀ hh₁ ν
  have hint_err := integrable_alg2ErrStar_sample μ₀ μ₁ h₀ h₁ hh₀ hh₁ ν
  rw [integral_sub hint_dis hint_err] at hsub
  linarith

/-! ### Joint parameter-sample-noise integrability and expectation bounds -/

/-- Joint parameter-sample-noise integrability of `randStatParityGap` under any finite measure on
`Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ))`. -/
theorem integrable_randStatParityGap_privateFairClassifier_jointSample {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    (ν : Measure (Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)))) [IsFiniteMeasure ν] :
    Integrable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      randStatParityGap μ₀ μ₁
        (privateFairClassifier q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_randStatParityGap_privateFairClassifier_jointSample μ₀ μ₁
      heval).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ randStatParityGap_le_two μ₀ μ₁ _)

/-- Joint parameter-sample-noise integrability of `randTotalDisagreeProb` under any finite measure
on `Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ))`. -/
theorem integrable_randTotalDisagreeProb_privateFairClassifier_jointSample {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    (ν : Measure (Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)))) [IsFiniteMeasure ν] :
    Integrable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      randTotalDisagreeProb μ₀ μ₁
        (privateFairClassifier q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_randTotalDisagreeProb_privateFairClassifier_jointSample μ₀ μ₁
      heval).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ randTotalDisagreeProb_le_two μ₀ μ₁ _ _ _)

/-- Joint parameter-sample-noise integrability of `alg2ErrStar` under any finite measure on
`Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ))`. -/
theorem integrable_alg2ErrStar_jointSample {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    (ν : Measure (Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)))) [IsFiniteMeasure ν] :
    Integrable (fun q : Θ × (((Fin n₀ → X) × (Fin n₁ → X)) × (ℝ × ℝ)) ↦
      alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
        (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2) ν :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_alg2ErrStar_jointSample μ₀ μ₁ heval).aestronglyMeasurable
    (ae_of_all _ fun q ↦ alg2ErrStar_le_two μ₀ μ₁ q.2.1.1 q.2.1.2 _ _ q.2.2)

/-- **Proposition 4, Part 1 (Joint parameter-sample-noise expected fairness guarantee)**
(`\label{alg2Exp}`, line 490) over `P ⊗ (sampleMeasure ⊗ laplacePairMeasure)`. -/
theorem integral_randStatParityGap_privateFairClassifier_jointSample_le {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (P : Measure Θ) [IsProbabilityMeasure P] {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  have _ := isProbabilityMeasure_sampleProdLaplace (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ hε₀ hε₁
  let ν := (sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)
  refine integral_prod_le_const_of_forall P ν
    (integrable_randStatParityGap_privateFairClassifier_jointSample μ₀ μ₁ heval (P.prod ν))
    fun θ ↦ integral_randStatParityGap_privateFairClassifier_sample_le μ₀ μ₁
      (restrictGroup (eval θ) false) (restrictGroup (eval θ) true)
      (measurable_restrictGroup_of_joint heval θ false)
      (measurable_restrictGroup_of_joint heval θ true) hε₀ hε₁

/-- **Proposition 4, Part 2 (Joint parameter-sample-noise utility difference form)**
(`\label{alg2Exp}`, Appendix A lines 1202–1248) over
`P ⊗ (sampleMeasure ⊗ laplacePairMeasure)`. -/
theorem integral_randTotalDisagreeProb_sub_alg2ErrStar_jointSample_le {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (P : Measure Θ) [IsProbabilityMeasure P] {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, (randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) -
        alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  have _ := isProbabilityMeasure_sampleProdLaplace (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ hε₀ hε₁
  let ν := (sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)
  refine integral_prod_le_const_of_forall P ν
    ((integrable_randTotalDisagreeProb_privateFairClassifier_jointSample μ₀ μ₁ heval (P.prod ν)).sub
      (integrable_alg2ErrStar_jointSample μ₀ μ₁ heval (P.prod ν)))
    fun θ ↦ integral_randTotalDisagreeProb_sub_alg2ErrStar_sample_le μ₀ μ₁
      (restrictGroup (eval θ) false) (restrictGroup (eval θ) true)
      (measurable_restrictGroup_of_joint heval θ false)
      (measurable_restrictGroup_of_joint heval θ true) hε₀ hε₁

/-- **Proposition 4, Part 2 (Joint parameter-sample-noise expected utility guarantee)**
(`\label{alg2Exp}`, lines 494–498) over `P ⊗ (sampleMeasure ⊗ laplacePairMeasure)`. -/
theorem integral_randTotalDisagreeProb_privateFairClassifier_jointSample_le {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (P : Measure Θ) [IsProbabilityMeasure P] {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)
        ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      (∫ q, alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2
          ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)))) +
        (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  have _ := isProbabilityMeasure_sampleProdLaplace (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ hε₀ hε₁
  let ν := P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))
  have hsub := integral_randTotalDisagreeProb_sub_alg2ErrStar_jointSample_le
    (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ P heval hε₀ hε₁
  have hint_dis :=
    integrable_randTotalDisagreeProb_privateFairClassifier_jointSample μ₀ μ₁ heval ν
  have hint_err := integrable_alg2ErrStar_jointSample μ₀ μ₁ heval ν
  rw [integral_sub hint_dis hint_err] at hsub
  linarith

/-! ### Combined Proposition 4 theorem family -/

/-- **Combined Proposition 4 (Expected fairness and utility guarantees of Algorithm 2)**
(`\label{alg2Exp}`, lines 486–504), taking expectations jointly over an independent classifier
parameter distribution $P$, the i.i.d. subgroup post-processing samples
$(D_0, D_1) \sim \mu_0^{\otimes n_0} \otimes \mu_1^{\otimes n_1}$, and Laplace noise
$(L_0, L_1) \sim \mathrm{Lap}(1 / (n_0 \varepsilon_0)) \otimes
\mathrm{Lap}(1 / (n_1 \varepsilon_1))$. -/
theorem proposition4_guarantees {Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (P : Measure Θ) [IsProbabilityMeasure P]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      v2FairnessMean n₀ n₁ ε₀ ε₁ ∧
    ∫ q, randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)
        ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      (∫ q, alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2
          ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)))) +
        (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ :=
  ⟨integral_randStatParityGap_privateFairClassifier_jointSample_le μ₀ μ₁ P heval hε₀ hε₁,
    integral_randTotalDisagreeProb_privateFairClassifier_jointSample_le μ₀ μ₁ P heval hε₀ hε₁⟩

/-- **Combined Proposition 4 in proportional-split form** (`\label{alg2Exp}`, lines 490 and 496):
when $n_0 = n \theta$ and $n_1 = n (1 - \theta)$, the bound equals
$\frac{1}{n \theta \varepsilon_0} + \frac{1}{n (1 - \theta) \varepsilon_1} +
\sqrt{\frac{1}{4 n \theta}} + \sqrt{\frac{1}{4 n (1 - \theta)}}$. -/
theorem proposition4_guarantees_prop {Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (P : Measure Θ) [IsProbabilityMeasure P]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (n : ℕ) (θ : ℝ)
    (hn₀ : (n₀ : ℝ) = (n : ℝ) * θ) (hn₁ : (n₁ : ℝ) = (n : ℝ) * (1 - θ))
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      1 / ((n : ℝ) * θ * ε₀) + 1 / ((n : ℝ) * (1 - θ) * ε₁) +
        Real.sqrt (1 / (4 * (n : ℝ) * θ)) + Real.sqrt (1 / (4 * (n : ℝ) * (1 - θ))) ∧
    ∫ q, randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)
        ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      (∫ q, alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2
          ∂(P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)))) +
        (5 / 2 : ℝ) *
          (1 / ((n : ℝ) * θ * ε₀) + 1 / ((n : ℝ) * (1 - θ) * ε₁) +
            Real.sqrt (1 / (4 * (n : ℝ) * θ)) + Real.sqrt (1 / (4 * (n : ℝ) * (1 - θ)))) := by
  have h := proposition4_guarantees (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ P eval heval hε₀ hε₁
  rwa [v2FairnessMean_eq_prop hn₀ hn₁] at h

/-- **Combined Proposition 4 for a fixed classifier pair** `(h₀, h₁)` over
`(sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)` (`\label{alg2Exp}`,
lines 486–504). -/
theorem proposition4_guarantees_fixed (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randStatParityGap μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2)
        ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) ≤
      v2FairnessMean n₀ n₁ ε₀ ε₁ ∧
    ∫ q, randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁
        ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) ≤
      (∫ q, alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2
          ∂((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) +
        (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ :=
  ⟨integral_randStatParityGap_privateFairClassifier_sample_le μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁,
    integral_randTotalDisagreeProb_privateFairClassifier_sample_le μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁⟩

/-- **Combined Proposition 4 specialized to conditional feature marginals**
$\mu^X_0 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{false}$ and
$\mu^X_1 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{true}$ of a joint probability distribution
$\mu$ over $(X, A, Y)$. -/
theorem proposition4_guarantees_joint {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure (X × Bool × Bool)) [IsProbabilityMeasure μ]
    (hA₀ : μ (subgroupEvent (X := X) false) ≠ 0)
    (hA₁ : μ (subgroupEvent (X := X) true) ≠ 0)
    (P : Measure Θ) [IsProbabilityMeasure P]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        ∂(P.prod ((sampleMeasure (condFeatureMarginal μ false)
          (condFeatureMarginal μ true) n₀ n₁).prod
          (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      v2FairnessMean n₀ n₁ ε₀ ε₁ ∧
    ∫ q, randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)
        ∂(P.prod ((sampleMeasure (condFeatureMarginal μ false)
          (condFeatureMarginal μ true) n₀ n₁).prod
          (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      (∫ q, alg2ErrStar (condFeatureMarginal μ false) (condFeatureMarginal μ true)
            q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2
          ∂(P.prod
            ((sampleMeasure (condFeatureMarginal μ false) (condFeatureMarginal μ true) n₀ n₁).prod
              (laplacePairMeasure n₀ n₁ ε₀ ε₁)))) +
        (5 / 2 : ℝ) * v2FairnessMean n₀ n₁ ε₀ ε₁ := by
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₀
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₁
  exact proposition4_guarantees (condFeatureMarginal μ false) (condFeatureMarginal μ true)
    P eval heval hε₀ hε₁

/-- **Combined Proposition 4 specialized to conditional feature marginals in proportional-split
form** (`\label{alg2Exp}`, lines 490 and 496). -/
theorem proposition4_guarantees_joint_prop {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure (X × Bool × Bool)) [IsProbabilityMeasure μ]
    (hA₀ : μ (subgroupEvent (X := X) false) ≠ 0)
    (hA₁ : μ (subgroupEvent (X := X) true) ≠ 0)
    (P : Measure Θ) [IsProbabilityMeasure P]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (n : ℕ) (θ : ℝ)
    (hn₀ : (n₀ : ℝ) = (n : ℝ) * θ) (hn₁ : (n₁ : ℝ) = (n : ℝ) * (1 - θ))
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∫ q, randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        ∂(P.prod ((sampleMeasure (condFeatureMarginal μ false)
          (condFeatureMarginal μ true) n₀ n₁).prod
          (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      1 / ((n : ℝ) * θ * ε₀) + 1 / ((n : ℝ) * (1 - θ) * ε₁) +
        Real.sqrt (1 / (4 * (n : ℝ) * θ)) + Real.sqrt (1 / (4 * (n : ℝ) * (1 - θ))) ∧
    ∫ q, randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)
        ∂(P.prod ((sampleMeasure (condFeatureMarginal μ false)
          (condFeatureMarginal μ true) n₀ n₁).prod
          (laplacePairMeasure n₀ n₁ ε₀ ε₁))) ≤
      (∫ q, alg2ErrStar (condFeatureMarginal μ false) (condFeatureMarginal μ true)
            q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2
          ∂(P.prod
            ((sampleMeasure (condFeatureMarginal μ false) (condFeatureMarginal μ true) n₀ n₁).prod
              (laplacePairMeasure n₀ n₁ ε₀ ε₁)))) +
        (5 / 2 : ℝ) *
          (1 / ((n : ℝ) * θ * ε₀) + 1 / ((n : ℝ) * (1 - θ) * ε₁) +
            Real.sqrt (1 / (4 * (n : ℝ) * θ)) + Real.sqrt (1 / (4 * (n : ℝ) * (1 - θ)))) := by
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₀
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₁
  exact proposition4_guarantees_prop (condFeatureMarginal μ false) (condFeatureMarginal μ true)
    P n θ hn₀ hn₁ eval heval hε₀ hε₁

end Proposition4

end Papers.arxiv_2402_15603
