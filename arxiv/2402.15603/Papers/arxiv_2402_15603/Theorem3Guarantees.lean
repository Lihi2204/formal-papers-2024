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
public import Papers.arxiv_2402_15603.PrivacyComposition

/-!
# Theorem 3: Privacy and High-Probability Fairness and Utility Guarantees

Formalizes Theorem 3 Parts 1–3 (`\label{alg2WHP}`, lines 442–472, Appendix A lines 1027–1181) of
Hrad Ghoukasian and Shahab Asoodeh, *Differentially Private Fair Binary Classifications*
(`arXiv:2402.15603v2`, `second_version_arXiv_new_template.tex`), under standard Lean axioms, at
fixed datasets and classifiers, over finite-sample and Laplace-noise randomness, and jointly over
base-classifier parameter, finite-sample, and Laplace-noise randomness:

1. **Fixed-dataset, fixed-classifier high-probability bounds**:
   - Statistical parity and utility gap bounds over `laplacePairMeasure n₀ n₁ ε₀ ε₁` retaining
     $|e_0| + |e_1|$ (`probLe_randStatParityGap_privateFairClassifier`,
     `probLe_randTotalDisagreeProb_privateFairClassifier`,
     `probLe_randTotalDisagreeProb_sub_alg2ErrStar`) and exact-rate corollaries (`*_of_eq`).
2. **Sample-and-noise high-probability bounds**:
   - Fixed-classifier Theorem 3 Parts 2–3 over
     `(sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)` combining Hoeffding
     concentration and Laplace tails (`probLe_randStatParityGap_privateFairClassifier_sample`,
     `probLe_randTotalDisagreeProb_privateFairClassifier_sample`,
     `probLe_randTotalDisagreeProb_sub_alg2ErrStar_sample`).
3. **Joint parameter-sample-noise guarantees and unified Theorem 3**:
   - Single-`Θ` lifting to
     `P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))`
     (`probLe_randStatParityGap_privateFairClassifier_jointSample`,
     `probLe_randTotalDisagreeProb_privateFairClassifier_jointSample`).
   - Combined Theorem 3 wiring `PrivacyComposition.isDifferentiallyPrivate_algorithm2` and
     `isDifferentiallyPrivate_algorithm2ByAttr` to the joint sample-and-noise fairness and utility
     guarantees (`theorem3_guarantees`, `theorem3_guarantees_prop`, `theorem3_guarantees_byAttr`,
     `theorem3_guarantees_joint`, `theorem3_guarantees_joint_prop`,
     `theorem3_guarantees_of_hammingDistOne`, `theorem3_guarantees_byAttr_of_hammingDistOne`).

## Main declarations

- `Papers.arxiv_2402_15603.probLe_randStatParityGap_privateFairClassifier`,
  `Papers.arxiv_2402_15603.probLe_randTotalDisagreeProb_privateFairClassifier`,
  `Papers.arxiv_2402_15603.probLe_randTotalDisagreeProb_sub_alg2ErrStar`,
  `Papers.arxiv_2402_15603.probLe_randStatParityGap_privateFairClassifier_of_eq`,
  `Papers.arxiv_2402_15603.probLe_randTotalDisagreeProb_privateFairClassifier_of_eq`:
  fixed-dataset, fixed-classifier high-probability guarantees.
- `Papers.arxiv_2402_15603.probLe_randStatParityGap_privateFairClassifier_sample`,
  `Papers.arxiv_2402_15603.probLe_randTotalDisagreeProb_privateFairClassifier_sample`,
  `Papers.arxiv_2402_15603.probLe_randTotalDisagreeProb_sub_alg2ErrStar_sample`:
  fixed-classifier sample-and-noise high-probability guarantees.
- `Papers.arxiv_2402_15603.probLe_randStatParityGap_privateFairClassifier_jointSample`,
  `Papers.arxiv_2402_15603.probLe_randTotalDisagreeProb_privateFairClassifier_jointSample`,
  `Papers.arxiv_2402_15603.theorem3_guarantees`,
  `Papers.arxiv_2402_15603.theorem3_guarantees_prop`,
  `Papers.arxiv_2402_15603.theorem3_guarantees_byAttr`,
  `Papers.arxiv_2402_15603.theorem3_guarantees_joint`,
  `Papers.arxiv_2402_15603.theorem3_guarantees_joint_prop`,
  `Papers.arxiv_2402_15603.theorem3_guarantees_of_hammingDistOne`,
  `Papers.arxiv_2402_15603.theorem3_guarantees_byAttr_of_hammingDistOne`: combined Theorem 3.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section III-B, Theorem 3 (`\label{alg2WHP}`, lines 442–472) and Appendix A (lines 1027–1181).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

section Theorem3

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_restrictGroup_of_joint {Θ : Type*} [MeasurableSpace Θ]
    {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2)) (θ : Θ) (a : Bool) :
    Measurable (restrictGroup (eval θ) a) := by
  have hEq : restrictGroup (eval θ) a = fun x : X ↦ eval θ (x, a) :=
    funext fun x ↦ restrictGroup_apply (eval θ) a x
  rw [hEq]
  exact heval.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

/-! ### Fixed-dataset, fixed-classifier high-probability bounds -/

/-- Fixed-dataset, fixed-classifier high-probability fairness guarantee over Laplace noise:
for all $\eta_0, \eta_1 \in (0, 1]$,
$$\Delta_{SP}(h^*_{\varepsilon', \delta', \mathrm{Fair}}) \le_{\eta_0 + \eta_1}
  |\bar{\alpha} - \alpha| + |\bar{\beta} - \beta| +
  \frac{\log(1 / \eta_0)}{n_0 \varepsilon_0} + \frac{\log(1 / \eta_1)}{n_1 \varepsilon_1}.$$ -/
theorem probLe_randStatParityGap_privateFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ η₀ η₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hη₀0 : 0 < η₀) (hη₀1 : η₀ ≤ 1) (hη₁0 : 0 < η₁) (hη₁1 : η₁ ≤ 1) :
    ProbLe (laplacePairMeasure n₀ n₁ ε₀ ε₁) (η₀ + η₁)
      (fun l : ℝ × ℝ ↦
        randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l))
      (fun _ ↦
        |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
          |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
          laplaceNoiseQuantile n₀ n₁ ε₀ ε₁ η₀ η₁) := by
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have hNoise :=
    probLe_abs_add_abs_laplacePairMeasure (n₀ := n₀) (n₁ := n₁) hε₀ hε₁ hη₀0 hη₀1 hη₁0 hη₁1
  let e := |empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
    |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁|
  have hShift :
      ProbLe (laplacePairMeasure n₀ n₁ ε₀ ε₁) (η₀ + η₁)
        (fun l : ℝ × ℝ ↦ e + (|l.1| + |l.2|))
        (fun _ ↦ e + laplaceNoiseQuantile n₀ n₁ ε₀ ε₁ η₀ η₁) := by
    rw [probLe_iff] at hNoise ⊢
    refine (measureReal_mono fun l hl ↦ ?_).trans hNoise
    rw [Set.mem_ofPred_eq] at hl ⊢
    linarith
  exact hShift.mono
    (fun l ↦ by
      have h := randStatParityGap_privateFairClassifier_le_abs_err_add_noise μ₀ μ₁ D₀ D₁ h₀ h₁
        hh₀ hh₁ l
      dsimp [e]
      linarith)
    (fun _ ↦ le_rfl) le_rfl

/-- Fixed-dataset, fixed-classifier high-probability utility guarantee over Laplace noise:
for all $\eta_0, \eta_1 \in (0, 1]$,
$$\mathbb{P}_{\mu^X_0}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_0(X) \neq h_0^*(X)) +
  \mathbb{P}_{\mu^X_1}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_1(X) \neq h_1^*(X))
  \le_{\eta_0 + \eta_1} \mathrm{err}^*(h_0^*, h_1^*) +
  \frac{5}{2}\Bigl(|\bar{\alpha} - \alpha| + |\bar{\beta} - \beta| +
    \frac{\log(1 / \eta_0)}{n_0 \varepsilon_0} +
    \frac{\log(1 / \eta_1)}{n_1 \varepsilon_1}\Bigr).$$ -/
theorem probLe_randTotalDisagreeProb_privateFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ η₀ η₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hη₀0 : 0 < η₀) (hη₀1 : η₀ ≤ 1) (hη₁0 : 0 < η₁) (hη₁1 : η₁ ≤ 1) :
    ProbLe (laplacePairMeasure n₀ n₁ ε₀ ε₁) (η₀ + η₁)
      (fun l : ℝ × ℝ ↦
        randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁)
      (fun l : ℝ × ℝ ↦
        alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l +
          (5 / 2 : ℝ) *
            (|empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
              |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
              laplaceNoiseQuantile n₀ n₁ ε₀ ε₁ η₀ η₁)) := by
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have hNoise :=
    probLe_abs_add_abs_laplacePairMeasure (n₀ := n₀) (n₁ := n₁) hε₀ hε₁ hη₀0 hη₀1 hη₁0 hη₁1
  rw [probLe_iff] at hNoise ⊢
  refine (measureReal_mono fun l hl ↦ ?_).trans hNoise
  rw [Set.mem_ofPred_eq] at hl ⊢
  have h := randTotalDisagreeProb_sub_alg2ErrStar_le_noise μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁ l
  linarith

/-- Equivalent difference form of the fixed-dataset high-probability utility guarantee. -/
theorem probLe_randTotalDisagreeProb_sub_alg2ErrStar (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ η₀ η₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hη₀0 : 0 < η₀) (hη₀1 : η₀ ≤ 1) (hη₁0 : 0 < η₁) (hη₁1 : η₁ ≤ 1) :
    ProbLe (laplacePairMeasure n₀ n₁ ε₀ ε₁) (η₀ + η₁)
      (fun l : ℝ × ℝ ↦
        randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁ -
          alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l)
      (fun _ ↦
        (5 / 2 : ℝ) *
          (|empiricalPosRate D₀ h₀ - subPosProb μ₀ h₀| +
            |empiricalPosRate D₁ h₁ - subPosProb μ₁ h₁| +
            laplaceNoiseQuantile n₀ n₁ ε₀ ε₁ η₀ η₁)) := by
  have h := probLe_randTotalDisagreeProb_privateFairClassifier μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁
    hε₀ hε₁ hη₀0 hη₀1 hη₁0 hη₁1
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  rw [probLe_iff] at h ⊢
  refine (measureReal_mono fun l hl ↦ ?_).trans h
  rw [Set.mem_ofPred_eq] at hl ⊢
  linarith

/-- Exact empirical-rate specialization ($\bar{\alpha} = \alpha$, $\bar{\beta} = \beta$) of the
fixed-dataset high-probability fairness guarantee. -/
theorem probLe_randStatParityGap_privateFairClassifier_of_eq (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (hα : empiricalPosRate D₀ h₀ = subPosProb μ₀ h₀)
    (hβ : empiricalPosRate D₁ h₁ = subPosProb μ₁ h₁)
    {ε₀ ε₁ η₀ η₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hη₀0 : 0 < η₀) (hη₀1 : η₀ ≤ 1) (hη₁0 : 0 < η₁) (hη₁1 : η₁ ≤ 1) :
    ProbLe (laplacePairMeasure n₀ n₁ ε₀ ε₁) (η₀ + η₁)
      (fun l : ℝ × ℝ ↦
        randStatParityGap μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l))
      (fun _ ↦ laplaceNoiseQuantile n₀ n₁ ε₀ ε₁ η₀ η₁) := by
  have h := probLe_randStatParityGap_privateFairClassifier μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁
    hε₀ hε₁ hη₀0 hη₀1 hη₁0 hη₁1
  simpa [hα, hβ] using h

/-- Exact empirical-rate specialization ($\bar{\alpha} = \alpha$, $\bar{\beta} = \beta$) of the
fixed-dataset high-probability utility guarantee. -/
theorem probLe_randTotalDisagreeProb_privateFairClassifier_of_eq (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (D₀ : Fin n₀ → X) (D₁ : Fin n₁ → X)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (hα : empiricalPosRate D₀ h₀ = subPosProb μ₀ h₀)
    (hβ : empiricalPosRate D₁ h₁ = subPosProb μ₁ h₁)
    {ε₀ ε₁ η₀ η₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hη₀0 : 0 < η₀) (hη₀1 : η₀ ≤ 1) (hη₁0 : 0 < η₁) (hη₁1 : η₁ ≤ 1) :
    ProbLe (laplacePairMeasure n₀ n₁ ε₀ ε₁) (η₀ + η₁)
      (fun l : ℝ × ℝ ↦
        randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier D₀ D₁ h₀ h₁ l) h₀ h₁)
      (fun l : ℝ × ℝ ↦
        alg2ErrStar μ₀ μ₁ D₀ D₁ h₀ h₁ l +
          (5 / 2 : ℝ) * laplaceNoiseQuantile n₀ n₁ ε₀ ε₁ η₀ η₁) := by
  have h := probLe_randTotalDisagreeProb_privateFairClassifier μ₀ μ₁ D₀ D₁ h₀ h₁ hh₀ hh₁
    hε₀ hε₁ hη₀0 hη₀1 hη₁0 hη₁1
  simpa [hα, hβ] using h

/-! ### Fixed-classifier sample-and-noise high-probability bounds -/

/-- **Theorem 3, Part 2 (Fixed-classifier sample-and-noise fairness guarantee)**: under
$(D_0, D_1) \sim \mu_0^{\otimes n_0} \otimes \mu_1^{\otimes n_1}$ and independent Laplace noises
$(L_0, L_1) \sim \mathrm{Lap}\bigl(\frac{1}{n_0 \varepsilon_0}\bigr) \otimes
\mathrm{Lap}\bigl(\frac{1}{n_1 \varepsilon_1}\bigr)$, for every $\eta \in (0, 1]$,
$$\Delta_{SP}(h^*_{\varepsilon', \delta', \mathrm{Fair}}) \le_\eta
  \frac{\log(4 / \eta)}{n_0 \varepsilon_0} + \frac{\log(4 / \eta)}{n_1 \varepsilon_1} +
  \sqrt{\log(8 / \eta) \frac{1}{2 n_0}} + \sqrt{\log(8 / \eta) \frac{1}{2 n_1}}.$$ -/
theorem probLe_randStatParityGap_privateFairClassifier_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ η : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ProbLe ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) η
      (fun q ↦ randStatParityGap μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2))
      (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) := by
  have _ : IsProbabilityMeasure (sampleMeasure μ₀ μ₁ n₀ n₁) :=
    isProbabilityMeasure_sampleMeasure μ₀ μ₁ n₀ n₁
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  exact (probLe_sample_and_laplace_error_sum μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁ hη0 hη1).mono
    (fun q ↦ randStatParityGap_privateFairClassifier_le_abs_err_add_noise μ₀ μ₁
      q.1.1 q.1.2 h₀ h₁ hh₀ hh₁ q.2)
    (fun _ ↦ le_rfl) le_rfl

/-- **Theorem 3, Part 3 (Fixed-classifier sample-and-noise utility guarantee)**: under
`sampleMeasure μ₀ μ₁ n₀ n₁` and `laplacePairMeasure n₀ n₁ ε₀ ε₁`, for every $\eta \in (0, 1]$,
$$\mathbb{P}_{\mu^X_0}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_0(X) \neq h_0^*(X)) +
  \mathbb{P}_{\mu^X_1}({h^*_{\varepsilon', \delta', \mathrm{Fair}}}_1(X) \neq h_1^*(X))
  \le_\eta \mathrm{err}^*(h_0^*, h_1^*) + \frac{5}{2} \cdot \mathrm{v2FairnessQuantile}.$$ -/
theorem probLe_randTotalDisagreeProb_privateFairClassifier_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ η : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ProbLe ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) η
      (fun q ↦ randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁)
      (fun q ↦ alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2 +
        (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) := by
  have _ : IsProbabilityMeasure (sampleMeasure μ₀ μ₁ n₀ n₁) :=
    isProbabilityMeasure_sampleMeasure μ₀ μ₁ n₀ n₁
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have hSum := probLe_sample_and_laplace_error_sum (n₀ := n₀) (n₁ := n₁) μ₀ μ₁ h₀ h₁ hh₀ hh₁
    hε₀ hε₁ hη0 hη1
  rw [probLe_iff] at hSum ⊢
  refine (measureReal_mono fun q hq ↦ ?_).trans hSum
  rw [Set.mem_ofPred_eq] at hq ⊢
  have h := randTotalDisagreeProb_sub_alg2ErrStar_le_noise μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ hh₀ hh₁ q.2
  linarith

/-- Equivalent difference form of the fixed-classifier sample-and-noise utility guarantee. -/
theorem probLe_randTotalDisagreeProb_sub_alg2ErrStar_sample (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {ε₀ ε₁ η : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ProbLe ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁)) η
      (fun q ↦ randTotalDisagreeProb μ₀ μ₁ (privateFairClassifier q.1.1 q.1.2 h₀ h₁ q.2) h₀ h₁ -
        alg2ErrStar μ₀ μ₁ q.1.1 q.1.2 h₀ h₁ q.2)
      (fun _ ↦ (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) := by
  have _ : IsProbabilityMeasure (sampleMeasure μ₀ μ₁ n₀ n₁) :=
    isProbabilityMeasure_sampleMeasure μ₀ μ₁ n₀ n₁
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  have h := probLe_randTotalDisagreeProb_privateFairClassifier_sample (n₀ := n₀) (n₁ := n₁)
    μ₀ μ₁ h₀ h₁ hh₀ hh₁ hε₀ hε₁ hη0 hη1
  rw [probLe_iff] at h ⊢
  refine (measureReal_mono fun q hq ↦ ?_).trans h
  rw [Set.mem_ofPred_eq] at hq ⊢
  linarith

/-! ### Joint parameter-sample-noise bounds and unified Theorem 3 -/

/-- **Theorem 3, Part 2 (Joint parameter-sample-noise form)**: lifting the high-probability
statistical parity bound to `P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁
ε₀ ε₁))` over both the base classifier parameter $\theta \sim P$, the independent post-processing
samples $(D_0, D_1)$, and the Laplace noises $(L_0, L_1)$. -/
theorem probLe_randStatParityGap_privateFairClassifier_jointSample {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (P : Measure Θ) [IsProbabilityMeasure P]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ η : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
      (fun q ↦ randStatParityGap μ₀ μ₁
        (privateFairClassifier q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
      (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) := by
  have _ : IsProbabilityMeasure (sampleMeasure μ₀ μ₁ n₀ n₁) :=
    isProbabilityMeasure_sampleMeasure μ₀ μ₁ n₀ n₁
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  refine probLe_prod_of_forall P
    ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))
    (measurable_randStatParityGap_privateFairClassifier_jointSample μ₀ μ₁ heval)
    measurable_const fun θ ↦ ?_
  exact probLe_randStatParityGap_privateFairClassifier_sample (n₀ := n₀) (n₁ := n₁) μ₀ μ₁
    (restrictGroup (eval θ) false) (restrictGroup (eval θ) true)
    (measurable_restrictGroup_of_joint heval θ false)
    (measurable_restrictGroup_of_joint heval θ true) hε₀ hε₁ hη0 hη1

/-- **Theorem 3, Part 3 (Joint parameter-sample-noise form)**: lifting the high-probability
utility gap bound to `P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀
ε₁))`. -/
theorem probLe_randTotalDisagreeProb_privateFairClassifier_jointSample {Θ : Type*}
    [MeasurableSpace Θ] (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (P : Measure Θ) [IsProbabilityMeasure P]
    {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {eval : Θ → X × Bool → Bool}
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε₀ ε₁ η : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
      (fun q ↦ randTotalDisagreeProb μ₀ μ₁
        (privateFairClassifier q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
        (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
      (fun q ↦ alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
        (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) := by
  have _ : IsProbabilityMeasure (sampleMeasure μ₀ μ₁ n₀ n₁) :=
    isProbabilityMeasure_sampleMeasure μ₀ μ₁ n₀ n₁
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₀ ε₁) :=
    isProbabilityMeasure_laplacePairMeasure hε₀ hε₁
  refine probLe_prod_of_forall P
    ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))
    (measurable_randTotalDisagreeProb_privateFairClassifier_jointSample μ₀ μ₁ heval)
    ((measurable_alg2ErrStar_jointSample μ₀ μ₁ heval).add measurable_const) fun θ ↦ ?_
  exact probLe_randTotalDisagreeProb_privateFairClassifier_sample (n₀ := n₀) (n₁ := n₁) μ₀ μ₁
    (restrictGroup (eval θ) false) (restrictGroup (eval θ) true)
    (measurable_restrictGroup_of_joint heval θ false)
    (measurable_restrictGroup_of_joint heval θ true) hε₀ hε₁ hη0 hη1

/-- **Combined Theorem 3 (Privacy, high-probability fairness, and high-probability utility
guarantees of Algorithm 2)**:
1. `algorithm2ClassifierMeasure` satisfies $(\varepsilon + \varepsilon_0 + \varepsilon_1,
   \delta)$-differential privacy from a single all-feature $(\varepsilon, \delta)$-DP classifier
   mechanism $M$.
2. For every $\eta \in (0, 1]$, under the joint randomness
   `P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))`, the statistical
   parity gap satisfies $\Delta_{SP} \le_\eta \mathrm{v2FairnessQuantile}(n_0, n_1, \varepsilon_0,
   \varepsilon_1, \eta)$.
3. Under the same joint law, the total disagreement satisfies
   $\mathrm{randTotalDisagreeProb} \le_\eta \mathrm{err}^* + \frac{5}{2} \cdot
   \mathrm{v2FairnessQuantile}(n_0, n_1, \varepsilon_0, \varepsilon_1, \eta)$. -/
theorem theorem3_guarantees {Z Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (P : Measure Θ) [IsProbabilityMeasure P]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε ε₀ ε₁ δ η : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    InformationTheory.IsDifferentiallyPrivate
        (algorithm2ClassifierMeasure M feat ι₀ ι₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) ε₀ ε₁)
        (ε + ε₀ + ε₁) δ ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) :=
  ⟨isDifferentiallyPrivate_algorithm2 feat ι₀ ι₁ eval _ hM hε₀ hε₁,
    probLe_randStatParityGap_privateFairClassifier_jointSample μ₀ μ₁ P heval hε₀ hε₁ hη0 hη1,
    probLe_randTotalDisagreeProb_privateFairClassifier_jointSample μ₀ μ₁ P heval hε₀ hε₁ hη0 hη1⟩

/-- **Combined Theorem 3 in proportional-split form** when $n_0 = n_{\mathrm{post}} \theta$ and
$n_1 = n_{\mathrm{post}} (1 - \theta)$, displaying the exact four-term bound
$\frac{\log(4 / \eta)}{n_{\mathrm{post}} \theta \varepsilon_0} +
\frac{\log(4 / \eta)}{n_{\mathrm{post}} (1 - \theta) \varepsilon_1} +
\sqrt{\log(8 / \eta) \frac{1}{2 n_{\mathrm{post}} \theta}} +
\sqrt{\log(8 / \eta) \frac{1}{2 n_{\mathrm{post}} (1 - \theta)}}$. -/
theorem theorem3_guarantees_prop {Z Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (n_post : ℕ) (θ : ℝ)
    (hn₀ : (n₀ : ℝ) = (n_post : ℝ) * θ) (hn₁ : (n₁ : ℝ) = (n_post : ℝ) * (1 - θ))
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (P : Measure Θ) [IsProbabilityMeasure P]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε ε₀ ε₁ δ η : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    InformationTheory.IsDifferentiallyPrivate
        (algorithm2ClassifierMeasure M feat ι₀ ι₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) ε₀ ε₁)
        (ε + ε₀ + ε₁) δ ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦
          Real.log (4 / η) / ((n_post : ℝ) * θ * ε₀) +
            Real.log (4 / η) / ((n_post : ℝ) * (1 - θ) * ε₁) +
            Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * θ))) +
            Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * (1 - θ))))) ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) *
            (Real.log (4 / η) / ((n_post : ℝ) * θ * ε₀) +
              Real.log (4 / η) / ((n_post : ℝ) * (1 - θ) * ε₁) +
              Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * θ))) +
              Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * (1 - θ)))))) := by
  have h := theorem3_guarantees μ₀ μ₁ P feat ι₀ ι₁ eval heval hM hε₀ hε₁ hη0 hη1
  rwa [v2FairnessQuantile_eq_prop hn₀ hn₁] at h

/-- **Combined Theorem 3 using the attribute-filtered Algorithm 2 Line 1 mechanism**
(`algorithm2ByAttrClassifierMeasure`) with publicly known subgroup sizes $(n_0, n_1)$. -/
theorem theorem3_guarantees_byAttr {Z Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n : ℕ} {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (P : Measure Θ) [IsProbabilityMeasure P]
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε ε₀ ε₁ δ η : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    InformationTheory.IsDifferentiallyPrivate
        (algorithm2ByAttrClassifierMeasure M feat attr n₀ n₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) ε₀ ε₁)
        (ε + ε₀ + ε₁) δ ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) :=
  ⟨isDifferentiallyPrivate_algorithm2ByAttr feat attr n₀ n₁ eval _ hM hε₀ hε₁,
    probLe_randStatParityGap_privateFairClassifier_jointSample μ₀ μ₁ P heval hε₀ hε₁ hη0 hη1,
    probLe_randTotalDisagreeProb_privateFairClassifier_jointSample μ₀ μ₁ P heval hε₀ hε₁ hη0 hη1⟩

/-- **Combined Theorem 3 specialized to conditional feature marginals** $\mu^X_0 =
\mathrm{condFeatureMarginal}\,\mu\,\mathrm{false}$ and $\mu^X_1 =
\mathrm{condFeatureMarginal}\,\mu\,\mathrm{true}$ of a joint probability distribution $\mu$
over $(X, A, Y)$. -/
theorem theorem3_guarantees_joint {Z Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure (X × Bool × Bool)) [IsProbabilityMeasure μ]
    (hA₀ : μ (subgroupEvent (X := X) false) ≠ 0)
    (hA₁ : μ (subgroupEvent (X := X) true) ≠ 0)
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (P : Measure Θ) [IsProbabilityMeasure P]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε ε₀ ε₁ δ η : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    InformationTheory.IsDifferentiallyPrivate
        (algorithm2ClassifierMeasure M feat ι₀ ι₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) ε₀ ε₁)
        (ε + ε₀ + ε₁) δ ∧
      ProbLe (P.prod ((sampleMeasure (condFeatureMarginal μ false)
        (condFeatureMarginal μ true) n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) ∧
      ProbLe (P.prod ((sampleMeasure (condFeatureMarginal μ false)
        (condFeatureMarginal μ true) n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar (condFeatureMarginal μ false) (condFeatureMarginal μ true)
            q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) := by
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₀
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₁
  exact theorem3_guarantees (condFeatureMarginal μ false) (condFeatureMarginal μ true)
    P feat ι₀ ι₁ eval heval hM hε₀ hε₁ hη0 hη1

/-- **Combined Theorem 3 specialized to conditional feature marginals in proportional-split
form** when $n_0 = n_{\mathrm{post}} \theta$ and $n_1 = n_{\mathrm{post}} (1 - \theta)$. -/
theorem theorem3_guarantees_joint_prop {Z Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure (X × Bool × Bool)) [IsProbabilityMeasure μ]
    (hA₀ : μ (subgroupEvent (X := X) false) ≠ 0)
    (hA₁ : μ (subgroupEvent (X := X) true) ≠ 0)
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁] (n_post : ℕ) (θ : ℝ)
    (hn₀ : (n₀ : ℝ) = (n_post : ℝ) * θ) (hn₁ : (n₁ : ℝ) = (n_post : ℝ) * (1 - θ))
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (P : Measure Θ) [IsProbabilityMeasure P]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε ε₀ ε₁ δ η : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    InformationTheory.IsDifferentiallyPrivate
        (algorithm2ClassifierMeasure M feat ι₀ ι₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) ε₀ ε₁)
        (ε + ε₀ + ε₁) δ ∧
      ProbLe (P.prod ((sampleMeasure (condFeatureMarginal μ false)
        (condFeatureMarginal μ true) n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦
          Real.log (4 / η) / ((n_post : ℝ) * θ * ε₀) +
            Real.log (4 / η) / ((n_post : ℝ) * (1 - θ) * ε₁) +
            Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * θ))) +
            Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * (1 - θ))))) ∧
      ProbLe (P.prod ((sampleMeasure (condFeatureMarginal μ false)
        (condFeatureMarginal μ true) n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar (condFeatureMarginal μ false) (condFeatureMarginal μ true)
            q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) *
            (Real.log (4 / η) / ((n_post : ℝ) * θ * ε₀) +
              Real.log (4 / η) / ((n_post : ℝ) * (1 - θ) * ε₁) +
              Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * θ))) +
              Real.sqrt (Real.log (8 / η) * (1 / (2 * (n_post : ℝ) * (1 - θ)))))) := by
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₀
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₁
  exact theorem3_guarantees_prop (condFeatureMarginal μ false) (condFeatureMarginal μ true)
    n_post θ hn₀ hn₁ P feat ι₀ ι₁ eval heval hM hε₀ hε₁ hη0 hη1

/-- **Combined Theorem 3 under exact-one-record (`HammingDistOne`) privacy hypotheses**
(Definition 1). -/
theorem theorem3_guarantees_of_hammingDistOne {Z Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (P : Measure Θ) [IsProbabilityMeasure P]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε ε₀ ε₁ δ η : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : ∀ D D' : Fin n → Z, InformationTheory.HammingDistOne D D' →
      InformationTheory.IsApproxIndistinguishable ε δ (M D) (M D'))
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    InformationTheory.IsDifferentiallyPrivate
        (algorithm2ClassifierMeasure M feat ι₀ ι₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) ε₀ ε₁)
        (ε + ε₀ + ε₁) δ ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) :=
  theorem3_guarantees μ₀ μ₁ P feat ι₀ ι₁ eval heval
    (isDifferentiallyPrivate_of_hammingDistOne hε hδ hM) hε₀ hε₁ hη0 hη1

/-- **Combined Theorem 3 (attribute-filtered formulation) under exact-one-record
(`HammingDistOne`) privacy hypotheses** (Definition 1). -/
theorem theorem3_guarantees_byAttr_of_hammingDistOne {Z Θ : Type*} [MeasurableSpace Θ]
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {n : ℕ} {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (P : Measure Θ) [IsProbabilityMeasure P]
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : Measurable (fun p : Θ × (X × Bool) ↦ eval p.1 p.2))
    {ε ε₀ ε₁ δ η : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : ∀ D D' : Fin n → Z, InformationTheory.HammingDistOne D D' →
      InformationTheory.IsApproxIndistinguishable ε δ (M D) (M D'))
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    InformationTheory.IsDifferentiallyPrivate
        (algorithm2ByAttrClassifierMeasure M feat attr n₀ n₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) ε₀ ε₁)
        (ε + ε₀ + ε₁) δ ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randStatParityGap μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦ v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) ∧
      ProbLe (P.prod ((sampleMeasure μ₀ μ₁ n₀ n₁).prod (laplacePairMeasure n₀ n₁ ε₀ ε₁))) η
        (fun q ↦ randTotalDisagreeProb μ₀ μ₁
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar μ₀ μ₁ q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) * v2FairnessQuantile n₀ n₁ ε₀ ε₁ η) :=
  theorem3_guarantees_byAttr μ₀ μ₁ P feat attr n₀ n₁ eval heval
    (isDifferentiallyPrivate_of_hammingDistOne hε hδ hM) hε₀ hε₁ hη0 hη1

end Theorem3

end Papers.arxiv_2402_15603
