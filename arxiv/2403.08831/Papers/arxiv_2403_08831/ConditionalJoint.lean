module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_08831.ConditionalERM
public import Papers.arxiv_2403_08831.MajorityDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Conditional Joint Mistake Bounds and Error-Region Concentration

High-probability bounds on the conditional joint mistake rate of two independent Empirical Risk
Minimizers and concentration estimates on the $\delta$-scaled pointwise-error partition
$(R_i)_{i \in \mathbb{N}}$, proved under standard Lean axioms:

1. **Conditional Simon factorization and iterated-logarithm joint mistake bound**: conditioning on
   the mistake locus $B_1(S_1) = \{x \mid \widehat{f}_{S_1}(x) \ne f^\star(x)\}$ inside a
   measurable region $R \subseteq \mathcal{X}$ with $P(R) \ne 0$, factoring conditional joint
   error as $\mathrm{err}_{P_R}(\widehat{f}_{S_1})\,
   \mathrm{err}_{P_{R \cap B_1(S_1)}}(\widehat{f}_{S_2})$ on $P(R \cap B_1(S_1)) \ne 0$, and
   applying conditional uniform convergence twice via Tonelli's theorem over
   $(S_1, S_2) \sim P^n \times P^n$.
2. **Probability mass upper bounds for $\delta$-scaled pointwise-error regions**: combining Fubini
   expectation swapping on $P_{R_i}$ with the expected conditional ERM error bound and
   antitonicity of $x \mapsto \mathrm{truncLog}(e x) / x$ to bound $P(R_i)$ for every
   $i \in \mathbb{N}$, along with the $i = 1$ specialization.
3. **Simultaneous Markov and union bound on tail regions $(R_i)_{i \ge 2}$**: bounding expected
   conditional joint error on $P_{R_i}$ by $4 \cdot 2^{-2 i} \delta^2 /
   \mathrm{truncLog}(1 / \delta)^2$, applying Markov's inequality, and summing the geometric
   failure probabilities $\frac{4}{5} 2^{-0.9 i} \delta$ over $i \ge 2$.

## Main declarations

- `Papers.arxiv_2403_08831.truncLog_le_self`,
  `Papers.arxiv_2403_08831.truncLog_truncLog_le_truncLog`
- `Papers.arxiv_2403_08831.conditional_joint_mistake_high_prob`,
  `Papers.arxiv_2403_08831.conditional_joint_mistake_gt_le`,
  `Papers.arxiv_2403_08831.conditional_joint_mistake_high_prob_of_hasVCDimFun`
- `Papers.arxiv_2403_08831.helpermarkov_region_mass_le`,
  `Papers.arxiv_2403_08831.helpermarkov_region_mass_le_of_hasVCDimFun`,
  `Papers.arxiv_2403_08831.helpermarkov_region_one_mass_le`
- `Papers.arxiv_2403_08831.helpermarkov_simultaneous_jointPacError_le`,
  `Papers.arxiv_2403_08831.exists_helpermarkov`,
  `Papers.arxiv_2403_08831.exists_helpermarkov_of_hasVCDimFun`

## Source correspondence

- `\label{condsimon}` (`highprobbound5.tex:38-46, 126-206`):
  `conditional_joint_mistake_high_prob`, `conditional_joint_mistake_gt_le`,
  `conditional_joint_mistake_high_prob_of_hasVCDimFun`.
- `\label{helpermarkov}` and `\label{item:1}` (`highprobbound5.tex:76-81, 91`,
  `appendixA3.tex:67-100`): `helpermarkov_region_mass_le`,
  `helpermarkov_region_mass_le_of_hasVCDimFun`, `helpermarkov_region_one_mass_le`.
- `\label{helpermarkov}` and `\label{item:2}` (`highprobbound5.tex:82-87`,
  `appendixA3.tex:102-117`): `helpermarkov_simultaneous_jointPacError_le`,
  `exists_helpermarkov`, `exists_helpermarkov_of_hasVCDimFun`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Truncated Logarithm Self-Domination Helpers -/

section TruncLogHelpers

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have hlt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  rw [Real.exp_neg] at hlt
  nlinarith [Real.exp_pos (1 / 2 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']

private lemma self_le_two_rpow_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ x := by
  have hhalf : 1 + x / 4 ≤ Real.exp (x * Real.log 2 / 2) := by
    linarith [log_two_gt_half, mul_le_mul_of_nonneg_left log_two_gt_half.le hx,
      Real.add_one_le_exp (x * Real.log 2 / 2)]
  have hsq : x ≤ (1 + x / 4) ^ 2 := by linarith [sq_nonneg (x / 4 - 1)]
  have hexp_sq : (Real.exp (x * Real.log 2 / 2)) ^ 2 = (2 : ℝ) ^ x := by
    rw [sq, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  exact hsq.trans ((pow_le_pow_left₀ (by positivity) hhalf 2).trans_eq hexp_sq)

/-- For $x \ge 2$, the truncated base-$2$ logarithm satisfies $\mathrm{truncLog}(x) \le x$. -/
theorem truncLog_le_self {x : ℝ} (hx : 2 ≤ x) : truncLog x ≤ x := by
  rw [truncLog_def]
  exact max_le hx ((Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mpr
    (self_le_two_rpow_of_nonneg (by linarith)))

/-- Iterated truncated logarithm domination: $\mathrm{truncLog}(\mathrm{truncLog}(x)) \le
\mathrm{truncLog}(x)$ for every $x \in \mathbb{R}$. -/
theorem truncLog_truncLog_le_truncLog (x : ℝ) : truncLog (truncLog x) ≤ truncLog x :=
  truncLog_le_self (two_le_truncLog x)

private lemma measurable_truncLog : Measurable truncLog := by
  have hfun : truncLog = fun x : ℝ ↦ max 2 (Real.log x / Real.log 2) := by
    ext x; rw [truncLog_def, Real.logb]
  rw [hfun]
  exact measurable_const.max (Real.measurable_log.div_const _)

end TruncLogHelpers

/-! ### 2. Conditional Joint Mistake Bound for Two Independent ERMs -/

section ConditionalSimon

variable {X : Type*} [MeasurableSpace X]

private def sampleMistakeSet (f_hat : Learner X) (f_star : X → Bool) {n : ℕ}
    (S₁ : Fin n → X) : Set X :=
  {x : X | learnedFun f_hat f_star S₁ x ≠ f_star x}

private def posRegionMistakeEvent (P : Measure X) (R : Set X) (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) : Set (Fin n → X) :=
  {S₁ : Fin n → X | P.real (R ∩ sampleMistakeSet f_hat f_star S₁) ≠ 0}

private lemma measurableSet_posRegionMistakeEvent {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (herm : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R) (hPR : P.real R ≠ 0) (n : ℕ) :
    MeasurableSet (posRegionMistakeEvent P R f_hat f_star n) := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  have heq : posRegionMistakeEvent P R f_hat f_star n =
      (fun S₁ : Fin n → X ↦
        P.real R * pacError (cond P R) f_star (learnedFun f_hat f_star S₁)) ⁻¹'
          ({0} : Set ℝ)ᶜ := by
    ext S₁; simp [posRegionMistakeEvent, sampleMistakeSet, mul_pacError_cond P hR]
  rw [heq]
  exact (measurable_const.mul (herm.measurable_pacError (cond P R) hf n))
    (measurableSet_singleton (0 : ℝ)).compl

private def firstSampleGoodEvent (P : Measure X) (R : Set X) (f_hat : Learner X)
    (f_star : X → Bool) (d n : ℕ) (δ : ℝ) : Set (Fin n → X) :=
  {S₁ : Fin n → X |
    pacError (cond P R) f_star (learnedFun f_hat f_star S₁) ≤
      8 * max ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n))
        (truncLog (8 / δ) / (P.real R * n))}

private def secondSampleGoodEvent (P : Measure X) (R : Set X) (f_hat : Learner X)
    (f_star : X → Bool) (d n : ℕ) (δ : ℝ) : Set ((Fin n → X) × (Fin n → X)) :=
  {S : (Fin n → X) × (Fin n → X) |
    pacError (cond P (R ∩ sampleMistakeSet f_hat f_star S.1))
        f_star (learnedFun f_hat f_star S.2) ≤
      8 * max
        ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n *
          pacError (cond P R) f_star (learnedFun f_hat f_star S.1) / d) /
            (P.real R * n * pacError (cond P R) f_star (learnedFun f_hat f_star S.1)))
        (truncLog (8 / δ) /
          (P.real R * n * pacError (cond P R) f_star (learnedFun f_hat f_star S.1)))}

private lemma measurableSet_secondSampleGoodEvent {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (herm : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R) (hPR : P.real R ≠ 0)
    (d n : ℕ) (δ : ℝ) :
    MeasurableSet (secondSampleGoodEvent P R f_hat f_star d n δ) := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let err₁ : (Fin n → X) × (Fin n → X) → ℝ :=
    fun S ↦ pacError (cond P R) f_star (learnedFun f_hat f_star S.1)
  have herr₁_meas : Measurable err₁ :=
    (herm.measurable_pacError (cond P R) hf n).comp measurable_fst
  have hlhs_eq :
      (fun S : (Fin n → X) × (Fin n → X) ↦
        pacError (cond P (R ∩ sampleMistakeSet f_hat f_star S.1))
          f_star (learnedFun f_hat f_star S.2)) =
      fun S ↦ jointPacError (P.restrict R) f_star
        (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) / (P.real R * err₁ S) := by
    ext S
    have hB₁ : MeasurableSet (sampleMistakeSet f_hat f_star S.1) :=
      herm.measurableSet_mistake_point hf S.1
    have hB₁₂ : MeasurableSet {x : X | learnedFun f_hat f_star S.1 x ≠ f_star x ∧
        learnedFun f_hat f_star S.2 x ≠ f_star x} :=
      hB₁.inter (herm.measurableSet_mistake_point hf S.2)
    rw [pacError_cond P (hR.inter hB₁), mul_pacError_cond P hR, jointPacError_def,
      measureReal_restrict_apply hB₁₂]
    have hinter : {x : X | learnedFun f_hat f_star S.1 x ≠ f_star x ∧
        learnedFun f_hat f_star S.2 x ≠ f_star x} ∩ R =
        R ∩ sampleMistakeSet f_hat f_star S.1 ∩
          {x : X | learnedFun f_hat f_star S.2 x ≠ f_star x} := by
      ext x; simp [sampleMistakeSet, and_assoc, and_comm]
    rw [hinter]; rfl
  have hlhs_meas : Measurable (fun S : (Fin n → X) × (Fin n → X) ↦
      pacError (cond P (R ∩ sampleMistakeSet f_hat f_star S.1))
        f_star (learnedFun f_hat f_star S.2)) := by
    rw [hlhs_eq]
    exact (herm.measurable_jointPacError (P.restrict R) hf n n).div
      (measurable_const.mul herr₁_meas)
  let denom : (Fin n → X) × (Fin n → X) → ℝ := fun S ↦ P.real R * n * err₁ S
  have hdenom_meas : Measurable denom := measurable_const.mul herr₁_meas
  have harg : Measurable (fun S : (Fin n → X) × (Fin n → X) ↦
      Real.exp 1 * P.real R * n * err₁ S / d) :=
    (measurable_const.mul herr₁_meas).div_const _
  exact measurableSet_le hlhs_meas (measurable_const.mul
    (((measurable_const.mul (measurable_truncLog.comp harg)).div hdenom_meas).max
      (measurable_const.div hdenom_meas)))

private lemma jointPacError_cond_le_of_events {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (herm : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R) (hPR : P.real R ≠ 0)
    {d n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {S : (Fin n → X) × (Fin n → X)}
    (hE₁ : S.1 ∈ posRegionMistakeEvent P R f_hat f_star n)
    (hE₂ : S.1 ∈ firstSampleGoodEvent P R f_hat f_star d n δ)
    (hE₃ : S ∈ secondSampleGoodEvent P R f_hat f_star d n δ) :
    jointPacError (cond P R) f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
      8 * max
        ((d : ℝ) * truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d)) /
          (P.real R * n))
        (truncLog (8 / δ) / (P.real R * n)) := by
  have hPR_pos : 0 < P.real R := measureReal_nonneg.lt_of_ne' hPR
  have hL_pos : 0 < P.real R * n := mul_pos hPR_pos (Nat.cast_pos.mpr (by omega))
  rw [jointPacError_cond_eq_mul P hR (f₂ := learnedFun f_hat f_star S.2)
    (herm.measurableSet_mistake_point hf S.1) hE₁]
  let err₁ : ℝ := pacError (cond P R) f_star (learnedFun f_hat f_star S.1)
  let err₂ : ℝ := pacError (cond P (R ∩ sampleMistakeSet f_hat f_star S.1))
    f_star (learnedFun f_hat f_star S.2)
  have herr₁_pos : 0 < err₁ := by
    have hmul : P.real R * err₁ = P.real (R ∩ sampleMistakeSet f_hat f_star S.1) :=
      mul_pacError_cond P hR f_star (learnedFun f_hat f_star S.1)
    nlinarith [measureReal_nonneg.lt_of_ne' hE₁]
  have : IsProbabilityMeasure (cond P (R ∩ sampleMistakeSet f_hat f_star S.1)) :=
    isProbabilityMeasure_cond_of_real_ne_zero P hE₁
  rcases le_total (truncLog (8 / δ) / (P.real R * n))
      ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n)) with hmax₁ | hmax₂
  · have herr₁_le : err₁ ≤
        8 * ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n)) := by
      have h2 : err₁ ≤ _ := hE₂; rwa [max_eq_left hmax₁] at h2
    have hd_pos : (0 : ℝ) < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp at herr₁_le; linarith
      · exact Nat.cast_pos.mpr hd
    have harg_le : Real.exp 1 * P.real R * n * err₁ / d ≤
        8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d) := by
      calc Real.exp 1 * P.real R * n * err₁ / d
          = (Real.exp 1 * (P.real R * n) / d) * err₁ := by ring
        _ ≤ (Real.exp 1 * (P.real R * n) / d) *
              (8 * ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n / d) / (P.real R * n))) :=
            mul_le_mul_of_nonneg_left herr₁_le (by positivity)
        _ = 8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d) := by
            field_simp [hL_pos.ne', hd_pos.ne']
    have hlog_le := truncLog_mono_nonneg (by positivity) harg_le
    have hmul_E₃ := mul_le_mul_of_nonneg_left hE₃ herr₁_pos.le
    have hrhs_cancel :
        err₁ * (8 * max
          ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n * err₁ / d) / (P.real R * n * err₁))
          (truncLog (8 / δ) / (P.real R * n * err₁))) =
        8 * max
          ((d : ℝ) * truncLog (Real.exp 1 * P.real R * n * err₁ / d) / (P.real R * n))
          (truncLog (8 / δ) / (P.real R * n)) := by
      rw [← mul_assoc, mul_comm err₁ 8, mul_assoc, mul_max_of_nonneg _ _ herr₁_pos.le]
      congr 2 <;> field_simp [hL_pos.ne', herr₁_pos.ne']
    rw [hrhs_cancel] at hmul_E₃
    refine hmul_E₃.trans (mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by norm_num))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hd_pos.le) hL_pos.le
  · have herr₁_le : err₁ ≤ 8 * (truncLog (8 / δ) / (P.real R * n)) := by
      have h2 : err₁ ≤ _ := hE₂; rwa [max_eq_right hmax₂] at h2
    calc err₁ * err₂
        ≤ err₁ * 1 := mul_le_mul_of_nonneg_left (pacError_le_one _ _ _) herr₁_pos.le
      _ ≤ 8 * (truncLog (8 / δ) / (P.real R * n)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- **Conditional Joint Mistake Bound for Two Independent ERMs**: for any Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`, probability
measure $P$, target $f^\star \in \mathcal{F}$, measurable region $R \subseteq \mathcal{X}$ with
$P(R) \ne 0$, ERM algorithm $\widehat{f}$, sample size $n \ge 1$, and $\delta \in (0, 1/2]$, with
probability at least $1 - \delta$ over $(S_1, S_2) \sim P^n \times P^n$,
$$\Pr_{X \sim P_R}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge \widehat{f}_{S_2}(X) \ne f^\star(X)]
  \le 8 \max\!\left\{\frac{d\,\mathrm{truncLog}(8 e\,\mathrm{truncLog}(e P(R) n / d))}{P(R) n},\,
    \frac{\mathrm{truncLog}(8 / \delta)}{P(R) n}\right\}.$$ -/
theorem conditional_joint_mistake_high_prob {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        jointPacError (cond P R) f_star (learnedFun f_hat f_star S.1)
            (learnedFun f_hat f_star S.2) ≤
          8 * max
            ((d : ℝ) * truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d)) /
              (P.real R * n))
            (truncLog (8 / δ) / (P.real R * n))} := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let μ := iidSampleMeasure P n
  let ν := μ.prod μ
  let B : ℝ := 8 * max
    ((d : ℝ) * truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d)) /
      (P.real R * n))
    (truncLog (8 / δ) / (P.real R * n))
  have hPR_pos : 0 < P.real R := measureReal_nonneg.lt_of_ne' hPR
  have hB_nonneg : 0 ≤ B := mul_nonneg (by norm_num)
    ((div_nonneg (truncLog_pos _).le
      (mul_pos hPR_pos (Nat.cast_pos.mpr (by omega))).le).trans (le_max_right _ _))
  let E : Set ((Fin n → X) × (Fin n → X)) :=
    {S | jointPacError (cond P R) f_star
      (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B}
  let E₁ : Set (Fin n → X) := posRegionMistakeEvent P R f_hat f_star n
  have hE₁_meas : MeasurableSet E₁ := measurableSet_posRegionMistakeEvent herm P hf hR hPR n
  let E₂ : Set (Fin n → X) := firstSampleGoodEvent P R f_hat f_star d n δ
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_le (herm.measurable_pacError (cond P R) hf n) measurable_const
  let E₃ : Set ((Fin n → X) × (Fin n → X)) := secondSampleGoodEvent P R f_hat f_star d n δ
  have hE₃_meas : MeasurableSet E₃ := measurableSet_secondSampleGoodEvent herm P hf hR hPR d n δ
  have hcompl_sub : E₁ᶜ ×ˢ (Set.univ : Set (Fin n → X)) ⊆ E := by
    rintro S ⟨hS₁, -⟩
    have hsub_R : R ∩ {x : X | learnedFun f_hat f_star S.1 x ≠ f_star x ∧
        learnedFun f_hat f_star S.2 x ≠ f_star x} ⊆
        R ∩ sampleMistakeSet f_hat f_star S.1 := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
    have hnum_zero : P.real (R ∩ {x : X | learnedFun f_hat f_star S.1 x ≠ f_star x ∧
        learnedFun f_hat f_star S.2 x ≠ f_star x}) = 0 :=
      le_antisymm ((measureReal_mono hsub_R).trans_eq (not_not.mp hS₁)) measureReal_nonneg
    change jointPacError (cond P R) f_star
      (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B
    rw [jointPacError_cond P hR, hnum_zero, zero_div]; exact hB_nonneg
  have hν_split : ν.real E = ν.real ((E₁ ×ˢ Set.univ) ∩ E) + (1 - μ.real E₁) := by
    have hsplit_E : E = ((E₁ ×ˢ Set.univ) ∩ E) ∪ (E₁ᶜ ×ˢ Set.univ) := by
      ext S
      by_cases hS₁ : S.1 ∈ E₁
      · simp [hS₁]
      · simp [hS₁, hcompl_sub ⟨hS₁, trivial⟩]
    have hdisj_E : Disjoint ((E₁ ×ˢ Set.univ) ∩ E) (E₁ᶜ ×ˢ Set.univ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1.1
    have hprod_compl : ν.real (E₁ᶜ ×ˢ (Set.univ : Set (Fin n → X))) = 1 - μ.real E₁ := by
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      change μ.real E₁ᶜ * μ.real Set.univ = 1 - μ.real E₁
      rw [probReal_univ, mul_one, probReal_compl_eq_one_sub hE₁_meas]
    conv_lhs => rw [hsplit_E]
    rw [measureReal_union hdisj_E (hE₁_meas.compl.prod MeasurableSet.univ), hprod_compl]
  have h8 : (4 : ℝ) / (δ / 2) = 8 / δ := by field_simp [hδ0.ne']; norm_num
  have hE₂_prob : 1 - δ / 2 ≤ μ.real E₂ := by
    have huc := conditional_uniform_convergence hvc P hf hR hPR herm hn
      (δ := δ / 2) (by linarith) (by linarith)
    rwa [h8] at huc
  have hE₃_fiber : ∀ S₁ ∈ E₁, 1 - δ / 2 ≤ μ.real {S₂ : Fin n → X | (S₁, S₂) ∈ E₃} := by
    intro S₁ hS₁
    have hRB₁_meas : MeasurableSet (R ∩ sampleMistakeSet f_hat f_star S₁) :=
      hR.inter (herm.measurableSet_mistake_point hf S₁)
    have huc := conditional_uniform_convergence hvc P hf hRB₁_meas hS₁ herm hn
      (δ := δ / 2) (by linarith) (by linarith)
    have hRB₁_eq : P.real (R ∩ sampleMistakeSet f_hat f_star S₁) =
        P.real R * pacError (cond P R) f_star (learnedFun f_hat f_star S₁) :=
      (mul_pacError_cond P hR f_star (learnedFun f_hat f_star S₁)).symm
    have hmul_R : P.real (R ∩ sampleMistakeSet f_hat f_star S₁) * (n : ℝ) =
        P.real R * (n : ℝ) * pacError (cond P R) f_star (learnedFun f_hat f_star S₁) := by
      rw [hRB₁_eq]; ring
    have hmul_e : Real.exp 1 * P.real (R ∩ sampleMistakeSet f_hat f_star S₁) * (n : ℝ) =
        Real.exp 1 * P.real R * (n : ℝ) *
          pacError (cond P R) f_star (learnedFun f_hat f_star S₁) := by
      rw [hRB₁_eq]; ring
    rw [h8, hmul_R, hmul_e] at huc; exact huc
  let A : Set ((Fin n → X) × (Fin n → X)) := ((E₁ ∩ E₂) ×ˢ Set.univ) ∩ E₃
  have hA_meas : MeasurableSet A :=
    ((hE₁_meas.inter hE₂_meas).prod MeasurableSet.univ).inter hE₃_meas
  have hA_sub : A ⊆ (E₁ ×ˢ Set.univ) ∩ E := fun S ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ ↦
    ⟨⟨h1, trivial⟩, jointPacError_cond_le_of_events herm P hf hR hPR hn h1 h2 h3⟩
  have hA_prob : μ.real (E₁ ∩ E₂) * (1 - δ / 2) ≤ ν.real A := by
    let g : (Fin n → X) × (Fin n → X) → ℝ := A.indicator 1
    have hg_int : Integrable g ν := (integrable_const (1 : ℝ)).indicator hA_meas
    have hνA : ν.real A = ∫ S₁, (∫ S₂, g (S₁, S₂) ∂μ) ∂μ := by
      rw [← integral_indicator_one hA_meas, ← integral_prod g hg_int]
    let φ : (Fin n → X) → ℝ := (E₁ ∩ E₂).indicator fun _ ↦ 1 - δ / 2
    have hφ_int : Integrable φ μ :=
      (integrable_const (1 - δ / 2)).indicator (hE₁_meas.inter hE₂_meas)
    have hφ_le : ∀ S₁ : Fin n → X, φ S₁ ≤ ∫ S₂, g (S₁, S₂) ∂μ := fun S₁ ↦ by
      by_cases hS₁ : S₁ ∈ E₁ ∩ E₂
      · have hslice : (fun S₂ : Fin n → X ↦ g (S₁, S₂)) =
            {S₂ : Fin n → X | (S₁, S₂) ∈ E₃}.indicator 1 := by
          ext S₂; by_cases h3 : (S₁, S₂) ∈ E₃ <;> simp [g, A, hS₁, h3]
        have hslice_meas : MeasurableSet {S₂ : Fin n → X | (S₁, S₂) ∈ E₃} :=
          hE₃_meas.preimage (measurable_const.prodMk measurable_id)
        rw [show φ S₁ = 1 - δ / 2 by simp [φ, hS₁], hslice, integral_indicator_one hslice_meas]
        exact hE₃_fiber S₁ hS₁.1
      · have hslice : (fun S₂ : Fin n → X ↦ g (S₁, S₂)) = 0 := by ext S₂; simp [g, A, hS₁]
        simp [φ, hS₁, hslice]
    have hint_φ : ∫ S₁, φ S₁ ∂μ = μ.real (E₁ ∩ E₂) * (1 - δ / 2) := by
      simp [φ, integral_indicator_const _ (hE₁_meas.inter hE₂_meas), smul_eq_mul]
    rw [hνA, ← hint_φ]
    exact integral_mono hφ_int hg_int.integral_prod_left hφ_le
  have hE₁₂_lower : μ.real E₁ - δ / 2 ≤ μ.real (E₁ ∩ E₂) := by
    have hdisj₁₂ : Disjoint (E₁ ∩ E₂) (E₁ ∩ E₂ᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hsplit₁ : μ.real E₁ = μ.real (E₁ ∩ E₂) + μ.real (E₁ ∩ E₂ᶜ) := by
      conv_lhs => rw [(Set.inter_union_compl E₁ E₂).symm]
      exact measureReal_union hdisj₁₂ (hE₁_meas.inter hE₂_meas.compl)
    have hdiff_le : μ.real (E₁ ∩ E₂ᶜ) ≤ 1 - μ.real E₂ :=
      (measureReal_mono Set.inter_subset_right).trans_eq (probReal_compl_eq_one_sub hE₂_meas)
    linarith
  have hprod_lower : μ.real E₁ - δ ≤ ν.real ((E₁ ×ˢ Set.univ) ∩ E) := by
    have h1 := mul_le_mul_of_nonneg_right hE₁₂_lower (by linarith : 0 ≤ 1 - δ / 2)
    have h2 : μ.real E₁ - δ ≤ (μ.real E₁ - δ / 2) * (1 - δ / 2) := by
      nlinarith [sq_nonneg δ, (measureReal_le_one : μ.real E₁ ≤ 1)]
    exact (h2.trans (h1.trans hA_prob)).trans (measureReal_mono hA_sub)
  linarith [hν_split, hprod_lower]

/-- Tail-probability formulation of `conditional_joint_mistake_high_prob`: the probability over
$(S_1, S_2) \sim P^n \times P^n$ that the conditional joint error exceeds the iterated-logarithm
threshold is at most $\delta$. -/
theorem conditional_joint_mistake_gt_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        8 * max
          ((d : ℝ) * truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d)) /
            (P.real R * n))
          (truncLog (8 / δ) / (P.real R * n)) <
          jointPacError (cond P R) f_star (learnedFun f_hat f_star S.1)
            (learnedFun f_hat f_star S.2)} ≤ δ := by
  have : IsProbabilityMeasure (cond P R) := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let B : ℝ := 8 * max
    ((d : ℝ) * truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d)) /
      (P.real R * n))
    (truncLog (8 / δ) / (P.real R * n))
  have hmeas : MeasurableSet {S : (Fin n → X) × (Fin n → X) |
      jointPacError (cond P R) f_star
        (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B} :=
    measurableSet_le (herm.measurable_jointPacError (cond P R) hf n n) measurable_const
  have hcompl : {S : (Fin n → X) × (Fin n → X) |
      B < jointPacError (cond P R) f_star
        (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)} =
      {S : (Fin n → X) × (Fin n → X) |
        jointPacError (cond P R) f_star
          (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ B}ᶜ := by
    ext S; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  linarith [conditional_joint_mistake_high_prob hvc P hf hR hPR herm hn hδ0 hδ1]

/-- Specialization of `conditional_joint_mistake_high_prob` to a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem conditional_joint_mistake_high_prob_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {R : Set X} (hR : MeasurableSet R)
    (hPR : P.real R ≠ 0) {f_hat : Learner X} (herm : IsERM ℱ f_hat) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        jointPacError (cond P R) f_star (learnedFun f_hat f_star S.1)
            (learnedFun f_hat f_star S.2) ≤
          8 * max
            ((d : ℝ) * truncLog (8 * Real.exp 1 * truncLog (Real.exp 1 * P.real R * n / d)) /
              (P.real R * n))
            (truncLog (8 / δ) / (P.real R * n))} :=
  conditional_joint_mistake_high_prob hvc.hasVCDimFunLe P hf hR hPR herm hn hδ0 hδ1

end ConditionalSimon

/-! ### 3. Region Mass Upper Bounds for High-Probability Error Partitions -/

section RegionMassBounds

variable {X : Type*} [MeasurableSpace X]

private lemma ae_mem_of_cond {P : Measure X} {R : Set X} (hR : MeasurableSet R) :
    ∀ᵐ x ∂(cond P R), x ∈ R := by
  rw [ae_iff, show {x : X | x ∉ R} = Rᶜ from rfl, cond_apply hR]; simp

private lemma truncLog_exp_mul_2000_le : truncLog (Real.exp 1 * 2000) ≤ 13 := by
  have hexp : Real.exp 1 * 2000 ≤ (2 : ℝ) ^ 13 := by linarith [Real.exp_one_lt_d9]
  have hpow : truncLog ((2 : ℝ) ^ 13) = 13 := by
    rw [truncLog_eq_logb_of_four_le (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 13),
      Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
    norm_num
  exact (truncLog_mono_nonneg (by positivity) hexp).trans_eq hpow

/-- **Probability Mass Bound for $\delta$-Scaled Error Regions**: for any Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`, probability
measure $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$, sample size $n \ge 1$,
$\delta \in (0, 1/2]$, and index $i \in \mathbb{N}$,
$$P(R_i) \le \frac{2000 \cdot 2^i d\,\mathrm{truncLog}(2^i \mathrm{truncLog}(1 / \delta) / \delta)
  \,\mathrm{truncLog}(1 / \delta)}{\delta n}.$$ -/
theorem helpermarkov_region_mass_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (i : ℕ) :
    P.real (highProbErrorRegion P f_hat f_star n δ i) ≤
      2000 * (2 : ℝ) ^ i * (d : ℝ) *
        truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) * truncLog (1 / δ) /
          (δ * (n : ℝ)) := by
  let R_i := highProbErrorRegion P f_hat f_star n δ i
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hempty : R_i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hp_zero : pointwiseErrorProb P f_hat f_star n x = 0 := by
        rw [pointwiseErrorProb_def]
        have hset : {S : Fin n → X | learnedFun f_hat f_star S x ≠ f_star x} = ∅ := by
          ext S; simp [hvc.eq_of_zero (herm.learned_mem hf S) hf]
        simp [hset]
      have hpos : 0 < (2 : ℝ) ^ (-(i : ℤ)) * δ / truncLog (1 / δ) :=
        div_pos (mul_pos (by positivity) hδ0) (truncLog_pos _)
      linarith [lt_pointwiseErrorProb_of_mem_highProbErrorRegion hx]
    simp [R_i, hempty]
  · have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let U : ℝ := (2 : ℝ) ^ i * truncLog (1 / δ) / δ
    have hU_ge4 : 4 ≤ U := by
      dsimp [U]; rw [le_div_iff₀ hδ0]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i), two_le_truncLog (1 / δ)]
    have hU_pos : 0 < U := by linarith
    have hlogU_ge2 : 2 ≤ truncLog U := two_le_truncLog U
    have hlogU_pos : 0 < truncLog U := by linarith
    change P.real R_i ≤
      2000 * (2 : ℝ) ^ i * (d : ℝ) * truncLog U * truncLog (1 / δ) / (δ * (n : ℝ))
    rw [show 2000 * (2 : ℝ) ^ i * (d : ℝ) * truncLog U * truncLog (1 / δ) / (δ * (n : ℝ)) =
        (d : ℝ) / (n : ℝ) * (2000 * U * truncLog U) by
      dsimp [U]; field_simp [hδ0.ne', hn_real.ne']]
    by_contra! hgt
    have hPR_ne : P.real R_i ≠ 0 := (lt_trans (by positivity) hgt).ne'
    have hR_meas : MeasurableSet R_i := herm.measurableSet_highProbErrorRegion P hf n δ i
    let Q := cond P R_i
    have : IsProbabilityMeasure Q := isProbabilityMeasure_cond_of_real_ne_zero P hPR_ne
    have hinv_U : 1 / U = (2 : ℝ) ^ (-(i : ℤ)) * δ / truncLog (1 / δ) := by
      dsimp [U]; rw [zpow_neg, zpow_natCast]
      field_simp [hlogU_pos.ne', (truncLog_pos (1 / δ)).ne', hδ0.ne']
    have hae_lower : ∀ᵐ x ∂Q, 1 / U ≤ pointwiseErrorProb P f_hat f_star n x := by
      filter_upwards [ae_mem_of_cond hR_meas] with x hx
      rw [hinv_U]; exact (lt_pointwiseErrorProb_of_mem_highProbErrorRegion hx).le
    have hp_int : Integrable (pointwiseErrorProb P f_hat f_star n) Q :=
      Integrable.of_bound (herm.measurable_pointwiseErrorProb P hf n).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (pointwiseErrorProb_nonneg P f_hat f_star n x)]
          exact pointwiseErrorProb_le_one P f_hat f_star n x)
    have hlower : 1 / U ≤
        ∫ S, pacError Q f_star (learnedFun f_hat f_star S) ∂(iidSampleMeasure P n) := by
      rw [herm.integral_pacError_eq_integral_pointwiseErrorProb P Q hf n]
      exact (by simp : 1 / U = ∫ _ : X, (1 / U) ∂Q).trans_le
        (integral_mono_ae (integrable_const (1 / U)) hp_int hae_lower)
    let x₀ : ℝ := 2000 * U * truncLog U
    have hx₀_pos : 0 < x₀ := by positivity
    let y₀ : ℝ := P.real R_i * (n : ℝ) / (d : ℝ)
    have hx₀_le_y₀ : x₀ ≤ y₀ := by
      dsimp [x₀, y₀]; rw [le_div_iff₀ hd_real]
      have hmul := mul_lt_mul_of_pos_right hgt hn_real
      have halg : (d : ℝ) / (n : ℝ) * (2000 * U * truncLog U) * (n : ℝ) =
          2000 * U * truncLog U * (d : ℝ) := by field_simp [hn_real.ne']
      linarith
    have hexp_bound := expected_pacError_cond_le hvc P hf hR_meas hPR_ne herm hn
    have hrewrite_y₀ :
        20 * ((d : ℝ) * truncLog (Real.exp 1 * P.real R_i * n / d) / (P.real R_i * n)) =
          20 * (truncLog (Real.exp 1 * y₀) / y₀) := by
      dsimp [y₀]
      rw [show Real.exp 1 * P.real R_i * (n : ℝ) / (d : ℝ) =
          Real.exp 1 * (P.real R_i * (n : ℝ) / (d : ℝ)) by ring]
      field_simp [hPR_ne, hn_real.ne', hd_real.ne']
    rw [hrewrite_y₀] at hexp_bound
    have hanti := truncLog_exp_mul_div_le_of_le hx₀_pos hx₀_le_y₀
    have hsubadd : truncLog (Real.exp 1 * x₀) ≤ (17 / 2 : ℝ) * truncLog U := by
      rw [show Real.exp 1 * x₀ = (Real.exp 1 * 2000) * U * truncLog U by dsimp [x₀]; ring]
      linarith [truncLog_mul_le_add (by positivity : 0 < Real.exp 1 * 2000 * U) hlogU_pos,
        truncLog_mul_le_add (by positivity : 0 < Real.exp 1 * 2000) hU_pos,
        truncLog_exp_mul_2000_le, truncLog_truncLog_le_truncLog U]
    have hquot_lt : 20 * (truncLog (Real.exp 1 * x₀) / x₀) < 1 / U := by
      have hdiv_le := div_le_div_of_nonneg_right hsubadd hx₀_pos.le
      have hcancel : 20 * (((17 / 2 : ℝ) * truncLog U) / (2000 * U * truncLog U)) =
          (170 / 2000 : ℝ) * (1 / U) := by field_simp [hU_pos.ne', hlogU_pos.ne']; ring
      linarith [one_div_pos.mpr hU_pos]
    linarith [hlower, hexp_bound, mul_le_mul_of_nonneg_left hanti (show (0 : ℝ) ≤ 20 by norm_num),
      hquot_lt]

/-- Specialization of `helpermarkov_region_mass_le` to a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem helpermarkov_region_mass_le_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (i : ℕ) :
    P.real (highProbErrorRegion P f_hat f_star n δ i) ≤
      2000 * (2 : ℝ) ^ i * (d : ℝ) *
        truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) * truncLog (1 / δ) /
          (δ * (n : ℝ)) :=
  helpermarkov_region_mass_le hvc.hasVCDimFunLe P hf herm hn hδ0 hδ1 i

/-- Specialization of `helpermarkov_region_mass_le` at $i = 1$:
$$P(R_1) \le \min\!\left\{1,\,
  \frac{12000\,d\,\mathrm{truncLog}(1 / \delta)^2}{\delta n}\right\}.$$ -/
theorem helpermarkov_region_one_mass_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    P.real (highProbErrorRegion P f_hat f_star n δ 1) ≤
      min 1 (12000 * (d : ℝ) * (truncLog (1 / δ)) ^ 2 / (δ * (n : ℝ))) := by
  refine le_min measureReal_le_one ((helpermarkov_region_mass_le hvc P hf herm hn hδ0 hδ1 1).trans
    ?_)
  have hlog_ge2 : 2 ≤ truncLog (1 / δ) := two_le_truncLog (1 / δ)
  have hlog_pos : 0 < truncLog (1 / δ) := by linarith
  have hinner : truncLog ((2 : ℝ) ^ (1 : ℕ) * truncLog (1 / δ) / δ) ≤
      3 * truncLog (1 / δ) := by
    rw [show (2 : ℝ) ^ (1 : ℕ) * truncLog (1 / δ) / δ =
        (2 : ℝ) ^ (1 : ℕ) * (truncLog (1 / δ) * (1 / δ)) by ring]
    have hpow := truncLog_two_pow_mul_le 1 (mul_pos hlog_pos (one_div_pos.mpr hδ0))
    simp only [Nat.cast_one] at hpow
    linarith [truncLog_mul_le_add hlog_pos (one_div_pos.mpr hδ0),
      truncLog_truncLog_le_truncLog (1 / δ)]
  have hnum : 2000 * (2 : ℝ) ^ (1 : ℕ) * (d : ℝ) *
      truncLog ((2 : ℝ) ^ (1 : ℕ) * truncLog (1 / δ) / δ) * truncLog (1 / δ) ≤
        12000 * (d : ℝ) * (truncLog (1 / δ)) ^ 2 := by
    have hmul1 := mul_le_mul_of_nonneg_left hinner
      (show 0 ≤ 2000 * (2 : ℝ) ^ (1 : ℕ) * (d : ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hmul1 hlog_pos.le, Nat.cast_nonneg (α := ℝ) d]
  exact div_le_div_of_nonneg_right hnum (mul_pos hδ0 (Nat.cast_pos.mpr (by omega))).le

end RegionMassBounds

/-! ### 4. Simultaneous Markov and Union Bound Across Tail Regions -/

section SimultaneousTailBound

variable {X : Type*} [MeasurableSpace X]

private lemma measureReal_iUnion_le_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : ℕ → Set Ω) {b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k) (hb_sum : Summable b)
    (hle : ∀ k, μ.real (A k) ≤ b k) :
    μ.real (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, b k := by
  have h_enn : ∀ k, μ (A k) ≤ ENNReal.ofReal (b k) := fun k ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A k))]
    exact ENNReal.ofReal_le_ofReal (hle k)
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hb_nn) <|
    (measure_iUnion_le A).trans <|
      (tsum_le_tsum h_enn).trans_eq (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum).symm

private lemma single_region_jointPacError_gt_le {ℱ : Set (X → Bool)}
    (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {f_hat : Learner X} (herm : IsERM ℱ f_hat) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    {i : ℕ} (hi : 2 ≤ i) (hPR : P.real (highProbErrorRegion P f_hat f_star n δ i) ≠ 0) :
    ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2 <
          jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ i))
            f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)} ≤
      (4 / 5 : ℝ) * ((2 : ℝ) ^ (-(9 / 10 : ℝ))) ^ i * δ := by
  let R_i := highProbErrorRegion P f_hat f_star n δ i
  have hR_meas : MeasurableSet R_i := herm.measurableSet_highProbErrorRegion P hf n δ i
  let Q := cond P R_i
  have : IsProbabilityMeasure Q := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  let ν := (iidSampleMeasure P n).prod (iidSampleMeasure P n)
  let τ : ℝ := 5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2
  have hlog_pos : 0 < truncLog (1 / δ) := truncLog_pos (1 / δ)
  have hτ_pos : 0 < τ := by positivity
  let u : ℝ := (2 : ℝ) ^ (-(i : ℤ) + 1) * δ / truncLog (1 / δ)
  have hae_sq : ∀ᵐ x ∂Q, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ≤ u ^ 2 := by
    filter_upwards [ae_mem_of_cond hR_meas] with x hx
    exact pow_le_pow_left₀ (pointwiseErrorProb_nonneg P f_hat f_star n x)
      (pointwiseErrorProb_le_of_mem_highProbErrorRegion (by omega : i ≠ 1) hx) 2
  have hp2_int : Integrable (fun x : X ↦ (pointwiseErrorProb P f_hat f_star n x) ^ 2) Q :=
    Integrable.of_bound
      ((herm.measurable_pointwiseErrorProb P hf n).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [pointwiseErrorProb_nonneg P f_hat f_star n x,
          pointwiseErrorProb_le_one P f_hat f_star n x])
  have hint_le :
      ∫ S, jointPacError Q f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ∂ν ≤
        u ^ 2 := by
    rw [herm.integral_jointPacError_eq_integral_pointwiseErrorProb_sq P Q hf n]
    exact (integral_mono_ae hp2_int (integrable_const (u ^ 2)) hae_sq).trans_eq (by simp)
  have hsub : {S : (Fin n → X) × (Fin n → X) |
      τ < jointPacError Q f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)} ⊆
      {S | τ ≤ jointPacError Q f_star
        (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)} := by
    intro S (h : τ < _); exact le_of_lt h
  have hmarkov : τ * ν.real {S | τ < jointPacError Q f_star
      (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)} ≤ u ^ 2 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hτ_pos.le).trans
      ((mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ jointPacError_nonneg _ _ _ _)
        (herm.integrable_jointPacError P Q hf n n) τ).trans hint_le)
  have hzpow_eq : (2 : ℝ) ^ (-(i : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, ← Real.rpow_intCast,
      Int.cast_neg, Int.cast_natCast, mul_comm]
  have hu_sq : u ^ 2 = 4 * (2 : ℝ) ^ (-(2 : ℝ) * (i : ℝ)) * δ ^ 2 / (truncLog (1 / δ)) ^ 2 := by
    dsimp [u]
    rw [hzpow_eq, div_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(i : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num; ring
  have hrpow_div :
      (2 : ℝ) ^ (-(2 : ℝ) * (i : ℝ)) / (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) =
        ((2 : ℝ) ^ (-(9 / 10 : ℝ))) ^ i := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(9 / 10 : ℝ))) i,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hquot : u ^ 2 / τ = (4 / 5 : ℝ) * ((2 : ℝ) ^ (-(9 / 10 : ℝ))) ^ i * δ := by
    rw [hu_sq]; dsimp [τ]
    have hp1 : 0 < (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) := by positivity
    rw [show (4 * (2 : ℝ) ^ (-(2 : ℝ) * (i : ℝ)) * δ ^ 2 / (truncLog (1 / δ)) ^ 2) /
          (5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2) =
        (4 / 5 : ℝ) * ((2 : ℝ) ^ (-(2 : ℝ) * (i : ℝ)) /
          (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ))) * δ by
      field_simp [hlog_pos.ne', hδ0.ne', hp1.ne'], hrpow_div]
  have hdiv := (le_div_iff₀' hτ_pos).mpr hmarkov
  rwa [hquot] at hdiv

private lemma two_rpow_neg_nine_tenths_lt : (2 : ℝ) ^ (-(9 / 10 : ℝ)) < 67 / 125 := by
  let r : ℝ := (2 : ℝ) ^ (-(9 / 10 : ℝ))
  have hr10 : r ^ (10 : ℕ) = 1 / 512 := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hlt10 : r ^ (10 : ℕ) < (67 / 125 : ℝ) ^ (10 : ℕ) := by rw [hr10]; norm_num
  exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 10 ≠ 0)).mp hlt10

/-- **Simultaneous Conditional Joint-Error Tail Bound Across $\{i \ge 2 : P(R_i) \ne 0\}$**:
for any probability measure $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$,
sample size $n \in \mathbb{N}$, and $\delta > 0$, with probability at least $1 - \delta / 2$ over
$(S_1, S_2) \sim P^n \times P^n$, simultaneously for every $i \ge 2$ with $P(R_i) \ne 0$,
$$\Pr_{X \sim P_{R_i}}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge
  \widehat{f}_{S_2}(X) \ne f^\star(X)]
  \le \frac{5 \cdot 2^{-1.1 i} \delta}{\mathrm{truncLog}(1 / \delta)^2}.$$ -/
theorem helpermarkov_simultaneous_jointPacError_le {ℱ : Set (X → Bool)}
    (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {f_hat : Learner X} (herm : IsERM ℱ f_hat) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ / 2 ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
      {S : (Fin n → X) × (Fin n → X) |
        ∀ i : ℕ, 2 ≤ i → P.real (highProbErrorRegion P f_hat f_star n δ i) ≠ 0 →
          jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ i))
              f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
            5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2} := by
  let ν := (iidSampleMeasure P n).prod (iidSampleMeasure P n)
  let τ : ℕ → ℝ := fun i ↦
    5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ / (truncLog (1 / δ)) ^ 2
  let bad : ℕ → Set ((Fin n → X) × (Fin n → X)) := fun k ↦
    if P.real (highProbErrorRegion P f_hat f_star n δ (k + 2)) = 0 then ∅
    else {S | τ (k + 2) <
      jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2)))
        f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)}
  have hbad_meas : ∀ k : ℕ, MeasurableSet (bad k) := fun k ↦ by
    dsimp [bad]; split_ifs with h0
    · exact MeasurableSet.empty
    · have : IsProbabilityMeasure (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2))) :=
        isProbabilityMeasure_cond_of_real_ne_zero P h0
      exact measurableSet_lt measurable_const
        (herm.measurable_jointPacError
          (cond P (highProbErrorRegion P f_hat f_star n δ (k + 2))) hf n n)
  let Good : Set ((Fin n → X) × (Fin n → X)) :=
    {S | ∀ i : ℕ, 2 ≤ i → P.real (highProbErrorRegion P f_hat f_star n δ i) ≠ 0 →
      jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ i))
        f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤ τ i}
  have hGood_eq : Good = (⋃ k : ℕ, bad k)ᶜ := by
    ext S; simp only [Good, Set.mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hS k hmem ↦ ?_, fun hnot i hi hPR ↦ ?_⟩
    · dsimp [bad] at hmem; split_ifs at hmem with h0
      · exact hmem
      · exact not_lt_of_ge (hS (k + 2) (by omega) h0) hmem
    · by_contra! hgt
      have hik : i - 2 + 2 = i := by omega
      exact hnot (i - 2) (by simp [bad, hik, hPR, hgt])
  change 1 - δ / 2 ≤ ν.real Good
  rw [hGood_eq, probReal_compl_eq_one_sub (MeasurableSet.iUnion hbad_meas)]
  let r : ℝ := (2 : ℝ) ^ (-(9 / 10 : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 67 / 125 := two_rpow_neg_nine_tenths_lt
  let b : ℕ → ℝ := fun k ↦ (4 / 5 : ℝ) * r ^ (k + 2) * δ
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by positivity
  have hb_hasSum : HasSum b (((4 / 5 : ℝ) * r ^ 2 * δ) * (1 - r)⁻¹) :=
    ((hasSum_geometric_of_lt_one hr_pos.le (by linarith)).mul_left
      ((4 / 5 : ℝ) * r ^ 2 * δ)).congr fun k ↦ by dsimp [b]; ring
  have hbad_le : ∀ k : ℕ, ν.real (bad k) ≤ b k := fun k ↦ by
    dsimp [bad]; split_ifs with h0
    · simp [hb_nn k]
    · exact single_region_jointPacError_gt_le P hf herm n hδ0 (by omega : 2 ≤ k + 2) h0
  have hunion_le := measureReal_iUnion_le_tsum ν bad hb_nn hb_hasSum.summable hbad_le
  have htsum_le : ∑' k : ℕ, b k ≤ δ / 2 := by
    rw [hb_hasSum.tsum_eq]
    have h1 : (4 / 5 : ℝ) * r ^ 2 ≤ (4 / 5 : ℝ) * (67 / 125 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_lt.le 2) (by norm_num)
    have hinv_le : (1 - r)⁻¹ ≤ (1 - 67 / 125 : ℝ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hprod_le : (4 / 5 : ℝ) * r ^ 2 * (1 - r)⁻¹ ≤ 1 / 2 :=
      (mul_le_mul h1 hinv_le (inv_nonneg.mpr (by linarith)) (by positivity)).trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hprod_le hδ0.le]
  linarith

/-- **Combined Region-Mass and Simultaneous Tail Proposition**: there exists a universal constant
$c' > 0$ (specifically $c' = 2000$) such that for every measurable instance space $\mathcal{X}$,
hypothesis class $\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ of VC dimension at most
$d$, probability distribution $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$,
sample size $n \ge 1$, and $\delta \in (0, 1/2]$, both the region-mass bound for all $i \in
\mathbb{N}$ and the simultaneous conditional joint-error bound across $\{i \ge 2 : P(R_i) \ne 0\}$
hold. -/
theorem exists_helpermarkov.{u} :
    ∃ c' : ℝ, 0 < c' ∧
      ∀ {X : Type u} [MeasurableSpace X] {ℱ : Set (X → Bool)} {d : ℕ},
        HasVCDimFunLe ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool},
          f_star ∈ ℱ →
          ∀ {f_hat : Learner X}, IsERM ℱ f_hat →
            ∀ {n : ℕ}, 1 ≤ n →
              ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
                (∀ i : ℕ,
                  P.real (highProbErrorRegion P f_hat f_star n δ i) ≤
                    c' * (2 : ℝ) ^ i * (d : ℝ) *
                      truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) * truncLog (1 / δ) /
                        (δ * (n : ℝ))) ∧
                (1 - δ / 2 ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
                  {S : (Fin n → X) × (Fin n → X) |
                    ∀ i : ℕ, 2 ≤ i → P.real (highProbErrorRegion P f_hat f_star n δ i) ≠ 0 →
                      jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ i))
                          f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
                        5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ /
                          (truncLog (1 / δ)) ^ 2}) := by
  refine ⟨2000, by norm_num, ?_⟩
  intro X _ ℱ d hvc P _ f_star hf f_hat herm n hn δ hδ0 hδ1
  exact ⟨helpermarkov_region_mass_le hvc P hf herm hn hδ0 hδ1,
    helpermarkov_simultaneous_jointPacError_le P hf herm n hδ0⟩

/-- Combined universal-constant statement of `exists_helpermarkov` specialized to classes of exact
VC dimension $d$ (`HasVCDimFun ℱ d`). -/
theorem exists_helpermarkov_of_hasVCDimFun.{u} :
    ∃ c' : ℝ, 0 < c' ∧
      ∀ {X : Type u} [MeasurableSpace X] {ℱ : Set (X → Bool)} {d : ℕ},
        HasVCDimFun ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool},
          f_star ∈ ℱ →
          ∀ {f_hat : Learner X}, IsERM ℱ f_hat →
            ∀ {n : ℕ}, 1 ≤ n →
              ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
                (∀ i : ℕ,
                  P.real (highProbErrorRegion P f_hat f_star n δ i) ≤
                    c' * (2 : ℝ) ^ i * (d : ℝ) *
                      truncLog ((2 : ℝ) ^ i * truncLog (1 / δ) / δ) * truncLog (1 / δ) /
                        (δ * (n : ℝ))) ∧
                (1 - δ / 2 ≤ ((iidSampleMeasure P n).prod (iidSampleMeasure P n)).real
                  {S : (Fin n → X) × (Fin n → X) |
                    ∀ i : ℕ, 2 ≤ i → P.real (highProbErrorRegion P f_hat f_star n δ i) ≠ 0 →
                      jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ i))
                          f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) ≤
                        5 * (2 : ℝ) ^ (-(11 / 10 : ℝ) * (i : ℝ)) * δ /
                          (truncLog (1 / δ)) ^ 2}) := by
  refine ⟨2000, by norm_num, ?_⟩
  intro X _ ℱ d hvc P _ f_star hf f_hat herm n hn δ hδ0 hδ1
  exact ⟨helpermarkov_region_mass_le_of_hasVCDimFun hvc P hf herm hn hδ0 hδ1,
    helpermarkov_simultaneous_jointPacError_le P hf herm n hδ0⟩

end SimultaneousTailBound

end Papers.arxiv_2403_08831
