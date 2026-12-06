module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# KL-Constrained Reinforcement Learning Alignment and Mismatched Tilting

Formalization of Sections 2–3 and Appendix A of Yang, Salamatian, Sun, Suresh, and Beirami
(arXiv:2404.01730v1): the alignment distribution induced by a reward model, discrete cross-entropy
and Kullback–Leibler divergence on finite output alphabets, the KL-constrained reinforcement
learning (RL) optimization problem, mismatched exponential tilting, optimality and uniqueness of
the tilted distribution, closeness of near-optimal aligned models in relative entropy, Rényi
cross-entropy, and the cumulant generating function of the reward under the optimal aligned model.

## Main declarations

- `Papers.arxiv_2404_01730.alignmentPartition`, `Papers.arxiv_2404_01730.alignmentDistribution`,
  `Papers.arxiv_2404_01730.alignmentDistribution_apply`,
  `Papers.arxiv_2404_01730.alignmentDistribution_eq_exp_of_partition_eq_one`
- `Papers.arxiv_2404_01730.realCrossEntropy`, `Papers.arxiv_2404_01730.realKL`,
  `Papers.arxiv_2404_01730.realKL_eq_toReal_klDiv`, `Papers.arxiv_2404_01730.realKL_nonneg`,
  `Papers.arxiv_2404_01730.realKL_eq_zero_iff`
- `Papers.arxiv_2404_01730.mismatchedTiltZ`, `Papers.arxiv_2404_01730.mismatchedTilt`,
  `Papers.arxiv_2404_01730.mismatchedTilt_apply`, `Papers.arxiv_2404_01730.mismatchedTilt_zero`,
  `Papers.arxiv_2404_01730.mismatchedTilt_add`, `Papers.arxiv_2404_01730.alignedFamily`
- `Papers.arxiv_2404_01730.IsOptimalKLAligned`,
  `Papers.arxiv_2404_01730.mismatchedTilt_isOptimalKLAligned`,
  `Papers.arxiv_2404_01730.existsUnique_tiltParameter`,
  `Papers.arxiv_2404_01730.existsUnique_optimalKLAligned`,
  `Papers.arxiv_2404_01730.pure_ymax_isOptimalKLAligned_of_ge`,
  `Papers.arxiv_2404_01730.alignedFamily_eq_optimalKLAligned_Ico`,
  `Papers.arxiv_2404_01730.klDiv_le_of_crossEntropy_le`
- `Papers.arxiv_2404_01730.renyiCrossEntropy`,
  `Papers.arxiv_2404_01730.tendsto_renyiCrossEntropy_one`,
  `Papers.arxiv_2404_01730.rewardCumulant`,
  `Papers.arxiv_2404_01730.rewardCumulant_eq_neg_renyiCrossEntropy`

## Source correspondence

- `main.tex` (arXiv:2404.01730v1):
  - Definition 1 (alignment distribution, L292–299): `alignmentPartition`,
    `alignmentDistribution`, `alignmentDistribution_apply`,
    `alignmentDistribution_eq_exp_of_partition_eq_one`.
  - Eq. (1) (L307–311): `realCrossEntropy`, `realKL`,
    `realCrossEntropy_eq_toReal_pmfCrossEntropy`, `realKL_eq_toReal_klDiv`.
  - Definition 2 (KL-constrained RL, L316–323): `IsOptimalKLAligned`,
    `isOptimalKLAligned_iff`.
  - Lemma 1 & Appendix A (L357–379, L1124–1144): `mismatchedTiltZ`, `mismatchedTilt`,
    `mismatchedTilt_isOptimalKLAligned`, `existsUnique_tiltParameter`,
    `existsUnique_optimalKLAligned`, `solution_to_KL_RL`, `pure_ymax_isOptimalKLAligned_of_ge`,
    `solution_to_KL_RL_all_budgets`.
  - Definition 4 (aligned family, L384–389): `alignedFamily`, `mem_alignedFamily_iff`,
    `alignedFamily_eq_optimalKLAligned_Ico`.
  - Lemma 2 (L392–418): `klDiv_le_of_crossEntropy_le`.
  - Definition 5 (Rényi cross entropy, L422–428): `renyiCrossEntropy`, `renyiCrossEntropy_one`,
    `tendsto_renyiCrossEntropy_one`.
  - Lemma 3 (L430–462): `rewardCumulant`, `rewardCumulant_eq_neg_renyiCrossEntropy`,
    `rewardCumulant_zero`.
  - Lemma 10 (L1617–1630): `mismatchedTilt_add`.

## Formalization notes

- Lemma 1 (`main.tex:357-376`) writes $\alpha(\Delta) \ge 0$ as solving
  $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \Delta$ for $\Delta \ge 0$. Because
  $\sup_{\alpha \ge 0} D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = -\log p(y_{\max})$,
  `solution_to_KL_RL` establishes unique existence of $\alpha(\Delta)$ on
  $0 \le \Delta < -\log p(y_{\max})$, `pure_ymax_isOptimalKLAligned_of_ge` establishes unique
  optimality of $\delta_{y_{\max}}$ on $\Delta \ge -\log p(y_{\max})$, and
  `solution_to_KL_RL_all_budgets` unifies all $\Delta \ge 0$.
-/

public section

open Filter Topology MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_01730

/-! ### 1. Alignment distribution induced by a reward model -/

section AlignmentDistribution

variable {X Y : Type*} [Fintype Y]

/-- Partition function $R_x = \sum_{y \in \mathcal{Y}} \exp(r(x, y))$ for reward $r$. -/
noncomputable def alignmentPartition (r : X → Y → ℝ) (x : X) : ℝ :=
  ∑ y : Y, Real.exp (r x y)

/-- Definitional unfolding of `alignmentPartition`. -/
lemma alignmentPartition_def (r : X → Y → ℝ) (x : X) :
    alignmentPartition r x = ∑ y : Y, Real.exp (r x y) := by
  unfold alignmentPartition; rfl

/-- Positivity of `alignmentPartition` on any nonempty finite output alphabet. -/
lemma alignmentPartition_pos [Nonempty Y] (r : X → Y → ℝ) (x : X) :
    0 < alignmentPartition r x :=
  Finset.sum_pos (fun y _ ↦ Real.exp_pos (r x y)) Finset.univ_nonempty

private lemma alignmentWeights_sum_one [Nonempty Y] (r : X → Y → ℝ) (x : X) :
    ∑ y : Y, ENNReal.ofReal (Real.exp (r x y) / alignmentPartition r x) = 1 := by
  have hZ : 0 < alignmentPartition r x := alignmentPartition_pos r x
  have hnn : ∀ y : Y, 0 ≤ Real.exp (r x y) / alignmentPartition r x := fun y ↦
    div_nonneg (Real.exp_nonneg _) hZ.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y, ← Finset.sum_div,
    ← alignmentPartition_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- The alignment distribution $q_{y \mid x}(y \mid x) = \exp(r(x, y)) / R_x$ associated with a
reward model $r : X \to Y \to \mathbb{R}$ on a nonempty finite output alphabet $Y$. -/
noncomputable def alignmentDistribution [Nonempty Y] (r : X → Y → ℝ) (x : X) : PMF Y :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (Real.exp (r x y) / alignmentPartition r x))
    (alignmentWeights_sum_one r x)

/-- Extended-nonnegative pointwise mass of `alignmentDistribution r x`. -/
lemma alignmentDistribution_apply_ennreal [Nonempty Y] (r : X → Y → ℝ) (x : X) (y : Y) :
    alignmentDistribution r x y = ENNReal.ofReal (Real.exp (r x y) / alignmentPartition r x) := by
  unfold alignmentDistribution
  rw [PMF.ofFintype_apply]

/-- Pointwise mass of `alignmentDistribution r x`. -/
@[simp, grind =]
lemma alignmentDistribution_apply [Nonempty Y] (r : X → Y → ℝ) (x : X) (y : Y) :
    (alignmentDistribution r x y).toReal = Real.exp (r x y) / alignmentPartition r x := by
  rw [alignmentDistribution_apply_ennreal,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (alignmentPartition_pos r x).le)]

/-- Every output has strictly positive probability under `alignmentDistribution r x`. -/
lemma alignmentDistribution_apply_pos [Nonempty Y] (r : X → Y → ℝ) (x : X) (y : Y) :
    0 < (alignmentDistribution r x y).toReal := by
  rw [alignmentDistribution_apply]
  exact div_pos (Real.exp_pos _) (alignmentPartition_pos r x)

/-- When the partition function satisfies $R_x = 1$, $q_{y \mid x}(y \mid x) = \exp(r(x, y))$
and $r(x, y) = \log q_{y \mid x}(y \mid x)$. -/
lemma alignmentDistribution_eq_exp_of_partition_eq_one [Nonempty Y] {r : X → Y → ℝ} {x : X}
    (hR : alignmentPartition r x = 1) (y : Y) :
    (alignmentDistribution r x y).toReal = Real.exp (r x y) ∧
      r x y = Real.log (alignmentDistribution r x y).toReal := by
  have h1 : (alignmentDistribution r x y).toReal = Real.exp (r x y) := by simp [hR]
  exact ⟨h1, by rw [h1, Real.log_exp]⟩

/-- When the reward is $r(x, y) = \log q(y)$ for a full-support distribution `q : PMF Y`, the
partition function equals $1$ and `alignmentDistribution r x = q` (`main.tex:298, 474-477`). -/
lemma alignmentDistribution_neg_log [Nonempty Y] {q : PMF Y} (hq : ∀ y : Y, q y ≠ 0) (x : X) :
    alignmentPartition (fun (_ : X) (y : Y) ↦ Real.log (q y).toReal) x = 1 ∧
      alignmentDistribution (fun (_ : X) (y : Y) ↦ Real.log (q y).toReal) x = q := by
  have hpart : alignmentPartition (fun (_ : X) (y : Y) ↦ Real.log (q y).toReal) x = 1 := by
    rw [alignmentPartition_def]
    simp_rw [Real.exp_log (ENNReal.toReal_pos (hq _) (q.apply_ne_top _))]
    exact q.sum_toReal_eq_one
  refine ⟨hpart, ?_⟩
  ext y
  have hreal :
      (alignmentDistribution (fun (_ : X) (y : Y) ↦ Real.log (q y).toReal) x y).toReal =
        (q y).toReal := by
    rw [(alignmentDistribution_eq_exp_of_partition_eq_one hpart y).1,
      Real.exp_log (ENNReal.toReal_pos (hq y) (q.apply_ne_top y))]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (q.apply_ne_top y)).mp hreal

end AlignmentDistribution

/-! ### 2. Real-valued discrete cross-entropy and KL divergence -/

section DiscreteKLAndCrossEntropy

variable {Y : Type*} [Fintype Y]

/-- Real-valued discrete cross-entropy $H(p \Vert q) = \sum_{y \in Y} p(y) \log(1 / q(y))$
for probability mass functions $p, q$ on a finite alphabet $Y$. -/
noncomputable def realCrossEntropy (p q : PMF Y) : ℝ :=
  ∑ y : Y, (p y).toReal * (-Real.log (q y).toReal)

/-- Definitional unfolding of `realCrossEntropy`. -/
lemma realCrossEntropy_def (p q : PMF Y) :
    realCrossEntropy p q = ∑ y : Y, (p y).toReal * (-Real.log (q y).toReal) := by
  unfold realCrossEntropy; rfl

/-- Bridge between `realCrossEntropy` and `InformationTheory.pmfCrossEntropy` when
`p.support ⊆ q.support`. -/
lemma realCrossEntropy_eq_toReal_pmfCrossEntropy {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    realCrossEntropy p q = (pmfCrossEntropy p q).toReal := by
  rw [pmfCrossEntropy_fintype hsub, ENNReal.toReal_ofReal]
  · rw [realCrossEntropy_def]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  · refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hpy : p y = 0
    · simp [hpy]
    · have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
      nlinarith [ENNReal.toReal_nonneg (a := p y),
        Real.log_nonpos (ENNReal.toReal_pos hqy (q.apply_ne_top y)).le
          (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y))]

/-- Bridge between `InformationTheory.pmfCrossEntropy` and `ENNReal.ofReal (realCrossEntropy p q)`
when `p.support ⊆ q.support`. -/
lemma pmfCrossEntropy_eq_ofReal_realCrossEntropy {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    pmfCrossEntropy p q = ENNReal.ofReal (realCrossEntropy p q) := by
  rw [pmfCrossEntropy_fintype hsub, realCrossEntropy_def]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- `realCrossEntropy` is nonnegative. -/
lemma realCrossEntropy_nonneg (p q : PMF Y) : 0 ≤ realCrossEntropy p q := by
  rw [realCrossEntropy_def]
  refine Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  have hq0 : 0 ≤ (q y).toReal := ENNReal.toReal_nonneg
  have hq1 : (q y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y)
  rcases eq_or_lt_of_le hq0 with h0 | hpos
  · simp [← h0]
  · linarith [Real.log_nonpos hpos.le hq1]

/-- Equivalence between `InformationTheory.pmfCrossEntropy` order and `realCrossEntropy` order
when both distributions are supported in `q.support`. -/
lemma pmfCrossEntropy_le_iff_realCrossEntropy_le {p₁ p₂ q : PMF Y}
    (h₁ : p₁.support ⊆ q.support) (h₂ : p₂.support ⊆ q.support) :
    pmfCrossEntropy p₁ q ≤ pmfCrossEntropy p₂ q ↔
      realCrossEntropy p₁ q ≤ realCrossEntropy p₂ q := by
  rw [pmfCrossEntropy_eq_ofReal_realCrossEntropy h₁,
    pmfCrossEntropy_eq_ofReal_realCrossEntropy h₂,
    ENNReal.ofReal_le_ofReal_iff (realCrossEntropy_nonneg p₂ q)]

/-- Expected reward under `p` equals `-realCrossEntropy p q` when `r(y) = log q(y)`. -/
lemma expected_log_eq_neg_realCrossEntropy (p q : PMF Y) :
    ∑ y : Y, (p y).toReal * Real.log (q y).toReal = -realCrossEntropy p q := by
  rw [realCrossEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Real-valued discrete Kullback–Leibler divergence
$D_{\mathrm{KL}}(p \Vert q) = \sum_{y \in Y} p(y) \log(p(y) / q(y))$. -/
noncomputable def realKL (p q : PMF Y) : ℝ :=
  ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal)

/-- Definitional unfolding of `realKL`. -/
lemma realKL_def (p q : PMF Y) :
    realKL p q = ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) := by
  unfold realKL; rfl

/-- `realKL p p = 0`. -/
@[simp]
lemma realKL_self (p : PMF Y) : realKL p p = 0 := by
  rw [realKL_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hpy : p y = 0
  · simp [hpy]
  · have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos hpy (p.apply_ne_top y)
    simp [div_self hp_pos.ne']

/-- Nonnegativity of `realKL` whenever `p.support ⊆ q.support`. -/
lemma realKL_nonneg {p q : PMF Y} (hsub : p.support ⊆ q.support) : 0 ≤ realKL p q := by
  have h0 : ∑ y : Y, ((p y).toReal - (q y).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self]
  have h1 : ∑ y : Y, ((p y).toReal - (q y).toReal) ≤ realKL p q := by
    rw [realKL_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hpy : p y = 0
    · simp only [hpy, ENNReal.toReal_zero, zero_sub, zero_div, Real.log_zero, mul_zero]
      linarith [ENNReal.toReal_nonneg (a := q y)]
    · have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos hpy (p.apply_ne_top y)
      have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlog
      rw [Real.log_div hp_pos.ne' hq_pos.ne']
      have hmul : (p y).toReal * (1 - (q y).toReal / (p y).toReal) =
          (p y).toReal - (q y).toReal := by
        field_simp [hp_pos.ne']
      nlinarith
  linarith

/-- Bridge between `realKL` and `InformationTheory.klDiv` when `q` has full support. -/
lemma realKL_eq_toReal_klDiv [MeasurableSpace Y] [MeasurableSingletonClass Y] {p q : PMF Y}
    (hq : ∀ y : Y, q y ≠ 0) :
    realKL p q = (klDiv p.toMeasure q.toMeasure).toReal := by
  have hq' : ∀ y : Y, q.toMeasure {y} ≠ 0 := fun y ↦ by
    rw [q.toMeasure_apply_singleton y (measurableSet_singleton y)]
    exact hq y
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := p.toMeasure) (ν := q.toMeasure) hq'
  have hsum : (∑ y : Y, p.toMeasure.real {y} * Real.log (p.toMeasure.real {y} /
      q.toMeasure.real {y})) = realKL p q := by
    rw [realKL_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [measureReal_def, p.toMeasure_apply_singleton, q.toMeasure_apply_singleton]
  have hnonneg : 0 ≤ realKL p q :=
    realKL_nonneg fun y _ ↦ (q.mem_support_iff y).2 (hq y)
  rw [hkl]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  simp only [← measureReal_def] at *
  rw [hsum]
  exact (ENNReal.toReal_ofReal hnonneg).symm

/-- `realKL p q = 0` iff `p = q` whenever `p.support ⊆ q.support`. -/
lemma realKL_eq_zero_iff {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    realKL p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ realKL_self p⟩
  have hterm_nn : ∀ y : Y, 0 ≤ (p y).toReal * Real.log ((p y).toReal / (q y).toReal) -
      ((p y).toReal - (q y).toReal) := fun y ↦ by
    by_cases hpy : p y = 0
    · simp only [hpy, ENNReal.toReal_zero, zero_div, Real.log_zero, mul_zero, zero_sub,
        sub_neg_eq_add, zero_add]
      exact ENNReal.toReal_nonneg
    · have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos hpy (p.apply_ne_top y)
      have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlog
      rw [Real.log_div hp_pos.ne' hq_pos.ne']
      have hmul : (p y).toReal * (1 - (q y).toReal / (p y).toReal) =
          (p y).toReal - (q y).toReal := by
        field_simp [hp_pos.ne']
      nlinarith
  have hsum_eq : ∑ y : Y, ((p y).toReal * Real.log ((p y).toReal / (q y).toReal) -
      ((p y).toReal - (q y).toReal)) = 0 := by
    rw [Finset.sum_sub_distrib, ← realKL_def, h0, Finset.sum_sub_distrib,
      p.sum_toReal_eq_one, q.sum_toReal_eq_one]
    ring
  rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn y] at hsum_eq
  ext y
  have hy := hsum_eq y (Finset.mem_univ y)
  by_cases hpy : p y = 0
  · simp only [hpy, ENNReal.toReal_zero, zero_div, Real.log_zero, mul_zero, zero_sub,
      sub_neg_eq_add, zero_add] at hy
    have hqy0 : q y = 0 := by
      by_contra hne
      linarith [ENNReal.toReal_pos hne (q.apply_ne_top y)]
    rw [hpy, hqy0]
  · have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos hpy (p.apply_ne_top y)
    have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
    have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
    have hstrict : (q y).toReal / (p y).toReal = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hne
      rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlt
      rw [Real.log_div hp_pos.ne' hq_pos.ne'] at hy
      have hmul : (p y).toReal * (1 - (q y).toReal / (p y).toReal) =
          (p y).toReal - (q y).toReal := by
        field_simp [hp_pos.ne']
      nlinarith
    have heq_real : (p y).toReal = (q y).toReal := by
      rw [div_eq_one_iff_eq hp_pos.ne'] at hstrict
      exact hstrict.symm
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top y) (q.apply_ne_top y)).mp heq_real

/-- Decomposition $H(\psi \Vert q) = H(\phi \Vert q) + \sum_y (\psi(y) - \phi(y)) (-\log q(y))$
and cross-entropy / KL identity $D_{\mathrm{KL}}(\psi \Vert \phi) =
D_{\mathrm{KL}}(\psi \Vert p) - D_{\mathrm{KL}}(\phi \Vert p) + \alpha (H(\psi \Vert q) -
H(\phi \Vert q))$ when $\phi(y) = p(y) q(y)^\alpha / Z_\alpha$. -/
lemma realKL_of_ratio_pow {ψ ϕ p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0) (hq : ∀ y : Y, q y ≠ 0)
    (α Z : ℝ) (hZ : 0 < Z)
    (hϕ : ∀ y : Y, (ϕ y).toReal = (p y).toReal * (q y).toReal ^ α / Z) :
    realKL ψ ϕ = realKL ψ p - realKL ϕ p + α * (realCrossEntropy ψ q - realCrossEntropy ϕ q) := by
  have hϕ_pos : ∀ y : Y, 0 < (ϕ y).toReal := fun y ↦ by
    rw [hϕ y]
    exact div_pos (mul_pos (ENNReal.toReal_pos (hp y) (p.apply_ne_top y))
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)) α)) hZ
  have hlog_ratio : ∀ y : Y, Real.log ((ϕ y).toReal / (p y).toReal) =
      α * Real.log (q y).toReal - Real.log Z := fun y ↦ by
    have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos (hp y) (p.apply_ne_top y)
    have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
    rw [hϕ y, mul_div_assoc, mul_div_cancel_left₀ _ hp_pos.ne',
      Real.log_div (Real.rpow_pos_of_pos hq_pos α).ne' hZ.ne', Real.log_rpow hq_pos]
  have h_ident : ∀ μ : PMF Y, realKL μ ϕ =
      realKL μ p + α * realCrossEntropy μ q + Real.log Z := fun μ ↦ by
    rw [realKL_def, realKL_def, realCrossEntropy_def]
    have hsum : ∀ y : Y, (μ y).toReal * Real.log ((μ y).toReal / (ϕ y).toReal) =
        (μ y).toReal * Real.log ((μ y).toReal / (p y).toReal) +
          α * ((μ y).toReal * (-Real.log (q y).toReal)) + (μ y).toReal * Real.log Z := fun y ↦ by
      by_cases hμy : μ y = 0
      · simp [hμy]
      · have hμ_pos : 0 < (μ y).toReal := ENNReal.toReal_pos hμy (μ.apply_ne_top y)
        have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos (hp y) (p.apply_ne_top y)
        have hdiv : (μ y).toReal / (ϕ y).toReal =
            ((μ y).toReal / (p y).toReal) / ((ϕ y).toReal / (p y).toReal) := by
          field_simp [hp_pos.ne', (hϕ_pos y).ne']
        rw [hdiv, Real.log_div (div_pos hμ_pos hp_pos).ne'
          (div_pos (hϕ_pos y) hp_pos).ne', hlog_ratio y]
        ring
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      μ.sum_toReal_eq_one, one_mul]
  have h1 := h_ident ψ
  have h2 := h_ident ϕ
  rw [realKL_self] at h2
  linarith

end DiscreteKLAndCrossEntropy

/-! ### 3. Mismatched exponential tilt and KL-constrained RL solution -/

section MismatchedTiltAndRL

variable {Y : Type*} [Fintype Y]

/-- Normalizing constant $Z_\alpha = \sum_{z \in \mathcal{Y}} p(z) q(z)^\alpha$ for the
mismatched exponential tilt. -/
noncomputable def mismatchedTiltZ (q p : PMF Y) (α : ℝ) : ℝ :=
  ∑ z : Y, (p z).toReal * (q z).toReal ^ α

/-- Definitional unfolding of `mismatchedTiltZ`. -/
lemma mismatchedTiltZ_def (q p : PMF Y) (α : ℝ) :
    mismatchedTiltZ q p α = ∑ z : Y, (p z).toReal * (q z).toReal ^ α := by
  unfold mismatchedTiltZ; rfl

/-- Positivity of `mismatchedTiltZ` when `p` and `q` have full support on nonempty `Y`. -/
lemma mismatchedTiltZ_pos [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (α : ℝ) : 0 < mismatchedTiltZ q p α :=
  Finset.sum_pos (fun z _ ↦ mul_pos (ENNReal.toReal_pos (hp z) (p.apply_ne_top z))
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hq z) (q.apply_ne_top z)) α)) Finset.univ_nonempty

private lemma mismatchedTilt_weights_sum_one [Nonempty Y] {q p : PMF Y}
    (hp : ∀ y : Y, p y ≠ 0) (hq : ∀ y : Y, q y ≠ 0) (α : ℝ) :
    ∑ y : Y, ENNReal.ofReal ((p y).toReal * (q y).toReal ^ α / mismatchedTiltZ q p α) = 1 := by
  have hZ : 0 < mismatchedTiltZ q p α := mismatchedTiltZ_pos hp hq α
  have hnn : ∀ y : Y, 0 ≤ (p y).toReal * (q y).toReal ^ α / mismatchedTiltZ q p α := fun y ↦
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)) hZ.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y, ← Finset.sum_div,
    ← mismatchedTiltZ_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- The mismatched tilted distribution $T(q, p, \alpha)(y) = p(y) q(y)^\alpha / Z_\alpha$
for full-support distributions $p, q$ on a nonempty finite alphabet $Y$ and tilt parameter
$\alpha \in \mathbb{R}$. -/
noncomputable def mismatchedTilt [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (α : ℝ) : PMF Y :=
  PMF.ofFintype
    (fun y ↦ ENNReal.ofReal ((p y).toReal * (q y).toReal ^ α / mismatchedTiltZ q p α))
    (mismatchedTilt_weights_sum_one hp hq α)

/-- Extended-nonnegative pointwise mass of `mismatchedTilt`. -/
lemma mismatchedTilt_apply_ennreal [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (α : ℝ) (y : Y) :
    mismatchedTilt hp hq α y =
      ENNReal.ofReal ((p y).toReal * (q y).toReal ^ α / mismatchedTiltZ q p α) := by
  unfold mismatchedTilt
  rw [PMF.ofFintype_apply]

/-- Pointwise mass of `mismatchedTilt`. -/
@[simp, grind =]
lemma mismatchedTilt_apply [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (α : ℝ) (y : Y) :
    (mismatchedTilt hp hq α y).toReal =
      (p y).toReal * (q y).toReal ^ α / mismatchedTiltZ q p α := by
  have hZ : 0 < mismatchedTiltZ q p α := mismatchedTiltZ_pos hp hq α
  rw [mismatchedTilt_apply_ennreal,
    ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)) hZ.le)]

/-- Every symbol has positive probability under `mismatchedTilt`. -/
lemma mismatchedTilt_apply_ne_zero [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (α : ℝ) (y : Y) :
    mismatchedTilt hp hq α y ≠ 0 := by
  intro h0
  have hpos : 0 < (mismatchedTilt hp hq α y).toReal := by
    rw [mismatchedTilt_apply]
    exact div_pos (mul_pos (ENNReal.toReal_pos (hp y) (p.apply_ne_top y))
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)) α))
      (mismatchedTiltZ_pos hp hq α)
  simp [h0] at hpos

/-- Zero tilt recovers the reference distribution: $T(q, p, 0) = p$. -/
@[simp]
lemma mismatchedTilt_zero [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) :
    mismatchedTilt hp hq 0 = p := by
  have hZ0 : mismatchedTiltZ q p 0 = 1 := by
    simp [mismatchedTiltZ_def, p.sum_toReal_eq_one]
  ext y
  have heq : (mismatchedTilt hp hq 0 y).toReal = (p y).toReal := by
    simp [hZ0]
  exact (ENNReal.toReal_eq_toReal_iff' ((mismatchedTilt hp hq 0).apply_ne_top y)
    (p.apply_ne_top y)).mp heq

/-- Semigroup property of mismatched tilting (`lem:tilt-tilt`):
$T(q, T(q, p, \alpha), \beta) = T(q, p, \alpha + \beta)$. -/
lemma mismatchedTilt_add [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (α β : ℝ) :
    mismatchedTilt (mismatchedTilt_apply_ne_zero hp hq α) hq β =
      mismatchedTilt hp hq (α + β) := by
  have hZ1 : 0 < mismatchedTiltZ q p α := mismatchedTiltZ_pos hp hq α
  have hZ2 : 0 < mismatchedTiltZ q (mismatchedTilt hp hq α) β :=
    mismatchedTiltZ_pos (mismatchedTilt_apply_ne_zero hp hq α) hq β
  have hZ_rel : mismatchedTiltZ q (mismatchedTilt hp hq α) β =
      mismatchedTiltZ q p (α + β) / mismatchedTiltZ q p α := by
    rw [mismatchedTiltZ_def, mismatchedTiltZ_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hq_pos : 0 < (q z).toReal := ENNReal.toReal_pos (hq z) (q.apply_ne_top z)
    rw [mismatchedTilt_apply, div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add hq_pos]
  ext y
  have heq : (mismatchedTilt (mismatchedTilt_apply_ne_zero hp hq α) hq β y).toReal =
      (mismatchedTilt hp hq (α + β) y).toReal := by
    have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
    rw [mismatchedTilt_apply, mismatchedTilt_apply, mismatchedTilt_apply, hZ_rel]
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add hq_pos,
      div_div_div_cancel_right₀ hZ1.ne']
  exact (ENNReal.toReal_eq_toReal_iff'
    ((mismatchedTilt (mismatchedTilt_apply_ne_zero hp hq α) hq β).apply_ne_top y)
    ((mismatchedTilt hp hq (α + β)).apply_ne_top y)).mp heq

/-- The aligned family $\mathcal{T}(p, q) = \{T(q, p, \alpha) \mid \alpha \ge 0\}$ of $p$
towards $q$. -/
noncomputable def alignedFamily [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) : Set (PMF Y) :=
  {ϕ | ∃ α : ℝ, 0 ≤ α ∧ ϕ = mismatchedTilt hp hq α}

/-- Membership characterization for `alignedFamily`. -/
@[simp, grind =]
lemma mem_alignedFamily_iff [Nonempty Y] {q p : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) {ϕ : PMF Y} :
    ϕ ∈ alignedFamily hp hq ↔ ∃ α : ℝ, 0 ≤ α ∧ ϕ = mismatchedTilt hp hq α :=
  Iff.rfl

/-- Definition 2 (`definition:RL_alignment`): $\phi_\Delta$ is an optimal aligned model of $p$
towards $q$ with KL budget $\Delta \ge 0$ if $\mathrm{supp}(\phi_\Delta) \subseteq
\mathrm{supp}(p)$,
$D_{\mathrm{KL}}(\phi_\Delta \Vert p) \le \Delta$, and $\phi_\Delta$ minimizes $H(\phi \Vert q)$
over all $\phi$ satisfying $\mathrm{supp}(\phi) \subseteq \mathrm{supp}(p)$ and
$D_{\mathrm{KL}}(\phi \Vert p) \le \Delta$. -/
def IsOptimalKLAligned (p q ϕ : PMF Y) (Δ : ℝ) : Prop :=
  ϕ.support ⊆ p.support ∧ realKL ϕ p ≤ Δ ∧
    ∀ ψ : PMF Y, ψ.support ⊆ p.support → realKL ψ p ≤ Δ →
      pmfCrossEntropy ϕ q ≤ pmfCrossEntropy ψ q

/-- Unfolding characterization of `IsOptimalKLAligned`. -/
lemma isOptimalKLAligned_iff (p q ϕ : PMF Y) (Δ : ℝ) :
    IsOptimalKLAligned p q ϕ Δ ↔
      ϕ.support ⊆ p.support ∧ realKL ϕ p ≤ Δ ∧
        ∀ ψ : PMF Y, ψ.support ⊆ p.support → realKL ψ p ≤ Δ →
          pmfCrossEntropy ϕ q ≤ pmfCrossEntropy ψ q :=
  Iff.rfl

/-- Real-cross-entropy characterization of `IsOptimalKLAligned` when `q` has full support. -/
lemma isOptimalKLAligned_iff_of_fullSupport_right {p q ϕ : PMF Y}
    (hq : ∀ y : Y, q y ≠ 0) (Δ : ℝ) :
    IsOptimalKLAligned p q ϕ Δ ↔
      ϕ.support ⊆ p.support ∧ realKL ϕ p ≤ Δ ∧
        ∀ ψ : PMF Y, ψ.support ⊆ p.support → realKL ψ p ≤ Δ →
          realCrossEntropy ϕ q ≤ realCrossEntropy ψ q := by
  have hq' : ∀ μ : PMF Y, μ.support ⊆ q.support := fun μ y _ ↦ (q.mem_support_iff y).2 (hq y)
  simp only [isOptimalKLAligned_iff,
    pmfCrossEntropy_le_iff_realCrossEntropy_le (hq' ϕ) (hq' _)]

/-- Lemma 2 (`lem:almost-optimal-aligned`): if $\psi_\Delta$ satisfies
$D_{\mathrm{KL}}(\psi_\Delta \Vert p) \le \Delta$ and
$H(\psi_\Delta \Vert q) \le H(\phi_\Delta \Vert q) + \varepsilon$, where
$\phi_\Delta = T(q, p, \alpha)$ ($\alpha \ge 0$) satisfies
$D_{\mathrm{KL}}(\phi_\Delta \Vert p) = \Delta$, then
$D_{\mathrm{KL}}(\psi_\Delta \Vert \phi_\Delta) \le \alpha \varepsilon$. -/
theorem klDiv_le_of_crossEntropy_le [Nonempty Y] {p q ψ : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) {α Δ ε : ℝ} (hα : 0 ≤ α)
    (hkl_opt : realKL (mismatchedTilt hp hq α) p = Δ) (hkl_ψ : realKL ψ p ≤ Δ)
    (hce_ψ : realCrossEntropy ψ q ≤ realCrossEntropy (mismatchedTilt hp hq α) q + ε) :
    realKL ψ (mismatchedTilt hp hq α) ≤ α * ε := by
  have h_id := realKL_of_ratio_pow (ψ := ψ) (ϕ := mismatchedTilt hp hq α) hp hq α
    (mismatchedTiltZ q p α) (mismatchedTiltZ_pos hp hq α) (mismatchedTilt_apply hp hq α)
  nlinarith

/-- Lemma 1 (`lemma:solution_to_KL_RL`, Lagrangian optimality & uniqueness): for any
$\alpha > 0$, $\phi = T(q, p, \alpha)$ is the unique optimal KL-aligned model of $p$ towards $q$
at KL budget $\Delta = D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p)$. -/
theorem mismatchedTilt_isOptimalKLAligned [Nonempty Y] {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) {α : ℝ} (hα : 0 < α) :
    IsOptimalKLAligned p q (mismatchedTilt hp hq α) (realKL (mismatchedTilt hp hq α) p) ∧
      ∀ ψ : PMF Y,
        IsOptimalKLAligned p q ψ (realKL (mismatchedTilt hp hq α) p) →
          ψ = mismatchedTilt hp hq α := by
  set ϕ := mismatchedTilt hp hq α
  set Δ := realKL ϕ p
  have hϕ_supp : ∀ y : Y, ϕ y ≠ 0 := mismatchedTilt_apply_ne_zero hp hq α
  have hp_supp : ∀ μ : PMF Y, μ.support ⊆ p.support := fun μ y _ ↦ (p.mem_support_iff y).2 (hp y)
  have hq_supp : ∀ μ : PMF Y, μ.support ⊆ q.support := fun μ y _ ↦ (q.mem_support_iff y).2 (hq y)
  refine ⟨⟨hp_supp ϕ, le_rfl, fun ψ _ hψ ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · have h_id := realKL_of_ratio_pow (ψ := ψ) (ϕ := ϕ) hp hq α (mismatchedTiltZ q p α)
      (mismatchedTiltZ_pos hp hq α) (mismatchedTilt_apply hp hq α)
    have hkl_nonneg : 0 ≤ realKL ψ ϕ :=
      realKL_nonneg fun y _ ↦ (ϕ.mem_support_iff y).2 (hϕ_supp y)
    rw [pmfCrossEntropy_le_iff_realCrossEntropy_le (hq_supp ϕ) (hq_supp ψ)]
    nlinarith
  · have h_id := realKL_of_ratio_pow (ψ := ψ) (ϕ := ϕ) hp hq α (mismatchedTiltZ q p α)
      (mismatchedTiltZ_pos hp hq α) (mismatchedTilt_apply hp hq α)
    have hkl_nonneg : 0 ≤ realKL ψ ϕ :=
      realKL_nonneg fun y _ ↦ (ϕ.mem_support_iff y).2 (hϕ_supp y)
    have hce_le : realCrossEntropy ψ q ≤ realCrossEntropy ϕ q :=
      (pmfCrossEntropy_le_iff_realCrossEntropy_le (hq_supp ψ) (hq_supp ϕ)).mp
        (hψ.2.2 ϕ (hp_supp ϕ) le_rfl)
    have hkl_le : realKL ψ p ≤ Δ := hψ.2.1
    have hkl_zero : realKL ψ ϕ = 0 := by nlinarith
    exact (realKL_eq_zero_iff fun y _ ↦ (ϕ.mem_support_iff y).2 (hϕ_supp y)).mp hkl_zero

/-- At $\alpha = 0$, $p = T(q, p, 0)$ is the unique optimal KL-aligned model at $\Delta = 0$. -/
theorem ref_isOptimalKLAligned_zero (p q : PMF Y) :
    IsOptimalKLAligned p q p 0 ∧ ∀ ψ : PMF Y, IsOptimalKLAligned p q ψ 0 → ψ = p := by
  refine ⟨⟨Subset.rfl, by simp, fun ψ hsub hψ ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · have hψp : ψ = p := (realKL_eq_zero_iff hsub).mp (le_antisymm hψ (realKL_nonneg hsub))
    rw [hψp]
  · exact (realKL_eq_zero_iff hψ.1).mp (le_antisymm hψ.2.1 (realKL_nonneg hψ.1))

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of $\alpha \mapsto D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p)$ and existence of
a tilt parameter $\alpha(\Delta) \ge 0$ attaining
$D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \Delta$ whenever $0 \le \Delta < -\log p(y_{\max})$
for a unique maximizer $y_{\max}$ of $q$. -/
theorem exists_tiltParameter_of_lt_neg_log_max [Nonempty Y] {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (ymax : Y)
    (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔmax : Δ < -Real.log (p ymax).toReal) :
    ∃ α : ℝ, 0 ≤ α ∧ realKL (mismatchedTilt hp hq α) p = Δ := by
  classical
  let f : ℝ → ℝ := fun α ↦ realKL (mismatchedTilt hp hq α) p
  have hf_cont : Continuous f := by
    unfold f realKL
    refine continuous_finset_sum_real Finset.univ _ fun y _ ↦ ?_
    have hZ_cont : Continuous (fun α : ℝ ↦ mismatchedTiltZ q p α) :=
      continuous_finset_sum_real Finset.univ _ fun z _ ↦
        continuous_const.mul (continuous_const.rpow continuous_id (fun _ ↦ Or.inl
          (ENNReal.toReal_pos (hq z) (q.apply_ne_top z)).ne'))
    have hnum_cont : Continuous (fun α : ℝ ↦ (p y).toReal * (q y).toReal ^ α) :=
      continuous_const.mul (continuous_const.rpow continuous_id (fun _ ↦ Or.inl
        (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)).ne'))
    have hϕ_cont : Continuous (fun α : ℝ ↦ (mismatchedTilt hp hq α y).toReal) := by
      simp_rw [mismatchedTilt_apply]
      exact hnum_cont.div hZ_cont fun α ↦ (mismatchedTiltZ_pos hp hq α).ne'
    have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos (hp y) (p.apply_ne_top y)
    refine hϕ_cont.mul (Continuous.log (hϕ_cont.div continuous_const fun _ ↦ hp_pos.ne') fun α ↦ ?_)
    have hϕ_pos : 0 < (mismatchedTilt hp hq α y).toReal := by
      rw [mismatchedTilt_apply]
      exact div_pos (mul_pos hp_pos (Real.rpow_pos_of_pos
        (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)) α)) (mismatchedTiltZ_pos hp hq α)
    exact (div_pos hϕ_pos hp_pos).ne'
  have hf0 : f 0 = 0 := by simp [f]
  have hqmax_pos : 0 < (q ymax).toReal := ENNReal.toReal_pos (hq ymax) (q.apply_ne_top ymax)
  have hpmax_pos : 0 < (p ymax).toReal := ENNReal.toReal_pos (hp ymax) (p.apply_ne_top ymax)
  have htilt_lim : ∀ y : Y, Tendsto (fun α : ℝ ↦ (mismatchedTilt hp hq α y).toReal) atTop
      (𝓝 ((PMF.pure ymax y).toReal)) := by
    intro y
    have hZ_div : Tendsto (fun α : ℝ ↦ mismatchedTiltZ q p α / (q ymax).toReal ^ α) atTop
        (𝓝 (p ymax).toReal) := by
      have hterm : ∀ z : Y, Tendsto (fun α : ℝ ↦ ((p z).toReal * (q z).toReal ^ α) /
          (q ymax).toReal ^ α) atTop (𝓝 (if z = ymax then (p ymax).toReal else 0)) := by
        intro z
        by_cases hzy : z = ymax
        · subst hzy
          simp only [↓reduceIte]
          have hne : ∀ α : ℝ, (q z).toReal ^ α ≠ 0 := fun α ↦
            (Real.rpow_pos_of_pos hqmax_pos α).ne'
          simp_rw [mul_div_cancel_right₀ _ (hne _)]
          exact tendsto_const_nhds
        · simp only [hzy, ↓reduceIte]
          have hq_pos : 0 < (q z).toReal := ENNReal.toReal_pos (hq z) (q.apply_ne_top z)
          have hratio_lt : (q z).toReal / (q ymax).toReal < 1 :=
            (div_lt_one hqmax_pos).2 (hmax z hzy)
          have hpow : Tendsto (fun α : ℝ ↦ ((q z).toReal / (q ymax).toReal) ^ α) atTop (𝓝 0) :=
            tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_nonneg hq_pos.le hqmax_pos.le])
              hratio_lt
          have hrew : (fun α : ℝ ↦ ((p z).toReal * (q z).toReal ^ α) / (q ymax).toReal ^ α) =
              fun α : ℝ ↦ (p z).toReal * ((q z).toReal / (q ymax).toReal) ^ α := by
            ext α
            rw [mul_div_assoc, Real.div_rpow hq_pos.le hqmax_pos.le]
          rw [hrew]
          simpa using tendsto_const_nhds.mul hpow
      have hsum := tendsto_finset_sum_real Finset.univ _ _ fun z _ ↦ hterm z
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
      simpa [mismatchedTiltZ_def, Finset.sum_div] using hsum
    by_cases hy : y = ymax
    · subst hy
      simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
      have hrew : (fun α : ℝ ↦ (mismatchedTilt hp hq α y).toReal) =
          fun α : ℝ ↦ (p y).toReal / (mismatchedTiltZ q p α / (q y).toReal ^ α) := by
        ext α
        rw [mismatchedTilt_apply]
        have hne : (q y).toReal ^ α ≠ 0 := (Real.rpow_pos_of_pos hqmax_pos α).ne'
        field_simp [hne]
      rw [hrew]
      have hdiv_lim : Tendsto
          (fun α : ℝ ↦ (p y).toReal / (mismatchedTiltZ q p α / (q y).toReal ^ α))
          atTop (𝓝 ((p y).toReal / (p y).toReal)) :=
        tendsto_const_nhds.div hZ_div hpmax_pos.ne'
      rwa [div_self hpmax_pos.ne'] at hdiv_lim
    · simp only [PMF.pure_apply, hy, ↓reduceIte, ENNReal.toReal_zero]
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
      have hratio_lt : (q y).toReal / (q ymax).toReal < 1 :=
        (div_lt_one hqmax_pos).2 (hmax y hy)
      have hpow : Tendsto (fun α : ℝ ↦ ((q y).toReal / (q ymax).toReal) ^ α) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_nonneg hq_pos.le hqmax_pos.le])
          hratio_lt
      have hrew : (fun α : ℝ ↦ (mismatchedTilt hp hq α y).toReal) =
          fun α : ℝ ↦ ((p y).toReal * ((q y).toReal / (q ymax).toReal) ^ α) /
            (mismatchedTiltZ q p α / (q ymax).toReal ^ α) := by
        ext α
        rw [mismatchedTilt_apply, Real.div_rpow hq_pos.le hqmax_pos.le]
        have hne : (q ymax).toReal ^ α ≠ 0 := (Real.rpow_pos_of_pos hqmax_pos α).ne'
        field_simp [hne]
      rw [hrew]
      have hdiv_lim : Tendsto (fun α : ℝ ↦ ((p y).toReal * ((q y).toReal / (q ymax).toReal) ^ α) /
          (mismatchedTiltZ q p α / (q ymax).toReal ^ α)) atTop
          (𝓝 (((p y).toReal * 0) / (p ymax).toReal)) :=
        (tendsto_const_nhds.mul hpow).div hZ_div hpmax_pos.ne'
      simpa using hdiv_lim
  have hf_lim : Tendsto f atTop (𝓝 (-Real.log (p ymax).toReal)) := by
    have h_pure_kl : realKL (PMF.pure ymax) p = -Real.log (p ymax).toReal := by
      rw [realKL_def, Finset.sum_eq_single ymax]
      · simp [PMF.pure_apply, Real.log_inv]
      · intro z _ hzy
        simp [PMF.pure_apply, hzy]
      · intro h; exact (h (Finset.mem_univ ymax)).elim
    rw [← h_pure_kl]
    unfold f realKL
    refine tendsto_finset_sum_real Finset.univ _ _ fun y _ ↦ ?_
    have hy_lim := htilt_lim y
    by_cases hy : y = ymax
    · subst hy
      simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at hy_lim ⊢
      exact hy_lim.mul (ContinuousAt.tendsto (Real.continuousAt_log
        (div_ne_zero one_ne_zero hpmax_pos.ne')) |>.comp (hy_lim.div_const _))
    · simp only [PMF.pure_apply, hy, ↓reduceIte, ENNReal.toReal_zero] at hy_lim ⊢
      have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos (hp y) (p.apply_ne_top y)
      have hdiv_y : Tendsto (fun α : ℝ ↦ (mismatchedTilt hp hq α y).toReal / (p y).toReal)
          atTop (𝓝 0) := by
        simpa using hy_lim.div_const (p y).toReal
      have hmul_lim : Tendsto (fun α : ℝ ↦ ((mismatchedTilt hp hq α y).toReal / (p y).toReal) *
          Real.log ((mismatchedTilt hp hq α y).toReal / (p y).toReal)) atTop (𝓝 0) := by
        have h0 : Tendsto ((fun x : ℝ ↦ x * Real.log x) ∘
            fun α : ℝ ↦ (mismatchedTilt hp hq α y).toReal / (p y).toReal) atTop
            (𝓝 (0 * Real.log 0)) :=
          Real.continuous_mul_log.continuousAt.tendsto.comp hdiv_y
        simpa [Function.comp_def] using h0
      have hrew : (fun α : ℝ ↦ (mismatchedTilt hp hq α y).toReal *
          Real.log ((mismatchedTilt hp hq α y).toReal / (p y).toReal)) =
          fun α : ℝ ↦ (p y).toReal * (((mismatchedTilt hp hq α y).toReal / (p y).toReal) *
            Real.log ((mismatchedTilt hp hq α y).toReal / (p y).toReal)) := by
        ext α
        field_simp [hp_pos.ne']
      rw [hrew]
      simpa using tendsto_const_nhds.mul hmul_lim
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hf_lim.eventually (Ioi_mem_nhds hΔmax))
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hfB : Δ < f (max B 0) := hB (max B 0) (le_max_left B 0)
  have hmem : Δ ∈ Set.Icc (f 0) (f (max B 0)) := ⟨by linarith, hfB.le⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hB0 hf_cont.continuousOn hmem
  exact ⟨α, hα_mem.1, hα_eq⟩

/-- Uniqueness of the tilt parameter $\alpha \ge 0$ attaining a given KL divergence $\Delta$
whenever $q$ is non-constant on $\mathcal{Y}$. -/
theorem tiltParameter_unique [Nonempty Y] {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (hq_nc : ∃ y₁ y₂ : Y, q y₁ ≠ q y₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (heq : realKL (mismatchedTilt hp hq α₁) p = realKL (mismatchedTilt hp hq α₂) p) :
    α₁ = α₂ := by
  by_contra hne
  have h_distinct : mismatchedTilt hp hq α₁ ≠ mismatchedTilt hp hq α₂ := by
    intro h_eq
    have h_ratio : ∀ y : Y, (q y).toReal ^ (α₁ - α₂) =
        mismatchedTiltZ q p α₁ / mismatchedTiltZ q p α₂ := fun y ↦ by
      have hy := congrArg (fun μ : PMF Y ↦ (μ y).toReal) h_eq
      simp only [mismatchedTilt_apply] at hy
      have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos (hp y) (p.apply_ne_top y)
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
      have hZ1 : 0 < mismatchedTiltZ q p α₁ := mismatchedTiltZ_pos hp hq α₁
      have hZ2 : 0 < mismatchedTiltZ q p α₂ := mismatchedTiltZ_pos hp hq α₂
      rw [Real.rpow_sub hq_pos]
      field_simp [hp_pos.ne', hZ1.ne', hZ2.ne'] at hy ⊢
      linarith
    obtain ⟨y₁, y₂, hq12⟩ := hq_nc
    have hq_eq : (q y₁).toReal ^ (α₁ - α₂) = (q y₂).toReal ^ (α₁ - α₂) := by
      rw [h_ratio y₁, h_ratio y₂]
    have hq1_pos : 0 < (q y₁).toReal := ENNReal.toReal_pos (hq y₁) (q.apply_ne_top y₁)
    have hq2_pos : 0 < (q y₂).toReal := ENNReal.toReal_pos (hq y₂) (q.apply_ne_top y₂)
    have h_base := Real.rpow_left_inj hq1_pos.le hq2_pos.le (sub_ne_zero.mpr hne) |>.mp hq_eq
    exact hq12 ((ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top y₁) (q.apply_ne_top y₂)).mp h_base)
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · rw [mismatchedTilt_zero, realKL_self] at heq
    have hsub : (mismatchedTilt hp hq α₂).support ⊆ p.support := fun y _ ↦
      (p.mem_support_iff y).2 (hp y)
    have hp2 : p = mismatchedTilt hp hq α₂ := ((realKL_eq_zero_iff hsub).mp heq.symm).symm
    rw [mismatchedTilt_zero] at h_distinct
    exact h_distinct hp2
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · rw [mismatchedTilt_zero, realKL_self] at heq
      have hsub : (mismatchedTilt hp hq α₁).support ⊆ p.support := fun y _ ↦
        (p.mem_support_iff y).2 (hp y)
      have hp1 : mismatchedTilt hp hq α₁ = p := (realKL_eq_zero_iff hsub).mp heq
      rw [mismatchedTilt_zero] at h_distinct
      exact h_distinct hp1
    · have hopt2 := (mismatchedTilt_isOptimalKLAligned hp hq hα₂_pos).2 (mismatchedTilt hp hq α₁)
      have hp_supp : ∀ μ : PMF Y, μ.support ⊆ p.support := fun μ y _ ↦
        (p.mem_support_iff y).2 (hp y)
      have hq_supp : ∀ μ : PMF Y, μ.support ⊆ q.support := fun μ y _ ↦
        (q.mem_support_iff y).2 (hq y)
      have hce1 : realCrossEntropy (mismatchedTilt hp hq α₁) q ≤
          realCrossEntropy (mismatchedTilt hp hq α₂) q :=
        (pmfCrossEntropy_le_iff_realCrossEntropy_le
          (hq_supp (mismatchedTilt hp hq α₁)) (hq_supp (mismatchedTilt hp hq α₂))).mp
          ((mismatchedTilt_isOptimalKLAligned hp hq hα₁_pos).1.2.2
            (mismatchedTilt hp hq α₂) (hp_supp _) heq.symm.le)
      have hopt1_cond : IsOptimalKLAligned p q (mismatchedTilt hp hq α₁)
          (realKL (mismatchedTilt hp hq α₂) p) :=
        ⟨hp_supp _, heq.le, fun ψ hsub hψ ↦ by
          have hce2 : realCrossEntropy (mismatchedTilt hp hq α₂) q ≤ realCrossEntropy ψ q :=
            (pmfCrossEntropy_le_iff_realCrossEntropy_le
              (hq_supp (mismatchedTilt hp hq α₂)) (hq_supp ψ)).mp
              ((mismatchedTilt_isOptimalKLAligned hp hq hα₂_pos).1.2.2 ψ hsub hψ)
          exact (pmfCrossEntropy_le_iff_realCrossEntropy_le
            (hq_supp (mismatchedTilt hp hq α₁)) (hq_supp ψ)).mpr (le_trans hce1 hce2)⟩
      exact h_distinct (hopt2 hopt1_cond)

/-- Existence and uniqueness of $\alpha(\Delta) \ge 0$ solving
$D_{\mathrm{KL}}(T(q, p, \alpha(\Delta)) \Vert p) = \Delta$ for
$0 \le \Delta < -\log p(y_{\max})$. -/
theorem existsUnique_tiltParameter [Nonempty Y] {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (ymax : Y) (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔmax : Δ < -Real.log (p ymax).toReal) :
    ∃! α : ℝ, 0 ≤ α ∧ realKL (mismatchedTilt hp hq α) p = Δ := by
  obtain ⟨α, hα0, hα_eq⟩ := exists_tiltParameter_of_lt_neg_log_max hp hq ymax hmax hΔ0 hΔmax
  refine ⟨α, ⟨hα0, hα_eq⟩, fun β ⟨hβ0, hβ_eq⟩ ↦ ?_⟩
  have hq_nc : ∃ y₁ y₂ : Y, q y₁ ≠ q y₂ := by
    by_contra h_all
    push Not at h_all
    have hcard : Fintype.card Y = 1 := Fintype.card_eq_one_iff.mpr ⟨ymax, fun y ↦ by
      by_contra hne
      linarith [hmax y hne, show (q y).toReal = (q ymax).toReal by rw [h_all y ymax]]⟩
    have hp_one : (p ymax).toReal = 1 := by
      have h1 := p.sum_toReal_eq_one
      rw [Finset.sum_eq_single ymax (fun z _ hzy ↦ absurd
        (Fintype.card_le_one_iff.mp hcard.le z ymax) hzy)
        (fun h ↦ (h (Finset.mem_univ ymax)).elim)] at h1
      exact h1
    rw [hp_one, Real.log_one, neg_zero] at hΔmax
    linarith
  exact tiltParameter_unique hp hq hq_nc hβ0 hα0 (hβ_eq.trans hα_eq.symm)

/-- Existence and uniqueness of the optimal KL-constrained RL solution on
$0 \le \Delta < -\log p(y_{\max})$. -/
theorem existsUnique_optimalKLAligned [Nonempty Y] {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (ymax : Y) (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔmax : Δ < -Real.log (p ymax).toReal) :
    ∃! ϕ : PMF Y, IsOptimalKLAligned p q ϕ Δ := by
  obtain ⟨α, hα0, hα_eq⟩ := exists_tiltParameter_of_lt_neg_log_max hp hq ymax hmax hΔ0 hΔmax
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · rw [mismatchedTilt_zero, realKL_self] at hα_eq
    subst hα_eq
    exact ⟨p, ref_isOptimalKLAligned_zero p q⟩
  · rw [← hα_eq]
    exact ⟨mismatchedTilt hp hq α, mismatchedTilt_isOptimalKLAligned hp hq hα_pos⟩

/-- Lemma 1 (`lemma:solution_to_KL_RL`, `main.tex:357-376`): on $0 \le \Delta < -\log p(y_{\max})$,
there is a unique $\alpha(\Delta) \ge 0$ solving
$D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \Delta$, and $T(q, p, \alpha(\Delta))$ is the unique
optimal KL-aligned model of $p$ towards $q$ at budget $\Delta$. -/
theorem solution_to_KL_RL [Nonempty Y] {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (ymax : Y) (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔmax : Δ < -Real.log (p ymax).toReal) :
    ∃! α : ℝ, 0 ≤ α ∧ realKL (mismatchedTilt hp hq α) p = Δ ∧
      IsOptimalKLAligned p q (mismatchedTilt hp hq α) Δ ∧
      ∀ ψ : PMF Y, IsOptimalKLAligned p q ψ Δ → ψ = mismatchedTilt hp hq α := by
  obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ := existsUnique_tiltParameter hp hq ymax hmax hΔ0 hΔmax
  refine ⟨α, ⟨hα0, hα_eq, ?_⟩, fun β ⟨hβ0, hβ_eq, _⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq⟩⟩
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · rw [mismatchedTilt_zero, realKL_self] at hα_eq
    subst hα_eq
    simpa [mismatchedTilt_zero] using ref_isOptimalKLAligned_zero p q
  · rw [← hα_eq]
    exact mismatchedTilt_isOptimalKLAligned hp hq hα_pos

/-- Boundary / slack-constraint regime: when $\Delta \ge -\log p(y_{\max})$, the Dirac mass
$\delta_{y_{\max}}$ is the unique optimal KL-aligned model of $p$ towards $q$. -/
theorem pure_ymax_isOptimalKLAligned_of_ge {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (ymax : Y) (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal)
    {Δ : ℝ} (hΔ : -Real.log (p ymax).toReal ≤ Δ) :
    IsOptimalKLAligned p q (PMF.pure ymax) Δ ∧
      ∀ ψ : PMF Y, IsOptimalKLAligned p q ψ Δ → ψ = PMF.pure ymax := by
  have hp_supp : ∀ μ : PMF Y, μ.support ⊆ p.support := fun μ y _ ↦ (p.mem_support_iff y).2 (hp y)
  have hq_supp : ∀ μ : PMF Y, μ.support ⊆ q.support := fun μ y _ ↦ (q.mem_support_iff y).2 (hq y)
  have h_pure_kl : realKL (PMF.pure ymax) p = -Real.log (p ymax).toReal := by
    rw [realKL_def, Finset.sum_eq_single ymax]
    · simp [PMF.pure_apply, Real.log_inv]
    · intro z _ hzy; simp [PMF.pure_apply, hzy]
    · intro h; exact (h (Finset.mem_univ ymax)).elim
  have h_pure_ce : realCrossEntropy (PMF.pure ymax) q = -Real.log (q ymax).toReal := by
    rw [realCrossEntropy_def, Finset.sum_eq_single ymax]
    · simp [PMF.pure_apply]
    · intro z _ hzy; simp [PMF.pure_apply, hzy]
    · intro h; exact (h (Finset.mem_univ ymax)).elim
  have h_ce_ge : ∀ ψ : PMF Y, realCrossEntropy (PMF.pure ymax) q ≤ realCrossEntropy ψ q := by
    intro ψ
    rw [h_pure_ce, realCrossEntropy_def]
    have hqmax_pos : 0 < (q ymax).toReal := ENNReal.toReal_pos (hq ymax) (q.apply_ne_top ymax)
    calc -Real.log (q ymax).toReal
        = (∑ y : Y, (ψ y).toReal) * (-Real.log (q ymax).toReal) := by
          rw [ψ.sum_toReal_eq_one, one_mul]
      _ = ∑ y : Y, (ψ y).toReal * (-Real.log (q ymax).toReal) := Finset.sum_mul ..
      _ ≤ ∑ y : Y, (ψ y).toReal * (-Real.log (q y).toReal) := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rcases eq_or_ne y ymax with rfl | hne
          · exact le_rfl
          · have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
            linarith [Real.log_lt_log hq_pos (hmax y hne)]
  refine ⟨⟨hp_supp (PMF.pure ymax), h_pure_kl.le.trans hΔ, fun ψ _ _ ↦
    (pmfCrossEntropy_le_iff_realCrossEntropy_le (hq_supp (PMF.pure ymax)) (hq_supp ψ)).mpr
      (h_ce_ge ψ)⟩, fun ψ hψ ↦ ?_⟩
  have h_le : realCrossEntropy ψ q ≤ realCrossEntropy (PMF.pure ymax) q :=
    (pmfCrossEntropy_le_iff_realCrossEntropy_le (hq_supp ψ) (hq_supp (PMF.pure ymax))).mp
      (hψ.2.2 (PMF.pure ymax) (hp_supp (PMF.pure ymax)) (h_pure_kl.le.trans hΔ))
  have h_eq : realCrossEntropy ψ q = realCrossEntropy (PMF.pure ymax) q :=
    le_antisymm h_le (h_ce_ge ψ)
  rw [h_pure_ce, realCrossEntropy_def] at h_eq
  have hsum0 : ∑ y : Y, (ψ y).toReal * ((-Real.log (q y).toReal) - (-Real.log (q ymax).toReal)) =
      0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ψ.sum_toReal_eq_one, one_mul]
    linarith
  have hqmax_pos : 0 < (q ymax).toReal := ENNReal.toReal_pos (hq ymax) (q.apply_ne_top ymax)
  have hnn : ∀ y : Y, 0 ≤ (ψ y).toReal * ((-Real.log (q y).toReal) - (-Real.log (q ymax).toReal)) :=
    fun y ↦ mul_nonneg ENNReal.toReal_nonneg <| by
      rcases eq_or_ne y ymax with rfl | hne
      · simp
      · have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
        linarith [Real.log_lt_log hq_pos (hmax y hne)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y] at hsum0
  ext y
  by_cases hy : y = ymax
  · subst hy
    have h_others : ∀ z : Y, z ≠ y → ψ z = 0 := fun z hzy ↦ by
      have hz := hsum0 z (Finset.mem_univ z)
      have hq_pos : 0 < (q z).toReal := ENNReal.toReal_pos (hq z) (q.apply_ne_top z)
      have hpos_diff : 0 < (-Real.log (q z).toReal) - (-Real.log (q y).toReal) := by
        linarith [Real.log_lt_log hq_pos (hmax z hzy)]
      rcases mul_eq_zero.mp hz with hψz | hdiff0
      · by_contra hne0
        linarith [ENNReal.toReal_pos hne0 (ψ.apply_ne_top z)]
      · linarith
    have hsum1 := ψ.sum_toReal_eq_one
    rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [h_others z hzy])
      (fun h ↦ (h (Finset.mem_univ y)).elim)] at hsum1
    simp only [PMF.pure_apply, ↓reduceIte]
    exact (ENNReal.toReal_eq_toReal_iff' (ψ.apply_ne_top y) ENNReal.one_ne_top).mp
      (by simpa using hsum1)
  · have hz := hsum0 y (Finset.mem_univ y)
    have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y) (q.apply_ne_top y)
    have hpos_diff : 0 < (-Real.log (q y).toReal) - (-Real.log (q ymax).toReal) := by
      linarith [Real.log_lt_log hq_pos (hmax y hy)]
    have hψy0 : (ψ y).toReal = 0 := by
      rcases mul_eq_zero.mp hz with h0 | h0
      · exact h0
      · linarith
    simp only [PMF.pure_apply, hy, ↓reduceIte]
    by_contra hne0
    linarith [ENNReal.toReal_pos hne0 (ψ.apply_ne_top y)]

/-- Complete two-regime Lemma 1 (`lemma:solution_to_KL_RL`): for every KL budget $\Delta \ge 0$,
there is a unique optimal KL-aligned model $\phi_\Delta$, given by $T(q, p, \alpha(\Delta))$ when
$\Delta < -\log p(y_{\max})$ and by $\delta_{y_{\max}}$ when $\Delta \ge -\log p(y_{\max})$. -/
theorem solution_to_KL_RL_all_budgets [Nonempty Y] {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (ymax : Y) (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) :
    ∃! ϕ : PMF Y, IsOptimalKLAligned p q ϕ Δ ∧
      (Δ < -Real.log (p ymax).toReal →
        ∃ α : ℝ, 0 ≤ α ∧ realKL (mismatchedTilt hp hq α) p = Δ ∧ ϕ = mismatchedTilt hp hq α) ∧
      (-Real.log (p ymax).toReal ≤ Δ → ϕ = PMF.pure ymax) := by
  by_cases hlt : Δ < -Real.log (p ymax).toReal
  · obtain ⟨α, ⟨hα0, hα_eq, hopt, huniq⟩, _⟩ := solution_to_KL_RL hp hq ymax hmax hΔ0 hlt
    refine ⟨mismatchedTilt hp hq α, ⟨hopt, fun _ ↦ ⟨α, hα0, hα_eq, rfl⟩,
      fun hge ↦ absurd hlt (not_lt.mpr hge)⟩, fun ψ ⟨hψ_opt, _⟩ ↦ huniq ψ hψ_opt⟩
  · have hge : -Real.log (p ymax).toReal ≤ Δ := le_of_not_gt hlt
    obtain ⟨hopt, huniq⟩ := pure_ymax_isOptimalKLAligned_of_ge hp hq ymax hmax hge
    exact ⟨PMF.pure ymax, ⟨hopt, fun hlt' ↦ absurd hlt' hlt, fun _ ↦ rfl⟩,
      fun ψ ⟨hψ_opt, _⟩ ↦ huniq ψ hψ_opt⟩

/-- When `2 ≤ Fintype.card Y` and `ymax` is the unique maximizer of `q`, every mismatched tilt
$T(q, p, \alpha)$ ($\alpha \ge 0$) has strictly smaller KL divergence to $p$ than the boundary
threshold $-\log p(y_{\max})$. -/
theorem realKL_mismatchedTilt_lt_neg_log_max [Nonempty Y] {p q : PMF Y}
    (hY : 2 ≤ Fintype.card Y) (hp : ∀ y : Y, p y ≠ 0) (hq : ∀ y : Y, q y ≠ 0) (ymax : Y)
    (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal) {α : ℝ} (hα : 0 ≤ α) :
    realKL (mismatchedTilt hp hq α) p < -Real.log (p ymax).toReal := by
  classical
  have hex : ∃ y₀ : Y, y₀ ≠ ymax := by
    obtain ⟨y₁, y₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Y)
    by_cases h1 : y₁ = ymax
    · exact ⟨y₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨y₁, h1⟩
  obtain ⟨y₀, hy₀⟩ := hex
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [mismatchedTilt_zero, realKL_self]
    have hsub : ({ymax, y₀} : Finset Y) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair : ∑ j ∈ ({ymax, y₀} : Finset Y), (p j).toReal ≤
        ∑ j : Y, (p j).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    rw [Finset.sum_pair hy₀.symm, p.sum_toReal_eq_one] at hsum_pair
    have hp0_pos : 0 < (p y₀).toReal := ENNReal.toReal_pos (hp y₀) (p.apply_ne_top y₀)
    have hpmax_pos : 0 < (p ymax).toReal := ENNReal.toReal_pos (hp ymax) (p.apply_ne_top ymax)
    linarith [Real.log_neg hpmax_pos (by linarith : (p ymax).toReal < 1)]
  · by_contra hnot
    push Not at hnot
    have hopt_tilt := mismatchedTilt_isOptimalKLAligned hp hq hα_pos
    have hopt_pure := pure_ymax_isOptimalKLAligned_of_ge hp hq ymax hmax hnot
    have heq : PMF.pure ymax = mismatchedTilt hp hq α := hopt_tilt.2 (PMF.pure ymax) hopt_pure.1
    have hy0_eq : PMF.pure ymax y₀ = mismatchedTilt hp hq α y₀ := DFunLike.congr_fun heq y₀
    simp only [PMF.pure_apply, hy₀, ↓reduceIte] at hy0_eq
    exact mismatchedTilt_apply_ne_zero hp hq α y₀ hy0_eq.symm

/-- Characterization of the aligned family $\mathcal{T}(p, q) = \{T(q, p, \alpha) \mid
\alpha \ge 0\}$ as the set of optimal KL-aligned models over the active budget regime
$\Delta \in [0, -\log p(y_{\max}))$ (`main.tex:384-389`). -/
theorem alignedFamily_eq_optimalKLAligned_Ico [Nonempty Y] {p q : PMF Y}
    (hY : 2 ≤ Fintype.card Y) (hp : ∀ y : Y, p y ≠ 0) (hq : ∀ y : Y, q y ≠ 0) (ymax : Y)
    (hmax : ∀ y : Y, y ≠ ymax → (q y).toReal < (q ymax).toReal) :
    alignedFamily hp hq =
      {ϕ | ∃ Δ ∈ Set.Ico (0 : ℝ) (-Real.log (p ymax).toReal), IsOptimalKLAligned p q ϕ Δ} := by
  ext ϕ
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα0, rfl⟩
    refine ⟨realKL (mismatchedTilt hp hq α) p,
      ⟨realKL_nonneg fun y _ ↦ (p.mem_support_iff y).2 (hp y),
        realKL_mismatchedTilt_lt_neg_log_max hY hp hq ymax hmax hα0⟩, ?_⟩
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · rw [mismatchedTilt_zero, realKL_self]
      exact (ref_isOptimalKLAligned_zero p q).1
    · exact (mismatchedTilt_isOptimalKLAligned hp hq hα_pos).1
  · rintro ⟨Δ, ⟨hΔ0, hΔmax⟩, hopt⟩
    obtain ⟨α, hα0, hα_eq⟩ := exists_tiltParameter_of_lt_neg_log_max hp hq ymax hmax hΔ0 hΔmax
    refine ⟨α, hα0, ?_⟩
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · rw [mismatchedTilt_zero, realKL_self] at hα_eq
      subst hα_eq
      rw [mismatchedTilt_zero]
      exact (ref_isOptimalKLAligned_zero p q).2 ϕ hopt
    · rw [← hα_eq] at hopt
      exact (mismatchedTilt_isOptimalKLAligned hp hq hα_pos).2 ϕ hopt

end MismatchedTiltAndRL

/-! ### 4. Rényi cross-entropy and cumulant generating function of reward -/

section RenyiCrossEntropyAndCumulants

variable {Y : Type*} [Fintype Y]

/-- Definition 5 (Rényi cross-entropy of order $t > 0$, `main.tex:422-428`):
$H_t(p \Vert q) = \frac{1}{1 - t} \log \sum_{y \in Y} p(y) q(y)^{t - 1}$ for $t \ne 1$,
extended continuously by $H_1(p \Vert q) = H(p \Vert q)$ at $t = 1$. -/
noncomputable def renyiCrossEntropy (t : ℝ) (p q : PMF Y) : ℝ :=
  if t = 1 then realCrossEntropy p q
  else (1 / (1 - t)) * Real.log (∑ y : Y, (p y).toReal * (q y).toReal ^ (t - 1))

/-- Definitional unfolding of `renyiCrossEntropy`. -/
lemma renyiCrossEntropy_def (t : ℝ) (p q : PMF Y) :
    renyiCrossEntropy t p q =
      if t = 1 then realCrossEntropy p q
      else (1 / (1 - t)) * Real.log (∑ y : Y, (p y).toReal * (q y).toReal ^ (t - 1)) := by
  unfold renyiCrossEntropy; rfl

/-- At $t = 1$, Rényi cross-entropy recovers Shannon cross-entropy. -/
@[simp]
lemma renyiCrossEntropy_one (p q : PMF Y) :
    renyiCrossEntropy 1 p q = realCrossEntropy p q := by
  simp [renyiCrossEntropy_def]

/-- For $t \ne 1$, explicit evaluation of `renyiCrossEntropy t p q`. -/
lemma renyiCrossEntropy_of_ne_one {t : ℝ} (ht : t ≠ 1) (p q : PMF Y) :
    renyiCrossEntropy t p q =
      (1 / (1 - t)) * Real.log (∑ y : Y, (p y).toReal * (q y).toReal ^ (t - 1)) := by
  simp [renyiCrossEntropy_def, ht]

/-- Continuous extension at $t = 1$: $\lim_{t \to 1} H_t(p \Vert q) = H(p \Vert q)$
whenever $p.\mathrm{support} \subseteq q.\mathrm{support}$. -/
theorem tendsto_renyiCrossEntropy_one {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    Tendsto (fun t : ℝ ↦ renyiCrossEntropy t p q) (𝓝[≠] 1) (𝓝 (realCrossEntropy p q)) := by
  let g : ℝ → ℝ := fun t ↦ ∑ y : Y, (p y).toReal * (q y).toReal ^ (t - 1)
  have hg1 : g 1 = 1 := by
    simp [g, p.sum_toReal_eq_one]
  have hg_deriv : HasDerivAt g (∑ y : Y, (p y).toReal * Real.log (q y).toReal) 1 := by
    have hterm : ∀ y : Y, HasDerivAt (fun t : ℝ ↦ (p y).toReal * (q y).toReal ^ (t - 1))
        ((p y).toReal * Real.log (q y).toReal) 1 := by
      intro y
      by_cases hpy : p y = 0
      · simp only [hpy, ENNReal.toReal_zero, zero_mul]
        exact hasDerivAt_const 1 (0 : ℝ)
      · have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
        have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
        have hid : HasDerivAt (fun t : ℝ ↦ t - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
        have hrpow := HasDerivAt.const_rpow hq_pos hid
        simp only [sub_self, Real.rpow_zero, mul_one] at hrpow
        exact hrpow.const_mul (p y).toReal
    exact hasDerivAt_finset_sum_real Finset.univ _ _ 1 fun y _ ↦ hterm y
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (g t))
      (∑ y : Y, (p y).toReal * Real.log (q y).toReal) 1 := by
    have hd := hg_deriv.log (by simp [hg1])
    rwa [hg1, div_one] at hd
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hlog_deriv
  have hrew : Tendsto (fun t : ℝ ↦ (1 / (1 - t)) * Real.log (g t)) (𝓝[≠] 1)
      (𝓝 (-(∑ y : Y, (p y).toReal * Real.log (q y).toReal))) := by
    have hneg := hslope.neg
    have heq : (fun t : ℝ ↦ -(t⁻¹ • (Real.log (g (1 + t)) - Real.log (g 1)))) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ (1 / (1 - (1 + t))) * Real.log (g (1 + t)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [hg1, Real.log_one, sub_zero, smul_eq_mul]
      have : 1 - (1 + t) = -t := by ring
      rw [this]
      field_simp [ht]
    have h0 := (Filter.tendsto_congr' heq).mp hneg
    have hshift : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[≠] 1) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hsub0 : Tendsto (fun t : ℝ ↦ t - 1) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          (continuous_id.sub continuous_const).continuousAt.tendsto
        rw [sub_self] at hsub0
        exact hsub0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 1)
        exact sub_ne_zero.mpr ht
    have hcomp := h0.comp hshift
    have heq2 : ((fun t : ℝ ↦ (1 / (1 - (1 + t))) * Real.log (g (1 + t))) ∘ fun t : ℝ ↦ t - 1) =
        fun t : ℝ ↦ (1 / (1 - t)) * Real.log (g t) := by
      ext t
      simp only [Function.comp_def, add_sub_cancel, sub_add_cancel_left]
      ring
    rwa [heq2] at hcomp
  rw [expected_log_eq_neg_realCrossEntropy, neg_neg] at hrew
  refine Filter.Tendsto.congr' ?_ hrew
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 1)
  exact (renyiCrossEntropy_of_ne_one ht p q).symm

/-- Scaled cumulant generating function of the reward under distribution $\phi$
(`lem:cumulant-general`, `main.tex:430-436`):
$E_\rho(\phi, q) = \frac{1}{\rho} \log \mathbb{E}_{y \sim \phi}[q(y)^\rho]$ for $\rho > 0$,
extended continuously by $E_0(\phi, q) = -H(\phi \Vert q)$ at $\rho = 0$. -/
noncomputable def rewardCumulant (ρ : ℝ) (ϕ q : PMF Y) : ℝ :=
  if ρ = 0 then -realCrossEntropy ϕ q
  else (1 / ρ) * Real.log (∑ y : Y, (ϕ y).toReal * (q y).toReal ^ ρ)

/-- Definitional unfolding of `rewardCumulant`. -/
lemma rewardCumulant_def (ρ : ℝ) (ϕ q : PMF Y) :
    rewardCumulant ρ ϕ q =
      if ρ = 0 then -realCrossEntropy ϕ q
      else (1 / ρ) * Real.log (∑ y : Y, (ϕ y).toReal * (q y).toReal ^ ρ) := by
  unfold rewardCumulant; rfl

/-- At $\rho = 0$, `rewardCumulant 0 ϕ q = -realCrossEntropy ϕ q` (`main.tex:461`). -/
@[simp]
lemma rewardCumulant_zero (ϕ q : PMF Y) :
    rewardCumulant 0 ϕ q = -realCrossEntropy ϕ q := by
  simp [rewardCumulant_def]

/-- Lemma 3 (`lem:cumulant-general`): for all $\rho \ge 0$,
$E_\rho(\phi_\Delta, q) = -H_{1 + \rho}(\phi_\Delta \Vert q)$. -/
theorem rewardCumulant_eq_neg_renyiCrossEntropy {ρ : ℝ} (hρ : 0 ≤ ρ) (ϕ q : PMF Y) :
    rewardCumulant ρ ϕ q = -renyiCrossEntropy (1 + ρ) ϕ q := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp
  · have h1ρ : 1 + ρ ≠ 1 := by linarith
    simp only [rewardCumulant_def, hρ_pos.ne', ↓reduceIte, renyiCrossEntropy_of_ne_one h1ρ]
    have h1 : 1 - (1 + ρ) = -ρ := by ring
    have h2 : 1 + ρ - 1 = ρ := by ring
    rw [h1, h2]
    ring

end RenyiCrossEntropyAndCumulants

end Papers.arxiv_2404_01730
