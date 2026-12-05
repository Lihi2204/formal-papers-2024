module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_08831.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Majority-of-Three Learners, Pointwise Mistake Partitions, and Optimality Conjecture

Definitions, Fubini expectation-swap identities, dyadic and high-probability error-region
partitions, almost-sure total-probability decompositions, and the open high-probability optimality
conjecture for Majority-of-Three empirical risk minimization under standard Lean axioms:

1. **Majority vote, Majority-of-Three, and Simon's prefix Majority-of-Three**: $k$-fold majority
   vote `majorityVote`, three-way majority vote `maj3`, disjoint-sample Majority-of-Three
   `majOfThree`, Simon's nested-prefix variant `simonMajOfThree`, pairwise joint-error union
   bounds, and measurability/integrability of Majority-of-Three generalization error.
2. **Pointwise sample mistake probability, Fubini swaps, and error partitions**: pointwise mistake
   probability $p_x(n, f^\star, P)$, Fubini identities relating expected single and joint PAC
   errors under any finite measure $Q$ to $\int p_x\,dQ$ and $\int p_x^2\,dQ$, the dyadic
   partition $(R_i)_{i \ge 1}$ for the in-expectation bound, the $\delta$-scaled partition
   $(R_i)_{i \ge 1}$ for the high-probability bound, and the almost-sure total-probability
   expansion of joint PAC error across $(R_i)_{i \ge 1}$.
3. **High-probability optimality conjecture**: universe-polymorphic formalization of
   `MajorityOfThreeOptimalConjecture.{u}` over arbitrary measurable instance spaces
   `(X : Type u)`.

## Main declarations

- `Papers.arxiv_2403_08831.majorityVote`, `Papers.arxiv_2403_08831.maj3`,
  `Papers.arxiv_2403_08831.majOfThree`, `Papers.arxiv_2403_08831.simonMajOfThree`,
  `Papers.arxiv_2403_08831.pacError_maj3_le_add_jointPacError`,
  `Papers.arxiv_2403_08831.pacError_majOfThree_le`,
  `Papers.arxiv_2403_08831.pacError_simonMajOfThree_le`: majority voting learners and pairwise
  joint-error bounds.
- `Papers.arxiv_2403_08831.pointwiseErrorProb`,
  `Papers.arxiv_2403_08831.IsERM.integral_pacError_eq_integral_pointwiseErrorProb`,
  `Papers.arxiv_2403_08831.IsERM.integral_jointPacError_eq_integral_pointwiseErrorProb_sq`,
  `Papers.arxiv_2403_08831.dyadicErrorRegion`,
  `Papers.arxiv_2403_08831.highProbErrorRegion`,
  `Papers.arxiv_2403_08831.IsERM.ae_jointPacError_eq_add_tsum_highProbErrorRegion`: pointwise
  mistake probabilities, Fubini swaps, error partitions, and almost-sure total-probability
  decomposition.
- `Papers.arxiv_2403_08831.MajorityOfThreeOptimalConjecture`: open high-probability optimality
  conjecture for Majority-of-Three.

## Source correspondence

- `\label{notationsection}` (`intro.tex:46, 76-84, 89, 135-138`): `majorityVote`, `maj3`,
  `majOfThree`, `simonMajOfThree`, `MajorityOfThreeOptimalConjecture`.
- `\label{expectationupperboundsection}` (`expectationbound.tex:6-16, 35-37, 59-68, 83`) and
  `appendixA3.tex:79, 110`: `pointwiseErrorProb`, `dyadicErrorRegion`,
  `pacError_maj3_le_add_jointPacError`, `IsERM.integral_pacError_eq_integral_pointwiseErrorProb`,
  `IsERM.integral_jointPacError_eq_integral_pointwiseErrorProb_sq`,
  `IsERM.integral_pointwiseErrorProb_sq_eq_tsum_dyadicErrorRegion`.
- `\label{sec:highprobability}` (`highprobbound5.tex:49-61`): `highProbErrorRegion`,
  `iUnion_highProbErrorRegion_eq`, `IsERM.ae_jointPacError_eq_add_tsum_highProbErrorRegion`.

## Formalization Notes

- In `highprobbound5.tex:58-61` (`arXiv:2403.08831v1`), the law-of-total-probability expansion of
  $\Pr_{X \sim P}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge \widehat{f}_{S_2}(X) \ne f^\star(X)]$
  over $R_1 \cup \bigcup_{i \ge 2} R_i = \{x : p_x > 0\}$ omits the zero-rate region
  $R_0 := \{x : p_x = 0\}$. For an arbitrary ERM $\widehat{f}$, a fixed pair $(S_1, S_2)$ in a
  $P^n \times P^n$-null set could err on $R_0$; however, by Tonelli's theorem
  $\mathbb{E}_{S_1, S_2}[P(R_0 \cap \{x : \widehat{f}_{S_1}(x) \ne f^\star(x) \wedge
  \widehat{f}_{S_2}(x) \ne f^\star(x)\})] = \int_{R_0} p_x^2\,dP = 0$, so the $R_0$ contribution
  vanishes almost surely over $(S_1, S_2) \sim P^n \times P^n$
  (`IsERM.ae_jointPacError_eq_add_tsum_highProbErrorRegion`).
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Majority Vote, Majority-of-Three, and Simon's Prefix Majority-of-Three -/

section MajorityLearners
variable {X : Type*}

/-- Majority vote $\mathrm{Maj}(f_1, \dots, f_k)(x) := \mathbf{1}\{\sum_{i=1}^k f_i(x) > k / 2\}$
of $k$ binary hypotheses $f_1, \dots, f_k : \mathcal{X} \to \mathrm{Bool}$. -/
def majorityVote {k : ℕ} (f : Fin k → X → Bool) (x : X) : Bool :=
  decide (k < 2 * (Finset.univ.filter fun i : Fin k ↦ f i x = true).card)

theorem majorityVote_def {k : ℕ} (f : Fin k → X → Bool) (x : X) :
    majorityVote f x =
      decide (k < 2 * (Finset.univ.filter fun i : Fin k ↦ f i x = true).card) := by rfl

/-- Three-way majority vote $\mathrm{Maj}(f_1, f_2, f_3)(x)$ of three binary functions
$f_1, f_2, f_3 : \mathcal{X} \to \mathrm{Bool}$. -/
def maj3 (f₁ f₂ f₃ : X → Bool) (x : X) : Bool :=
  (f₁ x && f₂ x) || (f₁ x && f₃ x) || (f₂ x && f₃ x)

theorem maj3_def (f₁ f₂ f₃ : X → Bool) (x : X) :
    maj3 f₁ f₂ f₃ x = ((f₁ x && f₂ x) || (f₁ x && f₃ x) || (f₂ x && f₃ x)) := by rfl

private lemma maj3_bool_eq_decide (b₁ b₂ b₃ : Bool) :
    ((b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)) =
      decide (3 < 2 * (Finset.univ.filter fun i : Fin 3 ↦ ![b₁, b₂, b₃] i = true).card) := by
  revert b₁ b₂ b₃; decide

/-- `maj3 f₁ f₂ f₃` coincides with the $3$-fold majority vote `majorityVote ![f₁, f₂, f₃]`. -/
theorem maj3_eq_majorityVote (f₁ f₂ f₃ : X → Bool) (x : X) :
    maj3 f₁ f₂ f₃ x = majorityVote ![f₁, f₂, f₃] x := by
  rw [maj3_def, majorityVote_def, maj3_bool_eq_decide (f₁ x) (f₂ x) (f₃ x)]
  have hpred : (fun i : Fin 3 ↦ ![f₁ x, f₂ x, f₃ x] i = true) =
      (fun i : Fin 3 ↦ ![f₁, f₂, f₃] i x = true) := by ext i; fin_cases i <;> rfl
  simp only [hpred]

private lemma maj3_bool_eq_iff (b₁ b₂ b₃ b : Bool) :
    ((b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)) = b ↔
      (b₁ = b ∧ b₂ = b) ∨ (b₁ = b ∧ b₃ = b) ∨ (b₂ = b ∧ b₃ = b) := by
  revert b₁ b₂ b₃ b; decide

/-- `maj3 f₁ f₂ f₃ x` equals $b$ iff at least two of $f_1(x), f_2(x), f_3(x)$ equal $b$. -/
theorem maj3_eq_iff {f₁ f₂ f₃ : X → Bool} {x : X} {b : Bool} :
    maj3 f₁ f₂ f₃ x = b ↔
      (f₁ x = b ∧ f₂ x = b) ∨ (f₁ x = b ∧ f₃ x = b) ∨ (f₂ x = b ∧ f₃ x = b) := by
  rw [maj3_def]; exact maj3_bool_eq_iff (f₁ x) (f₂ x) (f₃ x) b

private lemma maj3_bool_ne_iff (b₁ b₂ b₃ b : Bool) :
    ((b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)) ≠ b ↔
      (b₁ ≠ b ∧ b₂ ≠ b) ∨ (b₁ ≠ b ∧ b₃ ≠ b) ∨ (b₂ ≠ b ∧ b₃ ≠ b) := by
  revert b₁ b₂ b₃ b; decide

/-- The three-way majority vote $\mathrm{Maj}(f_1, f_2, f_3)(x)$ errs against $f^\star(x)$ if and
only if at least two of $f_1, f_2, f_3$ err on $x$. -/
theorem maj3_ne_iff {f₁ f₂ f₃ f_star : X → Bool} {x : X} :
    maj3 f₁ f₂ f₃ x ≠ f_star x ↔
      (f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x) ∨
        (f₁ x ≠ f_star x ∧ f₃ x ≠ f_star x) ∨
        (f₂ x ≠ f_star x ∧ f₃ x ≠ f_star x) := by
  rw [maj3_def]; exact maj3_bool_ne_iff (f₁ x) (f₂ x) (f₃ x) (f_star x)

/-- Majority-of-Three hypothesis $\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2},
\widehat{f}_{S_3})$ formed by running the learner $\widehat{f}$ on three disjoint training samples
$S_1, S_2, S_3$ of size $n$ and taking their majority vote. -/
def majOfThree (f_hat : Learner X) (f_star : X → Bool) {n : ℕ} (S₁ S₂ S₃ : Fin n → X) :
    X → Bool :=
  maj3 (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star S₂) (learnedFun f_hat f_star S₃)

theorem majOfThree_def (f_hat : Learner X) (f_star : X → Bool) {n : ℕ} (S₁ S₂ S₃ : Fin n → X) :
    majOfThree f_hat f_star S₁ S₂ S₃ =
      maj3 (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star S₂)
        (learnedFun f_hat f_star S₃) := by rfl

@[simp, grind =] theorem majOfThree_apply (f_hat : Learner X) (f_star : X → Bool) {n : ℕ}
    (S₁ S₂ S₃ : Fin n → X) (x : X) :
    majOfThree f_hat f_star S₁ S₂ S₃ x =
      maj3 (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star S₂)
        (learnedFun f_hat f_star S₃) x := by rfl

/-- Simon's prefix Majority-of-Three hypothesis
$\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{(S_1, S_2)}, \widehat{f}_{(S_1, S_2, S_3)})$ trained
on nested sample prefixes $S_1$, $(S_1, S_2)$, and $(S_1, S_2, S_3)$. -/
def simonMajOfThree (f_hat : Learner X) (f_star : X → Bool) {n : ℕ} (S₁ S₂ S₃ : Fin n → X) :
    X → Bool :=
  maj3 (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star (appendSample S₁ S₂))
    (learnedFun f_hat f_star (appendSample3 S₁ S₂ S₃))

theorem simonMajOfThree_def (f_hat : Learner X) (f_star : X → Bool) {n : ℕ}
    (S₁ S₂ S₃ : Fin n → X) :
    simonMajOfThree f_hat f_star S₁ S₂ S₃ =
      maj3 (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star (appendSample S₁ S₂))
        (learnedFun f_hat f_star (appendSample3 S₁ S₂ S₃)) := by rfl

@[simp, grind =] theorem simonMajOfThree_apply (f_hat : Learner X) (f_star : X → Bool) {n : ℕ}
    (S₁ S₂ S₃ : Fin n → X) (x : X) :
    simonMajOfThree f_hat f_star S₁ S₂ S₃ x =
      maj3 (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star (appendSample S₁ S₂))
        (learnedFun f_hat f_star (appendSample3 S₁ S₂ S₃)) x := by rfl

variable [MeasurableSpace X]

/-- Pairwise union bound for the PAC error of a three-way majority vote:
$\mathrm{err}_P(\mathrm{Maj}(f_1, f_2, f_3)) \le \sum_{1 \le i < j \le 3}
\Pr_{X \sim P}[f_i(X) \ne f^\star(X) \wedge f_j(X) \ne f^\star(X)]$. -/
theorem pacError_maj3_le_add_jointPacError (P : Measure X) (f_star f₁ f₂ f₃ : X → Bool) :
    pacError P f_star (maj3 f₁ f₂ f₃) ≤
      jointPacError P f_star f₁ f₂ + jointPacError P f_star f₁ f₃ +
        jointPacError P f_star f₂ f₃ := by
  have hset : {x | maj3 f₁ f₂ f₃ x ≠ f_star x} =
      ({x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x} ∪ {x | f₁ x ≠ f_star x ∧ f₃ x ≠ f_star x}) ∪
        {x | f₂ x ≠ f_star x ∧ f₃ x ≠ f_star x} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_union, maj3_ne_iff, or_assoc]
  rw [pacError_def, hset, jointPacError_def, jointPacError_def, jointPacError_def]
  have h1 := measureReal_union_le
    ({x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x} ∪ {x | f₁ x ≠ f_star x ∧ f₃ x ≠ f_star x})
    {x | f₂ x ≠ f_star x ∧ f₃ x ≠ f_star x} (μ := P)
  have h2 := measureReal_union_le
    {x | f₁ x ≠ f_star x ∧ f₂ x ≠ f_star x}
    {x | f₁ x ≠ f_star x ∧ f₃ x ≠ f_star x} (μ := P)
  linarith

/-- Pairwise joint-error bound for `majOfThree`. -/
theorem pacError_majOfThree_le (P : Measure X) (f_hat : Learner X)
    (f_star : X → Bool) {n : ℕ} (S₁ S₂ S₃ : Fin n → X) :
    pacError P f_star (majOfThree f_hat f_star S₁ S₂ S₃) ≤
      jointPacError P f_star (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star S₂) +
        jointPacError P f_star (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star S₃) +
        jointPacError P f_star (learnedFun f_hat f_star S₂) (learnedFun f_hat f_star S₃) := by
  rw [majOfThree_def]; exact pacError_maj3_le_add_jointPacError P f_star _ _ _

/-- Pairwise joint-error bound for `simonMajOfThree`. -/
theorem pacError_simonMajOfThree_le (P : Measure X) (f_hat : Learner X)
    (f_star : X → Bool) {n : ℕ} (S₁ S₂ S₃ : Fin n → X) :
    pacError P f_star (simonMajOfThree f_hat f_star S₁ S₂ S₃) ≤
      jointPacError P f_star (learnedFun f_hat f_star S₁)
          (learnedFun f_hat f_star (appendSample S₁ S₂)) +
        jointPacError P f_star (learnedFun f_hat f_star S₁)
          (learnedFun f_hat f_star (appendSample3 S₁ S₂ S₃)) +
        jointPacError P f_star (learnedFun f_hat f_star (appendSample S₁ S₂))
          (learnedFun f_hat f_star (appendSample3 S₁ S₂ S₃)) := by
  rw [simonMajOfThree_def]; exact pacError_maj3_le_add_jointPacError P f_star _ _ _

/-- Measurability of $(S_1, S_2, S_3) \mapsto \mathrm{err}_Q(\mathrm{majOfThree}\;\widehat{f}\;
f^\star\;S_1 S_2 S_3)$ under any finite measure $Q$. -/
theorem IsERM.measurable_pacError_majOfThree {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (Q : Measure X) [IsFiniteMeasure Q] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) (n : ℕ) :
    Measurable fun S : (Fin n → X) × (Fin n → X) × (Fin n → X) ↦
      pacError Q f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) := by
  let M₁ : Set (((Fin n → X) × (Fin n → X) × (Fin n → X)) × X) :=
    {q | learnedFun f_hat f_star q.1.1 q.2 ≠ f_star q.2}
  let M₂ : Set (((Fin n → X) × (Fin n → X) × (Fin n → X)) × X) :=
    {q | learnedFun f_hat f_star q.1.2.1 q.2 ≠ f_star q.2}
  let M₃ : Set (((Fin n → X) × (Fin n → X) × (Fin n → X)) × X) :=
    {q | learnedFun f_hat f_star q.1.2.2 q.2 ≠ f_star q.2}
  have hM₁ : MeasurableSet M₁ := (h.measurableSet_mistake_prod hf n).preimage
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hM₂ : MeasurableSet M₂ := (h.measurableSet_mistake_prod hf n).preimage
    (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
  have hM₃ : MeasurableSet M₃ := (h.measurableSet_mistake_prod hf n).preimage
    (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
  have hset : MeasurableSet
      {q : ((Fin n → X) × (Fin n → X) × (Fin n → X)) × X |
        majOfThree f_hat f_star q.1.1 q.1.2.1 q.1.2.2 q.2 ≠ f_star q.2} := by
    have heq : {q : ((Fin n → X) × (Fin n → X) × (Fin n → X)) × X |
        majOfThree f_hat f_star q.1.1 q.1.2.1 q.1.2.2 q.2 ≠ f_star q.2} =
        (M₁ ∩ M₂) ∪ (M₁ ∩ M₃) ∪ (M₂ ∩ M₃) := by
      ext q
      simp only [Set.mem_ofPred_eq, majOfThree_apply, maj3_ne_iff, mem_union, mem_inter_iff,
        M₁, M₂, M₃, or_assoc]
    rw [heq]
    exact ((hM₁.inter hM₂).union (hM₁.inter hM₃)).union (hM₂.inter hM₃)
  have hfun : (fun S : (Fin n → X) × (Fin n → X) × (Fin n → X) ↦
      pacError Q f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2)) =
      fun S ↦ (Q (Prod.mk S ⁻¹' {q |
        majOfThree f_hat f_star q.1.1 q.1.2.1 q.1.2.2 q.2 ≠ f_star q.2})).toReal := by
    ext S; rw [pacError_def]; rfl
  rw [hfun]
  exact (measurable_measure_prodMk_left hset).ennreal_toReal

/-- Measurability of $(S_1, S_2, S_3) \mapsto \mathrm{err}_Q(\mathrm{simonMajOfThree}\;\widehat{f}
\;f^\star\;S_1 S_2 S_3)$ under any finite measure $Q$. -/
theorem IsERM.measurable_pacError_simonMajOfThree {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (Q : Measure X) [IsFiniteMeasure Q] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) (n : ℕ) :
    Measurable fun S : (Fin n → X) × (Fin n → X) × (Fin n → X) ↦
      pacError Q f_star (simonMajOfThree f_hat f_star S.1 S.2.1 S.2.2) := by
  let M₁ : Set (((Fin n → X) × (Fin n → X) × (Fin n → X)) × X) :=
    {q | learnedFun f_hat f_star q.1.1 q.2 ≠ f_star q.2}
  let M₂ : Set (((Fin n → X) × (Fin n → X) × (Fin n → X)) × X) :=
    {q | learnedFun f_hat f_star (appendSample q.1.1 q.1.2.1) q.2 ≠ f_star q.2}
  let M₃ : Set (((Fin n → X) × (Fin n → X) × (Fin n → X)) × X) :=
    {q | learnedFun f_hat f_star (appendSample3 q.1.1 q.1.2.1 q.1.2.2) q.2 ≠ f_star q.2}
  have hM₁ : MeasurableSet M₁ := (h.measurableSet_mistake_prod hf n).preimage
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hM₂ : MeasurableSet M₂ := (h.measurableSet_mistake_prod hf (n + n)).preimage
    ((((measurable_appendSample n n).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).comp measurable_fst)))).prodMk measurable_snd)
  have hM₃ : MeasurableSet M₃ := (h.measurableSet_mistake_prod hf (n + n + n)).preimage
    (((measurable_appendSample3 n n n).comp measurable_fst).prodMk measurable_snd)
  have hset : MeasurableSet
      {q : ((Fin n → X) × (Fin n → X) × (Fin n → X)) × X |
        simonMajOfThree f_hat f_star q.1.1 q.1.2.1 q.1.2.2 q.2 ≠ f_star q.2} := by
    have heq : {q : ((Fin n → X) × (Fin n → X) × (Fin n → X)) × X |
        simonMajOfThree f_hat f_star q.1.1 q.1.2.1 q.1.2.2 q.2 ≠ f_star q.2} =
        (M₁ ∩ M₂) ∪ (M₁ ∩ M₃) ∪ (M₂ ∩ M₃) := by
      ext q
      simp only [Set.mem_ofPred_eq, simonMajOfThree_apply, maj3_ne_iff, mem_union, mem_inter_iff,
        M₁, M₂, M₃, or_assoc]
    rw [heq]
    exact ((hM₁.inter hM₂).union (hM₁.inter hM₃)).union (hM₂.inter hM₃)
  have hfun : (fun S : (Fin n → X) × (Fin n → X) × (Fin n → X) ↦
      pacError Q f_star (simonMajOfThree f_hat f_star S.1 S.2.1 S.2.2)) =
      fun S ↦ (Q (Prod.mk S ⁻¹' {q |
        simonMajOfThree f_hat f_star q.1.1 q.1.2.1 q.1.2.2 q.2 ≠ f_star q.2})).toReal := by
    ext S; rw [pacError_def]; rfl
  rw [hfun]
  exact (measurable_measure_prodMk_left hset).ennreal_toReal

/-- Integrability of Majority-of-Three generalization error over
$(S_1, S_2, S_3) \sim P^n \times (P^n \times P^n)$. -/
theorem IsERM.integrable_pacError_majOfThree {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) :
    Integrable (fun S : (Fin n → X) × (Fin n → X) × (Fin n → X) ↦
      pacError Q f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2))
      ((iidSampleMeasure P n).prod ((iidSampleMeasure P n).prod (iidSampleMeasure P n))) := by
  refine Integrable.of_bound (h.measurable_pacError_majOfThree Q hf n).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun S ↦ by
    rw [Real.norm_of_nonneg (pacError_nonneg Q f_star _)]
    exact pacError_le_one Q f_star _

end MajorityLearners

/-! ### 2. Pointwise Sample Mistake Probability, Fubini Swaps, and Error Partitions -/

section PointwiseErrorAndPartitions
variable {X : Type*} [MeasurableSpace X]

/-- Pointwise sample mistake probability
$p_x(n, f^\star, P) := \Pr_{S \sim P^n}[\widehat{f}_S(x) \ne f^\star(x)]$ that the learned
hypothesis $\widehat{f}_S$ errs on a point $x \in \mathcal{X}$. -/
def pointwiseErrorProb (P : Measure X) (f_hat : Learner X) (f_star : X → Bool) (n : ℕ)
    (x : X) : ℝ :=
  (iidSampleMeasure P n).real {S : Fin n → X | learnedFun f_hat f_star S x ≠ f_star x}

theorem pointwiseErrorProb_def (P : Measure X) (f_hat : Learner X) (f_star : X → Bool) (n : ℕ)
    (x : X) :
    pointwiseErrorProb P f_hat f_star n x =
      (iidSampleMeasure P n).real {S : Fin n → X | learnedFun f_hat f_star S x ≠ f_star x} := by
  rfl

theorem pointwiseErrorProb_nonneg (P : Measure X) (f_hat : Learner X) (f_star : X → Bool)
    (n : ℕ) (x : X) : 0 ≤ pointwiseErrorProb P f_hat f_star n x := measureReal_nonneg

theorem pointwiseErrorProb_le_one (P : Measure X) [IsProbabilityMeasure P] (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) (x : X) : pointwiseErrorProb P f_hat f_star n x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Measurability of $x \mapsto p_x(n, f^\star, P)$ for an ERM learner under a probability measure
$P$. -/
theorem IsERM.measurable_pointwiseErrorProb {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) (n : ℕ) : Measurable (pointwiseErrorProb P f_hat f_star n) := by
  have hfun : pointwiseErrorProb P f_hat f_star n =
      fun x : X ↦ ((iidSampleMeasure P n)
        ((fun S : Fin n → X ↦ (S, x)) ⁻¹' {p : (Fin n → X) × X |
          learnedFun f_hat f_star p.1 p.2 ≠ f_star p.2})).toReal := by
    ext x; rw [pointwiseErrorProb_def]; rfl
  rw [hfun]
  exact (measurable_measure_prodMk_right (h.measurableSet_mistake_prod hf n)).ennreal_toReal

/-- Integrability of $S \mapsto \mathrm{err}_Q(\widehat{f}_S)$ over $S \sim P^n$ for any finite
measure $Q$. -/
theorem IsERM.integrable_pacError {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P Q : Measure X) [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) :
    Integrable (fun S : Fin n → X ↦ pacError Q f_star (learnedFun f_hat f_star S))
      (iidSampleMeasure P n) := by
  refine Integrable.of_bound (h.measurable_pacError Q hf n).aestronglyMeasurable (Q.real univ) ?_
  exact Filter.Eventually.of_forall fun S ↦ by
    rw [Real.norm_of_nonneg (pacError_nonneg Q f_star _), pacError_def]
    exact measureReal_mono (Set.subset_univ _)

/-- Integrability of $(S_1, S_2) \mapsto \Pr_{X \sim Q}[\widehat{f}_{S_1}(X) \ne f^\star(X)
\wedge \widehat{f}_{S_2}(X) \ne f^\star(X)]$ over $(S_1, S_2) \sim P^n \times P^m$ for any finite
measure $Q$. -/
theorem IsERM.integrable_jointPacError {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P Q : Measure X) [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n m : ℕ) :
    Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
      jointPacError Q f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2))
      ((iidSampleMeasure P n).prod (iidSampleMeasure P m)) := by
  refine Integrable.of_bound (h.measurable_jointPacError Q hf n m).aestronglyMeasurable
    (Q.real univ) ?_
  exact Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (jointPacError_nonneg Q f_star _ _), jointPacError_def]
    exact measureReal_mono (Set.subset_univ _)

/-- **Fubini Identity for Single-Hypothesis PAC Error**: for any probability measure $P$ and any
finite measure $Q$ on $\mathcal{X}$ (in particular $P$, `cond P R`, or `P.restrict R`),
$$\int_{S \sim P^n} \mathrm{err}_Q(\widehat{f}_S)\,d P^n = \int_x p_x(n, f^\star, P)\,dQ.$$ -/
theorem IsERM.integral_pacError_eq_integral_pointwiseErrorProb {ℱ : Set (X → Bool)}
    {f_hat : Learner X} (h : IsERM ℱ f_hat) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) :
    ∫ S, pacError Q f_star (learnedFun f_hat f_star S) ∂(iidSampleMeasure P n) =
      ∫ x, pointwiseErrorProb P f_hat f_star n x ∂Q := by
  let E : Set ((Fin n → X) × X) := {p | learnedFun f_hat f_star p.1 p.2 ≠ f_star p.2}
  have hE : MeasurableSet E := h.measurableSet_mistake_prod hf n
  let g : (Fin n → X) × X → ℝ := E.indicator 1
  have hg_int : Integrable g ((iidSampleMeasure P n).prod Q) :=
    (integrable_const (1 : ℝ)).indicator hE
  have h1 : ∀ S : Fin n → X,
      ∫ x, g (S, x) ∂Q = pacError Q f_star (learnedFun f_hat f_star S) := fun S ↦ by
    have hslice : (fun x : X ↦ g (S, x)) =
        {x : X | learnedFun f_hat f_star S x ≠ f_star x}.indicator 1 := by
      ext x; simp [g, E, Set.indicator]
    rw [hslice, integral_indicator_one (h.measurableSet_mistake_point hf S), pacError_def]
  have h2 : ∀ x : X, ∫ S, g (S, x) ∂(iidSampleMeasure P n) =
      pointwiseErrorProb P f_hat f_star n x := fun x ↦ by
    have hslice : (fun S : Fin n → X ↦ g (S, x)) =
        {S : Fin n → X | learnedFun f_hat f_star S x ≠ f_star x}.indicator 1 := by
      ext S; simp [g, E, Set.indicator]
    rw [hslice, integral_indicator_one (h.measurableSet_mistake_sample hf n x),
      pointwiseErrorProb_def]
  calc ∫ S, pacError Q f_star (learnedFun f_hat f_star S) ∂(iidSampleMeasure P n)
      = ∫ S, (∫ x, g (S, x) ∂Q) ∂(iidSampleMeasure P n) := by simp only [h1]
    _ = ∫ z, g z ∂((iidSampleMeasure P n).prod Q) := (integral_prod g hg_int).symm
    _ = ∫ x, (∫ S, g (S, x) ∂(iidSampleMeasure P n)) ∂Q := integral_prod_symm g hg_int
    _ = ∫ x, pointwiseErrorProb P f_hat f_star n x ∂Q := by simp only [h2]

/-- **Fubini Identity for Joint PAC Error**: for any probability measure $P$ and any finite
measure $Q$ on $\mathcal{X}$,
$$\int_{(S_1, S_2) \sim P^n \times P^n} \Pr_{X \sim Q}[\widehat{f}_{S_1}(X) \ne f^\star(X)
  \wedge \widehat{f}_{S_2}(X) \ne f^\star(X)]\,d(P^n \times P^n) =
  \int_x p_x(n, f^\star, P)^2\,dQ.$$ -/
theorem IsERM.integral_jointPacError_eq_integral_pointwiseErrorProb_sq {ℱ : Set (X → Bool)}
    {f_hat : Learner X} (h : IsERM ℱ f_hat) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) :
    ∫ p, jointPacError Q f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2)
        ∂((iidSampleMeasure P n).prod (iidSampleMeasure P n)) =
      ∫ x, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂Q := by
  let ν := (iidSampleMeasure P n).prod (iidSampleMeasure P n)
  let E : Set (((Fin n → X) × (Fin n → X)) × X) :=
    {q | learnedFun f_hat f_star q.1.1 q.2 ≠ f_star q.2 ∧
      learnedFun f_hat f_star q.1.2 q.2 ≠ f_star q.2}
  have hE : MeasurableSet E :=
    ((h.measurableSet_mistake_prod hf n).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
    ((h.measurableSet_mistake_prod hf n).preimage
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let g : ((Fin n → X) × (Fin n → X)) × X → ℝ := E.indicator 1
  have hg_int : Integrable g (ν.prod Q) := (integrable_const (1 : ℝ)).indicator hE
  have h1 : ∀ p : (Fin n → X) × (Fin n → X),
      ∫ x, g (p, x) ∂Q =
        jointPacError Q f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2) :=
    fun p ↦ by
      have hslice : (fun x : X ↦ g (p, x)) =
          {x : X | learnedFun f_hat f_star p.1 x ≠ f_star x ∧
            learnedFun f_hat f_star p.2 x ≠ f_star x}.indicator 1 := by
        ext x; simp [g, E, Set.indicator]
      have hmeas_inter : MeasurableSet
          {x : X | learnedFun f_hat f_star p.1 x ≠ f_star x ∧
            learnedFun f_hat f_star p.2 x ≠ f_star x} :=
        (h.measurableSet_mistake_point hf p.1).inter (h.measurableSet_mistake_point hf p.2)
      rw [hslice, integral_indicator_one hmeas_inter, jointPacError_def]
  have h2 : ∀ x : X, ∫ p, g (p, x) ∂ν = (pointwiseErrorProb P f_hat f_star n x) ^ 2 := fun x ↦ by
    let Ax : Set (Fin n → X) := {S | learnedFun f_hat f_star S x ≠ f_star x}
    have hAx : MeasurableSet Ax := h.measurableSet_mistake_sample hf n x
    have hslice : (fun p : (Fin n → X) × (Fin n → X) ↦ g (p, x)) =
        (Ax ×ˢ Ax).indicator 1 := by
      ext p; simp [g, E, Ax, Set.indicator]
    rw [hslice, integral_indicator_one (hAx.prod hAx)]
    simp only [Measure.real, ν, Measure.prod_prod, ENNReal.toReal_mul, pointwiseErrorProb_def,
      Ax, sq]
  calc ∫ p, jointPacError Q f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2) ∂ν
      = ∫ p, (∫ x, g (p, x) ∂Q) ∂ν := by simp only [h1]
    _ = ∫ z, g z ∂(ν.prod Q) := (integral_prod g hg_int).symm
    _ = ∫ x, (∫ p, g (p, x) ∂ν) ∂Q := integral_prod_symm g hg_int
    _ = ∫ x, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂Q := by simp only [h2]

/-- Dyadic error region $R_i(n, f^\star, P) := \{x \in \mathcal{X} \mid p_x(n, f^\star, P) \in
(2^{-i}, 2^{-i+1}]\}$ used in the in-expectation analysis. -/
def dyadicErrorRegion (P : Measure X) (f_hat : Learner X) (f_star : X → Bool) (n i : ℕ) :
    Set X :=
  {x : X | pointwiseErrorProb P f_hat f_star n x ∈
    Set.Ioc ((2 : ℝ) ^ (-(i : ℤ))) ((2 : ℝ) ^ (-(i : ℤ) + 1))}
theorem dyadicErrorRegion_def (P : Measure X) (f_hat : Learner X) (f_star : X → Bool) (n i : ℕ) :
    dyadicErrorRegion P f_hat f_star n i =
      {x : X | pointwiseErrorProb P f_hat f_star n x ∈
        Set.Ioc ((2 : ℝ) ^ (-(i : ℤ))) ((2 : ℝ) ^ (-(i : ℤ) + 1))} := by rfl
@[simp, grind =] theorem mem_dyadicErrorRegion_iff {P : Measure X} {f_hat : Learner X}
    {f_star : X → Bool} {n i : ℕ} {x : X} :
    x ∈ dyadicErrorRegion P f_hat f_star n i ↔
      (2 : ℝ) ^ (-(i : ℤ)) < pointwiseErrorProb P f_hat f_star n x ∧
        pointwiseErrorProb P f_hat f_star n x ≤ (2 : ℝ) ^ (-(i : ℤ) + 1) := Iff.rfl
@[simp, grind =] theorem dyadicErrorRegion_zero (P : Measure X) [IsProbabilityMeasure P]
    (f_hat : Learner X) (f_star : X → Bool) (n : ℕ) :
    dyadicErrorRegion P f_hat f_star n 0 = ∅ := by
  ext x
  simp only [mem_dyadicErrorRegion_iff, Nat.cast_zero, neg_zero, zpow_zero, mem_empty_iff_false,
    iff_false, not_and_or, not_lt]
  exact Or.inl (pointwiseErrorProb_le_one P f_hat f_star n x)
theorem lt_pointwiseErrorProb_of_mem_dyadicErrorRegion {P : Measure X} {f_hat : Learner X}
    {f_star : X → Bool} {n i : ℕ} {x : X} (hx : x ∈ dyadicErrorRegion P f_hat f_star n i) :
    (2 : ℝ) ^ (-(i : ℤ)) < pointwiseErrorProb P f_hat f_star n x := hx.1
theorem pointwiseErrorProb_le_of_mem_dyadicErrorRegion {P : Measure X} {f_hat : Learner X}
    {f_star : X → Bool} {n i : ℕ} {x : X} (hx : x ∈ dyadicErrorRegion P f_hat f_star n i) :
    pointwiseErrorProb P f_hat f_star n x ≤ (2 : ℝ) ^ (-(i : ℤ) + 1) := hx.2
theorem IsERM.measurableSet_dyadicErrorRegion {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) (n i : ℕ) : MeasurableSet (dyadicErrorRegion P f_hat f_star n i) :=
  (h.measurable_pointwiseErrorProb P hf n) measurableSet_Ioc

private lemma disjoint_dyadicErrorRegion_of_lt (P : Measure X) (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (dyadicErrorRegion P f_hat f_star n i)
      (dyadicErrorRegion P f_hat f_star n j) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  have hpow : (2 : ℝ) ^ (-(j : ℤ) + 1) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  linarith [hxi.1, hxj.2]

/-- The dyadic error regions $(R_i(n, f^\star, P))_{i \in \mathbb{N}}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicErrorRegion (P : Measure X) (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dyadicErrorRegion P f_hat f_star n) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_dyadicErrorRegion_of_lt P f_hat f_star n hlt
  · exact (disjoint_dyadicErrorRegion_of_lt P f_hat f_star n hgt).symm

private lemma exists_dyadic_index_of_Ioc_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ k : ℕ, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < p ∧ p ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 1) := by
  have hy_pos : 0 < 1 / p := one_div_pos.mpr hp0
  have hy_ge1 : 1 ≤ 1 / p := one_le_one_div hp0 hp1
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 / p) := Real.logb_nonneg one_lt_two hy_ge1
  let k : ℕ := ⌊Real.logb 2 (1 / p)⌋₊
  have hk_le : (k : ℝ) ≤ Real.logb 2 (1 / p) := Nat.floor_le hlog_nonneg
  have hk_lt : Real.logb 2 (1 / p) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_le : (2 : ℝ) ^ k ≤ 1 / p := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le one_lt_two hy_pos).mp hk_le
  have hpow_gt : 1 / p < (2 : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact (Real.logb_lt_iff_lt_rpow one_lt_two hy_pos).mp hk_lt
  refine ⟨k, ?_, ?_⟩
  · have hinv : ((2 : ℝ) ^ (k + 1))⁻¹ < p := by
      have h := one_div_lt_one_div_of_lt hy_pos hpow_gt
      simpa [one_div_one_div] using h
    rw [zpow_neg, zpow_natCast]
    exact hinv
  · have hinv : p ≤ ((2 : ℝ) ^ k)⁻¹ := by
      have h := one_div_le_one_div_of_le (by positivity) hpow_le
      simpa [one_div_one_div] using h
    have hexp : (-((k + 1 : ℕ) : ℤ) + 1) = -(k : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
    exact hinv

/-- Under a probability measure $P$, the positive pointwise-error locus
$\{x \mid 0 < p_x(n, f^\star, P)\}$ is covered by $\bigcup_{k=0}^\infty R_{k+1}$. -/
theorem iUnion_dyadicErrorRegion_eq (P : Measure X) [IsProbabilityMeasure P] (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) :
    {x : X | 0 < pointwiseErrorProb P f_hat f_star n x} =
      ⋃ k : ℕ, dyadicErrorRegion P f_hat f_star n (k + 1) := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_iUnion, mem_dyadicErrorRegion_iff]
  refine ⟨fun hpos ↦ exists_dyadic_index_of_Ioc_one hpos
    (pointwiseErrorProb_le_one P f_hat f_star n x), ?_⟩
  rintro ⟨k, hlt, _⟩
  exact lt_trans (by positivity) hlt

/-- Decomposition of $\int p_x^2\,dP$ across the pairwise-disjoint dyadic error regions
$(R_{k+1})_{k \in \mathbb{N}}$. -/
theorem IsERM.integral_pointwiseErrorProb_sq_eq_tsum_dyadicErrorRegion {ℱ : Set (X → Bool)}
    {f_hat : Learner X} (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) :
    ∫ x, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P =
      ∑' k : ℕ, ∫ x in dyadicErrorRegion P f_hat f_star n (k + 1),
        (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P := by
  let Spos : Set X := {x | 0 < pointwiseErrorProb P f_hat f_star n x}
  have hSpos_meas : MeasurableSet Spos :=
    measurableSet_lt measurable_const (h.measurable_pointwiseErrorProb P hf n)
  have hint : Integrable (fun x ↦ (pointwiseErrorProb P f_hat f_star n x) ^ 2) P := by
    refine Integrable.of_bound
      ((h.measurable_pointwiseErrorProb P hf n).pow_const 2).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      have hp0 := pointwiseErrorProb_nonneg P f_hat f_star n x
      have hp1 := pointwiseErrorProb_le_one P f_hat f_star n x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith
  have hcompl_zero : ∫ x in Sposᶜ, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have h0 : pointwiseErrorProb P f_hat f_star n x = 0 :=
      le_antisymm (not_lt.mp hx) (pointwiseErrorProb_nonneg P f_hat f_star n x)
    simp [h0]
  have hsplit := integral_add_compl hSpos_meas hint
  have hfull : ∫ x, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P =
      ∫ x in Spos, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P := by
    linarith [hsplit, hcompl_zero]
  rw [hfull, show Spos = ⋃ k : ℕ, dyadicErrorRegion P f_hat f_star n (k + 1) from
    iUnion_dyadicErrorRegion_eq P f_hat f_star n]
  exact integral_iUnion
    (fun k ↦ h.measurableSet_dyadicErrorRegion P hf n (k + 1))
    (fun i j hij ↦ pairwiseDisjoint_dyadicErrorRegion P f_hat f_star n trivial trivial
      (by omega))
    hint.integrableOn

/-- High-probability error partition $R_i(n, f^\star, P, \delta)$:
for $i = 1$, $R_1 = \{x \in \mathcal{X} \mid p_x \in (2^{-1}\delta / \mathrm{truncLog}(1/\delta),
1]\}$, and for $i \ge 2$,
$R_i = \{x \in \mathcal{X} \mid p_x \in (2^{-i}\delta / \mathrm{truncLog}(1/\delta),
2^{-i+1}\delta / \mathrm{truncLog}(1/\delta)]\}$. -/
def highProbErrorRegion (P : Measure X) (f_hat : Learner X) (f_star : X → Bool) (n : ℕ)
    (δ : ℝ) (i : ℕ) : Set X :=
  if i = 1 then
    {x : X | pointwiseErrorProb P f_hat f_star n x ∈
      Set.Ioc ((2 : ℝ)⁻¹ * δ / truncLog (1 / δ)) 1}
  else
    {x : X | pointwiseErrorProb P f_hat f_star n x ∈
      Set.Ioc ((2 : ℝ) ^ (-(i : ℤ)) * δ / truncLog (1 / δ))
        ((2 : ℝ) ^ (-(i : ℤ) + 1) * δ / truncLog (1 / δ))}
theorem highProbErrorRegion_def (P : Measure X) (f_hat : Learner X) (f_star : X → Bool) (n : ℕ)
    (δ : ℝ) (i : ℕ) :
    highProbErrorRegion P f_hat f_star n δ i =
      if i = 1 then
        {x : X | pointwiseErrorProb P f_hat f_star n x ∈
          Set.Ioc ((2 : ℝ)⁻¹ * δ / truncLog (1 / δ)) 1}
      else
        {x : X | pointwiseErrorProb P f_hat f_star n x ∈
          Set.Ioc ((2 : ℝ) ^ (-(i : ℤ)) * δ / truncLog (1 / δ))
            ((2 : ℝ) ^ (-(i : ℤ) + 1) * δ / truncLog (1 / δ))} := by rfl
@[simp, grind =] theorem highProbErrorRegion_one (P : Measure X) (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) (δ : ℝ) :
    highProbErrorRegion P f_hat f_star n δ 1 =
      {x : X | pointwiseErrorProb P f_hat f_star n x ∈
        Set.Ioc ((2 : ℝ)⁻¹ * δ / truncLog (1 / δ)) 1} := by simp [highProbErrorRegion_def]
theorem highProbErrorRegion_of_ne_one (P : Measure X) (f_hat : Learner X) (f_star : X → Bool)
    (n : ℕ) (δ : ℝ) {i : ℕ} (hi : i ≠ 1) :
    highProbErrorRegion P f_hat f_star n δ i =
      {x : X | pointwiseErrorProb P f_hat f_star n x ∈
        Set.Ioc ((2 : ℝ) ^ (-(i : ℤ)) * δ / truncLog (1 / δ))
          ((2 : ℝ) ^ (-(i : ℤ) + 1) * δ / truncLog (1 / δ))} := by
  simp [highProbErrorRegion_def, hi]
theorem IsERM.measurableSet_highProbErrorRegion {ℱ : Set (X → Bool)} {f_hat : Learner X}
    (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool}
    (hf : f_star ∈ ℱ) (n : ℕ) (δ : ℝ) (i : ℕ) :
    MeasurableSet (highProbErrorRegion P f_hat f_star n δ i) := by
  rw [highProbErrorRegion_def]
  split_ifs <;> exact (h.measurable_pointwiseErrorProb P hf n) measurableSet_Ioc
theorem lt_pointwiseErrorProb_of_mem_highProbErrorRegion {P : Measure X} {f_hat : Learner X}
    {f_star : X → Bool} {n : ℕ} {δ : ℝ} {i : ℕ} {x : X}
    (hx : x ∈ highProbErrorRegion P f_hat f_star n δ i) :
    (2 : ℝ) ^ (-(i : ℤ)) * δ / truncLog (1 / δ) < pointwiseErrorProb P f_hat f_star n x := by
  rw [highProbErrorRegion_def] at hx
  split_ifs at hx with hi
  · subst hi; simpa [zpow_neg_one] using hx.1
  · exact hx.1
theorem pointwiseErrorProb_le_of_mem_highProbErrorRegion {P : Measure X} {f_hat : Learner X}
    {f_star : X → Bool} {n : ℕ} {δ : ℝ} {i : ℕ} (hi : i ≠ 1) {x : X}
    (hx : x ∈ highProbErrorRegion P f_hat f_star n δ i) :
    pointwiseErrorProb P f_hat f_star n x ≤
      (2 : ℝ) ^ (-(i : ℤ) + 1) * δ / truncLog (1 / δ) := by
  rw [highProbErrorRegion_of_ne_one P f_hat f_star n δ hi] at hx; exact hx.2
theorem pointwiseErrorProb_le_one_of_mem_highProbErrorRegion_one {P : Measure X}
    {f_hat : Learner X} {f_star : X → Bool} {n : ℕ} {δ : ℝ} {x : X}
    (hx : x ∈ highProbErrorRegion P f_hat f_star n δ 1) :
    pointwiseErrorProb P f_hat f_star n x ≤ 1 := by
  rw [highProbErrorRegion_one] at hx; exact hx.2

private lemma disjoint_highProbErrorRegion_of_lt (P : Measure X) (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    Disjoint (highProbErrorRegion P f_hat f_star n δ i)
      (highProbErrorRegion P f_hat f_star n δ j) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  have hlt := lt_pointwiseErrorProb_of_mem_highProbErrorRegion hxi
  have hle := pointwiseErrorProb_le_of_mem_highProbErrorRegion (by omega) hxj
  have hpow : (2 : ℝ) ^ (-(j : ℤ) + 1) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  have hbound : (2 : ℝ) ^ (-(j : ℤ) + 1) * δ / truncLog (1 / δ) ≤
      (2 : ℝ) ^ (-(i : ℤ)) * δ / truncLog (1 / δ) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hpow (div_nonneg hδ (truncLog_pos _).le)
  linarith

/-- For $\delta \ge 0$, the high-probability error regions
$(R_i(n, f^\star, P, \delta))_{i \ge 1}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_highProbErrorRegion (P : Measure X) (f_hat : Learner X)
    (f_star : X → Bool) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Set.Ici 1 : Set ℕ).PairwiseDisjoint (highProbErrorRegion P f_hat f_star n δ) := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_highProbErrorRegion_of_lt P f_hat f_star n hδ hi hlt
  · exact (disjoint_highProbErrorRegion_of_lt P f_hat f_star n hδ hj hgt).symm

/-- For $\delta > 0$ under a probability measure $P$, the positive pointwise-error locus
$\{x \mid 0 < p_x(n, f^\star, P)\}$ equals $\bigcup_{k=0}^\infty R_{k+1}(n, f^\star, P, \delta)$.
-/
theorem iUnion_highProbErrorRegion_eq (P : Measure X) [IsProbabilityMeasure P]
    (f_hat : Learner X) (f_star : X → Bool) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    {x : X | 0 < pointwiseErrorProb P f_hat f_star n x} =
      ⋃ k : ℕ, highProbErrorRegion P f_hat f_star n δ (k + 1) := by
  let θ : ℝ := δ / truncLog (1 / δ)
  have hθ : 0 < θ := div_pos hδ (truncLog_pos _)
  ext x
  simp only [Set.mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hp0
    have hp1 : pointwiseErrorProb P f_hat f_star n x ≤ 1 :=
      pointwiseErrorProb_le_one P f_hat f_star n x
    by_cases htop : (2 : ℝ)⁻¹ * θ < pointwiseErrorProb P f_hat f_star n x
    · refine ⟨0, ?_⟩
      rw [zero_add, highProbErrorRegion_one]
      exact ⟨by simpa [θ, mul_div_assoc] using htop, hp1⟩
    · push Not at htop
      have hratio_pos : 0 < pointwiseErrorProb P f_hat f_star n x / θ := div_pos hp0 hθ
      have hratio_le : pointwiseErrorProb P f_hat f_star n x / θ ≤ 1 := by
        rw [div_le_one hθ]; linarith
      obtain ⟨m, hm_lt, hm_le⟩ := exists_dyadic_index_of_Ioc_one hratio_pos hratio_le
      have hm_ge1 : 1 ≤ m := by
        by_contra! hm0
        interval_cases m
        have hhalf : (2 : ℝ)⁻¹ < pointwiseErrorProb P f_hat f_star n x / θ := by
          simpa using hm_lt
        rw [lt_div_iff₀ hθ] at hhalf
        linarith
      refine ⟨m, ?_⟩
      rw [highProbErrorRegion_of_ne_one P f_hat f_star n δ (by omega)]
      rw [lt_div_iff₀ hθ] at hm_lt
      rw [div_le_iff₀ hθ] at hm_le
      exact ⟨by simpa [θ, mul_div_assoc] using hm_lt, by simpa [θ, mul_div_assoc] using hm_le⟩
  · rintro ⟨k, hk⟩
    have hlt := lt_pointwiseErrorProb_of_mem_highProbErrorRegion hk
    exact lt_trans (div_pos (mul_pos (by positivity) hδ) (truncLog_pos _)) hlt

/-- Summability of the high-probability tail series
$\sum_{i=0}^\infty P(R_{i+2}) \Pr_{P_{R_{i+2}}}[\widehat{f}_{S_1} \ne f^\star \wedge
\widehat{f}_{S_2} \ne f^\star]$. -/
theorem IsERM.summable_mul_jointPacError_highProbErrorRegion {ℱ : Set (X → Bool)}
    {f_hat : Learner X} (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (S₁ S₂ : Fin n → X) :
    Summable (fun i : ℕ ↦
      P.real (highProbErrorRegion P f_hat f_star n δ (i + 2)) *
        jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ (i + 2)))
          f_star (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star S₂)) := by
  let M : Set X := {x | learnedFun f_hat f_star S₁ x ≠ f_star x ∧
    learnedFun f_hat f_star S₂ x ≠ f_star x}
  have hM : MeasurableSet M :=
    (h.measurableSet_mistake_point hf S₁).inter (h.measurableSet_mistake_point hf S₂)
  let A : ℕ → Set X := fun i ↦ highProbErrorRegion P f_hat f_star n δ (i + 2) ∩ M
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (h.measurableSet_highProbErrorRegion P hf n δ (i + 2)).inter hM
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
    ((pairwiseDisjoint_highProbErrorRegion P f_hat f_star n hδ
      (by simp : 1 ≤ i + 2) (by simp : 1 ≤ j + 2) (by omega)).mono
      inter_subset_left inter_subset_left)
  have hsum_ennreal : (∑' i : ℕ, P (A i)) ≠ ⊤ := by
    rw [← measure_iUnion hA_disj hA_meas]
    exact measure_ne_top P _
  have hsummable_A : Summable (fun i : ℕ ↦ P.real (A i)) :=
    ENNReal.summable_toReal hsum_ennreal
  refine hsummable_A.congr fun i ↦ ?_
  exact (mul_jointPacError_cond P (h.measurableSet_highProbErrorRegion P hf n δ (i + 2))
    f_star (learnedFun f_hat f_star S₁) (learnedFun f_hat f_star S₂)).symm

/-- **Almost-Sure Total-Probability Decomposition of Joint PAC Error**:
for $\delta > 0$, almost surely over $(S_1, S_2) \sim P^n \times P^n$,
$$\Pr_{X \sim P}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge \widehat{f}_{S_2}(X) \ne f^\star(X)]
  = P(R_1)\,\Pr_{X \sim P_{R_1}}[\dots] + \sum_{i=0}^\infty P(R_{i+2})\,\Pr_{X \sim P_{R_{i+2}}}
  [\dots].$$ -/
theorem IsERM.ae_jointPacError_eq_add_tsum_highProbErrorRegion {ℱ : Set (X → Bool)}
    {f_hat : Learner X} (h : IsERM ℱ f_hat) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ S : (Fin n → X) × (Fin n → X) ∂((iidSampleMeasure P n).prod (iidSampleMeasure P n)),
      jointPacError P f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) =
        P.real (highProbErrorRegion P f_hat f_star n δ 1) *
            jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ 1))
              f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) +
          ∑' i : ℕ, P.real (highProbErrorRegion P f_hat f_star n δ (i + 2)) *
            jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ (i + 2)))
              f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) := by
  let R₀ : Set X := {x | pointwiseErrorProb P f_hat f_star n x = 0}
  have hR₀_meas : MeasurableSet R₀ :=
    (h.measurable_pointwiseErrorProb P hf n) (measurableSet_singleton 0)
  have hint_zero :
      ∫ S, jointPacError (P.restrict R₀) f_star
          (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)
          ∂((iidSampleMeasure P n).prod (iidSampleMeasure P n)) = 0 := by
    rw [h.integral_jointPacError_eq_integral_pointwiseErrorProb_sq P (P.restrict R₀) hf n]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx0 : pointwiseErrorProb P f_hat f_star n x = 0 := hx
    simp [hx0]
  have hae_zero :
      ∀ᵐ S : (Fin n → X) × (Fin n → X) ∂((iidSampleMeasure P n).prod (iidSampleMeasure P n)),
        jointPacError (P.restrict R₀) f_star
          (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun S ↦ jointPacError_nonneg _ _ _ _)
      (h.integrable_jointPacError P (P.restrict R₀) hf n n)).mp hint_zero
  filter_upwards [hae_zero] with S hS₀
  let M : Set X := {x | learnedFun f_hat f_star S.1 x ≠ f_star x ∧
    learnedFun f_hat f_star S.2 x ≠ f_star x}
  have hM : MeasurableSet M :=
    (h.measurableSet_mistake_point hf S.1).inter (h.measurableSet_mistake_point hf S.2)
  have hR₀M : P.real (R₀ ∩ M) = 0 := by
    have hrestrict : jointPacError (P.restrict R₀) f_star
        (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) = P.real (R₀ ∩ M) := by
      rw [jointPacError_def, measureReal_restrict_apply hM, inter_comm]
    rwa [← hrestrict]
  let Spos : Set X := {x | 0 < pointwiseErrorProb P f_hat f_star n x}
  have hSpos_meas : MeasurableSet Spos :=
    measurableSet_lt measurable_const (h.measurable_pointwiseErrorProb P hf n)
  have hM_split : M = (R₀ ∩ M) ∪ (Spos ∩ M) := by
    ext x
    simp only [mem_union, mem_inter_iff, R₀, Spos, Set.mem_ofPred_eq]
    refine ⟨fun hxM ↦ ?_, fun h_or ↦ h_or.elim And.right And.right⟩
    rcases (pointwiseErrorProb_nonneg P f_hat f_star n x).eq_or_lt with h0 | hpos
    · exact Or.inl ⟨h0.symm, hxM⟩
    · exact Or.inr ⟨hpos, hxM⟩
  have hdisj_0 : Disjoint (R₀ ∩ M) (Spos ∩ M) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx0, _⟩ ⟨hxpos, _⟩
    change pointwiseErrorProb P f_hat f_star n x = 0 at hx0
    change 0 < pointwiseErrorProb P f_hat f_star n x at hxpos
    linarith
  have hPM : jointPacError P f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) =
      P.real (Spos ∩ M) := by
    rw [jointPacError_def]
    change P.real M = P.real (Spos ∩ M)
    conv_lhs => rw [hM_split]
    rw [measureReal_union hdisj_0 (hSpos_meas.inter hM), hR₀M, zero_add]
  let A : ℕ → Set X := fun k ↦ highProbErrorRegion P f_hat f_star n δ (k + 1) ∩ M
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (h.measurableSet_highProbErrorRegion P hf n δ (k + 1)).inter hM
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
    ((pairwiseDisjoint_highProbErrorRegion P f_hat f_star n hδ.le
      (by simp : 1 ≤ i + 1) (by simp : 1 ≤ j + 1) (by omega)).mono
      inter_subset_left inter_subset_left)
  have hSposM_eq : Spos ∩ M = ⋃ k : ℕ, A k := by
    rw [show Spos = ⋃ k : ℕ, highProbErrorRegion P f_hat f_star n δ (k + 1) from
      iUnion_highProbErrorRegion_eq P f_hat f_star n hδ, iUnion_inter]
  have htsum_A : P.real (Spos ∩ M) = ∑' k : ℕ, P.real (A k) := by
    rw [hSposM_eq, Measure.real, measure_iUnion hA_disj hA_meas,
      ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P (A k))]
    rfl
  have hsummable_A : Summable (fun k : ℕ ↦ P.real (A k)) := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hA_disj hA_meas]
    exact measure_ne_top P _
  have hterm : ∀ k : ℕ, P.real (A k) =
      P.real (highProbErrorRegion P f_hat f_star n δ (k + 1)) *
        jointPacError (cond P (highProbErrorRegion P f_hat f_star n δ (k + 1)))
          f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2) := fun k ↦
    (mul_jointPacError_cond P (h.measurableSet_highProbErrorRegion P hf n δ (k + 1))
      f_star (learnedFun f_hat f_star S.1) (learnedFun f_hat f_star S.2)).symm
  rw [hPM, htsum_A, hsummable_A.tsum_eq_zero_add]
  simp only [zero_add, hterm]

end PointwiseErrorAndPartitions

/-! ### 3. Majority-of-Three High-Probability Optimality Conjecture -/

section OptimalityConjecture

/-- **Majority-of-Three High-Probability Optimality Conjecture** (Aden-Ali, Høgsgaard, Larsen, and
Zhivotovskiy 2024): there exists a universal constant $C > 0$ such that for every measurable
instance space $\mathcal{X}$, function class $\mathcal{F} \subseteq \{0, 1\}^{\mathcal{X}}$ of VC
dimension at most $d$, probability distribution $P$ on $\mathcal{X}$, target function
$f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$ for $\mathcal{F}$, sample size $n \ge 1$,
and confidence parameter $\delta \in (0, 1)$, with probability at least $1 - \delta$ over
independent samples $(S_1, S_2, S_3) \sim P^n \times (P^n \times P^n)$,
$$\mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2}, \widehat{f}_{S_3})) \le
  C \left(\frac{d}{n} + \frac{1}{n}\log_2\left(\frac{1}{\delta}\right)\right).$$ -/
def MajorityOfThreeOptimalConjecture.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
      HasVCDimFunLe ℱ d →
      ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
        f_star ∈ ℱ →
        ∀ (f_hat : Learner X), IsERM ℱ f_hat →
          ∀ (n : ℕ), 1 ≤ n →
            ∀ (δ : ℝ), 0 < δ → δ < 1 →
              1 - δ ≤ ((iidSampleMeasure P n).prod
                ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                  pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                    C * ((d : ℝ) / (n : ℝ) + Real.logb 2 (1 / δ) / (n : ℝ))}

theorem majorityOfThreeOptimalConjecture_def.{u} :
    MajorityOfThreeOptimalConjecture.{u} =
      (∃ C : ℝ, 0 < C ∧
        ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
          HasVCDimFunLe ℱ d →
          ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
            f_star ∈ ℱ →
            ∀ (f_hat : Learner X), IsERM ℱ f_hat →
              ∀ (n : ℕ), 1 ≤ n →
                ∀ (δ : ℝ), 0 < δ → δ < 1 →
                  1 - δ ≤ ((iidSampleMeasure P n).prod
                    ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                    {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                      pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                        C * ((d : ℝ) / (n : ℝ) + Real.logb 2 (1 / δ) / (n : ℝ))}) := by rfl

@[simp, grind =] theorem majorityOfThreeOptimalConjecture_iff.{u} :
    MajorityOfThreeOptimalConjecture.{u} ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
          HasVCDimFunLe ℱ d →
          ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
            f_star ∈ ℱ →
            ∀ (f_hat : Learner X), IsERM ℱ f_hat →
              ∀ (n : ℕ), 1 ≤ n →
                ∀ (δ : ℝ), 0 < δ → δ < 1 →
                  1 - δ ≤ ((iidSampleMeasure P n).prod
                    ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                    {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                      pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                        C * ((d : ℝ) / (n : ℝ) + Real.logb 2 (1 / δ) / (n : ℝ))} := Iff.rfl

end OptimalityConjecture

end Papers.arxiv_2403_08831
