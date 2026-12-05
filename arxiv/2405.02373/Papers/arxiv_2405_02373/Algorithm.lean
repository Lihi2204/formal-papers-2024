module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang
   Q. Zhao, Gennady Shaikhet, Amirhossein Asgharnia, "Exponentially Weighted Algorithm for
   Online Network Resource Allocation with Long-Term Constraints", arXiv:2405.02373,
   https://arxiv.org/abs/2405.02373. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Randomized Formulation and Exponentially Weighted Algorithm

This module formalizes the randomized online resource allocation formulation and the
exponentially weighted algorithm with long-term constraints from `arXiv:2405.02373v1`.

## Main declarations

- `Papers.arxiv_2405_02373.simplexEquiv`: bijection between `PMF A` and the probability
  simplex over `A`.
- `Papers.arxiv_2405_02373.expectedCost`, `Papers.arxiv_2405_02373.expectedPairCost`,
  `Papers.arxiv_2405_02373.randFeasibleSet`, `Papers.arxiv_2405_02373.expectedRegret`:
  expected reservation and pairwise costs, time-indexed randomized feasible sets, and expected
  regret against a static randomized benchmark.
- `Papers.arxiv_2405_02373.cumViolationPenalty`, `Papers.arxiv_2405_02373.penalizedLoss`,
  `Papers.arxiv_2405_02373.expWeight`, `Papers.arxiv_2405_02373.expAlgoDist`,
  `Papers.arxiv_2405_02373.kappaParam`: cumulative constraint violation penalty, penalized
  per-round loss, exponential weights and their multiplicative recursion, the resulting `PMF A`
  sequence expressed via `ProbabilityTheory.hedgeForecaster`, and the Hoeffding curvature
  constant.

## Source correspondence

Corresponds to `arXiv:2405.02373v1`:
- Section III and Section V: `simplexEquiv`, `expectedCost`, `expectedPairCost`,
  `randFeasibleSet`, `expectedRegret`.
- Section IV, eqs. (5)–(8), and Algorithm 1: `cumViolationPenalty`, `penalizedLoss`, `expWeight`,
  `expWeight_succ`, `expAlgoDist`, `toReal_expAlgoDist_eq`, `expAlgoDist_zero`, `kappaParam`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_02373

/-! ### Randomized Formulation on the Probability Simplex -/

section RandomizedFormulation

/-- Explicit bijection between `PMF A` and the standard probability simplex
$\mathcal{P}(A) = \{p : A \to \mathbb{R} \mid (\forall a,\, 0 \le p(a)) \wedge \sum_a p(a) = 1\}$.
-/
noncomputable def simplexEquiv (A : Type*) [Fintype A] :
    PMF A ≃ {p : A → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a : A, p a = 1} where
  toFun P := ⟨fun a ↦ (P a).toReal, fun _ ↦ ENNReal.toReal_nonneg, P.sum_toReal_eq_one⟩
  invFun p :=
    PMF.ofFintype (fun a ↦ ENNReal.ofReal (p.1 a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ p.2.1 a), p.2.2, ENNReal.ofReal_one])
  left_inv P := by
    ext a
    simp [PMF.ofFintype_apply, ENNReal.ofReal_toReal (P.apply_ne_top a)]
  right_inv p := by
    ext a
    simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.2.1 a)]

/-- Forward evaluation of `simplexEquiv` at `a : A`. -/
@[simp]
lemma simplexEquiv_apply {A : Type*} [Fintype A] (P : PMF A) (a : A) :
    (simplexEquiv A P).1 a = (P a).toReal := by rfl

/-- Inverse evaluation of `simplexEquiv` at `a : A`. -/
@[simp]
lemma simplexEquiv_symm_apply {A : Type*} [Fintype A]
    (p : {p : A → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a : A, p a = 1}) (a : A) :
    ((simplexEquiv A).symm p) a = ENNReal.ofReal (p.1 a) := by
  rw [simplexEquiv]
  simp [PMF.ofFintype_apply]

/-- Expected cost $\mathbb{E}_P[C] = \sum_{a \in A} P(a)\,C(a)$ of a randomized reservation
distribution `P : PMF A`. -/
noncomputable def expectedCost {A : Type*} [Fintype A] (C : A → ℝ) (P : PMF A) : ℝ :=
  ∑ a : A, (P a).toReal * C a

/-- Definitional unfolding of `expectedCost`. -/
lemma expectedCost_def {A : Type*} [Fintype A] (C : A → ℝ) (P : PMF A) :
    expectedCost C P = ∑ a : A, (P a).toReal * C a := by rfl

/-- Expected cost under a point mass `PMF.pure a` equals `C a`. -/
@[simp]
lemma expectedCost_pure {A : Type*} [Fintype A] (C : A → ℝ) (a : A) :
    expectedCost C (PMF.pure a) = C a := by
  classical
  rw [expectedCost_def, Finset.sum_eq_single a]
  · simp
  · intro b _ hne
    simp [PMF.pure_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

/-- Nonnegativity of `expectedCost` when the cost function is pointwise nonnegative. -/
lemma expectedCost_nonneg {A : Type*} [Fintype A] {C : A → ℝ} (P : PMF A)
    (hC : ∀ a, 0 ≤ C a) : 0 ≤ expectedCost C P := by
  rw [expectedCost_def]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hC a)

/-- Pointwise upper bound `∀ a, C a ≤ M` implies `expectedCost C P ≤ M`. -/
lemma expectedCost_le {A : Type*} [Fintype A] {C : A → ℝ} (P : PMF A) {M : ℝ}
    (hC : ∀ a, C a ≤ M) : expectedCost C P ≤ M := by
  calc
    expectedCost C P = ∑ a : A, (P a).toReal * C a := expectedCost_def C P
    _ ≤ ∑ a : A, (P a).toReal * M :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hC a) ENNReal.toReal_nonneg
    _ = (∑ a : A, (P a).toReal) * M := by rw [Finset.sum_mul]
    _ = M := by rw [P.sum_toReal_eq_one, one_mul]

/-- Expected pairwise cost $\mathbb{E}_P[f(\cdot, b)] = \sum_{a \in A} P(a)\,f(a, b)$ given a
realized request `b : A`. -/
noncomputable def expectedPairCost {A : Type*} [Fintype A] (f : A → A → ℝ) (P : PMF A)
    (b : A) : ℝ :=
  ∑ a : A, (P a).toReal * f a b

/-- Definitional unfolding of `expectedPairCost`. -/
lemma expectedPairCost_def {A : Type*} [Fintype A] (f : A → A → ℝ) (P : PMF A) (b : A) :
    expectedPairCost f P b = ∑ a : A, (P a).toReal * f a b := by rfl

/-- Expected pairwise cost under a point mass `PMF.pure a` equals `f a b`. -/
@[simp]
lemma expectedPairCost_pure {A : Type*} [Fintype A] (f : A → A → ℝ) (a b : A) :
    expectedPairCost f (PMF.pure a) b = f a b := by
  simpa [expectedPairCost_def, expectedCost_def] using expectedCost_pure (fun x ↦ f x b) a

/-- Time-indexed randomized feasible set $\mathcal{E}_t$ of distributions satisfying cumulative
expected constraint budget $v s$ for all prefixes $1 \le s \le t$. -/
noncomputable def randFeasibleSet {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (t : ℕ) : Set (PMF A) :=
  {P : PMF A |
    ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, expectedPairCost C₀ P (B r) ≤ v * (s : ℝ)}

/-- Membership characterization for `randFeasibleSet`. -/
lemma mem_randFeasibleSet_iff {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (t : ℕ) (P : PMF A) :
    P ∈ randFeasibleSet C₀ B v t ↔
      ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, expectedPairCost C₀ P (B r) ≤ v * (s : ℝ) := by
  rfl

/-- A point mass `PMF.pure a` belongs to `randFeasibleSet C₀ B v t` iff `a` satisfies the
deterministic cumulative prefix constraints up to `t`. -/
@[simp]
lemma pure_mem_randFeasibleSet_iff {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (t : ℕ) (a : A) :
    PMF.pure a ∈ randFeasibleSet C₀ B v t ↔
      ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, C₀ a (B r) ≤ v * (s : ℝ) := by
  simp [mem_randFeasibleSet_iff]

/-- Existence of a feasible deterministic reservation `a : A` up to time `t` implies
nonemptiness of `randFeasibleSet C₀ B v t`. -/
lemma nonempty_randFeasibleSet_of_exists {A : Type*} [Fintype A] {C₀ : A → A → ℝ}
    {B : ℕ → A} {v : ℝ} {t : ℕ}
    (h : ∃ a : A, ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, C₀ a (B r) ≤ v * (s : ℝ)) :
    (randFeasibleSet C₀ B v t).Nonempty := by
  obtain ⟨a, ha⟩ := h
  exact ⟨PMF.pure a, (pure_mem_randFeasibleSet_iff C₀ B v t a).mpr ha⟩

/-- Expected regret $\tilde{R}_T = \sum_{t=0}^{T-1} (\mathbb{E}_{P_t}[C] - \mathbb{E}_{P^*}[C])$
over horizon `T` against a static randomized benchmark `PStar : PMF A`. -/
noncomputable def expectedRegret {A : Type*} [Fintype A] (C : A → ℝ) (P : ℕ → PMF A)
    (PStar : PMF A) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (expectedCost C (P t) - expectedCost C PStar)

/-- Definitional unfolding of `expectedRegret`. -/
lemma expectedRegret_def {A : Type*} [Fintype A] (C : A → ℝ) (P : ℕ → PMF A)
    (PStar : PMF A) (T : ℕ) :
    expectedRegret C P PStar T =
      ∑ t ∈ Finset.range T, (expectedCost C (P t) - expectedCost C PStar) := by rfl

/-- Over horizon `0`, expected regret vanishes. -/
@[simp]
lemma expectedRegret_zero {A : Type*} [Fintype A] (C : A → ℝ) (P : ℕ → PMF A)
    (PStar : PMF A) :
    expectedRegret C P PStar 0 = 0 := by
  simp [expectedRegret_def]

/-- One-step recursion for `expectedRegret`. -/
@[simp]
lemma expectedRegret_succ {A : Type*} [Fintype A] (C : A → ℝ) (P : ℕ → PMF A)
    (PStar : PMF A) (T : ℕ) :
    expectedRegret C P PStar (T + 1) =
      expectedRegret C P PStar T + (expectedCost C (P T) - expectedCost C PStar) := by
  rw [expectedRegret_def, Finset.sum_range_succ, expectedRegret_def]

/-- Expected regret expressed as a difference of cumulative learner losses. -/
lemma expectedRegret_eq_cumLearnerLoss_sub {A : Type*} [Fintype A] (C : A → ℝ)
    (P : ℕ → PMF A) (PStar : PMF A) (T : ℕ) :
    expectedRegret C P PStar T =
      ProbabilityTheory.cumLearnerLoss (fun _ ↦ C) P T -
        ProbabilityTheory.cumLearnerLoss (fun _ ↦ C) (fun _ ↦ PStar) T := by
  rw [expectedRegret_def, Finset.sum_sub_distrib]
  simp only [ProbabilityTheory.cumLearnerLoss_def, expectedCost_def]

end RandomizedFormulation

/-! ### Exponentially Weighted Algorithm with Long-Term Constraints -/

section ExponentiallyWeightedAlgorithm

/-- Time-averaged cumulative constraint violation penalty
$\digamma(s, a) = \max\bigl(0,\, \frac{1}{s}\sum_{r=0}^{s-1} (C_0(a, B_r) - v)\bigr)$. -/
noncomputable def cumViolationPenalty {A : Type*} (C₀ : A → A → ℝ) (B : ℕ → A) (v : ℝ)
    (s : ℕ) (a : A) : ℝ :=
  max 0 ((∑ r ∈ Finset.range s, (C₀ a (B r) - v)) / (s : ℝ))

/-- Definitional unfolding of `cumViolationPenalty`. -/
lemma cumViolationPenalty_def {A : Type*} (C₀ : A → A → ℝ) (B : ℕ → A) (v : ℝ)
    (s : ℕ) (a : A) :
    cumViolationPenalty C₀ B v s a =
      max 0 ((∑ r ∈ Finset.range s, (C₀ a (B r) - v)) / (s : ℝ)) := by rfl

/-- At `s = 0`, `cumViolationPenalty` vanishes. -/
@[simp]
lemma cumViolationPenalty_zero {A : Type*} (C₀ : A → A → ℝ) (B : ℕ → A) (v : ℝ) (a : A) :
    cumViolationPenalty C₀ B v 0 a = 0 := by
  simp [cumViolationPenalty_def]

/-- Nonnegativity of `cumViolationPenalty`. -/
lemma cumViolationPenalty_nonneg {A : Type*} (C₀ : A → A → ℝ) (B : ℕ → A) (v : ℝ)
    (s : ℕ) (a : A) :
    0 ≤ cumViolationPenalty C₀ B v s a :=
  le_max_left 0 _

/-- If `a : A` satisfies all cumulative prefix constraints up to `t`, then
`cumViolationPenalty C₀ B v s a = 0` for every `s ≤ t`. -/
lemma cumViolationPenalty_eq_zero_of_feasible {A : Type*} {C₀ : A → A → ℝ} {B : ℕ → A}
    {v : ℝ} {t : ℕ} {a : A}
    (ha : ∀ r ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range r, C₀ a (B j) ≤ v * (r : ℝ)) :
    ∀ s ≤ t, cumViolationPenalty C₀ B v s a = 0 := by
  intro s hst
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact cumViolationPenalty_zero C₀ B v a
  · have hs_mem : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hs_pos, hst⟩
    have hsum : ∑ j ∈ Finset.range s, C₀ a (B j) ≤ v * (s : ℝ) := ha s hs_mem
    have hnum : ∑ r ∈ Finset.range s, (C₀ a (B r) - v) ≤ 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      exact sub_nonpos.mpr hsum
    have hdiv : (∑ r ∈ Finset.range s, (C₀ a (B r) - v)) / (s : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (Nat.cast_nonneg s)
    rw [cumViolationPenalty_def, max_eq_left hdiv]

/-- Uniform upper bound `cumViolationPenalty C₀ B v s a ≤ M` when `∀ x y, C₀ x y ≤ M`,
`0 ≤ v`, and `0 ≤ M`. -/
lemma cumViolationPenalty_le {A : Type*} {C₀ : A → A → ℝ} (B : ℕ → A) {v M : ℝ}
    (hv : 0 ≤ v) (hM : 0 ≤ M) (hC₀ : ∀ x y, C₀ x y ≤ M) (s : ℕ) (a : A) :
    cumViolationPenalty C₀ B v s a ≤ M := by
  rw [cumViolationPenalty_def]
  refine max_le hM ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simpa using hM
  · have hs_pos' : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
    have hsum : ∑ r ∈ Finset.range s, (C₀ a (B r) - v) ≤ (s : ℝ) * M := by
      calc
        ∑ r ∈ Finset.range s, (C₀ a (B r) - v)
          ≤ ∑ _ ∈ Finset.range s, M :=
            Finset.sum_le_sum fun r _ ↦ by simpa using sub_le_sub (hC₀ a (B r)) hv
        _ = (s : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (∑ r ∈ Finset.range s, (C₀ a (B r) - v)) / (s : ℝ)
        ≤ ((s : ℝ) * M) / (s : ℝ) := div_le_div_of_nonneg_right hsum hs_pos'.le
      _ = M := by field_simp [hs_pos'.ne']

/-- Penalized per-round loss $C(a) + \lambda\,\digamma(t + 1, a)$ fed into the exponentially
weighted update at round `t`. -/
noncomputable def penalizedLoss {A : Type*} (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A)
    (v lam : ℝ) (t : ℕ) (a : A) : ℝ :=
  C a + lam * cumViolationPenalty C₀ B v (t + 1) a

/-- Definitional unfolding of `penalizedLoss`. -/
lemma penalizedLoss_def {A : Type*} (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A)
    (v lam : ℝ) (t : ℕ) (a : A) :
    penalizedLoss C C₀ B v lam t a =
      C a + lam * cumViolationPenalty C₀ B v (t + 1) a := by rfl

/-- Boundedness of `penalizedLoss` in `[0, (1 + 2 * lam) * Θ]` under nonnegative bounded costs. -/
lemma penalizedLoss_mem_Icc {A : Type*} {C : A → ℝ} {C₀ : A → A → ℝ} (B : ℕ → A)
    {v Θ lam : ℝ} (hC0 : ∀ x, 0 ≤ C x) (hCΘ : ∀ x, C x ≤ Θ)
    (hC₀ : ∀ x y, C₀ x y ≤ 2 * Θ) (hv : 0 < v) (hΘ : 0 ≤ Θ) (hlam : 0 ≤ lam)
    (t : ℕ) (a : A) :
    penalizedLoss C C₀ B v lam t a ∈ Set.Icc 0 ((1 + 2 * lam) * Θ) := by
  rw [penalizedLoss_def, Set.mem_Icc]
  have hpen_nonneg : 0 ≤ cumViolationPenalty C₀ B v (t + 1) a :=
    cumViolationPenalty_nonneg C₀ B v (t + 1) a
  have hpen_le : cumViolationPenalty C₀ B v (t + 1) a ≤ 2 * Θ :=
    cumViolationPenalty_le B hv.le (mul_nonneg (by norm_num) hΘ) hC₀ (t + 1) a
  refine ⟨add_nonneg (hC0 a) (mul_nonneg hlam hpen_nonneg), ?_⟩
  calc
    C a + lam * cumViolationPenalty C₀ B v (t + 1) a
      ≤ Θ + lam * (2 * Θ) := add_le_add (hCΘ a) (mul_le_mul_of_nonneg_left hpen_le hlam)
    _ = (1 + 2 * lam) * Θ := by ring

/-- Unnormalized exponential weight
$w_t(a) = \exp\bigl(-\eta \sum_{s=0}^{t-1} (C(a) + \lambda\,\digamma(s + 1, a))\bigr)$. -/
noncomputable def expWeight {A : Type*} (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A)
    (v η lam : ℝ) (t : ℕ) (a : A) : ℝ :=
  Real.exp (-η * ∑ s ∈ Finset.range t, penalizedLoss C C₀ B v lam s a)

/-- Definitional unfolding of `expWeight`. -/
lemma expWeight_def {A : Type*} (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A)
    (v η lam : ℝ) (t : ℕ) (a : A) :
    expWeight C C₀ B v η lam t a =
      Real.exp (-η * ∑ s ∈ Finset.range t, penalizedLoss C C₀ B v lam s a) := by rfl

/-- Initial exponential weight at round `0` equals `1`. -/
@[simp]
lemma expWeight_zero {A : Type*} (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A)
    (v η lam : ℝ) (a : A) :
    expWeight C C₀ B v η lam 0 a = 1 := by
  simp [expWeight_def]

/-- Multiplicative recursion for `expWeight`. -/
lemma expWeight_succ {A : Type*} (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A)
    (v η lam : ℝ) (t : ℕ) (a : A) :
    expWeight C C₀ B v η lam (t + 1) a =
      expWeight C C₀ B v η lam t a * Real.exp (-η * penalizedLoss C C₀ B v lam t a) := by
  rw [expWeight_def, Finset.sum_range_succ, mul_add, Real.exp_add, expWeight_def]

/-- Strict positivity of `expWeight`. -/
lemma expWeight_pos {A : Type*} (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A)
    (v η lam : ℝ) (t : ℕ) (a : A) :
    0 < expWeight C C₀ B v η lam t a :=
  Real.exp_pos _

/-- Sequence of probability distributions produced by the exponentially weighted algorithm,
defined as `ProbabilityTheory.hedgeForecaster` with uniform prior on `A` and loss sequence
`penalizedLoss C C₀ B v lam`. -/
noncomputable def expAlgoDist {A : Type*} [Fintype A] [Nonempty A] (C : A → ℝ) (C₀ : A → A → ℝ)
    (B : ℕ → A) (v η lam : ℝ) (t : ℕ) : PMF A :=
  ProbabilityTheory.hedgeForecaster (ProbabilityTheory.uniformPMF A)
    (penalizedLoss C C₀ B v lam) η t

/-- Definitional unfolding of `expAlgoDist`. -/
lemma expAlgoDist_def {A : Type*} [Fintype A] [Nonempty A] (C : A → ℝ) (C₀ : A → A → ℝ)
    (B : ℕ → A) (v η lam : ℝ) (t : ℕ) :
    expAlgoDist C C₀ B v η lam t =
      ProbabilityTheory.hedgeForecaster (ProbabilityTheory.uniformPMF A)
        (penalizedLoss C C₀ B v lam) η t := by rfl

/-- Real-valued probability mass `(expAlgoDist C C₀ B v η lam t a).toReal` equals the normalized
exponential weight $w_t(a) / \sum_{a' \in A} w_t(a')$. -/
lemma toReal_expAlgoDist_eq {A : Type*} [Fintype A] [Nonempty A] (C : A → ℝ) (C₀ : A → A → ℝ)
    (B : ℕ → A) (v η lam : ℝ) (t : ℕ) (a : A) :
    (expAlgoDist C C₀ B v η lam t a).toReal =
      expWeight C C₀ B v η lam t a / ∑ a' : A, expWeight C C₀ B v η lam t a' := by
  rw [expAlgoDist_def, ProbabilityTheory.toReal_hedgeForecaster_apply,
    ProbabilityTheory.hedgeWeight_def]
  simp only [ProbabilityTheory.toReal_uniformPMF_apply, ← Finset.mul_sum]
  have hcard : (Fintype.card A : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_div_mul_left _ _ hcard]
  simp only [ProbabilityTheory.cumExpertLoss_def, expWeight_def]

/-- At round `0`, `expAlgoDist` equals the uniform distribution `ProbabilityTheory.uniformPMF A`.
-/
@[simp]
lemma expAlgoDist_zero {A : Type*} [Fintype A] [Nonempty A] (C : A → ℝ) (C₀ : A → A → ℝ)
    (B : ℕ → A) (v η lam : ℝ) :
    expAlgoDist C C₀ B v η lam 0 = ProbabilityTheory.uniformPMF A := by
  rw [expAlgoDist_def, ProbabilityTheory.hedgeForecaster_zero_round]

/-- Cumulative learner loss under `penalizedLoss` decomposes into cumulative reservation cost plus
`lam` times cumulative expected violation penalty. -/
lemma cumLearnerLoss_penalizedLoss_eq {A : Type*} [Fintype A] (C : A → ℝ) (C₀ : A → A → ℝ)
    (B : ℕ → A) (v lam : ℝ) (P : ℕ → PMF A) (T : ℕ) :
    ProbabilityTheory.cumLearnerLoss (penalizedLoss C C₀ B v lam) P T =
      ProbabilityTheory.cumLearnerLoss (fun _ ↦ C) P T +
        lam * ∑ t ∈ Finset.range T,
          expectedCost (fun a ↦ cumViolationPenalty C₀ B v (t + 1) a) (P t) := by
  simp only [ProbabilityTheory.cumLearnerLoss_def, penalizedLoss_def, expectedCost_def,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Hoeffding curvature constant $\kappa = \frac{\eta}{8}(1 + 2\lambda)^2 \Theta^2$. -/
noncomputable def kappaParam (η lam Θ : ℝ) : ℝ := η / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2

/-- Definitional unfolding of `kappaParam`. -/
lemma kappaParam_def (η lam Θ : ℝ) :
    kappaParam η lam Θ = η / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2 := by rfl

/-- Nonnegativity of `kappaParam` for `0 ≤ η`. -/
lemma kappaParam_nonneg {η : ℝ} (lam Θ : ℝ) (hη : 0 ≤ η) : 0 ≤ kappaParam η lam Θ := by
  rw [kappaParam_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hη (by norm_num)) (sq_nonneg _)) (sq_nonneg _)

end ExponentiallyWeightedAlgorithm

end Papers.arxiv_2405_02373
