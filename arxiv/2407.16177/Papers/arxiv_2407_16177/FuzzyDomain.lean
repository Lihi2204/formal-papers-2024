module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inkee Jung, Siu-Cheong Lau, "Logifold: A
   Geometrical Foundation of Ensemble Machine Learning", arXiv:2407.16177 (v2),
   https://arxiv.org/abs/2407.16177. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2407_16177.FuzzyLogifold

/-!
# Fuzzy Domain Stratification, Threshold Schedules, and Refined Fuzzy Voting

This module formalizes the mathematical formulations of Section V of Inkee Jung and Siu-Cheong Lau,
*Logifold: A Geometrical Foundation of Ensemble Machine Learning* (`arXiv:2407.16177v2`).

For a simplex-valued classifier $M : \alpha \to S^d$ valued in the canonical Mathlib standard
simplex `Convexity.StdSimplex ℝ (Fin (d + 1))`, we define the certainty score
$\max_{0 \le i \le d} M(x)_i \in [\frac{1}{d + 1}, 1]$ and stratify an input domain
$D \subseteq \alpha$ into fuzzy domains
$D_{M, \tau} = \{x \in D : \tau < \mathrm{certaintyScore}(M(x))\}$. We formalize the literally
printed experimental threshold schedule $\sigma(x) = (\exp(1 + e^x))^{-1}$ alongside Mathlib's
canonical logistic sigmoid `Real.sigmoid` $(1 + e^{-x})^{-1}$ (whose values at $x = 2, 3, 8$
match the numerical thresholds $0.8808, 0.9526, 0.9997$ reported in Tables I and II in
Section V), together with the refined fuzzy-domain ensemble combiner and voting rule.

## Main declarations

* `Papers.arxiv_2407_16177.certaintyScore`: certainty score $\max_i y_i$ of a prediction in
  `Convexity.StdSimplex ℝ (Fin (d + 1))`, with bounds
  $\frac{1}{d+1} \le \mathrm{certaintyScore}(y) \le 1$.
* `Papers.arxiv_2407_16177.fuzzyDomain`: the fuzzy domain $D_{M, \tau}$ of a simplex-valued
  classifier $M$ at certainty threshold $\tau$, with antitonicity and boundary characterizations.
* `Papers.arxiv_2407_16177.certaintyThresholdSchedule`: the literally printed threshold schedule
  $\sigma(x) = (\exp(1 + e^x))^{-1}$ and its positivity, unit upper bound, and strict antitonicity.
* `Papers.arxiv_2407_16177.refinedFuzzyCombine`, `Papers.arxiv_2407_16177.refinedFuzzyVote`:
  refined fuzzy-domain ensemble combiner summing predictions over classifiers exceeding threshold
  $\tau$, and the induced argmax class vote.

## Source correspondence

* Section V fuzzy domain stratification and refined ensemble voting (`submission.tex`):
  `certaintyScore`, `fuzzyDomain`, `fuzzyDomain_antitone`, `fuzzyDomain_eq_self_of_lt`,
  `fuzzyDomain_zero_eq_self`, `fuzzyDomain_eq_empty_of_ge_one`, `certaintyThresholdSchedule`,
  `Real.sigmoid`, `refinedFuzzyCombine`, `refinedFuzzyCombine_zero_eq_sum_all`,
  `refinedFuzzyVote`.
-/

public section

namespace Papers.arxiv_2407_16177

open Set

/-! ### Certainty scores on the standard simplex -/

/-- The certainty score of a probability prediction $y \in S^d$, defined as the maximum coordinate
$\max_{0 \le i \le d} y_i$. -/
def certaintyScore {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y.weights i)

lemma certaintyScore_def {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    certaintyScore y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y.weights i) := by rfl

/-- Every coordinate $y_i$ of $y \in S^d$ is bounded above by `certaintyScore y`. -/
lemma le_certaintyScore {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    y.weights i ≤ certaintyScore y :=
  Finset.le_sup' (f := fun j ↦ y.weights j) (Finset.mem_univ i)

/-- The certainty score of any $y \in S^d$ is at least $\frac{1}{d + 1}$. -/
lemma one_div_le_certaintyScore {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    1 / (d + 1 : ℝ) ≤ certaintyScore y := by
  have hpos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hsum : (1 : ℝ) = ∑ i : Fin (d + 1), y.weights i := y.total_of_fintype.symm
  have hle : ∑ i : Fin (d + 1), y.weights i ≤ ∑ _i : Fin (d + 1), certaintyScore y :=
    Finset.sum_le_sum (fun i _ ↦ le_certaintyScore y i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hle
  linarith

/-- The certainty score of any $y \in S^d$ is non-negative. -/
lemma certaintyScore_nonneg {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    0 ≤ certaintyScore y :=
  le_trans (by positivity) (one_div_le_certaintyScore y)

/-- The certainty score of any $y \in S^d$ is at most `1`. -/
lemma certaintyScore_le_one {d : ℕ} (y : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    certaintyScore y ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty (fun j : Fin (d + 1) ↦ y.weights j)
    (fun i _ ↦ y.weights_apply_le_one i)

/-! ### Fuzzy domain stratification -/

/-- The fuzzy domain $D_{M, \tau} = \{x \in D : \tau < \mathrm{certaintyScore}(M(x))\}$ of a
simplex-valued classifier $M : \alpha \to S^d$ on a dataset domain $D \subseteq \alpha$ at certainty
threshold $\tau \in \mathbb{R}$. -/
def fuzzyDomain {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) : Set α :=
  {x ∈ D | τ < certaintyScore (M x)}

@[simp] lemma mem_fuzzyDomain_iff {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) (x : α) :
    x ∈ fuzzyDomain D M τ ↔ x ∈ D ∧ τ < certaintyScore (M x) := by rfl

/-- Every fuzzy domain $D_{M, \tau}$ is a subset of $D$. -/
lemma fuzzyDomain_subset {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) : fuzzyDomain D M τ ⊆ D :=
  fun _ hx ↦ hx.1

/-- Increasing the certainty threshold shrinks the fuzzy domain:
$\tau_1 \le \tau_2 \implies D_{M, \tau_2} \subseteq D_{M, \tau_1}$. -/
lemma fuzzyDomain_antitone {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    fuzzyDomain D M τ₂ ⊆ fuzzyDomain D M τ₁ :=
  fun _ hx ↦ ⟨hx.1, lt_of_le_of_lt hτ hx.2⟩

/-- When $\tau < \frac{1}{d + 1}$, the fuzzy domain $D_{M, \tau}$ coincides with $D$. -/
lemma fuzzyDomain_eq_self_of_lt {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) {τ : ℝ} (hτ : τ < 1 / (d + 1 : ℝ)) :
    fuzzyDomain D M τ = D := by
  ext x; simp only [mem_fuzzyDomain_iff, and_iff_left_iff_imp]
  exact fun _ ↦ lt_of_lt_of_le hτ (one_div_le_certaintyScore (M x))

/-- At certainty threshold $\tau = 0$, the fuzzy domain $D_{M, 0}$ equals $D$. -/
@[simp] lemma fuzzyDomain_zero_eq_self {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) : fuzzyDomain D M 0 = D :=
  fuzzyDomain_eq_self_of_lt D M (by positivity)

/-- When $1 \le \tau$, the fuzzy domain $D_{M, \tau}$ is empty. -/
lemma fuzzyDomain_eq_empty_of_ge_one {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) {τ : ℝ} (hτ : 1 ≤ τ) :
    fuzzyDomain D M τ = ∅ := by
  ext x; simp only [mem_fuzzyDomain_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun _ ↦ le_trans (certaintyScore_le_one (M x)) hτ

/-! ### Certainty threshold schedules -/

/-- The exponential threshold schedule $\sigma(x) = (\exp(1 + e^x))^{-1}$. -/
noncomputable def certaintyThresholdSchedule (x : ℝ) : ℝ :=
  (Real.exp (1 + Real.exp x))⁻¹

lemma certaintyThresholdSchedule_def (x : ℝ) :
    certaintyThresholdSchedule x = (Real.exp (1 + Real.exp x))⁻¹ := by rfl

/-- The certainty threshold schedule $\sigma(x) = (\exp(1 + e^x))^{-1}$ is strictly positive. -/
lemma certaintyThresholdSchedule_pos (x : ℝ) : 0 < certaintyThresholdSchedule x :=
  inv_pos.2 (Real.exp_pos (1 + Real.exp x))

/-- The certainty threshold schedule $\sigma(x) = (\exp(1 + e^x))^{-1}$ is strictly less than
`1`. -/
lemma certaintyThresholdSchedule_lt_one (x : ℝ) : certaintyThresholdSchedule x < 1 := by
  rw [certaintyThresholdSchedule_def, inv_lt_one₀ (Real.exp_pos (1 + Real.exp x)),
    Real.one_lt_exp_iff]
  linarith [Real.exp_pos x]

/-- The certainty threshold schedule $\sigma(x) = (\exp(1 + e^x))^{-1}$ is strictly decreasing. -/
lemma strictAnti_certaintyThresholdSchedule : StrictAnti certaintyThresholdSchedule := by
  intro x₁ x₂ hlt
  rw [certaintyThresholdSchedule_def, certaintyThresholdSchedule_def]
  have h1 : 1 + Real.exp x₁ < 1 + Real.exp x₂ := by linarith [Real.exp_lt_exp.2 hlt]
  exact inv_strictAnti₀ (Real.exp_pos (1 + Real.exp x₁)) (Real.exp_lt_exp.2 h1)

/-- Under Mathlib's logistic sigmoid threshold schedule `Real.sigmoid`, increasing the parameter
shrinks the fuzzy domain: $x_1 \le x_2 \implies D_{M, \mathrm{sigmoid}(x_2)} \subseteq
D_{M, \mathrm{sigmoid}(x_1)}$. -/
lemma fuzzyDomain_antitone_sigmoid {α : Type*} {d : ℕ} (D : Set α)
    (M : α → Convexity.StdSimplex ℝ (Fin (d + 1))) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    fuzzyDomain D M (Real.sigmoid x₂) ⊆ fuzzyDomain D M (Real.sigmoid x₁) :=
  fuzzyDomain_antitone D M (Real.sigmoid_strictMono.monotone hx)

/-! ### Refined fuzzy-domain ensemble combiner and voting -/

/-- The refined fuzzy-domain ensemble combiner of a finite family of simplex-valued classifiers
`M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))` at certainty threshold `τ : ℝ`, summing the
class-`j` prediction `(M i x).weights j` over all classifiers `i : ι` whose certainty at `x`
exceeds `τ`. -/
noncomputable def refinedFuzzyCombine {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) (x : α) : Fin (d + 1) → ℝ :=
  fun j ↦ ∑ i : ι, if τ < certaintyScore (M i x) then (M i x).weights j else 0

@[simp] lemma refinedFuzzyCombine_apply {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) (x : α) (j : Fin (d + 1)) :
    refinedFuzzyCombine M τ x j =
      ∑ i : ι, if τ < certaintyScore (M i x) then (M i x).weights j else 0 := by rfl

/-- Every coordinate of `refinedFuzzyCombine M τ x` is non-negative. -/
lemma refinedFuzzyCombine_nonneg {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) (x : α) (j : Fin (d + 1)) :
    0 ≤ refinedFuzzyCombine M τ x j := by
  rw [refinedFuzzyCombine_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (M i x).weights_nonneg j
  · exact le_rfl

/-- When $\tau < \frac{1}{d + 1}$, every classifier's fuzzy domain contains $x$, so
`refinedFuzzyCombine M τ x j` reduces to the unthresholded sum $\sum_{i \in \iota} M_i(x)_j$ over
all classifiers in the ensemble. -/
lemma refinedFuzzyCombine_eq_sum_of_lt {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) {τ : ℝ} (hτ : τ < 1 / (d + 1 : ℝ))
    (x : α) (j : Fin (d + 1)) :
    refinedFuzzyCombine M τ x j = ∑ i : ι, (M i x).weights j := by
  rw [refinedFuzzyCombine_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · exact False.elim (h (lt_of_lt_of_le hτ (one_div_le_certaintyScore (M i x))))

/-- At certainty threshold $\tau = 0$, the refined fuzzy-domain ensemble combiner equals the sum
of predictions across all classifiers in the ensemble. -/
lemma refinedFuzzyCombine_zero_eq_sum_all {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) (x : α) (j : Fin (d + 1)) :
    refinedFuzzyCombine M 0 x j = ∑ i : ι, (M i x).weights j :=
  refinedFuzzyCombine_eq_sum_of_lt M (by positivity) x j

/-- When $1 \le \tau$, no classifier in the ensemble has certainty exceeding $\tau$, so
`refinedFuzzyCombine M τ x j = 0`. -/
lemma refinedFuzzyCombine_eq_zero_of_ge_one {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) {τ : ℝ} (hτ : 1 ≤ τ)
    (x : α) (j : Fin (d + 1)) :
    refinedFuzzyCombine M τ x j = 0 := by
  rw [refinedFuzzyCombine_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · exact False.elim (not_lt_of_ge (le_trans (certaintyScore_le_one (M i x)) hτ) h)
  · rfl

/-- The refined fuzzy-domain ensemble class prediction at threshold `τ`, selecting the target class
in `Fin (d + 1)` that maximizes `refinedFuzzyCombine M τ x`. -/
noncomputable def refinedFuzzyVote {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) (x : α) : Fin (d + 1) :=
  indexMax (refinedFuzzyCombine M τ x)

lemma refinedFuzzyVote_def {ι α : Type*} [Fintype ι] {d : ℕ}
    (M : ι → α → Convexity.StdSimplex ℝ (Fin (d + 1))) (τ : ℝ) (x : α) :
    refinedFuzzyVote M τ x = indexMax (refinedFuzzyCombine M τ x) := by rfl

end Papers.arxiv_2407_16177
