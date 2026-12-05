module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Cristina Maria Pacurar,
   Bessem Samet, "Fixed point results for contractions of polynomial type", arXiv:2406.03446,
   https://arxiv.org/abs/2406.03446, DOI: https://doi.org/10.1515/dema-2025-0098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03446.PicardPreliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Polynomial Contractions, Picard Continuity, and Fixed-Point Theorems

Formalization of Sections 1 and 2 (theory) of Mohamed Jleli, Cristina Maria Păcurar, and Bessem
Samet, *Fixed point results for contractions of polynomial type*, `arXiv:2406.03446`
(`main.tex`), proved under standard Lean axioms over
`Papers.«arxiv-2406.03446».PicardPreliminaries` (which exports `DiscreteMetric`,
`IsPicardContinuous`, `IsWeaklyPicardOperator`, `IsPicardOperator`, Example 2.8
`picardDiscontinuousIccMap`, and Banach/Berinde convergence bridges). Concrete example and
non-vacuity witnesses live in `Papers.«arxiv-2406.03446».PolynomialContractionExamples`. All
declarations in this module live in `namespace Papers.«arxiv-2406.03446»`.

## Main declarations

- `IsStrictAlmostContraction`, `IsStrictAlmostContraction.isWeaklyPicardOperator`,
  `IsKannanContraction`, `IsKannanContraction.isStrictAlmostContraction`,
  `IsKannanContraction.isPicardOperator`: strict-parameter Berinde almost contractions
  ($\lambda \in (0, 1)$, $\ell > 0$, Definition 1.1 & Theorem 1.2), Kannan contractions
  ($\lambda \in (0, 1/2)$), inclusion of Kannan mappings in Berinde almost contractions, and
  Picard convergence.
- `IsPolynomialContractionWith`, `IsPolynomialContraction`,
  `IsPolynomialContractionWith.isPicardOperator_of_isPicardContinuous`,
  `IsPolynomialContractionWith.isPicardOperator_of_continuous`: polynomial contractions of degree
  $k \ge 1$ (Definition 2.1) and fixed-point convergence under Picard continuity (Theorem 2.9,
  `\label{T2.10}`) or continuity (Theorem 2.2, `\label{T2.2}`).
- `IsPolynomialContractionWith.continuous_of_zero_of_bdd`,
  `IsPolynomialContractionWith.isPicardOperator_of_zero_of_bdd`: automatic continuity (Proposition
  2.3, `\label{PR2.3}`) and Picard operator structure (Corollary 2.4, `\label{CR2.4}`) when
  $a_0 \equiv 0$, $a_1, \dots, a_k$ are bounded above, and some $a_j \ge A_j > 0$.
- `IsConstPolynomialContractionWith`, `IsConstPolynomialContraction`,
  `IsConstPolynomialContraction.isPicardOperator`, `continuous_of_banach_contraction`,
  `isPicardOperator_of_banach_contraction`: positive-constant polynomial contractions (Corollary
  2.5, `\label{CR2.5}`) and Banach fixed-point recovery at $k = 1$, $a_1 = 1$ (Remark 1).

## Source correspondence

- Source file: `main.tex` (Sections 1–2, `lines 79–524`)
- `\label{sec1}` (`lines 79–123`):
  - `\label{Banach-CT}` (`lines 84–96`): `IsPicardOperator.of_contractingWith`,
    `continuous_of_banach_contraction`, `isPicardOperator_of_banach_contraction`,
    `existsUnique_fixedPt_of_banach_contraction`
  - Unnumbered Kannan contraction recall (`lines 97–101`): `IsKannanContraction`,
    `isKannanContraction_def`, `isKannanContraction_iff`,
    `IsKannanContraction.isStrictAlmostContraction`, `IsKannanContraction.isPicardOperator`,
    `IsKannanContraction.existsUnique_fixedPt`
  - `\label{def1.1}` (`lines 102–108`): `IsStrictAlmostContraction`,
    `isStrictAlmostContraction_def`, `isStrictAlmostContraction_iff`
  - `\label{T1.2}` (`lines 112–118`): `IsStrictAlmostContraction.isWeaklyPicardOperator`,
    `IsStrictAlmostContraction.nonempty_fixedPoints`,
    `IsStrictAlmostContraction.exists_fixedPt_tendsto_iterate`
- `\label{sec2}` (`lines 124–524`):
  - `\label{def2.1}` (`lines 129–135`): `IsPolynomialContractionWith`,
    `isPolynomialContractionWith_def`, `isPolynomialContractionWith_iff`,
    `IsPolynomialContraction`, `isPolynomialContraction_def`, `isPolynomialContraction_iff`,
    `IsPolynomialContractionWith.isPolynomialContraction`
  - `\label{T2.2}` (`lines 141–241`): `IsPolynomialContractionWith.sum_iterate_succ_le`,
    `IsPolynomialContractionWith.dist_iterate_succ_pow_le`,
    `IsPolynomialContractionWith.cauchySeq_iterate`,
    `IsPolynomialContractionWith.eq_of_isFixedPt`,
    `IsPolynomialContractionWith.isPicardOperator_of_continuous`,
    `IsPolynomialContractionWith.existsUnique_fixedPt_of_continuous`
  - `\label{PR2.3}` (`lines 245–283`): `IsPolynomialContractionWith.continuous_of_zero_of_bdd`
  - `\label{CR2.4}` (`lines 287–301`):
    `IsPolynomialContractionWith.isPicardOperator_of_zero_of_bdd`,
    `IsPolynomialContractionWith.existsUnique_fixedPt_of_zero_of_bdd`
  - `\label{CR2.5}` (`lines 306–312`): `IsConstPolynomialContractionWith`,
    `isConstPolynomialContractionWith_def`, `isConstPolynomialContractionWith_iff`,
    `IsConstPolynomialContraction`, `isConstPolynomialContraction_def`,
    `isConstPolynomialContraction_iff`, `IsConstPolynomialContractionWith.continuous`,
    `IsConstPolynomialContractionWith.isConstPolynomialContraction`,
    `IsConstPolynomialContractionWith.toIsPolynomialContractionWith`,
    `IsConstPolynomialContractionWith.isPicardOperator`,
    `IsConstPolynomialContractionWith.existsUnique_fixedPt`,
    `IsConstPolynomialContraction.isPicardOperator`,
    `IsConstPolynomialContraction.existsUnique_fixedPt`
  - Remark 1 on Banach recovery (`lines 314–319`): `isConstPolynomialContractionWith_one_iff`,
    `isPicardOperator_of_banach_contraction`
  - `\label{ddef-2.8}` (Definition 2.7, `lines 393–402`) and `\label{ex2.9}` (Example 2.8,
    `lines 405–427`): see `Papers.«arxiv-2406.03446».PicardPreliminaries`
  - `\label{T2.10}` (Theorem 2.9, `lines 429–459`):
    `IsPolynomialContractionWith.isPicardOperator_of_isPicardContinuous`,
    `IsPolynomialContractionWith.existsUnique_fixedPt_of_isPicardContinuous`
  - `\label{ex2.7}` (Example 2.6, `lines 323–389`) and `\label{ex2.10}` (Example 2.10,
    `lines 463–523`): see `Papers.«arxiv-2406.03446».PolynomialContractionExamples`

## Proof notes

All definitions, theorems, propositions, corollaries, and examples in Sections 1 and 2 hold
unconditionally as stated; in the Cauchy-sequence proof of `\label{T2.2}`, taking real $1 / j$
powers directly on $d(z_n, z_{n+1})^j \le \sigma_{j,0} \lambda^n$ avoids the invalid subadditivity
step for $d^j$ on line 201 of `main.tex`.
-/

public section

namespace Papers.arxiv_2406_03446

open Filter Function Metric Set
open scoped Topology NNReal

/-! ### Strict Berinde Almost Contractions and Kannan Contractions -/

section StrictAlmostContraction

/-- Definition 1.1 (`\label{def1.1}`): a self-mapping $T : X \to X$ on a pseudometric space is a
strict Berinde almost contraction if there exist $\lambda \in (0, 1)$ and $\ell > 0$ such that
$d(Tx, Ty) \le \lambda \, d(x, y) + \ell \, d(y, Tx)$ for all $x, y \in X$. -/
def IsStrictAlmostContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ lam l : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < l ∧
    ∀ x y, dist (T x) (T y) ≤ lam * dist x y + l * dist y (T x)

/-- Explicit unapplied definition of `IsStrictAlmostContraction`. -/
lemma isStrictAlmostContraction_def {X : Type*} [PseudoMetricSpace X] :
    (IsStrictAlmostContraction : (X → X) → Prop) = fun T ↦
      ∃ lam l : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < l ∧
        ∀ x y, dist (T x) (T y) ≤ lam * dist x y + l * dist y (T x) := by rfl

/-- Unfolding characterization of `IsStrictAlmostContraction T`. -/
@[grind =] lemma isStrictAlmostContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsStrictAlmostContraction T ↔
      ∃ lam l : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < l ∧
        ∀ x y, dist (T x) (T y) ≤ lam * dist x y + l * dist y (T x) := by rfl

namespace IsStrictAlmostContraction

/-- Theorem 1.2(ii) (`\label{T1.2}`): for every strict Berinde almost contraction on a complete
metric space and every initial point $z_0 \in X$, the Picard sequence $(T^{[n]}(z_0))_{n \ge 0}$
converges to a fixed point of $T$. -/
theorem exists_fixedPt_tendsto_iterate {X : Type*} [MetricSpace X] [CompleteSpace X] {T : X → X}
    (hT : IsStrictAlmostContraction T) (z₀ : X) :
    ∃ z ∈ fixedPoints T, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z) := by
  obtain ⟨lam, l, hlam₀, hlam₁, hl, hbound⟩ := hT
  exact exists_fixedPt_tendsto_iterate_of_berinde hlam₀.le hlam₁ hl.le hbound z₀

/-- Theorem 1.2 (`\label{T1.2}`): every strict Berinde almost contraction on a nonempty complete
metric space is a weakly Picard operator: its fixed-point set is nonempty and every Picard orbit
converges to a fixed point. -/
theorem isWeaklyPicardOperator {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsStrictAlmostContraction T) : IsWeaklyPicardOperator T :=
  IsWeaklyPicardOperator.of_forall_tendsto hT.exists_fixedPt_tendsto_iterate

/-- Theorem 1.2(i) (`\label{T1.2}`): every strict Berinde almost contraction on a nonempty complete
metric space admits at least one fixed point. -/
theorem nonempty_fixedPoints {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsStrictAlmostContraction T) : (fixedPoints T).Nonempty :=
  (isWeaklyPicardOperator_iff.mp hT.isWeaklyPicardOperator).1

end IsStrictAlmostContraction

/-- Kannan's contraction condition recalled in Section 1 (`main.tex`, lines 97–100): there exists
$\lambda \in (0, 1 / 2)$ such that $d(Tx, Ty) \le \lambda [d(x, Tx) + d(y, Ty)]$ for all
$x, y \in X$. -/
def IsKannanContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 / 2 ∧
    ∀ x y, dist (T x) (T y) ≤ lam * (dist x (T x) + dist y (T y))

/-- Explicit unapplied definition of `IsKannanContraction`. -/
lemma isKannanContraction_def {X : Type*} [PseudoMetricSpace X] :
    (IsKannanContraction : (X → X) → Prop) = fun T ↦
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 / 2 ∧
        ∀ x y, dist (T x) (T y) ≤ lam * (dist x (T x) + dist y (T y)) := by rfl

/-- Unfolding characterization of `IsKannanContraction T`. -/
@[grind =] lemma isKannanContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsKannanContraction T ↔
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 / 2 ∧
        ∀ x y, dist (T x) (T y) ≤ lam * (dist x (T x) + dist y (T y)) := by rfl

namespace IsKannanContraction

/-- Every Kannan contraction is a strict Berinde almost contraction (`main.tex`, line 101) with
parameters $\lambda' = \lambda / (1 - \lambda) \in (0, 1)$ and
$\ell = 2\lambda / (1 - \lambda) > 0$. -/
theorem isStrictAlmostContraction {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : IsKannanContraction T) : IsStrictAlmostContraction T := by
  obtain ⟨lam, hlam₀, hlam₁, hbound⟩ := hT
  have h1lam : 0 < 1 - lam := by linarith
  refine ⟨lam / (1 - lam), 2 * lam / (1 - lam), div_pos hlam₀ h1lam,
    (div_lt_one h1lam).mpr (by linarith), div_pos (by linarith) h1lam, fun x y ↦ ?_⟩
  have htri₁ : dist x (T x) ≤ dist x y + dist y (T x) := dist_triangle x y (T x)
  have htri₂ : dist y (T y) ≤ dist y (T x) + dist (T x) (T y) := dist_triangle y (T x) (T y)
  have hlin : (1 - lam) * dist (T x) (T y) ≤ lam * dist x y + 2 * lam * dist y (T x) := by
    nlinarith [hbound x y]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀' h1lam]
  exact hlin

/-- Kannan's fixed-point theorem (`main.tex`, lines 99–100): every Kannan contraction on a
nonempty complete metric space satisfies ($B_1$) and ($B_2$), i.e., is a Picard operator. -/
theorem isPicardOperator {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X}
    (hT : IsKannanContraction T) : IsPicardOperator T := by
  have hwp : IsWeaklyPicardOperator T := hT.isStrictAlmostContraction.isWeaklyPicardOperator
  obtain ⟨lam, _, _, hbound⟩ := hT
  have huniq : ∀ u v : X, IsFixedPt T u → IsFixedPt T v → u = v := fun u v hu hv ↦ by
    apply dist_eq_zero.mp
    have hle := hbound u v
    rw [hu.eq, hv.eq, dist_self, dist_self, add_zero, mul_zero] at hle
    exact le_antisymm hle dist_nonneg
  obtain ⟨⟨z, hz⟩, htend⟩ := isWeaklyPicardOperator_iff.mp hwp
  rw [isPicardOperator_iff]
  refine ⟨z, hz, fun w hw ↦ huniq w z hw hz, fun z₀ ↦ ?_⟩
  obtain ⟨w, hw, hw_lim⟩ := htend z₀
  exact huniq w z hw hz ▸ hw_lim

/-- Every Kannan contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsKannanContraction T) : ∃! z : X, IsFixedPt T z :=
  hT.isPicardOperator.existsUnique_fixedPt

end IsKannanContraction

end StrictAlmostContraction

section PolynomialContraction

/-- Definition 2.1 (`\label{def2.1}`, `\eqref{SPC}`): a self-mapping $T : X \to X$ on a
pseudometric space is a polynomial contraction of degree $k \ge 1$ with contraction constant
$\lambda \in (0, 1)$ and nonnegative coefficient family
$a : \mathrm{Fin}(k + 1) \to X \to X \to \mathbb{R}$ if
$\sum_{i=0}^k a_i(Tx, Ty) \, d(Tx, Ty)^i \le \lambda \sum_{i=0}^k a_i(x, y) \, d(x, y)^i$
for all $x, y \in X$. -/
def IsPolynomialContractionWith {X : Type*} [PseudoMetricSpace X] (k : ℕ) (lam : ℝ)
    (a : Fin (k + 1) → X → X → ℝ) (T : X → X) : Prop :=
  1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i x y, 0 ≤ a i x y) ∧
    ∀ x y, ∑ i : Fin (k + 1), a i (T x) (T y) * dist (T x) (T y) ^ (i : ℕ) ≤
      lam * ∑ i : Fin (k + 1), a i x y * dist x y ^ (i : ℕ)

/-- Explicit unapplied definition of `IsPolynomialContractionWith`. -/
lemma isPolynomialContractionWith_def {X : Type*} [PseudoMetricSpace X] (k : ℕ) (lam : ℝ)
    (a : Fin (k + 1) → X → X → ℝ) :
    IsPolynomialContractionWith k lam a = fun T ↦
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i x y, 0 ≤ a i x y) ∧
        ∀ x y, ∑ i : Fin (k + 1), a i (T x) (T y) * dist (T x) (T y) ^ (i : ℕ) ≤
          lam * ∑ i : Fin (k + 1), a i x y * dist x y ^ (i : ℕ) := by rfl

/-- Unfolding characterization of `IsPolynomialContractionWith k lam a T`. -/
@[grind =] lemma isPolynomialContractionWith_iff {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    {lam : ℝ} {a : Fin (k + 1) → X → X → ℝ} {T : X → X} :
    IsPolynomialContractionWith k lam a T ↔
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i x y, 0 ≤ a i x y) ∧
        ∀ x y, ∑ i : Fin (k + 1), a i (T x) (T y) * dist (T x) (T y) ^ (i : ℕ) ≤
          lam * ∑ i : Fin (k + 1), a i x y * dist x y ^ (i : ℕ) := by rfl

/-- Existential polynomial contraction predicate (`\label{def2.1}`): there exist a degree
$k \ge 1$, a contraction constant $\lambda \in (0, 1)$, and nonnegative coefficients
$a : \mathrm{Fin}(k + 1) \to X \to X \to \mathbb{R}$ satisfying
`IsPolynomialContractionWith k lam a T`. -/
def IsPolynomialContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ (k : ℕ) (lam : ℝ) (a : Fin (k + 1) → X → X → ℝ), IsPolynomialContractionWith k lam a T

/-- Explicit unapplied definition of `IsPolynomialContraction`. -/
lemma isPolynomialContraction_def {X : Type*} [PseudoMetricSpace X] :
    (IsPolynomialContraction : (X → X) → Prop) = fun T ↦
      ∃ (k : ℕ) (lam : ℝ) (a : Fin (k + 1) → X → X → ℝ),
        IsPolynomialContractionWith k lam a T := by rfl

/-- Unfolding characterization of `IsPolynomialContraction T`. -/
@[grind =] lemma isPolynomialContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsPolynomialContraction T ↔
      ∃ (k : ℕ) (lam : ℝ) (a : Fin (k + 1) → X → X → ℝ),
        IsPolynomialContractionWith k lam a T := by rfl

namespace IsPolynomialContractionWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ}
  {a : Fin (k + 1) → X → X → ℝ} {T : X → X}

/-- Packaging explicit parameters `(k, lam, a)` yields `IsPolynomialContraction T`. -/
theorem isPolynomialContraction (hT : IsPolynomialContractionWith k lam a T) :
    IsPolynomialContraction T := ⟨k, lam, a, hT⟩

private lemma term_le_sum (hT : IsPolynomialContractionWith k lam a T) {j : Fin (k + 1)} {A : ℝ}
    (hA : ∀ x y, A ≤ a j x y) (x y : X) :
    A * dist x y ^ (j : ℕ) ≤ ∑ i : Fin (k + 1), a i x y * dist x y ^ (i : ℕ) := by
  calc A * dist x y ^ (j : ℕ)
      ≤ a j x y * dist x y ^ (j : ℕ) :=
        mul_le_mul_of_nonneg_right (hA x y) (pow_nonneg dist_nonneg _)
    _ ≤ ∑ i : Fin (k + 1), a i x y * dist x y ^ (i : ℕ) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hT.2.2.2.1 i x y) (pow_nonneg dist_nonneg _))
          (Finset.mem_univ j)

/-- Equation `\eqref{S2}` (`main.tex`, line 180): along any Picard orbit $z_n = T^{[n]}(z_0)$ of a
polynomial contraction, the polynomial step-sum decays geometrically by $\lambda^n$. -/
theorem sum_iterate_succ_le (hT : IsPolynomialContractionWith k lam a T) (z₀ : X) (n : ℕ) :
    ∑ i : Fin (k + 1),
        a i (T^[n] z₀) (T^[n + 1] z₀) * dist (T^[n] z₀) (T^[n + 1] z₀) ^ (i : ℕ) ≤
      lam ^ n * ∑ i : Fin (k + 1), a i z₀ (T z₀) * dist z₀ (T z₀) ^ (i : ℕ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : ∑ i : Fin (k + 1),
          a i (T^[m + 1] z₀) (T^[m + 2] z₀) * dist (T^[m + 1] z₀) (T^[m + 2] z₀) ^ (i : ℕ) ≤
        lam * ∑ i : Fin (k + 1),
          a i (T^[m] z₀) (T^[m + 1] z₀) * dist (T^[m] z₀) (T^[m + 1] z₀) ^ (i : ℕ) := by
      simpa only [iterate_succ_apply'] using hT.2.2.2.2 (T^[m] z₀) (T^[m + 1] z₀)
    calc ∑ i : Fin (k + 1),
          a i (T^[m + 1] z₀) (T^[m + 2] z₀) * dist (T^[m + 1] z₀) (T^[m + 2] z₀) ^ (i : ℕ)
        ≤ lam * ∑ i : Fin (k + 1),
            a i (T^[m] z₀) (T^[m + 1] z₀) * dist (T^[m] z₀) (T^[m + 1] z₀) ^ (i : ℕ) := hstep
      _ ≤ lam * (lam ^ m * ∑ i : Fin (k + 1), a i z₀ (T z₀) * dist z₀ (T z₀) ^ (i : ℕ)) :=
          mul_le_mul_of_nonneg_left ih hT.2.1.le
      _ = lam ^ (m + 1) * ∑ i : Fin (k + 1), a i z₀ (T z₀) * dist z₀ (T z₀) ^ (i : ℕ) := by
          rw [pow_succ', mul_assoc]

/-- Equation `\eqref{S3}` (`main.tex`, lines 192–197): whenever $a_j(x, y) \ge A > 0$, the $j$-th
power of the consecutive step distance satisfies
$d(z_n, z_{n+1})^j \le \lambda^n A^{-1} \sum_{i=0}^k a_i(z_0, Tz_0) d(z_0, Tz_0)^i$. -/
theorem dist_iterate_succ_pow_le (hT : IsPolynomialContractionWith k lam a T) {j : Fin (k + 1)}
    {A : ℝ} (hA₀ : 0 < A) (hAj : ∀ x y, A ≤ a j x y) (z₀ : X) (n : ℕ) :
    dist (T^[n] z₀) (T^[n + 1] z₀) ^ (j : ℕ) ≤
      lam ^ n * (A⁻¹ * ∑ i : Fin (k + 1), a i z₀ (T z₀) * dist z₀ (T z₀) ^ (i : ℕ)) := by
  rw [← mul_assoc, mul_comm (lam ^ n), mul_assoc, le_inv_mul_iff₀ hA₀]
  exact (hT.term_le_sum hAj (T^[n] z₀) (T^[n + 1] z₀)).trans (hT.sum_iterate_succ_le z₀ n)

/-- Every Picard orbit $(T^{[n]}(z_0))_{n \ge 0}$ of a polynomial contraction on a pseudometric
space is Cauchy whenever some positive-degree coefficient $a_j$ ($1 \le j \le k$) is uniformly
bounded below by a positive constant $A > 0$. -/
theorem cauchySeq_iterate (hT : IsPolynomialContractionWith k lam a T)
    (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) := by
  obtain ⟨j, hj, A, hA₀, hAj⟩ := hA
  have hj_pos_nat : 0 < (j : ℕ) := Nat.lt_of_lt_of_le Nat.zero_lt_one hj
  have hj_ne : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj_pos_nat
  let r : ℝ := ((j : ℕ) : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr hj_pos_nat)
  let S₀ : ℝ := ∑ i : Fin (k + 1), a i z₀ (T z₀) * dist z₀ (T z₀) ^ (i : ℕ)
  have hS₀_nonneg : 0 ≤ S₀ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hT.2.2.2.1 i z₀ (T z₀)) (pow_nonneg dist_nonneg _)
  have hσ_nonneg : 0 ≤ S₀ / A := div_nonneg hS₀_nonneg hA₀.le
  refine cauchySeq_of_le_geometric (lam ^ r) ((S₀ / A) ^ r)
    (Real.rpow_lt_one hT.2.1.le hT.2.2.1 hr_pos) fun n ↦ ?_
  have hpow_le : dist (T^[n] z₀) (T^[n + 1] z₀) ^ (j : ℕ) ≤ S₀ / A * lam ^ n := by
    simpa only [div_eq_inv_mul, mul_comm (lam ^ n)] using
      hT.dist_iterate_succ_pow_le hA₀ hAj z₀ n
  calc dist (T^[n] z₀) (T^[n + 1] z₀)
      = (dist (T^[n] z₀) (T^[n + 1] z₀) ^ (j : ℕ)) ^ r :=
        (Real.pow_rpow_inv_natCast dist_nonneg hj_ne).symm
    _ ≤ (S₀ / A * lam ^ n) ^ r :=
        Real.rpow_le_rpow (pow_nonneg dist_nonneg _) hpow_le hr_pos.le
    _ = (S₀ / A) ^ r * (lam ^ n) ^ r := Real.mul_rpow hσ_nonneg (pow_nonneg hT.2.1.le n)
    _ = (S₀ / A) ^ r * (lam ^ r) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT.2.1.le, mul_comm (n : ℝ) r,
          Real.rpow_mul hT.2.1.le, Real.rpow_natCast]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {k : ℕ} {lam : ℝ}
  {a : Fin (k + 1) → X → X → ℝ} {T : X → X}

/-- Uniqueness step in Theorem 2.2 (`\eqref{S4}`, `main.tex` lines 221–240): any two fixed points
of a polynomial contraction on a metric space are equal whenever at least one coefficient $a_j$ is
uniformly bounded below by a positive constant $A > 0$. -/
theorem eq_of_isFixedPt (hT : IsPolynomialContractionWith k lam a T) {j : Fin (k + 1)} {A : ℝ}
    (hA₀ : 0 < A) (hAj : ∀ x y, A ≤ a j x y) {z w : X} (hz : IsFixedPt T z) (hw : IsFixedPt T w) :
    z = w := by
  by_contra hne
  have hS_pos : 0 < ∑ i : Fin (k + 1), a i z w * dist z w ^ (i : ℕ) :=
    lt_of_lt_of_le (mul_pos hA₀ (pow_pos (dist_pos.mpr hne) (j : ℕ))) (hT.term_le_sum hAj z w)
  have hS_le : ∑ i : Fin (k + 1), a i z w * dist z w ^ (i : ℕ) ≤
      lam * ∑ i : Fin (k + 1), a i z w * dist z w ^ (i : ℕ) := by
    simpa only [hz.eq, hw.eq] using hT.2.2.2.2 z w
  linarith [mul_lt_of_lt_one_left hS_pos hT.2.2.1]

/-- Proposition 2.3 (`\label{PR2.3}`): on any metric space, a polynomial contraction $T$ is
automatically continuous whenever (i) $a_0(x, y) = 0$ for all $x, y \in X$, (ii) every
positive-degree coefficient $a_i$ ($1 \le i \le k$) is bounded above by $B_i > 0$, and (iii) at
least one positive-degree coefficient $a_j$ ($1 \le j \le k$) is bounded below by $A_j > 0$. -/
theorem continuous_of_zero_of_bdd (hT : IsPolynomialContractionWith k lam a T)
    (ha₀ : ∀ x y, a 0 x y = 0)
    (hB : ∀ i : Fin (k + 1), 1 ≤ (i : ℕ) → ∃ B > 0, ∀ x y, a i x y ≤ B)
    (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) :
    Continuous T := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  obtain ⟨j, hj, A, hA₀, hAj⟩ := hA
  choose B _ hB_le using fun i : Fin k ↦ hB i.succ (Nat.le_add_left 1 i)
  have hpow_bound : ∀ x : X,
      dist (T x) (T u) ^ (j : ℕ) ≤
        A⁻¹ * (lam * ∑ i : Fin k, B i * dist x u ^ ((i : ℕ) + 1)) := fun x ↦ by
    have hlhs := (hT.term_le_sum hAj (T x) (T u)).trans (hT.2.2.2.2 x u)
    have hrhs : ∑ i : Fin (k + 1), a i x u * dist x u ^ (i : ℕ) ≤
        ∑ i : Fin k, B i * dist x u ^ ((i : ℕ) + 1) := by
      rw [Fin.sum_univ_succ, ha₀ x u, zero_mul, zero_add]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [Fin.val_succ]
        exact mul_le_mul_of_nonneg_right (hB_le i x u) (pow_nonneg dist_nonneg _)
    exact (le_inv_mul_iff₀ hA₀).mpr (hlhs.trans (mul_le_mul_of_nonneg_left hrhs hT.2.1.le))
  have hdist_u : Tendsto (fun x : X ↦ dist x u) (𝓝 u) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have hsum_zero : Tendsto
      (fun x : X ↦ A⁻¹ * (lam * ∑ i : Fin k, B i * dist x u ^ ((i : ℕ) + 1))) (𝓝 u) (𝓝 0) := by
    have hinner : ∀ s : Finset (Fin k),
        Tendsto (fun x : X ↦ ∑ i ∈ s, B i * dist x u ^ ((i : ℕ) + 1)) (𝓝 u) (𝓝 0) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | insert i s hi ih =>
        have hp : Tendsto (fun x : X ↦ B i * dist x u ^ ((i : ℕ) + 1)) (𝓝 u) (𝓝 0) := by
          simpa only [zero_pow (Nat.succ_ne_zero i), mul_zero] using
            (hdist_u.pow ((i : ℕ) + 1)).const_mul (B i)
        simpa only [Finset.sum_insert hi, add_zero] using hp.add ih
    simpa only [mul_zero] using ((hinner Finset.univ).const_mul lam).const_mul A⁻¹
  have hpow_zero : Tendsto (fun x : X ↦ dist (T x) (T u) ^ (j : ℕ)) (𝓝 u) (𝓝 0) :=
    squeeze_zero (fun _ ↦ pow_nonneg dist_nonneg _) hpow_bound hsum_zero
  have hj_pos_nat : 0 < (j : ℕ) := Nat.lt_of_lt_of_le Nat.zero_lt_one hj
  have hj_ne : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj_pos_nat
  have hr_pos : (0 : ℝ) < ((j : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hj_pos_nat)
  exact (hpow_zero.rpow_const_nhds_zero hr_pos).congr fun x ↦
    Real.pow_rpow_inv_natCast dist_nonneg hj_ne

end Metric

section CompleteMetric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℕ} {lam : ℝ}
  {a : Fin (k + 1) → X → X → ℝ} {T : X → X}

/-- Theorem 2.9 (`\label{T2.10}`): every Picard-continuous polynomial contraction on a nonempty
complete metric space whose positive-degree coefficients admit at least one uniform positive lower
bound is a Picard operator: it admits a unique fixed point $z^\ast \in X$, and every Picard orbit
$(T^{[n]}(z_0))_{n \ge 0}$ converges to $z^\ast$. -/
theorem isPicardOperator_of_isPicardContinuous (hT : IsPolynomialContractionWith k lam a T)
    (hpic : IsPicardContinuous T)
    (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) :
    IsPicardOperator T := by
  rw [isPicardOperator_iff]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcauchy : ∀ z₀ : X, CauchySeq (fun n ↦ T^[n] z₀) := hT.cauchySeq_iterate hA
  obtain ⟨j, _, A, hA₀, hAj⟩ := hA
  obtain ⟨zStar, hzStar_lim⟩ := cauchySeq_tendsto_of_complete (hcauchy x₀)
  have hzStar_fix : IsFixedPt T zStar := hpic.isFixedPt_of_tendsto_iterate hzStar_lim
  refine ⟨zStar, hzStar_fix, fun w hw ↦ hT.eq_of_isFixedPt hA₀ hAj hw hzStar_fix, fun z₀ ↦ ?_⟩
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete (hcauchy z₀)
  exact hT.eq_of_isFixedPt hA₀ hAj (hpic.isFixedPt_of_tendsto_iterate hw_lim) hzStar_fix ▸ hw_lim

/-- Unique fixed-point form of Theorem 2.9 (`\label{T2.10}`). -/
theorem existsUnique_fixedPt_of_isPicardContinuous (hT : IsPolynomialContractionWith k lam a T)
    (hpic : IsPicardContinuous T)
    (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) :
    ∃! z : X, IsFixedPt T z :=
  (hT.isPicardOperator_of_isPicardContinuous hpic hA).existsUnique_fixedPt

/-- Theorem 2.2 (`\label{T2.2}`): every continuous polynomial contraction on a nonempty complete
metric space whose positive-degree coefficients admit at least one uniform positive lower bound is
a Picard operator: it admits a unique fixed point $z^\ast \in X$, and every Picard orbit
$(T^{[n]}(z_0))_{n \ge 0}$ converges to $z^\ast$. -/
theorem isPicardOperator_of_continuous (hT : IsPolynomialContractionWith k lam a T)
    (hcont : Continuous T) (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) :
    IsPicardOperator T :=
  hT.isPicardOperator_of_isPicardContinuous (IsPicardContinuous.of_continuous hcont) hA

/-- Unique fixed-point form of Theorem 2.2 (`\label{T2.2}`). -/
theorem existsUnique_fixedPt_of_continuous (hT : IsPolynomialContractionWith k lam a T)
    (hcont : Continuous T) (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) :
    ∃! z : X, IsFixedPt T z :=
  (hT.isPicardOperator_of_continuous hcont hA).existsUnique_fixedPt

/-- Corollary 2.4 (`\label{CR2.4}`): on a nonempty complete metric space, any polynomial
contraction with $a_0 \equiv 0$, bounded positive-degree coefficients, and at least one
positive-degree coefficient bounded away from zero is a Picard operator. -/
theorem isPicardOperator_of_zero_of_bdd (hT : IsPolynomialContractionWith k lam a T)
    (ha₀ : ∀ x y, a 0 x y = 0)
    (hB : ∀ i : Fin (k + 1), 1 ≤ (i : ℕ) → ∃ B > 0, ∀ x y, a i x y ≤ B)
    (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) :
    IsPicardOperator T :=
  hT.isPicardOperator_of_continuous (hT.continuous_of_zero_of_bdd ha₀ hB hA) hA

/-- Unique fixed-point form of Corollary 2.4 (`\label{CR2.4}`). -/
theorem existsUnique_fixedPt_of_zero_of_bdd (hT : IsPolynomialContractionWith k lam a T)
    (ha₀ : ∀ x y, a 0 x y = 0)
    (hB : ∀ i : Fin (k + 1), 1 ≤ (i : ℕ) → ∃ B > 0, ∀ x y, a i x y ≤ B)
    (hA : ∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) :
    ∃! z : X, IsFixedPt T z :=
  (hT.isPicardOperator_of_zero_of_bdd ha₀ hB hA).existsUnique_fixedPt

end CompleteMetric

end IsPolynomialContractionWith

end PolynomialContraction

section ConstPolynomialContraction

/-- Constant-coefficient polynomial contraction (`\label{CR2.5}`, `\eqref{CT-CR2.5}`) of degree
$k \ge 1$ with contraction constant $\lambda \in (0, 1)$ and positive constants
$a_1, \dots, a_k > 0$ (indexed by `Fin k`):
$\sum_{i=1}^k a_i \, d(Tx, Ty)^i \le \lambda \sum_{i=1}^k a_i \, d(x, y)^i$ for all $x, y \in X$. -/
def IsConstPolynomialContractionWith {X : Type*} [PseudoMetricSpace X] (k : ℕ) (lam : ℝ)
    (a : Fin k → ℝ) (T : X → X) : Prop :=
  1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < a i) ∧
    ∀ x y, ∑ i : Fin k, a i * dist (T x) (T y) ^ ((i : ℕ) + 1) ≤
      lam * ∑ i : Fin k, a i * dist x y ^ ((i : ℕ) + 1)

/-- Explicit unapplied definition of `IsConstPolynomialContractionWith`. -/
lemma isConstPolynomialContractionWith_def {X : Type*} [PseudoMetricSpace X] (k : ℕ) (lam : ℝ)
    (a : Fin k → ℝ) :
    IsConstPolynomialContractionWith k lam a = fun T ↦
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < a i) ∧
        ∀ x y : X, ∑ i : Fin k, a i * dist (T x) (T y) ^ ((i : ℕ) + 1) ≤
          lam * ∑ i : Fin k, a i * dist x y ^ ((i : ℕ) + 1) := by rfl

/-- Unfolding characterization of `IsConstPolynomialContractionWith k lam a T`. -/
@[grind =] lemma isConstPolynomialContractionWith_iff {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    {lam : ℝ} {a : Fin k → ℝ} {T : X → X} :
    IsConstPolynomialContractionWith k lam a T ↔
      1 ≤ k ∧ 0 < lam ∧ lam < 1 ∧ (∀ i, 0 < a i) ∧
        ∀ x y, ∑ i : Fin k, a i * dist (T x) (T y) ^ ((i : ℕ) + 1) ≤
          lam * ∑ i : Fin k, a i * dist x y ^ ((i : ℕ) + 1) := by rfl

/-- Existential constant-coefficient polynomial contraction predicate (`\label{CR2.5}`). -/
def IsConstPolynomialContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ (k : ℕ) (lam : ℝ) (a : Fin k → ℝ), IsConstPolynomialContractionWith k lam a T

/-- Explicit unapplied definition of `IsConstPolynomialContraction`. -/
lemma isConstPolynomialContraction_def {X : Type*} [PseudoMetricSpace X] :
    (IsConstPolynomialContraction : (X → X) → Prop) = fun T ↦
      ∃ (k : ℕ) (lam : ℝ) (a : Fin k → ℝ),
        IsConstPolynomialContractionWith k lam a T := by rfl

/-- Unfolding characterization of `IsConstPolynomialContraction T`. -/
@[grind =] lemma isConstPolynomialContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsConstPolynomialContraction T ↔
      ∃ (k : ℕ) (lam : ℝ) (a : Fin k → ℝ),
        IsConstPolynomialContractionWith k lam a T := by rfl

namespace IsConstPolynomialContractionWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} {lam : ℝ} {a : Fin k → ℝ} {T : X → X}

/-- Packaging explicit parameters `(k, lam, a)` yields `IsConstPolynomialContraction T`. -/
theorem isConstPolynomialContraction (hT : IsConstPolynomialContractionWith k lam a T) :
    IsConstPolynomialContraction T := ⟨k, lam, a, hT⟩

/-- Every constant-coefficient polynomial contraction is a polynomial contraction with $a_0 = 0$
and constant positive-degree coefficients $a_{i+1}(x, y) = a_i$. -/
theorem toIsPolynomialContractionWith (hT : IsConstPolynomialContractionWith k lam a T) :
    IsPolynomialContractionWith k lam (Fin.cases 0 (fun i _ _ ↦ a i)) T := by
  refine ⟨hT.1, hT.2.1, hT.2.2.1, fun i _ _ ↦ ?_, fun x y ↦ ?_⟩
  · exact Fin.cases (by simp) (fun j ↦ (hT.2.2.2.1 j).le) i
  · simpa only [Fin.sum_univ_succ, Fin.cases_zero, Pi.zero_apply, zero_mul, zero_add,
      Fin.cases_succ, Fin.val_succ] using hT.2.2.2.2 x y

end PseudoMetric

/-- Every constant-coefficient polynomial contraction on a metric space is continuous. -/
theorem continuous {X : Type*} [MetricSpace X] {k : ℕ} {lam : ℝ} {a : Fin k → ℝ} {T : X → X}
    (hT : IsConstPolynomialContractionWith k lam a T) : Continuous T := by
  refine hT.toIsPolynomialContractionWith.continuous_of_zero_of_bdd (fun _ _ ↦ rfl)
    (fun i hi ↦ Fin.cases (fun h0 ↦ absurd h0 (by simp))
      (fun j _ ↦ ⟨a j, hT.2.2.2.1 j, fun _ _ ↦ le_rfl⟩) i hi) ?_
  let j₀ : Fin k := ⟨0, hT.1⟩
  exact ⟨j₀.succ, Nat.le_add_left 1 j₀, a j₀, hT.2.2.2.1 j₀, fun _ _ ↦ le_rfl⟩

/-- Corollary 2.5 (`\label{CR2.5}`): every constant-coefficient polynomial contraction on a
nonempty complete metric space is a Picard operator. -/
theorem isPicardOperator {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℕ}
    {lam : ℝ} {a : Fin k → ℝ} {T : X → X} (hT : IsConstPolynomialContractionWith k lam a T) :
    IsPicardOperator T := by
  let j₀ : Fin k := ⟨0, hT.1⟩
  exact hT.toIsPolynomialContractionWith.isPicardOperator_of_continuous hT.continuous
    ⟨j₀.succ, Nat.le_add_left 1 j₀, a j₀, hT.2.2.2.1 j₀, fun _ _ ↦ le_rfl⟩

/-- Unique fixed-point form of Corollary 2.5 (`\label{CR2.5}`). -/
theorem existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℕ}
    {lam : ℝ} {a : Fin k → ℝ} {T : X → X} (hT : IsConstPolynomialContractionWith k lam a T) :
    ∃! z : X, IsFixedPt T z :=
  hT.isPicardOperator.existsUnique_fixedPt

end IsConstPolynomialContractionWith

/-- Corollary 2.5 (`\label{CR2.5}`): every constant-coefficient polynomial contraction on a
nonempty complete metric space is a Picard operator. -/
theorem IsConstPolynomialContraction.isPicardOperator {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : IsConstPolynomialContraction T) :
    IsPicardOperator T := by
  obtain ⟨_, _, _, h⟩ := hT
  exact h.isPicardOperator

/-- Unique fixed-point form of Corollary 2.5 (`\label{CR2.5}`). -/
theorem IsConstPolynomialContraction.existsUnique_fixedPt {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : IsConstPolynomialContraction T) :
    ∃! z : X, IsFixedPt T z :=
  hT.isPicardOperator.existsUnique_fixedPt

/-- Remark 1 (`main.tex`, lines 314–319): at degree $k = 1$ with unit coefficient $a_1 = 1$,
`IsConstPolynomialContractionWith` reduces to the Banach contraction condition
$d(Tx, Ty) \le \lambda \, d(x, y)$ with $\lambda \in (0, 1)$. -/
theorem isConstPolynomialContractionWith_one_iff {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {T : X → X} :
    IsConstPolynomialContractionWith 1 lam (fun _ : Fin 1 ↦ (1 : ℝ)) T ↔
      0 < lam ∧ lam < 1 ∧ ∀ x y, dist (T x) (T y) ≤ lam * dist x y := by
  rw [isConstPolynomialContractionWith_iff]
  simp only [le_refl, true_and, zero_lt_one, implies_true, Fin.sum_univ_one, Fin.val_zero,
    zero_add, pow_one, one_mul]

/-- Every Banach contraction (`\label{Banach-CT}`, `main.tex` line 96) is continuous. -/
theorem continuous_of_banach_contraction {X : Type*} [MetricSpace X] {lam : ℝ} {T : X → X}
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hT : ∀ x y, dist (T x) (T y) ≤ lam * dist x y) :
    Continuous T :=
  (isConstPolynomialContractionWith_one_iff.mpr ⟨hlam₀, hlam₁, hT⟩).continuous

/-- Recovery of Banach's contraction mapping theorem (`\label{Banach-CT}`) from
constant-coefficient polynomial contractions at $k = 1$ and $a_1 = 1$ (`main.tex`, lines 314–319).
-/
theorem isPicardOperator_of_banach_contraction {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {lam : ℝ} {T : X → X} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ lam * dist x y) : IsPicardOperator T :=
  (isConstPolynomialContractionWith_one_iff.mpr ⟨hlam₀, hlam₁, hT⟩).isPicardOperator

/-- Unique fixed-point form ($B_1$) of Banach's contraction theorem (`\label{Banach-CT}`). -/
theorem existsUnique_fixedPt_of_banach_contraction {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {lam : ℝ} {T : X → X} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ lam * dist x y) : ∃! z : X, IsFixedPt T z :=
  (isPicardOperator_of_banach_contraction hlam₀ hlam₁ hT).existsUnique_fixedPt

end ConstPolynomialContraction

end Papers.arxiv_2406_03446
