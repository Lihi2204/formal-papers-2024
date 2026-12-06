module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Levin,
"Behaviour Preserving Extensions of Univariate and Bivariate Functions",
arXiv:2410.09423v1, https://arxiv.org/abs/2410.09423 (published in Advances in Quantum
Chemistry, Vol. 68, Academic Press, 2014, pp. 19-42).
Original paper copyright (c) 2014, 2024 David Levin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.CardinalSpline
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finite
import Papers.arxiv_2410_09423.SplineModels1D

/-!
# Bivariate Model-Spline Basis Functions (`arXiv:2410.09423`, Section 5.1)

Formalization of the bivariate model-spline basis theory and Section 5.1 index-range discrepancies
from David Levin, *"Behaviour Preserving Extensions of Univariate and Bivariate Functions"*
(`extension8.tex`, `arXiv:2410.09423v1`), building on
`Papers.arxiv_2410_09423.SplineModels1D`.

## Main declarations (`namespace Papers.arxiv_2410_09423`)

- **Bivariate model-splines (Eq. (33), Eq. (34), Eq. (35),
  lines 816–856)**: `gridBox2D`, `boundaryLayer2D`, `card_boundaryLayer2D`,
  `card_boundaryLayer2D_factored`, `card_boundaryLayer2D_six_eight`, `lastModelIdx2D`,
  `fillModelCoeff2D`, `fillModelCoeff2D_of_boundary`, `fillModelCoeff2D_of_interior`,
  `fillModelCoeff2D_model_ge`, `eq_fillModelCoeff2D_on_gridBox2D`, `splineSeqSpace2D`,
  `mem_splineSeqSpace2D_iff`, `splineSeqSpace2DEquiv`, `modelSplineBasis2D`, `modelSplineSpan2D`,
  `contDiff_modelSplineBasis2D`, `contDiff_of_mem_modelSplineSpan2D`,
  `modelSplineBasis2D_satisfies_on_square`, `mem_modelSplineSpan2D_satisfies_on_square`,
  `eq_zero_of_sum_gridBox2D_cardinalBicubic_eq_zero`, `bicubicSplineEvalOnSquare`,
  `bicubicSplineEvalOnSquare_eq_shiftSeries2D`, `injective_bicubicSplineEvalOnSquare`,
  `bicubicSpline_satisfies_on_square_iff`, `modelSplineSpace2D`,
  `span_modelSplineBasis2D_on_square_eq`, `linearIndependent_modelSplineBasis2D_on_square`,
  `linearIndependent_modelSplineBasis2D`, `finrank_modelSplineSpace2D`,
  `finrank_modelSplineSpace2D_eq`, `finrank_modelSplineSpace2D_six_eight`.
- **Formalization note witnesses (`arXiv:2410.09423v1`, Section 5.1, lines 833 & 840)**:
  `literalBoundaryLayer2D`, `card_literalBoundaryLayer2D`,
  `card_literalBoundaryLayer2D_six_eight`, `unboundedLiteralBoundaryLayer2D`,
  `unboundedLiteralBoundaryLayer2D_eq_gridBox2D`, `card_unboundedLiteralBoundaryLayer2D`,
  `card_unboundedLiteralBoundaryLayer2D_six_eight`, `exists_literal_range_violates_model`.

## Source correspondence & Formalization Notes

Corresponds to `extension8.tex` (Section 5.1 bivariate
model-splines, lines 815–886). Line 833 writes `L = {(i, j) | -1 ≤ i ∨ j ≤ m - 1}` (giving `105`
indices in `gridBox2D 8` under `i ≤ m - 1 ∨ j ≤ m - 1`, or all `121` indices of `gridBox2D 8`
under the literal unparenthesized disjunction `-1 ≤ i ∨ j ≤ m - 1`, at `m = 6, N = 8`) instead of
`i ≤ m - 3 ∨ j ≤ m - 3` (`85` indices, line 851); line 840 starts the prediction recurrence at
`i, j = 0` instead of `-2` (`card_literalBoundaryLayer2D_six_eight`,
`card_unboundedLiteralBoundaryLayer2D_six_eight`, `exists_literal_range_violates_model`).
-/

public section

namespace Papers.arxiv_2410_09423

/-! ### 1. Section 5.1 (cont.): Bivariate Model-Spline Basis Functions -/

section BivariateSplines

/-- Active 2D B-spline coefficient grid `[-1, N + 1] × [-1, N + 1]` for `[0, N]^2`. -/
@[expose]
def gridBox2D (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) ×ˢ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1)
theorem gridBox2D_def (N : ℕ) :
    gridBox2D N = Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) ×ˢ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) := rfl
@[simp, grind =] theorem mem_gridBox2D_iff (N : ℕ) (ij : ℤ × ℤ) :
    ij ∈ gridBox2D N ↔ -1 ≤ ij.1 ∧ ij.1 ≤ (N : ℤ) + 1 ∧ -1 ≤ ij.2 ∧ ij.2 ≤ (N : ℤ) + 1 := by
  simp [gridBox2D, Finset.mem_product, Finset.mem_Icc, and_assoc]
@[simp, grind =] theorem card_gridBox2D (N : ℕ) : (gridBox2D N).card = (N + 3) ^ 2 := by
  rw [gridBox2D_def, Finset.card_product, Int.card_Icc]
  have h : ((N : ℤ) + 1 + 1 - (-1)).toNat = N + 3 := by omega
  rw [h, sq]
/-- Repaired `m - 1`-layer bottom/left boundary index set `L` inside `gridBox2D N`. -/
@[expose]
def boundaryLayer2D (m N : ℕ) : Finset (ℤ × ℤ) :=
  (gridBox2D N).filter fun ij ↦ ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3
theorem boundaryLayer2D_def (m N : ℕ) : boundaryLayer2D m N =
    (gridBox2D N).filter fun ij ↦ ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3 := rfl
@[simp, grind =] theorem mem_boundaryLayer2D_iff (m N : ℕ) (ij : ℤ × ℤ) :
    ij ∈ boundaryLayer2D m N ↔
      ij ∈ gridBox2D N ∧ (ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3) := Finset.mem_filter
theorem boundaryLayer2D_subset_gridBox2D (m N : ℕ) : boundaryLayer2D m N ⊆ gridBox2D N :=
  Finset.filter_subset _ _

private lemma sdiff_filter_card_sq {N a : ℕ} (p : ℤ × ℤ → Prop) [DecidablePred p]
    (hcomp : (gridBox2D N).filter (fun ij ↦ ¬ p ij) =
      Finset.Icc ((a : ℤ) - 1) ((N : ℤ) + 1) ×ˢ Finset.Icc ((a : ℤ) - 1) ((N : ℤ) + 1))
    (ha : a ≤ N + 3) : ((gridBox2D N).filter p).card = (N + 3) ^ 2 - (N + 3 - a) ^ 2 := by
  have hpart : ((gridBox2D N).filter p).card + ((gridBox2D N).filter (fun ij ↦ ¬ p ij)).card =
      (gridBox2D N).card := Finset.card_filter_add_card_filter_not p
  rw [hcomp, Finset.card_product, Int.card_Icc, card_gridBox2D] at hpart
  have hlen : ((N : ℤ) + 1 + 1 - ((a : ℤ) - 1)).toNat = N + 3 - a := by omega
  rw [hlen, ← sq] at hpart; omega

/-- Exact cardinality `(N + 3)^2 - (N + 4 - m)^2` of `boundaryLayer2D m N` (`1 ≤ m ≤ N + 4`). -/
theorem card_boundaryLayer2D {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N + 4) :
    (boundaryLayer2D m N).card = (N + 3) ^ 2 - (N + 4 - m) ^ 2 := by
  have hcomp : (gridBox2D N).filter (fun ij ↦ ¬ (ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3)) =
      Finset.Icc (((m - 1 : ℕ) : ℤ) - 1) ((N : ℤ) + 1) ×ˢ
        Finset.Icc (((m - 1 : ℕ) : ℤ) - 1) ((N : ℤ) + 1) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, mem_gridBox2D_iff, not_or, not_le,
      Finset.mem_product, Finset.mem_Icc]; omega
  have h := sdiff_filter_card_sq (N := N) (a := m - 1)
    (fun ij ↦ ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3) hcomp (by omega)
  rwa [show N + 3 - (m - 1) = N + 4 - m by omega] at h
/-- Factored cardinality `(m - 1) * (2 * N + 7 - m)` of `boundaryLayer2D m N`. -/
theorem card_boundaryLayer2D_factored {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N + 4) :
    (boundaryLayer2D m N).card = (m - 1) * (2 * N + 7 - m) := by
  rw [card_boundaryLayer2D hm hmN]
  have hsq : (N + 4 - m) ^ 2 ≤ (N + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  zify [hm, hmN, hsq, show m ≤ 2 * N + 7 by omega]; ring
/-- **Levin's `f_3` example (line 851)**: for `m = 6` and `N = 8`, dimension is `85`. -/
theorem card_boundaryLayer2D_six_eight : (boundaryLayer2D 6 8).card = 85 := by
  rw [card_boundaryLayer2D (by omega) (by omega)]; norm_num

/-- Leading corner index `(m - 1, m - 1)` of an `m × m` model (`1 ≤ m`). -/
@[expose]
def lastModelIdx2D {m : ℕ} (hm : 1 ≤ m) : Fin m × Fin m := (⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩)
theorem lastModelIdx2D_def {m : ℕ} (hm : 1 ≤ m) :
    lastModelIdx2D hm = (⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩) := rfl

private lemma fill_idx_lt {m : ℕ} (hm : 1 ≤ m) {ij : ℤ × ℤ} (h1 : (m : ℤ) - 2 ≤ ij.1)
    (h2 : (m : ℤ) - 2 ≤ ij.2) {kl : Fin m × Fin m} (hne : kl ≠ lastModelIdx2D hm) :
    (ij.1 - ((m : ℤ) - 1 - (kl.1.val : ℤ)) + 1).toNat +
      (ij.2 - ((m : ℤ) - 1 - (kl.2.val : ℤ)) + 1).toNat <
      (ij.1 + 1).toNat + (ij.2 + 1).toNat := by
  have hk1 := kl.1.isLt; have hk2 := kl.2.isLt
  have hdiff : kl.1.val ≠ m - 1 ∨ kl.2.val ≠ m - 1 := by
    by_contra hcon; push Not at hcon; exact hne (Prod.ext (Fin.ext hcon.1) (Fin.ext hcon.2))
  omega

/-- Recursive 2D forward coefficient generator (Eq. (35)). -/
@[expose]
def fillModelCoeff2D (m : ℕ) (p : Fin m × Fin m → ℝ) (b : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  if hm : 1 ≤ m then
    if ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3 then b ij
    else -((Finset.univ.erase (lastModelIdx2D hm)).attach.sum fun kl ↦
      p kl.1 * fillModelCoeff2D m p b
        (ij.1 - ((m : ℤ) - 1 - (kl.1.1.val : ℤ)), ij.2 - ((m : ℤ) - 1 - (kl.1.2.val : ℤ))))
  else b ij
termination_by (ij.1 + 1).toNat + (ij.2 + 1).toNat
decreasing_by exact fill_idx_lt hm (by omega) (by omega) (Finset.ne_of_mem_erase kl.2)
/-- `fillModelCoeff2D` agrees with `b` on `ij.1 ≤ m - 3 ∨ ij.2 ≤ m - 3`. -/
theorem fillModelCoeff2D_of_boundary (m : ℕ) (p : Fin m × Fin m → ℝ) (b : ℤ × ℤ → ℝ)
    {ij : ℤ × ℤ} (hbd : ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3) :
    fillModelCoeff2D m p b ij = b ij := by
  conv_lhs => rw [fillModelCoeff2D]
  split_ifs <;> rfl
/-- Interior recurrence step of `fillModelCoeff2D` for `(m - 2 ≤ ij.1 ∧ m - 2 ≤ ij.2)`. -/
theorem fillModelCoeff2D_of_interior {m : ℕ} (hm : 1 ≤ m) (p : Fin m × Fin m → ℝ) (b : ℤ × ℤ → ℝ)
    {ij : ℤ × ℤ} (h1 : (m : ℤ) - 2 ≤ ij.1) (h2 : (m : ℤ) - 2 ≤ ij.2) :
    fillModelCoeff2D m p b ij = -∑ kl ∈ Finset.univ.erase (lastModelIdx2D hm),
      p kl * fillModelCoeff2D m p b
        (ij.1 - ((m : ℤ) - 1 - (kl.1.val : ℤ)), ij.2 - ((m : ℤ) - 1 - (kl.2.val : ℤ))) := by
  conv_lhs => rw [fillModelCoeff2D, dite_eq_left hm, ite_eq_right (by omega)]
  congr 1; exact Finset.sum_attach (Finset.univ.erase (lastModelIdx2D hm)) fun kl ↦
    p kl * fillModelCoeff2D m p b
      (ij.1 - ((m : ℤ) - 1 - (kl.1.val : ℤ)), ij.2 - ((m : ℤ) - 1 - (kl.2.val : ℤ)))

/-- **2D discrete model satisfaction** (Eq. (34), Eq. (35)) for all
`i, j ≥ -2` when `p (lastModelIdx2D hm) = 1`. -/
theorem fillModelCoeff2D_model_ge {m : ℕ} (hm : 1 ≤ m) {p : Fin m × Fin m → ℝ}
    (hp : p (lastModelIdx2D hm) = 1) (b : ℤ × ℤ → ℝ) {i j : ℤ} (hi : -2 ≤ i) (hj : -2 ≤ j) :
    ∑ kl : Fin m × Fin m,
      p kl * fillModelCoeff2D m p b (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) = 0 := by
  have hsplit : ∑ kl : Fin m × Fin m,
      p kl * fillModelCoeff2D m p b (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) =
      fillModelCoeff2D m p b (i + (m : ℤ), j + (m : ℤ)) +
        ∑ kl ∈ Finset.univ.erase (lastModelIdx2D hm),
          p kl * fillModelCoeff2D m p b (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastModelIdx2D hm)), hp, one_mul]
    congr 1; congr 1; ext <;> simp only [lastModelIdx2D_def] <;> omega
  rw [hsplit, fillModelCoeff2D_of_interior hm p b (by omega) (by omega)]
  have heq : ∑ kl ∈ Finset.univ.erase (lastModelIdx2D hm), p kl * fillModelCoeff2D m p b
        (i + (m : ℤ) - ((m : ℤ) - 1 - (kl.1.val : ℤ)),
         j + (m : ℤ) - ((m : ℤ) - 1 - (kl.2.val : ℤ))) =
      ∑ kl ∈ Finset.univ.erase (lastModelIdx2D hm),
        p kl * fillModelCoeff2D m p b (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 2; ext <;> dsimp <;> omega
  rw [heq, neg_add_cancel]
/-- **2D discrete model satisfaction on `Finset.Icc (-2) (N - m + 1)`**. -/
theorem fillModelCoeff2D_model_Icc {m N : ℕ} (hm : 1 ≤ m) {p : Fin m × Fin m → ℝ}
    (hp : p (lastModelIdx2D hm) = 1) (b : ℤ × ℤ → ℝ)
    {i j : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1))
    (hj : j ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1)) : ∑ kl : Fin m × Fin m,
      p kl * fillModelCoeff2D m p b (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) = 0 :=
  fillModelCoeff2D_model_ge hm hp b (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1

private lemma fillModelCoeff2D_linear_nat (m : ℕ) (p : Fin m × Fin m → ℝ) :
    ∀ n : ℕ, ∀ ij : ℤ × ℤ, (ij.1 + 1).toNat + (ij.2 + 1).toNat = n →
      (∀ b₁ b₂ : ℤ × ℤ → ℝ, fillModelCoeff2D m p (b₁ + b₂) ij =
        fillModelCoeff2D m p b₁ ij + fillModelCoeff2D m p b₂ ij) ∧
      (∀ (r : ℝ) (b : ℤ × ℤ → ℝ),
        fillModelCoeff2D m p (r • b) ij = r * fillModelCoeff2D m p b ij) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ij hij; rcases Nat.eq_zero_or_pos m with rfl | hm
    · constructor <;> intro <;> simp [fillModelCoeff2D]
    · by_cases hbd : ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3
      · constructor <;> intro <;> simp [fillModelCoeff2D_of_boundary m p _ hbd]
      · have step := fun (b : ℤ × ℤ → ℝ) ↦
          fillModelCoeff2D_of_interior hm p b (ij := ij) (by omega) (by omega)
        have hlt := fun kl (hkl : kl ∈ Finset.univ.erase (lastModelIdx2D hm)) ↦
          hij ▸ fill_idx_lt hm (by omega) (by omega) (Finset.ne_of_mem_erase hkl)
        constructor
        · intro b₁ b₂; rw [step (b₁ + b₂), step b₁, step b₂, ← neg_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun kl hkl ↦ by
            rw [(ih _ (hlt kl hkl) _ rfl).1 b₁ b₂, mul_add]
        · intro r b; rw [step (r • b), step b, mul_neg, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun kl hkl ↦ by
            rw [(ih _ (hlt kl hkl) _ rfl).2 r b]; ring

/-- Additivity of `fillModelCoeff2D` in the boundary data `b`. -/
theorem fillModelCoeff2D_add (m : ℕ) (p : Fin m × Fin m → ℝ) (b₁ b₂ : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    fillModelCoeff2D m p (b₁ + b₂) ij =
      fillModelCoeff2D m p b₁ ij + fillModelCoeff2D m p b₂ ij :=
  (fillModelCoeff2D_linear_nat m p _ ij rfl).1 b₁ b₂
/-- Scalar homogeneity of `fillModelCoeff2D` in the boundary data `b`. -/
theorem fillModelCoeff2D_smul (m : ℕ) (p : Fin m × Fin m → ℝ) (r : ℝ) (b : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) : fillModelCoeff2D m p (r • b) ij = r * fillModelCoeff2D m p b ij :=
  (fillModelCoeff2D_linear_nat m p _ ij rfl).2 r b
@[simp, grind =] theorem fillModelCoeff2D_zero (m : ℕ) (p : Fin m × Fin m → ℝ) (ij : ℤ × ℤ) :
    fillModelCoeff2D m p 0 ij = 0 := by simpa using fillModelCoeff2D_smul m p 0 0 ij

/-- On `gridBox2D N`, `fillModelCoeff2D` depends only on `b` on `boundaryLayer2D m N` (`1 ≤ m`). -/
theorem fillModelCoeff2D_congr_boundary {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (p : Fin m × Fin m → ℝ)
    {b₁ b₂ : ℤ × ℤ → ℝ} (hb : ∀ ij ∈ boundaryLayer2D m N, b₁ ij = b₂ ij) :
    ∀ ij ∈ gridBox2D N, fillModelCoeff2D m p b₁ ij = fillModelCoeff2D m p b₂ ij := by
  have hnat : ∀ n : ℕ, ∀ ij ∈ gridBox2D N, (ij.1 + 1).toNat + (ij.2 + 1).toNat = n →
      fillModelCoeff2D m p b₁ ij = fillModelCoeff2D m p b₂ ij := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ij hij hn; by_cases hbd : ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3
      · rw [fillModelCoeff2D_of_boundary m p _ hbd, fillModelCoeff2D_of_boundary m p _ hbd]
        exact hb ij (Finset.mem_filter.mpr ⟨hij, hbd⟩)
      · rw [fillModelCoeff2D_of_interior hm p _ (by omega) (by omega),
          fillModelCoeff2D_of_interior hm p _ (by omega) (by omega)]
        congr 1; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hlt := hn ▸ fill_idx_lt hm (by omega) (by omega) (Finset.ne_of_mem_erase hkl)
        rw [mem_gridBox2D_iff] at hij; have := kl.1.isLt; have := kl.2.isLt
        rw [ih _ hlt _ ((mem_gridBox2D_iff N _).mpr (by omega)) rfl]
  intro ij hij; exact hnat _ ij hij rfl

/-- **Uniqueness on `gridBox2D N`**: any array `c` solving the model for all
`i, j ∈ Finset.Icc (-2) (N - m + 1)` agrees with `fillModelCoeff2D m p c` on `gridBox2D N`. -/
theorem eq_fillModelCoeff2D_on_gridBox2D {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {p : Fin m × Fin m → ℝ}
    (hp : p (lastModelIdx2D hm) = 1) {c : ℤ × ℤ → ℝ}
    (hc : ∀ i ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1),
      ∀ j ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1),
        ∑ kl : Fin m × Fin m, p kl * c (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) = 0) :
    ∀ ij ∈ gridBox2D N, c ij = fillModelCoeff2D m p c ij := by
  have hnat : ∀ n : ℕ, ∀ ij ∈ gridBox2D N, (ij.1 + 1).toNat + (ij.2 + 1).toNat = n →
      c ij = fillModelCoeff2D m p c ij := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ij hij hn; by_cases hbd : ij.1 ≤ (m : ℤ) - 3 ∨ ij.2 ≤ (m : ℤ) - 3
      · rw [fillModelCoeff2D_of_boundary m p _ hbd]
      · rw [mem_gridBox2D_iff] at hij
        have hrec := hc (ij.1 - (m : ℤ)) (Finset.mem_Icc.mpr (by omega))
          (ij.2 - (m : ℤ)) (Finset.mem_Icc.mpr (by omega))
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastModelIdx2D hm)),
          hp, one_mul] at hrec
        have hself : (ij.1 - (m : ℤ) + ((lastModelIdx2D hm).1.val : ℤ) + 1,
            ij.2 - (m : ℤ) + ((lastModelIdx2D hm).2.val : ℤ) + 1) = ij := by
          ext <;> simp only [lastModelIdx2D_def] <;> omega
        rw [hself] at hrec
        rw [fillModelCoeff2D_of_interior hm p _ (by omega) (by omega), eq_neg_iff_add_eq_zero,
          ← hrec]
        congr 1; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hlt := hn ▸ fill_idx_lt hm (by omega) (by omega) (Finset.ne_of_mem_erase hkl)
        have := kl.1.isLt; have := kl.2.isLt
        have hpair : (ij.1 - ((m : ℤ) - 1 - (kl.1.val : ℤ)),
            ij.2 - ((m : ℤ) - 1 - (kl.2.val : ℤ))) = (ij.1 - (m : ℤ) + (kl.1.val : ℤ) + 1,
              ij.2 - (m : ℤ) + (kl.2.val : ℤ) + 1) := by ext <;> dsimp <;> omega
        rw [hpair, ih _ hlt _ ((mem_gridBox2D_iff N _).mpr (by omega)) (by rw [← hpair])]
  intro ij hij; exact hnat _ ij hij rfl

/-- Zero-extension of a coefficient array on `gridBox2D N` to `ℤ × ℤ`. -/
@[expose]
def extendZero2D (N : ℕ) (c : gridBox2D N → ℝ) (ij : ℤ × ℤ) : ℝ :=
  if h : ij ∈ gridBox2D N then c ⟨ij, h⟩ else 0
@[simp, grind =] theorem extendZero2D_of_mem {N : ℕ} (c : gridBox2D N → ℝ) {ij : ℤ × ℤ}
    (hij : ij ∈ gridBox2D N) : extendZero2D N c ij = c ⟨ij, hij⟩ := dite_eq_left hij
private lemma extendZero2D_add (N : ℕ) (c₁ c₂ : gridBox2D N → ℝ) (ij : ℤ × ℤ) :
    extendZero2D N (c₁ + c₂) ij = extendZero2D N c₁ ij + extendZero2D N c₂ ij := by
  dsimp [extendZero2D]; split_ifs <;> [rfl; ring]
private lemma extendZero2D_smul (N : ℕ) (r : ℝ) (c : gridBox2D N → ℝ) (ij : ℤ × ℤ) :
    extendZero2D N (r • c) ij = r * extendZero2D N c ij := by
  dsimp [extendZero2D]; split_ifs <;> [rfl; ring]

/-- Subspace of coefficient arrays on `gridBox2D N` satisfying the 2D model equation at every
`i, j ∈ Finset.Icc (-2) (N - m + 1)`. -/
@[expose]
def splineSeqSpace2D (m N : ℕ) (p : Fin m × Fin m → ℝ) : Submodule ℝ (gridBox2D N → ℝ) where
  carrier := {c | ∀ i ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1),
    ∀ j ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1), ∑ kl : Fin m × Fin m,
      p kl * extendZero2D N c (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) = 0}
  zero_mem' _ _ _ _ := by simp [extendZero2D]
  add_mem' {c₁ c₂} hc₁ hc₂ i hi j hj := by
    simp only [Set.mem_ofPred_eq] at hc₁ hc₂
    simp only [extendZero2D_add, mul_add, Finset.sum_add_distrib, hc₁ i hi j hj, hc₂ i hi j hj,
      add_zero]
  smul_mem' r c hc i hi j hj := by
    simp only [Set.mem_ofPred_eq] at hc; simp only [extendZero2D_smul]
    have hs : (∑ kl : Fin m × Fin m, p kl * (r * extendZero2D N c
        (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1))) = r * ∑ kl : Fin m × Fin m,
          p kl * extendZero2D N c (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs, hc i hi j hj, mul_zero]
@[simp, grind =] theorem mem_splineSeqSpace2D_iff (m N : ℕ) (p : Fin m × Fin m → ℝ)
    (c : gridBox2D N → ℝ) : c ∈ splineSeqSpace2D m N p ↔
      ∀ i ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1),
        ∀ j ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ) + 1), ∑ kl : Fin m × Fin m,
          p kl * extendZero2D N c (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) = 0 := Iff.rfl

/-- Explicit `LinearEquiv` between `splineSeqSpace2D m N p` and boundary values
`boundaryLayer2D m N → ℝ`. -/
@[expose]
def splineSeqSpace2DEquiv {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {p : Fin m × Fin m → ℝ}
    (hp : p (lastModelIdx2D hm) = 1) :
    splineSeqSpace2D m N p ≃ₗ[ℝ] (boundaryLayer2D m N → ℝ) where
  toFun c e := c.1 ⟨e.1, boundaryLayer2D_subset_gridBox2D m N e.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b := ⟨fun ij ↦ fillModelCoeff2D m p
      (fun z ↦ if hz : z ∈ boundaryLayer2D m N then b ⟨z, hz⟩ else 0) ij.1, by
    intro i hi j hj
    refine (Finset.sum_congr rfl fun kl _ ↦ ?_).trans (fillModelCoeff2D_model_Icc hm hp
      (fun z ↦ if hz : z ∈ boundaryLayer2D m N then b ⟨z, hz⟩ else 0) hi hj)
    rw [Finset.mem_Icc] at hi hj
    rw [extendZero2D_of_mem _ ((mem_gridBox2D_iff N _).mpr (by
      have := kl.1.isLt; have := kl.2.isLt; omega))]⟩
  left_inv c := by
    ext ⟨ij, hij⟩; change fillModelCoeff2D m p _ ij = c.1 ⟨ij, hij⟩
    have heq := eq_fillModelCoeff2D_on_gridBox2D hm N hp c.2 ij hij
    rw [extendZero2D_of_mem _ hij] at heq; rw [heq]
    exact fillModelCoeff2D_congr_boundary hm N p (fun z hz ↦ by
      rw [dite_eq_left hz, extendZero2D_of_mem _ (boundaryLayer2D_subset_gridBox2D m N hz)])
      ij hij
  right_inv b := by
    ext ⟨e, he⟩; change fillModelCoeff2D m p _ e = b ⟨e, he⟩
    rw [fillModelCoeff2D_of_boundary m p _ ((mem_boundaryLayer2D_iff m N e).mp he).2,
      dite_eq_left he]

/-- `e`-th bivariate model-spline basis function (Eq. (33)). -/
@[expose]
noncomputable def modelSplineBasis2D (m N : ℕ) (p : Fin m × Fin m → ℝ) (e : ℤ × ℤ)
    (xy : ℝ × ℝ) : ℝ := ∑ ij ∈ gridBox2D N,
  fillModelCoeff2D m p (fun z ↦ if z = e then 1 else 0) ij *
    CardinalSpline.cardinalBicubic (xy.1 - (ij.1 : ℝ), xy.2 - (ij.2 : ℝ))
theorem modelSplineBasis2D_def (m N : ℕ) (p : Fin m × Fin m → ℝ) (e : ℤ × ℤ) (xy : ℝ × ℝ) :
    modelSplineBasis2D m N p e xy = ∑ ij ∈ gridBox2D N,
      fillModelCoeff2D m p (fun z ↦ if z = e then 1 else 0) ij *
        CardinalSpline.cardinalBicubic (xy.1 - (ij.1 : ℝ), xy.2 - (ij.2 : ℝ)) := rfl
/-- Span of `{modelSplineBasis2D m N p e}_{e ∈ boundaryLayer2D m N}` in `ℝ × ℝ → ℝ`. -/
@[expose]
noncomputable def modelSplineSpan2D (m N : ℕ) (p : Fin m × Fin m → ℝ) :
    Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun e : boundaryLayer2D m N ↦ modelSplineBasis2D m N p e.1)
/-- Global `C^2` regularity of `modelSplineBasis2D`. -/
theorem contDiff_modelSplineBasis2D (m N : ℕ) (p : Fin m × Fin m → ℝ) (e : ℤ × ℤ) :
    ContDiff ℝ 2 (modelSplineBasis2D m N p e) := by
  rw [show modelSplineBasis2D m N p e = fun xy : ℝ × ℝ ↦ ∑ ij ∈ gridBox2D N,
      fillModelCoeff2D m p (fun z ↦ if z = e then 1 else 0) ij *
        CardinalSpline.cardinalBicubic (xy - ((ij.1 : ℝ), (ij.2 : ℝ))) from funext fun _ ↦ rfl]
  exact ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (CardinalSpline.contDiff_cardinalBicubic.comp (contDiff_id.sub contDiff_const))
/-- Every function in `modelSplineSpan2D m N p` is globally `C^2`. -/
theorem contDiff_of_mem_modelSplineSpan2D (m N : ℕ) (p : Fin m × Fin m → ℝ) {S : ℝ × ℝ → ℝ}
    (hS : S ∈ modelSplineSpan2D m N p) : ContDiff ℝ 2 S := by
  refine Submodule.span_induction ?_ contDiff_const (fun _ _ _ _ h1 h2 ↦ h1.add h2)
    (fun _ _ _ h ↦ contDiff_const.mul h) hS
  rintro _ ⟨e, rfl⟩; exact contDiff_modelSplineBasis2D m N p e.1

private def bivarK (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 : ℤ) (m : ℤ) ×ˢ Finset.Icc (1 : ℤ) (m : ℤ)
private def bivarW (m : ℕ) (p : Fin m × Fin m → ℝ) (kl : ℤ × ℤ) : ℝ :=
  if h : 1 ≤ kl.1 ∧ kl.1 ≤ (m : ℤ) ∧ 1 ≤ kl.2 ∧ kl.2 ≤ (m : ℤ) then
    p (⟨(kl.1 - 1).toNat, by omega⟩, ⟨(kl.2 - 1).toNat, by omega⟩) else 0
private lemma sum_bivariateModelStencil_eq (m : ℕ) (p : Fin m × Fin m → ℝ) (c : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) : ∑ kl ∈ bivarK m, bivarW m p kl * c (ij + kl) =
      ∑ kl : Fin m × Fin m, p kl * c (ij.1 + (kl.1.val : ℤ) + 1, ij.2 + (kl.2.val : ℤ) + 1) := by
  refine Finset.sum_bij (fun kl hkl ↦
      (⟨(kl.1 - 1).toNat, by simp only [bivarK, Finset.mem_product, Finset.mem_Icc] at hkl; omega⟩,
       ⟨(kl.2 - 1).toNat, by simp only [bivarK, Finset.mem_product, Finset.mem_Icc] at hkl; omega⟩))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ h₁ _ h₂ h ↦ by
        simp only [bivarK, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
        ext <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h <;> omega)
      (fun uv _ ↦ ⟨((uv.1.val : ℤ) + 1, (uv.2.val : ℤ) + 1), by
        simp only [bivarK, Finset.mem_product, Finset.mem_Icc]; have := uv.1.isLt
        have := uv.2.isLt; omega, by ext <;> simp⟩) (fun kl hkl ↦ by
      simp only [bivarK, Finset.mem_product, Finset.mem_Icc] at hkl
      dsimp [bivarW]; rw [dite_eq_left ⟨hkl.1.1, hkl.1.2, hkl.2.1, hkl.2.2⟩]
      congr 2; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega)

private lemma sum_bivariateModelStencil_sub_one (m : ℕ) (p : Fin m × Fin m → ℝ)
    (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    ∑ kl : Fin m × Fin m, p kl * f (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) =
      ∑ kl ∈ bivarK m, bivarW m p kl * f ((x - 1) + (kl.1 : ℝ), (y - 1) + (kl.2 : ℝ)) := by
  simpa [Int.cast_add, Int.cast_natCast, add_assoc] using (sum_bivariateModelStencil_eq m p
    (fun uv : ℤ × ℤ ↦ f ((x - 1) + (uv.1 : ℝ), (y - 1) + (uv.2 : ℝ))) (0, 0)).symm

private lemma shiftSeries2D_sub_one (φ : ℝ × ℝ → ℝ) (c : ℤ × ℤ → ℝ) (x y : ℝ) :
    CardinalSpline.shiftSeries2D φ c (x - 1, y - 1) =
      CardinalSpline.shiftSeries2D φ (fun uv ↦ c (uv.1 - 1, uv.2 - 1)) (x, y) := by
  simp only [CardinalSpline.shiftSeries2D_apply]; symm
  rw [← (Equiv.addRight ((1, 1) : ℤ × ℤ)).tsum_eq]
  exact tsum_congr fun ⟨i, j⟩ ↦ by
    dsimp; rw [add_sub_cancel_right, add_sub_cancel_right]
    congr 2; ext <;> dsimp <;> push_cast <;> ring

/-- Each `modelSplineBasis2D m N p e` satisfies the continuous 2D model on `[0, N - m + 1]^2`. -/
theorem modelSplineBasis2D_satisfies_on_square {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N + 1)
    {p : Fin m × Fin m → ℝ} (hp : p (lastModelIdx2D hm) = 1) (e : ℤ × ℤ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ))
    (hy : y ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ)) : ∑ kl : Fin m × Fin m,
      p kl * modelSplineBasis2D m N p e (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) = 0 := by
  let c : ℤ × ℤ → ℝ := fillModelCoeff2D m p (fun z ↦ if z = e then 1 else 0)
  have hshift : ∑ kl : Fin m × Fin m, p kl * modelSplineBasis2D m N p e
        (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) =
      ∑ kl : Fin m × Fin m, p kl * CardinalSpline.shiftSeries2D CardinalSpline.cardinalBicubic c
        (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) := Finset.sum_congr rfl fun kl _ ↦ by
    have hxN : x ≤ (N : ℝ) + 1 - (m : ℝ) := by
      have := hx.2; rwa [Nat.cast_sub hmN, Nat.cast_add, Nat.cast_one] at this
    have hyN : y ≤ (N : ℝ) + 1 - (m : ℝ) := by
      have := hy.2; rwa [Nat.cast_sub hmN, Nat.cast_add, Nat.cast_one] at this
    have hk1 : (kl.1.val : ℝ) ≤ (m : ℝ) - 1 := by
      have h := Nat.cast_le (α := ℝ).mpr (Nat.le_sub_one_of_lt kl.1.isLt)
      rwa [Nat.cast_sub hm, Nat.cast_one] at h
    have hk2 : (kl.2.val : ℝ) ≤ (m : ℝ) - 1 := by
      have h := Nat.cast_le (α := ℝ).mpr (Nat.le_sub_one_of_lt kl.2.isLt)
      rwa [Nat.cast_sub hm, Nat.cast_one] at h
    rw [modelSplineBasis2D_def, gridBox2D_def, CardinalSpline.shiftSeries2D_cardinalBicubic_eq_sum N
      _ ⟨⟨by linarith [hx.1], by linarith⟩, ⟨by linarith [hy.1], by linarith⟩⟩]
  rw [hshift, sum_bivariateModelStencil_sub_one,
    CardinalSpline.sum_shiftSeries2D_eq_shiftSeries2D
      CardinalSpline.hasCompactSupport_cardinalBicubic (bivarK m) (bivarW m p) c (x - 1, y - 1),
    CardinalSpline.shiftSeries2D_apply]
  rw [show (fun ij : ℤ × ℤ ↦ (∑ kl ∈ bivarK m, bivarW m p kl * c (ij + kl)) *
      CardinalSpline.cardinalBicubic ((x - 1) - (ij.1 : ℝ), (y - 1) - (ij.2 : ℝ))) =
      fun _ ↦ 0 from funext fun ⟨i, j⟩ ↦ by
    rcases lt_or_ge i (-2) with hi2 | hi2
    · have hi3 : (i : ℝ) ≤ -3 := by exact_mod_cast (by omega : i ≤ -3)
      rw [CardinalSpline.cardinalBicubic_def,
        CardinalSpline.cardinalCubic_of_two_le (by linarith [hx.1]), zero_mul, mul_zero]
    · rcases lt_or_ge j (-2) with hj2 | hj2
      · have hj3 : (j : ℝ) ≤ -3 := by exact_mod_cast (by omega : j ≤ -3)
        have hcub : CardinalSpline.cardinalCubic ((y - 1) - (j : ℝ)) = 0 :=
          CardinalSpline.cardinalCubic_of_two_le (by linarith [hy.1])
        rw [CardinalSpline.cardinalBicubic_def, hcub, mul_zero, mul_zero]
      · rw [sum_bivariateModelStencil_eq m p c (i, j), fillModelCoeff2D_model_ge hm hp _ hi2 hj2,
          zero_mul], tsum_zero]

/-- Every function in `modelSplineSpan2D m N p` satisfies the continuous 2D model on
`[0, N - m + 1]^2`. -/
theorem mem_modelSplineSpan2D_satisfies_on_square {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N + 1)
    {p : Fin m × Fin m → ℝ} (hp : p (lastModelIdx2D hm) = 1) {S : ℝ × ℝ → ℝ}
    (hS : S ∈ modelSplineSpan2D m N p) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ))
    (hy : y ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ)) :
    ∑ kl : Fin m × Fin m, p kl * S (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) = 0 := by
  refine Submodule.span_induction (p := fun f _ ↦
      ∑ kl : Fin m × Fin m, p kl * f (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) = 0)
    ?_ (by simp) ?_ ?_ hS
  · rintro _ ⟨e, rfl⟩; exact modelSplineBasis2D_satisfies_on_square hm hmN hp e.1 hx hy
  · intro _ _ _ _ hf₁ hf₂
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf₁, hf₂, add_zero]
  · intro a f _ hf
    have hs : (∑ kl : Fin m × Fin m, p kl * (a * f (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)))) =
        a * ∑ kl : Fin m × Fin m, p kl * f (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Pi.smul_apply, smul_eq_mul, hs, hf, mul_zero]

/-- **Local injectivity of cardinal bicubic B-spline expansions on `[0, N]^2`** (`1 ≤ N`). -/
theorem eq_zero_of_sum_gridBox2D_cardinalBicubic_eq_zero {N : ℕ} (hN : 1 ≤ N) (c : ℤ × ℤ → ℝ)
    (hc : ∀ xy ∈ Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ), ∑ ij ∈ gridBox2D N,
      c ij * CardinalSpline.cardinalBicubic (xy.1 - (ij.1 : ℝ), xy.2 - (ij.2 : ℝ)) = 0) :
    ∀ ij ∈ gridBox2D N, c ij = 0 := by
  have hcol : ∀ y ∈ Set.Icc (0 : ℝ) (N : ℝ), ∀ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
      ∑ j ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
        c (i, j) * CardinalSpline.cardinalCubic (y - (j : ℝ)) = 0 := fun y hy ↦
    eq_zero_of_sum_Icc_cardinalCubic_eq_zero hN (fun i ↦ ∑ j ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
        c (i, j) * CardinalSpline.cardinalCubic (y - (j : ℝ))) fun x hx ↦ by
      have hxy := hc (x, y) ⟨hx, hy⟩; rw [gridBox2D_def, Finset.sum_product] at hxy
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hxy
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [CardinalSpline.cardinalBicubic_def]; ring
  intro ⟨i, j⟩ hij; rw [mem_gridBox2D_iff] at hij
  exact eq_zero_of_sum_Icc_cardinalCubic_eq_zero hN (fun j ↦ c (i, j))
    (fun y hy ↦ hcol y hy i (Finset.mem_Icc.mpr ⟨hij.1, hij.2.1⟩))
    j (Finset.mem_Icc.mpr ⟨hij.2.2.1, hij.2.2.2⟩)

/-- Linear evaluation map sending 2D B-spline coefficients on `gridBox2D N` to bicubic splines
restricted to `[0, N]^2`. -/
@[expose]
noncomputable def bicubicSplineEvalOnSquare (N : ℕ) :
    (gridBox2D N → ℝ) →ₗ[ℝ] (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ) → ℝ) where
  toFun c xy := ∑ ij : gridBox2D N,
    c ij * CardinalSpline.cardinalBicubic (xy.1.1 - (ij.1.1 : ℝ), xy.1.2 - (ij.1.2 : ℝ))
  map_add' _ _ := by ext; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- On `[0, N]^2`, `bicubicSplineEvalOnSquare N c` agrees with `shiftSeries2D cardinalBicubic`
of the zero-extended coefficient array `extendZero2D N c`. -/
theorem bicubicSplineEvalOnSquare_eq_shiftSeries2D (N : ℕ) (c : gridBox2D N → ℝ)
    (xy : Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ)) :
    bicubicSplineEvalOnSquare N c xy = CardinalSpline.shiftSeries2D
      CardinalSpline.cardinalBicubic (extendZero2D N c) xy.1 := by
  simp only [bicubicSplineEvalOnSquare, LinearMap.coe_mk, AddHom.coe_mk]
  rw [CardinalSpline.shiftSeries2D_cardinalBicubic_eq_sum N _ xy.2, ← gridBox2D_def N,
    ← Finset.sum_coe_sort (gridBox2D N)]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [extendZero2D_of_mem _ ij.2]
/-- Injectivity of `bicubicSplineEvalOnSquare N` for `1 ≤ N`. -/
theorem injective_bicubicSplineEvalOnSquare {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (bicubicSplineEvalOnSquare N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro c hc
  have hz := eq_zero_of_sum_gridBox2D_cardinalBicubic_eq_zero hN (extendZero2D N c) fun xy hxy ↦ by
    have h0 := congrFun hc ⟨xy, hxy⟩
    simp only [bicubicSplineEvalOnSquare, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [← Finset.sum_coe_sort (gridBox2D N)]
    exact (Finset.sum_congr rfl fun ij _ ↦ by rw [extendZero2D_of_mem _ ij.2]).trans h0
  ext ⟨ij, hij⟩; simpa [extendZero2D_of_mem _ hij] using hz ij hij

/-- **Local continuous-to-discrete 2D model equivalence on `[0, N]^2`** (`m ≤ N`): for any finite
coefficient array `c : gridBox2D N → ℝ`, `shiftSeries2D cardinalBicubic (extendZero2D N c)`
satisfies the `m × m` continuous model on `[0, N + 1 - m]^2` iff `c ∈ splineSeqSpace2D m N p`. -/
theorem bicubicSpline_satisfies_on_square_iff {m N : ℕ} (hmN : m ≤ N)
    (p : Fin m × Fin m → ℝ) (c : gridBox2D N → ℝ) :
    (∀ x ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ), ∀ y ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ),
      ∑ kl : Fin m × Fin m, p kl * CardinalSpline.shiftSeries2D CardinalSpline.cardinalBicubic
        (extendZero2D N c) (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) = 0) ↔
      c ∈ splineSeqSpace2D m N p := by
  let cExt : ℤ × ℤ → ℝ := extendZero2D N c
  let R : ℤ × ℤ → ℝ := fun ij ↦ ∑ kl ∈ bivarK m, bivarW m p kl * cExt (ij + kl)
  have hres : ∀ x ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ),
      ∀ y ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ),
        ∑ kl : Fin m × Fin m, p kl * CardinalSpline.shiftSeries2D CardinalSpline.cardinalBicubic
          cExt (x + (kl.1.val : ℝ), y + (kl.2.val : ℝ)) =
        ∑ uv ∈ gridBox2D (N + 1 - m), R (uv.1 - 1, uv.2 - 1) *
          CardinalSpline.cardinalBicubic (x - (uv.1 : ℝ), y - (uv.2 : ℝ)) := fun x hx y hy ↦ by
    rw [sum_bivariateModelStencil_sub_one, CardinalSpline.sum_shiftSeries2D_eq_shiftSeries2D
      CardinalSpline.hasCompactSupport_cardinalBicubic (bivarK m) (bivarW m p) cExt (x - 1, y - 1),
      shiftSeries2D_sub_one, CardinalSpline.shiftSeries2D_cardinalBicubic_eq_sum (N + 1 - m) _
        ⟨hx, hy⟩, ← gridBox2D_def (N + 1 - m)]
  rw [mem_splineSeqSpace2D_iff]; refine ⟨fun hS i hi j hj ↦ ?_, fun hc x hx y hy ↦ ?_⟩
  · have hzero := eq_zero_of_sum_gridBox2D_cardinalBicubic_eq_zero (N := N + 1 - m) (by omega)
      (fun uv ↦ R (uv.1 - 1, uv.2 - 1))
      (fun xy hxy ↦ by rw [← hres xy.1 hxy.1 xy.2 hxy.2]; exact hS xy.1 hxy.1 xy.2 hxy.2)
      (i + 1, j + 1) ((mem_gridBox2D_iff (N + 1 - m) _).mpr (by
        rw [Finset.mem_Icc] at hi hj; dsimp; omega))
    dsimp only [R, cExt] at hzero
    rwa [add_sub_cancel_right, add_sub_cancel_right, sum_bivariateModelStencil_eq] at hzero
  · rw [hres x hx y hy]; exact Finset.sum_eq_zero fun uv huv ↦ by
      rw [mem_gridBox2D_iff] at huv; dsimp only [R, cExt]
      rw [sum_bivariateModelStencil_eq, hc (uv.1 - 1) (Finset.mem_Icc.mpr (by omega))
        (uv.2 - 1) (Finset.mem_Icc.mpr (by omega)), zero_mul]

/-- Space of all tensor-product bicubic splines on `[0, N]^2` whose coefficients satisfy the
2D model equations. -/
@[expose]
noncomputable def modelSplineSpace2D (m N : ℕ) (p : Fin m × Fin m → ℝ) :
    Submodule ℝ (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ) → ℝ) :=
  Submodule.map (bicubicSplineEvalOnSquare N) (splineSeqSpace2D m N p)

private lemma modelSplineBasis2D_eq_bicubicEval (m N : ℕ) (p : Fin m × Fin m → ℝ) (e : ℤ × ℤ)
    (xy : Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ)) :
    modelSplineBasis2D m N p e xy.1 = bicubicSplineEvalOnSquare N
      (fun ij : gridBox2D N ↦ fillModelCoeff2D m p (fun z ↦ if z = e then 1 else 0) ij.1) xy := by
  rw [modelSplineBasis2D_def]
  simp only [bicubicSplineEvalOnSquare, LinearMap.coe_mk, AddHom.coe_mk]
  exact (Finset.sum_coe_sort (gridBox2D N) fun ij ↦
    fillModelCoeff2D m p (fun z ↦ if z = e then 1 else 0) ij *
      CardinalSpline.cardinalBicubic (xy.1.1 - (ij.1 : ℝ), xy.1.2 - (ij.2 : ℝ))).symm

private lemma fillModelCoeff2D_finset_sum_std (m N : ℕ) (p : Fin m × Fin m → ℝ)
    (b : boundaryLayer2D m N → ℝ) (ij : ℤ × ℤ) :
    fillModelCoeff2D m p (fun z ↦ if hz : z ∈ boundaryLayer2D m N then b ⟨z, hz⟩ else 0) ij =
      ∑ e : boundaryLayer2D m N,
        b e * fillModelCoeff2D m p (fun z ↦ if z = e.1 then 1 else 0) ij := by
  have hb : (fun z ↦ if hz : z ∈ boundaryLayer2D m N then b ⟨z, hz⟩ else 0) =
      ∑ e : boundaryLayer2D m N, b e • (fun z ↦ if z = e.1 then (1 : ℝ) else 0) := by
    ext z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hz : z ∈ boundaryLayer2D m N
    · rw [dite_eq_left hz, Finset.sum_eq_single ⟨z, hz⟩]
      · simp
      · intro e _ he; exact ite_eq_right fun heq ↦ he (Subtype.ext heq.symm)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [dite_eq_right hz, Finset.sum_eq_zero]
      intro e _; exact ite_eq_right fun (heq : z = e.1) ↦ hz (heq ▸ e.2)
  rw [hb]; clear hb
  induction (Finset.univ : Finset (boundaryLayer2D m N)) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fillModelCoeff2D_add,
      fillModelCoeff2D_smul, ih]

/-- The restricted bivariate model-spline basis spans `modelSplineSpace2D m N p`. -/
theorem span_modelSplineBasis2D_on_square_eq {m : ℕ} (hm : 1 ≤ m) (N : ℕ)
    {p : Fin m × Fin m → ℝ} (hp : p (lastModelIdx2D hm) = 1) :
    Submodule.span ℝ (Set.range fun (e : boundaryLayer2D m N)
        (xy : Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ)) ↦
        modelSplineBasis2D m N p e.1 xy.1) = modelSplineSpace2D m N p := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨e, rfl⟩
    refine Submodule.mem_map.mpr ⟨fun ij : gridBox2D N ↦
        fillModelCoeff2D m p (fun z ↦ if z = e.1 then 1 else 0) ij.1, ?_, ?_⟩
    · intro i hi j hj
      refine (Finset.sum_congr rfl fun kl _ ↦ ?_).trans
        (fillModelCoeff2D_model_Icc hm hp (fun z ↦ if z = e.1 then 1 else 0) hi hj)
      rw [Finset.mem_Icc] at hi hj
      rw [extendZero2D_of_mem _ ((mem_gridBox2D_iff N _).mpr (by
        have := kl.1.isLt; have := kl.2.isLt; omega))]
    · ext xy; exact (modelSplineBasis2D_eq_bicubicEval m N p e.1 xy).symm
  · rintro _ ⟨c, hc, rfl⟩
    let b : boundaryLayer2D m N → ℝ := fun e ↦ c ⟨e.1, boundaryLayer2D_subset_gridBox2D m N e.2⟩
    have hc_eq : c = ∑ e : boundaryLayer2D m N, b e • fun ij : gridBox2D N ↦
        fillModelCoeff2D m p (fun z ↦ if z = e.1 then 1 else 0) ij.1 := by
      ext ⟨ij, hij⟩; have heq := eq_fillModelCoeff2D_on_gridBox2D hm N hp hc ij hij
      rw [extendZero2D_of_mem _ hij] at heq
      have hcongr := fillModelCoeff2D_congr_boundary hm N p (b₁ := extendZero2D N c)
        (b₂ := fun z ↦ if hz : z ∈ boundaryLayer2D m N then b ⟨z, hz⟩ else 0)
        (fun z hz ↦ by
          rw [dite_eq_left hz, extendZero2D_of_mem _ (boundaryLayer2D_subset_gridBox2D m N hz)])
        ij hij
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← fillModelCoeff2D_finset_sum_std m N p b ij, ← hcongr, ← heq]
    rw [hc_eq, map_sum]; simp_rw [map_smul]
    refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
    have hemem : bicubicSplineEvalOnSquare N (fun ij : gridBox2D N ↦
        fillModelCoeff2D m p (fun z ↦ if z = e.1 then 1 else 0) ij.1) ∈
        Submodule.span ℝ (Set.range fun (e : boundaryLayer2D m N)
          (xy : Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ)) ↦
          modelSplineBasis2D m N p e.1 xy.1) :=
      Submodule.subset_span ⟨e, by ext xy; exact modelSplineBasis2D_eq_bicubicEval m N p e.1 xy⟩
    exact hemem

/-- **Linear independence of `{S_e}_{e ∈ L}` restricted to `[0, N]^2`** (`1 ≤ N`). -/
theorem linearIndependent_modelSplineBasis2D_on_square {m N : ℕ} (hN : 1 ≤ N)
    (p : Fin m × Fin m → ℝ) :
    LinearIndependent ℝ (fun (e : boundaryLayer2D m N)
        (xy : Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ)) ↦
      modelSplineBasis2D m N p e.1 xy.1) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha e₀ ↦ ?_
  have hsum : bicubicSplineEvalOnSquare N (∑ e : boundaryLayer2D m N,
      a e • fun ij : gridBox2D N ↦
        fillModelCoeff2D m p (fun z ↦ if z = e.1 then 1 else 0) ij.1) = 0 := by
    rw [map_sum]; ext xy
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hxy := congrFun ha xy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hxy
    exact (Finset.sum_congr rfl fun e _ ↦ by rw [modelSplineBasis2D_eq_bicubicEval]).trans hxy
  have heval := congrFun (injective_bicubicSplineEvalOnSquare hN (hsum.trans (map_zero _).symm))
    ⟨e₀.1, boundaryLayer2D_subset_gridBox2D m N e₀.2⟩
  have hbd := (mem_boundaryLayer2D_iff m N e₀.1).mp e₀.2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hterm : ∀ e : boundaryLayer2D m N,
      fillModelCoeff2D m p (fun z ↦ if z = e.1 then 1 else 0) e₀.1 =
        if e₀ = e then 1 else 0 := fun e ↦ by
    rw [fillModelCoeff2D_of_boundary m p _ hbd.2]
    by_cases heq : e₀ = e
    · subst heq; simp
    · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq (Subtype.ext h))]
  simp_rw [hterm] at heval; simpa using heval

/-- **Global linear independence of `{S_e}_{e ∈ L}` on `ℝ × ℝ`** (`1 ≤ N`). -/
theorem linearIndependent_modelSplineBasis2D {m N : ℕ} (hN : 1 ≤ N) (p : Fin m × Fin m → ℝ) :
    LinearIndependent ℝ (fun e : boundaryLayer2D m N ↦ modelSplineBasis2D m N p e.1) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
  refine Fintype.linearIndependent_iff.mp (linearIndependent_modelSplineBasis2D_on_square hN p) a ?_
  ext xy; simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun ha xy.1
/-- **Exact dimension `#(L)`** of `modelSplineSpace2D m N p` (`1 ≤ N`, `1 ≤ m`). -/
theorem finrank_modelSplineSpace2D {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : Fin m × Fin m → ℝ} (hp : p (lastModelIdx2D hm) = 1) :
    Module.finrank ℝ (modelSplineSpace2D m N p) = (boundaryLayer2D m N).card := by
  rw [← span_modelSplineBasis2D_on_square_eq hm N hp,
    finrank_span_eq_card (linearIndependent_modelSplineBasis2D_on_square hN p), Fintype.card_coe]
/-- **Closed-form dimension `(m - 1) * (2 * N + 7 - m)`** of `modelSplineSpace2D m N p`
(`1 ≤ N`, `1 ≤ m ≤ N + 4`). -/
theorem finrank_modelSplineSpace2D_eq {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N + 4)
    {p : Fin m × Fin m → ℝ} (hp : p (lastModelIdx2D hm) = 1) :
    Module.finrank ℝ (modelSplineSpace2D m N p) = (m - 1) * (2 * N + 7 - m) := by
  rw [finrank_modelSplineSpace2D hN hm hp, card_boundaryLayer2D_factored hm hmN]
/-- **Levin's `f_3` example (line 851)**: for any normalized `6 × 6` model on `[0, 8]^2`,
`Module.finrank ℝ (modelSplineSpace2D 6 8 p) = 85`. -/
theorem finrank_modelSplineSpace2D_six_eight {p : Fin 6 × Fin 6 → ℝ}
    (hp : p (lastModelIdx2D (by omega)) = 1) :
    Module.finrank ℝ (modelSplineSpace2D 6 8 p) = 85 := by
  rw [finrank_modelSplineSpace2D (by omega) (by omega) hp, card_boundaryLayer2D_six_eight]

end BivariateSplines

/-! ### 2. Formalization Note Witnesses for Section 5.1 (Lines 833 & 840) -/

section FormalizationNoteWitnesses

/-- Literal boundary set `L = {(i, j) ∈ gridBox2D N | i ≤ m - 1 ∨ j ≤ m - 1}` from
`extension8.tex` line 833. -/
@[expose]
def literalBoundaryLayer2D (m N : ℕ) : Finset (ℤ × ℤ) :=
  (gridBox2D N).filter fun ij ↦ ij.1 ≤ (m : ℤ) - 1 ∨ ij.2 ≤ (m : ℤ) - 1
theorem literalBoundaryLayer2D_def (m N : ℕ) : literalBoundaryLayer2D m N =
    (gridBox2D N).filter fun ij ↦ ij.1 ≤ (m : ℤ) - 1 ∨ ij.2 ≤ (m : ℤ) - 1 := rfl
@[simp, grind =] theorem mem_literalBoundaryLayer2D_iff (m N : ℕ) (ij : ℤ × ℤ) :
    ij ∈ literalBoundaryLayer2D m N ↔
      ij ∈ gridBox2D N ∧ (ij.1 ≤ (m : ℤ) - 1 ∨ ij.2 ≤ (m : ℤ) - 1) := Finset.mem_filter

/-- Exact cardinality `(N + 3)^2 - (N + 2 - m)^2` of `literalBoundaryLayer2D m N` (`m ≤ N + 2`). -/
theorem card_literalBoundaryLayer2D {m N : ℕ} (hmN : m ≤ N + 2) :
    (literalBoundaryLayer2D m N).card = (N + 3) ^ 2 - (N + 2 - m) ^ 2 := by
  have hcomp : (gridBox2D N).filter (fun ij ↦ ¬ (ij.1 ≤ (m : ℤ) - 1 ∨ ij.2 ≤ (m : ℤ) - 1)) =
      Finset.Icc (((m + 1 : ℕ) : ℤ) - 1) ((N : ℤ) + 1) ×ˢ
        Finset.Icc (((m + 1 : ℕ) : ℤ) - 1) ((N : ℤ) + 1) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, mem_gridBox2D_iff, not_or, not_le,
      Finset.mem_product, Finset.mem_Icc]; omega
  have h := sdiff_filter_card_sq (N := N) (a := m + 1)
    (fun ij ↦ ij.1 ≤ (m : ℤ) - 1 ∨ ij.2 ≤ (m : ℤ) - 1) hcomp (by omega)
  rwa [show N + 3 - (m + 1) = N + 2 - m by omega] at h

/-- **Statement discrepancy witness (line 833 vs. line 851)**: for `m = 6, N = 8`,
`literalBoundaryLayer2D` has cardinality `105 ≠ 85`. -/
theorem card_literalBoundaryLayer2D_six_eight :
    (literalBoundaryLayer2D 6 8).card = 105 ∧ (literalBoundaryLayer2D 6 8).card ≠ 85 := by
  refine ⟨?_, ?_⟩ <;> · rw [card_literalBoundaryLayer2D (by omega)]; norm_num
/-- Literal unparenthesized boundary set `{(i, j) ∈ gridBox2D N | -1 ≤ i ∨ j ≤ m - 1}` from
`extension8.tex` line 833. -/
@[expose]
def unboundedLiteralBoundaryLayer2D (m N : ℕ) : Finset (ℤ × ℤ) :=
  (gridBox2D N).filter fun ij ↦ -1 ≤ ij.1 ∨ ij.2 ≤ (m : ℤ) - 1
theorem unboundedLiteralBoundaryLayer2D_def (m N : ℕ) : unboundedLiteralBoundaryLayer2D m N =
    (gridBox2D N).filter fun ij ↦ -1 ≤ ij.1 ∨ ij.2 ≤ (m : ℤ) - 1 := rfl
theorem mem_unboundedLiteralBoundaryLayer2D_iff (m N : ℕ) (ij : ℤ × ℤ) :
    ij ∈ unboundedLiteralBoundaryLayer2D m N ↔
      ij ∈ gridBox2D N ∧ (-1 ≤ ij.1 ∨ ij.2 ≤ (m : ℤ) - 1) := Finset.mem_filter
/-- Because `-1 ≤ ij.1` holds on `gridBox2D N`, `-1 ≤ ij.1 ∨ ij.2 ≤ m - 1` selects `gridBox2D N`. -/
@[simp, grind =] theorem unboundedLiteralBoundaryLayer2D_eq_gridBox2D (m N : ℕ) :
    unboundedLiteralBoundaryLayer2D m N = gridBox2D N :=
  Finset.filter_eq_self.mpr fun ij hij ↦ Or.inl ((mem_gridBox2D_iff N ij).mp hij).1
/-- Exact cardinality `(N + 3)^2` of `unboundedLiteralBoundaryLayer2D m N`. -/
theorem card_unboundedLiteralBoundaryLayer2D (m N : ℕ) :
    (unboundedLiteralBoundaryLayer2D m N).card = (N + 3) ^ 2 := by
  rw [unboundedLiteralBoundaryLayer2D_eq_gridBox2D, card_gridBox2D]
/-- **Statement discrepancy witness (line 833 unparenthesized reading)**: for `m = 6, N = 8`,
`unboundedLiteralBoundaryLayer2D 6 8 = gridBox2D 8` with cardinality `121 ≠ 85`. -/
theorem card_unboundedLiteralBoundaryLayer2D_six_eight :
    unboundedLiteralBoundaryLayer2D 6 8 = gridBox2D 8 ∧
      (unboundedLiteralBoundaryLayer2D 6 8).card = 121 ∧
      (unboundedLiteralBoundaryLayer2D 6 8).card ≠ 85 := by
  refine ⟨unboundedLiteralBoundaryLayer2D_eq_gridBox2D 6 8, ?_, ?_⟩ <;>
    · rw [card_unboundedLiteralBoundaryLayer2D]; norm_num

/-- **Statement discrepancy witness (line 840)**: for `m = 2, N = 2` and `p_{(0,0)} = -1,
p_{(1,1)} = 1`,
the array `c = δ_{(-1,-1)}` vanishes off `gridBox2D 2`, satisfies every equation in the literal
range `0 ≤ i, j ≤ N - m + 1`, violates the model at `(-2, -2)`, and its bicubic spline fails the
continuous model at `(0, 0) ∈ [0, N - m + 1]^2`. -/
theorem exists_literal_range_violates_model :
    let m : ℕ := 2; let N : ℕ := 2
    let p : Fin m × Fin m → ℝ := fun kl ↦
      if kl = (0, 0) then -1 else if kl = (1, 1) then 1 else 0
    p (lastModelIdx2D (by omega)) = 1 ∧ ∃ c : ℤ × ℤ → ℝ, (∀ ij ∉ gridBox2D N, c ij = 0) ∧
      (∀ i ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - (m : ℤ) + 1),
        ∀ j ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - (m : ℤ) + 1), ∑ kl : Fin m × Fin m,
          p kl * c (i + (kl.1.val : ℤ) + 1, j + (kl.2.val : ℤ) + 1) = 0) ∧
      (∑ kl : Fin m × Fin m,
        p kl * c ((-2 : ℤ) + (kl.1.val : ℤ) + 1, (-2 : ℤ) + (kl.2.val : ℤ) + 1) ≠ 0) ∧
      let S : ℝ × ℝ → ℝ := fun xy ↦ ∑ ij ∈ gridBox2D N,
        c ij * CardinalSpline.cardinalBicubic (xy.1 - (ij.1 : ℝ), xy.2 - (ij.2 : ℝ))
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((N + 1 - m : ℕ) : ℝ) ∧
        (∑ kl : Fin m × Fin m, p kl * S (0 + (kl.1.val : ℝ), 0 + (kl.2.val : ℝ)) ≠ 0) := by
  intro m N p; dsimp only [m, N]
  have hp : p (lastModelIdx2D (by omega)) = 1 := by simp [lastModelIdx2D, p, m]
  let c₀ : ℤ × ℤ → ℝ := fun ij ↦ if ij = (-1, -1) then 1 else 0
  refine ⟨hp, c₀, fun ij hij ↦ ite_eq_right fun h ↦ hij (by rw [h, mem_gridBox2D_iff]; omega),
    fun i hi j hj ↦ ?_, ?_, ⟨le_rfl, by norm_num⟩, ?_⟩
  · rw [Finset.mem_Icc] at hi hj; rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, p, c₀, Prod.mk.injEq]
    norm_num; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, p, c₀]
    norm_num
  · have hS : ∀ x y : ℝ, (∑ ij ∈ gridBox2D 2,
          c₀ ij * CardinalSpline.cardinalBicubic (x - (ij.1 : ℝ), y - (ij.2 : ℝ))) =
        CardinalSpline.cardinalBicubic (x + 1, y + 1) := fun x y ↦ by
      rw [Finset.sum_eq_single (-1, -1)]
      · simp [c₀]
      · intro ij _ hij; simp [c₀, hij]
      · intro hmem; exact False.elim (hmem (by rw [mem_gridBox2D_iff]; omega))
    change ∑ kl : Fin 2 × Fin 2, p kl * (∑ ij ∈ gridBox2D 2,
      c₀ ij * CardinalSpline.cardinalBicubic
        (0 + (kl.1.val : ℝ) - (ij.1 : ℝ), 0 + (kl.2.val : ℝ) - (ij.2 : ℝ))) ≠ 0
    simp_rw [hS, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, p,
      CardinalSpline.cardinalBicubic_def]
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, zero_add, CardinalSpline.cardinalCubic_one]
    norm_num

end FormalizationNoteWitnesses

end Papers.arxiv_2410_09423
