module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr

/-!
# Separable $\ell_1$-Regularized Variable Splitting and Elastic-Net Optimization

This module formalizes the separable $\ell_1$-regularized variable splitting results in Section 3
and Appendix A.2 of Alberto Bemporad, "An L-BFGS-B approach for linear and nonlinear system
identification under $\ell_1$ and group-Lasso regularization" (`arXiv:2403.03827v3`), under
standard Lean axioms.

Splitting $x = y - z$ with bound constraints $y \ge 0$ and $z \ge 0$ converts non-smooth
$\ell_1$- and elastic-net-regularized nonlinear optimization problems over $\mathbb{R}^n$
(`Fin n → ℝ`) into bound-constrained problems over the nonnegative orthant whose solutions
$(y^*, z^*)$ satisfy componentwise complementarity $y_i^* z_i^* = 0$ and recover global minimizers
$x^* = y^* - z^*$ of the original problems.

## Main declarations

* `Papers.arxiv_2403_03827.vecPosPart`, `Papers.arxiv_2403_03827.vecNegPart`,
  `Papers.arxiv_2403_03827.nonnegPairSet`,
  `Papers.arxiv_2403_03827.sum_add_eq_vecL1Norm_of_mul_eq_zero`,
  `Papers.arxiv_2403_03827.sub_smul_single_nonneg`,
  `Papers.arxiv_2403_03827.sum_sub_single_eq`.
* `Papers.arxiv_2403_03827.separableReg`, `Papers.arxiv_2403_03827.l1RegPrimalObj`,
  `Papers.arxiv_2403_03827.l1RegSplitObj`,
  `Papers.arxiv_2403_03827.complementarity_of_isMinOn_l1RegSplitObj`,
  `Papers.arxiv_2403_03827.isMinOn_l1RegPrimalObj_sub_of_isMinOn_l1RegSplitObj`,
  `Papers.arxiv_2403_03827.lemma_L1_reg`,
  `Papers.arxiv_2403_03827.isMinOn_l1RegSplitObj_of_isMinOn_l1RegPrimalObj`.
* `Papers.arxiv_2403_03827.elasticNetPrimalObj`, `Papers.arxiv_2403_03827.elasticNetSplitObj`,
  `Papers.arxiv_2403_03827.complementarity_of_isMinOn_elasticNetSplitObj`,
  `Papers.arxiv_2403_03827.cor_elastic_net`,
  `Papers.arxiv_2403_03827.elasticNetSplitQuad_eq_zero_iff`.
* `Papers.arxiv_2403_03827.subvecNonnegSet`, `Papers.arxiv_2403_03827.subvecL1RegPrimalObj`,
  `Papers.arxiv_2403_03827.subvecL1RegSplitObj`,
  `Papers.arxiv_2403_03827.lemma_L1_reg_subvector`.
* `Papers.arxiv_2403_03827.witness_cor_elastic_net_fin2`.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`, Section 3 and Appendix A.2):
* Lemma 2 (`\label{lemma:L1-reg}`, lines 327–350; `\label{eq:x-prob}`), Appendix A.2
  (`\label{app:lemma-L1-reg}`, lines 991–1021) — `l1RegPrimalObj`, `l1RegSplitObj`,
  `complementarity_of_isMinOn_l1RegSplitObj`, `lemma_L1_reg`.
* Corollary 1 (`\label{cor:elastic-net}`, lines 354–369; `\label{eq:x-elastic-net}`) —
  `elasticNetPrimalObj`, `elasticNetSplitObj`, `cor_elastic_net`,
  `elasticNetSplitQuad_eq_zero_iff`.
* Partial subvector splitting remark (`main.tex`, lines 435–438) — `subvecNonnegSet`,
  `subvecL1RegPrimalObj`, `subvecL1RegSplitObj`, `lemma_L1_reg_subvector`.
-/

public section

namespace Papers.arxiv_2403_03827

open PaperLib
open scoped BigOperators

/-! ### Positive and negative parts and the nonnegative orthant -/

section VectorPrimitives

variable {n : ℕ}

/-- The componentwise positive part $\max(x, 0)$ of a vector $x \in \mathbb{R}^n$. -/
def vecPosPart (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ max (x i) 0

theorem vecPosPart_def (x : Fin n → ℝ) : vecPosPart x = fun i ↦ max (x i) 0 := by rfl

@[simp, grind =]
theorem vecPosPart_apply (x : Fin n → ℝ) (i : Fin n) : vecPosPart x i = max (x i) 0 := by rfl

/-- The componentwise negative part $\max(-x, 0)$ of a vector $x \in \mathbb{R}^n$. -/
def vecNegPart (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ max (-x i) 0

theorem vecNegPart_def (x : Fin n → ℝ) : vecNegPart x = fun i ↦ max (-x i) 0 := by rfl

@[simp, grind =]
theorem vecNegPart_apply (x : Fin n → ℝ) (i : Fin n) : vecNegPart x i = max (-x i) 0 := by rfl

/-- The nonnegative orthant domain $\{(y, z) \in \mathbb{R}^n \times \mathbb{R}^n \mid y \ge 0,
z \ge 0\}$ for bound-constrained variable splitting. -/
def nonnegPairSet (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem nonnegPairSet_def (n : ℕ) :
    nonnegPairSet n = {p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_nonnegPairSet_iff {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ nonnegPairSet n ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by rfl

@[simp]
theorem vecPosPart_nonneg (x : Fin n → ℝ) : 0 ≤ vecPosPart x := fun _ ↦ le_max_right _ _

@[simp]
theorem vecNegPart_nonneg (x : Fin n → ℝ) : 0 ≤ vecNegPart x := fun _ ↦ le_max_right _ _

theorem vecPosPart_NegPart_mem_nonnegPairSet (x : Fin n → ℝ) :
    (vecPosPart x, vecNegPart x) ∈ nonnegPairSet n :=
  ⟨vecPosPart_nonneg x, vecNegPart_nonneg x⟩

/-- Every vector $x \in \mathbb{R}^n$ decomposes as $\max(x, 0) - \max(-x, 0) = x$. -/
@[simp, grind =]
theorem vecPosPart_sub_vecNegPart (x : Fin n → ℝ) : vecPosPart x - vecNegPart x = x := by
  ext i
  simp only [Pi.sub_apply, vecPosPart_apply, vecNegPart_apply]
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The componentwise positive and negative parts of $x \in \mathbb{R}^n$ are complementary:
$\max(x_i, 0)\max(-x_i, 0) = 0$. -/
@[grind =]
theorem vecPosPart_mul_vecNegPart (x : Fin n → ℝ) (i : Fin n) :
    vecPosPart x i * vecNegPart x i = 0 := by
  simp only [vecPosPart_apply, vecNegPart_apply]
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
  · rw [max_eq_right h, zero_mul]

/-- The sum of the positive and negative parts of $x_i$ equals $|x_i|$. -/
@[grind =]
theorem vecPosPart_add_vecNegPart (x : Fin n → ℝ) (i : Fin n) :
    vecPosPart x i + vecNegPart x i = |x i| := by
  simp only [vecPosPart_apply, vecNegPart_apply]
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- Summing $\max(x_i, 0) + \max(-x_i, 0)$ over all coordinates recovers the $\ell_1$ norm
$\|x\|_1$. -/
theorem sum_vecPosPart_add_vecNegPart (x : Fin n → ℝ) :
    (∑ i : Fin n, (vecPosPart x i + vecNegPart x i)) = Matrix.vecL1Norm x := by
  rw [Matrix.vecL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ vecPosPart_add_vecNegPart x i

/-- If $a \ge 0$, $b \ge 0$, and $a b = 0$, then $a + b = |a - b|$. -/
theorem add_eq_abs_sub_of_nonneg_of_mul_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b = 0) : a + b = |a - b| := by
  rcases mul_eq_zero.mp hab with rfl | rfl
  · rw [zero_add, zero_sub, abs_neg, abs_of_nonneg hb]
  · rw [add_zero, sub_zero, abs_of_nonneg ha]

/-- For nonnegative vectors $y, z \ge 0$ satisfying componentwise complementarity $y_i z_i = 0$,
the linear sum $\sum_{i=1}^n (y_i + z_i)$ equals $\|y - z\|_1$. -/
theorem sum_add_eq_vecL1Norm_of_mul_eq_zero {y z : Fin n → ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcompl : ∀ i : Fin n, y i * z i = 0) :
    (∑ i : Fin n, (y i + z i)) = Matrix.vecL1Norm (y - z) := by
  rw [Matrix.vecL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦
    add_eq_abs_sub_of_nonneg_of_mul_eq_zero (hy i) (hz i) (hcompl i)

/-- Subtracting $\alpha e_i$ from a nonnegative vector $x \ge 0$ preserves nonnegativity whenever
$\alpha \le x_i$. -/
theorem sub_smul_single_nonneg {x : Fin n → ℝ} (hx : 0 ≤ x) (i : Fin n) {α : ℝ}
    (hα : α ≤ x i) : 0 ≤ x - α • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
  intro j
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with hji
  · subst hji; linarith
  · simp only [mul_zero, sub_zero]; exact hx j

/-- Subtracting $\alpha e_i$ from $x \in \mathbb{R}^n$ decreases the sum of its coordinates by
$\alpha$. -/
theorem sum_sub_single_eq (x : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    (∑ j : Fin n, (x - α • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j) = (∑ j : Fin n, x j) - α := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

end VectorPrimitives

/-! ### Separable convex $\ell_1$-regularized nonlinear programming -/

section SeparableL1Regularization

variable {n : ℕ}

/-- A separable regularizer $r(x) = \sum_{i=1}^n r_i(x_i)$ on $\mathbb{R}^n$. -/
def separableReg (r : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, r i (x i)

theorem separableReg_def (r : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    separableReg r x = ∑ i : Fin n, r i (x i) := by rfl

/-- The primal $\ell_1$-regularized objective $f(x) + \tau \|x\|_1 + r(x)$ with separable
regularizer $r(x) = \sum_{i=1}^n r_i(x_i)$. -/
noncomputable def l1RegPrimalObj (f : (Fin n → ℝ) → ℝ) (τ : ℝ) (r : Fin n → ℝ → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  f x + τ * Matrix.vecL1Norm x + separableReg r x

theorem l1RegPrimalObj_def (f : (Fin n → ℝ) → ℝ) (τ : ℝ) (r : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    l1RegPrimalObj f τ r x = f x + τ * Matrix.vecL1Norm x + separableReg r x := by rfl

/-- The bound-constrained split objective
$g(y, z) = f(y - z) + \tau \sum_{i=1}^n (y_i + z_i) + r(y) + r(-z)$ over $y, z \ge 0$. -/
def l1RegSplitObj (f : (Fin n → ℝ) → ℝ) (τ : ℝ) (r : Fin n → ℝ → ℝ) (y z : Fin n → ℝ) : ℝ :=
  f (y - z) + τ * (∑ i : Fin n, (y i + z i)) + separableReg r y + separableReg r (-z)

theorem l1RegSplitObj_def (f : (Fin n → ℝ) → ℝ) (τ : ℝ) (r : Fin n → ℝ → ℝ)
    (y z : Fin n → ℝ) :
    l1RegSplitObj f τ r y z =
      f (y - z) + τ * (∑ i : Fin n, (y i + z i)) + separableReg r y + separableReg r (-z) := by
  rfl

/-- If each coordinate regularizer $r_i$ is symmetric ($r_i(t) = r_i(-t)$), then $r(-z) = r(z)$
in the split objective $g(y, z)$. -/
theorem separableReg_neg_eq_of_even {r : Fin n → ℝ → ℝ}
    (heven : ∀ (i : Fin n) (t : ℝ), r i t = r i (-t)) (z : Fin n → ℝ) :
    separableReg r (-z) = separableReg r z := by
  simp only [separableReg_def, Pi.neg_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (heven i (z i)).symm

/-- For symmetric coordinate regularizers $r_i(t) = r_i(-t)$, the split objective replaces
$r(-z)$ with $r(z)$. -/
theorem l1RegSplitObj_eq_of_even (f : (Fin n → ℝ) → ℝ) (τ : ℝ) {r : Fin n → ℝ → ℝ}
    (heven : ∀ (i : Fin n) (t : ℝ), r i t = r i (-t)) (y z : Fin n → ℝ) :
    l1RegSplitObj f τ r y z =
      f (y - z) + τ * (∑ i : Fin n, (y i + z i)) + separableReg r y + separableReg r z := by
  rw [l1RegSplitObj_def, separableReg_neg_eq_of_even heven]

private lemma coord_reg_add_neg_eq_sub_of_mul_eq_zero {ri : ℝ → ℝ} (hzero : ri 0 = 0)
    {a b : ℝ} (hab : a * b = 0) : ri a + ri (-b) = ri (a - b) := by
  rcases mul_eq_zero.mp hab with rfl | rfl
  · rw [hzero, zero_add, zero_sub]
  · rw [neg_zero, hzero, add_zero, sub_zero]

/-- Under componentwise complementarity $y_i z_i = 0$ and $r_i(0) = 0$, the split separable
regularizer $r(y) + r(-z)$ coincides with $r(y - z)$. -/
theorem separableReg_add_neg_eq_sub_of_mul_eq_zero {r : Fin n → ℝ → ℝ}
    (hzero : ∀ i : Fin n, r i 0 = 0) {y z : Fin n → ℝ}
    (hcompl : ∀ i : Fin n, y i * z i = 0) :
    separableReg r y + separableReg r (-z) = separableReg r (y - z) := by
  simp only [separableReg_def, ← Finset.sum_add_distrib, Pi.neg_apply, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ ↦ coord_reg_add_neg_eq_sub_of_mul_eq_zero (hzero i) (hcompl i)

/-- Under nonnegativity $y, z \ge 0$, complementarity $y_i z_i = 0$, and $r_i(0) = 0$, the split
objective $g(y, z)$ equals the primal objective at $y - z$. -/
theorem l1RegSplitObj_eq_l1RegPrimalObj_of_mul_eq_zero (f : (Fin n → ℝ) → ℝ) (τ : ℝ)
    {r : Fin n → ℝ → ℝ} (hzero : ∀ i : Fin n, r i 0 = 0) {y z : Fin n → ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hcompl : ∀ i : Fin n, y i * z i = 0) :
    l1RegSplitObj f τ r y z = l1RegPrimalObj f τ r (y - z) := by
  rw [l1RegSplitObj_def, l1RegPrimalObj_def, sum_add_eq_vecL1Norm_of_mul_eq_zero hy hz hcompl,
    add_assoc (f (y - z) + τ * Matrix.vecL1Norm (y - z)),
    separableReg_add_neg_eq_sub_of_mul_eq_zero hzero hcompl]

/-- Evaluating the split objective at the positive and negative parts $(\max(x, 0), \max(-x, 0))$
recovers the primal objective at $x$. -/
@[simp, grind =]
theorem l1RegSplitObj_vecPosPart_vecNegPart (f : (Fin n → ℝ) → ℝ) (τ : ℝ)
    {r : Fin n → ℝ → ℝ} (hzero : ∀ i : Fin n, r i 0 = 0) (x : Fin n → ℝ) :
    l1RegSplitObj f τ r (vecPosPart x) (vecNegPart x) = l1RegPrimalObj f τ r x := by
  rw [l1RegSplitObj_eq_l1RegPrimalObj_of_mul_eq_zero f τ hzero (vecPosPart_nonneg x)
      (vecNegPart_nonneg x) (vecPosPart_mul_vecNegPart x), vecPosPart_sub_vecNegPart]

private lemma convex_add_neg_le {ri : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ri) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : y + z ≠ 0) :
    ri (y - z) + ri 0 ≤ ri y + ri (-z) := by
  have hsum_pos : 0 < y + z := lt_of_le_of_ne (add_nonneg hy hz) (Ne.symm hsum)
  let a : ℝ := y / (y + z)
  let b : ℝ := z / (y + z)
  have ha : 0 ≤ a := div_nonneg hy (le_of_lt hsum_pos)
  have hb : 0 ≤ b := div_nonneg hz (le_of_lt hsum_pos)
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_self hsum]
  have hba : b + a = 1 := by rw [add_comm, hab]
  have hcomb1 : a • y + b • (-z) = y - z := by
    change (y / (y + z)) * y + (z / (y + z)) * (-z) = y - z; field_simp; ring
  have hcomb2 : b • y + a • (-z) = 0 := by
    change (z / (y + z)) * y + (y / (y + z)) * (-z) = 0; field_simp; ring
  have h1 := hconv.2 (Set.mem_univ y) (Set.mem_univ (-z)) ha hb hab
  rw [hcomb1, smul_eq_mul, smul_eq_mul] at h1
  have h2 := hconv.2 (Set.mem_univ y) (Set.mem_univ (-z)) hb ha hba
  rw [hcomb2, smul_eq_mul, smul_eq_mul] at h2
  calc
    ri (y - z) + ri 0 ≤ (a * ri y + b * ri (-z)) + (b * ri y + a * ri (-z)) := add_le_add h1 h2
    _ = (a + b) * ri y + (a + b) * ri (-z) := by ring
    _ = ri y + ri (-z) := by rw [hab, one_mul, one_mul]

private lemma add_neg_sub_min_le_of_convexOn {ri : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ri) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    ri (y - min y z) + ri (-(z - min y z)) ≤ ri y + ri (-z) := by
  have hsum_ineq := convex_add_neg_le hconv (le_of_lt hy) (le_of_lt hz) (ne_of_gt (add_pos hy hz))
  rcases le_total y z with hyz | hzy
  · rw [min_eq_left hyz, sub_self, neg_sub, add_comm (ri 0)]; exact hsum_ineq
  · rw [min_eq_right hzy, sub_self, neg_zero]; exact hsum_ineq

/-- Componentwise complementarity for the bound-constrained $\ell_1$-regularized split problem:
if $\tau > 0$ and each $r_i : \mathbb{R} \to \mathbb{R}$ is convex on $\mathbb{R}$, then any
minimizer $(y^*, z^*)$ of $g(y, z)$ over $y, z \ge 0$ satisfies $y_i^* z_i^* = 0$ for every
coordinate $i$.

Note that nonnegativity $r_i(t) \ge 0$ for $t \ge 0$ (and even $r_i(0) = 0$) is not required here,
because convexity of $r_i$ on $\mathbb{R}$ directly yields
$r_i(y - \alpha) + r_i(-(z - \alpha)) = r_i(y - z) + r_i(0) \le r_i(y) + r_i(-z)$ for
$\alpha = \min(y, z)$ and $y, z > 0$. -/
theorem complementarity_of_isMinOn_l1RegSplitObj {f : (Fin n → ℝ) → ℝ} {τ : ℝ}
    {r : Fin n → ℝ → ℝ} (hτ : 0 < τ) (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (r i))
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ l1RegSplitObj f τ r p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) (i : Fin n) :
    yStar i * zStar i = 0 := by
  by_contra hne
  have hy_pos : 0 < yStar i := lt_of_le_of_ne (hmem.1 i) fun h ↦ hne (by rw [← h, zero_mul])
  have hz_pos : 0 < zStar i := lt_of_le_of_ne (hmem.2 i) fun h ↦ hne (by rw [← h, mul_zero])
  let α : ℝ := min (yStar i) (zStar i)
  have hα_pos : 0 < α := lt_min hy_pos hz_pos
  let yBar : Fin n → ℝ := yStar - α • (Pi.single i (1 : ℝ) : Fin n → ℝ)
  let zBar : Fin n → ℝ := zStar - α • (Pi.single i (1 : ℝ) : Fin n → ℝ)
  have hBar_mem : (yBar, zBar) ∈ nonnegPairSet n :=
    ⟨sub_smul_single_nonneg hmem.1 i (min_le_left _ _),
      sub_smul_single_nonneg hmem.2 i (min_le_right _ _)⟩
  have hsub_eq : yBar - zBar = yStar - zStar := by dsimp [yBar, zBar]; abel
  have hsum_lt :
      τ * (∑ j : Fin n, (yBar j + zBar j)) < τ * (∑ j : Fin n, (yStar j + zStar j)) := by
    have hsum_eq :
        (∑ j : Fin n, (yBar j + zBar j)) = (∑ j : Fin n, (yStar j + zStar j)) - 2 * α := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_sub_single_eq yStar i α, sum_sub_single_eq zStar i α]; ring
    rw [hsum_eq]; nlinarith
  have hreg_le :
      separableReg r yBar + separableReg r (-zBar) ≤
        separableReg r yStar + separableReg r (-zStar) := by
    simp only [separableReg_def, ← Finset.sum_add_distrib, Pi.neg_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [yBar, zBar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hji
    · subst hji; simp only [mul_one]
      exact add_neg_sub_min_le_of_convexOn (hconv j) hy_pos hz_pos
    · simp only [mul_zero, sub_zero, le_refl]
  have hobj_lt : l1RegSplitObj f τ r yBar zBar < l1RegSplitObj f τ r yStar zStar := by
    rw [l1RegSplitObj_def, l1RegSplitObj_def, hsub_eq]; linarith
  exact not_lt_of_ge (isMinOn_iff.mp hmin (yBar, zBar) hBar_mem) hobj_lt

/-- Primal optimality of $x^* = y^* - z^*$ for the $\ell_1$-regularized problem: if $(y^*, z^*)$
minimizes the split objective $g(y, z)$ over $y, z \ge 0$ with $\tau > 0$ and convex coordinate
regularizers $r_i$ satisfying $r_i(0) = 0$, then $y^* - z^*$ globally minimizes
$f(x) + \tau \|x\|_1 + r(x)$ over $\mathbb{R}^n$.

Nonnegativity $r_i(t) \ge 0$ for $t \ge 0$ is not required because convexity of $r_i$ on
$\mathbb{R}$ together with $r_i(0) = 0$ directly yields
$r_i(y - \alpha) + r_i(-(z - \alpha)) \le r_i(y) + r_i(-z)$ for $\alpha = \min(y, z)$. -/
theorem isMinOn_l1RegPrimalObj_sub_of_isMinOn_l1RegSplitObj {f : (Fin n → ℝ) → ℝ} {τ : ℝ}
    {r : Fin n → ℝ → ℝ} (hτ : 0 < τ) (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (r i))
    (hzero : ∀ i : Fin n, r i 0 = 0)
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ l1RegSplitObj f τ r p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) :
    IsMinOn (l1RegPrimalObj f τ r) Set.univ (yStar - zStar) := by
  have hcompl := complementarity_of_isMinOn_l1RegSplitObj hτ hconv hmem hmin
  rw [isMinOn_iff]
  intro x _
  have hStar_eq := l1RegSplitObj_eq_l1RegPrimalObj_of_mul_eq_zero f τ hzero hmem.1 hmem.2 hcompl
  have hx_eq := l1RegSplitObj_vecPosPart_vecNegPart f τ hzero x
  have hle :=
    isMinOn_iff.mp hmin (vecPosPart x, vecNegPart x) (vecPosPart_NegPart_mem_nonnegPairSet x)
  linarith

/-- **Lemma 2**: Any solution $(y^*, z^*)$ of
the bound-constrained split problem $\min_{y, z \ge 0} g(y, z)$ with $\tau > 0$ and convex
coordinate regularizers $r_i : \mathbb{R} \to \mathbb{R}$ satisfying $r_i(0) = 0$ obeys the
complementarity condition $y_i^* z_i^* = 0$ for all $i = 1, \ldots, n$, and $x^* = y^* - z^*$ is a
global solution of the $\ell_1$-regularized nonlinear programming problem
$\min_x f(x) + \tau \|x\|_1 + r(x)$.

This strictly generalizes the nonnegativity hypothesis $r_i(t) \ge 0$ for $t \ge 0$: convexity of
$r_i$ on $\mathbb{R}$ together with $r_i(0) = 0$ directly implies
$r_i(y - \alpha) + r_i(-(z - \alpha)) \le r_i(y) + r_i(-z)$ for $\alpha = \min(y, z)$ and
$y, z > 0$. -/
theorem lemma_L1_reg {f : (Fin n → ℝ) → ℝ} {τ : ℝ} {r : Fin n → ℝ → ℝ}
    (hτ : 0 < τ) (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (r i))
    (hzero : ∀ i : Fin n, r i 0 = 0)
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ l1RegSplitObj f τ r p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) :
    (∀ i : Fin n, yStar i * zStar i = 0) ∧
      IsMinOn (l1RegPrimalObj f τ r) Set.univ (yStar - zStar) :=
  ⟨complementarity_of_isMinOn_l1RegSplitObj hτ hconv hmem hmin,
    isMinOn_l1RegPrimalObj_sub_of_isMinOn_l1RegSplitObj hτ hconv hzero hmem hmin⟩

/-- Converse lifting for $\ell_1$-regularized nonlinear programming: if $x^*$ globally minimizes
$f(x) + \tau \|x\|_1 + r(x)$ on $\mathbb{R}^n$, then $(\max(x^*, 0), \max(-x^*, 0))$ minimizes
$g(y, z)$ over $y, z \ge 0$. -/
theorem isMinOn_l1RegSplitObj_of_isMinOn_l1RegPrimalObj {f : (Fin n → ℝ) → ℝ} {τ : ℝ}
    {r : Fin n → ℝ → ℝ} (hτ : 0 ≤ τ) (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (r i))
    (hzero : ∀ i : Fin n, r i 0 = 0) {xStar : Fin n → ℝ}
    (hmin : IsMinOn (l1RegPrimalObj f τ r) Set.univ xStar) :
    IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ l1RegSplitObj f τ r p.1 p.2)
      (nonnegPairSet n) (vecPosPart xStar, vecNegPart xStar) := by
  rw [isMinOn_iff]
  rintro ⟨y, z⟩ ⟨hy, hz⟩
  dsimp only
  rw [l1RegSplitObj_vecPosPart_vecNegPart f τ hzero xStar]
  have hprimal_le := isMinOn_iff.mp hmin (y - z) (Set.mem_univ _)
  have hl1_le : Matrix.vecL1Norm (y - z) ≤ ∑ i : Fin n, (y i + z i) := by
    rw [Matrix.vecL1Norm_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : |y i - z i| ≤ |y i| + |z i| := abs_sub (y i) (z i)
    rwa [abs_of_nonneg (hy i), abs_of_nonneg (hz i)] at h1
  have hreg_le : separableReg r (y - z) ≤ separableReg r y + separableReg r (-z) := by
    simp only [separableReg_def, ← Finset.sum_add_distrib, Pi.sub_apply, Pi.neg_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hy0 : 0 ≤ y i := hy i
    have hz0 : 0 ≤ z i := hz i
    by_cases hsum : y i + z i = 0
    · have hyi : y i = 0 := by linarith
      have hzi : z i = 0 := by linarith
      simp [hyi, hzi, hzero i]
    · have h := convex_add_neg_le (hconv i) hy0 hz0 hsum
      rwa [hzero i, add_zero] at h
  simp only [l1RegPrimalObj_def] at hprimal_le ⊢
  rw [l1RegSplitObj_def]
  nlinarith

end SeparableL1Regularization

/-! ### Elastic-net regularization -/

section ElasticNet

variable {n : ℕ}

/-- The primal elastic-net objective $f(x) + \tau \|x\|_1 + \rho \|x\|_2^2$. -/
noncomputable def elasticNetPrimalObj (f : (Fin n → ℝ) → ℝ) (τ ρ : ℝ) (x : Fin n → ℝ) : ℝ :=
  f x + τ * Matrix.vecL1Norm x + ρ * Matrix.vecL2NormSq x

theorem elasticNetPrimalObj_def (f : (Fin n → ℝ) → ℝ) (τ ρ : ℝ) (x : Fin n → ℝ) :
    elasticNetPrimalObj f τ ρ x =
      f x + τ * Matrix.vecL1Norm x + ρ * Matrix.vecL2NormSq x := by rfl

/-- The bound-constrained split elastic-net objective
$f(y - z) + \tau \sum_{i=1}^n (y_i + z_i) + \rho (\|y\|_2^2 + \|z\|_2^2)$. -/
noncomputable def elasticNetSplitObj (f : (Fin n → ℝ) → ℝ) (τ ρ : ℝ) (y z : Fin n → ℝ) : ℝ :=
  f (y - z) + τ * (∑ i : Fin n, (y i + z i)) +
    ρ * (Matrix.vecL2NormSq y + Matrix.vecL2NormSq z)

theorem elasticNetSplitObj_def (f : (Fin n → ℝ) → ℝ) (τ ρ : ℝ) (y z : Fin n → ℝ) :
    elasticNetSplitObj f τ ρ y z =
      f (y - z) + τ * (∑ i : Fin n, (y i + z i)) +
        ρ * (Matrix.vecL2NormSq y + Matrix.vecL2NormSq z) := by rfl

/-- The primal elastic-net objective is an instance of `l1RegPrimalObj` with coordinate
regularizers $r_i(t) = \rho t^2$. -/
theorem elasticNetPrimalObj_eq_l1RegPrimalObj (f : (Fin n → ℝ) → ℝ) (τ ρ : ℝ) (x : Fin n → ℝ) :
    elasticNetPrimalObj f τ ρ x = l1RegPrimalObj f τ (fun _ t ↦ ρ * t ^ 2) x := by
  simp [elasticNetPrimalObj_def, l1RegPrimalObj_def, separableReg_def, Matrix.vecL2NormSq_def,
    Finset.mul_sum]

/-- The split elastic-net objective is an instance of `l1RegSplitObj` with coordinate
regularizers $r_i(t) = \rho t^2$. -/
theorem elasticNetSplitObj_eq_l1RegSplitObj (f : (Fin n → ℝ) → ℝ) (τ ρ : ℝ) (y z : Fin n → ℝ) :
    elasticNetSplitObj f τ ρ y z = l1RegSplitObj f τ (fun _ t ↦ ρ * t ^ 2) y z := by
  simp [elasticNetSplitObj_def, l1RegSplitObj_def, separableReg_def, Matrix.vecL2NormSq_def,
    mul_add, Finset.mul_sum, add_assoc]

private lemma convexOn_quad_penalty {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ρ * t ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : (a + b) * (a * (ρ * u ^ 2) + b * (ρ * v ^ 2)) - ρ * (a * u + b * v) ^ 2 =
      ρ * (a * b * (u - v) ^ 2) := by ring
  rw [hab, one_mul] at hdiff
  have hnonneg : 0 ≤ ρ * (a * b * (u - v) ^ 2) :=
    mul_nonneg hρ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v)))
  linarith

/-- Any minimizer $(y^*, z^*)$ of the bound-constrained elastic-net objective over $y, z \ge 0$
with $\rho > 0$ and $\tau > 0$ satisfies complementarity $y_i^* z_i^* = 0$ for all $i$. -/
theorem complementarity_of_isMinOn_elasticNetSplitObj {f : (Fin n → ℝ) → ℝ} {τ ρ : ℝ}
    (hρ : 0 < ρ) (hτ : 0 < τ) {yStar zStar : Fin n → ℝ}
    (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ elasticNetSplitObj f τ ρ p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) (i : Fin n) :
    yStar i * zStar i = 0 := by
  have hmin' : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      l1RegSplitObj f τ (fun _ t ↦ ρ * t ^ 2) p.1 p.2) (nonnegPairSet n) (yStar, zStar) := by
    simpa only [← elasticNetSplitObj_eq_l1RegSplitObj] using hmin
  exact complementarity_of_isMinOn_l1RegSplitObj hτ
    (fun _ ↦ convexOn_quad_penalty (le_of_lt hρ)) hmem hmin' i

/-- **Corollary 1**: For $\rho > 0$ and $\tau > 0$, if $(y^*, z^*)$
minimizes the bound-constrained elastic-net objective
$f(y - z) + \tau \sum_{i=1}^n (y_i + z_i) + \rho(\|y\|_2^2 + \|z\|_2^2)$ over
$y, z \ge 0$, then $x^* = y^* - z^*$ is a global solution of the elastic-net problem
$\min_x f(x) + \tau \|x\|_1 + \rho \|x\|_2^2$. -/
theorem cor_elastic_net {f : (Fin n → ℝ) → ℝ} {τ ρ : ℝ}
    (hρ : 0 < ρ) (hτ : 0 < τ) {yStar zStar : Fin n → ℝ}
    (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ elasticNetSplitObj f τ ρ p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) :
    IsMinOn (elasticNetPrimalObj f τ ρ) Set.univ (yStar - zStar) := by
  have hmin' : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      l1RegSplitObj f τ (fun _ t ↦ ρ * t ^ 2) p.1 p.2) (nonnegPairSet n) (yStar, zStar) := by
    simpa only [← elasticNetSplitObj_eq_l1RegSplitObj] using hmin
  have hprimal := isMinOn_l1RegPrimalObj_sub_of_isMinOn_l1RegSplitObj hτ
    (fun _ ↦ convexOn_quad_penalty (le_of_lt hρ)) (fun _ ↦ by ring) hmem hmin'
  have hfun : l1RegPrimalObj f τ (fun _ t ↦ ρ * t ^ 2) = elasticNetPrimalObj f τ ρ :=
    funext fun x ↦ (elasticNetPrimalObj_eq_l1RegPrimalObj f τ ρ x).symm
  rwa [hfun] at hprimal

/-- Positive-definiteness of the split quadratic penalty $\rho(\|y\|_2^2 + \|z\|_2^2)$ on
$(y, z) \in \mathbb{R}^n \times \mathbb{R}^n$: for $\rho > 0$, the penalty vanishes if and only
if both $y = 0$ and $z = 0$ (whereas $\rho \|y - z\|_2^2$ vanishes along the entire subspace
$y = z$). -/
theorem elasticNetSplitQuad_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (y z : Fin n → ℝ) :
    ρ * (Matrix.vecL2NormSq y + Matrix.vecL2NormSq z) = 0 ↔ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    have hsum := (mul_eq_zero.mp h).resolve_left (ne_of_gt hρ)
    have hy : Matrix.vecL2NormSq y = 0 := by
      linarith [Matrix.vecL2NormSq_nonneg y, Matrix.vecL2NormSq_nonneg z]
    have hz : Matrix.vecL2NormSq z = 0 := by
      linarith [Matrix.vecL2NormSq_nonneg y, Matrix.vecL2NormSq_nonneg z]
    exact ⟨Matrix.vecL2NormSq_eq_zero_iff.mp hy, Matrix.vecL2NormSq_eq_zero_iff.mp hz⟩
  · rintro ⟨rfl, rfl⟩
    rw [Matrix.vecL2NormSq_zero, add_zero, mul_zero]

end ElasticNet

/-! ### Partial variable splitting on a regularized subvector -/

section SubvectorSplitting

variable {nI nU : ℕ}

/-- The feasible set $\{(y_I, z_I, x_U) \mid y_I \ge 0,\ z_I \ge 0\}$ when only the subvector
$x_I \in \mathbb{R}^{n_I}$ is split as $x_I = y_I - z_I$ and $x_U \in \mathbb{R}^{n_U}$ is free. -/
def subvecNonnegSet (nI nU : ℕ) : Set ((Fin nI → ℝ) × (Fin nI → ℝ) × (Fin nU → ℝ)) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}

theorem subvecNonnegSet_def (nI nU : ℕ) :
    subvecNonnegSet nI nU =
      {p : (Fin nI → ℝ) × (Fin nI → ℝ) × (Fin nU → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2.1} := by rfl

@[simp, grind =]
theorem mem_subvecNonnegSet_iff {p : (Fin nI → ℝ) × (Fin nI → ℝ) × (Fin nU → ℝ)} :
    p ∈ subvecNonnegSet nI nU ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 := by rfl

/-- Primal objective $f(x_I, x_U) + \tau \|x_I\|_1 + \sum_{i=1}^{n_I} r_i(x_{I,i})$ when only the
subvector $x_I \in \mathbb{R}^{n_I}$ enters the non-smooth $\ell_1$ and separable regularizers. -/
noncomputable def subvecL1RegPrimalObj (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ) (τ : ℝ)
    (r : Fin nI → ℝ → ℝ) (xI : Fin nI → ℝ) (xU : Fin nU → ℝ) : ℝ :=
  l1RegPrimalObj (fun x ↦ f x xU) τ r xI

theorem subvecL1RegPrimalObj_def (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ) (τ : ℝ)
    (r : Fin nI → ℝ → ℝ) (xI : Fin nI → ℝ) (xU : Fin nU → ℝ) :
    subvecL1RegPrimalObj f τ r xI xU =
      f xI xU + τ * Matrix.vecL1Norm xI + separableReg r xI := by rfl

/-- Split objective $f(y_I - z_I, x_U) + \tau \sum_{i=1}^{n_I} (y_{I,i} + z_{I,i}) + r(y_I) +
r(-z_I)$ when only the subvector $x_I = y_I - z_I$ is split into $y_I, z_I \ge 0$. -/
def subvecL1RegSplitObj (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ) (τ : ℝ)
    (r : Fin nI → ℝ → ℝ) (yI zI : Fin nI → ℝ) (xU : Fin nU → ℝ) : ℝ :=
  l1RegSplitObj (fun x ↦ f x xU) τ r yI zI

theorem subvecL1RegSplitObj_def (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ) (τ : ℝ)
    (r : Fin nI → ℝ → ℝ) (yI zI : Fin nI → ℝ) (xU : Fin nU → ℝ) :
    subvecL1RegSplitObj f τ r yI zI xU =
      f (yI - zI) xU + τ * (∑ i : Fin nI, (yI i + zI i)) +
        separableReg r yI + separableReg r (-zI) := by rfl

/-- Extension of **Lemma 2** to partial variable splitting
(`main.tex:435–438`): when only a subvector $x_I \in \mathbb{R}^{n_I}$ of $(x_I, x_U)$ enters the
regularization term and is replaced by $x_I = y_I - z_I$ with $y_I, z_I \ge 0$, any minimizer
$(y_I^*, z_I^*, x_U^*)$ satisfies $y_{I,i}^* z_{I,i}^* = 0$ for all $i = 1, \ldots, n_I$, and
$(y_I^* - z_I^*, x_U^*)$ globally minimizes the primal objective.

As in `lemma_L1_reg`, nonnegativity $r_i(t) \ge 0$ for $t \ge 0$ is not required. -/
theorem lemma_L1_reg_subvector {f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ} {τ : ℝ}
    {r : Fin nI → ℝ → ℝ} (hτ : 0 < τ) (hconv : ∀ i : Fin nI, ConvexOn ℝ Set.univ (r i))
    (hzero : ∀ i : Fin nI, r i 0 = 0)
    {yIStar zIStar : Fin nI → ℝ} {xUStar : Fin nU → ℝ}
    (hmem : (yIStar, zIStar, xUStar) ∈ subvecNonnegSet nI nU)
    (hmin : IsMinOn (fun p : (Fin nI → ℝ) × (Fin nI → ℝ) × (Fin nU → ℝ) ↦
      subvecL1RegSplitObj f τ r p.1 p.2.1 p.2.2)
      (subvecNonnegSet nI nU) (yIStar, zIStar, xUStar)) :
    (∀ i : Fin nI, yIStar i * zIStar i = 0) ∧
      IsMinOn (fun p : (Fin nI → ℝ) × (Fin nU → ℝ) ↦ subvecL1RegPrimalObj f τ r p.1 p.2)
        Set.univ (yIStar - zIStar, xUStar) := by
  have hmin_slice : IsMinOn (fun p : (Fin nI → ℝ) × (Fin nI → ℝ) ↦
      l1RegSplitObj (fun x ↦ f x xUStar) τ r p.1 p.2) (nonnegPairSet nI) (yIStar, zIStar) := by
    rw [isMinOn_iff]; rintro ⟨yI, zI⟩ ⟨hyI, hzI⟩
    exact isMinOn_iff.mp hmin (yI, zI, xUStar) ⟨hyI, hzI⟩
  have hcompl := complementarity_of_isMinOn_l1RegSplitObj hτ hconv hmem hmin_slice
  refine ⟨hcompl, ?_⟩
  rw [isMinOn_iff]; rintro ⟨xI, xU⟩ _; dsimp only [subvecL1RegPrimalObj]
  have hStar_eq := l1RegSplitObj_eq_l1RegPrimalObj_of_mul_eq_zero (fun x ↦ f x xUStar) τ hzero
    hmem.1 hmem.2 hcompl
  have hx_eq := l1RegSplitObj_vecPosPart_vecNegPart (fun x ↦ f x xU) τ hzero xI
  have hle := isMinOn_iff.mp hmin (vecPosPart xI, vecNegPart xI, xU)
    ⟨vecPosPart_nonneg xI, vecNegPart_nonneg xI⟩
  dsimp only [subvecL1RegSplitObj] at hle; linarith

end SubvectorSplitting

/-! ### Two-dimensional intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Concrete two-dimensional loss $f(x) = -4(x_0 - x_1)$ on $\mathbb{R}^2$ for the elastic-net
splitting witness. -/
def witnessElasticNetLoss (x : Fin 2 → ℝ) : ℝ := -4 * (x 0 - x 1)

theorem witnessElasticNetLoss_def (x : Fin 2 → ℝ) :
    witnessElasticNetLoss x = -4 * (x 0 - x 1) := by rfl

/-- Optimal positive part $y^* = (3/2, 0) \in \mathbb{R}^2$ for the elastic-net witness. -/
noncomputable def witnessElasticNetYStar : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (3 / 2 : ℝ) else 0

theorem witnessElasticNetYStar_def :
    witnessElasticNetYStar = fun i : Fin 2 ↦ if i = 0 then (3 / 2 : ℝ) else 0 := by rfl

@[simp]
theorem witnessElasticNetYStar_apply (i : Fin 2) :
    witnessElasticNetYStar i = if i = 0 then (3 / 2 : ℝ) else 0 := by rfl

/-- Optimal negative part $z^* = (0, 3/2) \in \mathbb{R}^2$ for the elastic-net witness. -/
noncomputable def witnessElasticNetZStar : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (0 : ℝ) else 3 / 2

theorem witnessElasticNetZStar_def :
    witnessElasticNetZStar = fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 3 / 2 := by rfl

@[simp]
theorem witnessElasticNetZStar_apply (i : Fin 2) :
    witnessElasticNetZStar i = if i = 0 then (0 : ℝ) else 3 / 2 := by rfl

/-- Non-vacuity witness on $\mathbb{R}^2$ for elastic-net variable splitting: the nonzero pair
$(y^*, z^*) = ((3/2, 0), (0, 3/2)) \in \mathbb{R}_{\ge 0}^2 \times \mathbb{R}_{\ge 0}^2$ globally
minimizes the split elastic-net objective with $\tau = 1$ and $\rho = 1$, satisfies componentwise
complementarity $y_i^* z_i^* = 0$, and produces the global minimizer
$x^* = y^* - z^* = (3/2, -3/2)$ of the non-smooth primal elastic-net objective. -/
theorem witness_cor_elastic_net_fin2 :
    (witnessElasticNetYStar, witnessElasticNetZStar) ∈ nonnegPairSet 2 ∧
      witnessElasticNetYStar ≠ 0 ∧ witnessElasticNetZStar ≠ 0 ∧
      (∀ i : Fin 2, witnessElasticNetYStar i * witnessElasticNetZStar i = 0) ∧
      IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        elasticNetSplitObj witnessElasticNetLoss 1 1 p.1 p.2)
        (nonnegPairSet 2) (witnessElasticNetYStar, witnessElasticNetZStar) ∧
      IsMinOn (elasticNetPrimalObj witnessElasticNetLoss 1 1) Set.univ
        (witnessElasticNetYStar - witnessElasticNetZStar) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hmem : (witnessElasticNetYStar, witnessElasticNetZStar) ∈ nonnegPairSet 2 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp only [Pi.zero_apply, witnessElasticNetYStar_apply]; norm_num
      · simp only [Pi.zero_apply, witnessElasticNetYStar_apply]; norm_num
    · fin_cases i
      · simp only [Pi.zero_apply, witnessElasticNetZStar_apply]; norm_num
      · simp only [Pi.zero_apply, witnessElasticNetZStar_apply]; norm_num
  have hy_ne : witnessElasticNetYStar ≠ 0 := fun h ↦ by
    have h0 : witnessElasticNetYStar 0 = 0 := congrFun h 0
    simp only [witnessElasticNetYStar_apply, ↓reduceIte] at h0
    norm_num at h0
  have hz_ne : witnessElasticNetZStar ≠ 0 := fun h ↦ by
    have h1 : witnessElasticNetZStar 1 = 0 := congrFun h 1
    simp only [witnessElasticNetZStar_apply, h10, ↓reduceIte] at h1
    norm_num at h1
  have hmin_split : IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      elasticNetSplitObj witnessElasticNetLoss 1 1 p.1 p.2)
      (nonnegPairSet 2) (witnessElasticNetYStar, witnessElasticNetZStar) := by
    rw [isMinOn_iff]; rintro ⟨y, z⟩ ⟨hy, hz⟩
    have hy1 : 0 ≤ y 1 := hy 1
    have hz0 : 0 ≤ z 0 := hz 0
    dsimp only
    rw [elasticNetSplitObj_def, elasticNetSplitObj_def,
      witnessElasticNetLoss_def, witnessElasticNetLoss_def,
      Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def,
      Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Pi.sub_apply, witnessElasticNetYStar_apply, witnessElasticNetZStar_apply,
      ↓reduceIte, h10]
    have hdiff : (-4 * (y 0 - z 0 - (y 1 - z 1)) + 1 * (y 0 + z 0 + (y 1 + z 1)) +
          1 * (y 0 ^ 2 + y 1 ^ 2 + (z 0 ^ 2 + z 1 ^ 2))) -
        (-4 * (3 / 2 - 0 - (0 - 3 / 2)) + 1 * (3 / 2 + 0 + (0 + 3 / 2)) +
          1 * ((3 / 2 : ℝ) ^ 2 + 0 ^ 2 + (0 ^ 2 + (3 / 2 : ℝ) ^ 2))) =
        (y 0 - 3 / 2) ^ 2 + (z 0 ^ 2 + 5 * z 0) +
          (y 1 ^ 2 + 5 * y 1) + (z 1 - 3 / 2) ^ 2 := by ring
    linarith [sq_nonneg (y 0 - 3 / 2), sq_nonneg (z 1 - 3 / 2), sq_nonneg (z 0), sq_nonneg (y 1)]
  refine ⟨hmem, hy_ne, hz_ne, ?_, hmin_split, ?_⟩
  · exact complementarity_of_isMinOn_elasticNetSplitObj zero_lt_one zero_lt_one hmem hmin_split
  · exact cor_elastic_net zero_lt_one zero_lt_one hmem hmin_split

end NonVacuityWitness

end Papers.arxiv_2403_03827

end
