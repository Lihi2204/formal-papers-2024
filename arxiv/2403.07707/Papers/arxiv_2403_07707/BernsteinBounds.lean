module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo M. G. Vila, Eric C. Kerrigan, Paul
   Bruce, "Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems",
   arXiv:2403.07707 (v4), https://arxiv.org/abs/2403.07707, DOI:
   https://doi.org/10.1109/TAC.2026.3678437. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid

/-!
# Bernstein Polynomial Basis Conversion and Tightness Bounds

Monomial-to-Bernstein basis conversion matrix $B$, convex-hull enclosure and endpoint tightness
properties on $[0, 1]$ and arbitrary compact intervals $[a, b]$, small-step geometric series
positivity, and explicit counterexamples showing that monotonic polynomials need not be tightly
bounded by their Bernstein coefficients.

## Main declarations

- `Papers.arxiv_2403_07707.bernsteinCoeffMatrix`: lower-triangular conversion matrix $B$ mapping
  monomial coefficients $\{\alpha_k\}_{k=0}^{n_p}$ to Bernstein coefficients
  $\{\beta_j\}_{j=0}^{n_p}$.
- `Papers.arxiv_2403_07707.sum_bernsteinCoeffMatrix_mulVec_mul_eval`: exact polynomial identity
  $\sum_{j=0}^{n_p} (B\alpha)_j b_{n_p, j}(t) = \sum_{k=0}^{n_p} \alpha_k t^k$.
- `Papers.arxiv_2403_07707.bernsteinEval`: polynomial evaluation in the degree-$n_p$ Bernstein
  basis on $\mathbb{R}$.
- `Papers.arxiv_2403_07707.min_bernsteinCoeff_le_sInf_image`,
  `Papers.arxiv_2403_07707.sSup_image_le_max_bernsteinCoeff`,
  `Papers.arxiv_2403_07707.bernsteinCoeff_zero_eq_min_imp`,
  `Papers.arxiv_2403_07707.bernsteinCoeff_last_eq_max_imp`,
  `Papers.arxiv_2403_07707.bernsteinCoeff_zero_eq_max_imp`,
  `Papers.arxiv_2403_07707.bernsteinCoeff_last_eq_min_imp`: convex-hull bounds and endpoint
  tightness implications on $[0, 1]$, together with `lemma1_converse_counterexample`.
- `Papers.arxiv_2403_07707.intervalBernsteinCoeff`,
  `Papers.arxiv_2403_07707.IsTightlyBoundedOn`: interval-rescaled Bernstein coefficients and
  tight-bound predicate on $[a, b]$.
- `Papers.arxiv_2403_07707.exists_threshold_geometric_poly_nonneg`,
  `Papers.arxiv_2403_07707.exists_scalar_geometric_poly_nonneg`: small-step positivity of
  $c_1 h + \sum_{k=2}^{n_p} c_k h^k$ when $c_1 > 0$.
- `Papers.arxiv_2403_07707.monotoneCounterexamplePoly`,
  `Papers.arxiv_2403_07707.strictAntiOn_monotoneCounterexamplePoly`,
  `Papers.arxiv_2403_07707.not_isTightlyBoundedOn_monotoneCounterexamplePoly`: concrete strictly
  monotone cubic polynomial on $[0, 1]$ whose Bernstein coefficients strictly exceed its range.

## Source correspondence

From `brief.tex` (`arXiv:2403.07707v4`, Section II):
- Eqs. (4)–(6):
  `bernsteinCoeffMatrix`, `bernsteinEval`, `sum_bernsteinCoeffMatrix_mulVec_mul_eval`.
- Lemma 1 (Eqs. (9)–(13)):
  `min_bernsteinCoeff_le_sInf_image`, `sSup_image_le_max_bernsteinCoeff`,
  `bernsteinCoeff_zero_eq_min_imp`, `bernsteinCoeff_last_eq_max_imp`,
  `bernsteinCoeff_zero_eq_max_imp`, `bernsteinCoeff_last_eq_min_imp`, and
  `lemma1_converse_counterexample`.
- Lemma 2 (Eq. (14)):
  `exists_threshold_geometric_poly_nonneg`, `exists_scalar_geometric_poly_nonneg`.
- Section II-B (Figure 5): `monotoneCounterexamplePoly`,
  `strictAntiOn_monotoneCounterexamplePoly`, `not_isTightlyBoundedOn_monotoneCounterexamplePoly`.
-/

public section

namespace Papers.arxiv_2403_07707

open Polynomial
open scoped Polynomial

section BernsteinConversion

/-- Lower-triangular basis conversion matrix $B \in \mathbb{R}^{(n_p + 1) \times (n_p + 1)}$
mapping monomial coefficients $\{\alpha_k\}_{k=0}^{n_p}$ to Bernstein coefficients
$\{\beta_j\}_{j=0}^{n_p}$ via $B_{j,k} = \binom{j}{k} / \binom{n_p}{k}$ for $k \le j$ and $0$
otherwise. -/
@[expose, nolint defsWithUnderscore] noncomputable def bernsteinCoeffMatrix
    (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k ↦
    if k.1 ≤ j.1 then (j.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) else 0

/-- Definitional entry formula for `bernsteinCoeffMatrix`. -/
lemma bernsteinCoeffMatrix_def (n : ℕ) (j k : Fin (n + 1)) :
    bernsteinCoeffMatrix n j k =
      if k.1 ≤ j.1 then (j.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) else 0 := rfl

/-- Lower-triangular entry formula of `bernsteinCoeffMatrix` for `k ≤ j`. -/
lemma bernsteinCoeffMatrix_apply_of_le {n : ℕ} {j k : Fin (n + 1)} (hkj : k.1 ≤ j.1) :
    bernsteinCoeffMatrix n j k = (j.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) := by
  simp [bernsteinCoeffMatrix_def, hkj]

/-- Strictly upper-triangular entries of `bernsteinCoeffMatrix` vanish. -/
lemma bernsteinCoeffMatrix_apply_of_gt {n : ℕ} {j k : Fin (n + 1)} (hjk : j.1 < k.1) :
    bernsteinCoeffMatrix n j k = 0 := by
  simp [bernsteinCoeffMatrix_def, Nat.not_le_of_gt hjk]

/-- The zeroth column of `bernsteinCoeffMatrix` is identically `1`. -/
@[simp]
lemma bernsteinCoeffMatrix_zero_col (n : ℕ) (j : Fin (n + 1)) :
    bernsteinCoeffMatrix n j 0 = 1 := by
  simp [bernsteinCoeffMatrix_def]

/-- The last row of `bernsteinCoeffMatrix` is identically `1`. -/
@[simp]
lemma bernsteinCoeffMatrix_last_row (n : ℕ) (k : Fin (n + 1)) :
    bernsteinCoeffMatrix n (Fin.last n) k = 1 := by
  have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  have hpos : (n.choose k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  simp [bernsteinCoeffMatrix_def, hk, div_self hpos]

/-- Every entry of `bernsteinCoeffMatrix` is nonnegative. -/
lemma bernsteinCoeffMatrix_nonneg (n : ℕ) (j k : Fin (n + 1)) :
    0 ≤ bernsteinCoeffMatrix n j k := by
  rw [bernsteinCoeffMatrix_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Every lower-triangular entry `k ≤ j` of `bernsteinCoeffMatrix` is strictly positive. -/
lemma bernsteinCoeffMatrix_pos_of_le {n : ℕ} {j k : Fin (n + 1)} (hkj : k.1 ≤ j.1) :
    0 < bernsteinCoeffMatrix n j k := by
  rw [bernsteinCoeffMatrix_apply_of_le hkj]
  have h1 : 0 < j.1.choose k.1 := Nat.choose_pos hkj
  have h2 : 0 < n.choose k.1 := Nat.choose_pos (Nat.lt_succ_iff.mp k.2)
  positivity

private lemma choose_lt_choose_of_lt {j k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hjn : j < n) :
    j.choose k < n.choose k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn' : k ≤ n
    · by_cases hjn' : j < n
      · have hle : n.choose k ≤ (n + 1).choose k := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [Nat.choose_succ_succ]
          exact Nat.le_add_left _ _
        exact lt_of_lt_of_le (ih hkn' hjn') hle
      · have hjeq : j = n := by omega
        subst hjeq
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.choose_succ_succ]
        exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega : k' ≤ j))
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [Nat.choose_eq_zero_of_lt hjn, Nat.choose_self]
      exact Nat.zero_lt_one

/-- Strictly interior rows `1 ≤ j < n` and non-constant columns `1 ≤ k` of
`bernsteinCoeffMatrix` satisfy $B_{j,k} < 1$. -/
lemma bernsteinCoeffMatrix_lt_one {n : ℕ} {j k : Fin (n + 1)}
    (hjn : j.1 < n) (hk1 : 1 ≤ k.1) :
    bernsteinCoeffMatrix n j k < 1 := by
  by_cases hkj : k.1 ≤ j.1
  · rw [bernsteinCoeffMatrix_apply_of_le hkj]
    have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    have hden : (0 : ℝ) < n.choose k.1 := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    rw [div_lt_one hden]
    exact_mod_cast choose_lt_choose_of_lt hk1 hkn hjn
  · rw [bernsteinCoeffMatrix_apply_of_gt (Nat.lt_of_not_ge hkj)]
    exact zero_lt_one

/-- Monomial expansion in the Bernstein polynomial basis:
$t^k = \sum_{j=0}^{n} B_{j,k} b_{n,j}(t)$ for every $k \le n$. -/
theorem pow_eq_sum_bernsteinCoeffMatrix_mul_eval (n : ℕ) (k : Fin (n + 1)) (t : ℝ) :
    t ^ k.1 = ∑ j : Fin (n + 1),
      bernsteinCoeffMatrix n j k * (bernsteinPolynomial ℝ n j.1).eval t := by
  have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  have hbin : (t + (1 - t)) ^ (n - k.1) =
      ∑ r ∈ Finset.range (n - k.1 + 1),
        ((n - k.1).choose r : ℝ) * t ^ r * (1 - t) ^ (n - k.1 - r) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [add_sub_cancel, one_pow] at hbin
  have hpow : t ^ k.1 =
      ∑ r ∈ Finset.range (n - k.1 + 1),
        ((n - k.1).choose r : ℝ) * t ^ (k.1 + r) * (1 - t) ^ (n - (k.1 + r)) := by
    calc t ^ k.1 = t ^ k.1 * 1 := (mul_one _).symm
      _ = t ^ k.1 * ∑ r ∈ Finset.range (n - k.1 + 1),
            ((n - k.1).choose r : ℝ) * t ^ r * (1 - t) ^ (n - k.1 - r) := by rw [← hbin]
      _ = ∑ r ∈ Finset.range (n - k.1 + 1),
            ((n - k.1).choose r : ℝ) * t ^ (k.1 + r) * (1 - t) ^ (n - (k.1 + r)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr' : r ≤ n - k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hexp : n - k.1 - r = n - (k.1 + r) := by omega
          rw [pow_add, hexp]; ring
  have hrew : (∑ j : Fin (n + 1),
      bernsteinCoeffMatrix n j k * (bernsteinPolynomial ℝ n j.1).eval t) =
      ∑ j ∈ Finset.range (n + 1),
        (if hj : j < n + 1 then
          bernsteinCoeffMatrix n ⟨j, hj⟩ k * (bernsteinPolynomial ℝ n j).eval t
        else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left]
  rw [hrew]
  have hsplit :
      ∑ j ∈ Finset.range (n + 1),
        (if hj : j < n + 1 then
          bernsteinCoeffMatrix n ⟨j, hj⟩ k * (bernsteinPolynomial ℝ n j).eval t
        else 0) =
      ∑ j ∈ Finset.Ico k.1 (n + 1),
        ((n - k.1).choose (j - k.1) : ℝ) * t ^ j * (1 - t) ^ (n - j) := by
    have hsub : Finset.Ico k.1 (n + 1) ⊆ Finset.range (n + 1) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_range.mpr hj.2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hjk : k.1 ≤ j := hj.1
      rw [dite_eq_left]
      · rw [bernsteinCoeffMatrix_apply_of_le (j := ⟨j, hj.2⟩) hjk]
        simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub,
          eval_one]
        have hden : (n.choose k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
        have hchoose : (j.choose k.1 : ℝ) / (n.choose k.1 : ℝ) * (n.choose j : ℝ) =
            ((n - k.1).choose (j - k.1) : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff hden]
          have hnat : n.choose j * j.choose k.1 = n.choose k.1 * (n - k.1).choose (j - k.1) :=
            Nat.choose_mul hjk
          have hcast : (n.choose j : ℝ) * (j.choose k.1 : ℝ) =
              (n.choose k.1 : ℝ) * ((n - k.1).choose (j - k.1) : ℝ) := by exact_mod_cast hnat
          linarith [mul_comm (j.choose k.1 : ℝ) (n.choose j : ℝ),
            mul_comm ((n - k.1).choose (j - k.1) : ℝ) (n.choose k.1 : ℝ)]
        calc (j.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
                ((n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j))
            = ((j.choose k.1 : ℝ) / (n.choose k.1 : ℝ) * (n.choose j : ℝ)) *
                t ^ j * (1 - t) ^ (n - j) := by ring
          _ = ((n - k.1).choose (j - k.1) : ℝ) * t ^ j * (1 - t) ^ (n - j) := by rw [hchoose]
      · exact hj.2
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico, not_and] at hnot
      have hlt : j < k.1 := by omega
      rw [dite_eq_left]
      · rw [bernsteinCoeffMatrix_apply_of_gt (j := ⟨j, hj⟩) hlt, zero_mul]
      · exact hj
  rw [hsplit, hpow]
  refine Finset.sum_bij (fun r _ ↦ k.1 + r)
    (fun r hr ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
      have := Finset.mem_range.mp hr; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ?_)
    (fun r _ ↦ by simp)
  rw [Finset.mem_Ico] at hj
  exact ⟨j - k.1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Change-of-basis identity between monomial coefficients $\alpha$ and Bernstein coefficients
$\beta = B \alpha$:
$\sum_{j=0}^{n} (B\alpha)_j b_{n,j}(t) = \sum_{k=0}^{n} \alpha_k t^k$. -/
theorem sum_bernsteinCoeffMatrix_mulVec_mul_eval (n : ℕ) (α : Fin (n + 1) → ℝ) (t : ℝ) :
    ∑ j : Fin (n + 1),
      (bernsteinCoeffMatrix n).mulVec α j * (bernsteinPolynomial ℝ n j.1).eval t =
      ∑ k : Fin (n + 1), α k * t ^ k.1 := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_eq_sum_bernsteinCoeffMatrix_mul_eval n k t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Bernstein representation of any real polynomial $p \in \mathbb{R}[X]$ of degree at
most $n$ on $\mathbb{R}$. -/
theorem poly_eval_eq_sum_bernsteinCoeffMatrix {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (t : ℝ) :
    p.eval t = ∑ j : Fin (n + 1),
      (bernsteinCoeffMatrix n).mulVec (fun k : Fin (n + 1) ↦ p.coeff k.1) j *
        (bernsteinPolynomial ℝ n j.1).eval t := by
  rw [sum_bernsteinCoeffMatrix_mulVec_mul_eval, p.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * t ^ k)]

end BernsteinConversion

section BernsteinBoundsLemma

/-- Evaluation of a degree-$n$ polynomial given by its Bernstein coefficients
$\beta : \mathrm{Fin}(n + 1) \to \mathbb{R}$ at $t \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def bernsteinEval
    (n : ℕ) (β : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), β j * (bernsteinPolynomial ℝ n j.1).eval t

lemma bernsteinEval_def (n : ℕ) (β : Fin (n + 1) → ℝ) :
    bernsteinEval n β = fun t ↦ ∑ j : Fin (n + 1), β j * (bernsteinPolynomial ℝ n j.1).eval t :=
  rfl

@[grind =]
lemma bernsteinEval_apply (n : ℕ) (β : Fin (n + 1) → ℝ) (t : ℝ) :
    bernsteinEval n β t = ∑ j : Fin (n + 1), β j * (bernsteinPolynomial ℝ n j.1).eval t :=
  rfl

/-- Endpoint evaluation at $t = 0$: $p(0) = \beta_0$. -/
@[simp, grind =]
theorem bernsteinEval_zero (n : ℕ) (β : Fin (n + 1) → ℝ) :
    bernsteinEval n β 0 = β 0 := by
  rw [bernsteinEval_apply, Finset.sum_eq_single 0]
  · simp [bernsteinPolynomial.eval_at_0]
  · intro j _ hj0
    have hval : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp [bernsteinPolynomial.eval_at_0, hval]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Endpoint evaluation at $t = 1$: $p(1) = \beta_{n}$. -/
@[simp, grind =]
theorem bernsteinEval_one (n : ℕ) (β : Fin (n + 1) → ℝ) :
    bernsteinEval n β 1 = β (Fin.last n) := by
  rw [bernsteinEval_apply, Finset.sum_eq_single (Fin.last n)]
  · simp [bernsteinPolynomial.eval_at_1]
  · intro j _ hjlast
    have hval : (j : ℕ) ≠ n := fun h ↦ hjlast (Fin.ext h)
    simp [bernsteinPolynomial.eval_at_1, hval]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Continuity of `bernsteinEval n β` on $\mathbb{R}$. -/
theorem continuous_bernsteinEval (n : ℕ) (β : Fin (n + 1) → ℝ) :
    Continuous (bernsteinEval n β) := by
  rw [bernsteinEval_def]
  classical
  induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (bernsteinPolynomial ℝ n a.1).continuous).add ih

private lemma sum_bernsteinPolynomial_eval (n : ℕ) (t : ℝ) :
    ∑ j : Fin (n + 1), (bernsteinPolynomial ℝ n j.1).eval t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (bernsteinPolynomial ℝ n j).eval t),
    ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum ℝ n, Polynomial.eval_one]

/-- Lower convex-hull bound on $[0, 1]$: $\min_j \beta_j \le p(t)$ for all $t \in [0, 1]$. -/
theorem min_bernsteinCoeff_le_bernsteinEval (n : ℕ) (β : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Finset.univ.inf' Finset.univ_nonempty β ≤ bernsteinEval n β t := by
  set m := Finset.univ.inf' Finset.univ_nonempty β
  calc m = m * ∑ j : Fin (n + 1), (bernsteinPolynomial ℝ n j.1).eval t := by
          rw [sum_bernsteinPolynomial_eval, mul_one]
    _ = ∑ j : Fin (n + 1), m * (bernsteinPolynomial ℝ n j.1).eval t := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin (n + 1), β j * (bernsteinPolynomial ℝ n j.1).eval t := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (Finset.inf'_le β (Finset.mem_univ j))
            (bernsteinPolynomial_eval_nonneg ht.1 ht.2)
    _ = bernsteinEval n β t := rfl

/-- Upper convex-hull bound on $[0, 1]$: $p(t) \le \max_j \beta_j$ for all $t \in [0, 1]$. -/
theorem bernsteinEval_le_max_bernsteinCoeff (n : ℕ) (β : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinEval n β t ≤ Finset.univ.sup' Finset.univ_nonempty β := by
  set M := Finset.univ.sup' Finset.univ_nonempty β
  calc bernsteinEval n β t
        = ∑ j : Fin (n + 1), β j * (bernsteinPolynomial ℝ n j.1).eval t := rfl
    _ ≤ ∑ j : Fin (n + 1), M * (bernsteinPolynomial ℝ n j.1).eval t := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' β (Finset.mem_univ j))
            (bernsteinPolynomial_eval_nonneg ht.1 ht.2)
    _ = M * ∑ j : Fin (n + 1), (bernsteinPolynomial ℝ n j.1).eval t :=
          (Finset.mul_sum _ _ _).symm
    _ = M := by rw [sum_bernsteinPolynomial_eval, mul_one]

/-- Interval containment from Bernstein coefficients: if $p_\ell \le \beta_j \le p_u$ for all $j$,
then $p_\ell \le p(t) \le p_u$ for all $t \in [0, 1]$. -/
theorem bernsteinEval_mem_Icc_of_coeff_mem_Icc (n : ℕ) (β : Fin (n + 1) → ℝ) {p_l p_u : ℝ}
    (hβ : ∀ j, β j ∈ Set.Icc p_l p_u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinEval n β t ∈ Set.Icc p_l p_u := by
  refine ⟨?_, ?_⟩
  · exact le_trans ((Finset.le_inf'_iff Finset.univ_nonempty β).mpr fun j _ ↦ (hβ j).1)
      (min_bernsteinCoeff_le_bernsteinEval n β ht)
  · exact le_trans (bernsteinEval_le_max_bernsteinCoeff n β ht)
      ((Finset.sup'_le_iff Finset.univ_nonempty β).mpr fun j _ ↦ (hβ j).2)

private lemma bddBelow_bernsteinEval_image (n : ℕ) (β : Fin (n + 1) → ℝ) :
    BddBelow ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) :=
  ⟨Finset.univ.inf' Finset.univ_nonempty β, by
    rintro _ ⟨t, ht, rfl⟩
    exact min_bernsteinCoeff_le_bernsteinEval n β ht⟩

private lemma bddAbove_bernsteinEval_image (n : ℕ) (β : Fin (n + 1) → ℝ) :
    BddAbove ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) :=
  ⟨Finset.univ.sup' Finset.univ_nonempty β, by
    rintro _ ⟨t, ht, rfl⟩
    exact bernsteinEval_le_max_bernsteinCoeff n β ht⟩

/-- Lemma 1 (lower convex-hull bound, Eq. (9)): $\min_j \beta_j \le p_{\min}$ on
$[0, 1]$. -/
theorem min_bernsteinCoeff_le_sInf_image (n : ℕ) (β : Fin (n + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty β ≤ sInf ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) := by
  refine le_csInf ⟨bernsteinEval n β 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact min_bernsteinCoeff_le_bernsteinEval n β ht

/-- Lemma 1 (upper convex-hull bound, Eq. (9)): $p_{\max} \le \max_j \beta_j$ on
$[0, 1]$. -/
theorem sSup_image_le_max_bernsteinCoeff (n : ℕ) (β : Fin (n + 1) → ℝ) :
    sSup ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) ≤ Finset.univ.sup' Finset.univ_nonempty β := by
  refine csSup_le ⟨bernsteinEval n β 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact bernsteinEval_le_max_bernsteinCoeff n β ht

/-- Lemma 1 (left-endpoint minimum tightness, Eq. (10)):
$\beta_0 = \min_j \beta_j \implies \beta_0 = p_{\min}$. -/
theorem bernsteinCoeff_zero_eq_min_imp (n : ℕ) (β : Fin (n + 1) → ℝ)
    (h : β 0 = Finset.univ.inf' Finset.univ_nonempty β) :
    β 0 = sInf ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) := by
  have h0_mem : β 0 ∈ (bernsteinEval n β) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, bernsteinEval_zero n β⟩
  refine le_antisymm ?_ (csInf_le (bddBelow_bernsteinEval_image n β) h0_mem)
  rw [h]
  exact min_bernsteinCoeff_le_sInf_image n β

/-- Lemma 1 (right-endpoint maximum tightness, Eq. (11)):
$\beta_{n} = \max_j \beta_j \implies \beta_{n} = p_{\max}$. -/
theorem bernsteinCoeff_last_eq_max_imp (n : ℕ) (β : Fin (n + 1) → ℝ)
    (h : β (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty β) :
    β (Fin.last n) = sSup ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) := by
  have h1_mem : β (Fin.last n) ∈ (bernsteinEval n β) '' Set.Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, bernsteinEval_one n β⟩
  refine le_antisymm (le_csSup (bddAbove_bernsteinEval_image n β) h1_mem) ?_
  rw [h]
  exact sSup_image_le_max_bernsteinCoeff n β

/-- Lemma 1 (left-endpoint maximum tightness, Eq. (12)):
$\beta_0 = \max_j \beta_j \implies \beta_0 = p_{\max}$. -/
theorem bernsteinCoeff_zero_eq_max_imp (n : ℕ) (β : Fin (n + 1) → ℝ)
    (h : β 0 = Finset.univ.sup' Finset.univ_nonempty β) :
    β 0 = sSup ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) := by
  have h0_mem : β 0 ∈ (bernsteinEval n β) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, bernsteinEval_zero n β⟩
  refine le_antisymm (le_csSup (bddAbove_bernsteinEval_image n β) h0_mem) ?_
  rw [h]
  exact sSup_image_le_max_bernsteinCoeff n β

/-- Lemma 1 (right-endpoint minimum tightness, Eq. (13)):
$\beta_{n} = \min_j \beta_j \implies \beta_{n} = p_{\min}$. -/
theorem bernsteinCoeff_last_eq_min_imp (n : ℕ) (β : Fin (n + 1) → ℝ)
    (h : β (Fin.last n) = Finset.univ.inf' Finset.univ_nonempty β) :
    β (Fin.last n) = sInf ((bernsteinEval n β) '' Set.Icc (0 : ℝ) 1) := by
  have h1_mem : β (Fin.last n) ∈ (bernsteinEval n β) '' Set.Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, bernsteinEval_one n β⟩
  refine le_antisymm ?_ (csInf_le (bddBelow_bernsteinEval_image n β) h1_mem)
  rw [h]
  exact min_bernsteinCoeff_le_sInf_image n β

/-- Counterexample showing that the converse of Lemma 1 (Eq. (11)) fails at
degree $3$: the cubic with Bernstein coefficients $\beta = (0, 2, -2, 1)$ represents
$p(t) = 6t - 18t^2 + 13t^3$, which attains its maximum $p_{\max} = p(1) = \beta_3 = 1$ on $[0, 1]$,
yet $\beta_3 = 1 \ne 2 = \max_j \beta_j$. -/
theorem lemma1_converse_counterexample :
    let β : Fin 4 → ℝ := ![0, 2, -2, 1]
    β (Fin.last 3) = sSup ((bernsteinEval 3 β) '' Set.Icc (0 : ℝ) 1) ∧
      β (Fin.last 3) ≠ Finset.univ.sup' Finset.univ_nonempty β := by
  dsimp only
  set β : Fin 4 → ℝ := ![0, 2, -2, 1]
  have heval : ∀ t : ℝ, bernsteinEval 3 β t = 6 * t - 18 * t ^ 2 + 13 * t ^ 3 := by
    intro t
    rw [bernsteinEval_apply, Fin.sum_univ_four]
    have hb0 : β 0 = 0 := rfl
    have hb1 : β 1 = 2 := rfl
    have hb2 : β 2 = -2 := rfl
    have hb3 : β 3 = 1 := rfl
    rw [hb0, hb1, hb2, hb3]
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
    norm_num
    ring
  have hlast : β (Fin.last 3) = 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hlast]
    refine le_antisymm ?_ ?_
    · exact le_csSup (bddAbove_bernsteinEval_image 3 β)
        ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [bernsteinEval_one, hlast]⟩
    · refine csSup_le ⟨bernsteinEval 3 β 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [heval]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hquad : 0 ≤ 13 * (t - 5 / 26) ^ 2 + 27 / 52 := by positivity
      have hdiff : 1 - (6 * t - 18 * t ^ 2 + 13 * t ^ 3) =
          (1 - t) * (13 * (t - 5 / 26) ^ 2 + 27 / 52) := by ring
      nlinarith [mul_nonneg h1t hquad]
  · intro h
    have hle : β 1 ≤ Finset.univ.sup' Finset.univ_nonempty β :=
      Finset.le_sup' β (Finset.mem_univ 1)
    rw [← h, hlast] at hle
    norm_num [β] at hle

end BernsteinBoundsLemma

section IntervalTightness

/-- Degree-$n$ Bernstein coefficients of a polynomial $p \in \mathbb{R}[X]$ rescaled to the
compact interval $[a, b]$ via $s \mapsto p(a + (b - a) s)$ for $s \in [0, 1]$. -/
@[expose, nolint defsWithUnderscore] noncomputable def intervalBernsteinCoeff
    (n : ℕ) (p : ℝ[X]) (a b : ℝ) : Fin (n + 1) → ℝ :=
  (bernsteinCoeffMatrix n).mulVec fun k : Fin (n + 1) ↦
    (p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)).coeff k.1

lemma intervalBernsteinCoeff_def (n : ℕ) (p : ℝ[X]) (a b : ℝ) :
    intervalBernsteinCoeff n p a b =
      (bernsteinCoeffMatrix n).mulVec fun k : Fin (n + 1) ↦
        (p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)).coeff k.1 :=
  rfl

/-- Evaluation of `bernsteinEval n (intervalBernsteinCoeff n p a b)` at $s \in \mathbb{R}$
recovers $p(a + (b - a) s)$ whenever $p.\mathrm{natDegree} \le n$. -/
theorem bernsteinEval_intervalBernsteinCoeff {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (a b s : ℝ) :
    bernsteinEval n (intervalBernsteinCoeff n p a b) s = p.eval (a + (b - a) * s) := by
  let q := p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  have hdeg_lin : (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X).natDegree ≤ 1 := by
    compute_degree!
  have hdeg : q.natDegree ≤ n := by
    calc q.natDegree
        ≤ p.natDegree * (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hp hdeg_lin
      _ = n := Nat.mul_one n
  rw [bernsteinEval_apply, intervalBernsteinCoeff_def,
    ← poly_eval_eq_sum_bernsteinCoeffMatrix hdeg s]
  simp [q, Polynomial.eval_comp]

/-- Endpoint values of `intervalBernsteinCoeff n p a b` when $p.\mathrm{natDegree} \le n$. -/
theorem intervalBernsteinCoeff_zero {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (a b : ℝ) :
    intervalBernsteinCoeff n p a b 0 = p.eval a := by
  have h := bernsteinEval_intervalBernsteinCoeff hp a b 0
  rw [bernsteinEval_zero, mul_zero, add_zero] at h
  exact h

theorem intervalBernsteinCoeff_last {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (a b : ℝ) :
    intervalBernsteinCoeff n p a b (Fin.last n) = p.eval b := by
  have h := bernsteinEval_intervalBernsteinCoeff hp a b 1
  rw [bernsteinEval_one, mul_one, add_sub_cancel] at h
  exact h

/-- A polynomial $p \in \mathbb{R}[X]$ is *tightly bounded* by its degree-$n$ Bernstein
coefficients on $[a, b]$ when every coefficient $\beta_j$ lies in the convex hull of the endpoint
values $\{p(a), p(b)\}$. -/
@[expose, nolint defsWithUnderscore] def IsTightlyBoundedOn
    (n : ℕ) (p : ℝ[X]) (a b : ℝ) : Prop :=
  ∀ j : Fin (n + 1),
    min (p.eval a) (p.eval b) ≤ intervalBernsteinCoeff n p a b j ∧
      intervalBernsteinCoeff n p a b j ≤ max (p.eval a) (p.eval b)

/-- Characterization of `IsTightlyBoundedOn` via $\min_j \beta_j = \min(p(a), p(b))$ and
$\max_j \beta_j = \max(p(a), p(b))$ for $p.\mathrm{natDegree} \le n$. -/
theorem isTightlyBoundedOn_iff_min_max {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (a b : ℝ) :
    IsTightlyBoundedOn n p a b ↔
      Finset.univ.inf' Finset.univ_nonempty (intervalBernsteinCoeff n p a b) =
          min (p.eval a) (p.eval b) ∧
        Finset.univ.sup' Finset.univ_nonempty (intervalBernsteinCoeff n p a b) =
          max (p.eval a) (p.eval b) := by
  set β := intervalBernsteinCoeff n p a b
  have h0 : β 0 = p.eval a := intervalBernsteinCoeff_zero hp a b
  have hlast : β (Fin.last n) = p.eval b := intervalBernsteinCoeff_last hp a b
  have hmin_le : Finset.univ.inf' Finset.univ_nonempty β ≤ min (p.eval a) (p.eval b) := by
    rw [← h0, ← hlast]
    exact le_min (Finset.inf'_le β (Finset.mem_univ 0))
      (Finset.inf'_le β (Finset.mem_univ (Fin.last n)))
  have hle_max : max (p.eval a) (p.eval b) ≤ Finset.univ.sup' Finset.univ_nonempty β := by
    rw [← h0, ← hlast]
    exact max_le (Finset.le_sup' β (Finset.mem_univ 0))
      (Finset.le_sup' β (Finset.mem_univ (Fin.last n)))
  constructor
  · intro h
    refine ⟨le_antisymm hmin_le ?_, le_antisymm ?_ hle_max⟩
    · exact (Finset.le_inf'_iff Finset.univ_nonempty β).mpr fun j _ ↦ (h j).1
    · exact (Finset.sup'_le_iff Finset.univ_nonempty β).mpr fun j _ ↦ (h j).2
  · rintro ⟨hmin, hmax⟩ j
    exact ⟨hmin ▸ Finset.inf'_le β (Finset.mem_univ j),
      hmax ▸ Finset.le_sup' β (Finset.mem_univ j)⟩

/-- If $p.\mathrm{natDegree} \le n$ and $\beta_0 \le \beta_j \le \beta_n$ for all $j$, then $p$
is tightly bounded by its degree-$n$ Bernstein coefficients on $[a, b]$. -/
theorem isTightlyBoundedOn_of_endpoint_bounds {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {a b : ℝ}
    (h : ∀ j : Fin (n + 1),
      intervalBernsteinCoeff n p a b 0 ≤ intervalBernsteinCoeff n p a b j ∧
        intervalBernsteinCoeff n p a b j ≤ intervalBernsteinCoeff n p a b (Fin.last n)) :
    IsTightlyBoundedOn n p a b := by
  intro j
  rw [← intervalBernsteinCoeff_zero hp a b, ← intervalBernsteinCoeff_last hp a b]
  exact ⟨le_trans (min_le_left _ _) (h j).1, le_trans (h j).2 (le_max_right _ _)⟩

end IntervalTightness

section GeometricLemma

/-- Geometric series bound for $0 < h < 1$: $\sum_{k=0}^{m-1} h^{k+2} \le \frac{h^2}{1 - h}$. -/
private lemma sum_pow_add_two_le (m : ℕ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∑ k ∈ Finset.range m, h ^ (k + 2) ≤ h ^ 2 / (1 - h) := by
  have h1h : 0 < 1 - h := sub_pos.mpr hh1
  have hgeom : (1 - h) * ∑ k ∈ Finset.range m, h ^ (k + 2) = h ^ 2 - h ^ (m + 2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [le_div_iff₀' h1h, hgeom]
  have hp : 0 ≤ h ^ (m + 2) := pow_nonneg hh0.le _
  linarith

/-- Threshold version of Lemma 2: given $c_1 > 0$ and tail coefficients $c_2, \dots, c_{n_p}$,
there exists $h_0 \in (0, 1)$ such that $0 \le c_1 h + \sum_{k=2}^{n_p} c_k h^k$ holds for all
$h \in (0, h_0]$. -/
theorem exists_threshold_geometric_poly_nonneg {m : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (c : Fin m → ℝ) :
    ∃ h₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      0 ≤ c₁ * h + ∑ k : Fin m, c k * h ^ (k.1 + 2) := by
  cases m with
  | zero =>
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h hh ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact mul_nonneg hc₁.le hh.1.le
  | succ m' =>
    set cmin := Finset.univ.inf' Finset.univ_nonempty c
    by_cases hcmin : 0 ≤ cmin
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h hh ↦ ?_⟩
      have htail : 0 ≤ ∑ k : Fin (m' + 1), c k * h ^ (k.1 + 2) :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hcmin.trans (Finset.inf'_le c (Finset.mem_univ k)))
            (pow_nonneg hh.1.le _)
      exact add_nonneg (mul_nonneg hc₁.le hh.1.le) htail
    · push Not at hcmin
      have hden : 0 < c₁ - cmin := by linarith
      set h₀ : ℝ := c₁ / (2 * (c₁ - cmin))
      have hh₀_pos : 0 < h₀ := by positivity
      have hh₀_lt_one : h₀ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      refine ⟨h₀, ⟨hh₀_pos, hh₀_lt_one⟩, fun h hh ↦ ?_⟩
      have hh0 : 0 < h := hh.1
      have hh1 : h < 1 := hh.2.trans_lt hh₀_lt_one
      have h1h : 0 < 1 - h := sub_pos.mpr hh1
      have htail_ge : cmin * ∑ k : Fin (m' + 1), h ^ (k.1 + 2) ≤
          ∑ k : Fin (m' + 1), c k * h ^ (k.1 + 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ k)) (pow_nonneg hh0.le _)
      have hsum_le : ∑ k : Fin (m' + 1), h ^ (k.1 + 2) ≤ h ^ 2 / (1 - h) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ h ^ (k + 2))]
        exact sum_pow_add_two_le (m' + 1) hh0 hh1
      have hneg_mul : cmin * (h ^ 2 / (1 - h)) ≤ cmin * ∑ k : Fin (m' + 1), h ^ (k.1 + 2) :=
        mul_le_mul_of_nonpos_left hsum_le hcmin.le
      have hquad : 0 ≤ c₁ * h + cmin * (h ^ 2 / (1 - h)) := by
        have hle_h₀ : h ≤ c₁ / (c₁ - cmin) := by
          calc h ≤ h₀ := hh.2
            _ = c₁ / (2 * (c₁ - cmin)) := rfl
            _ ≤ c₁ / (c₁ - cmin) := by
                apply div_le_div_of_nonneg_left hc₁.le hden
                linarith
        rw [le_div_iff₀ hden] at hle_h₀
        have hlin : 0 ≤ c₁ * (1 - h) + cmin * h := by nlinarith
        have hrel : c₁ * h + cmin * (h ^ 2 / (1 - h)) =
            (h / (1 - h)) * (c₁ * (1 - h) + cmin * h) := by
          field_simp [h1h.ne']
        rw [hrel]
        exact mul_nonneg (div_nonneg hh0.le h1h.le) hlin
      linarith

/-- Lemma 2 (Eq. (14)): for any finite sequence
$\{c_k\}_{k=1}^{n_p}$ of real numbers with $c_1 > 0$, there exists a scalar $0 < h < 1$ such that
$0 \le c_1 h + \sum_{k=2}^{n_p} c_k h^k$. -/
theorem exists_scalar_geometric_poly_nonneg {m : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (c : Fin m → ℝ) :
    ∃ h ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ c₁ * h + ∑ k : Fin m, c k * h ^ (k.1 + 2) := by
  obtain ⟨h₀, hh₀, hprop⟩ := exists_threshold_geometric_poly_nonneg hc₁ c
  exact ⟨h₀, hh₀, hprop h₀ ⟨hh₀.1, le_rfl⟩⟩

end GeometricLemma

section MonotoneCounterexample

/-- Explicit cubic polynomial $p(t) = 1 - \frac{39}{10} t + \frac{171}{20} t^2 - \frac{133}{20} t^3$
with Bernstein coefficients $\beta = (1, -3/10, 5/4, -1)$, demonstrating that a strictly monotone
polynomial on $[0, 1]$ need not be tightly bounded by its Bernstein coefficients. -/
@[expose, nolint defsWithUnderscore]
noncomputable def monotoneCounterexamplePoly : ℝ[X] :=
  C 1 - C (39 / 10 : ℝ) * X + C (171 / 20 : ℝ) * X ^ 2 - C (133 / 20 : ℝ) * X ^ 3

lemma monotoneCounterexamplePoly_natDegree_le :
    monotoneCounterexamplePoly.natDegree ≤ 3 := by
  rw [monotoneCounterexamplePoly, sub_eq_add_neg, sub_eq_add_neg]
  compute_degree!

lemma monotoneCounterexamplePoly_eval (t : ℝ) :
    monotoneCounterexamplePoly.eval t =
      1 - (39 / 10 : ℝ) * t + (171 / 20 : ℝ) * t ^ 2 - (133 / 20 : ℝ) * t ^ 3 := by
  simp [monotoneCounterexamplePoly]

/-- `monotoneCounterexamplePoly` is strictly antitone on $\mathbb{R}$ (and hence on $[0, 1]$,
with $p(0) = 1$ and $p(1) = -1$). -/
theorem strictAntiOn_monotoneCounterexamplePoly :
    StrictAntiOn (fun t : ℝ ↦ monotoneCounterexamplePoly.eval t) (Set.Icc (0 : ℝ) 1) := by
  intro a _ b _ hab
  simp only [monotoneCounterexamplePoly_eval]
  have hdiff :
      (1 - (39 / 10 : ℝ) * a + (171 / 20 : ℝ) * a ^ 2 - (133 / 20 : ℝ) * a ^ 3) -
      (1 - (39 / 10 : ℝ) * b + (171 / 20 : ℝ) * b ^ 2 - (133 / 20 : ℝ) * b ^ 3) =
      (b - a) * ((39 / 10 : ℝ) - (171 / 20 : ℝ) * (a + b) +
        (133 / 20 : ℝ) * (a ^ 2 + a * b + b ^ 2)) := by
    ring
  have hquad : 0 < (39 / 10 : ℝ) - (171 / 20 : ℝ) * (a + b) +
      (133 / 20 : ℝ) * (a ^ 2 + a * b + b ^ 2) := by
    have hsq :
        (39 / 10 : ℝ) - (171 / 20 : ℝ) * (a + b) + (133 / 20 : ℝ) * (a ^ 2 + a * b + b ^ 2) =
        (133 / 20 : ℝ) * ((a + b / 2 - 9 / 14) ^ 2 + (3 / 4 : ℝ) * (b - 3 / 7) ^ 2) +
          (33 / 140 : ℝ) := by
      ring
    rw [hsq]
    positivity
  have hpos : 0 < (b - a) * ((39 / 10 : ℝ) - (171 / 20 : ℝ) * (a + b) +
      (133 / 20 : ℝ) * (a ^ 2 + a * b + b ^ 2)) :=
    mul_pos (sub_pos.mpr hab) hquad
  linarith [hdiff]

/-- The degree-3 Bernstein coefficients of `monotoneCounterexamplePoly` strictly exceed its
range $[-1, 1]$ on $[0, 1]$: $\beta_2 = 5/4 > 1 = p(0)$ (and $\beta_1 = -3/10$). -/
theorem not_isTightlyBoundedOn_monotoneCounterexamplePoly :
    ¬ IsTightlyBoundedOn 3 monotoneCounterexamplePoly 0 1 := by
  intro h
  have h2 := (h 2).2
  have h0 : monotoneCounterexamplePoly.eval 0 = 1 := by
    simp [monotoneCounterexamplePoly_eval]
  have h1 : monotoneCounterexamplePoly.eval 1 = -1 := by
    rw [monotoneCounterexamplePoly_eval]; norm_num
  have hβ2 : intervalBernsteinCoeff 3 monotoneCounterexamplePoly 0 1 2 = (5 / 4 : ℝ) := by
    have hcomp : monotoneCounterexamplePoly.comp (C 0 + C (1 - 0 : ℝ) * X) =
        monotoneCounterexamplePoly := by simp
    rw [intervalBernsteinCoeff_def, hcomp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [bernsteinCoeffMatrix_def, monotoneCounterexamplePoly, coeff_sub, coeff_add,
      coeff_C, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
  rw [hβ2, h0, h1] at h2
  norm_num at h2

end MonotoneCounterexample

end Papers.arxiv_2403_07707
