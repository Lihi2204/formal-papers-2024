module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rizky Reza Fauzi, Jerremy Joelnathan
   Stevanlim, "Bayesian Chain Ladder For Cumulative Run-Off Triangle Under Half-Normal
   Distribution Assumption", arXiv:2402.16917 (v1), https://arxiv.org/abs/2402.16917v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cumulative Run-Off Triangles and the Mack Chain Ladder Method

Formalizes the run-off triangle structure (development triangle and future triangle), the
incremental-to-cumulative claim relation, and the deterministic Mack Chain Ladder estimators
(development factors, ultimate claims, outstanding claims, and total IBNR reserve) from
Section 2.1 of Fauzi and Stevanlim (`arXiv:2402.16917v1`).

We index an `n × n` run-off triangle by 0-based `i j : Fin n`, where `i : Fin n` represents
accident year `i.1 + 1 ∈ {1, ..., n}` and `j : Fin n` represents development year
`j.1 ∈ {0, ..., n - 1}`:
- the development (observed) triangle is `i.1 + j.1 < n` (i.e. `j ≤ n - (i + 1)`);
- the future (forecast) triangle is `n ≤ i.1 + j.1` (i.e. `n - i ≤ j ≤ n - 1`).

## Main declarations

* `Papers.arxiv_2402_16917.inDevelopmentTriangle`,
  `Papers.arxiv_2402_16917.inFutureTriangle`: development and future triangle predicates.
* `Papers.arxiv_2402_16917.cumulativeFromIncremental`: cumulative claim $S_{i,j}$ from
  incremental claims $C_{i,k}$ (Equation (1)).
* `Papers.arxiv_2402_16917.mackDevFactor`,
  `Papers.arxiv_2402_16917.mackUltimateClaim`,
  `Papers.arxiv_2402_16917.mackOutstandingClaim`,
  `Papers.arxiv_2402_16917.mackIBNRReserve`: Mack Chain Ladder development factors, ultimate
  claims, outstanding claims, and IBNR reserve (Equations (2)–(5)).
* `Papers.arxiv_2402_16917.mackDevFactor_eq_of_proportional`,
  `Papers.arxiv_2402_16917.mackUltimateClaim_pos`,
  `Papers.arxiv_2402_16917.mackIBNRReserve_nonneg`: multiplicative exactness, positivity, and
  nonnegativity of Mack Chain Ladder reserves.

## Source correspondence

* `main.tex` (`arXiv:2402.16917v1`), Section 2.1, Equations
  (1)–(5) (`lines 81-126`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2402_16917

/-- Predicate indicating that cell `(i, j)` lies in the observed development triangle of an
`n × n` run-off triangle (`i.1 + j.1 < n`, corresponding to accident year `i.1 + 1` and
development year `j.1 ≤ n - (i.1 + 1)`). -/
@[expose] def inDevelopmentTriangle (n : ℕ) (i j : Fin n) : Prop :=
  i.1 + j.1 < n

/-- Predicate indicating that cell `(i, j)` lies in the unobserved future triangle of an
`n × n` run-off triangle (`n ≤ i.1 + j.1`). -/
@[expose] def inFutureTriangle (n : ℕ) (i j : Fin n) : Prop :=
  n ≤ i.1 + j.1

@[simp]
theorem inDevelopmentTriangle_iff (n : ℕ) (i j : Fin n) :
    inDevelopmentTriangle n i j ↔ i.1 + j.1 < n :=
  Iff.rfl

@[simp]
theorem inFutureTriangle_iff (n : ℕ) (i j : Fin n) :
    inFutureTriangle n i j ↔ n ≤ i.1 + j.1 :=
  Iff.rfl

/-- Every cell `(i, j)` in a run-off triangle lies either in the development triangle or in the
future triangle, and never in both. -/
theorem not_inDevelopmentTriangle_iff_inFutureTriangle (n : ℕ) (i j : Fin n) :
    ¬ inDevelopmentTriangle n i j ↔ inFutureTriangle n i j :=
  not_lt

/-- All entries in the initial development year `j = 0` belong to the development triangle. -/
theorem inDevelopmentTriangle_zero {n : ℕ} (i : Fin n) :
    inDevelopmentTriangle n i ⟨0, i.pos⟩ := by
  simp [inDevelopmentTriangle]

/-- Every cell in the future triangle has strictly positive accident index `0 < i.1` (i.e.
accident year `≥ 2` in 1-based indexing). -/
theorem pos_of_inFutureTriangle {n : ℕ} {i j : Fin n} (h : inFutureTriangle n i j) :
    0 < i.1 := by
  have hj : j.1 < n := j.isLt
  have hij : n ≤ i.1 + j.1 := h
  omega

/-- Cumulative claim $S_{i,j} = \sum_{k=0}^j C_{i,k}$ obtained by summing incremental claims
across development years `0` through `j` (Equation (1)). -/
@[expose] def cumulativeFromIncremental {n : ℕ} (C : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1), C i k

theorem cumulativeFromIncremental_def {n : ℕ} (C : Fin n → Fin n → ℝ) (i j : Fin n) :
    cumulativeFromIncremental C i j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1), C i k :=
  rfl

/-- At development year `0`, the cumulative claim equals the initial incremental claim
$S_{i,0} = C_{i,0}$. -/
@[simp]
theorem cumulativeFromIncremental_zero {n : ℕ} (C : Fin n → Fin n → ℝ) (i : Fin n) :
    cumulativeFromIncremental C i ⟨0, i.pos⟩ = C i ⟨0, i.pos⟩ := by
  rw [cumulativeFromIncremental_def]
  have hset : (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ 0)) = {⟨0, i.pos⟩} := by
    ext k
    simp [Fin.ext_iff]
  rw [hset, Finset.sum_singleton]

/-- One-step recursion $S_{i,j+1} = S_{i,j} + C_{i,j+1}$ relating cumulative and incremental
claims. -/
theorem cumulativeFromIncremental_succ {n : ℕ} (C : Fin n → Fin n → ℝ) (i : Fin n)
    {j : ℕ} (hj : j + 1 < n) :
    cumulativeFromIncremental C i ⟨j + 1, hj⟩ =
      cumulativeFromIncremental C i ⟨j, Nat.lt_of_succ_lt hj⟩ + C i ⟨j + 1, hj⟩ := by
  rw [cumulativeFromIncremental_def, cumulativeFromIncremental_def]
  have hsplit : Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j + 1) =
      insert ⟨j + 1, hj⟩ (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨j + 1, hj⟩ : Fin n) ∉
      Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

/-- Cumulative claims are monotone across development years whenever incremental claims are
nonnegative. -/
theorem cumulativeFromIncremental_mono {n : ℕ} {C : Fin n → Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (i : Fin n) {j₁ j₂ : Fin n} (hj : j₁.1 ≤ j₂.1) :
    cumulativeFromIncremental C i j₁ ≤ cumulativeFromIncremental C i j₂ := by
  rw [cumulativeFromIncremental_def, cumulativeFromIncremental_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hC i k)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  omega

/-- Observed diagonal cumulative claim $S_{i, n - 1 - i}$ (written $S_{i, n - i}$ in 1-based
indexing) for accident row `i : Fin n`. -/
@[expose] def diagonalClaim {n : ℕ} (S : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  S i ⟨n - 1 - i.1, by omega⟩

theorem diagonalClaim_def {n : ℕ} (S : Fin n → Fin n → ℝ) (i : Fin n) :
    diagonalClaim S i = S i ⟨n - 1 - i.1, by omega⟩ :=
  rfl

/-- The diagonal cell `(i, n - 1 - i)` always lies in the observed development triangle. -/
theorem inDevelopmentTriangle_diagonal {n : ℕ} (i : Fin n) :
    inDevelopmentTriangle n i ⟨n - 1 - i.1, by omega⟩ := by
  simp only [inDevelopmentTriangle_iff]
  omega

/-- The Mack Chain Ladder development factor $\hat{f}_j^{CL}$ for development year
`j ∈ {1, ..., n - 1}` (Equation (2)):
$$\hat{f}_j^{CL} = \frac{\sum_{i=0}^{n-1-j} S_{i,j}}{\sum_{i=0}^{n-1-j} S_{i,j-1}}.$$
Returns `0` for out-of-range indices `j = 0` or `n ≤ j`. -/
@[expose] def mackDevFactor {n : ℕ} (S : Fin n → Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j < n then
    (∑ i ∈ (Finset.range (n - j)).attach,
      S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j, hj.2⟩) /
    (∑ i ∈ (Finset.range (n - j)).attach,
      S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j - 1, by omega⟩)
  else 0

theorem mackDevFactor_of_mem {n : ℕ} (S : Fin n → Fin n → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j < n) :
    mackDevFactor S j =
      (∑ i ∈ (Finset.range (n - j)).attach,
        S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j, hjn⟩) /
      (∑ i ∈ (Finset.range (n - j)).attach,
        S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j - 1, by omega⟩) :=
  dite_eq_left ⟨hj1, hjn⟩

theorem mackDevFactor_of_not_mem {n : ℕ} (S : Fin n → Fin n → ℝ) {j : ℕ}
    (hj : ¬ (1 ≤ j ∧ j < n)) :
    mackDevFactor S j = 0 :=
  dite_eq_right hj

/-- Mack Chain Ladder ultimate claim forecast $\hat{S}_{i,n-1}^{CL}$ for accident row `i : Fin n`
(Equation (3)):
$$\hat{S}_{i,n-1}^{CL} = S_{i,n-1-i} \prod_{j=n-i}^{n-1} \hat{f}_j^{CL}.$$ -/
@[expose] def mackUltimateClaim {n : ℕ} (S : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  diagonalClaim S i * ∏ j ∈ Finset.Ico (n - i.1) n, mackDevFactor S j

theorem mackUltimateClaim_def {n : ℕ} (S : Fin n → Fin n → ℝ) (i : Fin n) :
    mackUltimateClaim S i =
      diagonalClaim S i * ∏ j ∈ Finset.Ico (n - i.1) n, mackDevFactor S j :=
  rfl

/-- For the first accident row `i = 0` (accident year `1`), the ultimate claim forecast equals
the already-observed diagonal claim $S_{0,n-1}$. -/
@[simp]
theorem mackUltimateClaim_zero {n : ℕ} (hn : 0 < n) (S : Fin n → Fin n → ℝ) :
    mackUltimateClaim S ⟨0, hn⟩ = S ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  simp [mackUltimateClaim_def, diagonalClaim_def]

/-- Mack Chain Ladder outstanding claim forecast
$\hat{R}_i^{CL} = \hat{S}_{i,n-1}^{CL} - S_{i,n-1-i}$ for accident row `i : Fin n`
(Equation (4)). -/
@[expose] def mackOutstandingClaim {n : ℕ} (S : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  mackUltimateClaim S i - diagonalClaim S i

theorem mackOutstandingClaim_def {n : ℕ} (S : Fin n → Fin n → ℝ) (i : Fin n) :
    mackOutstandingClaim S i = mackUltimateClaim S i - diagonalClaim S i :=
  rfl

/-- For the first accident row `i = 0`, the outstanding claim forecast is zero. -/
@[simp]
theorem mackOutstandingClaim_zero {n : ℕ} (hn : 0 < n) (S : Fin n → Fin n → ℝ) :
    mackOutstandingClaim S ⟨0, hn⟩ = 0 := by
  simp [mackOutstandingClaim_def, diagonalClaim_def]

/-- Total Mack Chain Ladder IBNR reserve $\hat{R}^{CL} = \sum_{i=1}^{n-1} \hat{R}_i^{CL}$
(summing over accident years `2, ..., n` in 1-based indexing; Equation (5)). -/
@[expose] def mackIBNRReserve {n : ℕ} (S : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), mackOutstandingClaim S i

theorem mackIBNRReserve_def {n : ℕ} (S : Fin n → Fin n → ℝ) :
    mackIBNRReserve S =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), mackOutstandingClaim S i :=
  rfl

/-- Summing over `0 < i.1` coincides with summing over all `i : Fin n` because the `i = 0`
outstanding claim vanishes. -/
theorem mackIBNRReserve_eq_sum_univ {n : ℕ} (S : Fin n → Fin n → ℝ) :
    mackIBNRReserve S = ∑ i : Fin n, mackOutstandingClaim S i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mackIBNRReserve_def]
  · rw [mackIBNRReserve_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ 0 < i.1)]
    have hzero : Finset.univ.filter (fun i : Fin n ↦ ¬ 0 < i.1) = {⟨0, hn⟩} := by
      ext i
      simp [Fin.ext_iff]
    rw [hzero, Finset.sum_singleton, mackOutstandingClaim_zero hn, add_zero]

/-- Multiplicative exactness: if $S_{i,j} = f_j S_{i,j-1}$ across the observed development
triangle and the column denominator is nonzero, then $\hat{f}_j^{CL} = f_j$. -/
theorem mackDevFactor_eq_of_proportional {n : ℕ} {S : Fin n → Fin n → ℝ} {f : ℕ → ℝ}
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hprop : ∀ i (hi : i < n - j),
      S ⟨i, by omega⟩ ⟨j, hjn⟩ = f j * S ⟨i, by omega⟩ ⟨j - 1, by omega⟩)
    (hdenom : ∑ i ∈ (Finset.range (n - j)).attach,
      S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j - 1, by omega⟩ ≠ 0) :
    mackDevFactor S j = f j := by
  rw [mackDevFactor_of_mem S hj1 hjn]
  have hnum :
      (∑ i ∈ (Finset.range (n - j)).attach,
        S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j, hjn⟩) =
      f j * (∑ i ∈ (Finset.range (n - j)).attach,
        S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j - 1, by omega⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hprop i.1 (Finset.mem_range.mp i.2)
  rw [hnum, mul_div_cancel_right₀ _ hdenom]

/-- Positivity of Mack development factors when observed development-triangle claims are strictly
positive. -/
theorem mackDevFactor_pos {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    0 < mackDevFactor S j := by
  rw [mackDevFactor_of_mem S hj1 hjn]
  have hne : ((Finset.range (n - j)).attach).Nonempty :=
    ⟨⟨0, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _⟩
  refine div_pos ?_ ?_
  · refine Finset.sum_pos (fun i _ ↦ hS _ _ ?_) hne
    have hi' := Finset.mem_range.mp i.2
    simp only [inDevelopmentTriangle_iff]
    omega
  · refine Finset.sum_pos (fun i _ ↦ hS _ _ ?_) hne
    have hi' := Finset.mem_range.mp i.2
    simp only [inDevelopmentTriangle_iff]
    omega

/-- Positivity of Mack ultimate claim forecasts when observed development-triangle claims are
strictly positive. -/
theorem mackUltimateClaim_pos {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j) (i : Fin n) :
    0 < mackUltimateClaim S i := by
  rw [mackUltimateClaim_def]
  refine mul_pos (hS i _ (inDevelopmentTriangle_diagonal i)) ?_
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj' := Finset.mem_Ico.mp hj
  exact mackDevFactor_pos hS (by omega) hj'.2

/-- Nonnegativity of the Mack Chain Ladder IBNR reserve when diagonal claims are nonnegative and
each development factor satisfies $\hat{f}_j^{CL} \ge 1$. -/
theorem mackIBNRReserve_nonneg {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hdiag : ∀ i : Fin n, 0 ≤ diagonalClaim S i)
    (hf : ∀ j, 1 ≤ j → j < n → 1 ≤ mackDevFactor S j) :
    0 ≤ mackIBNRReserve S := by
  rw [mackIBNRReserve_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hi_pos : 0 < i.1 := (Finset.mem_filter.mp hi).2
  rw [mackOutstandingClaim_def, mackUltimateClaim_def, sub_nonneg]
  have hprod : 1 ≤ ∏ j ∈ Finset.Ico (n - i.1) n, mackDevFactor S j := by
    have hmem : ∀ j ∈ Finset.Ico (n - i.1) n, 1 ≤ mackDevFactor S j := by
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact hf j (by omega) hj'.2
    generalize Finset.Ico (n - i.1) n = s at hmem ⊢
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : 1 ≤ mackDevFactor S a := hmem a (Finset.mem_insert_self a s)
      have hs1 : 1 ≤ ∏ j ∈ s, mackDevFactor S j :=
        ih fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj)
      nlinarith
  calc diagonalClaim S i = diagonalClaim S i * 1 := (mul_one _).symm
    _ ≤ diagonalClaim S i * ∏ j ∈ Finset.Ico (n - i.1) n, mackDevFactor S j :=
      mul_le_mul_of_nonneg_left hprod (hdiag i)

end Papers.arxiv_2402_16917
