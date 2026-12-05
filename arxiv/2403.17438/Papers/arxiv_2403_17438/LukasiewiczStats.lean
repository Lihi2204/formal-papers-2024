module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Selig, Haoyue Zhu, "Parking functions and {\L}ukasiewicz paths", arXiv:2403.17438,
   https://arxiv.org/abs/2403.17438, DOI: https://doi.org/10.47443/dml.2024.070. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.Combinatorics.Enumerative.TreeLukasiewicz.Bijection

/-!
# Łukasiewicz Path Geometry, Height and Area Statistics, and Plane-Tree Encoding

This module formalizes Section 1.2 of Selig and Zhu (`arXiv:2403.17438`): the $(k + 1, k)$-step
lattice-path vertex representation from $(0, 0)$ to $(n, 0)$, the maximum height statistic, the
trapezium step area and total path area statistics, the recall of the depth-first search bijection
between rooted plane trees and Łukasiewicz paths with Catalan enumeration $\mathrm{Cat}_n$, and
the concrete benchmark paths from Figures 3 and 4.

## Main declarations

* **Lattice-path vertex representation**:
  `Papers.arxiv_2403_17438.lukPathVertex`, `Papers.arxiv_2403_17438.lukPathVertex_def`,
  `Papers.arxiv_2403_17438.lukPathVertex_zero`, `Papers.arxiv_2403_17438.lukPathVertex_self`,
  `Papers.arxiv_2403_17438.lukPathVertex_of_le`,
  `Papers.arxiv_2403_17438.lukPathVertex_step_diff`.
* **Maximum height statistic**:
  `Papers.arxiv_2403_17438.lukHeight`, `Papers.arxiv_2403_17438.lukHeight_def`,
  `Papers.arxiv_2403_17438.lukHeight_le_iff`, `Papers.arxiv_2403_17438.lukHeight_empty`,
  `Papers.arxiv_2403_17438.lukHeight_horizOne`, `Papers.arxiv_2403_17438.lukHeight_cast`,
  `Papers.arxiv_2403_17438.prefixHeight_le_lukHeight`,
  `Papers.arxiv_2403_17438.lukHeight_le_length`,
  `Papers.arxiv_2403_17438.exists_prefixHeight_eq_lukHeight`,
  `Papers.arxiv_2403_17438.lukHeight_eq_zero_iff`,
  `Papers.arxiv_2403_17438.exists_step_nonneg_and_prefixHeight_succ_eq_lukHeight`.
* **Trapezium step area and total path area**:
  `Papers.arxiv_2403_17438.lukStepArea`, `Papers.arxiv_2403_17438.lukStepArea_def`,
  `Papers.arxiv_2403_17438.two_mul_intCast_lukStepArea`,
  `Papers.arxiv_2403_17438.ratCast_lukStepArea`,
  `Papers.arxiv_2403_17438.ratCast_lukStepArea_eq_mul_two_add`,
  `Papers.arxiv_2403_17438.lukStepArea_neg_one`, `Papers.arxiv_2403_17438.lukStepArea_zero`,
  `Papers.arxiv_2403_17438.lukStepArea_of_nonneg`,
  `Papers.arxiv_2403_17438.sum_range_add_eq_lukStepArea`, `Papers.arxiv_2403_17438.lukArea`,
  `Papers.arxiv_2403_17438.lukArea_def`, `Papers.arxiv_2403_17438.lukArea_empty`,
  `Papers.arxiv_2403_17438.lukArea_horizOne`, `Papers.arxiv_2403_17438.lukArea_cast`,
  `Papers.arxiv_2403_17438.lukArea_eq_zero_iff`.
* **Plane-tree DFS bijection and Catalan enumeration**:
  `Papers.arxiv_2403_17438.card_lukasiewiczPath_eq_catalan`,
  `Papers.arxiv_2403_17438.orderedTreeEquivLukasiewicz`.
* **Worked examples from Figures 3 and 4**:
  `Papers.arxiv_2403_17438.fig3Example`, `Papers.arxiv_2403_17438.fig3Example_steps`,
  `Papers.arxiv_2403_17438.lukHeight_fig3Example`,
  `Papers.arxiv_2403_17438.lukArea_fig3Example`,
  `Papers.arxiv_2403_17438.fig4TreeLukExample`,
  `Papers.arxiv_2403_17438.fig4TreeLukExample_steps`,
  `Papers.arxiv_2403_17438.lukHeight_fig4TreeLukExample`,
  `Papers.arxiv_2403_17438.lukArea_fig4TreeLukExample`.

## Source correspondence

* , , ,
  , , :
  `lukPathVertex`, `lukPathVertex_step_diff`, `lukHeight`, `lukStepArea`, `lukArea`,
  `card_lukasiewiczPath_eq_catalan`, `orderedTreeEquivLukasiewicz`, `fig3Example`,
  `lukHeight_fig3Example`, `lukArea_fig3Example`, `fig4TreeLukExample`,
  `lukHeight_fig4TreeLukExample`, `lukArea_fig4TreeLukExample`.
*  (height attainment step):
  `exists_step_nonneg_and_prefixHeight_succ_eq_lukHeight`, `sum_range_add_eq_lukStepArea`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_17438

open Finset

/-! ### 1. `(k + 1, k)` Lattice-Path Vertex Representation -/

/-- The `j`-th lattice vertex `(min j n + ℓ.prefixHeight j, ℓ.prefixHeight j)` of a Łukasiewicz
path `ℓ` under the step representation `s^k = (k + 1, k)`, starting at `(0, 0)` and stabilizing at
`(n, 0)` for `j ≥ n`. -/
def lukPathVertex {n : ℕ} (ℓ : LukasiewiczPath n) (j : ℕ) : ℕ × ℕ :=
  (min j n + ℓ.prefixHeight j, ℓ.prefixHeight j)

/-- Unfolding formula for `lukPathVertex`. -/
theorem lukPathVertex_def {n : ℕ} (ℓ : LukasiewiczPath n) (j : ℕ) :
    lukPathVertex ℓ j = (min j n + ℓ.prefixHeight j, ℓ.prefixHeight j) := by
  rfl

@[simp, grind =]
theorem lukPathVertex_zero {n : ℕ} (ℓ : LukasiewiczPath n) : lukPathVertex ℓ 0 = (0, 0) := by
  simp [lukPathVertex_def]

@[simp, grind =]
theorem lukPathVertex_self {n : ℕ} (ℓ : LukasiewiczPath n) : lukPathVertex ℓ n = (n, 0) := by
  simp [lukPathVertex_def]

/-- For `j ≤ n`, the `j`-th vertex of `ℓ` in the `(k + 1, k)` lattice-path representation is
`(j + ℓ.prefixHeight j, ℓ.prefixHeight j)`. -/
theorem lukPathVertex_of_le {n : ℕ} (ℓ : LukasiewiczPath n) {j : ℕ} (hj : j ≤ n) :
    lukPathVertex ℓ j = (j + ℓ.prefixHeight j, ℓ.prefixHeight j) := by
  rw [lukPathVertex_def, Nat.min_eq_left hj]

/-- Consecutive vertices of `ℓ` differ by the step vector `(ℓ.steps i + 1, ℓ.steps i)`. -/
theorem lukPathVertex_step_diff {n : ℕ} (ℓ : LukasiewiczPath n) (i : Fin n) :
    (((lukPathVertex ℓ (i.1 + 1)).1 : ℤ) - (lukPathVertex ℓ i.1).1,
      ((lukPathVertex ℓ (i.1 + 1)).2 : ℤ) - (lukPathVertex ℓ i.1).2) =
      (ℓ.steps i + 1, ℓ.steps i) := by
  have h1 := lukPathVertex_of_le ℓ (Nat.succ_le_of_lt i.isLt)
  have h2 := lukPathVertex_of_le ℓ i.isLt.le
  have hs := ℓ.intCast_prefixHeight_succ i.isLt
  change (ℓ.prefixHeight (i.1 + 1) : ℤ) = (ℓ.prefixHeight i.1 : ℤ) + ℓ.steps i at hs
  rw [h1, h2]
  refine Prod.ext ?_ ?_ <;> dsimp <;> omega

/-! ### 2. Maximum Height Statistic -/

/-- The **height** of a Łukasiewicz path `ℓ`, defined as the maximum prefix height reached over
all vertices `0 ≤ k ≤ n`. -/
def lukHeight {n : ℕ} (ℓ : LukasiewiczPath n) : ℕ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ ℓ.prefixHeight

/-- Unfolding formula for `lukHeight`. -/
theorem lukHeight_def {n : ℕ} (ℓ : LukasiewiczPath n) :
    lukHeight ℓ =
      (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ ℓ.prefixHeight := by
  rfl

/-- Upper-bound characterization of `lukHeight`. -/
theorem lukHeight_le_iff {n : ℕ} (ℓ : LukasiewiczPath n) (m : ℕ) :
    lukHeight ℓ ≤ m ↔ ∀ k ≤ n, ℓ.prefixHeight k ≤ m := by
  refine (Finset.sup'_le_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ ℓ.prefixHeight).trans ?_
  simp

@[simp, grind =]
theorem lukHeight_empty : lukHeight LukasiewiczPath.empty = 0 := by
  simp [lukHeight_def]

@[simp, grind =]
theorem lukHeight_horizOne : lukHeight LukasiewiczPath.horizOne = 0 := by
  refine Nat.eq_zero_of_le_zero ((lukHeight_le_iff LukasiewiczPath.horizOne 0).mpr fun k hk ↦ ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · obtain rfl : k = 1 := by omega
    simp

@[simp, grind =]
theorem lukHeight_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (ℓ : LukasiewiczPath n₁) :
    lukHeight (ℓ.cast h) = lukHeight ℓ := by
  subst h
  rw [LukasiewiczPath.cast_rfl]

/-- Every prefix height of `ℓ` (for arbitrary `k : ℕ`) is bounded above by `lukHeight ℓ`. -/
theorem prefixHeight_le_lukHeight {n : ℕ} (ℓ : LukasiewiczPath n) (k : ℕ) :
    ℓ.prefixHeight k ≤ lukHeight ℓ := by
  by_cases hk : k ≤ n
  · rw [lukHeight_def]
    exact Finset.le_sup' ℓ.prefixHeight (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [ℓ.prefixHeight_eq_zero_of_le (by omega)]
    exact Nat.zero_le _

/-- The height of a Łukasiewicz path of length `n` never exceeds `n`. -/
theorem lukHeight_le_length {n : ℕ} (ℓ : LukasiewiczPath n) : lukHeight ℓ ≤ n :=
  (lukHeight_le_iff ℓ n).mpr fun k _ ↦ ℓ.prefixHeight_le_length k

/-- There exists a vertex index `k ≤ n` at which `ℓ.prefixHeight k` attains `lukHeight ℓ`. -/
theorem exists_prefixHeight_eq_lukHeight {n : ℕ} (ℓ : LukasiewiczPath n) :
    ∃ k ≤ n, ℓ.prefixHeight k = lukHeight ℓ := by
  obtain ⟨k, hk, heq⟩ :=
    Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ ℓ.prefixHeight
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), heq.symm⟩

/-- A Łukasiewicz path has height `0` if and only if every step is `0`. -/
theorem lukHeight_eq_zero_iff {n : ℕ} (ℓ : LukasiewiczPath n) :
    lukHeight ℓ = 0 ↔ ∀ i : Fin n, ℓ.steps i = 0 := by
  constructor
  · intro h0 i
    have hi1 : ℓ.prefixHeight i.1 = 0 := by
      have := prefixHeight_le_lukHeight ℓ i.1; omega
    have hi2 : ℓ.prefixHeight (i.1 + 1) = 0 := by
      have := prefixHeight_le_lukHeight ℓ (i.1 + 1); omega
    have hs := ℓ.intCast_prefixHeight_succ i.isLt
    change (ℓ.prefixHeight (i.1 + 1) : ℤ) = (ℓ.prefixHeight i.1 : ℤ) + ℓ.steps i at hs
    omega
  · intro hs
    refine Nat.eq_zero_of_le_zero ((lukHeight_le_iff ℓ 0).mpr fun k hk ↦ ?_)
    suffices ℓ.prefixHeight k = 0 by omega
    induction k with
    | zero => exact ℓ.prefixHeight_zero
    | succ m ih =>
      have hlt : m < n := by omega
      have hsucc := ℓ.intCast_prefixHeight_succ hlt
      rw [ih (by omega), hs ⟨m, hlt⟩] at hsucc
      omega

/-- Every nonempty Łukasiewicz path attains its maximum height immediately after some nonnegative
step `0 ≤ ℓ.steps j`. -/
theorem exists_step_nonneg_and_prefixHeight_succ_eq_lukHeight {n : ℕ} (hn : 0 < n)
    (ℓ : LukasiewiczPath n) :
    ∃ j : Fin n, 0 ≤ ℓ.steps j ∧ ℓ.prefixHeight (j.1 + 1) = lukHeight ℓ := by
  rcases Nat.eq_zero_or_pos (lukHeight ℓ) with hh0 | hhpos
  · have hs0 := (lukHeight_eq_zero_iff ℓ).mp hh0 ⟨0, hn⟩
    refine ⟨⟨0, hn⟩, by omega, ?_⟩
    have hsucc := ℓ.intCast_prefixHeight_succ hn
    simp only [ℓ.prefixHeight_zero, Nat.cast_zero, zero_add, hs0] at hsucc
    dsimp
    omega
  · obtain ⟨k₁, hk₁, hk₁_eq⟩ := exists_prefixHeight_eq_lukHeight ℓ
    let S := (Finset.range (n + 1)).filter fun k ↦ ℓ.prefixHeight k = lukHeight ℓ
    have hS : S.Nonempty :=
      ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁), hk₁_eq⟩⟩
    let k₀ := S.min' hS
    have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hk₀_le : k₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem.1)
    have hk₀_eq : ℓ.prefixHeight k₀ = lukHeight ℓ := hk₀_mem.2
    have hk₀_pos : 0 < k₀ := by
      by_contra hle
      have hk₀_zero : k₀ = 0 := by omega
      rw [hk₀_zero, ℓ.prefixHeight_zero] at hk₀_eq
      omega
    let j : Fin n := ⟨k₀ - 1, by omega⟩
    have hj_succ : j.1 + 1 = k₀ := by dsimp [j]; omega
    have hj_lt_height : ℓ.prefixHeight j.1 < lukHeight ℓ := by
      have hle := prefixHeight_le_lukHeight ℓ j.1
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hmin := Finset.min'_le S j.1
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [j]; omega), heq⟩)
      dsimp [j] at hmin
      omega
    have hsucc := ℓ.intCast_prefixHeight_succ j.isLt
    change (ℓ.prefixHeight (j.1 + 1) : ℤ) = (ℓ.prefixHeight j.1 : ℤ) + ℓ.steps j at hsucc
    rw [hj_succ, hk₀_eq] at hsucc
    exact ⟨j, by omega, by rw [hj_succ, hk₀_eq]⟩

/-! ### 3. Trapezium Step Area and Total Path Area -/

/-- The area `(k + 1)(2h + k) / 2` of the trapezium under a Łukasiewicz step `s^k = (k + 1, k)`
starting from height `h` above the horizontal axis. -/
def lukStepArea (k : ℤ) (h : ℕ) : ℕ :=
  ((k + 1) * (2 * (h : ℤ) + k)).toNat / 2

/-- Unfolding formula for `lukStepArea`. -/
theorem lukStepArea_def (k : ℤ) (h : ℕ) :
    lukStepArea k h = ((k + 1) * (2 * (h : ℤ) + k)).toNat / 2 := by
  rfl

/-- Division-free integer identity for `lukStepArea`: for every valid step size `k ≥ -1` and
starting height `h`, `2 * lukStepArea k h = (k + 1) * (2h + k)`. -/
theorem two_mul_intCast_lukStepArea {k : ℤ} (hk : -1 ≤ k) (h : ℕ) :
    2 * (lukStepArea k h : ℤ) = (k + 1) * (2 * (h : ℤ) + k) := by
  rcases eq_or_lt_of_le hk with rfl | hk0
  · simp [lukStepArea_def]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    have hnat : ((m : ℤ) + 1) * (2 * (h : ℤ) + (m : ℤ)) = ↑((m + 1) * (2 * h + m)) := by
      push_cast; ring
    rw [lukStepArea_def, hnat, Int.toNat_natCast]
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show (q + q + 1) * (2 * h + (q + q)) = 2 * ((2 * q + 1) * (h + q)) by ring,
        Nat.mul_div_right _ (by decide)]
      push_cast; ring
    · rw [show (2 * q + 1 + 1) * (2 * h + (2 * q + 1)) =
          2 * ((q + 1) * (2 * h + 2 * q + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
      push_cast; ring

/-- Rational trapezium formula `((k + 1) * (h + (h + k))) / 2` for `lukStepArea` when `k ≥ -1`. -/
theorem ratCast_lukStepArea {k : ℤ} (hk : -1 ≤ k) (h : ℕ) :
    (lukStepArea k h : ℚ) = ((k : ℚ) + 1) * ((h : ℚ) + ((h : ℚ) + (k : ℚ))) / 2 := by
  have h2 := congrArg (Int.cast (R := ℚ)) (two_mul_intCast_lukStepArea hk h)
  push_cast at h2
  linarith

/-- Expanded rational trapezium formula `((k + 1) * (2h + k)) / 2` for `lukStepArea` when
`k ≥ -1`. -/
theorem ratCast_lukStepArea_eq_mul_two_add {k : ℤ} (hk : -1 ≤ k) (h : ℕ) :
    (lukStepArea k h : ℚ) = ((k : ℚ) + 1) * (2 * (h : ℚ) + (k : ℚ)) / 2 := by
  have h2 := congrArg (Int.cast (R := ℚ)) (two_mul_intCast_lukStepArea hk h)
  push_cast at h2
  linarith

@[simp, grind =]
theorem lukStepArea_neg_one (h : ℕ) : lukStepArea (-1) h = 0 := by
  simp [lukStepArea_def]

@[simp, grind =]
theorem lukStepArea_zero (h : ℕ) : lukStepArea 0 h = h := by
  have h2 := two_mul_intCast_lukStepArea (k := 0) (by omega) h
  omega

/-- Decomposition of `lukStepArea k h` for a nonnegative step `k ≥ 0` into a rectangle of width
`k + 1` and height `h` plus the triangular number `k(k + 1) / 2`. -/
theorem lukStepArea_of_nonneg {k : ℤ} (hk : 0 ≤ k) (h : ℕ) :
    lukStepArea k h = (k.toNat + 1) * h + k.toNat * (k.toNat + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
  rw [Int.toNat_natCast]
  have htri : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show (q + q) * (q + q + 1) = 2 * (q * (2 * q + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    · rw [show (2 * q + 1) * (2 * q + 1 + 1) = 2 * ((2 * q + 1) * (q + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
  have h2 := two_mul_intCast_lukStepArea (k := (m : ℤ)) (by omega) h
  suffices 2 * (lukStepArea (m : ℤ) h : ℤ) =
      2 * (((m + 1) * h + m * (m + 1) / 2 : ℕ) : ℤ) by omega
  rw [h2]
  have htriZ : 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast htri
  push_cast
  linarith

/-- Summing `h + r` over `r ∈ {0, ..., m}` equals the trapezium step area `lukStepArea m h`. -/
theorem sum_range_add_eq_lukStepArea (m h : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (h + r)) = lukStepArea (m : ℤ) h := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := two_mul_intCast_lukStepArea (k := (d : ℤ)) (by omega) h
    have h2 := two_mul_intCast_lukStepArea (k := ((d + 1 : ℕ) : ℤ)) (by omega) h
    suffices 2 * ((lukStepArea (d : ℤ) h + (h + (d + 1)) : ℕ) : ℤ) =
        2 * (lukStepArea ((d + 1 : ℕ) : ℤ) h : ℤ) by omega
    push_cast at h2 ⊢
    linarith

/-- The total **area** between a Łukasiewicz path `ℓ` (in its `(k + 1, k)` lattice-path
representation) and the horizontal axis. -/
def lukArea {n : ℕ} (ℓ : LukasiewiczPath n) : ℕ :=
  ∑ i : Fin n, lukStepArea (ℓ.steps i) (ℓ.prefixHeight i.1)

/-- Unfolding formula for `lukArea`. -/
theorem lukArea_def {n : ℕ} (ℓ : LukasiewiczPath n) :
    lukArea ℓ = ∑ i : Fin n, lukStepArea (ℓ.steps i) (ℓ.prefixHeight i.1) := by
  rfl

@[simp, grind =]
theorem lukArea_empty : lukArea LukasiewiczPath.empty = 0 := by
  simp [lukArea_def]

@[simp, grind =]
theorem lukArea_horizOne : lukArea LukasiewiczPath.horizOne = 0 := by
  simp [lukArea_def]

@[simp, grind =]
theorem lukArea_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (ℓ : LukasiewiczPath n₁) :
    lukArea (ℓ.cast h) = lukArea ℓ := by
  subst h
  rw [LukasiewiczPath.cast_rfl]

/-- A Łukasiewicz path has area `0` if and only if every step is `0`. -/
theorem lukArea_eq_zero_iff {n : ℕ} (ℓ : LukasiewiczPath n) :
    lukArea ℓ = 0 ↔ ∀ i : Fin n, ℓ.steps i = 0 := by
  constructor
  · intro h0
    rw [lukArea_def, Finset.sum_eq_zero_iff] at h0
    have hle : ∀ i : Fin n, ℓ.steps i ≤ 0 := fun i ↦ by
      have hi := h0 i (Finset.mem_univ i)
      have h2 := two_mul_intCast_lukStepArea (ℓ.step_ge i) (ℓ.prefixHeight i.1)
      rw [hi] at h2
      by_contra hgt
      have hpos1 : 2 ≤ ℓ.steps i + 1 := by omega
      have hpos2 : 1 ≤ 2 * (ℓ.prefixHeight i.1 : ℤ) + ℓ.steps i := by omega
      have hmul : 2 ≤ (ℓ.steps i + 1) * (2 * (ℓ.prefixHeight i.1 : ℤ) + ℓ.steps i) := by
        nlinarith
      omega
    have hneg_sum : ∑ i : Fin n, (-ℓ.steps i) = 0 := by
      rw [Finset.sum_neg_distrib, ℓ.final_zero, neg_zero]
    have hneg_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      have := hle i; omega).mp hneg_sum
    intro i
    have := hneg_zero i (Finset.mem_univ i)
    omega
  · intro hs
    have hh : lukHeight ℓ = 0 := (lukHeight_eq_zero_iff ℓ).mpr hs
    rw [lukArea_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ℓ.prefixHeight i.1 = 0 := by
      have := prefixHeight_le_lukHeight ℓ i.1; omega
    rw [hs i, hi, lukStepArea_zero]

/-! ### 4. Plane-Tree DFS Encoding and Catalan Enumeration -/

/-- The number of Łukasiewicz paths of length `n` equals the `n`-th Catalan number
`catalan n`. -/
theorem card_lukasiewiczPath_eq_catalan (n : ℕ) :
    Fintype.card (LukasiewiczPath n) = catalan n :=
  card_lukasiewiczPath n

/-- Depth-first search encoding of rooted ordered plane trees on `n + 1` nodes by Łukasiewicz
paths of length `n`. -/
def orderedTreeEquivLukasiewicz (n : ℕ) :
    { V : Finset (List ℕ) // ProbabilityTheory.IsRootedOrderedTree V ∧ V.card = n + 1 } ≃
      LukasiewiczPath n :=
  Combinatorics.orderedTreeEquivLukasiewiczPath n

/-! ### 5. Worked Examples from Figures 3 and 4 -/

/-- Benchmark Łukasiewicz path of length `12` from Figure 3 with step word
`(2, -1, 0, 1, -1, -1, 0, 3, -1, -1, -1, 0)`. -/
@[expose] def fig3Example : LukasiewiczPath 12 where
  steps := ![2, -1, 0, 1, -1, -1, 0, 3, -1, -1, -1, 0]
  step_ge := by decide
  prefix_nonneg k hk := by
    revert hk
    revert k
    decide
  final_zero := by decide

@[simp]
theorem fig3Example_steps :
    fig3Example.steps = ![2, -1, 0, 1, -1, -1, 0, 3, -1, -1, -1, 0] := rfl

/-- The benchmark Łukasiewicz path `fig3Example` has height `3`. -/
@[simp]
theorem lukHeight_fig3Example : lukHeight fig3Example = 3 := by decide

/-- The benchmark Łukasiewicz path `fig3Example` has total area `13`. -/
@[simp]
theorem lukArea_fig3Example : lukArea fig3Example = 13 := by decide

/-- Benchmark Łukasiewicz path of length `6` from Figure 4 with step word
`(2, -1, 0, -1, 1, -1)`, encoding a `7`-node rooted plane tree under depth-first search. -/
@[expose] def fig4TreeLukExample : LukasiewiczPath 6 where
  steps := ![2, -1, 0, -1, 1, -1]
  step_ge := by decide
  prefix_nonneg k hk := by
    revert hk
    revert k
    decide
  final_zero := by decide

@[simp]
theorem fig4TreeLukExample_steps :
    fig4TreeLukExample.steps = ![2, -1, 0, -1, 1, -1] := rfl

/-- The benchmark Łukasiewicz path `fig4TreeLukExample` has height `2`. -/
@[simp]
theorem lukHeight_fig4TreeLukExample : lukHeight fig4TreeLukExample = 2 := by decide

/-- The benchmark Łukasiewicz path `fig4TreeLukExample` has total area `5`. -/
@[simp]
theorem lukArea_fig4TreeLukExample : lukArea fig4TreeLukExample = 5 := by decide

end Papers.arxiv_2403_17438
