module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10502.StrategyProfiles

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Player Optimal Misère Search on Path Graphs

Formalizes Section 2 and Theorem 1.1 of Ben Andrews, *Strategies in a misère two-player tree
search game* (`arXiv:2411.10502`), determining the exact first-player optimal winning
probabilities on `pathGraph n` for all `n ≥ 1` and characterizing all optimal moves modulo `4`.

## Main declarations

- `optimalWinProb_pathGraph_even`, `optimalWinProb_pathGraph_four_mul`,
  `optimalWinProb_pathGraph_four_mul_add_one`, `optimalWinProb_pathGraph_four_mul_add_two`,
  `optimalWinProb_pathGraph_four_mul_add_three`: exact winning probabilities in `MS(P_n)` for all
  residue classes of `n` modulo `4`.
- `optimalWinProb_pathGraph_one`, `optimalWinProb_pathGraph_two`,
  `optimalWinProb_pathGraph_three`, `optimalWinProb_pathGraph_four`: base cases `n = 1, 2, 3, 4`.
- `isOptimalTwoPlayerMove_pathGraph_four_mul`, `isOptimalTwoPlayerMove_pathGraph_four_mul_iff_mod`,
  `isOptimalTwoPlayerMove_pathGraph_four_mul_add_one`,
  `isOptimalTwoPlayerMove_pathGraph_four_mul_add_two`,
  `isOptimalTwoPlayerMove_pathGraph_four_mul_add_two_iff_mod`,
  `isOptimalTwoPlayerMove_pathGraph_four_mul_add_three`,
  `isOptimalTwoPlayerMove_pathGraph_four_mul_add_three_iff_mod`: complete characterization of
  optimal moves in all four residue classes modulo `4`.
- `twoPlayerStrategyWinProbFirst_pathGraph_eq_iff`,
  `twoPlayerStrategyWinProbFirst_pathGraph_eq_of_isOptimal`: Bellman characterization and
  saddle-point optimality for strategy profiles on `pathGraph n`.
- `optimalMoveProb_pathGraph_seven_three`: concrete check on `pathGraph 7` for the suboptimal
  `(4k_1 + 3, 4k_2 + 3)` split.

## Source correspondence

Formalizes Theorem 1.1 and
Section 2 of `arXiv:2411.10502`.

## Formalization Notes

In Section 2 (`main.tex`, line 212), in the suboptimal `(4k_1 + 3, 4k_2 + 3)` split of
`n = 4k + 3` (`k_1 + k_2 = k - 1`), `(2(k_1 + k_2) + 2) / (4k + 3)` is simplified to
`(2k - 2) / (4k + 3)` rather than `2k / (4k + 3)` (refuted at `k = 1`, `n = 7` by
`optimalMoveProb_pathGraph_seven_three`); this does not affect the comparison with the optimal
value `(2k + 2) / (4k + 3)`.
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open SimpleGraph

/-! ### 1. Integer numerator formula and modulo-4 arithmetic -/

private def pathOppWinNum (m : ℕ) : ℕ :=
  if m % 4 = 0 then 2 * (m / 4) else 2 * (m / 4) + 1

private lemma pathOppWinNum_le (m : ℕ) : pathOppWinNum m ≤ m := by
  dsimp [pathOppWinNum]
  split_ifs <;> omega

private lemma pathOppWinNum_add_le {n l r : ℕ} (hn : 1 ≤ n) (hlr : l + r = n - 1) :
    pathOppWinNum l + pathOppWinNum r ≤ n - pathOppWinNum n := by
  dsimp [pathOppWinNum]
  split_ifs <;> omega

private lemma exists_pathOppWinNum_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ l r : ℕ, l + r = n - 1 ∧ pathOppWinNum l + pathOppWinNum r = n - pathOppWinNum n := by
  by_cases hmod : n % 4 = 1 ∨ n % 4 = 2
  · refine ⟨0, n - 1, by omega, ?_⟩
    dsimp [pathOppWinNum]
    split_ifs <;> omega
  · refine ⟨1, n - 2, by omega, ?_⟩
    dsimp [pathOppWinNum]
    split_ifs <;> omega

private lemma pathOppWinNum_eq_iff_four_mul {k l r : ℕ} (hk : 1 ≤ k) (hlr : l + r = 4 * k - 1) :
    pathOppWinNum l + pathOppWinNum r = 4 * k - pathOppWinNum (4 * k) ↔
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k - 1 ∧
        ((l = 4 * k₁ + 1 ∧ r = 4 * k₂ + 2) ∨ (l = 4 * k₁ + 2 ∧ r = 4 * k₂ + 1)) := by
  constructor
  · intro h
    refine ⟨l / 4, r / 4, ?_, ?_⟩
    · dsimp [pathOppWinNum] at h
      split_ifs at h <;> omega
    · dsimp [pathOppWinNum] at h
      split_ifs at h <;> omega
  · rintro ⟨k₁, k₂, hsum, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    · dsimp [pathOppWinNum]
      split_ifs <;> omega

private lemma pathOppWinNum_eq_four_mul_add_one {k l r : ℕ} (hlr : l + r = 4 * k) :
    pathOppWinNum l + pathOppWinNum r = 4 * k + 1 - pathOppWinNum (4 * k + 1) := by
  dsimp [pathOppWinNum]
  split_ifs <;> omega

private lemma pathOppWinNum_eq_iff_four_mul_add_two {k l r : ℕ} (hlr : l + r = 4 * k + 1) :
    pathOppWinNum l + pathOppWinNum r = 4 * k + 2 - pathOppWinNum (4 * k + 2) ↔
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧
        ((l = 4 * k₁ + 1 ∧ r = 4 * k₂) ∨ (l = 4 * k₁ ∧ r = 4 * k₂ + 1)) := by
  constructor
  · intro h
    refine ⟨l / 4, r / 4, ?_, ?_⟩
    · dsimp [pathOppWinNum] at h
      split_ifs at h <;> omega
    · dsimp [pathOppWinNum] at h
      split_ifs at h <;> omega
  · rintro ⟨k₁, k₂, hsum, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    · dsimp [pathOppWinNum]
      split_ifs <;> omega

private lemma pathOppWinNum_eq_iff_four_mul_add_three {k l r : ℕ} (hlr : l + r = 4 * k + 2) :
    pathOppWinNum l + pathOppWinNum r = 4 * k + 3 - pathOppWinNum (4 * k + 3) ↔
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧ l = 4 * k₁ + 1 ∧ r = 4 * k₂ + 1 := by
  constructor
  · intro h
    refine ⟨l / 4, r / 4, ?_, ?_, ?_⟩
    · dsimp [pathOppWinNum] at h
      split_ifs at h <;> omega
    · dsimp [pathOppWinNum] at h
      split_ifs at h <;> omega
    · dsimp [pathOppWinNum] at h
      split_ifs at h <;> omega
  · rintro ⟨k₁, k₂, hsum, rfl, rfl⟩
    dsimp [pathOppWinNum]
    split_ifs <;> omega

/-! ### 2. Strong induction for two-player optimal values on `pathGraph n` -/

private lemma branch_opp_contrib {m n : ℕ} (hm_lt : m < n)
    (ih : ∀ k : ℕ, ∀ [NeZero k], k < n →
      optimalWinProb (isTree_pathGraph k) = ((k - pathOppWinNum k : ℕ) : ℝ) / (k : ℝ)) :
    (if hm : 0 < m then
      let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
      ((m : ℝ) / (n : ℝ)) * (1 - optimalWinProb (isTree_pathGraph m))
    else 0) = (pathOppWinNum m : ℝ) / (n : ℝ) := by
  by_cases hm : 0 < m
  · let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
    simp only [hm, ↓reduceDIte]
    rw [ih m hm_lt, Nat.cast_sub (pathOppWinNum_le m)]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    field_simp
    ring
  · obtain rfl : m = 0 := by omega
    simp [pathOppWinNum]

private theorem optimalWinProb_pathGraph_opp (n : ℕ) [NeZero n] :
    optimalWinProb (isTree_pathGraph n) = ((n - pathOppWinNum n : ℕ) : ℝ) / (n : ℝ) := by
  suffices h : ∀ k : ℕ, ∀ [NeZero k],
      optimalWinProb (isTree_pathGraph k) = ((k - pathOppWinNum k : ℕ) : ℝ) / (k : ℝ) from h n
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro _
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hmove : ∀ x : Fin k, optimalMoveProb (isTree_pathGraph k) x =
        ((pathOppWinNum x.val + pathOppWinNum (k - 1 - x.val) : ℕ) : ℝ) / (k : ℝ) := by
      intro x
      rw [optimalMoveProb_pathGraph k x,
        branch_opp_contrib x.isLt (fun m _ hlt ↦ ih m hlt),
        branch_opp_contrib (by omega : k - 1 - x.val < k) (fun m _ hlt ↦ ih m hlt)]
      push_cast
      ring
    rw [optimalWinProb_eq_sup']
    have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      rw [hmove x]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (pathOppWinNum_add_le hk_pos (by omega))) hk_posR.le
    · obtain ⟨l, r, hlr, heq⟩ := exists_pathOppWinNum_eq hk_pos
      let x₀ : Fin k := ⟨l, by omega⟩
      have hx₀ : optimalMoveProb (isTree_pathGraph k) x₀ =
          ((k - pathOppWinNum k : ℕ) : ℝ) / (k : ℝ) := by
        rw [hmove x₀, show k - 1 - x₀.val = r by dsimp [x₀]; omega, heq]
      exact hx₀ ▸ Finset.le_sup' (optimalMoveProb (isTree_pathGraph k)) (Finset.mem_univ x₀)

private theorem optimalMoveProb_pathGraph_opp (n : ℕ) [NeZero n] (x : Fin n) :
    optimalMoveProb (isTree_pathGraph n) x =
      ((pathOppWinNum x.val + pathOppWinNum (n - 1 - x.val) : ℕ) : ℝ) / (n : ℝ) := by
  rw [optimalMoveProb_pathGraph n x,
    branch_opp_contrib x.isLt (fun m _ _ ↦ optimalWinProb_pathGraph_opp m),
    branch_opp_contrib (by omega : n - 1 - x.val < n)
      (fun m _ _ ↦ optimalWinProb_pathGraph_opp m)]
  push_cast
  ring

private theorem isOptimalTwoPlayerMove_pathGraph_opp (n : ℕ) [NeZero n] (x : Fin n) :
    IsOptimalTwoPlayerMove (isTree_pathGraph n) x ↔
      pathOppWinNum x.val + pathOppWinNum (n - 1 - x.val) = n - pathOppWinNum n := by
  rw [isOptimalTwoPlayerMove_iff, optimalMoveProb_pathGraph_opp n x, optimalWinProb_pathGraph_opp n]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_eq_div_iff hn_pos.ne' hn_pos.ne', mul_right_cancel_iff_of_pos hn_pos, Nat.cast_inj]

/-! ### 3. Theorem 1.1: Exact winning probabilities and optimal moves -/

/-- When `n` is even (`n ≥ 2`), the first player wins `MS(P_n)` with probability `1 / 2`. -/
theorem optimalWinProb_pathGraph_even {n : ℕ} [NeZero n] (hn : Even n) :
    optimalWinProb (isTree_pathGraph n) = 1 / 2 := by
  rw [optimalWinProb_pathGraph_opp n]
  rcases hn with ⟨m, rfl⟩
  have hm : 1 ≤ m := by have := NeZero.pos (m + m); omega
  have hsub : m + m - pathOppWinNum (m + m) = m := by
    dsimp [pathOppWinNum]
    split_ifs <;> omega
  rw [hsub]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- When `n = 4k` (`k ≥ 1`), the first player wins `MS(P_n)` with probability `1 / 2`. -/
theorem optimalWinProb_pathGraph_four_mul (k : ℕ) [NeZero (4 * k)] :
    optimalWinProb (isTree_pathGraph (4 * k)) = 1 / 2 :=
  optimalWinProb_pathGraph_even ⟨2 * k, by ring⟩

/-- When `n = 4k + 1`, the first player wins `MS(P_n)` with probability `2k / (4k + 1)`. -/
theorem optimalWinProb_pathGraph_four_mul_add_one (k : ℕ) :
    optimalWinProb (isTree_pathGraph (4 * k + 1)) = (2 * (k : ℝ)) / (4 * (k : ℝ) + 1) := by
  rw [optimalWinProb_pathGraph_opp (4 * k + 1)]
  have hsub : 4 * k + 1 - pathOppWinNum (4 * k + 1) = 2 * k := by
    dsimp [pathOppWinNum]
    split_ifs <;> omega
  rw [hsub]
  push_cast
  ring

/-- When `n = 4k + 2`, the first player wins `MS(P_n)` with probability `1 / 2`. -/
theorem optimalWinProb_pathGraph_four_mul_add_two (k : ℕ) :
    optimalWinProb (isTree_pathGraph (4 * k + 2)) = 1 / 2 :=
  optimalWinProb_pathGraph_even ⟨2 * k + 1, by ring⟩

/-- When `n = 4k + 3`, the first player wins `MS(P_n)` with probability `(2k + 2) / (4k + 3)`. -/
theorem optimalWinProb_pathGraph_four_mul_add_three (k : ℕ) :
    optimalWinProb (isTree_pathGraph (4 * k + 3)) =
      (2 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) := by
  rw [optimalWinProb_pathGraph_opp (4 * k + 3)]
  have hsub : 4 * k + 3 - pathOppWinNum (4 * k + 3) = 2 * k + 2 := by
    dsimp [pathOppWinNum]
    split_ifs <;> omega
  rw [hsub]
  push_cast
  ring

/-- On the `1`-vertex path graph, `optimalWinProb (isTree_pathGraph 1) = 0`. -/
theorem optimalWinProb_pathGraph_one : optimalWinProb (isTree_pathGraph 1) = 0 := by
  simpa using optimalWinProb_pathGraph_four_mul_add_one 0

/-- On the `2`-vertex path graph, `optimalWinProb (isTree_pathGraph 2) = 1 / 2`. -/
theorem optimalWinProb_pathGraph_two : optimalWinProb (isTree_pathGraph 2) = 1 / 2 :=
  optimalWinProb_pathGraph_four_mul_add_two 0

/-- On the `3`-vertex path graph, `optimalWinProb (isTree_pathGraph 3) = 2 / 3`. -/
theorem optimalWinProb_pathGraph_three : optimalWinProb (isTree_pathGraph 3) = 2 / 3 := by
  simpa using optimalWinProb_pathGraph_four_mul_add_three 0

/-- On the `4`-vertex path graph, `optimalWinProb (isTree_pathGraph 4) = 1 / 2`. -/
theorem optimalWinProb_pathGraph_four : optimalWinProb (isTree_pathGraph 4) = 1 / 2 :=
  optimalWinProb_pathGraph_four_mul 1

/-- When `n = 4k` (`k ≥ 1`), player 1's move `x` on `pathGraph (4 * k)` is optimal iff it divides
the path into ranges of sizes `4k₁ + 1` and `4k₂ + 2` with `k₁ + k₂ = k - 1`. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul (k : ℕ) [NeZero (4 * k)] (x : Fin (4 * k)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k)) x ↔
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k - 1 ∧
        ((x.val = 4 * k₁ + 1 ∧ 4 * k - 1 - x.val = 4 * k₂ + 2) ∨
         (x.val = 4 * k₁ + 2 ∧ 4 * k - 1 - x.val = 4 * k₂ + 1)) := by
  have hk : 1 ≤ k := by have := NeZero.pos (4 * k); omega
  exact (isOptimalTwoPlayerMove_pathGraph_opp (4 * k) x).trans
    (pathOppWinNum_eq_iff_four_mul hk (by omega))

/-- Remainder characterization of optimal moves when `n = 4k`: `x.val % 4 = 1 ∨ x.val % 4 = 2`. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul_iff_mod (k : ℕ) [NeZero (4 * k)]
    (x : Fin (4 * k)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k)) x ↔ x.val % 4 = 1 ∨ x.val % 4 = 2 := by
  rw [isOptimalTwoPlayerMove_pathGraph_four_mul k x]
  constructor
  · rintro ⟨k₁, k₂, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
  · intro hmod
    refine ⟨x.val / 4, (4 * k - 1 - x.val) / 4, by omega, ?_⟩
    rcases hmod with h1 | h2
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- When `n = 4k + 1`, every first move `x` for player 1 on `pathGraph (4 * k + 1)` is optimal. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul_add_one (k : ℕ) (x : Fin (4 * k + 1)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k + 1)) x :=
  (isOptimalTwoPlayerMove_pathGraph_opp (4 * k + 1) x).mpr
    (pathOppWinNum_eq_four_mul_add_one (by omega))

/-- Equivalence characterization of optimal moves on `pathGraph (4 * k + 1)`. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul_add_one_iff (k : ℕ) (x : Fin (4 * k + 1)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k + 1)) x ↔ True :=
  iff_true_intro (isOptimalTwoPlayerMove_pathGraph_four_mul_add_one k x)

/-- When `n = 4k + 2`, player 1's move `x` on `pathGraph (4 * k + 2)` is optimal iff it divides
the path into ranges of sizes `4k₁ + 1` and `4k₂` with `k₁ + k₂ = k`. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul_add_two (k : ℕ) (x : Fin (4 * k + 2)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k + 2)) x ↔
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧
        ((x.val = 4 * k₁ + 1 ∧ 4 * k + 2 - 1 - x.val = 4 * k₂) ∨
         (x.val = 4 * k₁ ∧ 4 * k + 2 - 1 - x.val = 4 * k₂ + 1)) :=
  (isOptimalTwoPlayerMove_pathGraph_opp (4 * k + 2) x).trans
    (pathOppWinNum_eq_iff_four_mul_add_two (by omega))

/-- Remainder characterization of optimal moves when `n = 4k + 2`:
`x.val % 4 = 0 ∨ x.val % 4 = 1`. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul_add_two_iff_mod (k : ℕ) (x : Fin (4 * k + 2)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k + 2)) x ↔ x.val % 4 = 0 ∨ x.val % 4 = 1 := by
  rw [isOptimalTwoPlayerMove_pathGraph_four_mul_add_two k x]
  constructor
  · rintro ⟨k₁, k₂, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
  · intro hmod
    refine ⟨x.val / 4, (4 * k + 2 - 1 - x.val) / 4, by omega, ?_⟩
    rcases hmod with h0 | h1
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩

/-- When `n = 4k + 3`, player 1's move `x` on `pathGraph (4 * k + 3)` is optimal iff it divides
the path into two ranges of sizes `4k₁ + 1` and `4k₂ + 1` with `k₁ + k₂ = k`. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul_add_three (k : ℕ) (x : Fin (4 * k + 3)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k + 3)) x ↔
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧ x.val = 4 * k₁ + 1 ∧ 4 * k + 3 - 1 - x.val = 4 * k₂ + 1 :=
  (isOptimalTwoPlayerMove_pathGraph_opp (4 * k + 3) x).trans
    (pathOppWinNum_eq_iff_four_mul_add_three (by omega))

/-- Remainder characterization of optimal moves when `n = 4k + 3`: `x.val % 4 = 1`. -/
theorem isOptimalTwoPlayerMove_pathGraph_four_mul_add_three_iff_mod (k : ℕ)
    (x : Fin (4 * k + 3)) :
    IsOptimalTwoPlayerMove (isTree_pathGraph (4 * k + 3)) x ↔ x.val % 4 = 1 := by
  rw [isOptimalTwoPlayerMove_pathGraph_four_mul_add_three k x]
  constructor
  · rintro ⟨k₁, k₂, _, h1, _⟩
    omega
  · intro h1
    exact ⟨x.val / 4, (4 * k + 3 - 1 - x.val) / 4, by omega, by omega, by omega⟩

/-- Bellman characterization for a first-player strategy `σ₁` to achieve optimal win probability
against `optimalTwoPlayerStrategy` on `pathGraph n`. -/
theorem twoPlayerStrategyWinProbFirst_pathGraph_eq_iff (σ₁ : TreeStrategy) (n : ℕ) [NeZero n]
    (hist : List GameStep) :
    twoPlayerStrategyWinProbFirst σ₁ optimalTwoPlayerStrategy (isTree_pathGraph n) hist =
        optimalWinProb (isTree_pathGraph n) ↔
      ∀ x ∈ (σ₁.move (isTree_pathGraph n) hist).support,
        IsOptimalTwoPlayerMove (isTree_pathGraph n) x ∧
          let _ : Fintype
            ((SimpleGraph.pathGraph n).induce ({x}ᶜ : Set (Fin n))).ConnectedComponent :=
            Fintype.ofFinite _
          ∀ C : ((SimpleGraph.pathGraph n).induce ({x}ᶜ : Set (Fin n))).ConnectedComponent,
            let _ : Fintype ↥C := Fintype.ofFinite _
            twoPlayerStrategyWinProbFirst optimalTwoPlayerStrategy σ₁
              (isTree_componentFinGraph (isTree_pathGraph n) x C)
              (⟨n, SimpleGraph.pathGraph n, x⟩ :: hist) =
              optimalWinProb (isTree_componentFinGraph (isTree_pathGraph n) x C) :=
  twoPlayerStrategyWinProbFirst_eq_optimalWinProb_iff σ₁ (isTree_pathGraph n) hist

/-- When both players use optimal strategy profiles `σ₁, σ₂` (supporting only optimal moves on
every path-isomorphic subgame), player 1's winning probability in `MS(P_n)` equals
`optimalWinProb (isTree_pathGraph n)`. -/
theorem twoPlayerStrategyWinProbFirst_pathGraph_eq_of_isOptimal {σ₁ σ₂ : TreeStrategy}
    (hσ₁ : ∀ {m : ℕ} [NeZero m] {W : SimpleGraph (Fin m)} (hW : W.IsTree),
      Nonempty (W ≃g SimpleGraph.pathGraph m) → ∀ (hhist : List GameStep) (x : Fin m),
        x ∈ (σ₁.move hW hhist).support → IsOptimalTwoPlayerMove hW x)
    (hσ₂ : ∀ {m : ℕ} [NeZero m] {W : SimpleGraph (Fin m)} (hW : W.IsTree),
      Nonempty (W ≃g SimpleGraph.pathGraph m) → ∀ (hhist : List GameStep) (x : Fin m),
        x ∈ (σ₂.move hW hhist).support → IsOptimalTwoPlayerMove hW x)
    (n : ℕ) [NeZero n] (hist : List GameStep) :
    twoPlayerStrategyWinProbFirst σ₁ σ₂ (isTree_pathGraph n) hist =
      optimalWinProb (isTree_pathGraph n) :=
  twoPlayerStrategyWinProbFirst_eq_of_isOptimal_on_class
    (P := fun {m} {W} ↦ Nonempty (W ≃g SimpleGraph.pathGraph m))
    (fun ⟨φ⟩ x C ↦ nonempty_iso_pathGraph_componentFinGraph φ x C)
    hσ₁ hσ₂ (isTree_pathGraph n) ⟨SimpleGraph.Iso.refl⟩ hist

/-- On `pathGraph 7` (`4k + 3` at `k = 1`), guessing the middle vertex `⟨3, _⟩` (splitting into
two components of size `3`) yields first-player winning probability `2 / 7` (`= 2k / (4k + 3)`),
and not `(2 * 1 - 2) / (4 * 1 + 3) = 0`. -/
theorem optimalMoveProb_pathGraph_seven_three :
    optimalMoveProb (isTree_pathGraph 7) ⟨3, by decide⟩ = 2 / 7 ∧
      optimalMoveProb (isTree_pathGraph 7) ⟨3, by decide⟩ ≠
        (2 * (1 : ℝ) - 2) / (4 * (1 : ℝ) + 3) := by
  rw [optimalMoveProb_pathGraph_opp 7 ⟨3, by decide⟩]
  have h3 : pathOppWinNum 3 = 1 := by decide
  change ((pathOppWinNum 3 + pathOppWinNum 3 : ℕ) : ℝ) / (7 : ℝ) = 2 / 7 ∧
    ((pathOppWinNum 3 + pathOppWinNum 3 : ℕ) : ℝ) / (7 : ℝ) ≠
      (2 * (1 : ℝ) - 2) / (4 * (1 : ℝ) + 3)
  rw [h3]
  norm_num

end Papers.arxiv_2411_10502
