module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Angelini, Michael S. Branicky,
   Giovanni Resta, N. J. A. Sloane, and David W. Wilson, "The Comma Sequence: A Simple Sequence
   With Bizarre Properties", arXiv:2401.14346, https://arxiv.org/abs/2401.14346. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14346.BaseThreeFiniteness
public import Papers.arxiv_2401_14346.SuccessorTheorems

/-!
# Base-3 Branch-Points, Figure 3 Transitions, and the Stairway Sequence

This module formalizes the base-`3` branch-point classification (`\eqref{Eq8.1}`), Figure 3
transitions, and the explicit alternating infinite child-graph path
`stairwayThree` (`OEIS A367621`, `\eqref{Eq9.3}`) from Section 10 of
É. Angelini, M. S. Branicky, G. Resta, N. J. A. Sloane, and D. W. Wilson, *The Comma Sequence:
A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`), under standard Lean axioms.

## Main declarations

- `commaChildren_three_one`, `commaChildren_three_branch`, `card_commaChildren_three_eq_two_iff`:
  classification of base-`3` branch-points (`1` and `2 * 3 ^ (i + 2) - 5`, `\eqref{Eq8.1}`) and
  their lower (`+4`) and higher (`+5`) children.
- `commaSeq?_three_reach_branch_mod2`, `commaSeq?_three_higher_branch_mod2`,
  `commaSeq?_three_lower_branch_mod2_stop`, `commaSeq?_three_reach_branch_mod1`,
  `commaSeq?_three_lower_branch_mod1`, `commaSeq?_three_higher_branch_mod1_stop`: Figure 3
  enlarged transitions across base-`3` branch-points.
- `stairwayThreeStep`, `stairwayThree`, `stairwayThree_adj`, `stairwayThree_prefix_twenty`:
  explicit construction of the infinite base-`3` child-graph path (`OEIS A367621`) alternating
  between lower (`+4`) and higher (`+5`) branches, with `20`-term prefix `\eqref{Eq9.3}`.
- `existsUnique_infinitePath_commaChildGraph_three_start_one`,
  `exists_shift_eq_stairwayThree_of_infinitePath`: Theorem 10.1 proving
  uniqueness of the infinite path starting at `1` in `commaChildGraph 3` and uniqueness up to
  time shift among all infinite paths in `commaChildGraph 3`.

## Source correspondence

- `\label{SecB3H}`, `\eqref{Eq8.1}`, `\eqref{Eq9.3}`:
  `commaChildren_three_one`, `commaChildren_three_branch`, `card_commaChildren_three_eq_two_iff`,
  `commaSeq?_three_reach_branch_mod2`, `commaSeq?_three_higher_branch_mod2`,
  `commaSeq?_three_lower_branch_mod2_stop`, `commaSeq?_three_reach_branch_mod1`,
  `commaSeq?_three_lower_branch_mod1`, `commaSeq?_three_higher_branch_mod1_stop`,
  `stairwayThreeStep`, `stairwayThree`, `stairwayThree_adj`, `stairwayThree_prefix_twenty`,
  `existsUnique_infinitePath_commaChildGraph_three_start_one`,
  `exists_shift_eq_stairwayThree_of_infinitePath`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset Function Relation Digraph

/-! ### Section 10: Base-3 branch-points and Figure 3 transitions -/

private lemma branchTwoDigitValue_three_one : branchTwoDigitValue 3 1 = 1 := by
  rw [branchTwoDigitValue_def]

private lemma branchMultiDigitValue_three_one (i : ℕ) :
    branchMultiDigitValue 3 1 i = 2 * 3 ^ (i + 2) - 5 := by
  have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
  rw [branchMultiDigitValue_def]
  omega

/-- At `x = 1`, the base-`3` comma-children are `{5, 6} = {1 + 4, 1 + 5}`. -/
theorem commaChildren_three_one : commaChildren 3 1 = {5, 6} := by decide

/-- At each multi-digit base-`3` branch-point `2 * 3 ^ (i + 2) - 5` (`i ≥ 0`, `\eqref{Eq8.1}`),
the comma-children are `{2 * 3 ^ (i + 2) - 1, 2 * 3 ^ (i + 2)} = {x + 4, x + 5}`. -/
theorem commaChildren_three_branch (i : ℕ) :
    commaChildren 3 (2 * 3 ^ (i + 2) - 5) = {2 * 3 ^ (i + 2) - 1, 2 * 3 ^ (i + 2)} := by
  have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
  have h := commaChildren_branchMultiDigitValue (b := 3) (d := 1) (i := i)
    (by omega) le_rfl (by omega)
  rw [branchMultiDigitValue_three_one] at h
  convert h using 2; omega

/-- Classification of base-`3` branch-points (`\eqref{Eq8.1}`): a positive integer `k` has two
comma-children in base `3` if and only if `k = 1` or `k = 2 * 3 ^ (i + 2) - 5` for some `i`. -/
theorem card_commaChildren_three_eq_two_iff {k : ℕ} (hk : 1 ≤ k) :
    (commaChildren 3 k).card = 2 ↔ k = 1 ∨ ∃ i, k = 2 * 3 ^ (i + 2) - 5 := by
  rw [card_commaChildren_eq_two_iff (by omega) hk]
  constructor
  · rintro (⟨x, hx1, hxhalf, rfl⟩ | ⟨d, i, hd1, hdb, rfl⟩)
    · obtain rfl : x = 1 := by omega
      exact Or.inl branchTwoDigitValue_three_one
    · obtain rfl : d = 1 := by omega
      exact Or.inr ⟨i, branchMultiDigitValue_three_one i⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl ⟨1, le_rfl, by omega, branchTwoDigitValue_three_one.symm⟩
    · exact Or.inr ⟨1, i, le_rfl, by omega, (branchMultiDigitValue_three_one i).symm⟩

lemma mod1_sixty_props {h : ℕ} (hh : 1 ≤ h) :
    3 ≤ 4 * h + 1 ∧ 27 ≤ 3 ^ (4 * h + 1) ∧ 3 ^ (4 * h + 2) = 3 * 3 ^ (4 * h + 1) ∧
      15 * (3 ^ (4 * h + 1) / 15) + 3 = 3 ^ (4 * h + 1) ∧
      12 * (3 ^ (4 * h + 1) / 12) + 3 = 3 ^ (4 * h + 1) := by
  have hmod : 3 ^ (4 * h + 1) % 60 = 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hh
    induction m with
    | zero => decide
    | succ m ih =>
      have hrew : 3 ^ (4 * (1 + (m + 1)) + 1) = 81 * 3 ^ (4 * (1 + m) + 1) := by
        rw [show 4 * (1 + (m + 1)) + 1 = (4 * (1 + m) + 1) + 4 by ring, pow_add]; ring
      rw [hrew, Nat.mul_mod, ih (by omega)]
  have hk : 3 ≤ 4 * h + 1 := by omega
  have h27 : 27 ≤ 3 ^ (4 * h + 1) := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (4 * h + 2) = 3 * 3 ^ (4 * h + 1) := by
    rw [show 4 * h + 2 = (4 * h + 1) + 1 by ring, pow_succ']
  exact ⟨hk, h27, h31, by omega, by omega⟩

lemma mod2_sixty_props {h : ℕ} (hh : 1 ≤ h) :
    3 ≤ 4 * h + 2 ∧ 27 ≤ 3 ^ (4 * h + 2) ∧ 3 ^ (4 * h + 3) = 3 * 3 ^ (4 * h + 2) ∧
      15 * (3 ^ (4 * h + 2) / 15) + 9 = 3 ^ (4 * h + 2) ∧
      12 * (3 ^ (4 * h + 2) / 12) + 9 = 3 ^ (4 * h + 2) := by
  have hmod : 3 ^ (4 * h + 2) % 60 = 9 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hh
    induction m with
    | zero => decide
    | succ m ih =>
      have hrew : 3 ^ (4 * (1 + (m + 1)) + 2) = 81 * 3 ^ (4 * (1 + m) + 2) := by
        rw [show 4 * (1 + (m + 1)) + 2 = (4 * (1 + m) + 2) + 4 by ring, pow_add]; ring
      rw [hrew, Nat.mul_mod, ih (by omega)]
  have hk : 3 ≤ 4 * h + 2 := by omega
  have h27 : 27 ≤ 3 ^ (4 * h + 2) := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (4 * h + 3) = 3 * 3 ^ (4 * h + 2) := by
    rw [show 4 * h + 3 = (4 * h + 2) + 1 by ring, pow_succ']
  exact ⟨hk, h27, h31, by omega, by omega⟩

/-- Figure 3 transition: from `3 ^ (4 * h + 2) + 3` (`h ≥ 1`), `commaSeq? 3`
reaches the branch-point `2 * 3 ^ (4 * h + 2) - 5`. -/
theorem commaSeq?_three_reach_branch_mod2 {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 2) + 3) n = some (2 * 3 ^ (4 * h + 2) - 5) := by
  obtain ⟨hk, h27, _, _, hq⟩ := mod2_sixty_props hh
  set k := 4 * h + 2; set q := 3 ^ k / 12
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 3) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 3 + 12 * (q - 1) = 2 * 3 ^ k - 18 by omega] at hrun
  have hm0 : (2 * 3 ^ k - 18) % 3 = 0 := by
    rw [← hq, show 2 * (12 * q + 9) - 18 = 3 * (8 * q) by omega]
    exact Nat.mul_mod_right 3 _
  have h1 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [hm0]) hrun
  have h2 := step_one_int (k := k) 4 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h1
  have h3 := step_one_int (k := k) 7 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h2
  rw [show 2 * 3 ^ k - 18 + 1 + 4 + 7 = 2 * 3 ^ k - 6 by omega] at h3
  have h4 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 6) hk (by omega) (by omega)) h3
  exact ⟨3 * (q - 1) + 4, by simpa [show 2 * 3 ^ k - 6 + 1 = 2 * 3 ^ k - 5 by omega] using h4⟩

/-- Figure 3 transition: choosing the higher child `2 * 3 ^ (4 * h + 2)` at
`2 * 3 ^ (4 * h + 2) - 5` (`h ≥ 1`) leads `commaSeq? 3` to `3 ^ (4 * h + 3)`. -/
theorem commaSeq?_three_higher_branch_mod2 {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 2)) n = some (3 ^ (4 * h + 3)) := by
  obtain ⟨hk, h27, h31, hq, _⟩ := mod2_sixty_props hh
  set k := 4 * h + 2; set q := 3 ^ k / 15
  have hres := phase2_run_next (k := k) 0 q 9 0 hk (by omega) rfl (by simp) (by omega)
  simpa [show k + 1 = 4 * h + 3 by omega] using hres

/-- Figure 3 transition: choosing the lower child `2 * 3 ^ (4 * h + 2) - 1` at
`2 * 3 ^ (4 * h + 2) - 5` (`h ≥ 1`) reaches `3 ^ (4 * h + 3) + 2` and terminates at
`3 ^ (4 * h + 4) - 5`. -/
theorem commaSeq?_three_lower_branch_mod2_stop {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 2) - 1) n = some (3 ^ (4 * h + 4) - 5) ∧
      commaSeq? 3 (2 * 3 ^ (4 * h + 2) - 1) (n + 1) = none := by
  obtain ⟨hk, h27, h31, hq, _⟩ := mod2_sixty_props hh
  set k := 4 * h + 2; set q := 3 ^ k / 15
  have hstep1 := step_two_mul_sub (s := 2 * 3 ^ k - 1) (n := 0) hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 1) hk (by omega) (by omega)) (commaSeq?_zero 3 _)
  simp only at hstep1
  rw [show 2 * 3 ^ k - 1 + 8 = 2 * 3 ^ k + 7 by omega] at hstep1
  have hreach : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 2) - 1) n = some (3 ^ (4 * h + 3) + 2) := by
    have hrun := phase2_run_next (k := k) 7 q 2 2 hk (by omega) rfl (by simp) (by omega)
    rw [show k + 1 = 4 * h + 3 by omega] at hrun
    exact chain_some ⟨1, hstep1⟩ hrun
  obtain ⟨n₁, hn₁⟩ := hreach
  obtain ⟨n₂, hn₂_some, hn₂_none⟩ := commaSeq?_three_trans_mod3_two h
  refine ⟨n₁ + n₂, by rw [commaSeq?_add hn₁ n₂, hn₂_some], ?_⟩
  rw [show n₁ + n₂ + 1 = n₁ + (n₂ + 1) by ring, commaSeq?_add hn₁ (n₂ + 1), hn₂_none]

/-- Figure 3 transition: from `3 ^ (4 * h + 1) + 2` (`h ≥ 1`), `commaSeq? 3`
reaches the branch-point `2 * 3 ^ (4 * h + 1) - 5`. -/
theorem commaSeq?_three_reach_branch_mod1 {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 1) + 2) n = some (2 * 3 ^ (4 * h + 1) - 5) := by
  obtain ⟨hk, h27, _, _, hq⟩ := mod1_sixty_props hh
  set k := 4 * h + 1; set q := 3 ^ k / 12
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 2) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 2 + 12 * (q - 1) = 2 * 3 ^ k - 13 by omega] at hrun
  have hm2 : (2 * 3 ^ k - 13) % 3 = 2 := by
    rw [← hq, show 2 * (12 * q + 3) - 13 = 3 * (8 * q - 3) + 2 by omega]; omega
  have h1 := step_one_int (k := k) 7 (by omega) (by omega) (by simp [hm2]) hrun
  rw [show 2 * 3 ^ k - 13 + 7 = 2 * 3 ^ k - 6 by omega] at h1
  have h2 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 6) hk (by omega) (by omega)) h1
  exact ⟨3 * (q - 1) + 2, by simpa [show 2 * 3 ^ k - 6 + 1 = 2 * 3 ^ k - 5 by omega] using h2⟩

/-- Figure 3 transition: choosing the lower child `2 * 3 ^ (4 * h + 1) - 1` at
`2 * 3 ^ (4 * h + 1) - 5` (`h ≥ 1`) leads `commaSeq? 3` to `3 ^ (4 * h + 2) + 3`, closing the
infinite loop. -/
theorem commaSeq?_three_lower_branch_mod1 {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1) - 1) n = some (3 ^ (4 * h + 2) + 3) := by
  obtain ⟨hk, h27, h31, hq, _⟩ := mod1_sixty_props hh
  set k := 4 * h + 1; set q := 3 ^ k / 15
  have hstep1 := step_two_mul_sub (s := 2 * 3 ^ k - 1) (n := 0) hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 1) hk (by omega) (by omega)) (commaSeq?_zero 3 _)
  simp only at hstep1
  rw [show 2 * 3 ^ k - 1 + 8 = 2 * 3 ^ k + 7 by omega] at hstep1
  have hrun := phase2_run_next (k := k) 7 (q - 1) 11 3 hk (by omega) rfl (by simp) (by omega)
  rw [show k + 1 = 4 * h + 2 by omega] at hrun
  exact chain_some ⟨1, hstep1⟩ hrun

/-- Figure 3 transition: choosing the higher child `2 * 3 ^ (4 * h + 1)` at
`2 * 3 ^ (4 * h + 1) - 5` (`h ≥ 1`) reaches `(2, 6) → (3, 3) → (0, 3) → (1, 0)` and terminates at
`3 ^ (4 * (h + 1) + 2) - 5`. -/
theorem commaSeq?_three_higher_branch_mod1_stop {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * (h + 1) + 2) - 5) ∧
      commaSeq? 3 (2 * 3 ^ (4 * h + 1)) (n + 1) = none := by
  obtain ⟨hk, h27, h31, hq, _⟩ := mod1_sixty_props hh
  set k := 4 * h + 1; set q := 3 ^ k / 15
  have h26 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * h + 2) + 6) := by
    have hrun := phase2_run_next (k := k) 0 (q - 1) 18 6 hk (by omega) rfl (by simp) (by omega)
    rwa [show k + 1 = 4 * h + 2 by omega] at hrun
  have h33 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * h + 3) + 3) :=
    chain_some h26 (commaSeq?_three_trans_mod2_six hh)
  have h03 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * (h + 1)) + 3) := by
    have hstep := commaSeq?_three_trans_mod3_three h
    rw [show 4 * h + 4 = 4 * (h + 1) by ring] at hstep
    exact chain_some h33 hstep
  have h10 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * (h + 1) + 1)) :=
    chain_some h03 (commaSeq?_three_trans_mod0_three (by omega))
  obtain ⟨n₁, hn₁⟩ := h10
  obtain ⟨n₂, hn₂_some, hn₂_none⟩ := commaSeq?_three_trans_mod1_zero (h := h + 1) (by omega)
  refine ⟨n₁ + n₂, by rw [commaSeq?_add hn₁ n₂, hn₂_some], ?_⟩
  rw [show n₁ + n₂ + 1 = n₁ + (n₂ + 1) by ring, commaSeq?_add hn₁ (n₂ + 1), hn₂_none]

/-! ### Construction of the infinite base-3 path (`OEIS A367621`) -/

/-- Single-step transition rule for the infinite base-`3` child-graph path:
at `1` choose `5`; at `2 * 3 ^ (4 * h + 1) - 5` (`h ≥ 1`) choose the lower child
`2 * 3 ^ (4 * h + 1) - 1`; at `2 * 3 ^ (4 * h + 2) - 5` (`h ≥ 0`) choose the higher child
`2 * 3 ^ (4 * h + 2)`; at all other `x`, choose `(commaSuccessor? 3 x).getD (x + 1)`. -/
def stairwayThreeStep (x : ℕ) : ℕ :=
  let k := Nat.log 3 (x + 5)
  if x = 1 then 5
  else if 5 ≤ k ∧ k % 4 = 1 ∧ x = 2 * 3 ^ k - 5 then x + 4
  else if 2 ≤ k ∧ k % 4 = 2 ∧ x = 2 * 3 ^ k - 5 then x + 5
  else (commaSuccessor? 3 x).getD (x + 1)

private lemma log_three_two_mul_three_pow {k : ℕ} (hk : 2 ≤ k) :
    Nat.log 3 ((2 * 3 ^ k - 5) + 5) = k := by
  have h9 : 9 ≤ 3 ^ k := three_pow_ge_nine hk
  rw [Nat.sub_add_cancel (by omega)]
  refine le_antisymm
    (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr ?_))
    ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega))
  rw [pow_succ']; omega

lemma stairwayThreeStep_one : stairwayThreeStep 1 = 5 := rfl

lemma stairwayThreeStep_mod1 {h : ℕ} (hh : 1 ≤ h) :
    stairwayThreeStep (2 * 3 ^ (4 * h + 1) - 5) = 2 * 3 ^ (4 * h + 1) - 1 := by
  have h27 : 27 ≤ 3 ^ (4 * h + 1) := three_pow_ge_twenty_seven (by omega)
  have hlog := log_three_two_mul_three_pow (k := 4 * h + 1) (by omega)
  dsimp only [stairwayThreeStep]
  rw [hlog, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  omega

lemma stairwayThreeStep_mod2 (h : ℕ) :
    stairwayThreeStep (2 * 3 ^ (4 * h + 2) - 5) = 2 * 3 ^ (4 * h + 2) := by
  have h9 : 9 ≤ 3 ^ (4 * h + 2) := three_pow_ge_nine (by omega)
  have hlog := log_three_two_mul_three_pow (k := 4 * h + 2) (by omega)
  dsimp only [stairwayThreeStep]
  rw [hlog, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega)]
  omega

private lemma stairwayThreeStep_of_not_branch {x : ℕ} (hne1 : x ≠ 1)
    (hmod1 : ∀ h ≥ 1, x ≠ 2 * 3 ^ (4 * h + 1) - 5)
    (hmod2 : ∀ h, x ≠ 2 * 3 ^ (4 * h + 2) - 5) :
    stairwayThreeStep x = (commaSuccessor? 3 x).getD (x + 1) := by
  dsimp only [stairwayThreeStep]
  set k := Nat.log 3 (x + 5)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
    ite_eq_right_iff.mpr, ite_eq_right_iff.mpr]
  · rintro ⟨_, hk2, hx⟩
    exact False.elim (hmod2 (k / 4) (by rw [show 4 * (k / 4) + 2 = k by omega]; exact hx))
  · rintro ⟨hk5, hk1, hx⟩
    exact False.elim
      (hmod1 (k / 4) (by omega) (by rw [show 4 * (k / 4) + 1 = k by omega]; exact hx))

/-- Positivity of `stairwayThreeStep x` for `x ≥ 1`. -/
theorem one_le_stairwayThreeStep {x : ℕ} (hx : 1 ≤ x) : 1 ≤ stairwayThreeStep x := by
  dsimp only [stairwayThreeStep]
  split_ifs
  · omega
  · omega
  · omega
  · rcases h : commaSuccessor? 3 x with _ | y
    · simp
    · exact (commaSuccessor?_eq_some_iff.mp h).isCommaChild.2.1

/-- The unique infinite directed path (`OEIS A367621`) in `commaChildGraph 3` starting at `1`,
alternating between lower (`+4`) and higher (`+5`) branches at branch-points.
-/
def stairwayThree : ℕ → ℕ+ :=
  Nat.rec 1 (fun _ cur ↦ ⟨stairwayThreeStep cur.val, one_le_stairwayThreeStep cur.pos⟩)

/-- Initial term `stairwayThree 0 = 1`. -/
@[simp, grind =] theorem stairwayThree_zero : stairwayThree 0 = 1 := rfl

/-- Step recurrence for `(stairwayThree (n + 1)).val`. -/
@[simp, grind =] theorem stairwayThree_succ_val (n : ℕ) :
    (stairwayThree (n + 1)).val = stairwayThreeStep (stairwayThree n).val := rfl

/-- First twenty terms of the infinite base-`3` child-graph sequence (`\eqref{Eq9.3}`,
`OEIS A367621`). -/
theorem stairwayThree_prefix_twenty :
    (List.range 20).map (fun n ↦ (stairwayThree n).val) =
      [1, 5, 12, 13, 18, 20, 27, 28, 32, 39, 40, 44, 51, 52, 57, 59, 67, 72, 74, 81] := by
  decide

private lemma three_pow_inj {a b : ℕ} (h : 3 ^ a = 3 ^ b) : a = b :=
  Nat.pow_right_injective (by omega) h

lemma le_of_commaSeq?_eq_some {b s i y : ℕ} (hb : 2 ≤ b)
    (hy : commaSeq? b s i = some y) : s ≤ y := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
  · simp at hy; omega
  · exact le_of_lt (strictMono_of_commaSeq? hb hipos rfl hy)

lemma mod0_sixty_props {h : ℕ} (hh : 1 ≤ h) :
    3 ≤ 4 * h ∧ 27 ≤ 3 ^ (4 * h) ∧ 3 ^ (4 * h + 1) = 3 * 3 ^ (4 * h) ∧
      15 * (3 ^ (4 * h) / 15) + 6 = 3 ^ (4 * h) ∧
      12 * (3 ^ (4 * h) / 12) + 9 = 3 ^ (4 * h) := by
  have hmod : 3 ^ (4 * h) % 60 = 21 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hh
    induction m with
    | zero => decide
    | succ m ih =>
      have hrew : 3 ^ (4 * (1 + (m + 1))) = 81 * 3 ^ (4 * (1 + m)) := by
        rw [show 4 * (1 + (m + 1)) = 4 * (1 + m) + 4 by ring, pow_add]; ring
      rw [hrew, Nat.mul_mod, ih (by omega)]
  have hk : 3 ≤ 4 * h := by omega
  have h27 : 27 ≤ 3 ^ (4 * h) := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (4 * h + 1) = 3 * 3 ^ (4 * h) := by rw [pow_succ']
  exact ⟨hk, h27, h31, by omega, by omega⟩

lemma mod3_sixty_props (h : ℕ) :
    3 ≤ 4 * h + 3 ∧ 27 ≤ 3 ^ (4 * h + 3) ∧ 3 ^ (4 * h + 4) = 3 * 3 ^ (4 * h + 3) ∧
      15 * (3 ^ (4 * h + 3) / 15) + 12 = 3 ^ (4 * h + 3) ∧
      12 * (3 ^ (4 * h + 3) / 12) + 3 = 3 ^ (4 * h + 3) := by
  have hmod : 3 ^ (4 * h + 3) % 60 = 27 := by
    induction h with
    | zero => decide
    | succ h ih =>
      have hrew : 3 ^ (4 * (h + 1) + 3) = 81 * 3 ^ (4 * h + 3) := by
        rw [show 4 * (h + 1) + 3 = (4 * h + 3) + 4 by ring, pow_add]; ring
      rw [hrew, Nat.mul_mod, ih]
  have hk : 3 ≤ 4 * h + 3 := by omega
  have h27 : 27 ≤ 3 ^ (4 * h + 3) := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (4 * h + 4) = 3 * 3 ^ (4 * h + 3) := by
    rw [show 4 * h + 4 = (4 * h + 3) + 1 by ring, pow_succ']
  exact ⟨hk, h27, h31, by omega, by omega⟩

lemma not_branchPoint_three_of_ne {k x : ℕ} (hk : 3 ≤ k) (hlo : 3 ^ k ≤ x)
    (hhi : x < 3 ^ (k + 1)) (hne : x ≠ 2 * 3 ^ k - 5) :
    (commaChildren 3 x).card ≤ 1 := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have hle2 : (commaChildren 3 x).card ≤ 2 := card_commaChildren_le_two (by omega) (by omega)
  rcases lt_or_eq_of_le hle2 with hlt | heq
  · omega
  · exfalso
    rcases (card_commaChildren_three_eq_two_iff (by omega)).mp heq with rfl | ⟨i, rfl⟩
    · omega
    · rcases lt_trichotomy (i + 2) k with hlt | rfl | hgt
      · have hstep : 3 ^ (i + 2 + 1) ≤ 3 ^ k :=
          Nat.pow_le_pow_right (by omega) (by omega : i + 2 + 1 ≤ k)
        have h31 : 3 ^ (i + 2 + 1) = 3 * 3 ^ (i + 2) := by ring
        have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
        omega
      · exact hne rfl
      · have hstep : 3 ^ (k + 1) ≤ 3 ^ (i + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ i + 2)
        have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
        omega

private lemma stairwayThreeStep_eq_of_not_branchPoint {x y : ℕ} (hx : 1 ≤ x)
    (hcard : (commaChildren 3 x).card ≤ 1) (hsucc : commaSuccessor? 3 x = some y) :
    stairwayThreeStep x = y := by
  have hnot := mt (card_commaChildren_three_eq_two_iff hx).mpr (by omega)
  push Not at hnot
  have hmod1 : ∀ h ≥ 1, x ≠ 2 * 3 ^ (4 * h + 1) - 5 := fun h hh ↦ by
    have := hnot.2 (4 * h - 1); rwa [show 4 * h - 1 + 2 = 4 * h + 1 by omega] at this
  rw [stairwayThreeStep_of_not_branch hnot.1 hmod1 (fun h ↦ hnot.2 (4 * h)),
    hsucc, Option.getD_some]

private lemma stairwayThreeStep_eq_of_mod_ne {k x y : ℕ} (hk : 3 ≤ k)
    (hmod : k % 4 = 0 ∨ k % 4 = 3) (hlo : 3 ^ k ≤ x) (hhi : x < 3 ^ (k + 1))
    (hsucc : commaSuccessor? 3 x = some y) : stairwayThreeStep x = y := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  by_cases heq : x = 2 * 3 ^ k - 5
  · subst heq
    have hstep := stairwayThreeStep_of_not_branch (x := 2 * 3 ^ k - 5) (by omega)
      (fun a ha heq2 ↦ by
        have := three_pow_inj (show 3 ^ k = 3 ^ (4 * a + 1) by omega); omega)
      (fun a heq2 ↦ by
        have := three_pow_inj (show 3 ^ k = 3 ^ (4 * a + 2) by omega); omega)
    rw [hstep, hsucc, Option.getD_some]
  · exact stairwayThreeStep_eq_of_not_branchPoint (by omega)
      (not_branchPoint_three_of_ne hk hlo hhi heq) hsucc

private lemma stairwayThree_follow_commaSeq? {M s d t : ℕ}
    (hM : (stairwayThree M).val = s) (hd : commaSeq? 3 s d = some t)
    (hstep : ∀ i < d, ∀ y z, commaSeq? 3 s i = some y → commaSuccessor? 3 y = some z →
      stairwayThreeStep y = z) :
    (stairwayThree (M + d)).val = t ∧
      ∀ i < d, (commaChildGraph 3).Adj (stairwayThree (M + i)) (stairwayThree (M + i + 1)) := by
  have hrec : ∀ j ≤ d, ∃ y, commaSeq? 3 s j = some y ∧ (stairwayThree (M + j)).val = y := by
    intro j hj
    induction j with
    | zero => exact ⟨s, rfl, by simpa using hM⟩
    | succ j ih =>
      obtain ⟨y, hy_seq, hy_st⟩ := ih (by omega)
      rcases hnext : commaSeq? 3 s (j + 1) with _ | z
      · exfalso
        have hnone := commaSeq?_eq_none_of_eq_none hnext hj
        rw [hd] at hnone; simp at hnone
      · have hsucc : commaSuccessor? 3 y = some z := by
          rw [commaSeq?_succ, hy_seq, Option.bind_some] at hnext; exact hnext
        refine ⟨z, rfl, ?_⟩
        rw [show M + (j + 1) = (M + j) + 1 by ring, stairwayThree_succ_val, hy_st]
        exact hstep j (by omega) y z hy_seq hsucc
  obtain ⟨t', ht', ht_st⟩ := hrec d le_rfl
  rw [hd, Option.some.injEq] at ht'
  refine ⟨ht' ▸ ht_st, fun i hi ↦ ?_⟩
  obtain ⟨y, hy_seq, hy_st⟩ := hrec i (by omega)
  obtain ⟨z, hz_seq, hz_st⟩ := hrec (i + 1) (by omega)
  have hsucc : commaSuccessor? 3 y = some z := by
    rw [commaSeq?_succ, hy_seq, Option.bind_some] at hz_seq; exact hz_seq
  rw [commaChildGraph_adj, hy_st, show M + i + 1 = M + (i + 1) by ring, hz_st]
  exact (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild

private lemma stairwayThree_step_mod3_to_mod0 {M : ℕ} (h : ℕ)
    (hM : (stairwayThree M).val = 3 ^ (4 * h + 3)) :
    ∃ d, (stairwayThree (M + d)).val = 3 ^ (4 * (h + 1)) ∧
      ∀ i < d, (commaChildGraph 3).Adj (stairwayThree (M + i)) (stairwayThree (M + i + 1)) := by
  obtain ⟨d, hd⟩ := commaSeq?_three_trans_mod3_zero h
  rw [show 4 * h + 4 = 4 * (h + 1) by ring] at hd
  refine ⟨d, stairwayThree_follow_commaSeq? hM hd fun i hi y z hy hsucc ↦ ?_⟩
  have hlo := le_of_commaSeq?_eq_some (by omega) hy
  have hhi : y < 3 ^ (4 * h + 3 + 1) := by
    rw [show 4 * h + 3 + 1 = 4 * (h + 1) by ring]
    exact strictMono_of_commaSeq? (by omega) hi hy hd
  exact stairwayThreeStep_eq_of_mod_ne (by omega) (Or.inr (by omega)) hlo hhi hsucc

lemma stairwayThree_visit_mod3 (h : ℕ) :
    ∃ N ≥ h + 1, (stairwayThree N).val = 3 ^ (4 * h + 3) ∧
      ∀ j < N, (commaChildGraph 3).Adj (stairwayThree j) (stairwayThree (j + 1)) := by
  induction h with
  | zero =>
    refine ⟨6, by omega, by decide, fun j hj ↦ ?_⟩
    interval_cases j <;> decide
  | succ h ih =>
    obtain ⟨N, hNh, hNval, hNadj⟩ := ih
    set h' := h + 1
    have hh' : 1 ≤ h' := by omega
    obtain ⟨d₁, hM₁, hAdj₁⟩ := stairwayThree_step_mod3_to_mod0 h hNval
    obtain ⟨d₂, hd₂⟩ := commaSeq?_three_trans_mod0_zero hh'
    obtain ⟨hM₂, hAdj₂⟩ := stairwayThree_follow_commaSeq? hM₁ hd₂ fun i hi y z hy hsucc ↦ by
      have hlo := le_of_commaSeq?_eq_some (by omega) hy
      have hhi : y < 3 ^ (4 * h' + 1) + 2 := strictMono_of_commaSeq? (by omega) hi hy hd₂
      by_cases hband : y < 3 ^ (4 * h' + 1)
      · exact stairwayThreeStep_eq_of_mod_ne (by omega) (Or.inl (by omega)) hlo hband hsucc
      · have h27' : 27 ≤ 3 ^ (4 * h' + 1) := three_pow_ge_twenty_seven (by omega)
        have h31' : 3 ^ (4 * h' + 1 + 1) = 3 * 3 ^ (4 * h' + 1) := by ring
        exact stairwayThreeStep_eq_of_not_branchPoint (by omega)
          (not_branchPoint_three_of_ne (by omega : 3 ≤ 4 * h' + 1) (by omega) (by omega) (by omega))
          hsucc
    obtain ⟨d₃, hd₃⟩ := commaSeq?_three_trans_mod1_two hh'
    have h27_2 : 27 ≤ 3 ^ (4 * h' + 1) := three_pow_ge_twenty_seven (by omega)
    obtain ⟨hM₃, hAdj₃⟩ := stairwayThree_follow_commaSeq? hM₂ hd₃ fun i hi y z hy hsucc ↦ by
      have hlo : 3 ^ (4 * h' + 1) ≤ y := by
        have := le_of_commaSeq?_eq_some (by omega) hy; omega
      have hhi : y < 3 ^ (4 * h' + 2) + 3 := strictMono_of_commaSeq? (by omega) hi hy hd₃
      by_cases hband : y < 3 ^ (4 * h' + 1 + 1)
      · by_cases heq : y = 2 * 3 ^ (4 * h' + 1) - 5
        · subst heq
          have hz_mem : z ∈ commaChildren 3 (2 * 3 ^ ((4 * h' - 1) + 2) - 5) := by
            rw [show 4 * h' - 1 + 2 = 4 * h' + 1 by omega]
            exact mem_commaChildren_iff.mpr (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild
          rw [commaChildren_three_branch (4 * h' - 1),
            show 4 * h' - 1 + 2 = 4 * h' + 1 by omega] at hz_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          have hlow_child : IsCommaChild 3 (2 * 3 ^ (4 * h' + 1) - 5)
              (2 * 3 ^ (4 * h' + 1) - 1) := by
            rw [← mem_commaChildren_iff, show 4 * h' + 1 = (4 * h' - 1) + 2 by omega,
              commaChildren_three_branch]; simp
          have hz_le := (commaSuccessor?_eq_some_iff.mp hsucc).le hlow_child
          rcases hz_mem with rfl | rfl
          · exact stairwayThreeStep_mod1 hh'
          · omega
        · exact stairwayThreeStep_eq_of_not_branchPoint (by omega)
            (not_branchPoint_three_of_ne (by omega : 3 ≤ 4 * h' + 1) hlo hband heq) hsucc
      · have h27' : 27 ≤ 3 ^ (4 * h' + 2) := three_pow_ge_twenty_seven (by omega)
        have h31' : 3 ^ (4 * h' + 2 + 1) = 3 * 3 ^ (4 * h' + 2) := by ring
        have hlo' : 3 ^ (4 * h' + 2) ≤ y := by
          rw [show 4 * h' + 2 = 4 * h' + 1 + 1 by ring]; omega
        have hhi' : y < 3 ^ (4 * h' + 2 + 1) := by rw [h31']; omega
        exact stairwayThreeStep_eq_of_not_branchPoint (by omega)
          (not_branchPoint_three_of_ne (by omega : 3 ≤ 4 * h' + 2) hlo' hhi' (by omega)) hsucc
    obtain ⟨d₄, hd₄⟩ := commaSeq?_three_reach_branch_mod2 hh'
    have h27_3 : 27 ≤ 3 ^ (4 * h' + 2) := three_pow_ge_twenty_seven (by omega)
    obtain ⟨hM₄, hAdj₄⟩ := stairwayThree_follow_commaSeq? hM₃ hd₄ fun i hi y z hy hsucc ↦ by
      have hlo : 3 ^ (4 * h' + 2) ≤ y := by
        have := le_of_commaSeq?_eq_some (by omega) hy; omega
      have hhi : y < 2 * 3 ^ (4 * h' + 2) - 5 := strictMono_of_commaSeq? (by omega) hi hy hd₄
      have h31' : 3 ^ (4 * h' + 2 + 1) = 3 * 3 ^ (4 * h' + 2) := by ring
      exact stairwayThreeStep_eq_of_not_branchPoint (by omega)
        (not_branchPoint_three_of_ne (by omega : 3 ≤ 4 * h' + 2) hlo (by omega) (by omega)) hsucc
    set M₄ := N + d₁ + d₂ + d₃ + d₄
    have hM₄' : (stairwayThree M₄).val = 2 * 3 ^ (4 * h' + 2) - 5 := by
      simpa [M₄, add_assoc] using hM₄
    have hM₅ : (stairwayThree (M₄ + 1)).val = 2 * 3 ^ (4 * h' + 2) := by
      rw [stairwayThree_succ_val, hM₄', stairwayThreeStep_mod2]
    have hAdj₅ : (commaChildGraph 3).Adj (stairwayThree M₄) (stairwayThree (M₄ + 1)) := by
      rw [commaChildGraph_adj, hM₄', hM₅]
      exact mem_commaChildren_iff.mp (by rw [commaChildren_three_branch (4 * h')]; simp)
    obtain ⟨d₅, hd₅⟩ := commaSeq?_three_higher_branch_mod2 hh'
    obtain ⟨hM₆, hAdj₆⟩ := stairwayThree_follow_commaSeq? hM₅ hd₅ fun i hi y z hy hsucc ↦ by
      have hlo := le_of_commaSeq?_eq_some (by omega) hy
      have hhi : y < 3 ^ (4 * h' + 2 + 1) := by
        rw [show 4 * h' + 2 + 1 = 4 * h' + 3 by ring]
        exact strictMono_of_commaSeq? (by omega) hi hy hd₅
      exact stairwayThreeStep_eq_of_not_branchPoint (by omega)
        (not_branchPoint_three_of_ne (by omega : 3 ≤ 4 * h' + 2) (by omega) hhi (by omega)) hsucc
    refine ⟨M₄ + 1 + d₅, by omega, by simpa [h'] using hM₆, fun j hj ↦ ?_⟩
    rcases lt_or_ge j N with h1 | h1; · exact hNadj j h1
    rcases lt_or_ge j (N + d₁) with h2 | h2
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1; exact hAdj₁ i (by omega)
    rcases lt_or_ge j (N + d₁ + d₂) with h3 | h3
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2; exact hAdj₂ i (by omega)
    rcases lt_or_ge j (N + d₁ + d₂ + d₃) with h4 | h4
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3; exact hAdj₃ i (by omega)
    rcases lt_or_ge j M₄ with h5 | h5
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h4; exact hAdj₄ i (by omega)
    rcases eq_or_lt_of_le h5 with rfl | h6; · exact hAdj₅
    · obtain ⟨i, rfl⟩ : ∃ i, j = M₄ + 1 + i := ⟨j - (M₄ + 1), by omega⟩
      exact hAdj₆ i (by omega)

/-- `stairwayThree` is an infinite directed path in `commaChildGraph 3`. -/
theorem stairwayThree_adj (n : ℕ) :
    (commaChildGraph 3).Adj (stairwayThree n) (stairwayThree (n + 1)) := by
  obtain ⟨N, hN, -, hAdj⟩ := stairwayThree_visit_mod3 n
  exact hAdj n (by omega)


end Papers.arxiv_2401_14346
