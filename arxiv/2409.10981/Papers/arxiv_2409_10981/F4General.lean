module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Cashman, Steven J. Miller, Jenna
   Shuffleton, Daeyoung Son, "Black Hole Zeckendorf Games", arXiv:2409.10981,
   https://arxiv.org/abs/2409.10981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10981.F4MidGame

/-!
# Section 5.2 (Part 2) & Figure 1: Constructive Strategies and Complete $(a, 0, c)$ Classification

This module formalizes the complete P/N classification and explicit constructive winning
strategies for all $F_4$ Black Hole Zeckendorf setups `(a, 0, c)` (Section 5.2, Lemma 5.14
through Theorem 5.17, and Figure 1) of Cashman, Miller, Shuffleton, and Son, *Black Hole
Zeckendorf Games* (`arXiv:2409.10981`), proved under standard Lean axioms on
`Papers.arxiv_2409_10981.blackHoleDigraph 4`:

1. **Lemma 5.14**:
   `f4_lemma_bZero_zero_zero` and `f4_lemma_bZero_one_zero`.
2. **Theorem 5.15 (all eight `(a, 0, c)` P-position families)**:
   `f4_thm_bZero_st01`, `f4_thm_bZero_st11`, `f4_thm_bZero_st21`, `f4_thm_bZero_st12`,
   `f4_thm_bZero_st13`, `f4_thm_bZero_st00`, `f4_thm_bZero_st10`, and `f4_thm_bZero_st20`.
3. **Figure 1 table, `F4PInvariant`, and Lemma 5.16 (constructive `b = 1` opening moves)**:
   `F4BZeroPTable`, `F4BOnePTable`, `F4PInvariant`, `f4BOneOpening`, `f4BOneOpening_step`,
   `f4_lemma_ck12_k1_12`, and `f4_lemma_ck12_k1_0`.
4. **Theorem 5.17 (all ten `(a, 0, c)` N-position families)**:
   `f4_thm_bZero_ns01`, `f4_thm_bZero_ns21`, `f4_thm_bZero_ns02`, `f4_thm_bZero_ns12`,
   `f4_thm_bZero_ns22`, `f4_thm_bZero_ns03`, `f4_thm_bZero_ns13`, `f4_thm_bZero_ns23`,
   `f4_thm_bZero_ns00`, and `f4_thm_bZero_ns20`.
5. **Figure 1 biconditionals and explicit computable strategies**:
   `f4_bZero_isPPosition_iff`, `f4_bZero_isNPosition_iff`, `f4BZeroOpening`,
   `f4BZeroOpening_step`, `f4PReply`, `f4PReply_step`, `f4BZeroPlayer2Strategy`,
   `f4BZeroPlayer1Strategy`, `f4_lemma_ck12_strategy`, and `f4_lemma_ck12_zero_strategy`.

## Main declarations

* `Papers.arxiv_2409_10981.f4_lemma_bZero_zero_zero`,
  `Papers.arxiv_2409_10981.f4_lemma_bZero_one_zero`
* `Papers.arxiv_2409_10981.f4_thm_bZero_st01`, `Papers.arxiv_2409_10981.f4_thm_bZero_st11`,
  `Papers.arxiv_2409_10981.f4_thm_bZero_st21`, `Papers.arxiv_2409_10981.f4_thm_bZero_st12`,
  `Papers.arxiv_2409_10981.f4_thm_bZero_st13`, `Papers.arxiv_2409_10981.f4_thm_bZero_st00`,
  `Papers.arxiv_2409_10981.f4_thm_bZero_st10`, `Papers.arxiv_2409_10981.f4_thm_bZero_st20`
* `Papers.arxiv_2409_10981.F4BZeroPTable`, `Papers.arxiv_2409_10981.F4BOnePTable`,
  `Papers.arxiv_2409_10981.F4PInvariant`, `Papers.arxiv_2409_10981.f4BOneOpening`,
  `Papers.arxiv_2409_10981.f4BOneOpening_step`, `Papers.arxiv_2409_10981.f4_lemma_ck12_k1_12`,
  `Papers.arxiv_2409_10981.f4_lemma_ck12_k1_0`
* `Papers.arxiv_2409_10981.f4_thm_bZero_ns01`, `Papers.arxiv_2409_10981.f4_thm_bZero_ns21`,
  `Papers.arxiv_2409_10981.f4_thm_bZero_ns02`, `Papers.arxiv_2409_10981.f4_thm_bZero_ns12`,
  `Papers.arxiv_2409_10981.f4_thm_bZero_ns22`, `Papers.arxiv_2409_10981.f4_thm_bZero_ns03`,
  `Papers.arxiv_2409_10981.f4_thm_bZero_ns13`, `Papers.arxiv_2409_10981.f4_thm_bZero_ns23`,
  `Papers.arxiv_2409_10981.f4_thm_bZero_ns00`, `Papers.arxiv_2409_10981.f4_thm_bZero_ns20`
* `Papers.arxiv_2409_10981.f4_bZero_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_bZero_isNPosition_iff`,
  `Papers.arxiv_2409_10981.f4BZeroOpening`, `Papers.arxiv_2409_10981.f4BZeroOpening_step`,
  `Papers.arxiv_2409_10981.f4PReply`, `Papers.arxiv_2409_10981.f4PReply_step`,
  `Papers.arxiv_2409_10981.f4BZeroPlayer2Strategy`,
  `Papers.arxiv_2409_10981.f4BZeroPlayer1Strategy`,
  `Papers.arxiv_2409_10981.f4_lemma_ck12_strategy`,
  `Papers.arxiv_2409_10981.f4_lemma_ck12_zero_strategy`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Lemma 5.14 (`\label{lemma:B=0}`, lines 985–1024) — `f4_lemma_bZero_zero_zero`,
    `f4_lemma_bZero_one_zero`
  * Theorem 5.15 (`\label{thm:B=0}`, lines 1026–1237) — `f4_thm_bZero_st01`, `f4_thm_bZero_st11`,
    `f4_thm_bZero_st21`, `f4_thm_bZero_st12`, `f4_thm_bZero_st13`, `f4_thm_bZero_st00`,
    `f4_thm_bZero_st10`, `f4_thm_bZero_st20`
  * Lemma 5.16 (`\label{lemma:ck12}`, lines 1240–1297) — `f4BOneOpening`, `f4BOneOpening_step`,
    `f4_lemma_ck12_k1_12`, `f4_lemma_ck12_k1_0`, `f4_lemma_ck12_strategy`,
    `f4_lemma_ck12_zero_strategy`
  * Theorem 5.17 (`\label{thm:B=0N}`, lines 1299–1408) — `f4_thm_bZero_ns01`, `f4_thm_bZero_ns21`,
    `f4_thm_bZero_ns02`, `f4_thm_bZero_ns12`, `f4_thm_bZero_ns22`, `f4_thm_bZero_ns03`,
    `f4_thm_bZero_ns13`, `f4_thm_bZero_ns23`, `f4_thm_bZero_ns00`, `f4_thm_bZero_ns20`
  * Figure 1 (`\label{fig:winners(a,0,c)}`, lines 100–122) — `F4BZeroPTable`,
    `f4_bZero_isPPosition_iff`, `f4_bZero_isNPosition_iff`, `f4BZeroPlayer2Strategy`,
    `f4BZeroPlayer1Strategy`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

/-! ### Lemma 5.14: P-positions `(3α, 0, 4γ)` (`γ ≤ α`) and `(3α + 1, 0, 4γ)` -/

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α, 0, 4 * γ]` is a P-position in the
$F_4$ Black Hole Zeckendorf game. -/
theorem f4_lemma_bZero_zero_zero {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ] := by
  by_cases hgt : γ + 1 ≤ α
  · exact f4_cor_nca_gt_c_zero (α := α) (γ := γ) (k₁ := 0) (by omega) hgt
  · have hdiag : γ = α := by omega
    subst hdiag
    rcases Nat.eq_zero_or_pos γ with rfl | hγ
    · exact f4_zero_zero_zero_isPPosition
    · refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
      rw [show 4 * γ - 2 = 4 * (γ - 1) + 2 by omega]
      refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show 3 * γ + 1 + 1 = 3 * γ + 2 by omega,
        show 4 * (γ - 1) + 2 - 2 = 4 * (γ - 1) by omega]
      exact f4_cor_nca_gt_c_zero (α := γ) (γ := γ - 1) (k₁ := 2) (by omega) (by omega)

/-- For all `α, γ : ℕ`, the setup `![3 * α + 1, 0, 4 * γ]` is a P-position in the $F_4$ Black
Hole Zeckendorf game. -/
theorem f4_lemma_bZero_one_zero (α γ : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 1, 0, 4 * γ] := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · exact f4_allInFirst_isPPosition_of_ne_two (by omega)
  · refine f4_isPPosition_of_b_zero_mod3_ne_two (by omega) (fun _ ↦ ?_)
    rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * γ - 2 = 4 * (γ - 1) + 2 by omega]
    by_cases hgap : α + 3 ≤ γ
    · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
      rw [show 3 * α + 2 - 2 = 3 * α by omega]
      exact f4_bOne_k3_two_isPPosition (by omega)
    · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show 3 * α + 2 + 1 = 3 * (α + 1) by omega,
        show 4 * (γ - 1) + 2 - 2 = 4 * (γ - 1) by omega]
      exact f4_lemma_bZero_zero_zero (by omega)

/-! ### Theorem 5.15: Constructive P-position families for `(a, 0, c)` -/

/-- For all `α, γ : ℕ` with `γ ≤ α + 1`, the setup `![3 * α, 0, 4 * γ + 1]` is a P-position. -/
theorem f4_thm_bZero_st01 {α γ : ℕ} (h : γ ≤ α + 1) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ + 1] := by
  refine f4_isPPosition_of_b_zero (fun ha ↦ ?_) (fun hc ↦ ?_)
  · refine f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) ?_
    rw [show 3 * α - 2 = 3 * (α - 1) + 1 by omega, show 4 * γ + 1 - 1 = 4 * γ by omega]
    exact f4_lemma_bZero_one_zero (α - 1) γ
  · rw [show 4 * γ + 1 - 2 = 4 * (γ - 1) + 3 by omega]
    refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega,
      show 4 * (γ - 1) + 3 - 2 = 4 * (γ - 1) + 1 by omega]
    exact f4_cor_nca_gt_c_one (α := α) (γ := γ - 1) (k₁ := 2) (by omega) (by omega)

/-- For all `α, γ : ℕ`, the setup `![3 * α + 1, 0, 4 * γ + 1]` is a P-position. -/
theorem f4_thm_bZero_st11 (α γ : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 1, 0, 4 * γ + 1] := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · exact f4_a_zero_one_isPPosition (3 * α + 1)
  · refine f4_isPPosition_of_b_zero (fun ha ↦ ?_) (fun _ ↦ ?_)
    · by_cases hgap : γ + 2 ≤ α
      · refine f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) ?_
        rw [show 3 * α + 1 - 2 = 3 * (α - 1) + 2 by omega, show 4 * γ + 1 - 1 = 4 * γ by omega]
        exact f4_cor_nca_gt_c_zero (α := α - 1) (γ := γ) (k₁ := 2) (by omega) (by omega)
      · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
        rw [show 3 * α + 1 - 2 + 1 = 3 * α by omega,
          show 4 * γ + 1 - 2 = 4 * (γ - 1) + 3 by omega]
        exact f4_bOne_k3_three_isPPosition (by omega)
    · rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * γ + 1 - 2 = 4 * (γ - 1) + 3 by omega]
      by_cases hle : α ≤ γ + 1
      · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
        rw [show 3 * α + 2 - 2 = 3 * α by omega]
        exact f4_bOne_k3_three_isPPosition (by omega)
      · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
        rw [show 3 * α + 2 + 1 = 3 * (α + 1) + 0 by omega,
          show 4 * (γ - 1) + 3 - 2 = 4 * (γ - 1) + 1 by omega]
        exact f4_cor_nca_gt_c_one (α := α + 1) (γ := γ - 1) (k₁ := 0) (by omega) (by omega)

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α + 2, 0, 4 * γ + 1]` is a P-position. -/
theorem f4_thm_bZero_st21 {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 2, 0, 4 * γ + 1] := by
  refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun hc ↦ ?_)
  · refine f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) ?_
    rw [show 3 * α + 2 - 2 = 3 * α by omega, show 4 * γ + 1 - 1 = 4 * γ by omega]
    exact f4_lemma_bZero_zero_zero h
  · rw [show 3 * α + 2 + 1 = 3 * (α + 1) by omega, show 4 * γ + 1 - 2 = 4 * (γ - 1) + 3 by omega]
    refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 4 * (γ - 1) + 3 - 2 = 4 * (γ - 1) + 1 by omega]
    exact f4_cor_nca_gt_c_one (α := α + 1) (γ := γ - 1) (k₁ := 1) (by omega) (by omega)

/-- For all `α, γ : ℕ` with `α ≤ γ`, the setup `![3 * α + 1, 0, 4 * γ + 2]` is a P-position. -/
theorem f4_thm_bZero_st12 {α γ : ℕ} (h : α ≤ γ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 1, 0, 4 * γ + 2] := by
  refine f4_isPPosition_of_b_zero (fun ha ↦ ?_) (fun _ ↦ ?_)
  · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 3 * α + 1 - 2 + 1 = 3 * α by omega, show 4 * γ + 2 - 2 = 4 * γ by omega]
    exact f4_bOne_k3_zero_isPPosition h
  · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
    rw [show 3 * α + 1 + 1 - 2 = 3 * α by omega, show 4 * γ + 2 - 2 = 4 * γ by omega]
    exact f4_bOne_k3_zero_isPPosition h

/-- For all `α, γ : ℕ` with `α + 1 ≤ γ`, the setup `![3 * α + 1, 0, 4 * γ + 3]` is a
P-position. -/
theorem f4_thm_bZero_st13 {α γ : ℕ} (h : α + 1 ≤ γ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 1, 0, 4 * γ + 3] := by
  refine f4_isPPosition_of_b_zero (fun ha ↦ ?_) (fun _ ↦ ?_)
  · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 3 * α + 1 - 2 + 1 = 3 * α by omega, show 4 * γ + 3 - 2 = 4 * γ + 1 by omega]
    exact f4_bOne_k3_one_isPPosition h
  · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
    rw [show 3 * α + 1 + 1 - 2 = 3 * α by omega, show 4 * γ + 3 - 2 = 4 * γ + 1 by omega]
    exact f4_bOne_k3_one_isPPosition h

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α, 0, 4 * γ]` is a P-position with
constructive replies into `f4_thm_bZero_st01` and `f4_cor_nca_gt_c_zero`. -/
theorem f4_thm_bZero_st00 {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ] := by
  refine f4_isPPosition_of_b_zero (fun ha ↦ ?_) (fun hc ↦ ?_)
  · refine f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) ?_
    rw [show 3 * α - 2 - 1 = 3 * (α - 1) by omega]
    exact f4_thm_bZero_st01 (by omega)
  · rw [show 4 * γ - 2 = 4 * (γ - 1) + 2 by omega]
    refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * (γ - 1) + 2 - 2 = 4 * (γ - 1) by omega]
    exact f4_cor_nca_gt_c_zero (α := α) (γ := γ - 1) (k₁ := 2) (by omega) (by omega)

/-- For all `α, γ : ℕ`, the setup `![3 * α + 1, 0, 4 * γ]` is a P-position with constructive
replies into `f4_thm_bZero_st11`, `f4_bOne_k3_two_isPPosition`, and `f4_thm_bZero_st00`. -/
theorem f4_thm_bZero_st10 (α γ : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 1, 0, 4 * γ] := by
  refine f4_isPPosition_of_b_zero (fun ha ↦ ?_) (fun hc ↦ ?_)
  · refine f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) ?_
    rw [show 3 * α + 1 - 2 - 1 = 3 * (α - 1) + 1 by omega]
    exact f4_thm_bZero_st11 (α - 1) γ
  · rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * γ - 2 = 4 * (γ - 1) + 2 by omega]
    by_cases hgap : α + 3 ≤ γ
    · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
      rw [show 3 * α + 2 - 2 = 3 * α by omega]
      exact f4_bOne_k3_two_isPPosition (by omega)
    · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
      rw [show 3 * α + 2 + 1 = 3 * (α + 1) by omega,
        show 4 * (γ - 1) + 2 - 2 = 4 * (γ - 1) by omega]
      exact f4_thm_bZero_st00 (by omega)

/-- For all `α, γ : ℕ` with `γ + 1 ≤ α`, the setup `![3 * α + 2, 0, 4 * γ]` is a P-position. -/
theorem f4_thm_bZero_st20 {α γ : ℕ} (h : γ + 1 ≤ α) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 2, 0, 4 * γ] := by
  refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun hc ↦ ?_)
  · refine f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) ?_
    rw [show 3 * α + 2 - 2 - 1 = 3 * (α - 1) + 2 by omega]
    exact f4_thm_bZero_st21 (by omega)
  · rw [show 3 * α + 2 + 1 = 3 * (α + 1) by omega, show 4 * γ - 2 = 4 * (γ - 1) + 2 by omega]
    refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 4 * (γ - 1) + 2 - 2 = 4 * (γ - 1) by omega]
    exact f4_thm_bZero_st10 (α + 1) (γ - 1)

/-! ### Figure 1 predicate, `F4PInvariant`, and Lemma 5.16 (constructive `b = 1` openings) -/

/-- Complete P-position predicate for $F_4$ boards `![a, 0, c]` with empty middle column,
expressed on `α = a / 3`, `k₁ = a % 3`, `γ = c / 4`, and `k₃ = c % 4`. -/
def F4BZeroPTable (a c : ℕ) : Prop :=
  (c % 4 = 0 ∧ ((a % 3 = 0 ∧ c / 4 ≤ a / 3) ∨ a % 3 = 1 ∨ (a % 3 = 2 ∧ c / 4 + 1 ≤ a / 3))) ∨
  (c % 4 = 1 ∧ ((a % 3 = 0 ∧ c / 4 ≤ a / 3 + 1) ∨ a % 3 = 1 ∨ (a % 3 = 2 ∧ c / 4 ≤ a / 3))) ∨
  (c % 4 = 2 ∧ a % 3 = 1 ∧ a / 3 ≤ c / 4) ∨
  (c % 4 = 3 ∧ a % 3 = 1 ∧ a / 3 + 1 ≤ c / 4)

/-- Definitional unfolding of `F4BZeroPTable`. -/
theorem f4BZeroPTable_def (a c : ℕ) :
    F4BZeroPTable a c ↔
      (c % 4 = 0 ∧ ((a % 3 = 0 ∧ c / 4 ≤ a / 3) ∨ a % 3 = 1 ∨ (a % 3 = 2 ∧ c / 4 + 1 ≤ a / 3))) ∨
      (c % 4 = 1 ∧ ((a % 3 = 0 ∧ c / 4 ≤ a / 3 + 1) ∨ a % 3 = 1 ∨ (a % 3 = 2 ∧ c / 4 ≤ a / 3))) ∨
      (c % 4 = 2 ∧ a % 3 = 1 ∧ a / 3 ≤ c / 4) ∨
      (c % 4 = 3 ∧ a % 3 = 1 ∧ a / 3 + 1 ≤ c / 4) := .rfl

/-- Complete P-position predicate for $F_4$ boards `![3 * α, 1, c]`. -/
def F4BOnePTable (α c : ℕ) : Prop :=
  (c % 4 = 0 ∧ α ≤ c / 4) ∨
  (c % 4 = 1 ∧ α + 1 ≤ c / 4) ∨
  (c % 4 = 2 ∧ α + 2 ≤ c / 4) ∨
  (c % 4 = 3 ∧ α ≤ c / 4 + 2)

/-- Definitional unfolding of `F4BOnePTable`. -/
theorem f4BOnePTable_def (α c : ℕ) :
    F4BOnePTable α c ↔
      (c % 4 = 0 ∧ α ≤ c / 4) ∨
      (c % 4 = 1 ∧ α + 1 ≤ c / 4) ∨
      (c % 4 = 2 ∧ α + 2 ≤ c / 4) ∨
      (c % 4 = 3 ∧ α ≤ c / 4 + 2) := .rfl

/-- Winning invariant maintained by Player 2 in the $F_4$ Black Hole Zeckendorf decomposition
game, uniting the `b = 0` P-positions (`F4BZeroPTable`) and the `b = 1` P-positions
(`F4BOnePTable`). -/
def F4PInvariant (s : Fin 3 → ℕ) : Prop :=
  (s 1 = 0 ∧ F4BZeroPTable (s 0) (s 2)) ∨
  (s 1 = 1 ∧ s 0 % 3 = 0 ∧ F4BOnePTable (s 0 / 3) (s 2))

/-- Definitional unfolding of `F4PInvariant`. -/
theorem f4PInvariant_def (s : Fin 3 → ℕ) :
    F4PInvariant s ↔
      (s 1 = 0 ∧ F4BZeroPTable (s 0) (s 2)) ∨
      (s 1 = 1 ∧ s 0 % 3 = 0 ∧ F4BOnePTable (s 0 / 3) (s 2)) := .rfl

/-- Evaluation of `F4PInvariant` on a board `![a, 0, c]` with empty middle column. -/
theorem f4PInvariant_bZero_iff (a c : ℕ) : F4PInvariant ![a, 0, c] ↔ F4BZeroPTable a c := by
  simp [f4PInvariant_def]

/-- Evaluation of `F4PInvariant` on a board `![a, 1, c]` with one middle-column piece. -/
theorem f4PInvariant_bOne_iff (a c : ℕ) :
    F4PInvariant ![a, 1, c] ↔ a % 3 = 0 ∧ F4BOnePTable (a / 3) c := by
  simp [f4PInvariant_def]

/-- Every board `![a, 0, c]` satisfying `F4BZeroPTable a c` is a P-position. -/
theorem f4_bZero_isPPosition_of_table {a c : ℕ} (h : F4BZeroPTable a c) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, c] := by
  rw [f4BZeroPTable_def] at h
  rcases h with ⟨hc0, ⟨ha0, hle⟩ | ha1 | ⟨ha2, hle⟩⟩ |
      ⟨hc1, ⟨ha0, hle⟩ | ha1 | ⟨ha2, hle⟩⟩ | ⟨hc2, ha1, hle⟩ | ⟨hc3, ha1, hle⟩
  · rw [show a = 3 * (a / 3) by omega, show c = 4 * (c / 4) by omega]
    exact f4_thm_bZero_st00 hle
  · rw [show a = 3 * (a / 3) + 1 by omega, show c = 4 * (c / 4) by omega]
    exact f4_thm_bZero_st10 (a / 3) (c / 4)
  · rw [show a = 3 * (a / 3) + 2 by omega, show c = 4 * (c / 4) by omega]
    exact f4_thm_bZero_st20 hle
  · rw [show a = 3 * (a / 3) by omega, show c = 4 * (c / 4) + 1 by omega]
    exact f4_thm_bZero_st01 hle
  · rw [show a = 3 * (a / 3) + 1 by omega, show c = 4 * (c / 4) + 1 by omega]
    exact f4_thm_bZero_st11 (a / 3) (c / 4)
  · rw [show a = 3 * (a / 3) + 2 by omega, show c = 4 * (c / 4) + 1 by omega]
    exact f4_thm_bZero_st21 hle
  · rw [show a = 3 * (a / 3) + 1 by omega, show c = 4 * (c / 4) + 2 by omega]
    exact f4_thm_bZero_st12 hle
  · rw [show a = 3 * (a / 3) + 1 by omega, show c = 4 * (c / 4) + 3 by omega]
    exact f4_thm_bZero_st13 hle

/-- Every board `s` satisfying `F4PInvariant s` is a P-position in `blackHoleDigraph 4`. -/
theorem f4PInvariant_isPPosition {s : Fin 3 → ℕ} (hs : F4PInvariant s) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) s := by
  have heq : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
  rw [heq]
  rcases hs with ⟨h1, hT⟩ | ⟨h1, hmod, hT⟩
  · rw [h1]
    exact f4_bZero_isPPosition_of_table hT
  · rw [h1, show s 0 = 3 * (s 0 / 3) by omega]
    rw [f4BOnePTable_def] at hT
    rcases hT with ⟨hc0, hle⟩ | ⟨hc1, hle⟩ | ⟨hc2, hle⟩ | ⟨hc3, hle⟩
    · rw [show s 2 = 4 * (s 2 / 4) by omega]; exact f4_bOne_k3_zero_isPPosition hle
    · rw [show s 2 = 4 * (s 2 / 4) + 1 by omega]; exact f4_bOne_k3_one_isPPosition hle
    · rw [show s 2 = 4 * (s 2 / 4) + 2 by omega]; exact f4_bOne_k3_two_isPPosition hle
    · rw [show s 2 = 4 * (s 2 / 4) + 3 by omega]; exact f4_bOne_k3_three_isPPosition hle

/-- Explicit computable 1-step opening move (`A₁` or `A₂`) from any `b = 1` N-position
`![a, 1, c]` into `F4BZeroPTable`. -/
def f4BOneOpening (a c : ℕ) : Fin 3 → ℕ :=
  let α := a / 3
  let γ := c / 4
  match a % 3, c % 4 with
  | 1, 0 => if γ ≤ α + 1 then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
  | 1, 1 => ![a, 0, c - 1]
  | 1, 2 => ![a, 0, c - 1]
  | 1, 3 => if γ + 1 ≤ α then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
  | 2, 0 => ![a - 1, 0, c + 1]
  | 2, 1 => if α ≤ γ then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
  | 2, 2 => if α + 1 ≤ γ then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
  | 2, 3 => ![a - 1, 0, c + 1]
  | 0, 0 => ![a - 1, 0, c + 1]
  | 0, 1 => ![a, 0, c - 1]
  | 0, 2 => ![a, 0, c - 1]
  | 0, 3 => ![a - 1, 0, c + 1]
  | _, _ => ![a, 1, c]

/-- Definitional unfolding of `f4BOneOpening`. -/
theorem f4BOneOpening_def (a c : ℕ) :
    f4BOneOpening a c =
      let α := a / 3
      let γ := c / 4
      match a % 3, c % 4 with
      | 1, 0 => if γ ≤ α + 1 then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
      | 1, 1 => ![a, 0, c - 1]
      | 1, 2 => ![a, 0, c - 1]
      | 1, 3 => if γ + 1 ≤ α then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
      | 2, 0 => ![a - 1, 0, c + 1]
      | 2, 1 => if α ≤ γ then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
      | 2, 2 => if α + 1 ≤ γ then ![a - 1, 0, c + 1] else ![a, 0, c - 1]
      | 2, 3 => ![a - 1, 0, c + 1]
      | 0, 0 => ![a - 1, 0, c + 1]
      | 0, 1 => ![a, 0, c - 1]
      | 0, 2 => ![a, 0, c - 1]
      | 0, 3 => ![a - 1, 0, c + 1]
      | _, _ => ![a, 1, c] := rfl

/-- For every `b = 1` N-position `![a, 1, c]` (either `a % 3 ≠ 0`, or `a % 3 = 0` with
`¬ F4BOnePTable (a / 3) c`), `f4BOneOpening a c` is a legal 1-step move (`A₁` or `A₂`) into a
`b = 0` board satisfying `F4BZeroPTable`. -/
theorem f4BOneOpening_step {a c : ℕ} (h : a % 3 ≠ 0 ∨ ¬ F4BOnePTable (a / 3) c) :
    BlackHoleMove 4 ![a, 1, c] (f4BOneOpening a c) ∧
      (f4BOneOpening a c) 1 = 0 ∧
      F4BZeroPTable ((f4BOneOpening a c) 0) ((f4BOneOpening a c) 2) := by
  rw [f4BOnePTable_def] at h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases ha with ha0 | ha1 | ha2 <;> rcases hc with hc0 | hc1 | hc2 | hc3
  · simp only [f4BOneOpening, ha0, hc0]
    exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha0, hc1]
    exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha0, hc2]
    exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha0, hc3]
    exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha1, hc0]; split_ifs
    · exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
    · exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha1, hc1]
    exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha1, hc2]
    exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha1, hc3]; split_ifs
    · exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
    · exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha2, hc0]
    exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha2, hc1]; split_ifs
    · exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
    · exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha2, hc2]; split_ifs
    · exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
    · exact ⟨f4Move_A2 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩
  · simp only [f4BOneOpening, ha2, hc3]
    exact ⟨f4Move_A1 (by omega) (by omega), rfl, by rw [f4BZeroPTable_def]; simp; omega⟩

/-- Constructive 1-step certificate for `![3 * α + k₁, 1, 4 * γ + k₃]` (`1 ≤ k₁ ≤ 2`, `k₃ ≤ 3`):
`f4BOneOpening` lands directly in a `b = 0` P-position satisfying `F4BZeroPTable`. -/
theorem f4_lemma_ck12_k1_12 {α γ k₁ k₃ : ℕ} (hk₁_lo : 1 ≤ k₁) (hk₁_hi : k₁ ≤ 2) (hk₃ : k₃ ≤ 3) :
    BlackHoleMove 4 ![3 * α + k₁, 1, 4 * γ + k₃] (f4BOneOpening (3 * α + k₁) (4 * γ + k₃)) ∧
      (f4BOneOpening (3 * α + k₁) (4 * γ + k₃)) 1 = 0 ∧
      F4BZeroPTable ((f4BOneOpening (3 * α + k₁) (4 * γ + k₃)) 0)
        ((f4BOneOpening (3 * α + k₁) (4 * γ + k₃)) 2) := by
  have hk3 : k₃ = 0 ∨ k₃ = 1 ∨ k₃ = 2 ∨ k₃ = 3 := by omega
  rcases hk3 with rfl | rfl | rfl | rfl <;> exact f4BOneOpening_step (.inl (by omega))

/-- Constructive 1-step certificate for `![3 * α, 1, 4 * γ]` (`γ + 1 ≤ α`): `A₁` moves directly
to `![3 * (α - 1) + 2, 0, 4 * γ + 1]`, which satisfies `F4BZeroPTable`. -/
theorem f4_lemma_ck12_k1_0 {α γ : ℕ} (h : γ + 1 ≤ α) :
    BlackHoleMove 4 ![3 * α, 1, 4 * γ] ![3 * (α - 1) + 2, 0, 4 * γ + 1] ∧
      F4BZeroPTable (3 * (α - 1) + 2) (4 * γ + 1) := by
  refine ⟨?_, by rw [f4BZeroPTable_def]; omega⟩
  rw [show 3 * (α - 1) + 2 = 3 * α - 1 by omega]
  exact f4Move_A1 (by omega) (by omega)

/-! ### Theorem 5.17: Constructive N-position families for `(a, 0, c)` -/

/-- For all `α, γ : ℕ` with `α + 2 ≤ γ`, the setup `![3 * α, 0, 4 * γ + 1]` is an N-position via
`S₃ → ![3 * α + 1, 0, 4 * (γ - 1) + 3]`. -/
theorem f4_thm_bZero_ns01 {α γ : ℕ} (h : α + 2 ≤ γ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ + 1] := by
  refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
  rw [show 4 * γ + 1 - 2 = 4 * (γ - 1) + 3 by omega]
  exact f4_thm_bZero_st13 (by omega)

/-- For all `α, γ : ℕ` with `α + 1 ≤ γ`, the setup `![3 * α + 2, 0, 4 * γ + 1]` is an N-position
via `M → ![3 * α, 1, 4 * γ + 1]`. -/
theorem f4_thm_bZero_ns21 {α γ : ℕ} (h : α + 1 ≤ γ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 2, 0, 4 * γ + 1] := by
  refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
  rw [show 3 * α + 2 - 2 = 3 * α by omega]
  exact f4_bOne_k3_one_isPPosition h

/-- For all `α, γ : ℕ`, the setup `![3 * α, 0, 4 * γ + 2]` is an N-position via
`S₃ → ![3 * α + 1, 0, 4 * γ]`. -/
theorem f4_thm_bZero_ns02 (α γ : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ + 2] :=
  f4_isNPosition_of_move (f4Move_S3 (by omega)) (f4_thm_bZero_st10 α γ)

/-- For all `α, γ : ℕ` with `γ + 1 ≤ α`, the setup `![3 * α + 1, 0, 4 * γ + 2]` is an N-position
via `S₃ → ![3 * α + 2, 0, 4 * γ]`. -/
theorem f4_thm_bZero_ns12 {α γ : ℕ} (h : γ + 1 ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 1, 0, 4 * γ + 2] := by
  refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
  rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * γ + 2 - 2 = 4 * γ by omega]
  exact f4_thm_bZero_st20 h

/-- For all `α, γ : ℕ`, the setup `![3 * α + 2, 0, 4 * γ + 2]` is an N-position (`M` when
`α + 2 ≤ γ`, else `S₃`). -/
theorem f4_thm_bZero_ns22 (α γ : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 2, 0, 4 * γ + 2] := by
  by_cases hle : α + 2 ≤ γ
  · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
    rw [show 3 * α + 2 - 2 = 3 * α by omega]
    exact f4_bOne_k3_two_isPPosition hle
  · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 3 * α + 2 + 1 = 3 * (α + 1) by omega, show 4 * γ + 2 - 2 = 4 * γ by omega]
    exact f4_thm_bZero_st00 (by omega)

/-- For all `α, γ : ℕ`, the setup `![3 * α, 0, 4 * γ + 3]` is an N-position via
`S₃ → ![3 * α + 1, 0, 4 * γ + 1]`. -/
theorem f4_thm_bZero_ns03 (α γ : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ + 3] :=
  f4_isNPosition_of_move (f4Move_S3 (by omega)) (f4_thm_bZero_st11 α γ)

/-- For all `α, γ : ℕ` with `γ ≤ α`, the setup `![3 * α + 1, 0, 4 * γ + 3]` is an N-position via
`S₃ → ![3 * α + 2, 0, 4 * γ + 1]`. -/
theorem f4_thm_bZero_ns13 {α γ : ℕ} (h : γ ≤ α) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 1, 0, 4 * γ + 3] := by
  refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
  rw [show 3 * α + 1 + 1 = 3 * α + 2 by omega, show 4 * γ + 3 - 2 = 4 * γ + 1 by omega]
  exact f4_thm_bZero_st21 h

/-- For all `α, γ : ℕ`, the setup `![3 * α + 2, 0, 4 * γ + 3]` is an N-position (`M` when
`α ≤ γ + 2`, else `S₃`). -/
theorem f4_thm_bZero_ns23 (α γ : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 2, 0, 4 * γ + 3] := by
  by_cases hle : α ≤ γ + 2
  · refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
    rw [show 3 * α + 2 - 2 = 3 * α by omega]
    exact f4_bOne_k3_three_isPPosition hle
  · refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
    rw [show 3 * α + 2 + 1 = 3 * (α + 1) by omega, show 4 * γ + 3 - 2 = 4 * γ + 1 by omega]
    exact f4_thm_bZero_st01 (by omega)

/-- For all `α, γ : ℕ` with `α + 1 ≤ γ`, the setup `![3 * α, 0, 4 * γ]` is an N-position via
`S₃ → ![3 * α + 1, 0, 4 * (γ - 1) + 2]`. -/
theorem f4_thm_bZero_ns00 {α γ : ℕ} (h : α + 1 ≤ γ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α, 0, 4 * γ] := by
  refine f4_isNPosition_of_move (f4Move_S3 (by omega)) ?_
  rw [show 4 * γ - 2 = 4 * (γ - 1) + 2 by omega]
  exact f4_thm_bZero_st12 (by omega)

/-- For all `α, γ : ℕ` with `α ≤ γ`, the setup `![3 * α + 2, 0, 4 * γ]` is an N-position via
`M → ![3 * α, 1, 4 * γ]`. -/
theorem f4_thm_bZero_ns20 {α γ : ℕ} (h : α ≤ γ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + 2, 0, 4 * γ] := by
  refine f4_isNPosition_of_move (f4Move_M (by omega)) ?_
  rw [show 3 * α + 2 - 2 = 3 * α by omega]
  exact f4_bOne_k3_zero_isPPosition h

/-! ### Complete Figure 1 classification and constructive winning strategies -/

/-- Explicit computable 1-step opening move (`M` or `S₃`) from any `b = 0` N-position
`![a, 0, c]` (`¬ F4BZeroPTable a c`) into `F4PInvariant`. -/
def f4BZeroOpening (a c : ℕ) : Fin 3 → ℕ :=
  let α := a / 3
  let γ := c / 4
  match a % 3, c % 4 with
  | 0, 0 => ![a + 1, 0, c - 2]
  | 2, 0 => ![a - 2, 1, c]
  | 0, 1 => ![a + 1, 0, c - 2]
  | 2, 1 => ![a - 2, 1, c]
  | 0, 2 => ![a + 1, 0, c - 2]
  | 1, 2 => ![a + 1, 0, c - 2]
  | 2, 2 => if α + 2 ≤ γ then ![a - 2, 1, c] else ![a + 1, 0, c - 2]
  | 0, 3 => ![a + 1, 0, c - 2]
  | 1, 3 => ![a + 1, 0, c - 2]
  | 2, 3 => if α ≤ γ + 2 then ![a - 2, 1, c] else ![a + 1, 0, c - 2]
  | _, _ => ![a, 0, c]

/-- Definitional unfolding of `f4BZeroOpening`. -/
theorem f4BZeroOpening_def (a c : ℕ) :
    f4BZeroOpening a c =
      let α := a / 3
      let γ := c / 4
      match a % 3, c % 4 with
      | 0, 0 => ![a + 1, 0, c - 2]
      | 2, 0 => ![a - 2, 1, c]
      | 0, 1 => ![a + 1, 0, c - 2]
      | 2, 1 => ![a - 2, 1, c]
      | 0, 2 => ![a + 1, 0, c - 2]
      | 1, 2 => ![a + 1, 0, c - 2]
      | 2, 2 => if α + 2 ≤ γ then ![a - 2, 1, c] else ![a + 1, 0, c - 2]
      | 0, 3 => ![a + 1, 0, c - 2]
      | 1, 3 => ![a + 1, 0, c - 2]
      | 2, 3 => if α ≤ γ + 2 then ![a - 2, 1, c] else ![a + 1, 0, c - 2]
      | _, _ => ![a, 0, c] := rfl

/-- For every `b = 0` N-position `![a, 0, c]` (`¬ F4BZeroPTable a c`), `f4BZeroOpening a c` is a
legal move landing in `F4PInvariant`. -/
theorem f4BZeroOpening_step {a c : ℕ} (h : ¬ F4BZeroPTable a c) :
    BlackHoleMove 4 ![a, 0, c] (f4BZeroOpening a c) ∧ F4PInvariant (f4BZeroOpening a c) := by
  rw [f4BZeroPTable_def] at h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases ha with ha0 | ha1 | ha2 <;> rcases hc with hc0 | hc1 | hc2 | hc3
  · simp only [f4BZeroOpening, ha0, hc0]
    exact ⟨f4Move_S3 (by omega),
      (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩
  · simp only [f4BZeroOpening, ha0, hc1]
    exact ⟨f4Move_S3 (by omega),
      (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩
  · simp only [f4BZeroOpening, ha0, hc2]
    exact ⟨f4Move_S3 (by omega),
      (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩
  · simp only [f4BZeroOpening, ha0, hc3]
    exact ⟨f4Move_S3 (by omega),
      (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩
  · exact absurd (.inl ⟨hc0, .inr (.inl ha1)⟩) h
  · exact absurd (.inr (.inl ⟨hc1, .inr (.inl ha1)⟩)) h
  · simp only [f4BZeroOpening, ha1, hc2]
    exact ⟨f4Move_S3 (by omega),
      (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩
  · simp only [f4BZeroOpening, ha1, hc3]
    exact ⟨f4Move_S3 (by omega),
      (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩
  · simp only [f4BZeroOpening, ha2, hc0]
    exact ⟨f4Move_M (by omega),
      (f4PInvariant_bOne_iff _ _).mpr ⟨by omega, by rw [f4BOnePTable_def]; omega⟩⟩
  · simp only [f4BZeroOpening, ha2, hc1]
    exact ⟨f4Move_M (by omega),
      (f4PInvariant_bOne_iff _ _).mpr ⟨by omega, by rw [f4BOnePTable_def]; omega⟩⟩
  · simp only [f4BZeroOpening, ha2, hc2]; split_ifs
    · exact ⟨f4Move_M (by omega),
        (f4PInvariant_bOne_iff _ _).mpr ⟨by omega, by rw [f4BOnePTable_def]; omega⟩⟩
    · exact ⟨f4Move_S3 (by omega),
        (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩
  · simp only [f4BZeroOpening, ha2, hc3]; split_ifs
    · exact ⟨f4Move_M (by omega),
        (f4PInvariant_bOne_iff _ _).mpr ⟨by omega, by rw [f4BOnePTable_def]; omega⟩⟩
    · exact ⟨f4Move_S3 (by omega),
        (f4PInvariant_bZero_iff _ _).mpr (by rw [f4BZeroPTable_def]; omega)⟩

/-- Complete P-position characterization for $F_4$ boards `![a, 0, c]`: `![a, 0, c]` is a
P-position if and only if `F4BZeroPTable a c` holds. -/
theorem f4_bZero_isPPosition_iff (a c : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, c] ↔
      F4BZeroPTable a c := by
  refine ⟨fun hP ↦ ?_, f4_bZero_isPPosition_of_table⟩
  by_contra hnot
  obtain ⟨hmv, hinv⟩ := f4BZeroOpening_step hnot
  exact Digraph.isPPosition_iff.mp hP _ hmv (f4PInvariant_isPPosition hinv)

/-- Complete N-position characterization for $F_4$ boards `![a, 0, c]`: `![a, 0, c]` is an
N-position if and only if `¬ F4BZeroPTable a c`. -/
theorem f4_bZero_isNPosition_iff (a c : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, c] ↔
      ¬ F4BZeroPTable a c := by
  rw [Digraph.isNPosition_iff_not_isPPosition, f4_bZero_isPPosition_iff]

/-- Explicit computable second-player reply map preserving `F4PInvariant` across every legal move
of `blackHoleDigraph 4`. -/
def f4PReply (v : Fin 3 → ℕ) : Fin 3 → ℕ :=
  match v 1 with
  | 0 => f4BZeroOpening (v 0) (v 2)
  | 1 => f4BOneOpening (v 0) (v 2)
  | _ => ![v 0 - 1, v 1 - 1, v 2 + 1]

/-- Definitional unfolding of `f4PReply`. -/
theorem f4PReply_def (v : Fin 3 → ℕ) :
    f4PReply v =
      match v 1 with
      | 0 => f4BZeroOpening (v 0) (v 2)
      | 1 => f4BOneOpening (v 0) (v 2)
      | _ => ![v 0 - 1, v 1 - 1, v 2 + 1] := rfl

/-- Closure of `F4PInvariant` under arbitrary opponent moves followed by `f4PReply`. -/
theorem f4PReply_step {u v : Fin 3 → ℕ} (hu : F4PInvariant u) (huv : BlackHoleMove 4 u v) :
    BlackHoleMove 4 v (f4PReply v) ∧ F4PInvariant (f4PReply v) := by
  have hP := f4PInvariant_isPPosition hu
  have hvN : ¬ (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) v :=
    Digraph.isPPosition_iff.mp hP v huv
  have hnotInv : ¬ F4PInvariant v := fun h ↦ hvN (f4PInvariant_isPPosition h)
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hu' : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl
  cases h1 : v 1 with
  | zero =>
    have hnot : ¬ F4BZeroPTable (v 0) (v 2) := fun ht ↦ hnotInv (.inl ⟨h1, ht⟩)
    obtain ⟨hmv, hinv⟩ := f4BZeroOpening_step hnot
    have hrep : f4PReply v = f4BZeroOpening (v 0) (v 2) := by simp [f4PReply, h1]
    rw [hrep]
    exact ⟨by rw [hv, h1]; exact hmv, hinv⟩
  | succ b =>
    cases b with
    | zero =>
      have hnot : v 0 % 3 ≠ 0 ∨ ¬ F4BOnePTable (v 0 / 3) (v 2) := by
        by_contra hcon
        push Not at hcon
        exact hnotInv (.inr ⟨h1, hcon.1, hcon.2⟩)
      obtain ⟨hmv, hb0, hT⟩ := f4BOneOpening_step hnot
      have hrep : f4PReply v = f4BOneOpening (v 0) (v 2) := by simp [f4PReply, h1]
      rw [hrep]
      exact ⟨by rw [hv, h1]; exact hmv, .inl ⟨hb0, hT⟩⟩
    | succ b' =>
      rw [hu', blackHoleMove_four_iff] at huv
      rcases hu with ⟨hu1, _⟩ | ⟨hu1, hu0mod, huT⟩
      · rcases huv with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · change u 1 + 1 = b' + 2 at h1; omega
        · omega
        · omega
        · omega
        · change u 1 = b' + 2 at h1; omega
      · rcases huv with ⟨ha, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · change u 1 + 1 = b' + 2 at h1
          have hrep : f4PReply ![u 0 - 2, u 1 + 1, u 2] =
              ![u 0 - 2 - 1, u 1 + 1 - 1, u 2 + 1] := by rw [hu1]; rfl
          rw [hrep]
          refine ⟨f4Move_A1 (by omega) (by omega), ?_⟩
          rw [show u 1 + 1 - 1 = 1 by omega, f4PInvariant_bOne_iff, f4BOnePTable_def]
          rw [f4BOnePTable_def] at huT
          exact ⟨by omega, by omega⟩
        · change u 1 - 1 = b' + 2 at h1; omega
        · change u 1 - 1 = b' + 2 at h1; omega
        · omega
        · change u 1 = b' + 2 at h1; omega

/-- Explicit computable second-player winning strategy from any board `s₀` in `F4PInvariant`. -/
def f4PInvariantPlayer2Strategy {s₀ : Fin 3 → ℕ} (h : F4PInvariant s₀) :
    Player2Strategy (blackHoleDigraph 4) s₀ where
  invariant := F4PInvariant
  init := h
  reply := f4PReply
  step hu huv := f4PReply_step hu huv

/-- Explicit computable second-player winning strategy for any $F_4$ board `![a, 0, c]`
satisfying `F4BZeroPTable a c`. -/
def f4BZeroPlayer2Strategy {a c : ℕ} (h : F4BZeroPTable a c) :
    Player2Strategy (blackHoleDigraph 4) ![a, 0, c] :=
  f4PInvariantPlayer2Strategy ((f4PInvariant_bZero_iff a c).mpr h)

/-- Explicit computable first-player winning strategy for any $F_4$ board `![a, 0, c]`
violating `F4BZeroPTable a c`. -/
def f4BZeroPlayer1Strategy {a c : ℕ} (h : ¬ F4BZeroPTable a c) :
    Player1Strategy (blackHoleDigraph 4) ![a, 0, c] where
  opening := f4BZeroOpening a c
  adj_opening := (f4BZeroOpening_step h).1
  continuation := f4PInvariantPlayer2Strategy (f4BZeroOpening_step h).2

/-- Explicit computable first-player winning strategy for `![3 * α + k₁, 1, 4 * γ + k₃]` when
`1 ≤ k₁ ≤ 2` and `k₃ ≤ 3`. -/
def f4_lemma_ck12_strategy {α γ k₁ k₃ : ℕ} (hk₁_lo : 1 ≤ k₁) (hk₁_hi : k₁ ≤ 2) (hk₃ : k₃ ≤ 3) :
    Player1Strategy (blackHoleDigraph 4) ![3 * α + k₁, 1, 4 * γ + k₃] where
  opening := f4BOneOpening (3 * α + k₁) (4 * γ + k₃)
  adj_opening := (f4_lemma_ck12_k1_12 hk₁_lo hk₁_hi hk₃).1
  continuation :=
    f4PInvariantPlayer2Strategy
      (.inl ⟨(f4_lemma_ck12_k1_12 hk₁_lo hk₁_hi hk₃).2.1,
        (f4_lemma_ck12_k1_12 hk₁_lo hk₁_hi hk₃).2.2⟩)

/-- Explicit computable first-player winning strategy for `![3 * α, 1, 4 * γ]` when
`γ + 1 ≤ α`. -/
def f4_lemma_ck12_zero_strategy {α γ : ℕ} (h : γ + 1 ≤ α) :
    Player1Strategy (blackHoleDigraph 4) ![3 * α, 1, 4 * γ] where
  opening := ![3 * (α - 1) + 2, 0, 4 * γ + 1]
  adj_opening := (f4_lemma_ck12_k1_0 h).1
  continuation := f4BZeroPlayer2Strategy (f4_lemma_ck12_k1_0 h).2

end Papers.arxiv_2409_10981
