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

public import Papers.arxiv_2409_10981.EmptyBoard

import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 5.3 Placement Forcing and Section 6 $F_5$ Branching Obstacle

This module formalizes the Empty Board $F_4$ placement-phase forcing classification (Section
5.3) and the Section 6 ($F_5$ Black Hole Zeckendorf game) branching obstacle of
Cashman, Miller, Shuffleton, and Son, *Black Hole Zeckendorf Games* (`arXiv:2409.10981`), proved
under standard Lean axioms:

1. **Empty Board $F_4$ transition API and Tweedledum–Tweedledee mirroring**:
   `emptyBoardMove_four_iff` and `f4_canForcePlacement_mirror`, establishing that on the
   opponent's turn with reserve `4 * k + r₀`, answering each outermost placement in column $F_1$
   with column $F_3$ and vice versa reduces `4 * k` pieces while adding `k` pieces to both outer
   columns and keeping column $F_2$ empty.
2. **Placement-phase forcing modulo `4`**:
   Complete forcing theorems for both players across all four residue classes `n % 4 = 0, 1, 2, 3`
   (`f4_player1Forces_mod4_zero`, `f4_player2Forces_mod4_zero`, `f4_player1Forces_mod4_one`,
   `f4_player2Forces_mod4_one`, `f4_player1Forces_mod4_two`, `f4_player2Forces_mod4_two`,
   `f4_player1Forces_mod4_three_left`, `f4_player1Forces_mod4_three_right`,
   `f4_player2Forces_mod4_three`), together with the impossibility theorems
   `f4_not_player2Forces_mod4_three_left` and `f4_not_player2Forces_mod4_three_right` showing via
   `canForcePlacement_compatible` that when `n % 4 = 3` Player 2 cannot force a specific one of
   the two candidate boards.
3. **Section 6 (`Future Work`): $F_5$ Black Hole moves and branching game tree**:
   `boardWeight_five`, `blackHoleMove_five_iff`, `f5_eight_forced_option`, `f5_eight_isPPosition`,
   `f5_branching_game_tree`, `f5_add_branch_blackHole_capture`, and
   `f5_merge_branch_preserves_weight`, formalizing the 6-ply convergent diamond from
   `![n, 0, 0, 0]` to `![n - 7, 1, 0, 1]`, the forced `A_1` continuation at `n = 8` certifying
   `![8, 0, 0, 0]` as a P-position, and the additional merge branch `M → ![n - 9, 2, 0, 1]` for
   `9 ≤ n` that prevents immediate capture into the $F_5 = 8$ black hole.

## Main declarations

* `Papers.arxiv_2409_10981.emptyBoardMove_four_iff`,
  `Papers.arxiv_2409_10981.f4_canForcePlacement_mirror`
* `Papers.arxiv_2409_10981.f4_player1Forces_mod4_zero`,
  `Papers.arxiv_2409_10981.f4_player2Forces_mod4_zero`,
  `Papers.arxiv_2409_10981.f4_player1Forces_mod4_one`,
  `Papers.arxiv_2409_10981.f4_player2Forces_mod4_one`,
  `Papers.arxiv_2409_10981.f4_player1Forces_mod4_two`,
  `Papers.arxiv_2409_10981.f4_player2Forces_mod4_two`,
  `Papers.arxiv_2409_10981.f4_player1Forces_mod4_three_left`,
  `Papers.arxiv_2409_10981.f4_player1Forces_mod4_three_right`,
  `Papers.arxiv_2409_10981.f4_player2Forces_mod4_three`,
  `Papers.arxiv_2409_10981.f4_not_player2Forces_mod4_three_left`,
  `Papers.arxiv_2409_10981.f4_not_player2Forces_mod4_three_right`
* `Papers.arxiv_2409_10981.boardWeight_five`,
  `Papers.arxiv_2409_10981.blackHoleMove_five_iff`,
  `Papers.arxiv_2409_10981.f5_eight_forced_option`,
  `Papers.arxiv_2409_10981.f5_eight_isPPosition`,
  `Papers.arxiv_2409_10981.f5_branching_game_tree`,
  `Papers.arxiv_2409_10981.f5_add_branch_blackHole_capture`,
  `Papers.arxiv_2409_10981.f5_merge_branch_preserves_weight`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Section 5.3 placement rules (lines 1412–1414) & Theorem `\label{F4evensplit}`
    (lines 1415–1429) — `emptyBoardMove_four_iff`, `f4_canForcePlacement_mirror`,
    `f4_player1Forces_mod4_zero`,
    `f4_player2Forces_mod4_zero`, `f4_player1Forces_mod4_one`, `f4_player2Forces_mod4_one`,
    `f4_player1Forces_mod4_two`, `f4_player2Forces_mod4_two`, `f4_player1Forces_mod4_three_left`,
    `f4_player1Forces_mod4_three_right`, `f4_player2Forces_mod4_three`,
    `f4_not_player2Forces_mod4_three_left`, `f4_not_player2Forces_mod4_three_right`
  * Section 6 `Future Work` $F_5$ game tree and commentary (lines 1494–1526) —
    `boardWeight_five`, `blackHoleMove_five_iff`, `f5_eight_forced_option`,
    `f5_eight_isPPosition`, `f5_branching_game_tree`, `f5_add_branch_blackHole_capture`,
    `f5_merge_branch_preserves_weight`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

/-! ### Section 5.3: Empty Board $F_4$ move characterization and mirroring -/

/-- Explicit transition characterization for `EmptyBoardMove 4`: either one piece is placed in the
first column ($F_1$, removing `1` from the reserve), one piece is placed in the third column
($F_3$, removing `3` from the reserve), or the reserve is empty (`r = 0`) and a decomposition move
in `BlackHoleMove 4` is performed. -/
theorem emptyBoardMove_four_iff {r : ℕ} {s : Fin 3 → ℕ} {y : ℕ × (Fin 3 → ℕ)} :
    EmptyBoardMove 4 (r, s) y ↔
      (1 ≤ r ∧ y = (r - 1, ![s 0 + 1, s 1, s 2])) ∨
      (3 ≤ r ∧ y = (r - 3, ![s 0, s 1, s 2 + 1])) ∨
      (r = 0 ∧ y.1 = 0 ∧ BlackHoleMove 4 s y.2) := by
  have hf4 : Nat.fib 4 = 3 := rfl
  rw [emptyBoardMove_iff, hf4]
  constructor
  · rintro (⟨_, hr, rfl⟩ | ⟨_, hr, rfl⟩ | ⟨hr0, hy1, hd⟩)
    · refine .inl ⟨hr, Prod.ext rfl (funext fun i ↦ ?_)⟩
      fin_cases i <;> simp
    · refine .inr (.inl ⟨hr, Prod.ext rfl (funext fun i ↦ ?_)⟩)
      fin_cases i <;> simp
    · exact .inr (.inr ⟨hr0, hy1, hd⟩)
  · rintro (⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨hr0, hy1, hd⟩)
    · refine .inl ⟨by decide, hr, Prod.ext rfl (funext fun i ↦ ?_)⟩
      fin_cases i <;> simp
    · refine .inr (.inl ⟨by decide, hr, Prod.ext rfl (funext fun i ↦ ?_)⟩)
      fin_cases i <;> simp
    · exact .inr (.inr ⟨hr0, hy1, hd⟩)

private lemma zero_board_four : (0 : Fin 3 → ℕ) = ![0, 0, 0] := by
  ext i; fin_cases i <;> rfl

private lemma board3_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    ![a₁, b₁, c₁] = ![a₂, b₂, c₂] := by
  subst ha hb hc; rfl

private lemma eb4_placeFirst {r a b c : ℕ} (hr : 1 ≤ r) :
    EmptyBoardMove 4 (r, ![a, b, c]) (r - 1, ![a + 1, b, c]) :=
  emptyBoardMove_four_iff.mpr (.inl ⟨hr, by simp⟩)

private lemma eb4_placeLast {r a b c : ℕ} (hr : 3 ≤ r) :
    EmptyBoardMove 4 (r, ![a, b, c]) (r - 3, ![a, b, c + 1]) :=
  emptyBoardMove_four_iff.mpr (.inr (.inl ⟨hr, by simp⟩))

private lemma eb4_forced_first {r r' a b c : ℕ} {s' : Fin 3 → ℕ}
    (hr1 : 1 ≤ r) (hr3 : r < 3)
    (hmv : EmptyBoardMove 4 (r, ![a, b, c]) (r', s')) :
    r' = r - 1 ∧ s' = ![a + 1, b, c] := by
  rcases emptyBoardMove_four_iff.mp hmv with ⟨_, hy⟩ | ⟨hge3, _⟩ | ⟨hr0, _, _⟩
  · injection hy with hr_eq hs_eq
    exact ⟨hr_eq, hs_eq.trans (by simp)⟩
  · omega
  · omega

private lemma eb4_cases_ge_three {r r' a b c : ℕ} {s' : Fin 3 → ℕ} (hr3 : 3 ≤ r)
    (hmv : EmptyBoardMove 4 (r, ![a, b, c]) (r', s')) :
    (r' = r - 1 ∧ s' = ![a + 1, b, c]) ∨ (r' = r - 3 ∧ s' = ![a, b, c + 1]) := by
  rcases emptyBoardMove_four_iff.mp hmv with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨hr0, _, _⟩
  · injection hy with hr_eq hs_eq
    exact .inl ⟨hr_eq, hs_eq.trans (by simp)⟩
  · injection hy with hr_eq hs_eq
    exact .inr ⟨hr_eq, hs_eq.trans (by simp)⟩
  · omega

/-- Tweedledum–Tweedledee mirroring for the Empty Board $F_4$ placement phase: from reserve
`4 * k + r₀` and board `![a, 0, c]` on the opponent's turn (`myTurn = false`), answering every
$F_1$ placement with $F_3$ and every $F_3$ placement with $F_1$ reduces `k` pairs of moves to
reserve `r₀` and board `![a + k, 0, c + k]` on the opponent's turn. -/
theorem f4_canForcePlacement_mirror {target : Bool → (Fin 3 → ℕ) → Prop} (k r₀ a c : ℕ)
    (hbase : CanForcePlacement 4 target false r₀ ![a + k, 0, c + k]) :
    CanForcePlacement 4 target false (4 * k + r₀) ![a, 0, c] := by
  induction k generalizing a c with
  | zero =>
    have h0 : 4 * 0 + r₀ = r₀ := by omega
    rw [h0, board3_eq (a₂ := a + 0) (by omega) rfl (c₂ := c + 0) (by omega)]
    exact hbase
  | succ k ih =>
    have hbase' : CanForcePlacement 4 target false r₀ ![(a + 1) + k, 0, (c + 1) + k] := by
      rwa [board3_eq (a₂ := a + (k + 1)) (by omega) rfl (c₂ := c + (k + 1)) (by omega)]
    have hnext := ih (a + 1) (c + 1) hbase'
    refine .stepOpp (by decide) (by omega) fun {r' s'} hmv ↦ ?_
    rcases eb4_cases_ge_three (by omega) hmv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .stepSelf (by omega) (eb4_placeLast (by omega)) ?_
      have hr : 4 * (k + 1) + r₀ - 1 - 3 = 4 * k + r₀ := by omega
      rwa [hr]
    · refine .stepSelf (by omega) (eb4_placeFirst (by omega)) ?_
      have hr : 4 * (k + 1) + r₀ - 3 - 1 = 4 * k + r₀ := by omega
      rwa [hr]

private lemma f4_canForcePlacement_rem_one {target : Bool → (Fin 3 → ℕ) → Prop} {a c : ℕ}
    (ht : target false ![a + 1, 0, c]) :
    CanForcePlacement 4 target false 1 ![a, 0, c] := by
  refine .stepOpp (by decide) (by decide) fun {r' s'} hmv ↦ ?_
  obtain ⟨hr', hs'⟩ := eb4_forced_first (by decide) (by decide) hmv
  subst hr' hs'
  exact .done ht

private lemma f4_canForcePlacement_rem_two {target : Bool → (Fin 3 → ℕ) → Prop} {a c : ℕ}
    (ht : target true ![a + 2, 0, c]) :
    CanForcePlacement 4 target false 2 ![a, 0, c] := by
  refine .stepOpp (by decide) (by decide) fun {r' s'} hmv ↦ ?_
  obtain ⟨hr', hs'⟩ := eb4_forced_first (by decide) (by decide) hmv
  subst hr' hs'
  exact .stepSelf (by decide) (eb4_placeFirst (by decide)) (.done ht)

/-! ### Section 5.3: Placement-phase forcing modulo `4` -/

/-- When `0 < n` and `n % 4 = 0`, Player 1 can open in column $F_3$ and mirror Player 2 so that
Player 2 is forced to place the final piece into `![n / 4, 0, n / 4]`. -/
theorem f4_player1Forces_mod4_zero {n : ℕ} (hn : 0 < n) (hmod : n % 4 = 0) :
    Player1ForcesBoard 4 n (fun b s ↦ b = false ∧ s = ![n / 4, 0, n / 4]) := by
  rw [player1ForcesBoard_def, zero_board_four]
  refine .stepSelf hn (eb4_placeLast (by omega)) ?_
  have hr : n - 3 = 4 * (n / 4 - 1) + 1 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror (n / 4 - 1) 1 0 1 ?_
  exact f4_canForcePlacement_rem_one ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 0`, Player 2 can mirror every placement of Player 1 so that Player 2 places the
final piece into `![n / 4, 0, n / 4]`. -/
theorem f4_player2Forces_mod4_zero {n : ℕ} (hmod : n % 4 = 0) :
    Player2ForcesBoard 4 n (fun b s ↦ b = true ∧ s = ![n / 4, 0, n / 4]) := by
  rw [player2ForcesBoard_def, zero_board_four]
  have hr : n = 4 * (n / 4) + 0 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror (n / 4) 0 0 0 ?_
  exact .done ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 1`, Player 1 can open in column $F_1$ and mirror Player 2 so that Player 1
places the final piece into `![(n - 1) / 4 + 1, 0, (n - 1) / 4]`. -/
theorem f4_player1Forces_mod4_one {n : ℕ} (hmod : n % 4 = 1) :
    Player1ForcesBoard 4 n (fun b s ↦ b = true ∧ s = ![(n - 1) / 4 + 1, 0, (n - 1) / 4]) := by
  rw [player1ForcesBoard_def, zero_board_four]
  refine .stepSelf (by omega) (eb4_placeFirst (by omega)) ?_
  have hr : n - 1 = 4 * ((n - 1) / 4) + 0 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror ((n - 1) / 4) 0 1 0 ?_
  exact .done ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 1`, Player 2 can mirror Player 1 down to `1` remaining piece, forcing Player 1
to place the final piece into `![(n - 1) / 4 + 1, 0, (n - 1) / 4]`. -/
theorem f4_player2Forces_mod4_one {n : ℕ} (hmod : n % 4 = 1) :
    Player2ForcesBoard 4 n (fun b s ↦ b = false ∧ s = ![(n - 1) / 4 + 1, 0, (n - 1) / 4]) := by
  rw [player2ForcesBoard_def, zero_board_four]
  have hr : n = 4 * ((n - 1) / 4) + 1 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror ((n - 1) / 4) 1 0 0 ?_
  exact f4_canForcePlacement_rem_one ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 2`, Player 1 can open in column $F_1$ and mirror Player 2 down to `1` remaining
piece, forcing Player 2 to place the final piece into `![(n - 2) / 4 + 2, 0, (n - 2) / 4]`. -/
theorem f4_player1Forces_mod4_two {n : ℕ} (hmod : n % 4 = 2) :
    Player1ForcesBoard 4 n (fun b s ↦ b = false ∧ s = ![(n - 2) / 4 + 2, 0, (n - 2) / 4]) := by
  rw [player1ForcesBoard_def, zero_board_four]
  refine .stepSelf (by omega) (eb4_placeFirst (by omega)) ?_
  have hr : n - 1 = 4 * ((n - 2) / 4) + 1 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror ((n - 2) / 4) 1 1 0 ?_
  exact f4_canForcePlacement_rem_one ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 2`, Player 2 can mirror Player 1 down to `2` remaining pieces, after which both
remaining pieces must be placed in column $F_1$ so that Player 2 places the final piece into
`![(n - 2) / 4 + 2, 0, (n - 2) / 4]`. -/
theorem f4_player2Forces_mod4_two {n : ℕ} (hmod : n % 4 = 2) :
    Player2ForcesBoard 4 n (fun b s ↦ b = true ∧ s = ![(n - 2) / 4 + 2, 0, (n - 2) / 4]) := by
  rw [player2ForcesBoard_def, zero_board_four]
  have hr : n = 4 * ((n - 2) / 4) + 2 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror ((n - 2) / 4) 2 0 0 ?_
  exact f4_canForcePlacement_rem_two ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 3`, Player 1 can open in column $F_1$ and mirror Player 2 down to `2` remaining
pieces so that Player 1 places the final piece into `![(n - 3) / 4 + 3, 0, (n - 3) / 4]`. -/
theorem f4_player1Forces_mod4_three_left {n : ℕ} (hmod : n % 4 = 3) :
    Player1ForcesBoard 4 n (fun b s ↦ b = true ∧ s = ![(n - 3) / 4 + 3, 0, (n - 3) / 4]) := by
  rw [player1ForcesBoard_def, zero_board_four]
  refine .stepSelf (by omega) (eb4_placeFirst (by omega)) ?_
  have hr : n - 1 = 4 * ((n - 3) / 4) + 2 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror ((n - 3) / 4) 2 1 0 ?_
  exact f4_canForcePlacement_rem_two ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 3`, Player 1 can alternatively open in column $F_3$ and mirror Player 2 so that
Player 1 places the final piece into `![(n - 3) / 4, 0, (n - 3) / 4 + 1]`. -/
theorem f4_player1Forces_mod4_three_right {n : ℕ} (hmod : n % 4 = 3) :
    Player1ForcesBoard 4 n (fun b s ↦ b = true ∧ s = ![(n - 3) / 4, 0, (n - 3) / 4 + 1]) := by
  rw [player1ForcesBoard_def, zero_board_four]
  refine .stepSelf (by omega) (eb4_placeLast (by omega)) ?_
  have hr : n - 3 = 4 * ((n - 3) / 4) + 0 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror ((n - 3) / 4) 0 0 1 ?_
  exact .done ⟨rfl, board3_eq (by omega) rfl (by omega)⟩

/-- When `n % 4 = 3`, Player 2 can mirror Player 1 down to `3` remaining pieces, forcing Player 1
to place the final piece into either `![(n - 3) / 4 + 3, 0, (n - 3) / 4]` or
`![(n - 3) / 4, 0, (n - 3) / 4 + 1]`. -/
theorem f4_player2Forces_mod4_three {n : ℕ} (hmod : n % 4 = 3) :
    Player2ForcesBoard 4 n (fun b s ↦ b = false ∧
      (s = ![(n - 3) / 4 + 3, 0, (n - 3) / 4] ∨ s = ![(n - 3) / 4, 0, (n - 3) / 4 + 1])) := by
  rw [player2ForcesBoard_def, zero_board_four]
  have hr : n = 4 * ((n - 3) / 4) + 3 := by omega
  rw [hr]
  refine f4_canForcePlacement_mirror ((n - 3) / 4) 3 0 0 ?_
  refine .stepOpp (by decide) (by decide) fun {r' s'} hmv ↦ ?_
  rcases eb4_cases_ge_three (by decide) hmv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine .stepSelf (by decide) (eb4_placeFirst (by decide)) ?_
    exact f4_canForcePlacement_rem_one
      ⟨rfl, .inl (board3_eq (by omega) rfl (by omega))⟩
  · exact .done ⟨rfl, .inr (board3_eq (by omega) rfl (by omega))⟩

/-- When `n % 4 = 3`, Player 2 cannot force the single board `![(n - 3) / 4 + 3, 0, (n - 3) / 4]`,
because Player 1 can force `![(n - 3) / 4, 0, (n - 3) / 4 + 1]`. -/
theorem f4_not_player2Forces_mod4_three_left {n : ℕ} (hmod : n % 4 = 3) :
    ¬ Player2ForcesBoard 4 n (fun _ s ↦ s = ![(n - 3) / 4 + 3, 0, (n - 3) / 4]) := by
  intro h2
  have h1 := f4_player1Forces_mod4_three_right hmod
  rw [player1ForcesBoard_def] at h1
  rw [player2ForcesBoard_def] at h2
  obtain ⟨_, s_end, ⟨_, rfl⟩, hs2⟩ := canForcePlacement_compatible h1 h2
  have h0 := congr_fun hs2 0
  simp only [Matrix.cons_val_zero] at h0
  omega

/-- When `n % 4 = 3`, Player 2 cannot force the single board `![(n - 3) / 4, 0, (n - 3) / 4 + 1]`,
because Player 1 can force `![(n - 3) / 4 + 3, 0, (n - 3) / 4]`. -/
theorem f4_not_player2Forces_mod4_three_right {n : ℕ} (hmod : n % 4 = 3) :
    ¬ Player2ForcesBoard 4 n (fun _ s ↦ s = ![(n - 3) / 4, 0, (n - 3) / 4 + 1]) := by
  intro h2
  have h1 := f4_player1Forces_mod4_three_left hmod
  rw [player1ForcesBoard_def] at h1
  rw [player2ForcesBoard_def] at h2
  obtain ⟨_, s_end, ⟨_, rfl⟩, hs2⟩ := canForcePlacement_compatible h1 h2
  have h0 := congr_fun hs2 0
  simp only [Matrix.cons_val_zero] at h0
  omega

/-! ### Section 6 (`Future Work`): $F_5$ Black Hole moves and branching game tree -/

/-- Fibonacci weight of a 4-column $F_5$ Black Hole Zeckendorf board `![a, b, c, d]`, with column
weights `1, 2, 3, 5` ($F_1, F_2, F_3, F_4$) and black hole at $F_5 = 8$. -/
@[simp] theorem boardWeight_five (a b c d : ℕ) :
    boardWeight 5 ![a, b, c, d] = a + 2 * b + 3 * c + 5 * d := by
  rw [boardWeight_def, Fin.sum_univ_four]
  have hf2 : Nat.fib 2 = 1 := rfl
  have hf3 : Nat.fib 3 = 2 := rfl
  have hf4 : Nat.fib 4 = 3 := rfl
  have hf5 : Nat.fib 5 = 5 := rfl
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, zero_add, hf2, mul_one,
    Matrix.cons_val_one, Fin.val_one, Nat.reduceAdd, hf3,
    Matrix.cons_val_two, Fin.val_two, hf4, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  change a + b * 2 + c * 3 + d * Nat.fib (3 + 2) = a + 2 * b + 3 * c + 5 * d
  rw [hf5]
  omega

/-- Explicit 7-move characterization (`M`, `A_1`, `A_2`, `A_3`, `S_2`, `S_3`, `S_4`) for the $F_5$
Black Hole Zeckendorf decomposition game (`m = 5`), where `A_3` and `S_4` send an output piece of
weight `8` into the $F_5$ black hole. -/
theorem blackHoleMove_five_iff {a b c d : ℕ} {s' : Fin 4 → ℕ} :
    BlackHoleMove 5 ![a, b, c, d] s' ↔
      (2 ≤ a ∧ s' = ![a - 2, b + 1, c, d]) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ s' = ![a - 1, b - 1, c + 1, d]) ∨
      (1 ≤ b ∧ 1 ≤ c ∧ s' = ![a, b - 1, c - 1, d + 1]) ∨
      (1 ≤ c ∧ 1 ≤ d ∧ s' = ![a, b, c - 1, d - 1]) ∨
      (2 ≤ b ∧ s' = ![a + 1, b - 2, c + 1, d]) ∨
      (2 ≤ c ∧ s' = ![a + 1, b, c - 2, d + 1]) ∨
      (2 ≤ d ∧ s' = ![a, b + 1, c, d - 2]) := by
  rw [blackHoleMove_iff]
  constructor
  · rintro (⟨r, _, hs, rfl⟩ | ⟨r, i, hi, hs, rfl⟩ | ⟨r, _, hs, rfl⟩ | ⟨r, k, hk, hs, rfl⟩)
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1
      have h2 := congr_fun hs 2; have h3 := congr_fun hs 3
      simp only [Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, colPiece_apply,
        Fin.val_zero, ↓reduceIte, smul_eq_mul, mul_one, Matrix.cons_val_one, Fin.val_one,
        one_ne_zero, mul_zero, add_zero, Matrix.cons_val_two, Fin.val_two, OfNat.ofNat_ne_zero,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2 h3
      have h3v : (3 : Fin 4).1 = 3 := rfl
      simp only [h3v, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, add_zero] at h3
      refine .inl ⟨by omega, funext fun j ↦ ?_⟩
      fin_cases j <;> simp <;> omega
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1
      have h2 := congr_fun hs 2; have h3 := congr_fun hs 3
      have h3v : (3 : Fin 4).1 = 3 := rfl
      rcases i with _ | _ | _ | i
      · simp only [Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, colPiece_apply, Fin.val_zero,
          ↓reduceIte, zero_add, one_ne_zero, add_zero, Matrix.cons_val_one, Fin.val_one,
          Matrix.cons_val_two, Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, h3v] at h0 h1 h2 h3
        refine .inr (.inl ⟨by omega, by omega, funext fun j ↦ ?_⟩)
        fin_cases j <;> simp <;> omega
      · simp only [Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, colPiece_apply, Fin.val_zero,
          zero_ne_one, ↓reduceIte, Nat.reduceAdd, OfNat.zero_ne_ofNat, add_zero,
          Matrix.cons_val_one, Fin.val_one, Nat.reduceEqDiff, Matrix.cons_val_two,
          Fin.val_two, zero_add, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
          h3v] at h0 h1 h2 h3
        refine .inr (.inr (.inl ⟨by omega, by omega, funext fun j ↦ ?_⟩))
        fin_cases j <;> simp <;> omega
      · simp only [Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, colPiece_apply, Fin.val_zero,
          OfNat.zero_ne_ofNat, ↓reduceIte, Nat.reduceAdd, add_zero, Matrix.cons_val_one,
          Fin.val_one, Nat.reduceEqDiff, Matrix.cons_val_two, Fin.val_two, Matrix.cons_val_three,
          Matrix.tail_cons, Matrix.head_cons, h3v, zero_add] at h0 h1 h2 h3
        refine .inr (.inr (.inr (.inl ⟨by omega, by omega, funext fun j ↦ ?_⟩)))
        fin_cases j <;> simp <;> omega
      · omega
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1
      have h2 := congr_fun hs 2; have h3 := congr_fun hs 3
      have h3v : (3 : Fin 4).1 = 3 := rfl
      simp only [Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, colPiece_apply,
        Fin.val_zero, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
        Matrix.cons_val_one, Fin.val_one, mul_one, Matrix.cons_val_two, Fin.val_two,
        Nat.reduceEqDiff, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
        h3v] at h0 h1 h2 h3
      refine .inr (.inr (.inr (.inr (.inl ⟨by omega, funext fun j ↦ ?_⟩))))
      fin_cases j <;> simp <;> omega
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1
      have h2 := congr_fun hs 2; have h3 := congr_fun hs 3
      have h3v : (3 : Fin 4).1 = 3 := rfl
      rcases k with _ | _ | k
      · simp only [Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, colPiece_apply,
          Fin.val_zero, zero_add, OfNat.zero_ne_ofNat, ↓reduceIte, smul_eq_mul, mul_zero,
          add_zero, Matrix.cons_val_one, Fin.val_one, Nat.reduceEqDiff, Matrix.cons_val_two,
          Fin.val_two, mul_one, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
          h3v] at h0 h1 h2 h3
        refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, funext fun j ↦ ?_⟩)))))
        fin_cases j <;> simp <;> omega
      · simp only [Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, colPiece_apply,
          Fin.val_zero, Nat.reduceAdd, OfNat.zero_ne_ofNat, ↓reduceIte, smul_eq_mul, mul_zero,
          add_zero, Matrix.cons_val_one, Fin.val_one, Nat.reduceEqDiff, Matrix.cons_val_two,
          Fin.val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, h3v,
          mul_one] at h0 h1 h2 h3
        refine .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, funext fun j ↦ ?_⟩)))))
        fin_cases j <;> simp <;> omega
      · omega
  · rintro (⟨ha, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨hb, hc, rfl⟩ | ⟨hc, hd, rfl⟩ |
        ⟨hb, rfl⟩ | ⟨hc, rfl⟩ | ⟨hd, rfl⟩)
    · refine .inl ⟨![a - 2, b, c, d], by decide, ?_, by ext j; fin_cases j <;> simp⟩
      ext j; fin_cases j <;> simp; omega
    · refine .inr (.inl ⟨![a - 1, b - 1, c, d], 0, by decide, ?_, by ext j; fin_cases j <;> simp⟩)
      ext j; fin_cases j <;> simp <;> omega
    · refine .inr (.inl ⟨![a, b - 1, c - 1, d], 1, by decide, ?_, by ext j; fin_cases j <;> simp⟩)
      ext j; fin_cases j <;> simp <;> omega
    · refine .inr (.inl ⟨![a, b, c - 1, d - 1], 2, by decide, ?_, by ext j; fin_cases j <;> simp⟩)
      ext j; fin_cases j <;> simp <;> omega
    · refine .inr (.inr (.inl ⟨![a, b - 2, c, d], by decide, ?_, by ext j; fin_cases j <;> simp⟩))
      ext j; fin_cases j <;> simp; omega
    · refine .inr (.inr (.inr
        ⟨![a, b, c - 2, d], 0, by decide, ?_, by ext j; fin_cases j <;> simp⟩))
      ext j; fin_cases j <;> simp; omega
    · refine .inr (.inr (.inr
        ⟨![a, b, c, d - 2], 1, by decide, ?_, by ext j; fin_cases j <;> simp⟩))
      ext j; fin_cases j <;> simp; omega

/-- At `n = 8`, the convergent 6-ply node `![1, 1, 0, 1]` of the $F_5$ Black Hole Zeckendorf game
has no merge option `M` (`1 < 2`) and no `S_4` option (`1 < 2`), forcing `A_1 → ![0, 0, 1, 1]` as
the unique legal continuation. -/
theorem f5_eight_forced_option {s' : Fin 4 → ℕ} :
    BlackHoleMove 5 ![1, 1, 0, 1] s' ↔ s' = ![0, 0, 1, 1] := by
  rw [blackHoleMove_five_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, rfl⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · rfl
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro rfl
    exact .inr (.inl ⟨by decide, by decide, rfl⟩)

/-- From any board `![k, 0, 1, 1]` on the `A_1` branch of the $F_5$ Black Hole game, the
black-hole addition move `A_3` immediately sends one piece of weight `8` into the $F_5$ black
hole, leaving `![k, 0, 0, 0]`. -/
theorem f5_add_branch_blackHole_capture (k : ℕ) :
    BlackHoleMove 5 ![k, 0, 1, 1] ![k, 0, 0, 0] ∧
      boardWeight 5 ![k, 0, 1, 1] = boardWeight 5 ![k, 0, 0, 0] + 8 := by
  refine ⟨blackHoleMove_five_iff.mpr (.inr (.inr (.inr (.inl ⟨by decide, by decide, rfl⟩)))), ?_⟩
  simp only [boardWeight_five]

/-- From any board `![k, 2, 0, 1]` on the merge branch `M` of the $F_5$ Black Hole game, neither
black-hole move (`A_3` or `S_4`) is available, so every legal reply preserves `boardWeight 5` and
cannot send a piece into the $F_5$ black hole on that turn. -/
theorem f5_merge_branch_preserves_weight (k : ℕ) {s' : Fin 4 → ℕ}
    (hmv : BlackHoleMove 5 ![k, 2, 0, 1] s') :
    boardWeight 5 s' = boardWeight 5 ![k, 2, 0, 1] := by
  rcases blackHoleMove_five_iff.mp hmv with
      ⟨hk, rfl⟩ | ⟨hk, _, rfl⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨_, rfl⟩ | ⟨hc, _⟩ | ⟨hd, _⟩
  · simp only [boardWeight_five]; omega
  · simp only [boardWeight_five]; omega
  · omega
  · omega
  · simp only [boardWeight_five]
  · omega
  · omega

/-- Complete formalization of the $F_5$ Black Hole Zeckendorf game tree for `9 ≤ n`: starting from
`![n, 0, 0, 0]`, four moves reach `![n - 6, 0, 2, 0]`, from which both the `(S_3, M)` path via
`![n - 5, 0, 0, 1]` and the `(M, S_3)` path via `![n - 8, 1, 2, 0]` reconverge at
`![n - 7, 1, 0, 1]`, where the active player has two distinct legal options: `A_1` to
`![n - 8, 0, 1, 1]` and `M` to `![n - 9, 2, 0, 1]`. -/
theorem f5_branching_game_tree {n : ℕ} (hn : 9 ≤ n) :
    BlackHoleMove 5 ![n, 0, 0, 0] ![n - 2, 1, 0, 0] ∧
    BlackHoleMove 5 ![n - 2, 1, 0, 0] ![n - 3, 0, 1, 0] ∧
    BlackHoleMove 5 ![n - 3, 0, 1, 0] ![n - 5, 1, 1, 0] ∧
    BlackHoleMove 5 ![n - 5, 1, 1, 0] ![n - 6, 0, 2, 0] ∧
    (BlackHoleMove 5 ![n - 6, 0, 2, 0] ![n - 5, 0, 0, 1] ∧
      BlackHoleMove 5 ![n - 5, 0, 0, 1] ![n - 7, 1, 0, 1]) ∧
    (BlackHoleMove 5 ![n - 6, 0, 2, 0] ![n - 8, 1, 2, 0] ∧
      BlackHoleMove 5 ![n - 8, 1, 2, 0] ![n - 7, 1, 0, 1]) ∧
    (∀ s' : Fin 4 → ℕ, BlackHoleMove 5 ![n - 7, 1, 0, 1] s' ↔
      s' = ![n - 8, 0, 1, 1] ∨ s' = ![n - 9, 2, 0, 1]) ∧
    ![n - 8, 0, 1, 1] ≠ ![n - 9, 2, 0, 1] := by
  have b4_eq : ∀ {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ},
      a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ → ![a₁, b₁, c₁, d₁] = ![a₂, b₂, c₂, d₂] := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact blackHoleMove_five_iff.mpr (.inl ⟨by omega, rfl⟩)
  · exact blackHoleMove_five_iff.mpr
      (.inr (.inl ⟨by omega, by decide, b4_eq (by omega) rfl rfl rfl⟩))
  · exact blackHoleMove_five_iff.mpr (.inl ⟨by omega, b4_eq (by omega) rfl rfl rfl⟩)
  · exact blackHoleMove_five_iff.mpr
      (.inr (.inl ⟨by omega, by decide, b4_eq (by omega) rfl rfl rfl⟩))
  · exact blackHoleMove_five_iff.mpr
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨by decide, b4_eq (by omega) rfl rfl rfl⟩))))))
  · exact blackHoleMove_five_iff.mpr (.inl ⟨by omega, b4_eq (by omega) rfl rfl rfl⟩)
  · exact blackHoleMove_five_iff.mpr (.inl ⟨by omega, b4_eq (by omega) rfl rfl rfl⟩)
  · exact blackHoleMove_five_iff.mpr
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨by decide, b4_eq (by omega) rfl rfl rfl⟩))))))
  · intro s'
    rw [blackHoleMove_five_iff]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact .inr (b4_eq (by omega) rfl rfl rfl)
      · exact .inl (b4_eq (by omega) rfl rfl rfl)
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro (rfl | rfl)
      · exact .inr (.inl ⟨by omega, by decide, b4_eq (by omega) rfl rfl rfl⟩)
      · exact .inl ⟨by omega, b4_eq (by omega) rfl rfl rfl⟩
  · intro heq
    have h1 := congr_fun heq 1
    simp at h1

/-- At `n = 8` (`![8, 0, 0, 0]`), because the merge branch `M` at `![1, 1, 0, 1]` is unavailable,
the second player wins the $F_5$ Black Hole Zeckendorf game by following the convergent 8-ply tree
down to `![0, 0, 0, 0]`. -/
theorem f5_eight_isPPosition :
    (blackHoleDigraph 5).IsPPosition (blackHoleDigraph_wellFounded_flip 5) ![8, 0, 0, 0] := by
  have hP0000 : (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![0, 0, 0, 0] := by
    rw [Digraph.isPPosition_iff]
    intro s' hs'
    rcases blackHoleMove_five_iff.mp hs' with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hN0011 : ¬ (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![0, 0, 1, 1] :=
    Digraph.isNPosition_iff_not_isPPosition.mp
      (Digraph.isNPosition_iff.mpr ⟨![0, 0, 0, 0], (f5_add_branch_blackHole_capture 0).1, hP0000⟩)
  have hP1101 : (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![1, 1, 0, 1] := by
    rw [Digraph.isPPosition_iff]
    intro s' hs'
    rw [blackHoleDigraph_adj, f5_eight_forced_option] at hs'
    subst hs'; exact hN0011
  have hN3001 : ¬ (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![3, 0, 0, 1] :=
    Digraph.isNPosition_iff_not_isPPosition.mp (Digraph.isNPosition_iff.mpr
      ⟨![1, 1, 0, 1], blackHoleMove_five_iff.mpr (.inl ⟨by decide, rfl⟩), hP1101⟩)
  have hN0120 : ¬ (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![0, 1, 2, 0] :=
    Digraph.isNPosition_iff_not_isPPosition.mp (Digraph.isNPosition_iff.mpr ⟨![1, 1, 0, 1],
      blackHoleMove_five_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by decide, rfl⟩)))))),
      hP1101⟩)
  have hP2020 : (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![2, 0, 2, 0] := by
    rw [Digraph.isPPosition_iff]
    intro s' hs'
    rcases blackHoleMove_five_iff.mp hs' with
        ⟨_, rfl⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · exact hN0120
    · omega
    · omega
    · omega
    · omega
    · exact hN3001
    · omega
  have hN3110 : ¬ (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![3, 1, 1, 0] :=
    Digraph.isNPosition_iff_not_isPPosition.mp (Digraph.isNPosition_iff.mpr ⟨![2, 0, 2, 0],
      blackHoleMove_five_iff.mpr (.inr (.inl ⟨by decide, by decide, rfl⟩)), hP2020⟩)
  have hP5010 : (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![5, 0, 1, 0] := by
    rw [Digraph.isPPosition_iff]
    intro s' hs'
    rcases blackHoleMove_five_iff.mp hs' with
        ⟨_, rfl⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hN3110
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  have hN6100 : ¬ (blackHoleDigraph 5).IsPPosition
      (blackHoleDigraph_wellFounded_flip 5) ![6, 1, 0, 0] :=
    Digraph.isNPosition_iff_not_isPPosition.mp (Digraph.isNPosition_iff.mpr ⟨![5, 0, 1, 0],
      blackHoleMove_five_iff.mpr (.inr (.inl ⟨by decide, by decide, rfl⟩)), hP5010⟩)
  rw [Digraph.isPPosition_iff]
  intro s' hs'
  rcases blackHoleMove_five_iff.mp hs' with
      ⟨_, rfl⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact hN6100
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

end Papers.arxiv_2409_10981
