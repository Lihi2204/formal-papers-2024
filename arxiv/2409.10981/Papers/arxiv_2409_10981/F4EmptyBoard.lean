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

public import Papers.arxiv_2409_10981.F3BlackHole
public import Papers.arxiv_2409_10981.F4General
public import Papers.arxiv_2409_10981.F4Placement

/-!
# Section 5.3 Main Theorem: Complete Empty Board $F_4$ Classification & Constructive Strategies

This module formalizes the complete classification of winning players for the Empty Board $F_4$
Black Hole Zeckendorf game across all $n \in \mathbb{N}$ (Section 5.3, Theorem 5.19), explicit
computable two-phase winning strategies on `emptyBoardDigraph 4`,
and concrete intended-domain non-vacuity checks for both $F_3$ and $F_4$ games in Cashman,
Miller, Shuffleton, and Son, *Black Hole Zeckendorf Games* (`arXiv:2409.10981`), proved under
standard Lean axioms:

1. **Modular Empty Board $F_4$ case analysis (Theorem 5.19)**:
   arithmetic evaluations of `F4BZeroPTable` on the forced setups of Theorem 5.18
   (`f4_table_diag_iff`, `f4_table_plusOne_iff`, `f4_table_plusTwo_iff`,
   `f4_table_mod4_three_left`, `f4_table_mod4_three_right`), per-residue classifications
   (`f4_emptyBoard_mod4_zero_player2Wins_iff`, `f4_emptyBoard_mod4_one_player1Wins_iff`,
   `f4_emptyBoard_mod4_two_player2Wins_iff`, `f4_emptyBoard_mod4_three_player1Wins_iff`), and the
   full modulo-16 biconditionals `f4_emptyBoard_player2Wins_iff` and
   `f4_emptyBoard_player1Wins_iff` with exact sporadic exceptions `n ∈ {2, 17, 32, 47}`.
2. **Explicit computable two-phase strategies on `emptyBoardDigraph 4`**:
   `f4EmptyReply`, `f4EmptyInvariant`, `f4EmptyReply_step`, `f4EmptyPlayer2StrategyAux`,
   `f4_emptyBoard_player2Strategy`, and `f4_emptyBoard_player1Strategy`, composing
   Tweedledum–Tweedledee placement replies with `f4BZeroOpening` and `f4PReply`.
3. **Intended-domain non-vacuity witnesses**:
   concrete instantiated strategy certificates and winner verifications for all four sporadic
   exceptions (`n = 2, 17, 32, 47`), generic infinite-family instances (`n = 15, 16, 20, 31`),
   and non-degenerate boards in `blackHoleDigraph 3` and `blackHoleDigraph 4`.

## Main declarations

* `Papers.arxiv_2409_10981.f4_emptyBoard_mod4_zero_player2Wins_iff`,
  `Papers.arxiv_2409_10981.f4_emptyBoard_mod4_one_player1Wins_iff`,
  `Papers.arxiv_2409_10981.f4_emptyBoard_mod4_two_player2Wins_iff`,
  `Papers.arxiv_2409_10981.f4_emptyBoard_mod4_three_player1Wins_iff`
* `Papers.arxiv_2409_10981.f4_emptyBoard_player2Wins_iff`,
  `Papers.arxiv_2409_10981.f4_emptyBoard_player1Wins_iff`
* `Papers.arxiv_2409_10981.f4EmptyReply`, `Papers.arxiv_2409_10981.f4EmptyInvariant`,
  `Papers.arxiv_2409_10981.f4EmptyReply_step`,
  `Papers.arxiv_2409_10981.f4_emptyBoard_player2Strategy`,
  `Papers.arxiv_2409_10981.f4_emptyBoard_player1Strategy`
* `Papers.arxiv_2409_10981.f4_emptyBoard_sporadic_exceptions_verified`,
  `Papers.arxiv_2409_10981.f4_emptyBoard_generic_instances_verified`,
  `Papers.arxiv_2409_10981.f3_f4_nondegenerate_board_witnesses`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Section 5.3, Theorem 5.19 (`\label{thm:win04}`, lines 1432–1492) & Section 1.2.3 summary
    (line 124) — `f4_emptyBoard_mod4_zero_player2Wins_iff`,
    `f4_emptyBoard_mod4_one_player1Wins_iff`, `f4_emptyBoard_mod4_two_player2Wins_iff`,
    `f4_emptyBoard_mod4_three_player1Wins_iff`, `f4_emptyBoard_player2Wins_iff`,
    `f4_emptyBoard_player1Wins_iff`, `f4_emptyBoard_player2Strategy`,
    `f4_emptyBoard_player1Strategy`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

/-! ### Arithmetic evaluations of `F4BZeroPTable` on forced Empty Board setups -/

/-- On diagonal boards `![m, 0, m]` (arising when `n = 4 * m`), `F4BZeroPTable m m` holds if and
only if `(m % 4 = 0 ∨ m % 4 = 1) ∧ m ≠ 8`. -/
theorem f4_table_diag_iff (m : ℕ) :
    F4BZeroPTable m m ↔ (m % 4 = 0 ∨ m % 4 = 1) ∧ m ≠ 8 := by
  rw [f4BZeroPTable_def]
  omega

/-- On boards `![m + 1, 0, m]` (arising when `n = 4 * m + 1`), `F4BZeroPTable (m + 1) m` holds if
and only if `(m % 4 = 0 ∨ m % 4 = 1) ∧ m ≠ 4`. -/
theorem f4_table_plusOne_iff (m : ℕ) :
    F4BZeroPTable (m + 1) m ↔ (m % 4 = 0 ∨ m % 4 = 1) ∧ m ≠ 4 := by
  rw [f4BZeroPTable_def]
  omega

/-- On boards `![m + 2, 0, m]` (arising when `n = 4 * m + 2`), `F4BZeroPTable (m + 2) m` holds if
and only if `(m % 4 = 0 ∨ m % 4 = 1) ∧ m ≠ 0`. -/
theorem f4_table_plusTwo_iff (m : ℕ) :
    F4BZeroPTable (m + 2) m ↔ (m % 4 = 0 ∨ m % 4 = 1) ∧ m ≠ 0 := by
  rw [f4BZeroPTable_def]
  omega

/-- On left candidate boards `![m + 3, 0, m]` (arising when `n = 4 * m + 3`),
`F4BZeroPTable (m + 3) m` holds if and only if `m % 4 = 0 ∨ m % 4 = 1`. -/
theorem f4_table_mod4_three_left (m : ℕ) :
    F4BZeroPTable (m + 3) m ↔ m % 4 = 0 ∨ m % 4 = 1 := by
  rw [f4BZeroPTable_def]
  omega

/-- On right candidate boards `![m, 0, m + 1]` (arising when `n = 4 * m + 3`), when `m % 4 = 2` it
never satisfies `F4BZeroPTable`, and when `m % 4 = 3` it satisfies `F4BZeroPTable` if and only if
`m ≠ 11`. -/
theorem f4_table_mod4_three_right (m : ℕ) :
    (m % 4 = 2 → ¬ F4BZeroPTable m (m + 1)) ∧
    (m % 4 = 3 → (F4BZeroPTable m (m + 1) ↔ m ≠ 11)) := by
  rw [f4BZeroPTable_def]
  omega

/-! ### Theorem 5.19: Per-residue and complete modulo-16 Empty Board $F_4$ classifications -/

/-- For `n % 4 = 0`, Player 2 wins the Empty Board $F_4$ game if and only if
`(n % 16 = 0 ∨ n % 16 = 4) ∧ n ≠ 32`. -/
theorem f4_emptyBoard_mod4_zero_player2Wins_iff {n : ℕ} (hmod : n % 4 = 0) :
    Player2WinsEmptyBoard 4 n ↔ (n % 16 = 0 ∨ n % 16 = 4) ∧ n ≠ 32 := by
  have htable : F4BZeroPTable (n / 4) (n / 4) ↔ (n % 16 = 0 ∨ n % 16 = 4) ∧ n ≠ 32 := by
    rw [f4_table_diag_iff]; omega
  constructor
  · intro h2
    by_contra hnot
    have hn0 : 0 < n := by omega
    have hN : ¬ F4BZeroPTable (n / 4) (n / 4) := htable.not.mpr hnot
    have h1 : Player1WinsEmptyBoard 4 n :=
      (f4_player1Forces_mod4_zero hn0 hmod).player1Wins fun b s ⟨hb, hs⟩ ↦ by
        subst hb hs
        exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ (f4_bZero_isNPosition_iff _ _).mpr hN⟩
    exact (player1WinsEmptyBoard_iff_not_player2Wins 4 n).mp h1 h2
  · intro hcond
    have hP : F4BZeroPTable (n / 4) (n / 4) := htable.mpr hcond
    exact (f4_player2Forces_mod4_zero hmod).player2Wins fun b s ⟨hb, hs⟩ ↦ by
      subst hb hs
      exact ⟨fun _ ↦ (f4_bZero_isPPosition_iff _ _).mpr hP, fun h ↦ Bool.noConfusion h⟩

/-- For `n % 4 = 1`, Player 1 wins the Empty Board $F_4$ game if and only if
`(n % 16 = 1 ∨ n % 16 = 5) ∧ n ≠ 17`. -/
theorem f4_emptyBoard_mod4_one_player1Wins_iff {n : ℕ} (hmod : n % 4 = 1) :
    Player1WinsEmptyBoard 4 n ↔ (n % 16 = 1 ∨ n % 16 = 5) ∧ n ≠ 17 := by
  have htable : F4BZeroPTable ((n - 1) / 4 + 1) ((n - 1) / 4) ↔
      (n % 16 = 1 ∨ n % 16 = 5) ∧ n ≠ 17 := by
    rw [f4_table_plusOne_iff]; omega
  constructor
  · intro h1
    by_contra hnot
    have hN : ¬ F4BZeroPTable ((n - 1) / 4 + 1) ((n - 1) / 4) := htable.not.mpr hnot
    have h2 : Player2WinsEmptyBoard 4 n :=
      (f4_player2Forces_mod4_one hmod).player2Wins fun b s ⟨hb, hs⟩ ↦ by
        subst hb hs
        exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ (f4_bZero_isNPosition_iff _ _).mpr hN⟩
    exact (player1WinsEmptyBoard_iff_not_player2Wins 4 n).mp h1 h2
  · intro hcond
    have hP : F4BZeroPTable ((n - 1) / 4 + 1) ((n - 1) / 4) := htable.mpr hcond
    exact (f4_player1Forces_mod4_one hmod).player1Wins fun b s ⟨hb, hs⟩ ↦ by
      subst hb hs
      exact ⟨fun _ ↦ (f4_bZero_isPPosition_iff _ _).mpr hP, fun h ↦ Bool.noConfusion h⟩

/-- For `n % 4 = 2`, Player 2 wins the Empty Board $F_4$ game if and only if
`(n % 16 = 2 ∨ n % 16 = 6) ∧ n ≠ 2`. -/
theorem f4_emptyBoard_mod4_two_player2Wins_iff {n : ℕ} (hmod : n % 4 = 2) :
    Player2WinsEmptyBoard 4 n ↔ (n % 16 = 2 ∨ n % 16 = 6) ∧ n ≠ 2 := by
  have htable : F4BZeroPTable ((n - 2) / 4 + 2) ((n - 2) / 4) ↔
      (n % 16 = 2 ∨ n % 16 = 6) ∧ n ≠ 2 := by
    rw [f4_table_plusTwo_iff]; omega
  constructor
  · intro h2
    by_contra hnot
    have hN : ¬ F4BZeroPTable ((n - 2) / 4 + 2) ((n - 2) / 4) := htable.not.mpr hnot
    have h1 : Player1WinsEmptyBoard 4 n :=
      (f4_player1Forces_mod4_two hmod).player1Wins fun b s ⟨hb, hs⟩ ↦ by
        subst hb hs
        exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ (f4_bZero_isNPosition_iff _ _).mpr hN⟩
    exact (player1WinsEmptyBoard_iff_not_player2Wins 4 n).mp h1 h2
  · intro hcond
    have hP : F4BZeroPTable ((n - 2) / 4 + 2) ((n - 2) / 4) := htable.mpr hcond
    exact (f4_player2Forces_mod4_two hmod).player2Wins fun b s ⟨hb, hs⟩ ↦ by
      subst hb hs
      exact ⟨fun _ ↦ (f4_bZero_isPPosition_iff _ _).mpr hP, fun h ↦ Bool.noConfusion h⟩

/-- For `n % 4 = 3`, Player 1 wins the Empty Board $F_4$ game if and only if
`(n % 16 = 3 ∨ n % 16 = 7 ∨ n % 16 = 15) ∧ n ≠ 47`. -/
theorem f4_emptyBoard_mod4_three_player1Wins_iff {n : ℕ} (hmod : n % 4 = 3) :
    Player1WinsEmptyBoard 4 n ↔ (n % 16 = 3 ∨ n % 16 = 7 ∨ n % 16 = 15) ∧ n ≠ 47 := by
  set m := (n - 3) / 4
  constructor
  · intro h1
    by_contra hnot
    have hm23 : m % 4 = 2 ∨ n = 47 := by omega
    have hNL : ¬ F4BZeroPTable (m + 3) m := by
      rw [f4_table_mod4_three_left]; omega
    have hNR : ¬ F4BZeroPTable m (m + 1) := by
      rcases hm23 with hm2 | rfl
      · exact (f4_table_mod4_three_right m).1 hm2
      · exact ((f4_table_mod4_three_right m).2 (by omega)).not.mpr (by omega)
    have h2 : Player2WinsEmptyBoard 4 n :=
      (f4_player2Forces_mod4_three hmod).player2Wins fun b s ⟨hb, hs⟩ ↦ by
        subst hb
        rcases hs with rfl | rfl
        · exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ (f4_bZero_isNPosition_iff _ _).mpr hNL⟩
        · exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ (f4_bZero_isNPosition_iff _ _).mpr hNR⟩
    exact (player1WinsEmptyBoard_iff_not_player2Wins 4 n).mp h1 h2
  · rintro ⟨h3 | h7 | h15, hne47⟩
    · have hPL : F4BZeroPTable (m + 3) m := (f4_table_mod4_three_left m).mpr (by omega)
      exact (f4_player1Forces_mod4_three_left hmod).player1Wins fun b s ⟨hb, hs⟩ ↦ by
        subst hb hs
        exact ⟨fun _ ↦ (f4_bZero_isPPosition_iff _ _).mpr hPL, fun h ↦ Bool.noConfusion h⟩
    · have hPL : F4BZeroPTable (m + 3) m := (f4_table_mod4_three_left m).mpr (by omega)
      exact (f4_player1Forces_mod4_three_left hmod).player1Wins fun b s ⟨hb, hs⟩ ↦ by
        subst hb hs
        exact ⟨fun _ ↦ (f4_bZero_isPPosition_iff _ _).mpr hPL, fun h ↦ Bool.noConfusion h⟩
    · have hPR : F4BZeroPTable m (m + 1) :=
        ((f4_table_mod4_three_right m).2 (by omega)).mpr (by omega)
      exact (f4_player1Forces_mod4_three_right hmod).player1Wins fun b s ⟨hb, hs⟩ ↦ by
        subst hb hs
        exact ⟨fun _ ↦ (f4_bZero_isPPosition_iff _ _).mpr hPR, fun h ↦ Bool.noConfusion h⟩

/-- Complete modulo-16 classification of Player 2 wins in the Empty Board $F_4$ Black Hole
Zeckendorf game across all `n : ℕ`. -/
theorem f4_emptyBoard_player2Wins_iff (n : ℕ) :
    Player2WinsEmptyBoard 4 n ↔
      ((n % 16 = 0 ∨ n % 16 = 2 ∨ n % 16 = 4 ∨ n % 16 = 6 ∨
        n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13) ∧ n ≠ 2 ∧ n ≠ 32) ∨
      n = 17 ∨ n = 47 := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [f4_emptyBoard_mod4_zero_player2Wins_iff h0]; omega
  · rw [← not_iff_not, ← player1WinsEmptyBoard_iff_not_player2Wins,
      f4_emptyBoard_mod4_one_player1Wins_iff h1]; omega
  · rw [f4_emptyBoard_mod4_two_player2Wins_iff h2]; omega
  · rw [← not_iff_not, ← player1WinsEmptyBoard_iff_not_player2Wins,
      f4_emptyBoard_mod4_three_player1Wins_iff h3]; omega

/-- Complete modulo-16 classification of Player 1 wins in the Empty Board $F_4$ Black Hole
Zeckendorf game across all `n : ℕ`. -/
theorem f4_emptyBoard_player1Wins_iff (n : ℕ) :
    Player1WinsEmptyBoard 4 n ↔
      ((n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨
        n % 16 = 10 ∨ n % 16 = 12 ∨ n % 16 = 14 ∨ n % 16 = 15) ∧ n ≠ 17 ∧ n ≠ 47) ∨
      n = 2 ∨ n = 32 := by
  rw [player1WinsEmptyBoard_iff_not_player2Wins, f4_emptyBoard_player2Wins_iff]
  omega

/-! ### Explicit computable two-phase strategies on `emptyBoardDigraph 4` -/

/-- Explicit computable two-phase second-player reply map for `emptyBoardDigraph 4` with
placement column offset `(δa, δc)`: delegates to `f4PReply` when `r = 0`, places in $F_1$ when
`1 ≤ r < 3`, and mirrors opponent placements via `δa, δc` when `3 ≤ r`. -/
def f4EmptyReply (δa δc : ℕ) (v : ℕ × (Fin 3 → ℕ)) : ℕ × (Fin 3 → ℕ) :=
  if v.1 = 0 then
    (0, f4PReply v.2)
  else if v.1 < 3 then
    (v.1 - 1, ![v.2 0 + 1, v.2 1, v.2 2])
  else if v.2 2 + δa < v.2 0 + δc then
    (v.1 - 3, ![v.2 0, v.2 1, v.2 2 + 1])
  else
    (v.1 - 1, ![v.2 0 + 1, v.2 1, v.2 2])

/-- Definitional unfolding of `f4EmptyReply`. -/
theorem f4EmptyReply_def (δa δc : ℕ) (v : ℕ × (Fin 3 → ℕ)) :
    f4EmptyReply δa δc v =
      if v.1 = 0 then
        (0, f4PReply v.2)
      else if v.1 < 3 then
        (v.1 - 1, ![v.2 0 + 1, v.2 1, v.2 2])
      else if v.2 2 + δa < v.2 0 + δc then
        (v.1 - 3, ![v.2 0, v.2 1, v.2 2 + 1])
      else
        (v.1 - 1, ![v.2 0 + 1, v.2 1, v.2 2]) := rfl

/-- Two-phase winning P-position invariant for `emptyBoardDigraph 4` with placement column offset
`(δa, δc)`. -/
def f4EmptyInvariant (δa δc : ℕ) (x : ℕ × (Fin 3 → ℕ)) : Prop :=
  if x.1 = 0 then
    F4PInvariant x.2
  else if x.1 = 1 then
    x.2 1 = 0 ∧ ¬ F4BZeroPTable (x.2 0 + 1) (x.2 2)
  else
    x.2 1 = 0 ∧ x.2 0 + δc = x.2 2 + δa ∧
      ((x.1 % 4 = 0 ∧ F4BZeroPTable (x.2 0 + x.1 / 4) (x.2 2 + x.1 / 4)) ∨
       (x.1 % 4 = 1 ∧ ¬ F4BZeroPTable (x.2 0 + x.1 / 4 + 1) (x.2 2 + x.1 / 4)) ∨
       (x.1 % 4 = 2 ∧ F4BZeroPTable (x.2 0 + x.1 / 4 + 2) (x.2 2 + x.1 / 4)) ∨
       (x.1 % 4 = 3 ∧ ¬ F4BZeroPTable (x.2 0 + x.1 / 4 + 3) (x.2 2 + x.1 / 4) ∧
         ¬ F4BZeroPTable (x.2 0 + x.1 / 4) (x.2 2 + x.1 / 4 + 1)))

/-- Definitional unfolding of `f4EmptyInvariant`. -/
theorem f4EmptyInvariant_def (δa δc : ℕ) (x : ℕ × (Fin 3 → ℕ)) :
    f4EmptyInvariant δa δc x ↔
      if x.1 = 0 then
        F4PInvariant x.2
      else if x.1 = 1 then
        x.2 1 = 0 ∧ ¬ F4BZeroPTable (x.2 0 + 1) (x.2 2)
      else
        x.2 1 = 0 ∧ x.2 0 + δc = x.2 2 + δa ∧
          ((x.1 % 4 = 0 ∧ F4BZeroPTable (x.2 0 + x.1 / 4) (x.2 2 + x.1 / 4)) ∨
           (x.1 % 4 = 1 ∧ ¬ F4BZeroPTable (x.2 0 + x.1 / 4 + 1) (x.2 2 + x.1 / 4)) ∨
           (x.1 % 4 = 2 ∧ F4BZeroPTable (x.2 0 + x.1 / 4 + 2) (x.2 2 + x.1 / 4)) ∨
           (x.1 % 4 = 3 ∧ ¬ F4BZeroPTable (x.2 0 + x.1 / 4 + 3) (x.2 2 + x.1 / 4) ∧
             ¬ F4BZeroPTable (x.2 0 + x.1 / 4) (x.2 2 + x.1 / 4 + 1))) := .rfl

/-- Mirroring step preserving `f4EmptyInvariant` when removing `4` from the reserve and adding
one token to each outermost column. -/
theorem f4EmptyInvariant_sub_four {δa δc r : ℕ} {s : Fin 3 → ℕ}
    (hr : 4 ≤ r) (hu : f4EmptyInvariant δa δc (r, s)) :
    f4EmptyInvariant δa δc (r - 4, ![s 0 + 1, s 1, s 2 + 1]) := by
  rw [f4EmptyInvariant_def] at hu ⊢
  simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte] at hu
  obtain ⟨hs1, hbal, hmod⟩ := hu
  by_cases hr4 : r - 4 = 0
  · simp only [hr4, ↓reduceIte]
    have hdiv : r / 4 = 1 := by omega
    have hT : F4BZeroPTable (s 0 + 1) (s 2 + 1) := by
      rcases hmod with ⟨_, hP⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
      · simpa [hdiv] using hP
      · omega
      · omega
      · omega
    exact (f4PInvariant_def _).mpr (.inl ⟨by simpa using hs1, by simpa using hT⟩)
  · by_cases hr5 : r - 4 = 1
    · simp only [hr5, ↓reduceIte]
      have hdiv : r / 4 = 1 := by omega
      have hNT : ¬ F4BZeroPTable (s 0 + 1 + 1) (s 2 + 1) := by
        rcases hmod with ⟨hm, _⟩ | ⟨_, hN⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
        · omega
        · simpa [hdiv] using hN
        · omega
        · omega
      exact ⟨by simpa using hs1, by simpa using hNT⟩
    · simp only [hr4, hr5, ↓reduceIte]
      have hdiv : (r - 4) / 4 + 1 = r / 4 := by omega
      have hrem : (r - 4) % 4 = r % 4 := by omega
      have h0 : (![s 0 + 1, s 1, s 2 + 1] : Fin 3 → ℕ) 0 = s 0 + 1 := rfl
      have h1 : (![s 0 + 1, s 1, s 2 + 1] : Fin 3 → ℕ) 1 = s 1 := rfl
      have h2 : (![s 0 + 1, s 1, s 2 + 1] : Fin 3 → ℕ) 2 = s 2 + 1 := rfl
      refine ⟨by rw [h1]; exact hs1, by rw [h0, h2]; omega, ?_⟩
      rw [h0, h2, hrem]
      have ha : s 0 + 1 + (r - 4) / 4 = s 0 + r / 4 := by omega
      have hc : s 2 + 1 + (r - 4) / 4 = s 2 + r / 4 := by omega
      rcases hmod with ⟨hm, hP⟩ | ⟨hm, hN⟩ | ⟨hm, hP⟩ | ⟨hm, hNL, hNR⟩
      · exact .inl ⟨hm, by rwa [ha, hc]⟩
      · exact .inr (.inl ⟨hm, by rwa [ha, hc]⟩)
      · exact .inr (.inr (.inl ⟨hm, by rwa [ha, hc]⟩))
      · exact .inr (.inr (.inr ⟨hm, by rwa [ha, hc], by rwa [ha, hc]⟩))

/-- Step preservation for `f4EmptyInvariant` and `f4EmptyReply`: every legal opponent move from
an invariant state is answered by `f4EmptyReply` with a legal move back into the invariant. -/
theorem f4EmptyReply_step {δa δc : ℕ} {u v : ℕ × (Fin 3 → ℕ)}
    (hu : f4EmptyInvariant δa δc u) (huv : EmptyBoardMove 4 u v) :
    EmptyBoardMove 4 v (f4EmptyReply δa δc v) ∧
      f4EmptyInvariant δa δc (f4EmptyReply δa δc v) := by
  rcases u with ⟨r, s⟩
  rw [emptyBoardMove_four_iff] at huv
  rcases eq_or_ne r 0 with rfl | hr0
  · rcases huv with ⟨h1, _⟩ | ⟨h3, _⟩ | ⟨_, hv1, hd⟩
    · omega
    · omega
    · rw [f4EmptyInvariant_def] at hu
      simp only [↓reduceIte] at hu
      obtain ⟨hadj, hinv⟩ := f4PReply_step hu hd
      rcases v with ⟨rv, sv⟩
      simp only at hv1 hadj ⊢; subst hv1
      rw [f4EmptyReply_def]; simp only [↓reduceIte]
      exact ⟨emptyBoardMove_four_iff.mpr (.inr (.inr ⟨rfl, rfl, hadj⟩)),
        by rw [f4EmptyInvariant_def]; simpa using hinv⟩
  · have hu' := hu
    rcases eq_or_ne r 1 with rfl | hr1
    · rw [f4EmptyInvariant_def] at hu
      simp only [Nat.one_ne_zero, ↓reduceIte] at hu
      obtain ⟨hs1, hNT⟩ := hu
      rcases huv with ⟨_, rfl⟩ | ⟨h3, _⟩ | ⟨h0, -⟩
      · have hmv_rep : f4PReply ![s 0 + 1, s 1, s 2] = f4BZeroOpening (s 0 + 1) (s 2) := by
          rw [f4PReply_def]; simp [hs1]
        obtain ⟨hadj, hinv⟩ := f4BZeroOpening_step hNT
        rw [f4EmptyReply_def]; simp only [Nat.sub_self, ↓reduceIte, hmv_rep]
        refine ⟨emptyBoardMove_four_iff.mpr (.inr (.inr ⟨rfl, rfl, ?_⟩)),
          by rw [f4EmptyInvariant_def]; simpa using hinv⟩
        rw [hs1]; exact hadj
      · omega
      · omega
    · rw [f4EmptyInvariant_def] at hu
      simp only [hr0, hr1, ↓reduceIte] at hu
      obtain ⟨hs1, hbal, hmod⟩ := hu
      rcases huv with ⟨_, rfl⟩ | ⟨hr3, rfl⟩ | ⟨h0, -⟩
      · by_cases hr2 : r = 2
        · subst hr2
          have hP : F4BZeroPTable (s 0 + 2) (s 2) := by
            rcases hmod with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hP⟩ | ⟨hm, _⟩ <;> [omega; omega; skip; omega]
            simpa using hP
          rw [f4EmptyReply_def]
          simp only [show (2 - 1 : ℕ) = 1 by decide, Nat.one_ne_zero,
            show (1 : ℕ) < 3 by decide, ↓reduceIte]
          refine ⟨emptyBoardMove_four_iff.mpr (.inl ⟨by decide, Prod.ext rfl rfl⟩), ?_⟩
          rw [f4EmptyInvariant_def]
          simp only [Nat.sub_self, ↓reduceIte]
          exact (f4PInvariant_def _).mpr (.inl ⟨by simpa using hs1, by simpa using hP⟩)
        · by_cases hr3' : r = 3
          · subst hr3'
            have hNL : ¬ F4BZeroPTable (s 0 + 3) (s 2) := by
              rcases hmod with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hNL, _⟩ <;>
                [omega; omega; omega; skip]
              simpa using hNL
            rw [f4EmptyReply_def]
            simp only [show (3 - 1 : ℕ) = 2 by decide, OfNat.ofNat_ne_zero,
              show (2 : ℕ) < 3 by decide, ↓reduceIte]
            refine ⟨emptyBoardMove_four_iff.mpr (.inl ⟨by decide, Prod.ext rfl rfl⟩), ?_⟩
            rw [f4EmptyInvariant_def]
            simp only [show (2 - 1 : ℕ) = 1 by decide, Nat.one_ne_zero, ↓reduceIte]
            exact ⟨by simpa using hs1, by simpa [show s 0 + 1 + 1 + 1 = s 0 + 3 by omega] using hNL⟩
          · have hlt : (![s 0 + 1, s 1, s 2] : Fin 3 → ℕ) 2 + δa <
                (![s 0 + 1, s 1, s 2] : Fin 3 → ℕ) 0 + δc := by
              change s 2 + δa < s 0 + 1 + δc; omega
            rw [f4EmptyReply_def]
            simp only [show r - 1 ≠ 0 by omega, show ¬ (r - 1 < 3) by omega, hlt, ↓reduceIte]
            refine ⟨emptyBoardMove_four_iff.mpr (.inr (.inl ⟨by omega, Prod.ext rfl rfl⟩)), ?_⟩
            have hsub : r - 1 - 3 = r - 4 := by omega
            have hvec : ![(![s 0 + 1, s 1, s 2] : Fin 3 → ℕ) 0,
                (![s 0 + 1, s 1, s 2] : Fin 3 → ℕ) 1,
                (![s 0 + 1, s 1, s 2] : Fin 3 → ℕ) 2 + 1] = ![s 0 + 1, s 1, s 2 + 1] := rfl
            rw [hsub, hvec]
            exact f4EmptyInvariant_sub_four (by omega) hu'
      · by_cases hr3' : r = 3
        · subst hr3'
          have hNR : ¬ F4BZeroPTable (s 0) (s 2 + 1) := by
            rcases hmod with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, _, hNR⟩ <;>
              [omega; omega; omega; skip]
            simpa using hNR
          have hmv_rep : f4PReply ![s 0, s 1, s 2 + 1] = f4BZeroOpening (s 0) (s 2 + 1) := by
            rw [f4PReply_def]; simp [hs1]
          obtain ⟨hadj, hinv⟩ := f4BZeroOpening_step hNR
          rw [f4EmptyReply_def]; simp only [Nat.sub_self, ↓reduceIte, hmv_rep]
          refine ⟨emptyBoardMove_four_iff.mpr (.inr (.inr ⟨rfl, rfl, ?_⟩)),
            by rw [f4EmptyInvariant_def]; simpa using hinv⟩
          rw [hs1]; exact hadj
        · have hsub : r - 3 - 1 = r - 4 := by omega
          have hvec : ![(![s 0, s 1, s 2 + 1] : Fin 3 → ℕ) 0 + 1,
              (![s 0, s 1, s 2 + 1] : Fin 3 → ℕ) 1,
              (![s 0, s 1, s 2 + 1] : Fin 3 → ℕ) 2] = ![s 0 + 1, s 1, s 2 + 1] := rfl
          by_cases hlt3 : r - 3 < 3
          · rw [f4EmptyReply_def]
            simp only [show r - 3 ≠ 0 by omega, hlt3, ↓reduceIte]
            refine ⟨emptyBoardMove_four_iff.mpr (.inl ⟨by omega, Prod.ext rfl rfl⟩), ?_⟩
            rw [hsub, hvec]
            exact f4EmptyInvariant_sub_four (by omega) hu'
          · have hnlt : ¬ ((![s 0, s 1, s 2 + 1] : Fin 3 → ℕ) 2 + δa <
                (![s 0, s 1, s 2 + 1] : Fin 3 → ℕ) 0 + δc) := by
              change ¬ (s 2 + 1 + δa < s 0 + δc); omega
            rw [f4EmptyReply_def]
            simp only [show r - 3 ≠ 0 by omega, hlt3, hnlt, ↓reduceIte]
            refine ⟨emptyBoardMove_four_iff.mpr (.inl ⟨by omega, Prod.ext rfl rfl⟩), ?_⟩
            rw [hsub, hvec]
            exact f4EmptyInvariant_sub_four (by omega) hu'
      · omega

/-- Explicit computable second-player strategy from any state `x₀` of `emptyBoardDigraph 4`
satisfying `f4EmptyInvariant δa δc x₀`. -/
def f4EmptyPlayer2StrategyAux (δa δc : ℕ) {x₀ : ℕ × (Fin 3 → ℕ)}
    (hx₀ : f4EmptyInvariant δa δc x₀) :
    Player2Strategy (emptyBoardDigraph 4) x₀ where
  invariant := f4EmptyInvariant δa δc
  init := hx₀
  reply := f4EmptyReply δa δc
  step hu huv := f4EmptyReply_step hu huv

/-- Explicit computable second-player winning strategy for the Empty Board $F_4$ Black Hole
Zeckendorf game whenever `n` satisfies the Player 2 winning condition. -/
def f4_emptyBoard_player2Strategy {n : ℕ}
    (hn : ((n % 16 = 0 ∨ n % 16 = 2 ∨ n % 16 = 4 ∨ n % 16 = 6 ∨
      n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13) ∧ n ≠ 2 ∧ n ≠ 32) ∨
      n = 17 ∨ n = 47) :
    Player2Strategy (emptyBoardDigraph 4) (n, 0) :=
  f4EmptyPlayer2StrategyAux 0 0 <| by
    rw [f4EmptyInvariant_def]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]
      exact (f4PInvariant_def _).mpr (.inl ⟨rfl, by rw [f4BZeroPTable_def]; simp⟩)
    · have h1 : n ≠ 1 := by omega
      simp only [h0, h1, ↓reduceIte, Pi.zero_apply, zero_add, true_and]
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with hm0 | hm1 | hm2 | hm3
      · exact .inl ⟨hm0, (f4_table_diag_iff (n / 4)).mpr (by omega)⟩
      · exact .inr (.inl ⟨hm1, (f4_table_plusOne_iff (n / 4)).not.mpr (by omega)⟩)
      · exact .inr (.inr (.inl ⟨hm2, (f4_table_plusTwo_iff (n / 4)).mpr (by omega)⟩))
      · exact .inr (.inr (.inr ⟨hm3, (f4_table_mod4_three_left (n / 4)).not.mpr (by omega), by
          have hright := f4_table_mod4_three_right (n / 4)
          by_cases h47 : n = 47
          · subst h47; exact (hright.2 (by decide)).not.mpr (by decide)
          · exact hright.1 (by omega)⟩))

/-- Explicit computable first-player winning strategy for the Empty Board $F_4$ Black Hole
Zeckendorf game whenever `n` satisfies the Player 1 winning condition. -/
def f4_emptyBoard_player1Strategy {n : ℕ}
    (hn : ((n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 8 ∨
      n % 16 = 10 ∨ n % 16 = 12 ∨ n % 16 = 14 ∨ n % 16 = 15) ∧ n ≠ 17 ∧ n ≠ 47) ∨
      n = 2 ∨ n = 32) :
    Player1Strategy (emptyBoardDigraph 4) (n, 0) :=
  if hF3 : n % 4 = 0 ∨ n % 16 = 15 then
    { opening := (n - 3, ![0, 0, 1])
      adj_opening := emptyBoardMove_four_iff.mpr (.inr (.inl ⟨by omega, by
        refine Prod.ext rfl ?_; ext i; fin_cases i <;> rfl⟩))
      continuation := f4EmptyPlayer2StrategyAux 0 1 <| by
        rw [f4EmptyInvariant_def]
        have hr0 : n - 3 ≠ 0 := by omega
        have hr1 : n - 3 ≠ 1 := by omega
        simp only [hr0, hr1, ↓reduceIte]
        have h0 : (![0, 0, 1] : Fin 3 → ℕ) 0 = 0 := rfl
        have h1 : (![0, 0, 1] : Fin 3 → ℕ) 1 = 0 := rfl
        have h2 : (![0, 0, 1] : Fin 3 → ℕ) 2 = 1 := rfl
        refine ⟨h1, by rw [h0, h2], ?_⟩
        rw [h0, h2, zero_add]
        rcases hF3 with hm0 | hm15
        · refine .inr (.inl ⟨by omega, ?_⟩)
          rw [show (n - 3) / 4 + 1 = n / 4 by omega, show 1 + (n - 3) / 4 = n / 4 by omega]
          exact (f4_table_diag_iff (n / 4)).not.mpr (by omega)
        · refine .inl ⟨by omega, ?_⟩
          rw [show 1 + (n - 3) / 4 = (n - 3) / 4 + 1 by omega]
          exact ((f4_table_mod4_three_right ((n - 3) / 4)).2 (by omega)).mpr (by omega) }
  else
    { opening := (n - 1, ![1, 0, 0])
      adj_opening := emptyBoardMove_four_iff.mpr (.inl ⟨by omega, by
        refine Prod.ext rfl ?_; ext i; fin_cases i <;> rfl⟩)
      continuation := f4EmptyPlayer2StrategyAux 1 0 <| by
        rw [f4EmptyInvariant_def]
        by_cases h1 : n = 1
        · subst h1
          simp only [Nat.sub_self, ↓reduceIte]
          exact (f4PInvariant_bZero_iff 1 0).mpr (by rw [f4BZeroPTable_def]; omega)
        · by_cases h2 : n = 2
          · subst h2
            simp only [show (2 - 1 : ℕ) = 1 by decide, Nat.one_ne_zero, ↓reduceIte]
            exact ⟨rfl, by change ¬ F4BZeroPTable (1 + 1) 0; rw [f4BZeroPTable_def]; omega⟩
          · have hr0 : n - 1 ≠ 0 := by omega
            have hr1 : n - 1 ≠ 1 := by omega
            simp only [hr0, hr1, ↓reduceIte]
            have hb0 : (![1, 0, 0] : Fin 3 → ℕ) 0 = 1 := rfl
            have hb1 : (![1, 0, 0] : Fin 3 → ℕ) 1 = 0 := rfl
            have hb2 : (![1, 0, 0] : Fin 3 → ℕ) 2 = 0 := rfl
            refine ⟨hb1, by rw [hb0, hb2], ?_⟩
            rw [hb0, hb2, zero_add]
            have hmod : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
            rcases hmod with hm1 | hm2 | hm3
            · refine .inl ⟨by omega, ?_⟩
              rw [show 1 + (n - 1) / 4 = (n - 1) / 4 + 1 by omega]
              exact (f4_table_plusOne_iff ((n - 1) / 4)).mpr (by omega)
            · refine .inr (.inl ⟨by omega, ?_⟩)
              rw [show 1 + (n - 1) / 4 + 1 = (n - 1) / 4 + 2 by omega]
              exact (f4_table_plusTwo_iff ((n - 1) / 4)).not.mpr (by omega)
            · refine .inr (.inr (.inl ⟨by omega, ?_⟩))
              rw [show 1 + (n - 1) / 4 + 2 = (n - 1) / 4 + 3 by omega]
              exact (f4_table_mod4_three_left ((n - 1) / 4)).mpr (by omega) }

/-! ### Concrete intended-domain non-vacuity witnesses for $F_3$ and $F_4$ -/

/-- Verification of all four sporadic Empty Board $F_4$ exceptions (`n = 2, 17, 32, 47`) via
explicit constructive strategies (`Player1Strategy` for `n = 2, 32` and `Player2Strategy` for
`n = 17, 47`). -/
theorem f4_emptyBoard_sporadic_exceptions_verified :
    Player1WinsEmptyBoard 4 2 ∧ Player2WinsEmptyBoard 4 17 ∧
    Player1WinsEmptyBoard 4 32 ∧ Player2WinsEmptyBoard 4 47 :=
  ⟨(f4_emptyBoard_player1Strategy (n := 2) (by omega)).isNPosition _,
   (f4_emptyBoard_player2Strategy (n := 17) (by omega)).isPPosition _,
   (f4_emptyBoard_player1Strategy (n := 32) (by omega)).isNPosition _,
   (f4_emptyBoard_player2Strategy (n := 47) (by omega)).isPPosition _⟩

/-- Verification of generic non-exceptional Empty Board $F_4$ instances (`n = 15, 16, 20, 31`)
via explicit constructive strategies. -/
theorem f4_emptyBoard_generic_instances_verified :
    Player1WinsEmptyBoard 4 15 ∧ Player2WinsEmptyBoard 4 16 ∧
    Player2WinsEmptyBoard 4 20 ∧ Player1WinsEmptyBoard 4 31 :=
  ⟨(f4_emptyBoard_player1Strategy (n := 15) (by omega)).isNPosition _,
   (f4_emptyBoard_player2Strategy (n := 16) (by omega)).isPPosition _,
   (f4_emptyBoard_player2Strategy (n := 20) (by omega)).isPPosition _,
   (f4_emptyBoard_player1Strategy (n := 31) (by omega)).isNPosition _⟩

/-- Concrete non-degenerate board witnesses across `blackHoleDigraph 3`, `emptyBoardDigraph 3`,
and `blackHoleDigraph 4`, including both `n = 47` terminal placement boards `(11, 0, 12)` and
`(14, 0, 11)`. -/
theorem f3_f4_nondegenerate_board_witnesses :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![6, 3] ∧
    (blackHoleDigraph 3).IsNPosition (blackHoleDigraph_wellFounded_flip 3) ![5, 4] ∧
    Player2WinsEmptyBoard 3 14 ∧
    Player1WinsEmptyBoard 3 15 ∧
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![6, 0, 4] ∧
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![8, 0, 8] ∧
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![11, 0, 12] ∧
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![14, 0, 11] :=
  ⟨(f3Player2Strategy (a := 6) (b := 3) (by decide)).isPPosition _,
   (f3Player1Strategy (a := 5) (b := 4) (by decide)).isNPosition _,
   (f3_emptyBoard_player2Strategy (n := 14) (by omega)).isPPosition _,
   (f3_emptyBoard_player1Strategy (n := 15) (by omega)).isNPosition _,
   (f4BZeroPlayer2Strategy (a := 6) (c := 4) (by rw [f4BZeroPTable_def]; omega)).isPPosition _,
   (f4BZeroPlayer1Strategy (a := 8) (c := 8) (by rw [f4BZeroPTable_def]; omega)).isNPosition _,
   (f4BZeroPlayer1Strategy (a := 11) (c := 12) (by rw [f4BZeroPTable_def]; omega)).isNPosition _,
   (f4BZeroPlayer1Strategy (a := 14) (c := 11) (by rw [f4BZeroPTable_def]; omega)).isNPosition _⟩

end Papers.arxiv_2409_10981
