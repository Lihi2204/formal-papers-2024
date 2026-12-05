module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Pudwell, "On an Erdős-Szekeres Game",
   arXiv:2411.17875, https://arxiv.org/abs/2411.17875, DOI:
   https://doi.org/10.46298/dmtcs.14855. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17875.FiveMidgame

/-!
# Winning Strategy and Move-Count Bounds for the `(a, 5)` Erdős–Szekeres Game

This module completes the formalization of Section 6 (`\label{S:5}`, lines 540–550 and 703–728)
and the `b = 5` row of Section 7.3 Table 1
(`\label{T:range}`, line 1513) of Lara Pudwell, *On an Erdős-Szekeres Game* (`arXiv:2411.17875`,
DMTCS 27:1, 2026), under standard Lean axioms:

- **Opening analysis**:
  - `lemma_start_ge_six`: for `a ≥ 6`, Player 1's opening reaches `InSHat a` after Player 1's
    third or fourth move against every legal Player 2 play.
  - `lemma_start_inSHat_or_inEHat`: for all `a ≥ 5`, Player 1's opening reaches
    `InSHat a ∪ InEHat a` after Player 1's third or fourth move.
  - `counterexample_lemma_start_five`: on `BoardState 5 5` (`a = 5`), no legal Player 1 strategy
    can guarantee entering `InSHat 5` at the end of Player 1's first, second, third, or fourth
    move.
- **Unconditional Player 1 win**:
  - `isNPosition_emptyBoard_five`, `playerOneWinsMisere_five` (`a ≥ 5`), and
    `playerOneWinsMisere_five_left` (`b ≥ 5`).
- **Explicit board & permutation strategies and move-count bounds**:
  - `b5NextBoard`, `IsB5StrategyBoardRun`, `exists_b5StrategyBoardRun`, and
    `b5NextBoard_run_bounds` (`Odd t ∧ 2 * a - 3 ≤ t ∧ t ≤ 4 * a - 7` board moves).
  - `prevSeidenbergElimSet`, `permStrategyB5`, `isWinningMisereStrategyP1_permStrategyB5`,
    `permStrategyB5_gameEndTurn_le` (`gameEndTurn ≤ 4 * a - 6` against every `τ : PermStrategy`),
    and `permStrategyB5_gameEndTurn_bounds` (`2 * a - 2 ≤ gameEndTurn ≤ 4 * a - 6`, i.e., `C = 2`
    in `2a - C`, whenever Player 2 does not play an unforced losing move from a non-full board).

## Formalization Notes

- In Lemma 4 (`\label{L:start}`, lines 703–724) at `a = 5` (`a - 1 = 4` even), when Player 2 plays
  `(2, 1)` on turn 2 and `(3, 2)` on turn 4, Player 1's prescribed third move `(3, 3)` reaches
  `b5Board 5 3 3 3 0`, which lies directly in the endgame set `InEHat 5` (`IsEHat2`) rather than
  `InSHat 5`; indeed, `counterexample_lemma_start_five` shows no legal Player 1 opening can
  guarantee `InSHat 5` on `BoardState 5 5`. Since `InEHat 5` consists entirely of `P`-positions,
  Theorem 4 (`playerOneWinsMisere_five`) holds unconditionally for all `a ≥ 5`.
-/

public section

namespace Papers.arxiv_2411_17875

private abbrev mkB5' (a r1 r2 r3 r4 : ℕ)
    (h : r1 ≤ a - 1 ∧ r2 ≤ r1 ∧ r3 ≤ r2 ∧ r4 ≤ r3 := by omega) : BoardState a 5 :=
  b5Board a r1 r2 r3 r4 h.1 h.2.1 h.2.2.1 h.2.2.2

/-! ### 1. Opening transitions, repaired opening lemmas, and `a = 5` counterexample -/

/-- Player 1's third board move (`n = 4`) from `b5Board a 2 2 0 0` (`a ≥ 5`) given `T`. -/
noncomputable def b5OpenMove3 (a : ℕ) (ha : 5 ≤ a) (T : BoardState a 5) : BoardState a 5 := by
  classical
  exact if T = mkB5' a 3 2 0 0 ∨ T = mkB5' a 2 2 1 0 then mkB5' a 3 2 1 0
    else if Odd (a - 1) then mkB5' a 3 3 2 0 else mkB5' a 3 3 3 0

/-- Player 1's fourth board move (`n = 6`) from `b5Board a 3 3 3 0` (`a ≥ 7`) given `T`. -/
noncomputable def b5OpenMove4 (a : ℕ) (ha7 : 7 ≤ a) (T : BoardState a 5) : BoardState a 5 := by
  classical
  exact if T = mkB5' a 4 3 3 0 ∨ T = mkB5' a 3 3 3 2 then mkB5' a 4 3 3 2
    else if T = mkB5' a 4 4 3 0 ∨ T = mkB5' a 3 3 3 1 then mkB5' a 4 4 3 1 else mkB5' a 4 4 4 3

/-- First opening move (`n = 0`): `(1, 1)` moves from `emptyBoard a 5` to `b5Board a 1 0 0 0`. -/
theorem b5Open_step0 {a : ℕ} (ha : 5 ≤ a) :
    (boardDigraph a 5).Adj (emptyBoard a 5)
      (b5Board a 1 0 0 0 (by omega) (Nat.zero_le _) le_rfl le_rfl) :=
  (b5Board_adj_empty_iff (by omega) _).mpr rfl

/-- Second opening move (`n = 2`): against every legal reply `T` to `b5Board a 1 0 0 0`, Player 1
plays `(2, 2)` to reach `b5Board a 2 2 0 0`. -/
theorem b5Open_step2 {a : ℕ} (ha : 5 ≤ a) {T : BoardState a 5}
    (hT : (boardDigraph a 5).Adj
      (b5Board a 1 0 0 0 (by omega) (Nat.zero_le _) le_rfl le_rfl) T) :
    (boardDigraph a 5).Adj T (b5Board a 2 2 0 0 (by omega) le_rfl (Nat.zero_le _) le_rfl) := by
  rcases (b5Board_adj_iff le_rfl _ _ _ _ T).mp hT with
    ⟨_, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, _⟩ | ⟨c, hc, _⟩
  · exact b5Board_adj_r2 2
  · exact b5Board_adj_r2 2
  · omega
  · omega

/-- Third opening move (`n = 4`): against every legal reply `T` to `b5Board a 2 2 0 0`,
`U = b5OpenMove3 a ha T` is a legal move that either enters `InSHat a ∪ InEHat a` (`InSHat a` when
`6 ≤ a`) with `b5FastPot a U ≤ 12` and `8 ≤ U.1.card + b5RemExtra a U`, or satisfies `7 ≤ a`,
`Even (a - 1)`, and `U = b5Board a 3 3 3 0`. -/
theorem b5Open_step4 {a : ℕ} (ha : 5 ≤ a) {T : BoardState a 5}
    (hT : (boardDigraph a 5).Adj
      (b5Board a 2 2 0 0 (by omega) le_rfl (Nat.zero_le _) le_rfl) T) :
    let U := b5OpenMove3 a ha T
    (boardDigraph a 5).Adj T U ∧
      ((¬ (7 ≤ a ∧ U = b5Board a 3 3 3 0 (by omega) le_rfl le_rfl (Nat.zero_le _)) ∧
          (InSHat a U ∨ InEHat a U) ∧ (6 ≤ a → InSHat a U) ∧
          b5FastPot a U ≤ 12 ∧ 8 ≤ U.1.card + b5RemExtra a U) ∨
        (7 ≤ a ∧ Even (a - 1) ∧
          U = b5Board a 3 3 3 0 (by omega) le_rfl le_rfl (Nat.zero_le _))) := by
  have hT_cases : (T = mkB5' a 3 2 0 0 ∨ T = mkB5' a 2 2 1 0) ∨
      (T = mkB5' a 3 3 0 0 ∨ T = mkB5' a 2 2 2 0) := by
    rcases (b5Board_adj_iff (by omega) _ _ _ _ T).mp hT with
      ⟨_, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, _⟩
    · exact .inl (.inl (b5Board_eq_iff.mpr ⟨rfl, rfl, rfl, rfl⟩))
    · exact .inr (.inl (b5Board_eq_iff.mpr ⟨by omega, by omega, rfl, rfl⟩))
    · rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
      · exact .inl (.inr (b5Board_eq_iff.mpr ⟨by omega, by omega, rfl, rfl⟩))
      · exact .inr (.inr (b5Board_eq_iff.mpr ⟨by omega, by omega, rfl, rfl⟩))
    · omega
  classical
  dsimp only
  rcases hT_cases with hpair1 | hpair2
  · have hU : b5OpenMove3 a ha T = mkB5' a 3 2 1 0 := by
      unfold b5OpenMove3; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hpair1 hnot
    rw [hU]
    have hadj : (boardDigraph a 5).Adj T (mkB5' a 3 2 1 0) := by
      rcases hpair1 with rfl | rfl
      · exact b5Board_adj_r3 1
      · exact b5Board_adj_r1
    have hSH : InSHat a (mkB5' a 3 2 1 0) := inSHat_six
    refine ⟨hadj, .inl ⟨by simp, .inl hSH, fun _ ↦ hSH, ?_, ?_⟩⟩
    · rw [b5FastPot_of_inSHat ha hSH]; simp
    · rw [b5RemExtra_of_inSHat ha hSH]; simp
  · have hnot1 : ¬ (T = mkB5' a 3 2 0 0 ∨ T = mkB5' a 2 2 1 0) := by
      rcases hpair2 with rfl | rfl <;> simp
    rcases Nat.even_or_odd (a - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hnotOdd : ¬ Odd (a - 1) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
      have hU : b5OpenMove3 a ha T = mkB5' a 3 3 3 0 := by
        unfold b5OpenMove3; split_ifs <;> first | rfl | tauto
      rw [hU]
      have hadj : (boardDigraph a 5).Adj T (mkB5' a 3 3 3 0) := by
        rcases hpair2 with rfl | rfl <;> exact b5Board_adj_r3 3
      by_cases ha5 : a = 5
      · have hEH : InEHat a (mkB5' a 3 3 3 0) := inEHat_two (.inr (.inr (by omega)))
        refine ⟨hadj, .inl ⟨by omega, .inr hEH, fun ha6 ↦ by omega, ?_, ?_⟩⟩
        · rw [b5FastPot_of_inEHat hEH]; omega
        · rw [b5RemExtra_of_inEHat hEH]; simp
      · exact ⟨hadj, .inr ⟨by omega, ⟨m, hm⟩, rfl⟩⟩
    · have hm_odd : Odd (a - 1) := ⟨m, hm⟩
      have hU : b5OpenMove3 a ha T = mkB5' a 3 3 2 0 := by
        unfold b5OpenMove3; split_ifs <;> first | rfl | tauto
      rw [hU]
      have hadj : (boardDigraph a 5).Adj T (mkB5' a 3 3 2 0) := by
        rcases hpair2 with rfl | rfl
        · exact b5Board_adj_r3 2
        · exact b5Board_adj_r2 3
      have hSH : InSHat a (mkB5' a 3 3 2 0) := inSHat_three (hev := ⟨m - 1, by omega⟩)
      refine ⟨hadj, .inl ⟨by simp, .inl hSH, fun _ ↦ hSH, ?_, ?_⟩⟩
      · rw [b5FastPot_of_inSHat ha hSH]; simp
      · rw [b5RemExtra_of_inSHat ha hSH]; simp

/-- Fourth opening move (`n = 6`, `a ≥ 7`, `Even (a - 1)`): against every legal reply `T` to
`b5Board a 3 3 3 0`, `U = b5OpenMove4 a ha7 T` is a legal move into `InSHat a` satisfying
`b5FastPot a U ≤ 16` and `10 ≤ U.1.card + b5RemExtra a U`. -/
theorem b5Open_step6 {a : ℕ} (ha7 : 7 ≤ a) (hev : Even (a - 1)) {T : BoardState a 5}
    (hT : (boardDigraph a 5).Adj
      (b5Board a 3 3 3 0 (by omega) le_rfl le_rfl (Nat.zero_le _)) T) :
    let U := b5OpenMove4 a ha7 T
    (boardDigraph a 5).Adj T U ∧ InSHat a U ∧
      b5FastPot a U ≤ 16 ∧ 10 ≤ U.1.card + b5RemExtra a U := by
  obtain ⟨m, hm⟩ := hev
  have hev4 : Even (a - 1 - 4) := ⟨m - 2, by omega⟩
  have ha5 : 5 ≤ a := by omega
  have hT_cases : (T = mkB5' a 4 3 3 0 ∨ T = mkB5' a 3 3 3 2) ∨
      (T = mkB5' a 4 4 3 0 ∨ T = mkB5' a 3 3 3 1) ∨
      (T = mkB5' a 4 4 4 0 ∨ T = mkB5' a 3 3 3 3) := by
    rcases (b5Board_adj_iff (by omega) _ _ _ _ T).mp hT with
      ⟨_, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact .inl (.inl (b5Board_eq_iff.mpr ⟨rfl, rfl, rfl, rfl⟩))
    · exact .inr (.inl (.inl (b5Board_eq_iff.mpr ⟨by omega, by omega, rfl, rfl⟩)))
    · exact .inr (.inr (.inl (b5Board_eq_iff.mpr ⟨by omega, by omega, by omega, rfl⟩)))
    · rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
      · exact .inr (.inl (.inr (b5Board_eq_iff.mpr ⟨by omega, by omega, by omega, rfl⟩)))
      · exact .inl (.inr (b5Board_eq_iff.mpr ⟨by omega, by omega, by omega, rfl⟩))
      · exact .inr (.inr (.inr (b5Board_eq_iff.mpr ⟨by omega, by omega, by omega, rfl⟩)))
  classical
  dsimp only
  rcases hT_cases with hp1 | hp2 | hp3
  · have hU : b5OpenMove4 a ha7 T = mkB5' a 4 3 3 2 := by
      unfold b5OpenMove4; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hp1 hnot
    rw [hU]
    have hadj : (boardDigraph a 5).Adj T (mkB5' a 4 3 3 2) := by
      rcases hp1 with rfl | rfl
      · exact b5Board_adj_r4 2
      · exact b5Board_adj_r1
    have hSH : InSHat a (mkB5' a 4 3 3 2) := inSHat_four (hev := hev4)
    refine ⟨hadj, hSH, ?_, ?_⟩
    · rw [b5FastPot_of_inSHat ha5 hSH]; simp
    · rw [b5RemExtra_of_inSHat ha5 hSH]; simp
  · have hnot1 : ¬ (T = mkB5' a 4 3 3 0 ∨ T = mkB5' a 3 3 3 2) := by
      rcases hp2 with rfl | rfl <;> simp
    have hU : b5OpenMove4 a ha7 T = mkB5' a 4 4 3 1 := by
      unfold b5OpenMove4; split_ifs <;> first | rfl | tauto
    rw [hU]
    have hadj : (boardDigraph a 5).Adj T (mkB5' a 4 4 3 1) := by
      rcases hp2 with rfl | rfl
      · exact b5Board_adj_r4 1
      · exact b5Board_adj_r2 4
    have hSH : InSHat a (mkB5' a 4 4 3 1) := inSHat_three (hev := hev4)
    refine ⟨hadj, hSH, ?_, ?_⟩
    · rw [b5FastPot_of_inSHat ha5 hSH]; simp
    · rw [b5RemExtra_of_inSHat ha5 hSH]; simp
  · have hnot12 : ¬ (T = mkB5' a 4 3 3 0 ∨ T = mkB5' a 3 3 3 2) ∧
        ¬ (T = mkB5' a 4 4 3 0 ∨ T = mkB5' a 3 3 3 1) := by
      rcases hp3 with rfl | rfl <;> simp
    have hU : b5OpenMove4 a ha7 T = mkB5' a 4 4 4 3 := by
      unfold b5OpenMove4; split_ifs <;> first | rfl | tauto
    rw [hU]
    have hadj : (boardDigraph a 5).Adj T (mkB5' a 4 4 4 3) := by
      rcases hp3 with rfl | rfl
      · exact b5Board_adj_r4 3
      · exact b5Board_adj_r3 4
    have hSH : InSHat a (mkB5' a 4 4 4 3) := inSHat_two (hev := hev4)
    refine ⟨hadj, hSH, ?_, ?_⟩
    · rw [b5FastPot_of_inSHat ha5 hSH]; simp
    · rw [b5RemExtra_of_inSHat ha5 hSH]; simp

/-- Repaired opening strategy for `a ≥ 6`: from `emptyBoard a 5`, Player 1 can force `InSHat a`
at the end of Player 1's third or fourth move against every legal Player 2 play. -/
theorem lemma_start_ge_six {a : ℕ} (ha : 6 ≤ a) :
    ∃ S₁ : BoardState a 5, (boardDigraph a 5).Adj (emptyBoard a 5) S₁ ∧
      ∀ T₁ : BoardState a 5, (boardDigraph a 5).Adj S₁ T₁ →
        ∃ S₃ : BoardState a 5, (boardDigraph a 5).Adj T₁ S₃ ∧
          ∀ T₃ : BoardState a 5, (boardDigraph a 5).Adj S₃ T₃ →
            ∃ S₅ : BoardState a 5, (boardDigraph a 5).Adj T₃ S₅ ∧
              (InSHat a S₅ ∨
                ∀ T₅ : BoardState a 5, (boardDigraph a 5).Adj S₅ T₅ →
                  ∃ S₇ : BoardState a 5, (boardDigraph a 5).Adj T₅ S₇ ∧ InSHat a S₇) := by
  have ha5 : 5 ≤ a := by omega
  refine ⟨_, b5Open_step0 ha5, fun T₁ h1 ↦ ⟨_, b5Open_step2 ha5 h1, fun T₃ h3 ↦ ?_⟩⟩
  obtain ⟨hadj5, ⟨_, _, hSH6, _, _⟩ | ⟨ha7, hev, hS5⟩⟩ := b5Open_step4 ha5 h3
  · exact ⟨_, hadj5, .inl (hSH6 ha)⟩
  · refine ⟨_, hadj5, .inr fun T₅ h5 ↦ ?_⟩
    rw [hS5] at h5
    obtain ⟨hadj7, hSH7, _, _⟩ := b5Open_step6 ha7 hev h5
    exact ⟨_, hadj7, hSH7⟩

/-- Unified opening strategy for all `a ≥ 5`: from `emptyBoard a 5`, Player 1 can force the board
into `InSHat a ∪ InEHat a` at the end of Player 1's third or fourth move against every legal
Player 2 play. -/
theorem lemma_start_inSHat_or_inEHat {a : ℕ} (ha : 5 ≤ a) :
    ∃ S₁ : BoardState a 5, (boardDigraph a 5).Adj (emptyBoard a 5) S₁ ∧
      ∀ T₁ : BoardState a 5, (boardDigraph a 5).Adj S₁ T₁ →
        ∃ S₃ : BoardState a 5, (boardDigraph a 5).Adj T₁ S₃ ∧
          ∀ T₃ : BoardState a 5, (boardDigraph a 5).Adj S₃ T₃ →
            ∃ S₅ : BoardState a 5, (boardDigraph a 5).Adj T₃ S₅ ∧
              ((InSHat a S₅ ∨ InEHat a S₅) ∨
                ∀ T₅ : BoardState a 5, (boardDigraph a 5).Adj S₅ T₅ →
                  ∃ S₇ : BoardState a 5, (boardDigraph a 5).Adj T₅ S₇ ∧ InSHat a S₇) := by
  refine ⟨_, b5Open_step0 ha, fun T₁ h1 ↦ ⟨_, b5Open_step2 ha h1, fun T₃ h3 ↦ ?_⟩⟩
  obtain ⟨hadj5, ⟨_, hSE, _, _, _⟩ | ⟨ha7, hev, hS5⟩⟩ := b5Open_step4 ha h3
  · exact ⟨_, hadj5, .inl hSE⟩
  · refine ⟨_, hadj5, .inr fun T₅ h5 ↦ ?_⟩
    rw [hS5] at h5
    obtain ⟨hadj7, hSH7, _, _⟩ := b5Open_step6 ha7 hev h5
    exact ⟨_, hadj7, hSH7⟩

/-- Boundary counterexample at `a = 5`: on `BoardState 5 5`, no legal Player 1 strategy from
`emptyBoard 5 5` can guarantee leaving the board in `InSHat 5` at the end of Player 1's first,
second, third, or fourth move. -/
theorem counterexample_lemma_start_five :
    ¬ (∃ S₁ : BoardState 5 5, (boardDigraph 5 5).Adj (emptyBoard 5 5) S₁ ∧
      (InSHat 5 S₁ ∨ ∀ T₁ : BoardState 5 5, (boardDigraph 5 5).Adj S₁ T₁ →
        ∃ S₃ : BoardState 5 5, (boardDigraph 5 5).Adj T₁ S₃ ∧
          (InSHat 5 S₃ ∨ ∀ T₃ : BoardState 5 5, (boardDigraph 5 5).Adj S₃ T₃ →
            ∃ S₅ : BoardState 5 5, (boardDigraph 5 5).Adj T₃ S₅ ∧
              (InSHat 5 S₅ ∨ ∀ T₅ : BoardState 5 5, (boardDigraph 5 5).Adj S₅ T₅ →
                ∃ S₇ : BoardState 5 5, (boardDigraph 5 5).Adj T₅ S₇ ∧ InSHat 5 S₇)))) := by
  have hnotSH_u30 {u1 u2 : ℕ} {g1 : u1 ≤ 5 - 1} {g2 : u2 ≤ u1} {g3 : 0 ≤ u2} {g4 : 0 ≤ 0} :
      ¬ InSHat 5 (b5Board 5 u1 u2 0 0 g1 g2 g3 g4) := fun h ↦ by
    rcases (inSHat_five_board_iff g1 g2 g3 g4).mp h with h | h | h | h | h <;> omega
  have hkillT5 {u2 u3 u4 : ℕ} {g1 : 4 ≤ 5 - 1} {g2 : u2 ≤ 4} {g3 : u3 ≤ u2} {g4 : u4 ≤ u3}
      {S₅ : BoardState 5 5}
      (hadj5 : (boardDigraph 5 5).Adj S₅ (b5Board 5 4 u2 u3 u4 g1 g2 g3 g4))
      (h5 : ∀ T₅ : BoardState 5 5, (boardDigraph 5 5).Adj S₅ T₅ →
        ∃ S₇ : BoardState 5 5, (boardDigraph 5 5).Adj T₅ S₇ ∧ InSHat 5 S₇) : False := by
    obtain ⟨S₇, h57, hSH7⟩ := h5 _ hadj5
    have hpos := rowOpenCount_one_pos_of_inSHat hSH7
    rcases (b5Board_adj_iff (by omega) g1 g2 g3 g4 S₇).mp h57 with
      ⟨h1', _⟩ | ⟨c, hc, h7⟩ | ⟨c, hc, h7⟩ | ⟨c, hc, h7⟩
    · omega
    all_goals { rw [h7, rowOpenCount_b5Board_one] at hpos; omega }
  have hkillT3 {r1 r2 : ℕ} {g1 : r1 ≤ 5 - 1} {g2 : r2 ≤ r1}
      (hr : (r1 = 4 ∧ r2 = 0) ∨ (r1 = 3 ∧ (r2 = 1 ∨ r2 = 3)))
      (h3 : ∃ S₅ : BoardState 5 5,
        (boardDigraph 5 5).Adj (b5Board 5 r1 r2 0 0 g1 g2 (Nat.zero_le _) le_rfl) S₅ ∧
          (InSHat 5 S₅ ∨ ∀ T₅ : BoardState 5 5, (boardDigraph 5 5).Adj S₅ T₅ →
            ∃ S₇ : BoardState 5 5, (boardDigraph 5 5).Adj T₅ S₇ ∧ InSHat 5 S₇)) : False := by
    obtain ⟨S₅, h35, hSH5 | h5⟩ := h3
    · rcases (b5Board_adj_iff (by omega) g1 g2 (Nat.zero_le _) le_rfl S₅).mp h35 with
        ⟨_, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, _⟩
      · exact hnotSH_u30 hSH5
      · exact hnotSH_u30 hSH5
      · rcases (inSHat_five_board_iff _ _ _ _).mp hSH5 with h | h | h | h | h <;>
          (rcases hr with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega)
      · omega
    · rcases (b5Board_adj_iff (by omega) g1 g2 (Nat.zero_le _) le_rfl S₅).mp h35 with
        ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, _⟩
      · have hr1_eq : r1 = 3 := by omega
        subst hr1_eq
        have hr2_pos : 1 ≤ r2 := by rcases hr with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
        exact hkillT5 (u2 := r2) (u3 := 1) (u4 := 0) (g1 := le_rfl) (g2 := by omega)
          (g3 := hr2_pos) (g4 := by omega) (b5Board_adj_r3 1) h5
      · by_cases hm4 : max r1 c = 4
        · exact hkillT5 (u2 := c) (u3 := 1) (u4 := 0) (g1 := le_rfl) (g2 := by omega)
            (g3 := by omega) (g4 := by omega) (b5Board_adj_r3 1) h5
        · exact hkillT5 (u2 := c) (u3 := 0) (u4 := 0)
            (g1 := le_rfl) (g2 := by omega) (g3 := Nat.zero_le _) (g4 := le_rfl) b5Board_adj_r1 h5
      · exact hkillT5 (u2 := max r2 c) (u3 := c) (u4 := 0)
          (g1 := le_rfl) (g2 := by rcases hr with _ | ⟨_, _ | _⟩ <;> omega)
          (g3 := le_max_right _ _) (g4 := Nat.zero_le _) b5Board_adj_r1 h5
      · omega
  rintro ⟨S₁, h01, hSH1 | h1⟩
  · rw [(b5Board_adj_empty_iff (by decide) S₁).mp h01] at hSH1
    exact hnotSH_u30 hSH1
  · rw [(b5Board_adj_empty_iff (by decide) S₁).mp h01] at h1
    obtain ⟨S₃, h13, hSH3 | h3⟩ := h1 (mkB5' 5 2 0 0 0) b5Board_adj_r1
    · rcases (b5Board_adj_iff (by decide) _ _ _ _ S₃).mp h13 with
        ⟨_, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, _⟩ | ⟨c, hc, _⟩
      · exact hnotSH_u30 hSH3
      · exact hnotSH_u30 hSH3
      · omega
      · omega
    · rcases (b5Board_adj_iff (by decide) _ _ _ _ S₃).mp h13 with
        ⟨_, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, _⟩ | ⟨c, hc, _⟩
      · exact hkillT3 (.inl ⟨rfl, rfl⟩) (h3 (mkB5' 5 4 0 0 0) b5Board_adj_r1)
      · rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
        · exact hkillT3 (.inr ⟨rfl, .inl rfl⟩) (h3 (mkB5' 5 3 1 0 0) b5Board_adj_r1)
        · exact hkillT3 (.inr ⟨rfl, .inr rfl⟩) (h3 (mkB5' 5 3 3 0 0) (b5Board_adj_r2 3))
      · omega
      · omega

/-! ### 2. Unconditional Player 1 win for `a ≥ 5` (`b = 5` and `a = 5`) -/

/-- For all `a ≥ 5`, `emptyBoard a 5` is an `N`-position of `boardDigraph a 5`. -/
theorem isNPosition_emptyBoard_five {a : ℕ} (ha : 5 ≤ a) :
    (boardDigraph a 5).IsNPosition (boardDigraph_wellFounded_flip a 5) (emptyBoard a 5) := by
  obtain ⟨S₁, h01, h1⟩ := lemma_start_inSHat_or_inEHat ha
  refine ⟨S₁, h01, (Digraph.isPPosition_iff_forall_isNPosition).mpr fun T₁ hT1 ↦ ?_⟩
  obtain ⟨S₃, h13, h3⟩ := h1 T₁ hT1
  refine ⟨S₃, h13, (Digraph.isPPosition_iff_forall_isNPosition).mpr fun T₃ hT3 ↦ ?_⟩
  obtain ⟨S₅, h35, (hSH5 | hEH5) | h5⟩ := h3 T₃ hT3
  · exact ⟨S₅, h35, isPPosition_of_inSHat ha S₅ hSH5⟩
  · exact ⟨S₅, h35, isPPosition_of_inEHat ha S₅ hEH5⟩
  · refine ⟨S₅, h35, (Digraph.isPPosition_iff_forall_isNPosition).mpr fun T₅ hT5 ↦ ?_⟩
    obtain ⟨S₇, h57, hSH7⟩ := h5 T₅ hT5
    exact ⟨S₇, h57, isPPosition_of_inSHat ha S₇ hSH7⟩

/-- For every `a ≥ 5`, Player 1 has a winning strategy in the misère `(a, 5)` Erdős–Szekeres
permutation game. -/
theorem playerOneWinsMisere_five {a : ℕ} (ha : 5 ≤ a) : PlayerOneWinsMisere a 5 :=
  (playerOneWinsMisere_iff_board_isNPosition (by omega) (by decide)).mpr
    (isNPosition_emptyBoard_five ha)

/-- By board transposition symmetry, for every `b ≥ 5`, Player 1 has a winning strategy in the
misère `(5, b)` Erdős–Szekeres permutation game. -/
theorem playerOneWinsMisere_five_left {b : ℕ} (hb : 5 ≤ b) : PlayerOneWinsMisere 5 b :=
  (playerOneWinsMisere_comm (by decide) (by omega)).mpr (playerOneWinsMisere_five hb)

/-! ### 3. Explicit board & permutation strategies and move-count bounds (`2a - 2` to `4a - 6`) -/

/-- `fullBoard a 5` is the unique sink of `boardDigraph a 5` whenever `2 ≤ a`. -/
theorem eq_fullBoard_of_isSink_b5 {a : ℕ} (ha : 2 ≤ a) {S : BoardState a 5}
    (hsink : (boardDigraph a 5).IsSink S) : S = fullBoard a 5 := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, _, _, _, _, rfl⟩ := eq_b5Board a S
  rw [b5Board_eq_fullBoard_iff]
  by_contra hne
  by_cases hr1_0 : r1 = 0
  · have heq : b5Board a r1 r2 r3 r4 h1 h2 h3 h4 = emptyBoard a 5 :=
      (b5Board_eq_iff.mpr ⟨hr1_0, by omega, by omega, by omega⟩).trans
        (b5Board_zero_eq_emptyBoard a)
    rw [heq] at hsink; exact hsink _ ((b5Board_adj_empty_iff ha _).mpr rfl)
  · by_cases hlt1 : r1 < a - 1
    · exact hsink (mkB5' a (r1 + 1) r2 r3 r4) b5Board_adj_r1
    · by_cases hlt2 : r2 < r1
      · exact hsink (mkB5' a r1 r1 r3 r4) (b5Board_adj_r2 r1)
      · by_cases hlt3 : r3 < r2
        · exact hsink (mkB5' a r1 r2 r2 r4) (b5Board_adj_r3 r2)
        · exact hsink (mkB5' a r1 r2 r3 r3) (b5Board_adj_r4 r3)

/-- Explicit Player 1 board response at even board turn `n` (`a ≥ 5`), given Player 1's previous
board `S` (at odd turn `n - 1`) and the current board `T` (after Player 2's move). -/
noncomputable def b5NextBoard (a : ℕ) (ha : 5 ≤ a) (n : ℕ)
    (S T : BoardState a 5) : BoardState a 5 := by
  classical
  exact if n = 0 then mkB5' a 1 0 0 0
    else if n = 2 then mkB5' a 2 2 0 0
    else if n = 4 then b5OpenMove3 a ha T
    else if h6 : n = 6 ∧ 7 ≤ a ∧ S = mkB5' a 3 3 3 0 then b5OpenMove4 a h6.2.1 T
    else if h : (InSHat a S ∨ InEHat a S) ∧ (boardDigraph a 5).Adj S T then
      (inSHat_or_inEHat_step_bounds ha h.1 h.2).choose
    else emptyBoard a 5

/-- Odd-turn invariant along Player 1's explicit `b = 5` board strategy (`t = 2 * k + 1`). -/
def b5OddInv (a : ℕ) (ha : 5 ≤ a) (t : ℕ) (S : BoardState a 5) : Prop :=
  if t = 1 then S = mkB5' a 1 0 0 0
  else if t = 3 then S = mkB5' a 2 2 0 0
  else if t = 5 then
    (¬ (7 ≤ a ∧ S = mkB5' a 3 3 3 0) ∧ (InSHat a S ∨ InEHat a S) ∧
        b5FastPot a S ≤ 12 ∧ 8 ≤ S.1.card + b5RemExtra a S) ∨
      (7 ≤ a ∧ Even (a - 1) ∧ S = mkB5' a 3 3 3 0)
  else
    7 ≤ t ∧ (S = fullBoard a 5 ∨ InSHat a S ∨ InEHat a S) ∧
      b5FastPot a S ≤ 2 * t + 2 ∧ t + 3 ≤ S.1.card + b5RemExtra a S

private lemma card_add_b5RemExtra_le {a : ℕ} (ha : 5 ≤ a) {S : BoardState a 5}
    (hS : InSHat a S ∨ InEHat a S) : S.1.card + b5RemExtra a S ≤ 4 * a - 6 := by
  rcases hS with hSH | hEH
  · have hpos := rowOpenCount_one_pos_of_inSHat hSH
    obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, _, _, _, _, rfl⟩ := eq_b5Board a S
    simp only [rowOpenCount_b5Board_one] at hpos; rw [b5RemExtra_of_inSHat ha hSH, card_b5Board]
    simp only [rowElimCount_b5Board_one, rowElimCount_b5Board_four]; split_ifs <;> omega
  · have hcard := card_add_three_le_of_inEHat hEH
    rw [coe_fullBoard, card_boardGrid] at hcard; rw [b5RemExtra_of_inEHat hEH]; omega

private lemma b5OddInv_step {a : ℕ} (ha : 5 ≤ a) {k : ℕ} {S T : BoardState a 5}
    (hinv : b5OddInv a ha (2 * k + 1) S) (hST : (boardDigraph a 5).Adj S T) :
    let U := b5NextBoard a ha (2 * k + 2) S T
    (boardDigraph a 5).Adj T U ∧ b5OddInv a ha (2 * (k + 1) + 1) U := by
  classical dsimp only
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
  · simp only [b5OddInv, ↓reduceIte] at hinv; subst hinv
    have hU : b5NextBoard a ha 2 (mkB5' a 1 0 0 0) T = mkB5' a 2 2 0 0 := by
      unfold b5NextBoard; simp
    rw [hU]; exact ⟨b5Open_step2 ha hST, by simp [b5OddInv]⟩
  · simp only [b5OddInv, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hinv; subst hinv
    have hU : b5NextBoard a ha 4 (mkB5' a 2 2 0 0) T = b5OpenMove3 a ha T := by
      unfold b5NextBoard; simp
    rw [hU]; obtain ⟨hadj, hcases⟩ := b5Open_step4 ha hST
    refine ⟨hadj, ?_⟩
    simp only [b5OddInv, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte]
    exact hcases.imp (fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩) id
  · simp only [b5OddInv, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 3 by decide,
      ↓reduceIte] at hinv
    rcases hinv with ⟨hnot7, hSE, hpot, hrem⟩ | ⟨ha7, hev, rfl⟩
    · have h6f : ¬ ((6 : ℕ) = 6 ∧ 7 ≤ a ∧ S = mkB5' a 3 3 3 0) := fun ⟨_, h7, hS⟩ ↦ hnot7 ⟨h7, hS⟩
      have hU : b5NextBoard a ha 6 S T = (inSHat_or_inEHat_step_bounds ha hSE hST).choose := by
        unfold b5NextBoard; split_ifs <;> first | rfl | omega | tauto
      rw [hU]
      obtain ⟨hadj, hU_st, hpU, hrU⟩ := (inSHat_or_inEHat_step_bounds ha hSE hST).choose_spec
      simp only [b5OddInv, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 3 by decide,
        show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
      exact ⟨hadj, by decide, by tauto, by omega, by omega⟩
    · have h6t : (6 : ℕ) = 6 ∧ 7 ≤ a ∧ mkB5' a 3 3 3 0 = mkB5' a 3 3 3 0 := ⟨rfl, ha7, rfl⟩
      have hU : b5NextBoard a ha 6 (mkB5' a 3 3 3 0) T = b5OpenMove4 a ha7 T := by
        unfold b5NextBoard; split_ifs <;> first | rfl | omega | tauto
      rw [hU]; obtain ⟨hadj, hSH, hpU, hrU⟩ := b5Open_step6 ha7 hev hST
      simp only [b5OddInv, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 3 by decide,
        show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
      exact ⟨hadj, by decide, .inr (.inl hSH), hpU, hrU⟩
  · simp only [b5OddInv, show 2 * k + 1 ≠ 1 by omega, show 2 * k + 1 ≠ 3 by omega,
      show 2 * k + 1 ≠ 5 by omega, ↓reduceIte] at hinv
    obtain ⟨_, hS_cases, hpot, hrem⟩ := hinv
    have hSE : InSHat a S ∨ InEHat a S :=
      hS_cases.resolve_left fun hfull ↦ isSink_fullBoard a 5 T (hfull ▸ hST)
    have hU : b5NextBoard a ha (2 * k + 2) S T =
        (inSHat_or_inEHat_step_bounds ha hSE hST).choose := by
      unfold b5NextBoard; split_ifs <;> first | rfl | omega | tauto
    rw [hU]
    obtain ⟨hadj, hU_st, hpU, hrU⟩ := (inSHat_or_inEHat_step_bounds ha hSE hST).choose_spec
    simp only [b5OddInv, show 2 * (k + 1) + 1 ≠ 1 by omega, show 2 * (k + 1) + 1 ≠ 3 by omega,
      show 2 * (k + 1) + 1 ≠ 5 by omega, ↓reduceIte]
    exact ⟨hadj, by omega, by tauto, by omega, by omega⟩

private lemma b5OddInv_terminal_or_le {a : ℕ} (ha : 5 ≤ a) {k : ℕ} {S : BoardState a 5}
    (hinv : b5OddInv a ha (2 * k + 1) S) :
    (S = fullBoard a 5 → 2 * a - 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ 4 * a - 7) ∧
      (S ≠ fullBoard a 5 → 2 * k + 2 ≤ 4 * a - 8) := by
  have hfull_card : (fullBoard a 5).1.card = 4 * a - 4 := by
    rw [coe_fullBoard, card_boardGrid]; omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
  · simp only [b5OddInv, ↓reduceIte] at hinv; refine ⟨fun hf ↦ ?_, fun _ ↦ by omega⟩
    have hc := congrArg (fun X : BoardState a 5 ↦ X.1.card) (hinv.symm.trans hf)
    rw [card_b5Board, hfull_card] at hc; omega
  · simp only [b5OddInv, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hinv
    refine ⟨fun hf ↦ ?_, fun _ ↦ by omega⟩
    have hc := congrArg (fun X : BoardState a 5 ↦ X.1.card) (hinv.symm.trans hf)
    rw [card_b5Board, hfull_card] at hc; omega
  · simp only [b5OddInv, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 3 by decide,
      ↓reduceIte] at hinv; refine ⟨fun hf ↦ ?_, fun _ ↦ by omega⟩
    rcases hinv with ⟨_, hSH | hEH, _, _⟩ | ⟨ha7, _, hS3⟩
    · exact absurd hf (ne_fullBoard_of_inSHat hSH)
    · exact absurd hf (ne_fullBoard_of_inEHat hEH)
    · have hc := congrArg (fun X : BoardState a 5 ↦ X.1.card) (hS3.symm.trans hf)
      rw [card_b5Board, hfull_card] at hc; omega
  · simp only [b5OddInv, show 2 * k + 1 ≠ 1 by omega, show 2 * k + 1 ≠ 3 by omega,
      show 2 * k + 1 ≠ 5 by omega, ↓reduceIte] at hinv
    obtain ⟨_, hS_cases, hpot, hrem⟩ := hinv; refine ⟨fun hf ↦ ?_, fun hne ↦ ?_⟩
    · subst hf; rw [b5FastPot_fullBoard] at hpot
      rw [b5RemExtra_fullBoard, hfull_card] at hrem; omega
    · have := card_add_b5RemExtra_le ha (hS_cases.resolve_left hne); omega

/-- Predicate for a complete board-game run `B 0, B 1, ..., B t` (`B 0 = emptyBoard a 5`,
`B t = fullBoard a 5`) in which Player 1 follows `b5NextBoard` at even turns and Player 2 plays
arbitrary legal moves of `boardDigraph a 5` at odd turns. -/
def IsB5StrategyBoardRun (a : ℕ) (ha : 5 ≤ a) (B : ℕ → BoardState a 5) (t : ℕ) : Prop :=
  B 0 = emptyBoard a 5 ∧ B t = fullBoard a 5 ∧ (∀ s < t, B s ≠ fullBoard a 5) ∧
    (∀ s < t, Even s → B (s + 1) = b5NextBoard a ha s (B (s - 1)) (B s)) ∧
    (∀ s < t, Odd s → (boardDigraph a 5).Adj (B s) (B (s + 1)))

/-- Every complete board-game run of Player 1's explicit `b = 5` strategy (`a ≥ 5`) ends on an odd
board move `t` (Player 1 claiming `(a - 1, 4)`) with `2 * a - 3 ≤ t ≤ 4 * a - 7` (corresponding to
between `2 * a - 2` and `4 * a - 6` permutation moves). -/
theorem b5NextBoard_run_bounds {a : ℕ} (ha : 5 ≤ a) {B : ℕ → BoardState a 5} {t : ℕ}
    (hrun : IsB5StrategyBoardRun a ha B t) :
    (∀ s < t, (boardDigraph a 5).Adj (B s) (B (s + 1))) ∧
      Odd t ∧ 2 * a - 3 ≤ t ∧ t ≤ 4 * a - 7 := by
  obtain ⟨hB0, hBt, hne, hev_step, hodd_step⟩ := hrun
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    have hc := congrArg (fun X : BoardState a 5 ↦ X.1.card) (hB0.symm.trans hBt)
    rw [coe_emptyBoard, coe_fullBoard, card_boardGrid] at hc; simp at hc; omega
  have hinv_k : ∀ k : ℕ, 2 * k < t →
      (boardDigraph a 5).Adj (B (2 * k)) (B (2 * k + 1)) ∧
        b5OddInv a ha (2 * k + 1) (B (2 * k + 1)) := by
    intro k; induction k with
    | zero =>
      intro h0; have h1 := hev_step 0 h0 Even.zero
      rw [Nat.zero_sub, hB0, show b5NextBoard a ha 0 (emptyBoard a 5) (emptyBoard a 5) =
        mkB5' a 1 0 0 0 by unfold b5NextBoard; simp] at h1
      simp only [Nat.mul_zero, Nat.zero_add]; rw [hB0, h1]
      exact ⟨b5Open_step0 ha, by simp [b5OddInv]⟩
    | succ k ih =>
      intro hk; obtain ⟨_, hinv_prev⟩ := ih (by omega)
      have hadj_odd := hodd_step (2 * k + 1) (by omega) ⟨k, rfl⟩
      have heq_even := hev_step (2 * k + 2) hk ⟨k + 1, by omega⟩
      rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega] at heq_even
      obtain ⟨hadj_even, hinv_next⟩ := b5OddInv_step ha hinv_prev hadj_odd
      rw [← heq_even] at hadj_even hinv_next; exact ⟨hadj_even, hinv_next⟩
  have hodd_t : Odd t := by
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | hodd
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hadj_last := hodd_step (2 * m + 1) (by omega) ⟨m, rfl⟩
      rw [show m + 1 + (m + 1) = 2 * m + 2 by omega] at hBt
      have hadj_after := (b5OddInv_step ha (hinv_k m (by omega)).2 hadj_last).1
      rw [hBt] at hadj_after; exact absurd hadj_after (isSink_fullBoard a 5 _)
    · exact hodd
  have hall_adj : ∀ s < t, (boardDigraph a 5).Adj (B s) (B (s + 1)) := fun s hs ↦ by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | hodds
    · rw [show k + k = 2 * k by omega]; exact (hinv_k k (by omega)).1
    · exact hodd_step s hs hodds
  obtain ⟨k, rfl⟩ := hodd_t
  obtain ⟨hlo, hhi⟩ := (b5OddInv_terminal_or_le ha (hinv_k k (by omega)).2).1 hBt
  exact ⟨hall_adj, ⟨k, rfl⟩, hlo, hhi⟩

/-- Non-vacuity of `IsB5StrategyBoardRun`: for every `a ≥ 5`, there exists a complete legal board
run following `b5NextBoard` from `emptyBoard a 5` to `fullBoard a 5`. -/
theorem exists_b5StrategyBoardRun {a : ℕ} (ha : 5 ≤ a) :
    ∃ (B : ℕ → BoardState a 5) (t : ℕ), IsB5StrategyBoardRun a ha B t := by
  classical
  have hnextP2 (S : BoardState a 5) :
      S ≠ fullBoard a 5 → ∃ T : BoardState a 5, (boardDigraph a 5).Adj S T := fun hne ↦ by
    by_contra! hsink; exact hne (eq_fullBoard_of_isSink_b5 (by omega) hsink)
  let step : ℕ → BoardState a 5 × BoardState a 5 → BoardState a 5 × BoardState a 5 :=
    fun s ⟨prev, curr⟩ ↦
      if hfull : curr = fullBoard a 5 then (curr, curr)
      else if Even s then (curr, b5NextBoard a ha s prev curr)
      else (curr, (hnextP2 curr hfull).choose)
  let seq : ℕ → BoardState a 5 × BoardState a 5 :=
    Nat.rec (emptyBoard a 5, emptyBoard a 5) step
  let B : ℕ → BoardState a 5 := fun s ↦ (seq s).2
  have hB0 : B 0 = emptyBoard a 5 := rfl
  have hprev : ∀ s, (seq (s + 1)).1 = B s := fun s ↦ by
    change (step s (seq s)).1 = (seq s).2; rcases seq s with ⟨prev, curr⟩
    dsimp only [step]; split_ifs <;> rfl
  have hreach : ∃ t ≤ 4 * a - 7, B t = fullBoard a 5 := by
    by_contra! hno
    have hinv_k : ∀ k : ℕ, 2 * k + 1 ≤ 4 * a - 6 → b5OddInv a ha (2 * k + 1) (B (2 * k + 1)) := by
      intro k; induction k with
      | zero =>
        intro _; have h0ne : B 0 ≠ fullBoard a 5 := hno 0 (by omega)
        have hB1 : B 1 = b5NextBoard a ha 0 (seq 0).1 (B 0) := by
          change (step 0 (seq 0)).2 = _; dsimp only [step]
          rw [dite_eq_right_of_eq_false (eq_false h0ne),
            ite_eq_left_iff.mpr fun h ↦ absurd Even.zero h]
        simp only [Nat.mul_zero, Nat.zero_add]; rw [hB1, hB0]; unfold b5NextBoard; simp [b5OddInv]
      | succ k ih =>
        intro hk; have hprev_inv := ih (by omega)
        have h1ne : B (2 * k + 1) ≠ fullBoard a 5 := fun hf ↦
          hno (2 * k + 1) ((b5OddInv_terminal_or_le ha hprev_inv).1 hf).2 hf
        have hB_even : B (2 * k + 2) = (hnextP2 (B (2 * k + 1)) h1ne).choose := by
          change (step (2 * k + 1) (seq (2 * k + 1))).2 = _; dsimp only [step]
          rw [dite_eq_right_of_eq_false (eq_false h1ne),
            ite_eq_right_iff.mpr fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
        have hadj1 : (boardDigraph a 5).Adj (B (2 * k + 1)) (B (2 * k + 2)) := by
          rw [hB_even]; exact (hnextP2 (B (2 * k + 1)) h1ne).choose_spec
        have h2ne : B (2 * k + 2) ≠ fullBoard a 5 := fun hf ↦
          isSink_fullBoard a 5 _ (hf ▸ (b5OddInv_step ha hprev_inv hadj1).1)
        have hB_odd : B (2 * (k + 1) + 1) =
            b5NextBoard a ha (2 * k + 2) (B (2 * k + 1)) (B (2 * k + 2)) := by
          change (step (2 * k + 2) (seq (2 * k + 2))).2 = _; dsimp only [step]
          rw [dite_eq_right_of_eq_false (eq_false h2ne),
            ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨k + 1, by omega⟩ hnot, hprev (2 * k + 1)]
        rw [hB_odd]; exact (b5OddInv_step ha hprev_inv hadj1).2
    have hinvK := hinv_k (2 * a - 4) (by omega)
    have hKne : B (2 * (2 * a - 4) + 1) ≠ fullBoard a 5 := hno (2 * (2 * a - 4) + 1) (by omega)
    have := (b5OddInv_terminal_or_le ha hinvK).2 hKne; omega
  let t₀ := Nat.find hreach
  obtain ⟨_, hBt₀⟩ := Nat.find_spec hreach
  have hlt_ne : ∀ s < t₀, B s ≠ fullBoard a 5 := fun s hs hf ↦
    Nat.find_min hreach hs ⟨hs.le.trans (Nat.find_spec hreach).1, hf⟩
  refine ⟨B, t₀, hB0, hBt₀, hlt_ne, fun s hs hev ↦ ?_, fun s hs hodd ↦ ?_⟩
  · have hs_ne := hlt_ne s hs; change (step s (seq s)).2 = _; dsimp only [step]
    rw [dite_eq_right_of_eq_false (eq_false hs_ne),
      ite_eq_left_iff.mpr fun hnot ↦ absurd hev hnot]
    rcases s with _ | s'
    · unfold b5NextBoard; simp
    · rw [hprev s', Nat.add_sub_cancel]
  · have hs_ne := hlt_ne s hs
    have hBs1 : B (s + 1) = (hnextP2 (B s) hs_ne).choose := by
      change (step s (seq s)).2 = _; dsimp only [step]
      rw [dite_eq_right_of_eq_false (eq_false hs_ne),
        ite_eq_right_iff.mpr fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hodd)]
    rw [hBs1]; exact (hnextP2 (B s) hs_ne).choose_spec

/-- Previous-turn eliminated board region reconstructed from `π : Equiv.Perm (Fin (m + 1))` by
restricting Seidenberg pairs to the first `m` indices `i.castSucc`. -/
def prevSeidenbergElimSet {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin m)).biUnion fun i ↦
    Finset.Icc 1 (incEndLen π i.castSucc) ×ˢ Finset.Icc 1 (decEndLen π i.castSucc)

theorem prevSeidenbergElimSet_def {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    prevSeidenbergElimSet π = (Finset.univ : Finset (Fin m)).biUnion fun i ↦
      Finset.Icc 1 (incEndLen π i.castSucc) ×ˢ Finset.Icc 1 (decEndLen π i.castSucc) := by rfl

@[simp]
theorem prevSeidenbergElimSet_extendPerm {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (v : Fin (m + 1)) :
    prevSeidenbergElimSet (extendPerm π₀ v) = seidenbergElimSet π₀ := by
  simp [prevSeidenbergElimSet, seidenbergElimSet_def]

private lemma isBoardState_prevSeidenbergElimSet {a m : ℕ} (ha0 : 0 < a)
    (π : Equiv.Perm (Fin (m + 1))) (hav : ¬ HasForbiddenMonotone a 5 π) :
    IsBoardState a 5 (prevSeidenbergElimSet π) := by
  have hsub_curr : prevSeidenbergElimSet π ⊆ seidenbergElimSet π := fun p hp ↦ by
    simp only [prevSeidenbergElimSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨i, ⟨h1, hi1⟩, ⟨h2, hi2⟩⟩ := hp
    exact mem_seidenbergElimSet.mpr ⟨h1, h2, i.castSucc, hi1, hi2⟩
  refine ⟨hsub_curr.trans (avoidsPermToBoard ha0 (by decide) ⟨⟨m + 1, π⟩, hav⟩).2.1,
    fun q hq p hp ↦ ?_⟩
  simp only [prevSeidenbergElimSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_Icc] at hq ⊢
  obtain ⟨i, ⟨_, hqi1⟩, ⟨_, hqi2⟩⟩ := hq
  obtain ⟨hp1, hpq1, hp2, hpq2⟩ := mem_rectTo.mp hp
  exact ⟨i, ⟨hp1, hpq1.trans hqi1⟩, ⟨hp2, hpq2.trans hqi2⟩⟩

private def prevBoardOfAvoidsPerm {a : ℕ} (ha0 : 0 < a) : AvoidsPerm a 5 → BoardState a 5
  | ⟨⟨0, _⟩, _⟩ => emptyBoard a 5
  | ⟨⟨_ + 1, π⟩, hav⟩ => ⟨prevSeidenbergElimSet π, isBoardState_prevSeidenbergElimSet ha0 π hav⟩

private lemma prevBoardOfAvoidsPerm_step {a : ℕ} (ha0 : 0 < a) (p q : AvoidsPerm a 5)
    (v : Fin (p.1.1 + 1)) (hq : q.1 = ⟨p.1.1 + 1, extendPerm p.1.2 v⟩) :
    prevBoardOfAvoidsPerm ha0 q = avoidsPermToBoard ha0 (by decide) p := by
  rcases p with ⟨⟨m, π₀⟩, _⟩; rcases q with ⟨⟨k, π₁⟩, _⟩; dsimp only at hq; cases hq
  exact Subtype.ext (prevSeidenbergElimSet_extendPerm π₀ v)

private lemma exists_perm_move_of_board_adj {a n : ℕ} (ha0 : 0 < a)
    {π : Equiv.Perm (Fin n)} (hav : ¬ HasForbiddenMonotone a 5 π) {U : BoardState a 5}
    (hadj : (boardDigraph a 5).Adj (avoidsPermToBoard ha0 (by decide) ⟨⟨n, π⟩, hav⟩) U) :
    ∃ (v : Fin (n + 1)) (hav' : ¬ HasForbiddenMonotone a 5 (extendPerm π v)),
      avoidsPermToBoard ha0 (by decide) ⟨⟨n + 1, extendPerm π v⟩, hav'⟩ = U := by
  obtain ⟨⟨⟨m, ω⟩, hav'⟩, ⟨v, hv⟩, hU⟩ :=
    (perm_board_bisimulation ha0 (by decide) ⟨⟨n, π⟩, hav⟩).2 U hadj
  dsimp only at hv; cases hv; exact ⟨v, hav', hU⟩

/-- Explicit winning Player 1 permutation strategy for the `(a, 5)` Erdős–Szekeres game (`a ≥ 5`),
lifting `b5NextBoard` via the Seidenberg board bisimulation. -/
noncomputable def permStrategyB5 (a : ℕ) : PermStrategy := fun n π ↦ by
  classical
  exact if ha : 5 ≤ a then
    if hav : ¬ HasForbiddenMonotone a 5 π then
      let p : AvoidsPerm a 5 := ⟨⟨n, π⟩, hav⟩
      let U := b5NextBoard a ha n (prevBoardOfAvoidsPerm (by omega) p)
        (avoidsPermToBoard (by omega) (by decide) p)
      if hadj : (boardDigraph a 5).Adj (avoidsPermToBoard (by omega) (by decide) p) U then
        (exists_perm_move_of_board_adj (by omega) hav hadj).choose
      else 0
    else 0
  else 0

private lemma permStrategyB5_step {a : ℕ} (ha : 5 ≤ a) (p : AvoidsPerm a 5)
    (hadj : (boardDigraph a 5).Adj (avoidsPermToBoard (by omega) (by decide) p)
      (b5NextBoard a ha p.1.1 (prevBoardOfAvoidsPerm (by omega) p)
        (avoidsPermToBoard (by omega) (by decide) p))) :
    let v := permStrategyB5 a p.1.1 p.1.2
    ∃ hav' : ¬ HasForbiddenMonotone a 5 (extendPerm p.1.2 v),
      avoidsPermToBoard (by omega) (by decide) ⟨⟨p.1.1 + 1, extendPerm p.1.2 v⟩, hav'⟩ =
        b5NextBoard a ha p.1.1 (prevBoardOfAvoidsPerm (by omega) p)
          (avoidsPermToBoard (by omega) (by decide) p) := by
  classical
  rcases p with ⟨⟨n, π⟩, hav⟩
  have hv : permStrategyB5 a n π =
      (exists_perm_move_of_board_adj (by omega) hav hadj).choose := by
    dsimp only at hadj; unfold permStrategyB5; split_ifs; dsimp only
    split_ifs with h'
    · rfl
    · exact absurd hadj h'
  dsimp only; rw [hv]; exact (exists_perm_move_of_board_adj (by omega) hav hadj).choose_spec

private lemma permStrategyB5_trace_inv {a : ℕ} (ha : 5 ≤ a) (τ : PermStrategy) :
    let N := gameEndTurn a 5 (by omega) (by decide) (permStrategyB5 a) τ
    ∀ k : ℕ, 2 * k < N →
      ∃ hav : ¬ HasForbiddenMonotone a 5 (playTrace (permStrategyB5 a) τ (2 * k + 1)).2,
        2 * k + 1 < N ∧
          b5OddInv a ha (2 * k + 1)
            (avoidsPermToBoard (by omega) (by decide)
              ⟨playTrace (permStrategyB5 a) τ (2 * k + 1), hav⟩) := by
  intro N k
  let σ := permStrategyB5 a
  have ha0 : 0 < a := by omega
  have hb0 : 0 < 5 := by decide
  induction k with
  | zero =>
    intro _
    have hav0 : ¬ HasForbiddenMonotone a 5 (playTrace σ τ 0).2 :=
      not_hasForbiddenMonotone_zero a 5
    let p0 : AvoidsPerm a 5 := ⟨playTrace σ τ 0, hav0⟩
    have hp0_fst : p0.1.1 = 0 := rfl
    have hp0_eq : p0 = ⟨initPermPos, not_hasForbiddenMonotone_zero a 5⟩ :=
      Subtype.ext (playTrace_zero σ τ)
    have hadj0 : (boardDigraph a 5).Adj (avoidsPermToBoard ha0 hb0 p0)
        (b5NextBoard a ha p0.1.1 (prevBoardOfAvoidsPerm ha0 p0)
          (avoidsPermToBoard ha0 hb0 p0)) := by
      rw [hp0_fst, hp0_eq, avoidsPermToBoard_init ha0 hb0,
        show b5NextBoard a ha 0 _ (emptyBoard a 5) = mkB5' a 1 0 0 0 by unfold b5NextBoard; simp]
      exact b5Open_step0 ha
    obtain ⟨hav1', hboard1⟩ := permStrategyB5_step ha p0 hadj0
    have hpt1 : playTrace σ τ 1 =
        ⟨p0.1.1 + 1, extendPerm p0.1.2 (σ p0.1.1 p0.1.2)⟩ :=
      playTrace_succ_of_even Even.zero
    have hav1 : ¬ HasForbiddenMonotone a 5 (playTrace σ τ 1).2 := by rw [hpt1]; exact hav1'
    have h1lt : 1 < N := lt_of_le_of_ne (one_le_gameEndTurn ha0 hb0 σ τ) fun heq ↦
      hav1 (heq ▸ hasForbiddenMonotone_gameEndTurn ha0 hb0 σ τ)
    refine ⟨hav1, h1lt, ?_⟩
    have hq_eq : (⟨playTrace σ τ 1, hav1⟩ : AvoidsPerm a 5) =
        ⟨⟨p0.1.1 + 1, extendPerm p0.1.2 (σ p0.1.1 p0.1.2)⟩, hav1'⟩ := Subtype.ext hpt1
    rw [hq_eq, hboard1, hp0_fst]; unfold b5NextBoard; simp [b5OddInv]
  | succ k ih =>
    intro hk_lt; obtain ⟨hav_odd, _, hinv_prev⟩ := ih (by omega)
    have hav_even : ¬ HasForbiddenMonotone a 5 (playTrace σ τ (2 * k + 2)).2 :=
      not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hk_lt
    let p_odd : AvoidsPerm a 5 := ⟨playTrace σ τ (2 * k + 1), hav_odd⟩
    let p_even : AvoidsPerm a 5 := ⟨playTrace σ τ (2 * k + 2), hav_even⟩
    have hpt_even : p_even.1 = ⟨p_odd.1.1 + 1, extendPerm p_odd.1.2 (τ p_odd.1.1 p_odd.1.2)⟩ :=
      playTrace_succ_of_odd (σ := σ) (τ := τ) (t := 2 * k + 1) ⟨k, rfl⟩
    have hadj_odd : (boardDigraph a 5).Adj (avoidsPermToBoard ha0 hb0 p_odd)
        (avoidsPermToBoard ha0 hb0 p_even) :=
      (perm_board_bisimulation ha0 hb0 p_odd).1 p_even ⟨_, hpt_even⟩
    have hprev_eq := prevBoardOfAvoidsPerm_step ha0 p_odd p_even _ hpt_even
    have hn_eq : p_even.1.1 = 2 * k + 2 := fst_playTrace σ τ (2 * k + 2)
    obtain ⟨hadj_even, hinv_next⟩ := b5OddInv_step ha hinv_prev hadj_odd
    have hadj_even' : (boardDigraph a 5).Adj (avoidsPermToBoard ha0 hb0 p_even)
        (b5NextBoard a ha p_even.1.1 (prevBoardOfAvoidsPerm ha0 p_even)
          (avoidsPermToBoard ha0 hb0 p_even)) := by rw [hn_eq, hprev_eq]; exact hadj_even
    obtain ⟨hav_next', hboard_next⟩ := permStrategyB5_step ha p_even hadj_even'
    have hpt_next : playTrace σ τ (2 * (k + 1) + 1) =
        ⟨p_even.1.1 + 1, extendPerm p_even.1.2 (σ p_even.1.1 p_even.1.2)⟩ :=
      playTrace_succ_of_even (σ := σ) (τ := τ) (t := 2 * k + 2) ⟨k + 1, by omega⟩
    have hav_next : ¬ HasForbiddenMonotone a 5 (playTrace σ τ (2 * (k + 1) + 1)).2 := by
      rw [hpt_next]; exact hav_next'
    have hnext_lt : 2 * (k + 1) + 1 < N := lt_of_le_of_ne (by omega) fun heq ↦
      hav_next (heq ▸ hasForbiddenMonotone_gameEndTurn ha0 hb0 σ τ)
    refine ⟨hav_next, hnext_lt, ?_⟩
    have hq_eq : (⟨playTrace σ τ (2 * (k + 1) + 1), hav_next⟩ : AvoidsPerm a 5) =
        ⟨⟨p_even.1.1 + 1, extendPerm p_even.1.2 (σ p_even.1.1 p_even.1.2)⟩, hav_next'⟩ :=
      Subtype.ext hpt_next
    rw [hq_eq, hboard_next, hn_eq, hprev_eq]; exact hinv_next

/-- For all `a ≥ 5`, `permStrategyB5 a` is an explicit winning misère strategy for Player 1 in the
`(a, 5)` Erdős–Szekeres permutation game. -/
theorem isWinningMisereStrategyP1_permStrategyB5 {a : ℕ} (ha : 5 ≤ a) :
    IsWinningMisereStrategyP1 a 5 (permStrategyB5 a) := by
  rw [isWinningMisereStrategyP1_iff_gameEndTurn (by omega) (by decide)]
  intro τ; by_contra hnotEven; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnotEven
  obtain ⟨_, hlt, _⟩ := permStrategyB5_trace_inv ha τ k (by omega); omega

/-- Unconditional upper move-count bound: for all `a ≥ 5` and every Player 2 strategy
`τ : PermStrategy`, `permStrategyB5 a` wins in at most `4 * a - 6` permutation moves. -/
theorem permStrategyB5_gameEndTurn_le {a : ℕ} (ha : 5 ≤ a) (τ : PermStrategy) :
    gameEndTurn a 5 (by omega) (by decide) (permStrategyB5 a) τ ≤ 4 * a - 6 := by
  set N := gameEndTurn a 5 (by omega) (by decide) (permStrategyB5 a) τ
  have hev : Even N :=
    (isWinningMisereStrategyP1_iff_gameEndTurn (by omega) (by decide) (permStrategyB5 a)).mp
      (isWinningMisereStrategyP1_permStrategyB5 ha) τ
  have h1le := one_le_gameEndTurn (a := a) (b := 5) (by omega) (by decide) (permStrategyB5 a) τ
  obtain ⟨m, hm⟩ := hev; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hav_odd, _, hinv⟩ := permStrategyB5_trace_inv ha τ k (by omega)
  obtain ⟨hfull_bds, hne_bds⟩ := b5OddInv_terminal_or_le ha hinv
  by_cases hf : avoidsPermToBoard (by omega) (by decide)
      ⟨playTrace (permStrategyB5 a) τ (2 * k + 1), hav_odd⟩ = fullBoard a 5
  · have := (hfull_bds hf).2; omega
  · have := hne_bds hf; omega

/-- Full two-sided move-count bounds (`2 * a - 2` to `4 * a - 6` permutation moves): for all
`a ≥ 5` and any Player 2 strategy `τ` that does not make an unforced losing move when an avoiding
extension still exists at turn `gameEndTurn - 1`, the game under `permStrategyB5 a` ends after `N`
moves with `Even N` and `2 * a - 2 ≤ N ≤ 4 * a - 6`. -/
theorem permStrategyB5_gameEndTurn_bounds {a : ℕ} (ha : 5 ≤ a) (τ : PermStrategy)
    (hno_unforced :
      let N := gameEndTurn a 5 (by omega) (by decide) (permStrategyB5 a) τ
      ∀ v, HasForbiddenMonotone a 5
        (extendPerm (playTrace (permStrategyB5 a) τ (N - 1)).2 v)) :
    let N := gameEndTurn a 5 (by omega) (by decide) (permStrategyB5 a) τ
    Even N ∧ 2 * a - 2 ≤ N ∧ N ≤ 4 * a - 6 := by
  intro N
  have hev : Even N :=
    (isWinningMisereStrategyP1_iff_gameEndTurn (by omega) (by decide) (permStrategyB5 a)).mp
      (isWinningMisereStrategyP1_permStrategyB5 ha) τ
  have h1le := one_le_gameEndTurn (a := a) (b := 5) (by omega) (by decide) (permStrategyB5 a) τ
  obtain ⟨m, hm⟩ := hev; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsub : N - 1 = 2 * k + 1 := by omega
  obtain ⟨hav_odd, _, hinv⟩ := permStrategyB5_trace_inv ha τ k (by omega)
  let p_end : AvoidsPerm a 5 := ⟨playTrace (permStrategyB5 a) τ (2 * k + 1), hav_odd⟩
  have hsink : (boardDigraph a 5).IsSink (avoidsPermToBoard (by omega) (by decide) p_end) := by
    intro T hadj; obtain ⟨v, hav', _⟩ := exists_perm_move_of_board_adj (by omega) hav_odd hadj
    have hforb := hno_unforced; dsimp only at hforb; rw [hsub] at hforb; exact hav' (hforb v)
  have hfull : avoidsPermToBoard (by omega) (by decide) p_end = fullBoard a 5 :=
    eq_fullBoard_of_isSink_b5 (by omega) hsink
  obtain ⟨hlo, hhi⟩ := (b5OddInv_terminal_or_le ha hinv).1 hfull
  exact ⟨⟨k + 1, hm⟩, by omega, by omega⟩

end Papers.arxiv_2411_17875
