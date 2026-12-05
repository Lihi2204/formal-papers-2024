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

public import Papers.arxiv_2411_17875.FourStrategy
public import Papers.arxiv_2411_17875.FiveStrategy

/-!
# Normal Play, Permutation Uniqueness, and `{R, B, P}` Boundary Words

This module formalizes Section 2 (lines 234–238) and Sections 7.1–7.2 (`\label{S:other}`, lines
1481–1495) of Lara Pudwell, *On an Erdős-Szekeres Game* (`arXiv:2411.17875`, DMTCS vol. 27:1,
2026), under standard Lean axioms:

1. **Normal-play equivalence (Section 7.1)**: explicit strategy functor `normalFromMisereStrategy`
   establishing equivalence between normal play on `(a, b)` and misère play on `(a - 1, b - 1)`
   for `2 ≤ a`, `2 ≤ b`, determinacy, transpose symmetry, the direct `b = 2` normal-play
   Player 2 strategy `normalStrategyB2P2` (`J_2` on turn 2), and winners for `b ∈ {2, 3, 4, 5, 6}`.
2. **Permutation uniqueness, non-uniqueness, and `{R, B, P}` boundary words (Sections 2 & 7.2)**:
   injectivity of `avoidsPermToBoard` when `b = 2`, explicit non-uniqueness for all `3 ≤ a`,
   `3 ≤ b` (`132`/`312` and `213`/`231`), and the southeast boundary-word encoding matching
   `π = 163425 ↦ RPRPB` together with the Albert et al. language constraints (contains `P` when
   nonempty, never starts with `B`, never ends with `R`, and never contains `RB`).

## Source correspondence

- `ESgame_final.tex`:
  - Section 2 (lines 234–238): non-uniqueness (`132` vs `312`) and `{R, B, P}` boundary words.
  - Section 7.1 (lines 1481–1490): normal-play reduction to misère `(a - 1, b - 1)` and winners
    for `2 ≤ b ≤ 6`.
  - Section 7.2 (lines 1492–1495): uniqueness for `b = 2` vs non-uniqueness for `a, b ≥ 3`.

## Formalization Notes

- Section 7.2 (line 1494) asserts that permutations producing a given board shading are unique
  when `b = 2` and `b = 3`. For `b = 3` and any `a ≥ 3`, this contradicts Section 2 (line 234):
  both `132` and `312` eliminate `[1, 2] × [1, 2]`, and both `213` and `231` share the exact same
  shaded set `{(1, 1), (1, 2), (2, 1)}` and eliminated board state (`perm213 ≠ perm231`). Here we
  prove uniqueness for `b = 2` and non-injectivity of `avoidsPermToBoard` for all `3 ≤ a`, `3 ≤ b`.
-/

public section

open Function

namespace Papers.arxiv_2411_17875

/-! ### 1. Normal-play equivalence with misère `(a - 1, b - 1)` -/

section NormalPlay

/-- Given a misère strategy `σ` for `(a - 1, b - 1)`, plays `σ` while `(a - 1, b - 1)` is avoided,
appends `Fin.last n` once `I_{a - 1}` appears, and appends `0` once `J_{b - 1}` appears. -/
def normalFromMisereStrategy (a b : ℕ) (σ : PermStrategy) : PermStrategy := fun n π ↦
  if ha' : 0 < a - 1 then
    if π.ContainsPattern (PatternPerm.increasingPerm (a - 1) ha') then Fin.last n
    else if hb' : 0 < b - 1 then
      if π.ContainsPattern (PatternPerm.decreasingPerm (b - 1) hb') then 0 else σ n π
    else σ n π
  else if hb' : 0 < b - 1 then
    if π.ContainsPattern (PatternPerm.decreasingPerm (b - 1) hb') then 0 else σ n π
  else σ n π

/-- While `π` avoids `(a - 1, b - 1)`, `normalFromMisereStrategy a b σ` agrees with `σ`. -/
theorem normalFromMisereStrategy_eq_of_not_hasForbidden {a b n : ℕ} {σ : PermStrategy}
    {π : Equiv.Perm (Fin n)} (h : ¬ HasForbiddenMonotone (a - 1) (b - 1) π) :
    normalFromMisereStrategy a b σ n π = σ n π := by
  unfold normalFromMisereStrategy; split_ifs with ha' hcI hb' hcJ hb' hcJ
  · exact absurd (.inl ⟨ha', hcI⟩) h
  · exact absurd (.inr ⟨hb', hcJ⟩) h
  · rfl
  · rfl
  · exact absurd (.inr ⟨hb', hcJ⟩) h
  · rfl
  · rfl

/-- If `π` avoids `(a - 1, b - 1)` (`2 ≤ a`, `2 ≤ b`), no `extendPerm π v` contains `(a, b)`. -/
theorem not_hasForbiddenMonotone_extendPerm_of_not_pred {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {π : Equiv.Perm (Fin n)} (h : ¬ HasForbiddenMonotone (a - 1) (b - 1) π) (v : Fin (n + 1)) :
    ¬ HasForbiddenMonotone a b (extendPerm π v) := by
  have hlen : ∀ i : Fin n, incEndLen π i < a - 1 ∧ decEndLen π i < b - 1 := by
    have h' := (hasForbiddenMonotone_iff_exists_endLen (by omega) (by omega) π).not.mp h
    push Not at h'; exact h'
  have hnot : ¬ HasForbiddenMonotone a b π := by
    rw [hasForbiddenMonotone_iff_exists_endLen (by omega) (by omega)]; push Not
    intro i; have := hlen i; omega
  rw [hasForbiddenMonotone_extendPerm_iff (by omega) (by omega)]
  simp only [hnot, false_or, not_or, not_le, incEndLen_extendPerm_last, decEndLen_extendPerm_last]
  have hs1 : (Finset.univ.filter fun i : Fin n ↦ (π i).val < v.val).sup (incEndLen π) ≤ a - 2 :=
    Finset.sup_le fun i _ ↦ by have := (hlen i).1; omega
  have hs2 : (Finset.univ.filter fun i : Fin n ↦ v.val ≤ (π i).val).sup (decEndLen π) ≤ b - 2 :=
    Finset.sup_le fun i _ ↦ by have := (hlen i).2; omega
  omega

/-- Once `π` contains `I_{a - 1}` or `J_{b - 1}` (`2 ≤ a`, `2 ≤ b`), playing
`normalFromMisereStrategy a b σ` immediately completes `I_a` or `J_b`. -/
theorem hasForbiddenMonotone_extendPerm_normalFromMisere {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (σ : PermStrategy) {π : Equiv.Perm (Fin n)} (h : HasForbiddenMonotone (a - 1) (b - 1) π) :
    HasForbiddenMonotone a b (extendPerm π (normalFromMisereStrategy a b σ n π)) := by
  have ha' : 0 < a - 1 := by omega
  have hb' : 0 < b - 1 := by omega
  rw [hasForbiddenMonotone_extendPerm_iff (by omega) (by omega)]
  by_cases hcI : π.ContainsPattern (PatternPerm.increasingPerm (a - 1) ha')
  · have hm : normalFromMisereStrategy a b σ n π = Fin.last n := by
      unfold normalFromMisereStrategy; rw [dite_eq_left ha', ite_eq_left hcI]
    obtain ⟨i, hi⟩ := (containsPattern_increasingPerm_iff ha' π).mp hcI
    refine .inr (.inl ?_); rw [hm, incEndLen_extendPerm_last, Fin.val_last]
    have := Finset.le_sup (s := Finset.univ.filter fun j : Fin n ↦ (π j).val < n)
      (f := incEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (π i).isLt⟩); omega
  · have hcJ := ((hasForbiddenMonotone_iff ha' hb' π).mp h).resolve_left hcI
    have hm : normalFromMisereStrategy a b σ n π = 0 := by
      unfold normalFromMisereStrategy
      rw [dite_eq_left ha', ite_eq_right hcI, dite_eq_left hb', ite_eq_left hcJ]
    obtain ⟨i, hi⟩ := (containsPattern_decreasingPerm_iff hb' π).mp hcJ
    refine .inr (.inr ?_); rw [hm, decEndLen_extendPerm_last]
    have := Finset.le_sup
      (s := Finset.univ.filter fun j : Fin n ↦ (0 : Fin (n + 1)).val ≤ (π j).val)
      (f := decEndLen π) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.zero_le _⟩); omega

private lemma normalFromMisereStrategy_trace_step {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {σ τ σ' τ' : PermStrategy} (T : ℕ)
    (hT : T = gameEndTurn (a - 1) (b - 1) (by omega) (by omega) σ τ)
    (hagree : ∀ t ≤ T, playTrace σ' τ' t = playTrace σ τ t)
    (hnext : HasForbiddenMonotone a b (playTrace σ' τ' (T + 1)).2) :
    gameEndTurn a b (by omega) (by omega) σ' τ' = T + 1 := by
  refine (gameEndTurn_eq_iff (by omega) (by omega)).mpr ⟨hnext, fun s hs ↦ ?_⟩
  cases s with
  | zero => exact not_hasForbiddenMonotone_zero a b
  | succ s =>
    rw [playTrace_succ]
    exact not_hasForbiddenMonotone_extendPerm_of_not_pred ha hb (by
      rw [hagree s (by omega)]
      exact not_hasForbiddenMonotone_of_lt_gameEndTurn (by omega) (by omega) (by omega)) _

/-- A winning misère strategy for Player 1 on `(a - 1, b - 1)` lifts to normal play on `(a, b)`. -/
theorem isWinningNormalStrategyP1_normalFromMisereStrategy {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {σ : PermStrategy} (hσ : IsWinningMisereStrategyP1 (a - 1) (b - 1) σ) :
    IsWinningNormalStrategyP1 a b (normalFromMisereStrategy a b σ) := by
  have ha' : 0 < a - 1 := by omega
  have hb' : 0 < b - 1 := by omega
  let σ' := normalFromMisereStrategy a b σ
  rw [isWinningNormalStrategyP1_iff_gameEndTurn (by omega) (by omega)]; intro τ
  set T := gameEndTurn (a - 1) (b - 1) ha' hb' σ τ
  have hTeven : Even T := (isWinningMisereStrategyP1_iff_gameEndTurn ha' hb' σ).mp hσ τ
  have hagree : ∀ t ≤ T, playTrace σ' τ t = playTrace σ τ t := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ rfl
    | succ t ih =>
      intro ht; rw [playTrace_succ, playTrace_succ, ih (by omega)]; congr 2; split_ifs
      · exact normalFromMisereStrategy_eq_of_not_hasForbidden
          (not_hasForbiddenMonotone_of_lt_gameEndTurn ha' hb' (by omega))
      · rfl
  have hforb : HasForbiddenMonotone a b (playTrace σ' τ (T + 1)).2 := by
    rw [playTrace_succ_of_even hTeven]
    exact hasForbiddenMonotone_extendPerm_normalFromMisere ha hb σ
      (hagree T le_rfl ▸ hasForbiddenMonotone_gameEndTurn ha' hb' σ τ)
  rw [normalFromMisereStrategy_trace_step ha hb T rfl hagree hforb]; exact hTeven.add_one

/-- A winning misère strategy for Player 2 on `(a - 1, b - 1)` lifts to normal play on `(a, b)`. -/
theorem isWinningNormalStrategyP2_normalFromMisereStrategy {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {τ : PermStrategy} (hτ : IsWinningMisereStrategyP2 (a - 1) (b - 1) τ) :
    IsWinningNormalStrategyP2 a b (normalFromMisereStrategy a b τ) := by
  have ha' : 0 < a - 1 := by omega
  have hb' : 0 < b - 1 := by omega
  let τ' := normalFromMisereStrategy a b τ
  rw [isWinningNormalStrategyP2_iff_gameEndTurn (by omega) (by omega)]; intro σ
  set T := gameEndTurn (a - 1) (b - 1) ha' hb' σ τ
  have hTodd : Odd T := (isWinningMisereStrategyP2_iff_gameEndTurn ha' hb' τ).mp hτ σ
  have hagree : ∀ t ≤ T, playTrace σ τ' t = playTrace σ τ t := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ rfl
    | succ t ih =>
      intro ht; rw [playTrace_succ, playTrace_succ, ih (by omega)]; congr 2; split_ifs
      · rfl
      · exact normalFromMisereStrategy_eq_of_not_hasForbidden
          (not_hasForbiddenMonotone_of_lt_gameEndTurn ha' hb' (by omega))
  have hforb : HasForbiddenMonotone a b (playTrace σ τ' (T + 1)).2 := by
    rw [playTrace_succ_of_odd hTodd]
    exact hasForbiddenMonotone_extendPerm_normalFromMisere ha hb τ
      (hagree T le_rfl ▸ hasForbiddenMonotone_gameEndTurn ha' hb' σ τ)
  rw [normalFromMisereStrategy_trace_step ha hb T rfl hagree hforb]; exact hTodd.add_one

/-- For `2 ≤ a`, `2 ≤ b`, Player 1 wins normal-play `(a, b)` iff Player 1 wins misère
`(a - 1, b - 1)`. -/
theorem playerOneWinsNormal_iff_playerOneWinsMisere_pred {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PlayerOneWinsNormal a b ↔ PlayerOneWinsMisere (a - 1) (b - 1) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨σ, hσ⟩ ↦
    ⟨normalFromMisereStrategy a b σ, isWinningNormalStrategyP1_normalFromMisereStrategy ha hb hσ⟩⟩
  by_contra hnot
  obtain ⟨τ, hτ⟩ : PlayerTwoWinsMisere (a - 1) (b - 1) := by
    rwa [← not_not (a := PlayerTwoWinsMisere (a - 1) (b - 1)),
      ← playerOneWinsMisere_iff_not_playerTwoWinsMisere (by omega) (by omega)]
  exact not_playerOneWinsNormal_and_playerTwoWinsNormal a b
    ⟨h1, normalFromMisereStrategy a b τ,
      isWinningNormalStrategyP2_normalFromMisereStrategy ha hb hτ⟩

/-- For `2 ≤ a`, `2 ≤ b`, Player 2 wins normal-play `(a, b)` iff Player 2 wins misère
`(a - 1, b - 1)`. -/
theorem playerTwoWinsNormal_iff_playerTwoWinsMisere_pred {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PlayerTwoWinsNormal a b ↔ PlayerTwoWinsMisere (a - 1) (b - 1) := by
  refine ⟨fun h2 ↦ ?_, fun ⟨τ, hτ⟩ ↦
    ⟨normalFromMisereStrategy a b τ, isWinningNormalStrategyP2_normalFromMisereStrategy ha hb hτ⟩⟩
  by_contra hnot
  obtain ⟨σ, hσ⟩ := (playerOneWinsMisere_iff_not_playerTwoWinsMisere (by omega) (by omega)).mpr hnot
  exact not_playerOneWinsNormal_and_playerTwoWinsNormal a b
    ⟨⟨normalFromMisereStrategy a b σ, isWinningNormalStrategyP1_normalFromMisereStrategy ha hb hσ⟩,
      h2⟩

/-- Determinacy of the normal-play `(a, b)`-game for `2 ≤ a` and `2 ≤ b`. -/
theorem playerOneWinsNormal_iff_not_playerTwoWinsNormal {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PlayerOneWinsNormal a b ↔ ¬ PlayerTwoWinsNormal a b := by
  rw [playerOneWinsNormal_iff_playerOneWinsMisere_pred ha hb,
    playerTwoWinsNormal_iff_playerTwoWinsMisere_pred ha hb,
    playerOneWinsMisere_iff_not_playerTwoWinsMisere (by omega) (by omega)]

/-- Symmetry of Player 1 normal-play wins between `(a, b)` and `(b, a)` (`2 ≤ a`, `2 ≤ b`). -/
theorem playerOneWinsNormal_comm {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PlayerOneWinsNormal a b ↔ PlayerOneWinsNormal b a := by
  rw [playerOneWinsNormal_iff_playerOneWinsMisere_pred ha hb,
    playerOneWinsNormal_iff_playerOneWinsMisere_pred hb ha,
    playerOneWinsMisere_comm (by omega) (by omega)]

/-- Symmetry of Player 2 normal-play wins between `(a, b)` and `(b, a)` (`2 ≤ a`, `2 ≤ b`). -/
theorem playerTwoWinsNormal_comm {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PlayerTwoWinsNormal a b ↔ PlayerTwoWinsNormal b a := by
  rw [playerTwoWinsNormal_iff_playerTwoWinsMisere_pred ha hb,
    playerTwoWinsNormal_iff_playerTwoWinsMisere_pred hb ha,
    playerTwoWinsMisere_comm (by omega) (by omega)]

/-- In the degenerate misère `(a, 1)`-game (`1 ≤ a`), Player 2 wins immediately on turn 1. -/
theorem playerTwoWinsMisere_one_right {a : ℕ} (ha : 1 ≤ a) : PlayerTwoWinsMisere a 1 := by
  rw [playerTwoWinsMisere_iff_board_isPPosition ha Nat.one_pos]
  exact Digraph.isPPosition_of_isSink fun _ ⟨_, hm, _⟩ ↦ by
    have := (mem_boardGrid.mp hm.1).2.2; omega

/-- Explicit normal-play Player 2 winning strategy for `(a, 2)` (`2 ≤ a`): play `0`, completing
`J_2` on Player 2's first turn (turn 2). -/
def normalStrategyB2P2 : PermStrategy := fun _ _ ↦ 0

/-- For `2 ≤ a`, `normalStrategyB2P2` wins normal-play `(a, 2)` in exactly `2` moves. -/
theorem isWinningNormalStrategyP2_normalStrategyB2P2 {a : ℕ} (ha : 2 ≤ a) :
    IsWinningNormalStrategyP2 a 2 normalStrategyB2P2 := by
  rw [isWinningNormalStrategyP2_iff_gameEndTurn (by omega) (by omega)]
  intro σ
  have hlen1 : ∀ (π : Equiv.Perm (Fin 1)), ¬ HasForbiddenMonotone a 2 π := fun π h ↦ by
    rw [hasForbiddenMonotone_iff (by omega) (by omega)] at h
    rcases h with hc | hc <;> have hsz := Equiv.Perm.size_le_of_containsPattern hc
    · rw [PatternPerm.size_increasingPerm] at hsz; omega
    · rw [PatternPerm.size_decreasingPerm] at hsz; omega
  have hturn2 : gameEndTurn a 2 (by omega) (by omega) σ normalStrategyB2P2 = 2 := by
    refine (gameEndTurn_eq_iff (by omega) (by omega)).mpr ⟨?_, fun s hs ↦ ?_⟩
    · have h0 : σ 0 1 = 0 := Fin.ext (by omega)
      have hpt1 : playTrace σ normalStrategyB2P2 1 =
          ⟨1, extendPerm (1 : Equiv.Perm (Fin 0)) 0⟩ := by
        change playTrace σ normalStrategyB2P2 (0 + 1) = _
        rw [playTrace_succ_of_even Even.zero]
        exact congrArg (Sigma.mk 1) (congrArg (extendPerm 1) h0)
      have hpt2 : playTrace σ normalStrategyB2P2 2 =
          ⟨2, extendPerm (extendPerm (1 : Equiv.Perm (Fin 0)) 0) 0⟩ := by
        change playTrace σ normalStrategyB2P2 (1 + 1) = _
        rw [playTrace_succ_of_odd (t := 1) ⟨0, rfl⟩, hpt1]; rfl
      rw [hpt2]; dsimp only
      let π₂ := extendPerm (extendPerm (1 : Equiv.Perm (Fin 0)) 0) 0
      have h10 : π₂ 1 < π₂ 0 := by decide
      have hdec := decEndLen_lt_of_gt (show (0 : Fin 2) < 1 by decide) h10
      have := one_le_decEndLen π₂ 0
      exact (hasForbiddenMonotone_iff_exists_endLen (by omega) (by omega) π₂).mpr
        ⟨1, .inr (by omega)⟩
    · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact not_hasForbiddenMonotone_zero a 2
      · rw [show (1 : ℕ) = 0 + 1 from rfl, playTrace_succ_of_even Even.zero]; exact hlen1 _
  rw [hturn2]; exact ⟨1, rfl⟩

/-- For `2 ≤ a`, Player 2 wins the normal-play `(a, 2)`-game. -/
theorem playerTwoWinsNormal_two {a : ℕ} (ha : 2 ≤ a) : PlayerTwoWinsNormal a 2 :=
  ⟨normalStrategyB2P2, isWinningNormalStrategyP2_normalStrategyB2P2 ha⟩

/-- Symmetric corollary: for `2 ≤ b`, Player 2 wins the normal-play `(2, b)`-game. -/
theorem playerTwoWinsNormal_two_left {b : ℕ} (hb : 2 ≤ b) : PlayerTwoWinsNormal 2 b :=
  (playerTwoWinsNormal_comm (by omega) hb).mpr (playerTwoWinsNormal_two hb)

/-- For `3 ≤ a`, Player 1 wins the normal-play `(a, 3)`-game if and only if `a` is odd. -/
theorem playerOneWinsNormal_three_iff {a : ℕ} (ha : 3 ≤ a) :
    PlayerOneWinsNormal a 3 ↔ Odd a := by
  rw [playerOneWinsNormal_iff_playerOneWinsMisere_pred (by omega) (by omega),
    playerOneWinsMisere_two_iff (by omega)]
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩),
      fun hodd' ↦ absurd ⟨k, rfl⟩ (Nat.not_even_iff_odd.mpr hodd')⟩
  · exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ ⟨k, by omega⟩⟩

/-- For `3 ≤ a`, Player 2 wins the normal-play `(a, 3)`-game if and only if `a` is even. -/
theorem playerTwoWinsNormal_three_iff {a : ℕ} (ha : 3 ≤ a) :
    PlayerTwoWinsNormal a 3 ↔ Even a := by
  rw [← not_iff_not, ← playerOneWinsNormal_iff_not_playerTwoWinsNormal (by omega) (by omega),
    playerOneWinsNormal_three_iff ha, Nat.not_even_iff_odd]

/-- For `4 ≤ a`, Player 1 wins the normal-play `(a, 4)`-game. -/
theorem playerOneWinsNormal_four {a : ℕ} (ha : 4 ≤ a) : PlayerOneWinsNormal a 4 :=
  (playerOneWinsNormal_iff_playerOneWinsMisere_pred (by omega) (by omega)).mpr
    (playerOneWinsMisere_three (by omega))

/-- Symmetric corollary: for `4 ≤ b`, Player 1 wins the normal-play `(4, b)`-game. -/
theorem playerOneWinsNormal_four_left {b : ℕ} (hb : 4 ≤ b) : PlayerOneWinsNormal 4 b :=
  (playerOneWinsNormal_comm (by omega) (by omega)).mpr (playerOneWinsNormal_four hb)

/-- For `5 ≤ a`, Player 1 wins the normal-play `(a, 5)`-game. -/
theorem playerOneWinsNormal_five {a : ℕ} (ha : 5 ≤ a) : PlayerOneWinsNormal a 5 :=
  (playerOneWinsNormal_iff_playerOneWinsMisere_pred (by omega) (by omega)).mpr
    (playerOneWinsMisere_four (by omega))

/-- Symmetric corollary: for `5 ≤ b`, Player 1 wins the normal-play `(5, b)`-game. -/
theorem playerOneWinsNormal_five_left {b : ℕ} (hb : 5 ≤ b) : PlayerOneWinsNormal 5 b :=
  (playerOneWinsNormal_comm (by omega) (by omega)).mpr (playerOneWinsNormal_five hb)

/-- For `6 ≤ a`, Player 1 wins the normal-play `(a, 6)`-game. -/
theorem playerOneWinsNormal_six {a : ℕ} (ha : 6 ≤ a) : PlayerOneWinsNormal a 6 :=
  (playerOneWinsNormal_iff_playerOneWinsMisere_pred (by omega) (by omega)).mpr
    (playerOneWinsMisere_five (by omega))

/-- Symmetric corollary: for `6 ≤ b`, Player 1 wins the normal-play `(6, b)`-game. -/
theorem playerOneWinsNormal_six_left {b : ℕ} (hb : 6 ≤ b) : PlayerOneWinsNormal 6 b :=
  (playerOneWinsNormal_comm (by omega) (by omega)).mpr (playerOneWinsNormal_six hb)

end NormalPlay

/-! ### 2. Permutation uniqueness, non-uniqueness, and `{R, B, P}` boundary words -/

section UniquenessAndBoundaryWords

private lemma eq_one_of_strictMono_perm {n : ℕ} {π : Equiv.Perm (Fin n)} (h : StrictMono π) :
    π = 1 := by
  ext i
  exact congrArg (·.val) (congrArg (fun e : Fin n ≃o Fin n ↦ e i)
    (Subsingleton.elim (h.orderIsoOfSurjective π π.surjective) (OrderIso.refl (Fin n))))

/-- Every permutation avoiding `J_2` (and hence avoiding `(a, 2)` for `0 < a`) is `1`. -/
theorem eq_one_of_not_hasForbiddenMonotone_two {a n : ℕ} (ha : 0 < a) {π : Equiv.Perm (Fin n)}
    (h : ¬ HasForbiddenMonotone a 2 π) : π = 1 := by
  refine eq_one_of_strictMono_perm fun i j hij ↦ ?_
  by_contra hnot
  have hlt : π j < π i := lt_of_le_of_ne (not_lt.mp hnot) (π.injective.ne hij.ne')
  have := decEndLen_lt_of_gt hij hlt; have := one_le_decEndLen π i
  exact h ((hasForbiddenMonotone_iff_exists_endLen ha (by omega) π).mpr ⟨j, .inr (by omega)⟩)

/-- Longest increasing subsequence length ending at `i` in the identity permutation `1` is
`i.val + 1`. -/
theorem incEndLen_one_eq {m : ℕ} (i : Fin m) :
    incEndLen (1 : Equiv.Perm (Fin m)) i = i.val + 1 := by
  induction i using (measure (Fin.val : Fin m → ℕ)).wf.induction with
  | h i ih =>
    rw [incEndLen_def]
    set F := Finset.univ.filter fun j : Fin m ↦
      j < i ∧ (1 : Equiv.Perm (Fin m)) j < (1 : Equiv.Perm (Fin m)) i
    have hsup : F.sup (incEndLen (1 : Equiv.Perm (Fin m))) = i.val := by
      refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) ?_
      · have hji := (Finset.mem_filter.mp hj).2.1
        rw [ih j hji]; have : j.val < i.val := hji; omega
      · cases hi : i.val with
        | zero => exact Nat.zero_le _
        | succ k =>
          let j : Fin m := ⟨k, by have := i.isLt; omega⟩
          have hji : j < i := Fin.lt_def.mpr (by dsimp [j]; omega)
          have hle := Finset.le_sup (s := F) (f := incEndLen (1 : Equiv.Perm (Fin m)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hji⟩)
          rw [ih j hji] at hle; change k + 1 ≤ _ at hle; omega
    omega

/-- For `b = 2` and any `0 < a`, the board map `avoidsPermToBoard` is injective. -/
theorem avoidsPermToBoard_injective_two {a : ℕ} (ha : 0 < a) :
    Function.Injective (avoidsPermToBoard ha (show 0 < 2 by omega)) := by
  have hcard1 : ∀ m : ℕ, (seidenbergElimSet (1 : Equiv.Perm (Fin m))).card = m := fun m ↦ by
    have hdec : ∀ i : Fin m, decEndLen (1 : Equiv.Perm (Fin m)) i = 1 := fun i ↦
      (decEndLen_eq_one_iff_isLeftToRightMaxAt 1 i).mpr fun _ hji ↦ hji
    have heq : seidenbergElimSet (1 : Equiv.Perm (Fin m)) = Finset.Icc 1 m ×ˢ {1} := by
      ext ⟨c, r⟩
      simp only [mem_seidenbergElimSet, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        incEndLen_one_eq, hdec]
      exact ⟨fun ⟨hc1, _, i, _, _⟩ ↦ ⟨⟨hc1, by have := i.isLt; omega⟩, by omega⟩,
        fun ⟨⟨hc1, hcm⟩, rfl⟩ ↦ ⟨hc1, le_rfl, ⟨c - 1, by omega⟩, by dsimp; omega, le_rfl⟩⟩
    rw [heq, Finset.card_product, Finset.card_singleton, Nat.mul_one, Nat.card_Icc,
      Nat.add_sub_cancel]
  rintro ⟨⟨n₁, π₁⟩, h₁⟩ ⟨⟨n₂, π₂⟩, h₂⟩ heq
  have hπ₁ : π₁ = 1 := eq_one_of_not_hasForbiddenMonotone_two ha h₁
  have hπ₂ : π₂ = 1 := eq_one_of_not_hasForbiddenMonotone_two ha h₂
  have hc := congrArg (fun S : BoardState a 2 ↦ S.1.card) heq
  simp only [coe_avoidsPermToBoard] at hc
  rw [hπ₁, hπ₂, hcard1 n₁, hcard1 n₂] at hc
  subst hc; apply Subtype.ext; dsimp only; rw [hπ₁, hπ₂]

/-- Avoidance of monotone patterns is upward-monotone in `(a, b)`. -/
theorem not_hasForbiddenMonotone_of_le {a₁ a₂ b₁ b₂ n : ℕ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) {π : Equiv.Perm (Fin n)} (h : ¬ HasForbiddenMonotone a₁ b₁ π) :
    ¬ HasForbiddenMonotone a₂ b₂ π := by
  rw [hasForbiddenMonotone_iff_exists_endLen ha₁ hb₁] at h
  rw [hasForbiddenMonotone_iff_exists_endLen (by omega) (by omega)]
  push Not at h ⊢; intro i; have := h i; omega

/-- Concrete permutation `132` on `Fin 3`. -/
def perm132 : Equiv.Perm (Fin 3) :=
  (PatternPerm.ofList [1, 3, 2] (by decide) (by decide) (by decide)).perm

/-- Concrete permutation `312` on `Fin 3`. -/
def perm312 : Equiv.Perm (Fin 3) :=
  (PatternPerm.ofList [3, 1, 2] (by decide) (by decide) (by decide)).perm

/-- Concrete permutation `213` on `Fin 3`. -/
def perm213 : Equiv.Perm (Fin 3) :=
  (PatternPerm.ofList [2, 1, 3] (by decide) (by decide) (by decide)).perm

/-- Concrete permutation `231` on `Fin 3`. -/
def perm231 : Equiv.Perm (Fin 3) :=
  (PatternPerm.ofList [2, 3, 1] (by decide) (by decide) (by decide)).perm

/-- Both `132` and `312` avoid `(3, 3)` and eliminate `[1, 2] × [1, 2]`, while `213` and `231`
avoid `(3, 3)`, share the exact same shaded cell set `{(1, 1), (1, 2), (2, 1)}` and eliminated
set, and both arise from 3-move sequences of `extendPerm`. -/
theorem small_perm_board_nonuniqueness :
    perm132 ≠ perm312 ∧ ¬ HasForbiddenMonotone 3 3 perm132 ∧ ¬ HasForbiddenMonotone 3 3 perm312 ∧
    seidenbergElimSet perm132 = Finset.Icc 1 2 ×ˢ Finset.Icc 1 2 ∧
    seidenbergElimSet perm312 = Finset.Icc 1 2 ×ˢ Finset.Icc 1 2 ∧
    perm213 ≠ perm231 ∧ ¬ HasForbiddenMonotone 3 3 perm213 ∧ ¬ HasForbiddenMonotone 3 3 perm231 ∧
    seidenbergShadedSet perm213 = {(1, 1), (1, 2), (2, 1)} ∧
    seidenbergShadedSet perm231 = {(1, 1), (1, 2), (2, 1)} ∧
    seidenbergElimSet perm213 = {(1, 1), (1, 2), (2, 1)} ∧
    seidenbergElimSet perm231 = {(1, 1), (1, 2), (2, 1)} ∧
    extendPerm (extendPerm (extendPerm (1 : Equiv.Perm (Fin 0)) 0) 0) 2 = perm213 ∧
    extendPerm (extendPerm (extendPerm (1 : Equiv.Perm (Fin 0)) 0) 1) 0 = perm231 := by decide

/-- Both `perm213` and `perm231` arise after 3 moves of valid alternating `playTrace`s. -/
theorem exists_playTrace_perm213_and_perm231 :
    (∃ σ τ : PermStrategy, playTrace σ τ 3 = ⟨3, perm213⟩) ∧
    (∃ σ τ : PermStrategy, playTrace σ τ 3 = ⟨3, perm231⟩) :=
  ⟨⟨fun n _ ↦ Fin.last n, fun _ _ ↦ 0,
      congrArg (Sigma.mk 3) small_perm_board_nonuniqueness.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨fun _ _ ↦ 0, fun n _ ↦ Fin.last n,
      congrArg (Sigma.mk 3) small_perm_board_nonuniqueness.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- For every `3 ≤ a` and `3 ≤ b`, `avoidsPermToBoard` is not injective. -/
theorem not_injective_avoidsPermToBoard {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ¬ Function.Injective (avoidsPermToBoard (by omega : 0 < a) (by omega : 0 < b)) := by
  intro hinj
  let p₁ : AvoidsPerm a b := ⟨⟨3, perm213⟩, not_hasForbiddenMonotone_of_le (by omega) (by omega)
    ha hb small_perm_board_nonuniqueness.2.2.2.2.2.2.1⟩
  let p₂ : AvoidsPerm a b := ⟨⟨3, perm231⟩, not_hasForbiddenMonotone_of_le (by omega) (by omega)
    ha hb small_perm_board_nonuniqueness.2.2.2.2.2.2.2.1⟩
  have hp : p₁ = p₂ := hinj <| Subtype.ext <| by
    simp only [coe_avoidsPermToBoard, p₁, p₂,
      small_perm_board_nonuniqueness.2.2.2.2.2.2.2.2.2.2.1,
      small_perm_board_nonuniqueness.2.2.2.2.2.2.2.2.2.2.2.1]
  exact small_perm_board_nonuniqueness.2.2.2.2.2.1
    (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hp)).2)

/-- Ternary alphabet `{R, B, P}` for southeast boundary words of eliminated board regions. -/
inductive BoundaryLetter | R | B | P deriving DecidableEq, Repr

/-- Cell `p ∈ S` lies on the southeast boundary when `(p.1, p.2 + 1) ∉ S` or
`(p.1 + 1, p.2) ∉ S`. -/
def IsBoundaryCell (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ S ∧ ((p.1, p.2 + 1) ∉ S ∨ (p.1 + 1, p.2) ∉ S)

theorem isBoundaryCell_def (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    IsBoundaryCell S p ↔ p ∈ S ∧ ((p.1, p.2 + 1) ∉ S ∨ (p.1 + 1, p.2) ∉ S) := Iff.rfl

instance instDecidableIsBoundaryCell (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (IsBoundaryCell S p) :=
  inferInstanceAs (Decidable (p ∈ S ∧ ((p.1, p.2 + 1) ∉ S ∨ (p.1 + 1, p.2) ∉ S)))

/-- Boundary letter at `p`: `P` if bottom and right are outside `S`, `R` if bottom, `B` if right. -/
def boundaryCellLetter (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : BoundaryLetter :=
  if (p.1, p.2 + 1) ∉ S then if (p.1 + 1, p.2) ∉ S then .P else .R else .B

/-- Lower-left to upper-right traversal order: column `c` increasing, row `r` decreasing. -/
def boundaryOrder (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2)

instance instDecidableBoundaryOrder (p q : ℕ × ℕ) : Decidable (boundaryOrder p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2)))

local instance instTotalBoundaryOrder : Std.Total boundaryOrder :=
  ⟨fun p q ↦ by
    unfold boundaryOrder; rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact .inl (.inl h)
    · exact (le_total q.2 p.2).elim (fun h2 ↦ .inl (.inr ⟨h, h2⟩))
        (fun h2 ↦ .inr (.inr ⟨h.symm, h2⟩))
    · exact .inr (.inl h)⟩

local instance instAntisymmBoundaryOrder : Std.Antisymm boundaryOrder :=
  ⟨fun p q hpq hqp ↦ by unfold boundaryOrder at hpq hqp; apply Prod.ext <;> omega⟩

local instance instIsTransBoundaryOrder : IsTrans (ℕ × ℕ) boundaryOrder :=
  ⟨fun p q r hpq hqr ↦ by
    unfold boundaryOrder at hpq hqr ⊢
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    · exact .inl (h1.trans h3)
    · exact .inl (h3 ▸ h1)
    · exact .inl (h1.symm ▸ h3)
    · exact .inr ⟨h1.trans h3, h4.trans h2⟩⟩

/-- Boundary cells of `S` traversed in lower-left to upper-right order (`boundaryOrder`). -/
def boardBoundaryCells (S : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (S.filter (IsBoundaryCell S)).sort boundaryOrder

/-- The `{R, B, P}` boundary word associated to an eliminated cell region `S`. -/
def boardBoundaryWord (S : Finset (ℕ × ℕ)) : List BoundaryLetter :=
  (boardBoundaryCells S).map (boundaryCellLetter S)

private lemma mem_boardBoundaryCells_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ boardBoundaryCells S ↔ IsBoundaryCell S p := by
  rw [boardBoundaryCells, Finset.mem_sort, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

private lemma boardBoundaryCells_pairwise (S : Finset (ℕ × ℕ)) :
    (boardBoundaryCells S).Pairwise boundaryOrder := Finset.pairwise_sort _ boundaryOrder

private lemma boardBoundaryCells_nodup (S : Finset (ℕ × ℕ)) :
    (boardBoundaryCells S).Nodup := Finset.sort_nodup _ boundaryOrder

/-- For `π = 163425`, the eliminated region encodes the ternary boundary word `RPRPB`. -/
theorem boardBoundaryWord_examplePerm163425 :
    boardBoundaryWord (seidenbergElimSet examplePerm163425) = [.R, .P, .R, .P, .B] := by
  have hcells : boardBoundaryCells (seidenbergElimSet examplePerm163425) =
      [(1, 3), (2, 3), (3, 2), (4, 2), (4, 1)] := by
    have hsub : (seidenbergElimSet examplePerm163425).filter
        (IsBoundaryCell (seidenbergElimSet examplePerm163425)) =
        {(1, 3), (2, 3), (3, 2), (4, 2), (4, 1)} := by decide
    have hperm : (boardBoundaryCells (seidenbergElimSet examplePerm163425)).Perm
        [(1, 3), (2, 3), (3, 2), (4, 2), (4, 1)] :=
      (List.perm_ext_iff_of_nodup (boardBoundaryCells_nodup _) (by decide)).mpr fun p ↦ by
        rw [mem_boardBoundaryCells_iff]
        have hiff : IsBoundaryCell (seidenbergElimSet examplePerm163425) p ↔
            p ∈ ({(1, 3), (2, 3), (3, 2), (4, 2), (4, 1)} : Finset (ℕ × ℕ)) := by
          rw [← hsub, Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩
        rw [hiff]; simp
    exact hperm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ instAntisymmBoundaryOrder.antisymm _ _ h1 h2)
      (boardBoundaryCells_pairwise _) (by decide)
  rw [boardBoundaryWord, hcells]; decide

/-- Every nonempty board state has `.P` in its boundary word. -/
theorem mem_P_boardBoundaryWord {a b : ℕ} {S : BoardState a b} (hS : S.1.Nonempty) :
    BoundaryLetter.P ∈ boardBoundaryWord S.1 := by
  set Rmax := (S.1.image Prod.snd).max' (hS.image Prod.snd)
  have hrow_ne : (S.1.filter fun p ↦ p.2 = Rmax).Nonempty := by
    obtain ⟨p, hpS, hp2⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hS.image Prod.snd))
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hp2⟩⟩
  obtain ⟨p, hpF, _⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hrow_ne.image Prod.fst))
  obtain ⟨hpS, hp2⟩ := Finset.mem_filter.mp hpF
  have hbot : (p.1, p.2 + 1) ∉ S.1 := fun hm ↦ by
    have := Finset.le_max' (S.1.image Prod.snd) (p.2 + 1)
      (Finset.mem_image.mpr ⟨(p.1, p.2 + 1), hm, rfl⟩); omega
  have hright : (p.1 + 1, p.2) ∉ S.1 := fun hm ↦ by
    have := Finset.le_max' ((S.1.filter fun q ↦ q.2 = Rmax).image Prod.fst) (p.1 + 1)
      (Finset.mem_image.mpr ⟨(p.1 + 1, p.2), Finset.mem_filter.mpr ⟨hm, hp2⟩, rfl⟩); omega
  refine List.mem_map.mpr ⟨p, mem_boardBoundaryCells_iff.mpr ⟨hpS, .inl hbot⟩, ?_⟩
  simp [boundaryCellLetter, hbot, hright]

private lemma boundaryCellLetter_eq_R_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    boundaryCellLetter S p = .R ↔ (p.1, p.2 + 1) ∉ S ∧ (p.1 + 1, p.2) ∈ S := by
  unfold boundaryCellLetter
  by_cases h1 : (p.1, p.2 + 1) ∈ S <;> by_cases h2 : (p.1 + 1, p.2) ∈ S <;> simp [h1, h2]

private lemma boundaryCellLetter_eq_B_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    boundaryCellLetter S p = .B ↔ (p.1, p.2 + 1) ∈ S := by
  unfold boundaryCellLetter
  by_cases h1 : (p.1, p.2 + 1) ∈ S <;> by_cases h2 : (p.1 + 1, p.2) ∈ S <;> simp [h1, h2]

private lemma right_mem_boundary_of_R {a b : ℕ} {S : BoardState a b} {p : ℕ × ℕ}
    (hp : p ∈ boardBoundaryCells S.1) (hR : boundaryCellLetter S.1 p = .R) :
    (p.1 + 1, p.2) ∈ boardBoundaryCells S.1 ∧ (p.1 + 1, p.2 + 1) ∉ S.1 := by
  obtain ⟨hbot_out, hright_in⟩ := boundaryCellLetter_eq_R_iff.mp hR
  have hpB := mem_boardBoundaryCells_iff.mp hp
  have hbr : (p.1 + 1, p.2 + 1) ∉ S.1 := fun hm ↦
    hbot_out (S.2.2 _ hm (mem_rectTo.mpr ⟨(mem_boardGrid.mp (S.2.1 hpB.1)).1, by omega,
      by omega, le_rfl⟩))
  exact ⟨mem_boardBoundaryCells_iff.mpr ⟨hright_in, .inl hbr⟩, hbr⟩

/-- The boundary word of a board state never starts with `.B`. -/
theorem head?_boardBoundaryWord_ne_B {a b : ℕ} (S : BoardState a b) :
    (boardBoundaryWord S.1).head? ≠ some BoundaryLetter.B := by
  intro hhead; unfold boardBoundaryWord at hhead
  cases hcells : boardBoundaryCells S.1 with
  | nil => simp [hcells] at hhead
  | cons p tl =>
    rw [hcells, List.map_cons, List.head?_cons] at hhead
    have hbot_in := boundaryCellLetter_eq_B_iff.mp (Option.some.inj hhead)
    have hpB := mem_boardBoundaryCells_iff.mp (hcells ▸ List.mem_cons_self)
    have hright_out := hpB.2.resolve_left (not_not.mpr hbot_in)
    have hbr_out : (p.1 + 1, p.2 + 1) ∉ S.1 := fun hm ↦
      hright_out (S.2.2 _ hm (mem_rectTo.mpr ⟨by omega, le_rfl,
        (mem_boardGrid.mp (S.2.1 hpB.1)).2.2.1, by omega⟩))
    have hq_mem : (p.1, p.2 + 1) ∈ p :: tl :=
      hcells ▸ mem_boardBoundaryCells_iff.mpr ⟨hbot_in, .inr hbr_out⟩
    rcases List.mem_cons.mp hq_mem with heq | htl
    · have := congrArg Prod.snd heq; omega
    · have hpw := boardBoundaryCells_pairwise S.1; rw [hcells, List.pairwise_cons] at hpw
      have hord := hpw.1 _ htl; unfold boundaryOrder at hord; omega

/-- The boundary word of a board state never ends with `.R`. -/
theorem getLast?_boardBoundaryWord_ne_R {a b : ℕ} (S : BoardState a b) :
    (boardBoundaryWord S.1).getLast? ≠ some BoundaryLetter.R := by
  intro hlast; unfold boardBoundaryWord at hlast
  cases hcells : boardBoundaryCells S.1 with
  | nil => simp [hcells] at hlast
  | cons hd tl =>
    have hne : (hd :: tl) ≠ [] := List.cons_ne_nil _ _
    rw [hcells, List.getLast?_map, List.getLast?_eq_some_getLast hne, Option.map_some] at hlast
    set p := (hd :: tl).getLast hne
    have hq_mem := (right_mem_boundary_of_R (hcells ▸ List.getLast_mem hne)
      (Option.some.inj hlast)).1
    have hpw := boardBoundaryCells_pairwise S.1
    rw [hcells, ← List.dropLast_append_getLast hne] at hq_mem hpw
    rcases List.mem_append.mp hq_mem with hdrop | hsing
    · have hord := (List.pairwise_append.mp hpw).2.2 _ hdrop p (List.mem_singleton_self p)
      unfold boundaryOrder at hord; omega
    · have heq : (p.1 + 1, p.2) = p := List.mem_singleton.mp hsing
      have := congrArg Prod.fst heq; omega

/-- The boundary word of a board state never contains `[.R, .B]` as a contiguous factor. -/
theorem not_infix_RB_boardBoundaryWord {a b : ℕ} (S : BoardState a b) :
    ¬ ([BoundaryLetter.R, BoundaryLetter.B] <:+: boardBoundaryWord S.1) := by
  rintro ⟨pre, suf, heq⟩; unfold boardBoundaryWord at heq
  set cs := boardBoundaryCells S.1
  have heq' : pre ++ (.R :: .B :: suf) = cs.map (boundaryCellLetter S.1) := by
    simpa [List.append_assoc] using heq
  have hlen : pre.length + 1 < cs.length := by
    have := congrArg List.length heq'
    simp only [List.length_append, List.length_cons, List.length_map] at this; omega
  have hlen0 : pre.length < cs.length := Nat.lt_of_succ_lt hlen
  let p := cs[pre.length]'hlen0
  let q := cs[pre.length + 1]'hlen
  have hp_let : boundaryCellLetter S.1 p = .R := by
    have hget := congrArg (·[pre.length]?) heq'
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_map, List.getElem?_eq_getElem hlen0] at hget
    exact Option.some.inj hget.symm
  have hq_let : boundaryCellLetter S.1 q = .B := by
    have hget := congrArg (·[pre.length + 1]?) heq'
    rw [List.getElem?_append_right (by omega), show pre.length + 1 - pre.length = 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_map,
      List.getElem?_eq_getElem hlen] at hget
    exact Option.some.inj hget.symm
  have hpB : IsBoundaryCell S.1 p := mem_boardBoundaryCells_iff.mp (List.getElem_mem hlen0)
  have hqB : IsBoundaryCell S.1 q := mem_boardBoundaryCells_iff.mp (List.getElem_mem hlen)
  obtain ⟨hp_bot_out, hp_right_in⟩ := boundaryCellLetter_eq_R_iff.mp hp_let
  have hq_bot_in := boundaryCellLetter_eq_B_iff.mp hq_let
  obtain ⟨hrmem, hbr_out⟩ := right_mem_boundary_of_R (List.getElem_mem hlen0) hp_let
  obtain ⟨k, hk, hcs_k⟩ := List.getElem_of_mem hrmem
  have hpw := List.pairwise_iff_getElem.mp (boardBoundaryCells_pairwise S.1)
  have hk_gt : pre.length < k := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · have heq_p : p = (p.1 + 1, p.2) := hcs_k; have := congrArg Prod.fst heq_p; omega
    · have hord := hpw k pre.length hk hlen0 hlt
      change boundaryOrder (cs[k]'hk) p at hord
      rw [show cs[k]'hk = (p.1 + 1, p.2) from hcs_k] at hord
      unfold boundaryOrder at hord; omega
  rcases eq_or_lt_of_le (show pre.length + 1 ≤ k by omega) with rfl | hlt
  · have hqp_eq : q = (p.1 + 1, p.2) := hcs_k; rw [hqp_eq] at hq_bot_in; exact hbr_out hq_bot_in
  · have hpq := hpw pre.length (pre.length + 1) hlen0 hlen (Nat.lt_succ_self _)
    have hqr := hpw (pre.length + 1) k hlen hk hlt
    change boundaryOrder p q at hpq
    change boundaryOrder q (cs[k]'hk) at hqr
    rw [show cs[k]'hk = (p.1 + 1, p.2) from hcs_k] at hqr
    unfold boundaryOrder at hpq hqr
    rcases hpq with hlt1 | ⟨heq1, hle1⟩
    · rcases hqr with hlt2 | ⟨heq2, hle2⟩
      · omega
      · exact hp_bot_out (S.2.2 _ hq_bot_in (mem_rectTo.mpr ⟨(mem_boardGrid.mp (S.2.1 hpB.1)).1,
          by omega, by omega, by omega⟩))
    · exact hqB.2.elim (· hq_bot_in) fun h ↦ h (S.2.2 _ hp_right_in
        (mem_rectTo.mpr ⟨by omega, by omega, (mem_boardGrid.mp (S.2.1 hqB.1)).2.2.1, by omega⟩))

end UniquenessAndBoundaryWords

end Papers.arxiv_2411_17875
