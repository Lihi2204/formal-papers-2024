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

public import Papers.arxiv_2411_17875.PermutationGame

/-!
# Board Representation, Equivalence Theorem, and Strategies for `b ∈ {2, 3}`

This module formalizes the finite `(b - 1) × (a - 1)` board shading game of Section 2 and the
winning strategies for `b = 2` (Section 3) and `b = 3` (Section 4, both board shading and explicit
permutation left-to-right maxima strategies) of Lara Pudwell, *On an Erdős-Szekeres Game*
(`arXiv:2411.17875`, DMTCS vol. 27:1, 2026), under standard Lean axioms:

1. **Board positions, row profiles, and bisimulation with the permutation game**:
   - Eliminated board subsets `BoardState a b` inside `[1, a - 1] × [1, b - 1]`, legal open
     edge-adjacent moves `IsBoardLegalMove`, elimination closure `elimCell`, and the finite
     impartial digraph `boardDigraph a b`.
   - Exact bisimulation between avoiding permutations `AvoidsPerm a b` and `BoardState a b` via
     `seidenbergElimSet`: `perm_board_bisimulation`, `perm_isNPosition_iff_board_isNPosition`,
     `perm_isPPosition_iff_board_isPPosition`, `playerOneWinsMisere_iff_board_isNPosition`,
     `playerTwoWinsMisere_iff_board_isPPosition`, and `perm_grundy_eq_board_grundy`.
   - Row-profile representation `ofRowLengths a R w`, legal move classification on row profiles
     `isBoardLegalMove_ofRowLengths_iff`, and board transpose symmetry
     (`playerOneWinsMisere_comm`, `playerTwoWinsMisere_comm`).
2. **Winning strategies for `b = 2` and `b = 3`**:
   - Section 3 (`b = 2`): exact parity characterization `playerOneWinsMisere_two_iff`,
     `playerTwoWinsMisere_two_iff`.
   - Section 4 (`b = 3`): board class-`P` invariant `isPPosition_b3_diag` and Theorem 2
     (`playerOneWinsMisere_three`, `playerOneWinsMisere_three_left`), plus the explicit computable
     permutation strategy `permStrategyB3` in terms of left-to-right maxima (`m_ℓ` and `m_{ℓ - 1}`)
     and its direct proof `isWinningMisereStrategyP1_permStrategyB3`.

## Main declarations

- `Papers.arxiv_2411_17875.IsBoardState`, `Papers.arxiv_2411_17875.BoardState`,
  `Papers.arxiv_2411_17875.IsBoardLegalMove`, `Papers.arxiv_2411_17875.elimCell`,
  `Papers.arxiv_2411_17875.boardDigraph`
- `Papers.arxiv_2411_17875.avoidsPermToBoard`,
  `Papers.arxiv_2411_17875.perm_board_bisimulation`,
  `Papers.arxiv_2411_17875.playerOneWinsMisere_iff_board_isNPosition`,
  `Papers.arxiv_2411_17875.playerTwoWinsMisere_iff_board_isPPosition`,
  `Papers.arxiv_2411_17875.perm_grundy_eq_board_grundy`
- `Papers.arxiv_2411_17875.ofRowLengths`, `Papers.arxiv_2411_17875.rowElimCount`,
  `Papers.arxiv_2411_17875.playerOneWinsMisere_comm`,
  `Papers.arxiv_2411_17875.playerTwoWinsMisere_comm`
- `Papers.arxiv_2411_17875.playerOneWinsMisere_two_iff`,
  `Papers.arxiv_2411_17875.playerTwoWinsMisere_two_iff`
- `Papers.arxiv_2411_17875.playerOneWinsMisere_three`,
  `Papers.arxiv_2411_17875.permStrategyB3`,
  `Papers.arxiv_2411_17875.isWinningMisereStrategyP1_permStrategyB3`

## Source correspondence

- `ESgame_final.tex`:
  - Section 2 (`\label{S:rep}`, lines 216–240): `BoardState`, `boardDigraph`,
    `perm_board_bisimulation`, `playerOneWinsMisere_iff_board_isNPosition`.
  - Section 3 (`\label{S:2}`, lines 241–246): `playerOneWinsMisere_two_iff`,
    `playerTwoWinsMisere_two_iff`.
  - Section 4 (`\label{S:3}`, lines 248–290): `isPPosition_b3_diag`, `playerOneWinsMisere_three`,
    `permStrategyB3`, `isWinningMisereStrategyP1_permStrategyB3`.

## Formalization Notes

None.
-/

@[expose] public section

open Function

namespace Papers.arxiv_2411_17875

/-! ### 1. Finite `(b - 1) × (a - 1)` board shading game and bisimulation -/

section BoardModel

/-- Full `(b - 1) × (a - 1)` game board `[1, a - 1] × [1, b - 1]`. -/
def boardGrid (a b : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 (a - 1) ×ˢ Finset.Icc 1 (b - 1)

@[simp, grind =] theorem mem_boardGrid {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ boardGrid a b ↔ 1 ≤ p.1 ∧ p.1 ≤ a - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ b - 1 := by
  simp only [boardGrid, Finset.mem_product, Finset.mem_Icc, and_assoc]

@[simp, grind =] theorem card_boardGrid (a b : ℕ) : (boardGrid a b).card = (a - 1) * (b - 1) := by
  rw [boardGrid, Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.add_sub_cancel]

/-- Elimination rectangle `[1, p.1] × [1, p.2]` of cells above and/or left of `p`. -/
def rectTo (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 p.1 ×ˢ Finset.Icc 1 p.2

@[simp, grind =] theorem mem_rectTo {p q : ℕ × ℕ} :
    q ∈ rectTo p ↔ 1 ≤ q.1 ∧ q.1 ≤ p.1 ∧ 1 ≤ q.2 ∧ q.2 ≤ p.2 := by
  simp only [rectTo, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- A finset `S` of cells is a valid downward-closed `(a, b)`-board state if `S ⊆ boardGrid a b`
and eliminating any `q ∈ S` eliminates `rectTo q`. -/
def IsBoardState (a b : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  S ⊆ boardGrid a b ∧ ∀ q ∈ S, rectTo q ⊆ S

theorem isBoardState_def (a b : ℕ) (S : Finset (ℕ × ℕ)) :
    IsBoardState a b S ↔ S ⊆ boardGrid a b ∧ ∀ q ∈ S, rectTo q ⊆ S := Iff.rfl

instance instDecidableIsBoardState (a b : ℕ) (S : Finset (ℕ × ℕ)) :
    Decidable (IsBoardState a b S) :=
  inferInstanceAs (Decidable (S ⊆ boardGrid a b ∧ ∀ q ∈ S, rectTo q ⊆ S))

/-- Type of valid downward-closed eliminated regions in the `(a, b)` board game. -/
abbrev BoardState (a b : ℕ) : Type := { S : Finset (ℕ × ℕ) // IsBoardState a b S }

/-- Empty initial board state `∅`. -/
def emptyBoard (a b : ℕ) : BoardState a b :=
  ⟨∅, Finset.empty_subset _, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

@[simp, grind =] theorem coe_emptyBoard (a b : ℕ) : (emptyBoard a b).1 = ∅ := rfl

/-- Full terminal board state `boardGrid a b`. -/
def fullBoard (a b : ℕ) : BoardState a b :=
  ⟨boardGrid a b, Finset.Subset.refl _, fun _ hq _ hp ↦ by
    obtain ⟨hq1, hqa, hq2, hqb⟩ := mem_boardGrid.mp hq
    obtain ⟨hp1, hpq1, hp2, hpq2⟩ := mem_rectTo.mp hp
    exact mem_boardGrid.mpr ⟨hp1, hpq1.trans hqa, hp2, hpq2.trans hqb⟩⟩

@[simp, grind =] theorem coe_fullBoard (a b : ℕ) : (fullBoard a b).1 = boardGrid a b := rfl

/-- Updating a board state `S` by claiming cell `p` and eliminating `rectTo p`. -/
def elimCell {a b : ℕ} (S : BoardState a b) (p : ℕ × ℕ) (hp : p ∈ boardGrid a b) :
    BoardState a b :=
  ⟨S.1 ∪ rectTo p, Finset.union_subset S.2.1 fun _ hq ↦ by
    obtain ⟨hp1, hpa, hp2, hpb⟩ := mem_boardGrid.mp hp
    obtain ⟨hq1, hqp1, hq2, hqp2⟩ := mem_rectTo.mp hq
    exact mem_boardGrid.mpr ⟨hq1, hqp1.trans hpa, hq2, hqp2.trans hpb⟩,
   fun q hq r hr ↦ by
    rcases Finset.mem_union.mp hq with hqS | hqp
    · exact Finset.mem_union_left _ (S.2.2 q hqS hr)
    · obtain ⟨_, hqp1, _, hqp2⟩ := mem_rectTo.mp hqp
      obtain ⟨hr1, hrq1, hr2, hrq2⟩ := mem_rectTo.mp hr
      exact Finset.mem_union_right _ (mem_rectTo.mpr ⟨hr1, hrq1.trans hqp1, hr2, hrq2.trans hqp2⟩)⟩

@[simp, grind =]
theorem coe_elimCell {a b : ℕ} (S : BoardState a b) (p : ℕ × ℕ) (hp : p ∈ boardGrid a b) :
    (elimCell S p hp).1 = S.1 ∪ rectTo p := rfl

/-- Legal move predicate on `(a, b)`-boards: on `S = ∅`, only `(1, 1)` (when `p ∈ boardGrid a b`)
is legal; on nonempty `S`, any open cell `p ∈ boardGrid a b` edge-adjacent to `S` is legal. -/
def IsBoardLegalMove (a b : ℕ) (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ boardGrid a b ∧ (if S = ∅ then p = (1, 1) else IsQuadOpenEdgeAdj S p)

theorem isBoardLegalMove_def (a b : ℕ) (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    IsBoardLegalMove a b S p ↔
      p ∈ boardGrid a b ∧ (if S = ∅ then p = (1, 1) else IsQuadOpenEdgeAdj S p) := Iff.rfl

instance instDecidableIsBoardLegalMove (a b : ℕ) (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (IsBoardLegalMove a b S p) :=
  inferInstanceAs
    (Decidable (p ∈ boardGrid a b ∧ (if S = ∅ then p = (1, 1) else IsQuadOpenEdgeAdj S p)))

@[simp, grind =] theorem isBoardLegalMove_empty {a b : ℕ} {p : ℕ × ℕ} :
    IsBoardLegalMove a b ∅ p ↔ p ∈ boardGrid a b ∧ p = (1, 1) := by simp [IsBoardLegalMove]

theorem isBoardLegalMove_of_nonempty {a b : ℕ} {S : Finset (ℕ × ℕ)} (hS : S.Nonempty)
    {p : ℕ × ℕ} :
    IsBoardLegalMove a b S p ↔ p ∈ boardGrid a b ∧ IsQuadOpenEdgeAdj S p := by
  simp [IsBoardLegalMove, hS.ne_empty]

theorem not_mem_of_isBoardLegalMove {a b : ℕ} {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (h : IsBoardLegalMove a b S p) : p ∉ S := by
  rcases eq_or_ne S ∅ with rfl | hne
  · exact Finset.notMem_empty p
  · rw [IsBoardLegalMove, ite_eq_right hne] at h; exact h.2.2.2.1

/-- Impartial board shading game digraph on `BoardState a b`. -/
def boardDigraph (a b : ℕ) : Digraph (BoardState a b) where
  Adj S T := ∃ (p : ℕ × ℕ) (hm : IsBoardLegalMove a b S.1 p), T = elimCell S p hm.1

theorem boardDigraph_def (a b : ℕ) :
    boardDigraph a b =
      ⟨fun S T ↦ ∃ (p : ℕ × ℕ) (hm : IsBoardLegalMove a b S.1 p), T = elimCell S p hm.1⟩ := rfl

@[simp, grind =] theorem boardDigraph_adj_iff {a b : ℕ} {S T : BoardState a b} :
    (boardDigraph a b).Adj S T ↔
      ∃ (p : ℕ × ℕ) (hm : IsBoardLegalMove a b S.1 p), T = elimCell S p hm.1 := Iff.rfl

/-- Every move in `boardDigraph a b` strictly increases `S.1.card ≤ (a - 1) * (b - 1)`, so
`flip (boardDigraph a b).Adj` is well-founded. -/
theorem boardDigraph_wellFounded_flip (a b : ℕ) :
    WellFounded (flip (boardDigraph a b).Adj) := by
  refine Digraph.wellFounded_flip_of_measure
    (f := fun S : BoardState a b ↦ (a - 1) * (b - 1) - S.1.card) fun {S T} ⟨p, hm, hT⟩ ↦ ?_
  subst hT
  obtain ⟨hp1, _, hp2, _⟩ := mem_boardGrid.mp hm.1
  have hp_not : p ∉ S.1 := not_mem_of_isBoardLegalMove hm
  have hp_in : p ∈ (elimCell S p hm.1).1 :=
    Finset.mem_union_right _ (mem_rectTo.mpr ⟨hp1, le_rfl, hp2, le_rfl⟩)
  have hlt : S.1.card < (elimCell S p hm.1).1.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hp_not (heq ▸ hp_in)⟩)
  have hmax : (elimCell S p hm.1).1.card ≤ (a - 1) * (b - 1) := by
    simpa only [card_boardGrid] using Finset.card_le_card (elimCell S p hm.1).2.1
  omega

/-- `boardDigraph a b` is out-locally finite. -/
theorem boardDigraph_isOutLocallyFinite (a b : ℕ) :
    (boardDigraph a b).IsOutLocallyFinite := fun S ↦ by
  have hsub : Subtype.val '' (boardDigraph a b).outNeighborSet S ⊆ ↑(boardGrid a b).powerset := by
    rintro _ ⟨T, _, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr T.2.1)
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) Subtype.val_injective.injOn

/-- A board state contains `(a - 1, b - 1)` (`2 ≤ a`, `2 ≤ b`) iff it equals `fullBoard a b`. -/
theorem eq_fullBoard_iff_mem_corner {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : BoardState a b) :
    S = fullBoard a b ↔ (a - 1, b - 1) ∈ S.1 := by
  refine ⟨fun h ↦ h ▸ mem_boardGrid.mpr ⟨by omega, le_rfl, by omega, le_rfl⟩, fun hmem ↦ ?_⟩
  ext p
  refine ⟨fun hp ↦ S.2.1 hp, fun hp ↦ S.2.2 _ hmem ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_boardGrid.mp hp
  exact mem_rectTo.mpr ⟨h1, h2, h3, h4⟩

/-- `fullBoard a b` is a sink (`P`-position) of `boardDigraph a b`. -/
theorem isSink_fullBoard (a b : ℕ) : (boardDigraph a b).IsSink (fullBoard a b) := by
  rintro T ⟨p, hm, _⟩; exact not_mem_of_isBoardLegalMove hm hm.1

theorem isPPosition_fullBoard (a b : ℕ) :
    (boardDigraph a b).IsPPosition (boardDigraph_wellFounded_flip a b) (fullBoard a b) :=
  Digraph.isPPosition_of_isSink (isSink_fullBoard a b)

/-- Map sending `p : AvoidsPerm a b` (`0 < a`, `0 < b`) to `seidenbergElimSet p.1.2`. -/
def avoidsPermToBoard {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : AvoidsPerm a b) :
    BoardState a b :=
  ⟨seidenbergElimSet p.1.2,
    (not_hasForbiddenMonotone_iff_seidenbergElimSet_subset ha hb p.1.2).mp p.2,
    fun q hq _ hr ↦ by
      obtain ⟨hr1, hrq1, hr2, hrq2⟩ := mem_rectTo.mp hr
      exact mem_seidenbergElimSet_of_le hq hr1 hr2 hrq1 hrq2⟩

@[simp, grind =]
theorem coe_avoidsPermToBoard {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : AvoidsPerm a b) :
    (avoidsPermToBoard ha hb p).1 = seidenbergElimSet p.1.2 := rfl

@[simp, grind =]
theorem avoidsPermToBoard_init {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    avoidsPermToBoard ha hb ⟨initPermPos, not_hasForbiddenMonotone_zero a b⟩ = emptyBoard a b :=
  Subtype.ext (seidenbergElimSet_zero 1)

/-- Exact forward-and-backward bisimulation between `miserePermDigraph a b` and
`boardDigraph a b` (`0 < a`, `0 < b`). -/
theorem perm_board_bisimulation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : AvoidsPerm a b) :
    (∀ q : AvoidsPerm a b, (miserePermDigraph a b).Adj p q →
      (boardDigraph a b).Adj (avoidsPermToBoard ha hb p) (avoidsPermToBoard ha hb q)) ∧
    (∀ T : BoardState a b, (boardDigraph a b).Adj (avoidsPermToBoard ha hb p) T →
      ∃ q : AvoidsPerm a b, (miserePermDigraph a b).Adj p q ∧ avoidsPermToBoard ha hb q = T) := by
  rcases p with ⟨⟨n, π⟩, hav⟩
  have hcell_iff : ∀ v : Fin (n + 1),
      ¬ HasForbiddenMonotone a b (extendPerm π v) ↔
        seidenbergPair (extendPerm π v) (Fin.last n) ∈ boardGrid a b := fun v ↦ by
    rw [hasForbiddenMonotone_extendPerm_iff ha hb]
    have h1 := one_le_incEndLen (extendPerm π v) (Fin.last n)
    have h2 := one_le_decEndLen (extendPerm π v) (Fin.last n)
    simp only [hav, false_or, not_or, not_le, mem_boardGrid, fst_seidenbergPair, snd_seidenbergPair]
    omega
  constructor
  · rintro ⟨⟨m, ω⟩, hq⟩ ⟨v, hv⟩
    dsimp only at hv; cases hv
    set cell := seidenbergPair (extendPerm π v) (Fin.last n)
    have hcgrid : cell ∈ boardGrid a b := (hcell_iff v).mp hq
    have hlegal : IsBoardLegalMove a b (seidenbergElimSet π) cell := by
      cases n with
      | zero =>
        simp only [seidenbergElimSet_zero, isBoardLegalMove_empty]
        exact ⟨hcgrid, seidenbergPair_extendPerm_zero π v⟩
      | succ n' =>
        have hne : (seidenbergElimSet π).Nonempty :=
          ⟨seidenbergPair π ⟨0, Nat.zero_lt_succ n'⟩,
            seidenbergShadedSet_subset_seidenbergElimSet π
              (mem_seidenbergShadedSet.mpr ⟨⟨0, Nat.zero_lt_succ n'⟩, rfl⟩)⟩
        rw [isBoardLegalMove_of_nonempty hne]
        exact ⟨hcgrid, (prop_legal_moves_quadrant (Nat.zero_lt_succ n') π cell).mp ⟨v, rfl⟩⟩
    exact ⟨cell, hlegal, Subtype.ext (seidenbergElimSet_extendPerm π v)⟩
  · rintro T ⟨cell, hm, rfl⟩
    cases n with
    | zero =>
      have h0 : seidenbergElimSet π = ∅ := seidenbergElimSet_zero π
      have hcell11 : cell = (1, 1) := by
        have hm' := hm; simp only [coe_avoidsPermToBoard, h0, isBoardLegalMove_empty] at hm'
        exact hm'.2
      subst hcell11
      have hpair0 : seidenbergPair (extendPerm π 0) (Fin.last 0) = (1, 1) :=
        seidenbergPair_extendPerm_zero π 0
      have hq : ¬ HasForbiddenMonotone a b (extendPerm π 0) :=
        (hcell_iff 0).mpr (hpair0.symm ▸ hm.1)
      refine ⟨⟨⟨1, extendPerm π 0⟩, hq⟩, ⟨0, rfl⟩, Subtype.ext ?_⟩
      simp only [coe_avoidsPermToBoard, coe_elimCell, seidenbergElimSet_extendPerm]
      change seidenbergElimSet π ∪ rectTo (seidenbergPair (extendPerm π 0) (Fin.last 0)) = _
      rw [hpair0]
    | succ n' =>
      have hne : (seidenbergElimSet π).Nonempty :=
        ⟨seidenbergPair π ⟨0, Nat.zero_lt_succ n'⟩,
          seidenbergShadedSet_subset_seidenbergElimSet π
            (mem_seidenbergShadedSet.mpr ⟨⟨0, Nat.zero_lt_succ n'⟩, rfl⟩)⟩
      have hm' : cell ∈ boardGrid a b ∧ IsQuadOpenEdgeAdj (seidenbergElimSet π) cell := by
        simpa only [coe_avoidsPermToBoard, isBoardLegalMove_of_nonempty hne] using hm
      obtain ⟨v, hv⟩ := (prop_legal_moves_quadrant (Nat.zero_lt_succ n') π cell).mpr hm'.2
      have hq : ¬ HasForbiddenMonotone a b (extendPerm π v) :=
        (hcell_iff v).mpr (hv.symm ▸ hm'.1)
      refine ⟨⟨⟨n' + 2, extendPerm π v⟩, hq⟩, ⟨v, rfl⟩, Subtype.ext ?_⟩
      simp only [coe_avoidsPermToBoard, coe_elimCell, seidenbergElimSet_extendPerm]
      change seidenbergElimSet π ∪ rectTo (seidenbergPair (extendPerm π v) (Fin.last (n' + 1))) = _
      rw [hv]

/-- Bisimulation equality of Sprague–Grundy values between `miserePermDigraph a b` and
`boardDigraph a b` (`0 < a`, `0 < b`). -/
theorem perm_grundy_eq_board_grundy {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : AvoidsPerm a b) :
    (miserePermDigraph a b).grundy (miserePermDigraph_wellFounded_flip ha hb)
        (miserePermDigraph_isOutLocallyFinite a b) p =
      (boardDigraph a b).grundy (boardDigraph_wellFounded_flip a b)
        (boardDigraph_isOutLocallyFinite a b) (avoidsPermToBoard ha hb p) := by
  induction p using (miserePermDigraph_wellFounded_flip ha hb).induction with
  | h p ih =>
    obtain ⟨hfwd, hbwd⟩ := perm_board_bisimulation ha hb p
    refine Digraph.grundy_eq_iff.mpr ⟨fun q hpq ↦ ?_, fun m hm ↦ ?_⟩
    · rw [ih q hpq]; exact Digraph.grundy_ne_of_adj (hfwd q hpq)
    · obtain ⟨T, hT, hTg⟩ := Digraph.exists_adj_grundy_eq hm
      obtain ⟨q, hpq, rfl⟩ := hbwd T hT
      exact ⟨q, hpq, (ih q hpq).trans hTg⟩

/-- Avoiding permutation `p` is a `P`-position iff `avoidsPermToBoard ha hb p` is a `P`-position
of `boardDigraph a b`. -/
theorem perm_isPPosition_iff_board_isPPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p : AvoidsPerm a b) :
    (miserePermDigraph a b).IsPPosition (miserePermDigraph_wellFounded_flip ha hb) p ↔
      (boardDigraph a b).IsPPosition (boardDigraph_wellFounded_flip a b)
        (avoidsPermToBoard ha hb p) := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := miserePermDigraph_isOutLocallyFinite a b),
    ← Digraph.grundy_eq_zero_iff_isPPosition (hfin := boardDigraph_isOutLocallyFinite a b),
    perm_grundy_eq_board_grundy ha hb p]

/-- Avoiding permutation `p` is an `N`-position iff `avoidsPermToBoard ha hb p` is an `N`-position
of `boardDigraph a b`. -/
theorem perm_isNPosition_iff_board_isNPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p : AvoidsPerm a b) :
    (miserePermDigraph a b).IsNPosition (miserePermDigraph_wellFounded_flip ha hb) p ↔
      (boardDigraph a b).IsNPosition (boardDigraph_wellFounded_flip a b)
        (avoidsPermToBoard ha hb p) := by
  rw [← Digraph.grundy_pos_iff_isNPosition (hfin := miserePermDigraph_isOutLocallyFinite a b),
    ← Digraph.grundy_pos_iff_isNPosition (hfin := boardDigraph_isOutLocallyFinite a b),
    perm_grundy_eq_board_grundy ha hb p]

/-- **Board–Permutation Equivalence Theorem** (P1): for `0 < a` and `0 < b`, Player 1 has a winning
strategy in the misère `(a, b)` permutation game if and only if `emptyBoard a b` is an `N`-position
of `boardDigraph a b`. -/
theorem playerOneWinsMisere_iff_board_isNPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerOneWinsMisere a b ↔
      (boardDigraph a b).IsNPosition (boardDigraph_wellFounded_flip a b) (emptyBoard a b) := by
  rw [playerOneWinsMisere_iff_perm_isNPosition ha hb, perm_isNPosition_iff_board_isNPosition ha hb,
    avoidsPermToBoard_init]

/-- **Board–Permutation Equivalence Theorem** (P2): for `0 < a` and `0 < b`, Player 2 has a winning
strategy in the misère `(a, b)` permutation game if and only if `emptyBoard a b` is a `P`-position
of `boardDigraph a b`. -/
theorem playerTwoWinsMisere_iff_board_isPPosition {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerTwoWinsMisere a b ↔
      (boardDigraph a b).IsPPosition (boardDigraph_wellFounded_flip a b) (emptyBoard a b) := by
  rw [playerTwoWinsMisere_iff_perm_isPPosition ha hb, perm_isPPosition_iff_board_isPPosition ha hb,
    avoidsPermToBoard_init]

/-! ### 2. Board transpose symmetry and row-length profiles -/

/-- Transposing a board state `(c, r) ↦ (r, c)` identifies `BoardState a b` with
`BoardState b a`. -/
def transposeBoard {a b : ℕ} (S : BoardState a b) : BoardState b a :=
  ⟨S.1.image Prod.swap, fun p hp ↦ by
    obtain ⟨⟨c, r⟩, hcr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_boardGrid.mp (S.2.1 hcr)
    exact mem_boardGrid.mpr ⟨h3, h4, h1, h2⟩,
   fun q hq p hp ↦ by
    obtain ⟨⟨c, r⟩, hcr, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp1, hpq1, hp2, hpq2⟩ := mem_rectTo.mp hp
    exact Finset.mem_image.mpr ⟨(p.2, p.1), S.2.2 _ hcr (mem_rectTo.mpr ⟨hp2, hpq2, hp1, hpq1⟩),
      Prod.swap_prod_mk⟩⟩

@[simp, grind =] theorem transposeBoard_transposeBoard {a b : ℕ} (S : BoardState a b) :
    transposeBoard (transposeBoard S) = S := by
  ext ⟨c, r⟩; simp [transposeBoard]

@[simp, grind =] theorem transposeBoard_empty (a b : ℕ) :
    transposeBoard (emptyBoard a b) = emptyBoard b a := by
  ext x; simp [transposeBoard]

private lemma isBoardLegalMove_transpose {a b : ℕ} (S : BoardState a b) (p : ℕ × ℕ) :
    IsBoardLegalMove b a (transposeBoard S).1 p.swap ↔ IsBoardLegalMove a b S.1 p := by
  rcases p with ⟨c, r⟩
  have hemp : S.1.image Prod.swap = ∅ ↔ S.1 = ∅ := Finset.image_eq_empty
  have hmem_swap : ∀ x y : ℕ, (y, x) ∈ S.1.image Prod.swap ↔ (x, y) ∈ S.1 := fun x y ↦ by
    constructor
    · intro hm; obtain ⟨⟨x', y'⟩, hxy, heq⟩ := Finset.mem_image.mp hm; cases heq; exact hxy
    · intro hm; exact Finset.mem_image.mpr ⟨(x, y), hm, rfl⟩
  simp only [IsBoardLegalMove, transposeBoard, hemp, mem_boardGrid, Prod.fst_swap, Prod.snd_swap]
  refine and_congr ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩⟩ ?_
  split_ifs
  · simp [Prod.ext_iff, and_comm]
  · simp only [isQuadOpenEdgeAdj_iff, Prod.fst_swap, Prod.snd_swap, hmem_swap]; tauto

/-- `transposeBoard` preserves and reflects moves between `boardDigraph a b` and
`boardDigraph b a`. -/
theorem boardDigraph_adj_transpose_iff {a b : ℕ} (S T : BoardState a b) :
    (boardDigraph b a).Adj (transposeBoard S) (transposeBoard T) ↔
      (boardDigraph a b).Adj S T := by
  constructor
  · rintro ⟨q, hm, hT⟩
    have hm' : IsBoardLegalMove a b S.1 q.swap := by
      simpa only [Prod.swap_swap] using (isBoardLegalMove_transpose S q.swap).mp
        (by simpa only [Prod.swap_swap] using hm)
    refine ⟨q.swap, hm', ?_⟩
    have hTeq := congrArg transposeBoard hT
    rw [transposeBoard_transposeBoard] at hTeq
    refine hTeq.trans (Subtype.ext ?_)
    ext ⟨c, r⟩
    simp [transposeBoard, elimCell, mem_rectTo, and_comm, and_left_comm, and_assoc]
  · rintro ⟨p, hm, rfl⟩
    have hm' : IsBoardLegalMove b a (transposeBoard S).1 p.swap :=
      (isBoardLegalMove_transpose S p).mpr hm
    refine ⟨p.swap, hm', Subtype.ext ?_⟩
    ext ⟨r, c⟩
    simp only [transposeBoard, coe_elimCell, Finset.mem_image, Finset.mem_union, mem_rectTo]
    constructor
    · rintro ⟨⟨c', r'⟩, hS | hrect, heq⟩
      · cases heq; exact .inl ⟨(c', r'), hS, rfl⟩
      · cases heq; exact .inr ⟨hrect.2.2.1, hrect.2.2.2, hrect.1, hrect.2.1⟩
    · rintro (⟨⟨c', r'⟩, hS, heq⟩ | hrect)
      · cases heq; exact ⟨(c', r'), .inl hS, rfl⟩
      · exact ⟨(c, r), .inr ⟨hrect.2.2.1, hrect.2.2.2, hrect.1, hrect.2.1⟩, rfl⟩

/-- `transposeBoard` preserves Sprague–Grundy values (`boardDigraph a b` vs `boardDigraph b a`). -/
theorem boardDigraph_grundy_transpose {a b : ℕ} (S : BoardState a b) :
    (boardDigraph b a).grundy (boardDigraph_wellFounded_flip b a)
        (boardDigraph_isOutLocallyFinite b a) (transposeBoard S) =
      (boardDigraph a b).grundy (boardDigraph_wellFounded_flip a b)
        (boardDigraph_isOutLocallyFinite a b) S := by
  induction S using (boardDigraph_wellFounded_flip a b).induction with
  | h S ih =>
    refine Digraph.grundy_eq_iff.mpr ⟨fun U hU ↦ ?_, fun m hm ↦ ?_⟩
    · have hU' : (boardDigraph a b).Adj S (transposeBoard U) :=
        (boardDigraph_adj_transpose_iff S (transposeBoard U)).mp
          (by simpa only [transposeBoard_transposeBoard] using hU)
      have hg := ih (transposeBoard U) hU'
      rw [transposeBoard_transposeBoard] at hg
      rw [hg]; exact Digraph.grundy_ne_of_adj hU'
    · obtain ⟨T, hT, hTg⟩ := Digraph.exists_adj_grundy_eq hm
      exact ⟨transposeBoard T, (boardDigraph_adj_transpose_iff S T).mpr hT, (ih T hT).trans hTg⟩

/-- Symmetry of Player 1 winning strategies between `(a, b)` and `(b, a)` (`0 < a`, `0 < b`). -/
theorem playerOneWinsMisere_comm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerOneWinsMisere a b ↔ PlayerOneWinsMisere b a := by
  rw [playerOneWinsMisere_iff_board_isNPosition ha hb,
    playerOneWinsMisere_iff_board_isNPosition hb ha,
    ← Digraph.grundy_pos_iff_isNPosition (hfin := boardDigraph_isOutLocallyFinite a b),
    ← Digraph.grundy_pos_iff_isNPosition (hfin := boardDigraph_isOutLocallyFinite b a),
    ← transposeBoard_empty a b, boardDigraph_grundy_transpose]

/-- Symmetry of Player 2 winning strategies between `(a, b)` and `(b, a)` (`0 < a`, `0 < b`). -/
theorem playerTwoWinsMisere_comm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PlayerTwoWinsMisere a b ↔ PlayerTwoWinsMisere b a := by
  rw [← not_iff_not, ← playerOneWinsMisere_iff_not_playerTwoWinsMisere ha hb,
    ← playerOneWinsMisere_iff_not_playerTwoWinsMisere hb ha, playerOneWinsMisere_comm ha hb]

/-- Number of eliminated cells in 1-indexed row `r` (`1 ≤ r ≤ b - 1`) of a board state `S`. -/
def rowElimCount (S : Finset (ℕ × ℕ)) (r : ℕ) : ℕ :=
  (S.filter fun p ↦ p.2 = r).card

/-- A vector `w : Fin R → ℕ` of row lengths is valid for `(a, R + 1)` if it is antitone and bounded
above by `a - 1`. -/
def IsBoundedRowLengths (a R : ℕ) (w : Fin R → ℕ) : Prop :=
  (∀ i : Fin R, w i ≤ a - 1) ∧ Antitone w

/-- Underlying finset of cells for row-length profile `w : Fin R → ℕ`. -/
def rowLengthsFinset (R : ℕ) (w : Fin R → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin R)).biUnion fun i ↦ Finset.Icc 1 (w i) ×ˢ {i.val + 1}

@[simp, grind =] theorem mem_rowLengthsFinset {R : ℕ} {w : Fin R → ℕ} {p : ℕ × ℕ} :
    p ∈ rowLengthsFinset R w ↔ ∃ i : Fin R, p.2 = i.val + 1 ∧ 1 ≤ p.1 ∧ p.1 ≤ w i := by
  simp only [rowLengthsFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_singleton]
  exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i, h2, h1⟩, fun ⟨i, h2, h1⟩ ↦ ⟨i, h1, h2⟩⟩

/-- Board state on `[1, a - 1] × [1, R]` constructed from a valid row-length profile
`w : Fin R → ℕ`, where row `i.val + 1` has `w i` eliminated cells `[1, w i]`. -/
def ofRowLengths (a R : ℕ) (w : Fin R → ℕ) (hw : IsBoundedRowLengths a R w) :
    BoardState a (R + 1) :=
  ⟨rowLengthsFinset R w, fun p hp ↦ by
    obtain ⟨i, hpr, hc1, hcw⟩ := mem_rowLengthsFinset.mp hp
    exact mem_boardGrid.mpr ⟨hc1, hcw.trans (hw.1 i), by omega, by have := i.isLt; omega⟩,
   fun q hq p hp ↦ by
    obtain ⟨i, hqr, hqc1, hqcw⟩ := mem_rowLengthsFinset.mp hq
    obtain ⟨hpc1, hpq1, hpr1, hpq2⟩ := mem_rectTo.mp hp
    let j : Fin R := ⟨p.2 - 1, by have := i.isLt; omega⟩
    have hji : j ≤ i := Fin.le_def.mpr (by dsimp [j]; omega)
    exact mem_rowLengthsFinset.mpr ⟨j, by dsimp [j]; omega, hpc1,
      hpq1.trans (hqcw.trans (hw.2 hji))⟩⟩

@[simp, grind =] theorem coe_ofRowLengths (a R : ℕ) (w : Fin R → ℕ)
    (hw : IsBoundedRowLengths a R w) :
    (ofRowLengths a R w hw).1 = rowLengthsFinset R w := rfl

theorem ofRowLengths_eq_iff {a R : ℕ} {w₁ w₂ : Fin R → ℕ}
    {hw₁ : IsBoundedRowLengths a R w₁} {hw₂ : IsBoundedRowLengths a R w₂} :
    ofRowLengths a R w₁ hw₁ = ofRowLengths a R w₂ hw₂ ↔ w₁ = w₂ := by
  refine ⟨fun h ↦ funext fun i ↦ le_antisymm ?_ ?_, fun h ↦ by subst h; rfl⟩
  · by_cases h0 : w₁ i = 0
    · omega
    · have hm : (w₁ i, i.val + 1) ∈ (ofRowLengths a R w₁ hw₁).1 :=
        mem_rowLengthsFinset.mpr ⟨i, rfl, by omega, le_rfl⟩
      rw [h] at hm
      obtain ⟨j, hj, _, hle⟩ := mem_rowLengthsFinset.mp hm
      exact (Fin.ext (by omega) : i = j) ▸ hle
  · by_cases h0 : w₂ i = 0
    · omega
    · have hm : (w₂ i, i.val + 1) ∈ (ofRowLengths a R w₂ hw₂).1 :=
        mem_rowLengthsFinset.mpr ⟨i, rfl, by omega, le_rfl⟩
      rw [← h] at hm
      obtain ⟨j, hj, _, hle⟩ := mem_rowLengthsFinset.mp hm
      exact (Fin.ext (by omega) : i = j) ▸ hle

/-- Every board state `S : BoardState a (R + 1)` is uniquely of the form `ofRowLengths a R w hw`
with `w i = rowElimCount S.1 (i.val + 1)`. -/
theorem eq_ofRowLengths (a R : ℕ) (S : BoardState a (R + 1)) :
    ∃ (w : Fin R → ℕ) (hw : IsBoundedRowLengths a R w),
      (∀ i : Fin R, w i = rowElimCount S.1 (i.val + 1)) ∧ S = ofRowLengths a R w hw := by
  let w : Fin R → ℕ := fun i ↦ (S.1.filter fun p ↦ p.2 = i.val + 1).sup Prod.fst
  have hmem_iff : ∀ (i : Fin R) (c : ℕ),
      (c, i.val + 1) ∈ S.1 ↔ 1 ≤ c ∧ c ≤ w i := fun i c ↦ by
    constructor
    · intro hm
      have hc1 := (mem_boardGrid.mp (S.2.1 hm)).1
      exact ⟨hc1, Finset.le_sup (s := S.1.filter fun p ↦ p.2 = i.val + 1) (f := Prod.fst)
        (Finset.mem_filter.mpr ⟨hm, rfl⟩)⟩
    · rintro ⟨hc1, hcw⟩
      have hne : (S.1.filter fun p ↦ p.2 = i.val + 1).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
          have hw0 : w i = 0 := by dsimp [w]; rw [hemp, Finset.sup_empty]; rfl
          omega
      obtain ⟨q, hqF, hqsup⟩ := Finset.exists_mem_eq_sup _ hne Prod.fst
      obtain ⟨hqS, hq2⟩ := Finset.mem_filter.mp hqF
      exact S.2.2 q hqS (mem_rectTo.mpr ⟨hc1, by dsimp [w] at hcw; omega, by omega, by omega⟩)
  have hw : IsBoundedRowLengths a R w := by
    refine ⟨fun i ↦ Finset.sup_le fun q hq ↦
      (mem_boardGrid.mp (S.2.1 (Finset.mem_filter.mp hq).1)).2.1, fun i j hij ↦ ?_⟩
    by_cases h0 : w j = 0
    · omega
    · have hmemj : (w j, j.val + 1) ∈ S.1 := (hmem_iff j (w j)).mpr ⟨by omega, le_rfl⟩
      have hmemi : (w j, i.val + 1) ∈ S.1 := S.2.2 _ hmemj
        (mem_rectTo.mpr ⟨by omega, le_rfl, by omega, Nat.add_le_add_right hij 1⟩)
      exact ((hmem_iff i (w j)).mp hmemi).2
  refine ⟨w, hw, fun i ↦ ?_, Subtype.ext ?_⟩
  · have hfilt : S.1.filter (fun p ↦ p.2 = i.val + 1) = Finset.Icc 1 (w i) ×ˢ {i.val + 1} := by
      ext ⟨c, r⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨hm, hr⟩ ↦ ⟨(hmem_iff i c).mp (hr ▸ hm), hr⟩,
        fun ⟨hc, hr⟩ ↦ ⟨hr.symm ▸ (hmem_iff i c).mpr hc, hr⟩⟩
    rw [rowElimCount, hfilt, Finset.card_product, Finset.card_singleton, Nat.mul_one,
      Nat.card_Icc, Nat.add_sub_cancel]
  · ext ⟨c, r⟩
    rw [coe_ofRowLengths, mem_rowLengthsFinset]
    constructor
    · intro hm
      obtain ⟨_, _, hr1, hrR⟩ := mem_boardGrid.mp (S.2.1 hm)
      let i : Fin R := ⟨r - 1, by omega⟩
      have hri : r = i.val + 1 := by dsimp [i]; omega
      exact ⟨i, hri, (hmem_iff i c).mp (hri ▸ hm)⟩
    · rintro ⟨i, rfl, hc⟩
      exact (hmem_iff i c).mpr hc

/-- Eliminating `(c, r)` on `ofRowLengths a R w hw` updates row `i` (`i.val + 1 ≤ r`) to
`max (w i) c`. -/
theorem elimCell_ofRowLengths {a R : ℕ} (w : Fin R → ℕ) (hw : IsBoundedRowLengths a R w)
    (p : ℕ × ℕ) (hp : p ∈ boardGrid a (R + 1)) :
    let w' : Fin R → ℕ := fun i ↦ if i.val + 1 ≤ p.2 then max (w i) p.1 else w i
    ∃ hw' : IsBoundedRowLengths a R w',
      elimCell (ofRowLengths a R w hw) p hp = ofRowLengths a R w' hw' := by
  intro w'
  obtain ⟨hp1, hpa, hp2, hpR⟩ := mem_boardGrid.mp hp
  have hw' : IsBoundedRowLengths a R w' := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [w']; split_ifs <;> simp [hw.1 i, hpa]
    · dsimp only [w']
      have hwij := hw.2 hij
      have hij_val : i.val ≤ j.val := hij
      split_ifs with hj hi hi
      · exact max_le_max hwij le_rfl
      · omega
      · exact hwij.trans (le_max_left _ _)
      · exact hwij
  refine ⟨hw', Subtype.ext ?_⟩
  ext ⟨c, r⟩
  simp only [coe_elimCell, coe_ofRowLengths, Finset.mem_union, mem_rowLengthsFinset, mem_rectTo]
  constructor
  · rintro (⟨i, rfl, hc1, hcw⟩ | ⟨hc1, hcp, hr1, hrp⟩)
    · refine ⟨i, rfl, hc1, ?_⟩
      dsimp only [w']
      split_ifs
      · exact hcw.trans (le_max_left _ _)
      · exact hcw
    · let i : Fin R := ⟨r - 1, by omega⟩
      refine ⟨i, by dsimp [i]; omega, hc1, ?_⟩
      dsimp only [w', i]
      rw [ite_eq_left (by omega)]
      exact hcp.trans (le_max_right _ _)
  · rintro ⟨i, rfl, hc1, hcw'⟩
    dsimp only [w'] at hcw'
    split_ifs at hcw' with hi
    · rcases le_max_iff.mp hcw' with hcw | hcp
      · exact .inl ⟨i, rfl, hc1, hcw⟩
      · exact .inr ⟨hc1, hcp, by omega, hi⟩
    · exact .inl ⟨i, rfl, hc1, hcw'⟩

/-- Exact row-profile characterization of `IsBoardLegalMove` on a nonempty board (`1 ≤ w ⟨0, hR⟩`).
-/
theorem isBoardLegalMove_ofRowLengths_iff {a R : ℕ} (hR : 0 < R) (w : Fin R → ℕ)
    (hw : IsBoundedRowLengths a R w) (hw0 : 1 ≤ w ⟨0, hR⟩) (c : ℕ) (j : Fin R) :
    IsBoardLegalMove a (R + 1) (ofRowLengths a R w hw).1 (c, j.val + 1) ↔
      1 ≤ c ∧ c ≤ a - 1 ∧ w j < c ∧
        ((c = w j + 1 ∧ 1 ≤ w j) ∨
          ∃ hj : 1 ≤ j.val, c ≤ w ⟨j.val - 1, by omega⟩) := by
  have hne : (ofRowLengths a R w hw).1.Nonempty :=
    ⟨(1, 1), mem_rowLengthsFinset.mpr ⟨⟨0, hR⟩, rfl, le_rfl, hw0⟩⟩
  rw [isBoardLegalMove_of_nonempty hne]
  simp only [coe_ofRowLengths, mem_boardGrid, isQuadOpenEdgeAdj_iff, mem_rowLengthsFinset]
  constructor
  · rintro ⟨⟨hc1, hca, _, _⟩, _, _, hnot, hadj⟩
    have hwjc : w j < c := by
      by_contra! hle
      exact hnot ⟨j, rfl, hc1, hle⟩
    refine ⟨hc1, hca, hwjc, ?_⟩
    rcases hadj with ⟨k, hk, hc2, hcw⟩ | ⟨k, hk, _, hcw⟩
    · have hkj : k = j := Fin.ext (by omega)
      subst hkj
      exact .inl ⟨by omega, by omega⟩
    · have hj1 : 1 ≤ j.val := by omega
      have hkj : k = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact .inr ⟨hj1, hkj ▸ hcw⟩
  · rintro ⟨hc1, hca, hwjc, hadj⟩
    refine ⟨⟨hc1, hca, by omega, by have := j.isLt; omega⟩, hc1, by omega, ?_, ?_⟩
    · rintro ⟨k, hk, _, hcw⟩
      have hkj : k = j := Fin.ext (by omega)
      subst hkj; omega
    · rcases hadj with ⟨rfl, hwj1⟩ | ⟨hj1, hcw⟩
      · exact .inl ⟨j, rfl, by omega, by omega⟩
      · exact .inr ⟨⟨j.val - 1, by omega⟩, by dsimp; omega, hc1, hcw⟩

@[simp, grind =] theorem ofRowLengths_zero_eq_empty (a R : ℕ) :
    ofRowLengths a R (fun _ ↦ 0) ⟨fun _ ↦ Nat.zero_le _, fun _ _ _ ↦ le_rfl⟩ =
      emptyBoard a (R + 1) := by
  apply Subtype.ext
  change rowLengthsFinset R (fun _ ↦ 0) = ∅
  ext ⟨c, r⟩
  simp only [mem_rowLengthsFinset, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, hc1, hc0⟩; omega

@[simp, grind =] theorem ofRowLengths_const_eq_fullBoard (a R : ℕ) :
    ofRowLengths a R (fun _ ↦ a - 1) ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩ =
      fullBoard a (R + 1) := by
  apply Subtype.ext
  change rowLengthsFinset R (fun _ ↦ a - 1) = boardGrid a (R + 1)
  ext ⟨c, r⟩
  simp only [mem_rowLengthsFinset, mem_boardGrid]
  exact ⟨fun ⟨i, hr, hc1, hca⟩ ↦ ⟨hc1, hca, by omega, by have := i.isLt; omega⟩,
    fun ⟨hc1, hca, hr1, hrR⟩ ↦ ⟨⟨r - 1, by omega⟩, by dsimp; omega, hc1, hca⟩⟩

end BoardModel

/-! ### 3. Section 3: Exact Misère Outcome Characterization when `b = 2` -/

section StrategyB2

/-- Board state for `b = 2` (`1 × (a - 1)` grid) with `k` shaded cells in row `1`. -/
def b2Board (a k : ℕ) (hk : k ≤ a - 1) : BoardState a 2 :=
  ofRowLengths a 1 (fun _ ↦ k) ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩

private lemma b2_adj_iff {a k : ℕ} (hk : k ≤ a - 1) (T : BoardState a 2) :
    (boardDigraph a 2).Adj (b2Board a k hk) T ↔
      ∃ hk' : k + 1 ≤ a - 1, T = b2Board a (k + 1) hk' := by
  constructor
  · rintro ⟨⟨c, r⟩, hm, rfl⟩
    obtain ⟨hc1, hca, hr1, hr2⟩ := mem_boardGrid.mp hm.1
    have hr : r = 1 := by omega
    subst hr
    by_cases hk0 : k = 0
    · subst hk0
      have hemp : (b2Board a 0 hk).1 = ∅ := by
        simp only [b2Board]; exact congrArg Subtype.val (ofRowLengths_zero_eq_empty a 1)
      have hc : c = 1 := by
        have hm' := hm; rw [hemp, isBoardLegalMove_empty] at hm'; exact (Prod.mk.inj hm'.2).1
      subst hc
      obtain ⟨_, heq⟩ := elimCell_ofRowLengths (fun _ : Fin 1 ↦ 0)
        ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩ (1, 1) hm.1
      exact ⟨hca, heq.trans (ofRowLengths_eq_iff.mpr (funext fun _ ↦ by simp))⟩
    · have hm' := (isBoardLegalMove_ofRowLengths_iff Nat.one_pos (fun _ : Fin 1 ↦ k)
        ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩ (by omega) c ⟨0, Nat.one_pos⟩).mp hm
      have hc_eq : c = k + 1 := by
        rcases hm'.2.2.2 with ⟨heq, _⟩ | ⟨hj, _⟩
        · exact heq
        · dsimp at hj; omega
      subst hc_eq
      obtain ⟨_, heq⟩ := elimCell_ofRowLengths (fun _ : Fin 1 ↦ k)
        ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩ (k + 1, 1) hm.1
      exact ⟨hca, heq.trans (ofRowLengths_eq_iff.mpr (funext fun _ ↦ by simp))⟩
  · rintro ⟨hk', rfl⟩
    have hpgrid : (k + 1, 1) ∈ boardGrid a 2 := mem_boardGrid.mpr ⟨by omega, hk', le_rfl, le_rfl⟩
    have hm : IsBoardLegalMove a 2 (b2Board a k hk).1 (k + 1, 1) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hemp : (b2Board a 0 hk).1 = ∅ := by
          simp only [b2Board]; exact congrArg Subtype.val (ofRowLengths_zero_eq_empty a 1)
        rw [hemp, isBoardLegalMove_empty]; exact ⟨hpgrid, rfl⟩
      · exact (isBoardLegalMove_ofRowLengths_iff Nat.one_pos (fun _ : Fin 1 ↦ k)
          ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩ (by omega) (k + 1) ⟨0, Nat.one_pos⟩).mpr
          ⟨by omega, hk', by omega, .inl ⟨rfl, by omega⟩⟩
    obtain ⟨_, heq⟩ := elimCell_ofRowLengths (fun _ : Fin 1 ↦ k)
      ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩ (k + 1, 1) hpgrid
    refine ⟨(k + 1, 1), hm, (heq.trans (ofRowLengths_eq_iff.mpr ?_)).symm⟩
    ext i; have : i = 0 := Subsingleton.elim i 0; subst this; simp

private lemma b2_isPPosition_iff (a : ℕ) :
    ∀ (d : ℕ) (_hd : d ≤ a - 1),
      (boardDigraph a 2).IsPPosition (boardDigraph_wellFounded_flip a 2)
        (b2Board a (a - 1 - d) (by omega)) ↔ Even d
  | 0, _ => by
    refine ⟨fun _ ↦ Even.zero, fun _ ↦ ?_⟩
    refine Digraph.isPPosition_of_isSink fun T hT ↦ ?_
    obtain ⟨hk', _⟩ := (b2_adj_iff (a := a) (k := a - 1 - 0) (by omega) T).mp hT
    omega
  | d + 1, hd => by
    rw [Digraph.isPPosition_iff_forall_isNPosition]
    constructor
    · intro hP
      have hk' : a - 1 - (d + 1) + 1 ≤ a - 1 := by omega
      have hadj : (boardDigraph a 2).Adj (b2Board a (a - 1 - (d + 1)) (by omega))
          (b2Board a (a - 1 - d) (by omega)) := by
        rw [b2_adj_iff]
        exact ⟨hk', ofRowLengths_eq_iff.mpr (funext fun _ ↦ by omega)⟩
      have hN := hP _ hadj
      rw [Digraph.isNPosition_iff_not_isPPosition, b2_isPPosition_iff a d (by omega)] at hN
      exact Nat.even_add_one.mpr hN
    · intro hev1 T hadj
      obtain ⟨hk', rfl⟩ := (b2_adj_iff _ T).mp hadj
      have heq_b : b2Board a (a - 1 - (d + 1) + 1) hk' = b2Board a (a - 1 - d) (by omega) :=
        ofRowLengths_eq_iff.mpr (funext fun _ ↦ by omega)
      rw [heq_b, Digraph.isNPosition_iff_not_isPPosition, b2_isPPosition_iff a d (by omega)]
      exact Nat.even_add_one.mp hev1

/-- For `a ≥ 2`, Player 1 has a winning strategy in the misère `(a, 2)` Erdős–Szekeres game if and
only if `a` is even. -/
theorem playerOneWinsMisere_two_iff {a : ℕ} (ha : 2 ≤ a) :
    PlayerOneWinsMisere a 2 ↔ Even a := by
  rw [playerOneWinsMisere_iff_board_isNPosition (by omega) (by omega),
    Digraph.isNPosition_iff_not_isPPosition]
  have hemp : emptyBoard a 2 = b2Board a (a - 1 - (a - 1)) (by omega) := by
    symm; simp only [Nat.sub_self, b2Board]; exact ofRowLengths_zero_eq_empty a 1
  rw [hemp, b2_isPPosition_iff a (a - 1) le_rfl]
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hodd : Odd (k + k - 1) := ⟨k - 1, by omega⟩
    have hev : Even (k + k) := ⟨k, rfl⟩
    exact ⟨fun _ ↦ hev, fun _ ↦ Nat.not_even_iff_odd.mpr hodd⟩
  · have hev : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    exact ⟨fun h ↦ absurd hev h, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)⟩

/-- For `a ≥ 2`, Player 2 has a winning strategy in the misère `(a, 2)` Erdős–Szekeres game if and
only if `a` is odd. -/
theorem playerTwoWinsMisere_two_iff {a : ℕ} (ha : 2 ≤ a) :
    PlayerTwoWinsMisere a 2 ↔ Odd a := by
  rw [← not_iff_not, ← playerOneWinsMisere_iff_not_playerTwoWinsMisere (by omega) (by omega),
    playerOneWinsMisere_two_iff ha, Nat.not_odd_iff_even]

end StrategyB2

/-! ### 4. Section 4: Winning Strategy when `b = 3` (Board and Explicit Permutation Form) -/

section StrategyB3

/-- Validity of `![r1, r2]` on `BoardState a 3`. -/
lemma valid_b3 {a r1 r2 : ℕ} (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) :
    IsBoundedRowLengths a 2 ![r1, r2] :=
  ⟨fun i ↦ by fin_cases i <;> dsimp <;> omega,
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega⟩

/-- Board state for `b = 3` (`2 × (a - 1)` grid) with row lengths `(r1, r2)`. -/
def b3Board (a r1 r2 : ℕ) (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) : BoardState a 3 :=
  ofRowLengths a 2 ![r1, r2] (valid_b3 h1 h2)

private lemma b3_move {a r1 r2 c : ℕ} {j : Fin 2} (hr1_pos : 1 ≤ r1) (h1 : r1 ≤ a - 1)
    (h2 : r2 ≤ r1) (hc1 : 1 ≤ c) (hca : c ≤ a - 1) (hwjc : ![r1, r2] j < c)
    (hadj : (c = ![r1, r2] j + 1 ∧ 1 ≤ ![r1, r2] j) ∨
      ∃ hj : 1 ≤ j.val, c ≤ ![r1, r2] ⟨j.val - 1, by omega⟩) :
    let r1' := max r1 c
    let r2' := if j = 1 then max r2 c else r2
    ∃ (h1' : r1' ≤ a - 1) (h2' : r2' ≤ r1'),
      (boardDigraph a 3).Adj (b3Board a r1 r2 h1 h2) (b3Board a r1' r2' h1' h2') := by
  intro r1' r2'
  have h1' : r1' ≤ a - 1 := max_le h1 hca
  have h2' : r2' ≤ r1' := by dsimp [r1', r2']; split_ifs <;> omega
  have hm := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![r1, r2] (valid_b3 h1 h2)
    (by simpa using hr1_pos) c j).mpr ⟨hc1, hca, hwjc, hadj⟩
  obtain ⟨_, heq⟩ := elimCell_ofRowLengths ![r1, r2] (valid_b3 h1 h2) (c, j.val + 1) hm.1
  refine ⟨h1', h2', (c, j.val + 1), hm, (heq.trans (ofRowLengths_eq_iff.mpr ?_)).symm⟩
  ext idx; fin_cases idx <;> fin_cases j <;> simp [r1', r2']

/-- Class-`P` invariant for the `(a, 3)` board game (`a ≥ 3`): for `1 ≤ i ≤ a - 2`, the board with
`i` shaded cells in row `1` and `i - 1` shaded cells in row `2` is a `P`-position. -/
theorem isPPosition_b3_diag {a : ℕ} (ha : 3 ≤ a) :
    ∀ (d : ℕ) (hd : d ≤ a - 3),
      let i := a - 2 - d
      (boardDigraph a 3).IsPPosition (boardDigraph_wellFounded_flip a 3)
        (b3Board a i (i - 1) (by omega) (by omega))
  | 0, _ => by
    dsimp only [Nat.sub_zero]
    rw [Digraph.isPPosition_iff_forall_isNPosition]
    rintro T ⟨⟨c, r⟩, hm, rfl⟩
    obtain ⟨hc1, hca, hr1, hr2⟩ := mem_boardGrid.mp hm.1
    obtain ⟨_, heq⟩ := elimCell_ofRowLengths ![a - 2, a - 2 - 1]
      (valid_b3 (by omega) (by omega)) (c, r) hm.1
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![a - 2, a - 2 - 1]
        (valid_b3 (by omega) (by omega)) (by dsimp; omega) c 0).mp hm
      dsimp at hm'
      have hc_eq : c = a - 1 := by omega
      subst hc_eq
      have hT : elimCell (b3Board a (a - 2) (a - 2 - 1) (by omega) (by omega)) (a - 1, 1) hm.1 =
          b3Board a (a - 1) (a - 2 - 1) le_rfl (by omega) :=
        heq.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp; omega))
      rw [hT]
      obtain ⟨h1', h2', hadj'⟩ := b3_move (a := a) (r1 := a - 1) (r2 := a - 2 - 1)
        (c := a - 1) (j := 1) (by omega) le_rfl (by omega) (by omega) le_rfl
        (by dsimp; omega) (.inr ⟨le_rfl, by dsimp; exact le_rfl⟩)
      refine ⟨_, hadj', ?_⟩
      have hfull : b3Board a (max (a - 1) (a - 1))
          (if (1 : Fin 2) = 1 then max (a - 2 - 1) (a - 1) else a - 2 - 1) h1' h2' =
          fullBoard a 3 := by
        rw [← ofRowLengths_const_eq_fullBoard a 2]
        exact ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega)
      rw [hfull]; exact isPPosition_fullBoard a 3
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![a - 2, a - 2 - 1]
        (valid_b3 (by omega) (by omega)) (by dsimp; omega) c 1).mp hm
      dsimp at hm'
      have hc_eq : c = a - 2 := by
        rcases hm'.2.2.2 with ⟨heq', _⟩ | ⟨_, hle⟩ <;> omega
      subst hc_eq
      have hT : elimCell (b3Board a (a - 2) (a - 2 - 1) (by omega) (by omega)) (a - 2, 2) hm.1 =
          b3Board a (a - 2) (a - 2) (by omega) le_rfl :=
        heq.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega))
      rw [hT]
      obtain ⟨h1', h2', hadj'⟩ := b3_move (a := a) (r1 := a - 2) (r2 := a - 2)
        (c := a - 1) (j := 1) (by omega) (by omega) le_rfl (by omega) le_rfl
        (by dsimp; omega) (.inl ⟨by dsimp; omega, by dsimp; omega⟩)
      refine ⟨_, hadj', ?_⟩
      have hfull : b3Board a (max (a - 2) (a - 1))
          (if (1 : Fin 2) = 1 then max (a - 2) (a - 1) else a - 2) h1' h2' =
          fullBoard a 3 := by
        rw [← ofRowLengths_const_eq_fullBoard a 2]
        exact ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega)
      rw [hfull]; exact isPPosition_fullBoard a 3
  | d + 1, hd => by
    set i := a - 2 - (d + 1)
    have hi1 : 1 ≤ i := by omega
    rw [Digraph.isPPosition_iff_forall_isNPosition]
    rintro T ⟨⟨c, r⟩, hm, rfl⟩
    obtain ⟨hc1, hca, hr1, hr2⟩ := mem_boardGrid.mp hm.1
    obtain ⟨_, heq⟩ := elimCell_ofRowLengths ![i, i - 1]
      (valid_b3 (by omega) (by omega)) (c, r) hm.1
    have ih := isPPosition_b3_diag ha d (by omega)
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![i, i - 1]
        (valid_b3 (by omega) (by omega)) (by dsimp; omega) c 0).mp hm
      dsimp at hm'
      have hc_eq : c = i + 1 := by
        rcases hm'.2.2.2 with ⟨heq', _⟩ | ⟨hj, _⟩
        · exact heq'
        · exact absurd hj (by decide)
      subst hc_eq
      have hT : elimCell (b3Board a i (i - 1) (by omega) (by omega)) (i + 1, 1) hm.1 =
          b3Board a (i + 1) (i - 1) (by omega) (by omega) :=
        heq.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp; omega))
      rw [hT]
      obtain ⟨h1', h2', hadj'⟩ := b3_move (a := a) (r1 := i + 1) (r2 := i - 1) (c := i) (j := 1)
        (by omega) (by omega) (by omega) hi1 (by omega) (by dsimp; omega)
        (.inr ⟨le_rfl, by dsimp; omega⟩)
      refine ⟨_, hadj', ?_⟩
      convert ih using 1; apply ofRowLengths_eq_iff.mpr; ext idx; fin_cases idx <;> dsimp <;> omega
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![i, i - 1]
        (valid_b3 (by omega) (by omega)) (by dsimp; omega) c 1).mp hm
      dsimp at hm'
      have hc_eq : c = i := by
        rcases hm'.2.2.2 with ⟨heq', _⟩ | ⟨_, hle⟩ <;> omega
      subst hc_eq
      have hT : elimCell (b3Board a i (i - 1) (by omega) (by omega)) (i, 2) hm.1 =
          b3Board a i i (by omega) le_rfl :=
        heq.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega))
      rw [hT]
      obtain ⟨h1', h2', hadj'⟩ := b3_move (a := a) (r1 := i) (r2 := i) (c := i + 1) (j := 0)
        hi1 (by omega) le_rfl (by omega) (by omega) (by dsimp; omega)
        (.inl ⟨by dsimp, by dsimp; omega⟩)
      refine ⟨_, hadj', ?_⟩
      convert ih using 1; apply ofRowLengths_eq_iff.mpr; ext idx; fin_cases idx <;> dsimp <;> omega

/-- Player 1 has a winning strategy in the misère `(a, 3)` Erdős–Szekeres game for every
`a ≥ 3`. -/
theorem playerOneWinsMisere_three {a : ℕ} (ha : 3 ≤ a) :
    PlayerOneWinsMisere a 3 := by
  rw [playerOneWinsMisere_iff_board_isNPosition (by omega) (by omega)]
  have hpgrid : (1, 1) ∈ boardGrid a 3 := mem_boardGrid.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  have hm : IsBoardLegalMove a 3 (emptyBoard a 3).1 (1, 1) := by
    rw [coe_emptyBoard, isBoardLegalMove_empty]; exact ⟨hpgrid, rfl⟩
  refine ⟨elimCell (emptyBoard a 3) (1, 1) hpgrid, ⟨(1, 1), hm, rfl⟩, ?_⟩
  have heq : elimCell (emptyBoard a 3) (1, 1) hpgrid =
      b3Board a (a - 2 - (a - 3)) (a - 2 - (a - 3) - 1) (by omega) (by omega) := by
    ext ⟨c, r⟩
    simp only [coe_elimCell, coe_emptyBoard, Finset.empty_union, mem_rectTo, b3Board,
      coe_ofRowLengths, mem_rowLengthsFinset]
    constructor
    · rintro ⟨hc1, hc2, hr1, hr2⟩
      exact ⟨0, by omega, hc1, by dsimp; omega⟩
    · rintro ⟨idx, rfl, hc1, hcle⟩
      fin_cases idx <;> dsimp at hcle ⊢ <;> omega
  rw [heq]
  exact isPPosition_b3_diag ha (a - 3) le_rfl

/-- Symmetric corollary: Player 1 wins the misère `(3, b)`-game for every `b ≥ 3`. -/
theorem playerOneWinsMisere_three_left {b : ℕ} (hb : 3 ≤ b) :
    PlayerOneWinsMisere 3 b :=
  (playerOneWinsMisere_comm (by omega) (by omega)).mpr (playerOneWinsMisere_three hb)

/-- 1-indexed value `m_{ℓ - 1}` of the second-largest left-to-right maximum of `π : Equiv.Perm (Fin
n)`, i.e., `(π j).val + 1` where `j ∈ π.lmaxSet` has maximum `(π j).val < n - 1` (`0` if fewer than
two left-to-right maxima exist). -/
def secondLargestLMaxOneIndexed {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((π.lmaxSet.filter fun i ↦ (π i).val < n - 1).image fun i ↦ (π i).val + 1).sup id

/-- Explicit computable permutation strategy for Player 1 in the `(a, 3)`-game (`a ≥ 3`), written
in terms of the left-to-right maxima `m_1 < m_2 < ⋯ < m_ℓ = n`:
- on `n = 0`, play `0` (`π_1 = 1`);
- on `n = 2a - 4`, play 1-indexed value `2a - 4` (0-indexed `2a - 5`, corresponding to `(a - 1,
  2)`);
- otherwise, if Player 2's move `π_n` was not `m_ℓ` (`n` in 1-indexed values), play `π_{n+1} = n +
  1` (`Fin.last n`); if Player 2's move was `m_ℓ`, play `m_{ℓ - 1}` in 1-indexed values (0-indexed
  `secondLargestLMaxOneIndexed π - 1`). -/
def permStrategyB3 (a : ℕ) : PermStrategy := fun n π ↦
  if hn0 : n = 0 then 0
  else if n = 2 * a - 4 then ⟨min (2 * a - 5) n, by omega⟩
  else if (π ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos⟩).val < n - 1 then
    Fin.last n
  else
    ⟨min (secondLargestLMaxOneIndexed π - 1) n, by omega⟩

private lemma b3_perm_board_state_props {a n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hka : k ≤ a - 1) (hn_eq : n = 2 * k - 1)
    (hav : ¬ HasForbiddenMonotone a 3 π)
    (hboard : avoidsPermToBoard (by omega) (by omega) ⟨⟨n, π⟩, hav⟩ =
      b3Board a k (k - 1) hka (by omega)) :
    (∀ i : Fin n, seidenbergPair π i ∈
      (Finset.Icc 1 k ×ˢ ({1} : Finset ℕ)) ∪ (Finset.Icc 1 (k - 1) ×ˢ ({2} : Finset ℕ))) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ k → ∃! i : Fin n, seidenbergPair π i = (c, 1)) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ k - 1 → ∃! i : Fin n, seidenbergPair π i = (c, 2)) := by
  let U1 := Finset.Icc 1 k ×ˢ ({1} : Finset ℕ)
  let U2 := Finset.Icc 1 (k - 1) ×ˢ ({2} : Finset ℕ)
  have hdisj : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [U1, U2, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
    omega
  have hUcard : (U1 ∪ U2).card = n := by
    rw [Finset.card_union_of_disjoint hdisj]
    simp only [U1, U2, Finset.card_product, Finset.card_singleton, Nat.mul_one, Nat.card_Icc,
      Nat.add_sub_cancel]
    omega
  have hsub : seidenbergShadedSet π ⊆ U1 ∪ U2 := by
    intro p hp
    have helim : p ∈ (b3Board a k (k - 1) hka (by omega)).1 := by
      rw [← hboard]; exact seidenbergShadedSet_subset_seidenbergElimSet π hp
    obtain ⟨idx, hidx, hc1, hcle⟩ := mem_rowLengthsFinset.mp helim
    fin_cases idx <;> dsimp at hidx hcle
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hcle⟩,
        Finset.mem_singleton.mpr hidx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hcle⟩,
        Finset.mem_singleton.mpr hidx⟩)
  have hbij : seidenbergShadedSet π = U1 ∪ U2 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_seidenbergShadedSet, hUcard])
  refine ⟨fun i ↦ hbij ▸ mem_seidenbergShadedSet.mpr ⟨i, rfl⟩, fun c hc1 hck ↦ ?_,
    fun c hc1 hck ↦ ?_⟩
  · have hmem : (c, 1) ∈ seidenbergShadedSet π := hbij.symm ▸ Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hck⟩, Finset.mem_singleton_self 1⟩)
    obtain ⟨i, hi⟩ := mem_seidenbergShadedSet.mp hmem
    exact ⟨i, hi, fun j hj ↦ seidenbergPair_injective π (hj.trans hi.symm)⟩
  · have hmem : (c, 2) ∈ seidenbergShadedSet π := hbij.symm ▸ Finset.mem_union_right _
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hck⟩, Finset.mem_singleton_self 2⟩)
    obtain ⟨i, hi⟩ := mem_seidenbergShadedSet.mp hmem
    exact ⟨i, hi, fun j hj ↦ seidenbergPair_injective π (hj.trans hi.symm)⟩

private lemma b3_max_pos_has_pair {a n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hka : k ≤ a - 1) (hn_eq : n = 2 * k - 1)
    (hav : ¬ HasForbiddenMonotone a 3 π)
    (hboard : avoidsPermToBoard (by omega) (by omega) ⟨⟨n, π⟩, hav⟩ =
      b3Board a k (k - 1) hka (by omega)) :
    ∃ i_max : Fin n, (π i_max).val = n - 1 ∧ seidenbergPair π i_max = (k, 1) := by
  have hn_pos : 0 < n := by omega
  let i_max : Fin n := π.symm ⟨n - 1, by omega⟩
  have himax_val : (π i_max).val = n - 1 := by simp [i_max]
  have himax_lmax : π.IsLeftToRightMaxAt i_max := fun j hj ↦
    lt_of_le_of_ne (Fin.le_def.mpr (by have := (π j).isLt; omega)) (π.injective.ne hj.ne)
  have hdec1 : decEndLen π i_max = 1 := (decEndLen_eq_one_iff_isLeftToRightMaxAt π i_max).mpr
    himax_lmax
  obtain ⟨_, hex1, _⟩ := b3_perm_board_state_props hk1 hka hn_eq hav hboard
  obtain ⟨i_k, hik_pair, _⟩ := hex1 k hk1 le_rfl
  refine ⟨i_max, himax_val, ?_⟩
  rcases eq_or_ne i_max i_k with rfl | hne
  · exact hik_pair
  · exfalso
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hπgt : π i_k < π i_max :=
        lt_of_le_of_ne (Fin.le_def.mpr (by have := (π i_k).isLt; omega)) (π.injective.ne hlt.ne')
      have := decEndLen_lt_of_gt hlt hπgt
      have hik2 : decEndLen π i_k = 1 := (Prod.mk.inj hik_pair).2
      omega
    · have hπlt : π i_k < π i_max :=
        lt_of_le_of_ne (Fin.le_def.mpr (by have := (π i_k).isLt; omega)) (π.injective.ne hgt.ne)
      have := incEndLen_lt_of_lt hgt hπlt
      have hik1 : incEndLen π i_k = k := (Prod.mk.inj hik_pair).1
      obtain ⟨hall, _, _⟩ := b3_perm_board_state_props hk1 hka hn_eq hav hboard
      have hmem := hall i_max
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        fst_seidenbergPair, snd_seidenbergPair, hdec1] at hmem
      omega

/-- For every `a ≥ 3`, the computable left-to-right maxima strategy `permStrategyB3 a` is a winning
misère strategy for Player 1 in the `(a, 3)` Erdős–Szekeres game. -/
theorem isWinningMisereStrategyP1_permStrategyB3 {a : ℕ} (ha : 3 ≤ a) :
    IsWinningMisereStrategyP1 a 3 (permStrategyB3 a) := by
  let σ := permStrategyB3 a
  have ha0 : 0 < a := by omega
  have hb0 : 0 < 3 := by omega
  rw [isWinningMisereStrategyP1_iff_gameEndTurn ha0 hb0]
  intro τ
  set T := gameEndTurn a 3 ha0 hb0 σ τ
  have hinv : ∀ m : ℕ, (hm : m ≤ a - 2) → 2 * m < T →
      ∃ hlt1 : 2 * m + 1 < T,
        avoidsPermToBoard ha0 hb0
          ⟨playTrace σ τ (2 * m + 1), not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hlt1⟩ =
        if hm_end : m = a - 2 then fullBoard a 3
        else b3Board a (m + 1) m (by omega) (by omega) := by
    intro m
    induction m with
    | zero =>
      intro _ h0
      have hstep : playTrace σ τ 1 = ⟨1, extendPerm 1 0⟩ := rfl
      have hpair : seidenbergPair (extendPerm (1 : Equiv.Perm (Fin 0)) 0) (Fin.last 0) = (1, 1) :=
        seidenbergPair_extendPerm_zero 1 0
      have hnot1 : ¬ HasForbiddenMonotone a 3 (playTrace σ τ 1).2 := by
        rw [hstep]; dsimp only
        rw [hasForbiddenMonotone_extendPerm_iff ha0 hb0]
        rw [show incEndLen (extendPerm (1 : Equiv.Perm (Fin 0)) 0) (Fin.last 0) = 1 from
            congrArg Prod.fst hpair,
          show decEndLen (extendPerm (1 : Equiv.Perm (Fin 0)) 0) (Fin.last 0) = 1 from
            congrArg Prod.snd hpair]
        simp only [not_hasForbiddenMonotone_zero, false_or, not_or]; omega
      have hlt1 : 1 < T := lt_of_le_of_ne (one_le_gameEndTurn ha0 hb0 σ τ) fun heq ↦
        hnot1 (heq ▸ hasForbiddenMonotone_gameEndTurn ha0 hb0 σ τ)
      refine ⟨hlt1, ?_⟩
      rw [dite_eq_right (by omega)]
      apply Subtype.ext
      change seidenbergElimSet (playTrace σ τ 1).2 = rowLengthsFinset 2 ![1, 0]
      rw [hstep]; dsimp only
      rw [seidenbergElimSet_extendPerm, seidenbergElimSet_zero, Finset.empty_union,
        show incEndLen (extendPerm (1 : Equiv.Perm (Fin 0)) 0) (Fin.last 0) = 1 from
          congrArg Prod.fst hpair,
        show decEndLen (extendPerm (1 : Equiv.Perm (Fin 0)) 0) (Fin.last 0) = 1 from
          congrArg Prod.snd hpair]
      ext ⟨c, r⟩
      simp only [Finset.mem_product, Finset.mem_Icc, mem_rowLengthsFinset]
      constructor
      · rintro ⟨⟨hc1, hc2⟩, ⟨hr1, hr2⟩⟩
        exact ⟨0, by omega, hc1, by dsimp; omega⟩
      · rintro ⟨idx, rfl, hc1, hcle⟩
        fin_cases idx <;> dsimp at hcle ⊢ <;> omega
    | succ m ih =>
      intro hm_le h2m2
      obtain ⟨hlt_prev, hboard_prev⟩ := ih (by omega) (by omega)
      rw [dite_eq_right (by omega)] at hboard_prev
      set k := m + 1
      have hk1 : 1 ≤ k := by omega
      have hka : k ≤ a - 2 := by omega
      have hlen1 : (playTrace σ τ (2 * m + 1)).1 = 2 * m + 1 := fst_playTrace σ τ _
      rcases hpt1 : playTrace σ τ (2 * m + 1) with ⟨n₁, π₁⟩
      have hn₁ : n₁ = 2 * m + 1 := by rw [← hlen1, hpt1]
      have hav₁ : ¬ HasForbiddenMonotone a 3 π₁ := by
        have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hlt_prev
        rwa [hpt1] at this
      have hb₁ : avoidsPermToBoard ha0 hb0 ⟨⟨n₁, π₁⟩, hav₁⟩ =
          b3Board a k (k - 1) (by omega) (by omega) := by
        apply Subtype.ext
        have hprev := congrArg Subtype.val hboard_prev
        dsimp [avoidsPermToBoard, b3Board] at hprev ⊢
        rw [hpt1] at hprev; exact hprev
      let v₂ := τ n₁ π₁
      have hpt2 : playTrace σ τ (2 * (m + 1)) = ⟨n₁ + 1, extendPerm π₁ v₂⟩ := by
        have hstep := playTrace_succ_of_odd (σ := σ) (τ := τ) (t := 2 * m + 1) ⟨m, rfl⟩
        rw [hpt1] at hstep
        exact hstep
      have hav₂ : ¬ HasForbiddenMonotone a 3 (extendPerm π₁ v₂) := by
        have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 h2m2
        rwa [hpt2] at this
      set π₂ := extendPerm π₁ v₂
      have hgrid₂ : seidenbergPair π₂ (Fin.last n₁) ∈ boardGrid a 3 :=
        ((not_hasForbiddenMonotone_iff_seidenbergElimSet_subset ha0 hb0 π₂).mp hav₂)
          (seidenbergShadedSet_subset_seidenbergElimSet π₂
            (mem_seidenbergShadedSet.mpr ⟨Fin.last n₁, rfl⟩))
      have hb₁_set : seidenbergElimSet π₁ = (b3Board a k (k - 1) (by omega) (by omega)).1 :=
        congrArg Subtype.val hb₁
      have hquad₂ : IsQuadOpenEdgeAdj (b3Board a k (k - 1) (by omega) (by omega)).1
          (seidenbergPair π₂ (Fin.last n₁)) := by
        rw [← hb₁_set]
        exact (prop_legal_moves_quadrant (by omega : 0 < n₁) π₁
          (seidenbergPair π₂ (Fin.last n₁))).mp ⟨v₂, rfl⟩
      have hne_b1 : (b3Board a k (k - 1) (by omega) (by omega)).1.Nonempty :=
        ⟨(1, 1), mem_rowLengthsFinset.mpr ⟨0, rfl, le_rfl, by dsimp; exact hk1⟩⟩
      have hm₂ : IsBoardLegalMove a 3 (b3Board a k (k - 1) (by omega) (by omega)).1
          (seidenbergPair π₂ (Fin.last n₁)) :=
        (isBoardLegalMove_of_nonempty hne_b1).mpr ⟨hgrid₂, hquad₂⟩
      have hp2_cases : seidenbergPair π₂ (Fin.last n₁) = (k + 1, 1) ∨
          seidenbergPair π₂ (Fin.last n₁) = (k, 2) := by
        rcases hpair_eq : seidenbergPair π₂ (Fin.last n₁) with ⟨c, r⟩
        rw [hpair_eq] at hm₂ hgrid₂
        obtain ⟨hc1, hca, hr1, hr2⟩ := mem_boardGrid.mp hgrid₂
        have hr12 : r = 1 ∨ r = 2 := by omega
        rcases hr12 with rfl | rfl
        · have hm' := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![k, k - 1]
            (valid_b3 (by omega) (by omega)) (by dsimp; omega) c 0).mp hm₂
          dsimp at hm'
          have hc_eq : c = k + 1 := by
            rcases hm'.2.2.2 with ⟨heq', _⟩ | ⟨hj, _⟩
            · exact heq'
            · exact absurd hj (by decide)
          exact .inl (Prod.ext hc_eq rfl)
        · have hm' := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![k, k - 1]
            (valid_b3 (by omega) (by omega)) (by dsimp; omega) c 1).mp hm₂
          dsimp at hm'
          have hc_eq : c = k := by
            rcases hm'.2.2.2 with ⟨heq', _⟩ | ⟨_, hle⟩ <;> omega
          exact .inr (Prod.ext hc_eq rfl)
      have hv₂_last_iff : seidenbergPair π₂ (Fin.last n₁) = (k + 1, 1) ↔ v₂ = Fin.last n₁ := by
        rw [← isLeftToRightMaxAt_extendPerm_last π₁ v₂,
          ← decEndLen_eq_one_iff_isLeftToRightMaxAt]
        rcases hp2_cases with h1 | h2
        · rw [h1, show decEndLen π₂ (Fin.last n₁) = 1 from congrArg Prod.snd h1]; simp
        · rw [h2, show decEndLen π₂ (Fin.last n₁) = 2 from congrArg Prod.snd h2]; simp
      let v₃ := σ (n₁ + 1) π₂
      have hpt3 : playTrace σ τ (2 * (m + 1) + 1) = ⟨n₁ + 2, extendPerm π₂ v₃⟩ := by
        have hstep := playTrace_succ_of_even (σ := σ) (τ := τ) (t := 2 * (m + 1)) ⟨m + 1, by omega⟩
        rw [hpt2] at hstep; exact hstep
      obtain ⟨hall₁, hex1₁, _⟩ := b3_perm_board_state_props hk1 (by omega) (by omega) hav₁ hb₁
      obtain ⟨i_max, himax_val, himax_pair⟩ :=
        b3_max_pos_has_pair hk1 (by omega) (by omega) hav₁ hb₁
      by_cases hm_end : m + 1 = a - 2
      · have hn2_eq : n₁ + 1 = 2 * a - 4 := by omega
        have hv₃_val : v₃.val = 2 * a - 5 := by
          change (permStrategyB3 a (n₁ + 1) π₂).val = 2 * a - 5
          unfold permStrategyB3
          rw [dite_eq_right (by omega), ite_eq_left hn2_eq]; dsimp; omega
        have hv₃_pair : seidenbergPair (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = (a - 1, 2) := by
          apply Prod.ext
          · rw [fst_seidenbergPair, incEndLen_extendPerm_last, hv₃_val]
            refine le_antisymm ?_ ?_
            · have hsup : (Finset.univ.filter fun j : Fin (n₁ + 1) ↦ (π₂ j).val < 2 * a - 5).sup
                  (incEndLen π₂) ≤ a - 2 := Finset.sup_le fun j hj ↦ by
                have hjv : (π₂ j).val < 2 * a - 5 := (Finset.mem_filter.mp hj).2
                refine Fin.lastCases ?_ (fun i ↦ ?_) j hjv
                · intro hlast
                  rcases hp2_cases with h1 | h2
                  · have hv2 := hv₂_last_iff.mp h1
                    simp [π₂, hv2] at hlast; omega
                  · simp [show incEndLen π₂ (Fin.last n₁) = k from congrArg Prod.fst h2]; omega
                · intro _
                  rw [incEndLen_extendPerm_castSucc]
                  have hmem := hall₁ i
                  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
                    Finset.mem_singleton, fst_seidenbergPair] at hmem
                  omega
              omega
            · rcases hp2_cases with h1 | h2
              · have hv2 : v₂ = Fin.last n₁ := hv₂_last_iff.mp h1
                have hi_lt : (π₂ i_max.castSucc).val < 2 * a - 5 := by
                  simp [π₂, hv2, Fin.succAbove_last, himax_val]; omega
                have hle := Finset.le_sup
                  (s := Finset.univ.filter fun j : Fin (n₁ + 1) ↦ (π₂ j).val < 2 * a - 5)
                  (f := incEndLen π₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩)
                rw [incEndLen_extendPerm_castSucc,
                  show incEndLen π₁ i_max = k from congrArg Prod.fst himax_pair] at hle
                omega
              · have hv2_ne : v₂ ≠ Fin.last n₁ := fun h ↦ by
                  have := hv₂_last_iff.mpr h; rw [h2] at this; cases this
                have hv2_lt : v₂.val < 2 * a - 5 := by
                  have := v₂.isLt; have : v₂.val ≠ n₁ := fun heq ↦ hv2_ne (Fin.ext heq); omega
                have hlast_lt : (π₂ (Fin.last n₁)).val < 2 * a - 5 := by simpa [π₂] using hv2_lt
                have hle := Finset.le_sup
                  (s := Finset.univ.filter fun j : Fin (n₁ + 1) ↦ (π₂ j).val < 2 * a - 5)
                  (f := incEndLen π₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_lt⟩)
                rw [show incEndLen π₂ (Fin.last n₁) = k from congrArg Prod.fst h2] at hle
                omega
          · rw [snd_seidenbergPair, decEndLen_extendPerm_last, hv₃_val]
            let j_top : Fin (n₁ + 1) := π₂.symm ⟨2 * a - 5, by omega⟩
            have hj_val : (π₂ j_top).val = 2 * a - 5 := by simp [j_top]
            have hfilt_eq : (Finset.univ.filter fun j : Fin (n₁ + 1) ↦ 2 * a - 5 ≤ (π₂ j).val) =
                {j_top} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun hge ↦ π₂.injective (Fin.ext (by have := (π₂ j).isLt; omega)),
                fun h ↦ h ▸ hj_val.ge⟩
            have hj_lmax : π₂.IsLeftToRightMaxAt j_top := fun j hj ↦
              lt_of_le_of_ne (Fin.le_def.mpr (by have := (π₂ j).isLt; omega))
                (π₂.injective.ne hj.ne)
            rw [hfilt_eq, Finset.sup_singleton,
              (decEndLen_eq_one_iff_isLeftToRightMaxAt π₂ j_top).mpr hj_lmax]
        have hav₃ : ¬ HasForbiddenMonotone a 3 (extendPerm π₂ v₃) := by
          rw [hasForbiddenMonotone_extendPerm_iff ha0 hb0,
            show incEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = a - 1 from
              congrArg Prod.fst hv₃_pair,
            show decEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = 2 from
              congrArg Prod.snd hv₃_pair]
          simp only [hav₂, false_or, not_or]; omega
        have hlt3 : 2 * (m + 1) + 1 < T := lt_of_le_of_ne (by omega) fun heq ↦ by
          have hforb : HasForbiddenMonotone a 3 (playTrace σ τ T).2 :=
            hasForbiddenMonotone_gameEndTurn ha0 hb0 σ τ
          rw [← heq, hpt3] at hforb; exact hav₃ hforb
        refine ⟨hlt3, ?_⟩
        rw [dite_eq_left hm_end]
        apply (eq_fullBoard_iff_mem_corner (by omega) (by omega) _).mpr
        change (a - 1, 2) ∈ seidenbergElimSet (playTrace σ τ (2 * (m + 1) + 1)).2
        rw [hpt3]; dsimp only
        exact seidenbergShadedSet_subset_seidenbergElimSet _
          (mem_seidenbergShadedSet.mpr ⟨Fin.last (n₁ + 1), hv₃_pair⟩)
      · have hn2_ne : n₁ + 1 ≠ 2 * a - 4 := by omega
        rcases hp2_cases with h1 | h2
        · have hv2 : v₂ = Fin.last n₁ := hv₂_last_iff.mp h1
          have hlast_val : (π₂ ⟨n₁, Nat.lt_succ_self n₁⟩).val = n₁ := by
            change (extendPerm π₁ v₂ (Fin.last n₁)).val = n₁; simp [hv2]
          have hsec : secondLargestLMaxOneIndexed π₂ = n₁ := by
            unfold secondLargestLMaxOneIndexed
            refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
            · obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hx
              have hjlt : (π₂ j).val < n₁ := by simpa using (Finset.mem_filter.mp hjF).2
              dsimp; omega
            · have himax_in : i_max.castSucc ∈
                  π₂.lmaxSet.filter (fun j ↦ (π₂ j).val < n₁ + 1 - 1) := by
                rw [Finset.mem_filter, Equiv.Perm.mem_lmaxSet_iff,
                  isLeftToRightMaxAt_extendPerm_castSucc]
                refine ⟨(decEndLen_eq_one_iff_isLeftToRightMaxAt π₁ i_max).mp
                  (congrArg Prod.snd himax_pair), ?_⟩
                simp [π₂, hv2, Fin.succAbove_last, himax_val]; omega
              have hle := Finset.le_sup
                (s := (π₂.lmaxSet.filter fun j ↦ (π₂ j).val < n₁ + 1 - 1).image
                  fun j ↦ (π₂ j).val + 1)
                (f := id) (Finset.mem_image.mpr ⟨i_max.castSucc, himax_in, rfl⟩)
              have hval_imax : (π₂ i_max.castSucc).val + 1 = n₁ := by
                simp only [π₂, extendPerm_castSucc, hv2, Fin.succAbove_last, Fin.val_castSucc,
                  himax_val]
                omega
              exact hval_imax.symm.le.trans hle
          have hv₃_val : v₃.val = n₁ - 1 := by
            have hv₃_eq : v₃ = ⟨min (secondLargestLMaxOneIndexed π₂ - 1) (n₁ + 1), by omega⟩ := by
              change permStrategyB3 a (n₁ + 1) π₂ = _
              unfold permStrategyB3
              rw [dite_eq_right (by omega), ite_eq_right hn2_ne,
                ite_eq_right (by simpa using not_lt.mpr hlast_val.ge)]
            rw [hv₃_eq]; dsimp; rw [hsec]; omega
          have hv₃_pair : seidenbergPair (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = (k, 2) := by
            apply Prod.ext
            · rw [fst_seidenbergPair, incEndLen_extendPerm_last, hv₃_val]
              refine le_antisymm ?_ ?_
              · have hsup : (Finset.univ.filter fun j : Fin (n₁ + 1) ↦ (π₂ j).val < n₁ - 1).sup
                    (incEndLen π₂) ≤ k - 1 := Finset.sup_le fun j hj ↦ by
                  have hjv : (π₂ j).val < n₁ - 1 := (Finset.mem_filter.mp hj).2
                  refine Fin.lastCases ?_ (fun i ↦ ?_) j hjv
                  · intro hl; simp [π₂, hv2] at hl; omega
                  · intro hi_lt
                    rw [incEndLen_extendPerm_castSucc]
                    have hne_max : i ≠ i_max := fun heq ↦ by
                      subst heq; simp [π₂, hv2, Fin.succAbove_last, himax_val] at hi_lt
                    have hmem := hall₁ i
                    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
                      Finset.mem_singleton, fst_seidenbergPair, snd_seidenbergPair] at hmem
                    rcases hmem with ⟨⟨_, hle⟩, hdec1⟩ | ⟨⟨_, hle⟩, _⟩
                    · rcases lt_or_eq_of_le hle with hlt | heq_k
                      · omega
                      · exfalso; apply hne_max
                        obtain ⟨_, _, huniq⟩ := hex1₁ k hk1 le_rfl
                        exact (huniq i (Prod.ext heq_k hdec1)).trans (huniq i_max himax_pair).symm
                    · exact hle
                omega
              · by_cases hk_one : k = 1
                · omega
                · obtain ⟨i_prev, hip_pair, _⟩ := hex1₁ (k - 1) (by omega) (by omega)
                  have hip_ne : i_prev ≠ i_max := fun heq ↦ by
                    have := heq ▸ hip_pair; rw [himax_pair] at this
                    have := congrArg Prod.fst this; omega
                  have hip_lt : (π₂ i_prev.castSucc).val < n₁ - 1 := by
                    simp only [π₂, extendPerm_castSucc, hv2, Fin.succAbove_last, Fin.val_castSucc]
                    have := (π₁ i_prev).isLt
                    have hval_ne : (π₁ i_prev).val ≠ n₁ - 1 := fun heq ↦
                      hip_ne (π₁.injective (Fin.ext (heq.trans himax_val.symm)))
                    omega
                  have hle := Finset.le_sup
                    (s := Finset.univ.filter fun j : Fin (n₁ + 1) ↦ (π₂ j).val < n₁ - 1)
                    (f := incEndLen π₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip_lt⟩)
                  rw [incEndLen_extendPerm_castSucc,
                    show incEndLen π₁ i_prev = k - 1 from congrArg Prod.fst hip_pair] at hle
                  omega
            · rw [snd_seidenbergPair, decEndLen_extendPerm_last, hv₃_val]
              refine le_antisymm ?_ ?_
              · have hsup : (Finset.univ.filter fun j : Fin (n₁ + 1) ↦ n₁ - 1 ≤ (π₂ j).val).sup
                    (decEndLen π₂) ≤ 1 := Finset.sup_le fun j hj ↦ by
                  have hjv : n₁ - 1 ≤ (π₂ j).val := (Finset.mem_filter.mp hj).2
                  refine Fin.lastCases ?_ (fun i ↦ ?_) j hjv
                  · intro _; simp [show decEndLen π₂ (Fin.last n₁) = 1 from congrArg Prod.snd h1]
                  · intro hi_ge
                    rw [decEndLen_extendPerm_castSucc]
                    simp only [π₂, extendPerm_castSucc, hv2, Fin.succAbove_last,
                      Fin.val_castSucc] at hi_ge
                    have hi_eq : i = i_max := π₁.injective (Fin.ext (by
                      have := (π₁ i).isLt; omega))
                    rw [hi_eq, show decEndLen π₁ i_max = 1 from congrArg Prod.snd himax_pair]
                omega
              · have hlast_ge : n₁ - 1 ≤ (π₂ (Fin.last n₁)).val := by simp [π₂, hv2]
                have hle := Finset.le_sup
                  (s := Finset.univ.filter fun j : Fin (n₁ + 1) ↦ n₁ - 1 ≤ (π₂ j).val)
                  (f := decEndLen π₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_ge⟩)
                have := one_le_decEndLen π₂ (Fin.last n₁); omega
          have hav₃ : ¬ HasForbiddenMonotone a 3 (extendPerm π₂ v₃) := by
            rw [hasForbiddenMonotone_extendPerm_iff ha0 hb0,
              show incEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = k from
                congrArg Prod.fst hv₃_pair,
              show decEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = 2 from
                congrArg Prod.snd hv₃_pair]
            simp only [hav₂, false_or, not_or]; omega
          have hlt3 : 2 * (m + 1) + 1 < T := lt_of_le_of_ne (by omega) fun heq ↦ by
            have hforb : HasForbiddenMonotone a 3 (playTrace σ τ T).2 :=
              hasForbiddenMonotone_gameEndTurn ha0 hb0 σ τ
            rw [← heq, hpt3] at hforb; exact hav₃ hforb
          refine ⟨hlt3, ?_⟩
          rw [dite_eq_right hm_end]
          apply Subtype.ext
          change seidenbergElimSet (playTrace σ τ (2 * (m + 1) + 1)).2 =
            rowLengthsFinset 2 ![m + 2, m + 1]
          rw [hpt3]; dsimp only
          rw [seidenbergElimSet_extendPerm,
            show incEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = k from
              congrArg Prod.fst hv₃_pair,
            show decEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = 2 from
              congrArg Prod.snd hv₃_pair,
            seidenbergElimSet_extendPerm, hb₁_set,
            show incEndLen π₂ (Fin.last n₁) = k + 1 from congrArg Prod.fst h1,
            show decEndLen π₂ (Fin.last n₁) = 1 from congrArg Prod.snd h1]
          ext ⟨c, r⟩
          simp only [b3Board, coe_ofRowLengths, Finset.mem_union, mem_rowLengthsFinset,
            Finset.mem_product, Finset.mem_Icc]
          constructor
          · rintro ((⟨idx, rfl, hc1, hcle⟩ | ⟨⟨hc1, _⟩, ⟨_, _⟩⟩) | ⟨⟨hc1, _⟩, ⟨_, _⟩⟩)
            · fin_cases idx <;> dsimp at hcle ⊢
              · exact ⟨0, rfl, hc1, by dsimp; omega⟩
              · exact ⟨1, rfl, hc1, by dsimp; omega⟩
            · exact ⟨0, by omega, hc1, by dsimp; omega⟩
            · rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
              · exact ⟨0, rfl, hc1, by dsimp; omega⟩
              · exact ⟨1, rfl, hc1, by dsimp; omega⟩
          · rintro ⟨idx, rfl, hc1, hcle⟩
            fin_cases idx <;> dsimp at hcle ⊢
            · exact .inl (.inr ⟨⟨hc1, by omega⟩, ⟨le_rfl, le_rfl⟩⟩)
            · exact .inr ⟨⟨hc1, by omega⟩, ⟨by omega, le_rfl⟩⟩
        · have hv2_ne : v₂ ≠ Fin.last n₁ := fun h ↦ by
            have := hv₂_last_iff.mpr h; rw [h2] at this; cases this
          have hlast_lt : (π₂ ⟨n₁, Nat.lt_succ_self n₁⟩).val < n₁ := by
            have hlast_eq : (π₂ ⟨n₁, Nat.lt_succ_self n₁⟩).val = v₂.val := by
              change (extendPerm π₁ v₂ (Fin.last n₁)).val = v₂.val; simp
            rw [hlast_eq]
            have := v₂.isLt; have : v₂.val ≠ n₁ := fun heq ↦ hv2_ne (Fin.ext heq); omega
          have hv₃_eq : v₃ = Fin.last (n₁ + 1) := by
            change permStrategyB3 a (n₁ + 1) π₂ = Fin.last (n₁ + 1)
            unfold permStrategyB3
            rw [dite_eq_right (by omega), ite_eq_right hn2_ne,
              ite_eq_left (by simpa using hlast_lt)]
          have hv₃_pair : seidenbergPair (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = (k + 1, 1) := by
            rw [hv₃_eq]
            apply Prod.ext
            · rw [fst_seidenbergPair, incEndLen_extendPerm_last, Fin.val_last]
              refine le_antisymm ?_ ?_
              · have hsup : (Finset.univ.filter fun j : Fin (n₁ + 1) ↦ (π₂ j).val < n₁ + 1).sup
                    (incEndLen π₂) ≤ k := Finset.sup_le fun j _ ↦ by
                  refine Fin.lastCases ?_ (fun i ↦ ?_) j
                  · simp [show incEndLen π₂ (Fin.last n₁) = k from congrArg Prod.fst h2]
                  · rw [incEndLen_extendPerm_castSucc]
                    have hmem := hall₁ i
                    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
                      Finset.mem_singleton, fst_seidenbergPair] at hmem
                    omega
                omega
              · have hle := Finset.le_sup
                  (s := Finset.univ.filter fun j : Fin (n₁ + 1) ↦ (π₂ j).val < n₁ + 1)
                  (f := incEndLen π₂)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.last n₁), (π₂ (Fin.last n₁)).isLt⟩)
                rw [show incEndLen π₂ (Fin.last n₁) = k from congrArg Prod.fst h2] at hle
                omega
            · exact (decEndLen_eq_one_iff_isLeftToRightMaxAt _ _).mpr
                ((isLeftToRightMaxAt_extendPerm_last π₂ (Fin.last (n₁ + 1))).mpr rfl)
          have hav₃ : ¬ HasForbiddenMonotone a 3 (extendPerm π₂ v₃) := by
            rw [hasForbiddenMonotone_extendPerm_iff ha0 hb0,
              show incEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = k + 1 from
                congrArg Prod.fst hv₃_pair,
              show decEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = 1 from
                congrArg Prod.snd hv₃_pair]
            simp only [hav₂, false_or, not_or]; omega
          have hlt3 : 2 * (m + 1) + 1 < T := lt_of_le_of_ne (by omega) fun heq ↦ by
            have hforb : HasForbiddenMonotone a 3 (playTrace σ τ T).2 :=
              hasForbiddenMonotone_gameEndTurn ha0 hb0 σ τ
            rw [← heq, hpt3] at hforb; exact hav₃ hforb
          refine ⟨hlt3, ?_⟩
          rw [dite_eq_right hm_end]
          apply Subtype.ext
          change seidenbergElimSet (playTrace σ τ (2 * (m + 1) + 1)).2 =
            rowLengthsFinset 2 ![m + 2, m + 1]
          rw [hpt3]; dsimp only
          rw [seidenbergElimSet_extendPerm,
            show incEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = k + 1 from
              congrArg Prod.fst hv₃_pair,
            show decEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = 1 from
              congrArg Prod.snd hv₃_pair,
            seidenbergElimSet_extendPerm, hb₁_set,
            show incEndLen π₂ (Fin.last n₁) = k from congrArg Prod.fst h2,
            show decEndLen π₂ (Fin.last n₁) = 2 from congrArg Prod.snd h2]
          ext ⟨c, r⟩
          simp only [b3Board, coe_ofRowLengths, Finset.mem_union, mem_rowLengthsFinset,
            Finset.mem_product, Finset.mem_Icc]
          constructor
          · rintro ((⟨idx, rfl, hc1, hcle⟩ | ⟨⟨hc1, _⟩, ⟨_, _⟩⟩) | ⟨⟨hc1, _⟩, ⟨_, _⟩⟩)
            · fin_cases idx <;> dsimp at hcle ⊢
              · exact ⟨0, rfl, hc1, by dsimp; omega⟩
              · exact ⟨1, rfl, hc1, by dsimp; omega⟩
            · rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
              · exact ⟨0, rfl, hc1, by dsimp; omega⟩
              · exact ⟨1, rfl, hc1, by dsimp; omega⟩
            · exact ⟨0, by omega, hc1, by dsimp; omega⟩
          · rintro ⟨idx, rfl, hc1, hcle⟩
            fin_cases idx <;> dsimp at hcle ⊢
            · exact .inr ⟨⟨hc1, by omega⟩, ⟨le_rfl, le_rfl⟩⟩
            · exact .inl (.inr ⟨⟨hc1, by omega⟩, ⟨by omega, le_rfl⟩⟩)
  by_contra hnotEven
  obtain ⟨m, hTm⟩ := Nat.not_even_iff_odd.mp hnotEven
  have hle_raw := gameEndTurn_le ha0 hb0 σ τ
  have hm_le : m ≤ a - 1 := by
    have : 2 * m + 1 ≤ (a - 1) * (3 - 1) + 1 := hTm ▸ hle_raw
    omega
  rcases lt_or_eq_of_le hm_le with hm_lt | rfl
  · obtain ⟨hlt1, _⟩ := hinv m (by omega) (by omega); omega
  · obtain ⟨hlt_end, hfull_end⟩ := hinv (a - 2) le_rfl (by omega)
    rw [dite_eq_left rfl] at hfull_end
    have hlt_even : 2 * (a - 2) + 2 < T := by omega
    have hav_even := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hlt_even
    let p_end : AvoidsPerm a 3 :=
      ⟨playTrace σ τ (2 * (a - 2) + 1), not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hlt_end⟩
    let p_even : AvoidsPerm a 3 := ⟨playTrace σ τ (2 * (a - 2) + 2), hav_even⟩
    have hp_adj : (miserePermDigraph a 3).Adj p_end p_even := by
      rw [miserePermDigraph_adj_iff]
      exact ⟨_, playTrace_succ_of_odd (σ := σ) (τ := τ) (t := 2 * (a - 2) + 1) ⟨a - 2, rfl⟩⟩
    have hadj_b := (perm_board_bisimulation ha0 hb0 p_end).1 p_even hp_adj
    rw [hfull_end] at hadj_b
    exact isSink_fullBoard a 3 _ hadj_b

end StrategyB3

end Papers.arxiv_2411_17875
