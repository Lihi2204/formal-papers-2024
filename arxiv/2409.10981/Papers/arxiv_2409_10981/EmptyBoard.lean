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

public import Papers.arxiv_2409_10981.Defs

/-!
# Empty Board $F_m$ Black Hole Zeckendorf Game, Constructive Strategies, and $F_2$ Classification

This module formalizes the two-phase Empty Board $F_m$ Black Hole Zeckendorf game, the Section 2
playability and terminal Zeckendorf decomposition theorem, explicit constructive strategy and
placement-forcing structures, and Section 3 ($F_1$ Empty Board impossibility and complete $F_2$
classifications) of Cashman, Miller, Shuffleton, and Son, *Black Hole Zeckendorf Games*
(`arXiv:2409.10981`):

1. **Empty Board $F_m$ Black Hole Zeckendorf game and Section 2 Theorem**:
   `EmptyBoardMove`, `emptyBoardDigraph`, `emptyBoardDigraph_wellFounded_flip`,
   `emptyBoardDigraph_isOutLocallyFinite`, `emptyBoardDigraph_exists_sink`, and
   `emptyBoardDigraph_terminal_eq_zeckendorfBoard`.
2. **Constructive strategy certificates and Tweedledum–Tweedledee placement forcing**:
   `Player2Strategy`, `Player1Strategy`, `CanForcePlacement`, `Player1ForcesBoard`,
   `Player2ForcesBoard`, soundness (`CanForcePlacement.wins`), and compatibility
   (`canForcePlacement_compatible`).
3. **Section 3 ($F_1$ and $F_2$ Black Hole and Empty Board games)**:
   `emptyBoardMove_one_false`, `f2Player2Strategy`, `f2Player1Strategy`, `f2_isPPosition_iff`,
   `f2_isNPosition_iff`, `f2_emptyBoard_player2Strategy`, `f2_emptyBoard_player1Strategy`,
   `f2_emptyBoard_player1Wins_iff`, and `f2_emptyBoard_player2Wins_iff`.

## Main declarations

* `Papers.arxiv_2409_10981.EmptyBoardMove`, `Papers.arxiv_2409_10981.emptyBoardDigraph`,
  `Papers.arxiv_2409_10981.emptyBoardDigraph_wellFounded_flip`,
  `Papers.arxiv_2409_10981.emptyBoardDigraph_terminal_eq_zeckendorfBoard`
* `Papers.arxiv_2409_10981.Player1WinsEmptyBoard`,
  `Papers.arxiv_2409_10981.Player2WinsEmptyBoard`,
  `Papers.arxiv_2409_10981.Player2Strategy`, `Papers.arxiv_2409_10981.Player1Strategy`
* `Papers.arxiv_2409_10981.CanForcePlacement`,
  `Papers.arxiv_2409_10981.Player1ForcesBoard`, `Papers.arxiv_2409_10981.Player2ForcesBoard`,
  `Papers.arxiv_2409_10981.canForcePlacement_compatible`
* `Papers.arxiv_2409_10981.f2_isPPosition_iff`, `Papers.arxiv_2409_10981.f2_isNPosition_iff`,
  `Papers.arxiv_2409_10981.f2_emptyBoard_player1Wins_iff`,
  `Papers.arxiv_2409_10981.f2_emptyBoard_player2Wins_iff`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Section 2 placement rules (lines 129–134) & unlabelled theorem (lines 146–153) —
    `EmptyBoardMove`, `emptyBoardDigraph`, `emptyBoardDigraph_wellFounded_flip`,
    `emptyBoardDigraph_exists_sink`, `emptyBoardDigraph_terminal_eq_zeckendorfBoard`
  * Section 3 prose & unlabelled theorem (lines 188–200) — `emptyBoardMove_one_false`,
    `f2Player2Strategy`, `f2Player1Strategy`, `f2_isPPosition_iff`, `f2_isNPosition_iff`,
    `f2_emptyBoard_player2Strategy`, `f2_emptyBoard_player1Strategy`,
    `f2_emptyBoard_player1Wins_iff`, `f2_emptyBoard_player2Wins_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

open Function Relation

/-! ### The Empty Board $F_m$ Black Hole Zeckendorf game and Section 2 main theorem -/

/-- Legal transitions of the two-phase Empty Board $F_m$ Black Hole Zeckendorf game on state space
`ℕ × (Fin (m - 1) → ℕ)`, tracking the unplaced piece reserve `r : ℕ` and board `s`. -/
inductive EmptyBoardMove (m : ℕ) :
    (ℕ × (Fin (m - 1) → ℕ)) → (ℕ × (Fin (m - 1) → ℕ)) → Prop
  /-- Place one piece in the outermost $F_1$ column (column `0`, removing `1` from the reserve). -/
  | placeFirst {r : ℕ} (s : Fin (m - 1) → ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) :
      EmptyBoardMove m (r, s) (r - 1, s + colPiece m 0)
  /-- Place one piece in the outermost $F_{m-1}$ column (column `m - 2`, removing `Nat.fib m`). -/
  | placeLast {r : ℕ} (s : Fin (m - 1) → ℕ) (hm : 2 ≤ m) (hr : Nat.fib m ≤ r) :
      EmptyBoardMove m (r, s) (r - Nat.fib m, s + colPiece m (m - 2))
  /-- Once all pieces are placed (`r = 0`), perform a Black Hole decomposition move. -/
  | decompose {s s' : Fin (m - 1) → ℕ} (h : BlackHoleMove m s s') :
      EmptyBoardMove m (0, s) (0, s')

/-- Explicit three-case characterization of `EmptyBoardMove m`. -/
theorem emptyBoardMove_iff {m : ℕ} {x y : ℕ × (Fin (m - 1) → ℕ)} :
    EmptyBoardMove m x y ↔
      (2 ≤ m ∧ 1 ≤ x.1 ∧ y = (x.1 - 1, x.2 + colPiece m 0)) ∨
      (2 ≤ m ∧ Nat.fib m ≤ x.1 ∧ y = (x.1 - Nat.fib m, x.2 + colPiece m (m - 2))) ∨
      (x.1 = 0 ∧ y.1 = 0 ∧ BlackHoleMove m x.2 y.2) := by
  rcases x with ⟨r, s⟩; rcases y with ⟨r', s'⟩
  constructor
  · intro h
    cases h with
    | placeFirst _ hm hr => exact .inl ⟨hm, hr, rfl⟩
    | placeLast _ hm hr => exact .inr (.inl ⟨hm, hr, rfl⟩)
    | decompose hd => exact .inr (.inr ⟨rfl, rfl, hd⟩)
  · rintro (⟨hm, hr, hy⟩ | ⟨hm, hr, hy⟩ | ⟨hr0, hr'0, hd⟩)
    · injection hy with hr_eq hs_eq; subst hr_eq hs_eq; exact .placeFirst s hm hr
    · injection hy with hr_eq hs_eq; subst hr_eq hs_eq; exact .placeLast s hm hr
    · simp only at hr0 hr'0 hd; subst hr0 hr'0; exact .decompose hd

/-- Impartial normal-play game digraph of the Empty Board $F_m$ Black Hole Zeckendorf game. -/
def emptyBoardDigraph (m : ℕ) : Digraph (ℕ × (Fin (m - 1) → ℕ)) where
  Adj := EmptyBoardMove m

/-- Adjacency in `emptyBoardDigraph m` is `EmptyBoardMove m`. -/
@[simp, grind =] theorem emptyBoardDigraph_adj (m : ℕ) (x y : ℕ × (Fin (m - 1) → ℕ)) :
    (emptyBoardDigraph m).Adj x y ↔ EmptyBoardMove m x y := .rfl

/-- Section 3 (line 190): No move exists in the Empty Board $F_1$ Black Hole Zeckendorf game
(`m = 1`). -/
@[simp] theorem emptyBoardMove_one_false (x y : ℕ × (Fin 0 → ℕ)) :
    ¬ EmptyBoardMove 1 x y := by
  rw [emptyBoardMove_iff]
  rintro (⟨hm, -⟩ | ⟨hm, -⟩ | ⟨-, -, hd⟩)
  · omega
  · omega
  · exact blackHoleMove_one_false _ _ hd

/-- At `r = 0`, moves in `emptyBoardDigraph m` correspond 1-to-1 with `BlackHoleMove m`. -/
@[simp] theorem emptyBoardMove_zero_iff {m : ℕ} {s : Fin (m - 1) → ℕ}
    {y : ℕ × (Fin (m - 1) → ℕ)} :
    EmptyBoardMove m (0, s) y ↔ y.1 = 0 ∧ BlackHoleMove m s y.2 := by
  rw [emptyBoardMove_iff]
  constructor
  · rintro (⟨_, hr, -⟩ | ⟨hm, hr, -⟩ | ⟨-, hy1, hd⟩)
    · omega
    · have : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega); omega
    · exact ⟨hy1, hd⟩
  · exact fun ⟨hy1, hd⟩ ↦ .inr (.inr ⟨rfl, hy1, hd⟩)

private lemma acc_emptyBoard_zero (m : ℕ) (s : Fin (m - 1) → ℕ) :
    Acc (flip (emptyBoardDigraph m).Adj) (0, s) := by
  induction s using (blackHoleDigraph_wellFounded_flip m).induction with
  | h s ih =>
    refine Acc.intro (0, s) fun y hy ↦ ?_
    obtain ⟨hy1, hy2⟩ := emptyBoardMove_zero_iff.mp hy
    rcases y with ⟨r', s'⟩
    simp only at hy1 hy2
    subst hy1
    exact ih s' hy2

/-- **Playability (well-foundedness) of the Empty Board $F_m$ Black Hole Zeckendorf game.** -/
theorem emptyBoardDigraph_wellFounded_flip (m : ℕ) :
    WellFounded (flip (emptyBoardDigraph m).Adj) := by
  refine ⟨fun ⟨r, s⟩ ↦ ?_⟩
  induction r using Nat.strongRecOn generalizing s with
  | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · exact acc_emptyBoard_zero m s
    · refine Acc.intro (r, s) fun y hy ↦ ?_
      cases hy with
      | placeFirst _ _ _ => exact ih (r - 1) (by omega) _
      | placeLast _ hm hr =>
        have hf : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
        exact ih (r - Nat.fib m) (by omega) _
      | decompose _ => exact (hr0 rfl).elim

/-- `emptyBoardDigraph m` is out-locally finite for every `m : ℕ`. -/
theorem emptyBoardDigraph_isOutLocallyFinite (m : ℕ) :
    (emptyBoardDigraph m).IsOutLocallyFinite := by
  rintro ⟨r, s⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · refine (((blackHoleDigraph_isOutLocallyFinite m s).image fun s' ↦ (0, s')).subset
      fun y hy ↦ ?_)
    obtain ⟨hy1, hy2⟩ := emptyBoardMove_zero_iff.mp hy
    exact ⟨y.2, hy2, Prod.ext hy1.symm rfl⟩
  · refine ({(r - 1, s + colPiece m 0), (r - Nat.fib m, s + colPiece m (m - 2))} :
        Set (ℕ × (Fin (m - 1) → ℕ))).toFinite.subset fun y hy ↦ ?_
    cases hy with
    | placeFirst _ _ _ => exact .inl rfl
    | placeLast _ _ _ => exact .inr rfl
    | decompose _ => exact (hr0 rfl).elim

/-- For `2 ≤ m`, a state `(r, s)` in `emptyBoardDigraph m` is a sink if and only if `r = 0` and `s`
is a sink of `blackHoleDigraph m`. -/
theorem emptyBoardDigraph_isSink_iff {m : ℕ} (hm : 2 ≤ m) {r : ℕ} {s : Fin (m - 1) → ℕ} :
    (emptyBoardDigraph m).IsSink (r, s) ↔ r = 0 ∧ (blackHoleDigraph m).IsSink s := by
  simp only [Digraph.isSink_iff, emptyBoardDigraph_adj]
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨fun h ↦ ⟨rfl, fun s' hs' ↦ h (0, s') (.decompose hs')⟩, fun ⟨_, h⟩ y hy ↦ ?_⟩
    exact h y.2 (emptyBoardMove_zero_iff.mp hy).2
  · simp only [hr0, false_and, iff_false, not_forall, not_not]
    exact ⟨(r - 1, s + colPiece m 0), .placeFirst s hm (by omega)⟩

/-- From every state in `emptyBoardDigraph m`, at least one sink is reachable. -/
theorem emptyBoardDigraph_exists_sink (m : ℕ) (x : ℕ × (Fin (m - 1) → ℕ)) :
    ∃ y, ReflTransGen (emptyBoardDigraph m).Adj x y ∧ (emptyBoardDigraph m).IsSink y := by
  induction x using (emptyBoardDigraph_wellFounded_flip m).induction with
  | h x ih =>
    by_cases hs : (emptyBoardDigraph m).IsSink x
    · exact ⟨x, .refl, hs⟩
    · simp only [Digraph.isSink_iff, not_forall, not_not] at hs
      obtain ⟨x', hx'⟩ := hs
      obtain ⟨y, hy, hsink⟩ := ih x' hx'
      exact ⟨y, .head hx' hy, hsink⟩

private lemma emptyBoard_total_mod_eq_of_adj {m : ℕ} {x y : ℕ × (Fin (m - 1) → ℕ)}
    (h : (emptyBoardDigraph m).Adj x y) :
    (y.1 + boardWeight m y.2) % Nat.fib (m + 1) =
      (x.1 + boardWeight m x.2) % Nat.fib (m + 1) := by
  cases h with
  | placeFirst s hm hr =>
    have hw : boardWeight m (s + colPiece m 0) = boardWeight m s + 1 := by
      rw [boardWeight_add, boardWeight_colPiece_of_lt (by omega)]; rfl
    simp only [hw]
    exact congr_arg (· % Nat.fib (m + 1)) (by omega)
  | placeLast s hm hr =>
    have hw : boardWeight m (s + colPiece m (m - 2)) = boardWeight m s + Nat.fib m := by
      rw [boardWeight_add, boardWeight_colPiece_of_lt (by omega), show m - 2 + 2 = m by omega]
    simp only [hw]
    exact congr_arg (· % Nat.fib (m + 1)) (by omega)
  | decompose hd =>
    simpa using boardWeight_mod_eq_of_adj hd

/-- **Section 2 Theorem (lines 146–153).** For `2 ≤ m` and any `n : ℕ`, every terminal state
`(r, s)` reachable from the initial empty board `(n, 0)` in the Empty Board $F_m$ Black Hole
Zeckendorf game has `r = 0` and represents the canonical Zeckendorf decomposition of
`n % Nat.fib (m + 1)`. -/
theorem emptyBoardDigraph_terminal_eq_zeckendorfBoard {m : ℕ} (hm : 2 ≤ m) {n r : ℕ}
    {s : Fin (m - 1) → ℕ}
    (hreach : ReflTransGen (emptyBoardDigraph m).Adj (n, 0) (r, s))
    (hsink : (emptyBoardDigraph m).IsSink (r, s)) :
    r = 0 ∧ toFinsupp m s = Digraph.zeckendorfBoard (n % Nat.fib (m + 1)) := by
  obtain ⟨rfl, hs⟩ := (emptyBoardDigraph_isSink_iff hm).mp hsink
  have hmod : ∀ z, ReflTransGen (emptyBoardDigraph m).Adj (n, 0) z →
      (z.1 + boardWeight m z.2) % Nat.fib (m + 1) = n % Nat.fib (m + 1) := by
    intro z hz
    induction hz with
    | refl => simp
    | tail _ hadj ih => exact (emptyBoard_total_mod_eq_of_adj hadj).trans ih
  have hm1 : 1 ≤ m := by omega
  have hlt := boardWeight_lt_fib_of_isSink hm1 hs
  have hw : boardWeight m s = n % Nat.fib (m + 1) := by
    rw [← Nat.mod_eq_of_lt hlt]
    simpa using hmod (0, s) hreach
  refine ⟨rfl, ?_⟩
  rw [Digraph.zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard.mp
      (blackHoleDigraph_isSink_iff.mp hs), zeckendorfWeight_toFinsupp, hw]

/-- At `r = 0`, `(0, s)` is a P-position in `emptyBoardDigraph m` if and only if `s` is a
P-position in `blackHoleDigraph m`. -/
@[simp] theorem emptyBoardDigraph_zero_isPPosition_iff (m : ℕ) (s : Fin (m - 1) → ℕ) :
    (emptyBoardDigraph m).IsPPosition (emptyBoardDigraph_wellFounded_flip m) (0, s) ↔
      (blackHoleDigraph m).IsPPosition (blackHoleDigraph_wellFounded_flip m) s := by
  induction s using (blackHoleDigraph_wellFounded_flip m).induction with
  | h s ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro h s' hs'
      exact (ih s' hs').not.mp (h (0, s') (.decompose hs'))
    · intro h y hy
      obtain ⟨hy1, hy2⟩ := emptyBoardMove_zero_iff.mp hy
      rcases y with ⟨r', s'⟩
      simp only at hy1 hy2; subst hy1
      exact (ih s' hy2).not.mpr (h s' hy2)

/-- At `r = 0`, `(0, s)` is an N-position in `emptyBoardDigraph m` if and only if `s` is an
N-position in `blackHoleDigraph m`. -/
@[simp] theorem emptyBoardDigraph_zero_isNPosition_iff (m : ℕ) (s : Fin (m - 1) → ℕ) :
    (emptyBoardDigraph m).IsNPosition (emptyBoardDigraph_wellFounded_flip m) (0, s) ↔
      (blackHoleDigraph m).IsNPosition (blackHoleDigraph_wellFounded_flip m) s := by
  rw [Digraph.isNPosition_iff_not_isPPosition, Digraph.isNPosition_iff_not_isPPosition,
    emptyBoardDigraph_zero_isPPosition_iff]

/-- Player 1 wins the Empty Board $F_m$ Black Hole Zeckendorf game with `n` pieces when `(n, 0)` is
an N-position under normal play. -/
def Player1WinsEmptyBoard (m n : ℕ) : Prop :=
  (emptyBoardDigraph m).IsNPosition (emptyBoardDigraph_wellFounded_flip m) (n, 0)

/-- Definitional unfolding of `Player1WinsEmptyBoard`. -/
theorem player1WinsEmptyBoard_def (m n : ℕ) :
    Player1WinsEmptyBoard m n ↔
      (emptyBoardDigraph m).IsNPosition (emptyBoardDigraph_wellFounded_flip m) (n, 0) := .rfl

/-- Player 2 wins the Empty Board $F_m$ Black Hole Zeckendorf game with `n` pieces when `(n, 0)` is
a P-position under normal play. -/
def Player2WinsEmptyBoard (m n : ℕ) : Prop :=
  (emptyBoardDigraph m).IsPPosition (emptyBoardDigraph_wellFounded_flip m) (n, 0)

/-- Definitional unfolding of `Player2WinsEmptyBoard`. -/
theorem player2WinsEmptyBoard_def (m n : ℕ) :
    Player2WinsEmptyBoard m n ↔
      (emptyBoardDigraph m).IsPPosition (emptyBoardDigraph_wellFounded_flip m) (n, 0) := .rfl

/-- Player 1 wins the Empty Board $F_m$ Black Hole Zeckendorf game if and only if Player 2 does
not. -/
theorem player1WinsEmptyBoard_iff_not_player2Wins (m n : ℕ) :
    Player1WinsEmptyBoard m n ↔ ¬ Player2WinsEmptyBoard m n :=
  Digraph.isNPosition_iff_not_isPPosition

/-! ### Constructive winning strategies and placement-phase forcing -/

/-- Explicit constructive second-player (previous-player) winning strategy on an impartial game
digraph `G` from starting vertex `s₀`, carrying a computable response map `reply : V → V` and an
invariant `invariant : V → Prop` closed under arbitrary opponent moves followed by `reply`. -/
structure Player2Strategy {V : Type*} (G : Digraph V) (s₀ : V) where
  /-- Positions maintained on the second player's winning invariant. -/
  invariant : V → Prop
  /-- The starting vertex lies in `invariant`. -/
  init : invariant s₀
  /-- Explicit computable reply map answering any opponent move. -/
  reply : V → V
  /-- Every legal opponent move from an `invariant` vertex is answered by a legal `reply` move back
  into `invariant`. -/
  step : ∀ {u v : V}, invariant u → G.Adj u v → G.Adj v (reply v) ∧ invariant (reply v)

/-- Every `Player2Strategy` certifies that `s₀` is a P-position. -/
theorem Player2Strategy.isPPosition {V : Type*} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {s₀ : V} (S : Player2Strategy G s₀) : G.IsPPosition hwf s₀ := by
  have hinv : ∀ u, S.invariant u → G.IsPPosition hwf u := by
    intro u
    induction u using hwf.transGen.induction with
    | h u ih =>
      intro hu
      rw [Digraph.isPPosition_iff]
      intro v huv
      obtain ⟨hvr, hinv_r⟩ := S.step hu huv
      have htrans : TransGen (flip G.Adj) (S.reply v) u :=
        TransGen.tail (TransGen.single hvr) huv
      have hP : G.IsPPosition hwf (S.reply v) := ih (S.reply v) htrans hinv_r
      exact fun hvP ↦ Digraph.isPPosition_iff.mp hvP (S.reply v) hvr hP
  exact hinv s₀ S.init

/-- Explicit constructive first-player (next-player) winning strategy on an impartial game digraph
`G` from starting vertex `s₀`, specifying a legal opening move `s₀ → opening` together with a
constructive `Player2Strategy` from `opening`. -/
structure Player1Strategy {V : Type*} (G : Digraph V) (s₀ : V) where
  /-- Explicit opening move chosen by the first player. -/
  opening : V
  /-- Legality of `s₀ → opening`. -/
  adj_opening : G.Adj s₀ opening
  /-- Second-player response strategy from `opening` onward. -/
  continuation : Player2Strategy G opening

/-- Every `Player1Strategy` certifies that `s₀` is an N-position. -/
theorem Player1Strategy.isNPosition {V : Type*} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {s₀ : V} (S : Player1Strategy G s₀) : G.IsNPosition hwf s₀ :=
  Digraph.isNPosition_iff.mpr ⟨S.opening, S.adj_opening, S.continuation.isPPosition hwf⟩

/-- Controllable placement-phase reachability in `emptyBoardDigraph m`: starting from reserve `r`
and board `s` with `myTurn = true` if the forcing player moves next (and `myTurn = false` if the
opponent moves next), the forcing player can ensure that when `r` reaches `0`,
`target iPlacedLast s_final` holds, where `iPlacedLast = true` iff the forcing player placed the
final piece (so the opponent moves first in the decomposition phase). -/
inductive CanForcePlacement (m : ℕ) (target : Bool → (Fin (m - 1) → ℕ) → Prop) :
    Bool → ℕ → (Fin (m - 1) → ℕ) → Prop
  /-- Placement ends (`r = 0`): `iPlacedLast = !myTurn`. -/
  | done {myTurn : Bool} {s : Fin (m - 1) → ℕ} (h : target (!myTurn) s) :
      CanForcePlacement m target myTurn 0 s
  /-- On the forcing player's turn (`0 < r`), choose one legal placement move. -/
  | stepSelf {r r' : ℕ} {s s' : Fin (m - 1) → ℕ} (hr : 0 < r)
      (hmv : EmptyBoardMove m (r, s) (r', s'))
      (hnext : CanForcePlacement m target false r' s') :
      CanForcePlacement m target true r s
  /-- On the opponent's turn (`0 < r`, `2 ≤ m`), handle all legal placement moves. -/
  | stepOpp {r : ℕ} {s : Fin (m - 1) → ℕ} (hm : 2 ≤ m) (hr : 0 < r)
      (hall : ∀ {r' : ℕ} {s' : Fin (m - 1) → ℕ},
        EmptyBoardMove m (r, s) (r', s') → CanForcePlacement m target true r' s') :
      CanForcePlacement m target false r s

/-- Player 1 can force the placement phase of the Empty Board $F_m$ Black Hole Zeckendorf game
with `n` pieces to end in `target p1PlacedLast s_final`. -/
def Player1ForcesBoard (m n : ℕ) (target : Bool → (Fin (m - 1) → ℕ) → Prop) : Prop :=
  CanForcePlacement m target true n 0

/-- Definitional unfolding of `Player1ForcesBoard`. -/
theorem player1ForcesBoard_def (m n : ℕ) (target : Bool → (Fin (m - 1) → ℕ) → Prop) :
    Player1ForcesBoard m n target ↔ CanForcePlacement m target true n 0 := .rfl

/-- Player 2 can force the placement phase of the Empty Board $F_m$ Black Hole Zeckendorf game
with `n` pieces to end in `target p2PlacedLast s_final`. -/
def Player2ForcesBoard (m n : ℕ) (target : Bool → (Fin (m - 1) → ℕ) → Prop) : Prop :=
  CanForcePlacement m target false n 0

/-- Definitional unfolding of `Player2ForcesBoard`. -/
theorem player2ForcesBoard_def (m n : ℕ) (target : Bool → (Fin (m - 1) → ℕ) → Prop) :
    Player2ForcesBoard m n target ↔ CanForcePlacement m target false n 0 := .rfl

/-- Monotonicity of `CanForcePlacement` in the target predicate. -/
theorem CanForcePlacement.mono {m : ℕ} {P Q : Bool → (Fin (m - 1) → ℕ) → Prop}
    (hPQ : ∀ b s, P b s → Q b s) {myTurn : Bool} {r : ℕ} {s : Fin (m - 1) → ℕ}
    (h : CanForcePlacement m P myTurn r s) : CanForcePlacement m Q myTurn r s := by
  induction h with
  | done ht => exact .done (hPQ _ _ ht)
  | stepSelf hr hmv _ ih => exact .stepSelf hr hmv ih
  | stepOpp hm hr _ ih => exact .stepOpp hm hr fun hmv ↦ ih hmv

/-- Soundness of `CanForcePlacement`: if every forced terminal board `s_final` is a P-position when
the forcing player placed last (`iPlacedLast = true`) and an N-position when the opponent placed
last (`iPlacedLast = false`), then `(r, s)` is an N-position of `emptyBoardDigraph m` when
`myTurn = true` and a P-position when `myTurn = false`. -/
theorem CanForcePlacement.wins {m : ℕ} {target : Bool → (Fin (m - 1) → ℕ) → Prop}
    (hwin : ∀ b s, target b s →
      (b = true → (blackHoleDigraph m).IsPPosition (blackHoleDigraph_wellFounded_flip m) s) ∧
      (b = false → (blackHoleDigraph m).IsNPosition (blackHoleDigraph_wellFounded_flip m) s))
    {myTurn : Bool} {r : ℕ} {s : Fin (m - 1) → ℕ}
    (hf : CanForcePlacement m target myTurn r s) :
    if myTurn then
      (emptyBoardDigraph m).IsNPosition (emptyBoardDigraph_wellFounded_flip m) (r, s)
    else
      (emptyBoardDigraph m).IsPPosition (emptyBoardDigraph_wellFounded_flip m) (r, s) := by
  induction hf with
  | @done turn s ht =>
    cases turn
    · simp only [Bool.not_false] at ht
      simpa using (emptyBoardDigraph_zero_isPPosition_iff m s).mpr ((hwin true s ht).1 rfl)
    · simp only [Bool.not_true] at ht
      simpa using (emptyBoardDigraph_zero_isNPosition_iff m s).mpr ((hwin false s ht).2 rfl)
  | @stepSelf r r' s s' _ hmv _ ih =>
    simp only [↓reduceIte] at ih ⊢
    exact Digraph.isNPosition_iff.mpr ⟨(r', s'), hmv, ih⟩
  | @stepOpp r s _ hr _ ih =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Digraph.isPPosition_iff]
    rintro ⟨r', s'⟩ hmv
    have ih' : (emptyBoardDigraph m).IsNPosition (emptyBoardDigraph_wellFounded_flip m) (r', s') :=
      by simpa using ih hmv
    exact Digraph.isNPosition_iff_not_isPPosition.mp ih'

/-- If Player 1 forces `target` and every outcome in `target` wins for Player 1 in the
decomposition phase, then `Player1WinsEmptyBoard m n`. -/
theorem Player1ForcesBoard.player1Wins {m n : ℕ} {target : Bool → (Fin (m - 1) → ℕ) → Prop}
    (hf : Player1ForcesBoard m n target)
    (hwin : ∀ b s, target b s →
      (b = true → (blackHoleDigraph m).IsPPosition (blackHoleDigraph_wellFounded_flip m) s) ∧
      (b = false → (blackHoleDigraph m).IsNPosition (blackHoleDigraph_wellFounded_flip m) s)) :
    Player1WinsEmptyBoard m n :=
  CanForcePlacement.wins hwin hf

/-- If Player 2 forces `target` and every outcome in `target` wins for Player 2 in the
decomposition phase, then `Player2WinsEmptyBoard m n`. -/
theorem Player2ForcesBoard.player2Wins {m n : ℕ} {target : Bool → (Fin (m - 1) → ℕ) → Prop}
    (hf : Player2ForcesBoard m n target)
    (hwin : ∀ b s, target b s →
      (b = true → (blackHoleDigraph m).IsPPosition (blackHoleDigraph_wellFounded_flip m) s) ∧
      (b = false → (blackHoleDigraph m).IsNPosition (blackHoleDigraph_wellFounded_flip m) s)) :
    Player2WinsEmptyBoard m n :=
  CanForcePlacement.wins hwin hf

/-- Consistency of simultaneous placement-forcing strategies: if Player 1 forces `P₁` and Player 2
forces `P₂`, then some terminal placement outcome `(b, s)` satisfies `P₁ b s ∧ P₂ (!b) s`. -/
theorem canForcePlacement_compatible {m : ℕ} {P₁ P₂ : Bool → (Fin (m - 1) → ℕ) → Prop} :
    ∀ {turn : Bool} {r : ℕ} {s : Fin (m - 1) → ℕ},
      CanForcePlacement m P₁ turn r s → CanForcePlacement m P₂ (!turn) r s →
      ∃ b s_end, P₁ b s_end ∧ P₂ (!b) s_end := by
  intro turn r
  induction r using Nat.strongRecOn generalizing turn with
  | ind r ih =>
    intro s h1 h2
    cases turn
    · simp only [Bool.not_false] at h2
      cases h1 with
      | done ht1 =>
        cases h2 with
        | done ht2 => exact ⟨true, s, ht1, ht2⟩
        | stepSelf hr _ _ => omega
      | stepOpp _ hr hall1 =>
        cases h2 with
        | done _ => omega
        | @stepSelf _ r' _ s' _ hmv2 hnext2 =>
          have hlt : r' < r := by
            cases hmv2 with
            | placeFirst _ _ _ => omega
            | placeLast _ hm _ => have := Nat.fib_pos.mpr (by omega : 0 < m); omega
            | decompose _ => omega
          exact ih r' hlt (hall1 hmv2) hnext2
    · simp only [Bool.not_true] at h2
      cases h1 with
      | done ht1 =>
        cases h2 with
        | done ht2 => exact ⟨false, s, ht1, ht2⟩
        | stepOpp _ hr _ => omega
      | @stepSelf r r' s s' hr hmv hnext1 =>
        cases h2 with
        | done _ => omega
        | stepOpp _ _ hall2 =>
          have hlt : r' < r := by
            cases hmv with
            | placeFirst _ _ _ => omega
            | placeLast _ hm _ => have := Nat.fib_pos.mpr (by omega : 0 < m); omega
            | decompose _ => omega
          exact ih r' hlt hnext1 (hall2 hmv)

/-! ### Section 3: The $F_2$ Black Hole and Empty Board $F_2$ Black Hole Zeckendorf games -/

/-- Constructive second-player strategy for `(a)` in the $F_2$ Black Hole game when
`a % 4 = 0 ∨ a % 4 = 1`: reply to any merge `(a) → (a - 2)` with `(a - 2) → (a - 4)`. -/
def f2Player2Strategy {a : ℕ} (ha : a % 4 = 0 ∨ a % 4 = 1) :
    Player2Strategy (blackHoleDigraph 2) ![a] where
  invariant s := s 0 % 4 = 0 ∨ s 0 % 4 = 1
  init := by simpa using ha
  reply v := ![v 0 - 2]
  step {u v} hu huv := by
    have heq : u = ![u 0] := by ext i; fin_cases i; rfl
    rw [heq, blackHoleDigraph_adj, blackHoleMove_two_iff] at huv
    obtain ⟨hge2, rfl⟩ := huv
    have hu4 : 4 ≤ u 0 := by omega
    have hv : (![u 0 - 2] : Fin 1 → ℕ) 0 = u 0 - 2 := rfl
    refine ⟨?_, ?_⟩
    · rw [blackHoleDigraph_adj, hv]
      exact blackHoleMove_two_iff.mpr ⟨by omega, by simp⟩
    · simp only [Matrix.cons_val_zero, hv]
      omega

/-- Constructive first-player strategy for `(a)` in the $F_2$ Black Hole game when
`a % 4 = 2 ∨ a % 4 = 3`: merge `(a) → (a - 2)` into `f2Player2Strategy`. -/
def f2Player1Strategy {a : ℕ} (ha : a % 4 = 2 ∨ a % 4 = 3) :
    Player1Strategy (blackHoleDigraph 2) ![a] where
  opening := ![a - 2]
  adj_opening := blackHoleMove_two_iff.mpr ⟨by omega, rfl⟩
  continuation := f2Player2Strategy (by omega)

/-- **Section 3 Theorem (part 1, line 192).** A setup `![a]` in the $F_2$ Black Hole Zeckendorf
game is a P-position if and only if `a % 4 = 0 ∨ a % 4 = 1`. -/
theorem f2_isPPosition_iff (a : ℕ) :
    (blackHoleDigraph 2).IsPPosition (blackHoleDigraph_wellFounded_flip 2) ![a] ↔
      a % 4 = 0 ∨ a % 4 = 1 := by
  refine ⟨fun hP ↦ ?_, fun ha ↦ (f2Player2Strategy ha).isPPosition _⟩
  by_contra hnot
  have ha23 : a % 4 = 2 ∨ a % 4 = 3 := by omega
  exact Digraph.isNPosition_iff_not_isPPosition.mp
    ((f2Player1Strategy ha23).isNPosition _) hP

/-- **Section 3 Theorem (part 2, line 193).** A setup `![a]` in the $F_2$ Black Hole Zeckendorf
game is an N-position if and only if `a % 4 = 2 ∨ a % 4 = 3`. -/
theorem f2_isNPosition_iff (a : ℕ) :
    (blackHoleDigraph 2).IsNPosition (blackHoleDigraph_wellFounded_flip 2) ![a] ↔
      a % 4 = 2 ∨ a % 4 = 3 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, f2_isPPosition_iff]
  omega

/-- Explicit transition characterization for `EmptyBoardMove 2`. -/
theorem emptyBoardMove_two_iff {r : ℕ} {s : Fin 1 → ℕ} {y : ℕ × (Fin 1 → ℕ)} :
    EmptyBoardMove 2 (r, s) y ↔
      (1 ≤ r ∧ y = (r - 1, ![s 0 + 1])) ∨
      (r = 0 ∧ 2 ≤ s 0 ∧ y = (0, ![s 0 - 2])) := by
  rw [emptyBoardMove_iff]
  constructor
  · rintro (⟨_, hr, rfl⟩ | ⟨_, hr, rfl⟩ | ⟨rfl, hy1, hd⟩)
    · refine .inl ⟨hr, Prod.ext rfl (funext fun i ↦ ?_)⟩
      fin_cases i; simp
    · have hf2 : Nat.fib 2 = 1 := rfl
      refine .inl ⟨by omega, Prod.ext (by simp [hf2]) (funext fun i ↦ ?_)⟩
      fin_cases i; simp
    · have hs : s = ![s 0] := by ext i; fin_cases i; rfl
      rw [hs, blackHoleMove_two_iff] at hd
      exact .inr ⟨rfl, hd.1, Prod.ext hy1 hd.2⟩
  · rintro (⟨hr, rfl⟩ | ⟨rfl, hs2, rfl⟩)
    · refine .inl ⟨by decide, hr, Prod.ext rfl (funext fun i ↦ ?_)⟩
      fin_cases i; simp
    · have hs : s = ![s 0] := by ext i; fin_cases i; rfl
      exact .inr (.inr ⟨rfl, rfl, hs ▸ blackHoleMove_two_iff.mpr ⟨hs2, rfl⟩⟩)

/-- Explicit constructive second-player strategy for the Empty Board $F_2$ Black Hole Zeckendorf
game when `n % 4 = 0 ∨ n % 4 = 3`. -/
def f2_emptyBoard_player2Strategy_aux {x₀ : ℕ × (Fin 1 → ℕ)}
    (hx₀ : (x₀.1 % 2 = 0 ∧ ((x₀.1 + x₀.2 0) % 4 = 0 ∨ (x₀.1 + x₀.2 0) % 4 = 1)) ∨
           (x₀.1 % 2 = 1 ∧ ((x₀.1 + x₀.2 0) % 4 = 2 ∨ (x₀.1 + x₀.2 0) % 4 = 3))) :
    Player2Strategy (emptyBoardDigraph 2) x₀ where
  invariant x :=
    (x.1 % 2 = 0 ∧ ((x.1 + x.2 0) % 4 = 0 ∨ (x.1 + x.2 0) % 4 = 1)) ∨
    (x.1 % 2 = 1 ∧ ((x.1 + x.2 0) % 4 = 2 ∨ (x.1 + x.2 0) % 4 = 3))
  init := hx₀
  reply v := if 1 ≤ v.1 then (v.1 - 1, ![v.2 0 + 1]) else (0, ![v.2 0 - 2])
  step {u v} hu huv := by
    rcases u with ⟨ru, su⟩
    rw [emptyBoardDigraph_adj, emptyBoardMove_two_iff] at huv
    rcases huv with ⟨hr, rfl⟩ | ⟨rfl, hs2, rfl⟩
    · by_cases hr2 : 2 ≤ ru
      · have hge1 : 1 ≤ ru - 1 := by omega
        simp only [hge1, ↓reduceIte, Matrix.cons_val_zero] at hu ⊢
        exact ⟨emptyBoardMove_two_iff.mpr (.inl ⟨hge1, rfl⟩), by omega⟩
      · have hru1 : ru = 1 := by omega
        subst hru1
        simp only [Nat.sub_self, Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte,
          Matrix.cons_val_zero] at hu ⊢
        exact ⟨emptyBoardMove_two_iff.mpr (.inr ⟨rfl, by simp; omega, by simp⟩), by simp; omega⟩
    · simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte, Matrix.cons_val_zero] at hu ⊢
      exact ⟨emptyBoardMove_two_iff.mpr (.inr ⟨rfl, by simp; omega, by simp⟩), by simp; omega⟩

/-- Explicit constructive second-player strategy for the Empty Board $F_2$ Black Hole Zeckendorf
game when `n % 4 = 0 ∨ n % 4 = 3`. -/
def f2_emptyBoard_player2Strategy {n : ℕ} (hn : n % 4 = 0 ∨ n % 4 = 3) :
    Player2Strategy (emptyBoardDigraph 2) (n, 0) :=
  f2_emptyBoard_player2Strategy_aux (by simp only [Pi.zero_apply]; omega)

/-- Explicit constructive first-player strategy for the Empty Board $F_2$ Black Hole Zeckendorf
game when `n % 4 = 1 ∨ n % 4 = 2`. -/
def f2_emptyBoard_player1Strategy {n : ℕ} (hn : n % 4 = 1 ∨ n % 4 = 2) :
    Player1Strategy (emptyBoardDigraph 2) (n, 0) where
  opening := (n - 1, ![1])
  adj_opening := emptyBoardMove_two_iff.mpr (.inl ⟨by omega, rfl⟩)
  continuation := f2_emptyBoard_player2Strategy_aux (by simp only [Matrix.cons_val_zero]; omega)

/-- **Section 3 Theorem (part 3, line 193).** In the Empty Board $F_2$ Black Hole Zeckendorf game
with `n` pieces, Player 1 wins if and only if `n % 4 = 1 ∨ n % 4 = 2`. -/
theorem f2_emptyBoard_player1Wins_iff (n : ℕ) :
    Player1WinsEmptyBoard 2 n ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  refine ⟨fun h1 ↦ ?_, fun hn ↦ (f2_emptyBoard_player1Strategy hn).isNPosition _⟩
  by_contra hnot
  have h03 : n % 4 = 0 ∨ n % 4 = 3 := by omega
  exact (player1WinsEmptyBoard_iff_not_player2Wins 2 n).mp h1
    ((f2_emptyBoard_player2Strategy h03).isPPosition _)

/-- **Section 3 Theorem (part 4, line 193).** In the Empty Board $F_2$ Black Hole Zeckendorf game
with `n` pieces, Player 2 wins if and only if `n % 4 = 0 ∨ n % 4 = 3`. -/
theorem f2_emptyBoard_player2Wins_iff (n : ℕ) :
    Player2WinsEmptyBoard 2 n ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  rw [← not_iff_not, ← player1WinsEmptyBoard_iff_not_player2Wins, f2_emptyBoard_player1Wins_iff]
  omega

end Papers.arxiv_2409_10981
