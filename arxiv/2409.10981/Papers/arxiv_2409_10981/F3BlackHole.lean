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

/-!
# Section 4: The $F_3$ Black Hole and Empty Board $F_3$ Black Hole Zeckendorf Games

This module formalizes Section 4 of Cashman, Miller, Shuffleton, and Son, *Black Hole Zeckendorf
Games* (`arXiv:2409.10981`), giving the complete classification of P- and N-positions of the $F_3$
Black Hole Zeckendorf game, the Tweedledum–Tweedledee placement-forcing analysis of the Empty
Board $F_3$ Black Hole Zeckendorf game, and explicit constructive winning strategies for both
games under standard Lean axioms:

1. **Single-column setups (Section 4.1)**:
   P-position characterization when one column is empty and the other is `≡ 0, 1 (mod 3)`
   (Theorem 4.1), N-position characterization when `≡ 2 (mod 3)` (Theorem 4.2), and the companion
   P-position families `(3α, 1)` and `(1, 3β)` (Corollary 4.3).
2. **General setups and constructive strategies (Section 4.2)**:
   P-positions for `(a, b)` with `a ≡ b ≡ 0 (mod 3)` (Theorem 4.4) and
   `(a, b) ≡ (1, 0), (0, 1) (mod 3)` (Theorem 4.5), N-positions for all six remaining residue
   pairs (Theorem 4.6), the complete biconditional characterization `a % 3 + b % 3 ≤ 1`, and
   explicit computable winning strategies `f3Player2Strategy` and `f3Player1Strategy`.
3. **Empty Board $F_3$ Black Hole Zeckendorf game (Section 4.3)**:
   explicit transition characterization `emptyBoardMove_three_iff`, the Tweedledum–Tweedledee
   opposite-play reduction `f3_tweedle_step`, all seven forced-setup cases modulo 9 (Theorem 4.7,
   with part 2 proved uniformly for all `n : ℕ` including `n = 0`), non-singleton necessity for
   `n % 9 = 5`, the complete modulo-9 winner classification (Theorem 4.8), and explicit computable
   two-phase winning strategies `f3_emptyBoard_player1Strategy` and
   `f3_emptyBoard_player2Strategy`.

## Main declarations

* `Papers.arxiv_2409_10981.f3_firstCol_isPPosition`,
  `Papers.arxiv_2409_10981.f3_secondCol_isPPosition`
* `Papers.arxiv_2409_10981.f3_threeMul_one_isPPosition`,
  `Papers.arxiv_2409_10981.f3_one_threeMul_isPPosition`,
  `Papers.arxiv_2409_10981.f3_firstCol_isNPosition`,
  `Papers.arxiv_2409_10981.f3_secondCol_isNPosition`
* `Papers.arxiv_2409_10981.f3_mod_zero_zero_isPPosition`,
  `Papers.arxiv_2409_10981.f3_mod_one_zero_isPPosition`,
  `Papers.arxiv_2409_10981.f3_isNPosition_of_cases`
* `Papers.arxiv_2409_10981.f3Reply`, `Papers.arxiv_2409_10981.f3Player2Strategy`,
  `Papers.arxiv_2409_10981.f3Player1Strategy`,
  `Papers.arxiv_2409_10981.f3_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f3_isPPosition_iff_mod`,
  `Papers.arxiv_2409_10981.f3_isNPosition_iff`
* `Papers.arxiv_2409_10981.emptyBoardMove_three_iff`,
  `Papers.arxiv_2409_10981.f3_tweedle_step`,
  `Papers.arxiv_2409_10981.f3_player1Forces_mod9_three_six`,
  `Papers.arxiv_2409_10981.f3_player2Forces_mod9_zero`,
  `Papers.arxiv_2409_10981.f3_player1Forces_mod9_one`,
  `Papers.arxiv_2409_10981.f3_player2Forces_mod9_four_seven`,
  `Papers.arxiv_2409_10981.f3_player1Forces_mod9_two`,
  `Papers.arxiv_2409_10981.f3_player1Forces_mod9_eight`,
  `Papers.arxiv_2409_10981.f3_player2Forces_mod9_five`,
  `Papers.arxiv_2409_10981.f3_mod9_five_not_player2Forces_singleton`
* `Papers.arxiv_2409_10981.f3_emptyBoard_player1Strategy`,
  `Papers.arxiv_2409_10981.f3_emptyBoard_player2Strategy`,
  `Papers.arxiv_2409_10981.f3_emptyBoard_player1Wins_iff`,
  `Papers.arxiv_2409_10981.f3_emptyBoard_player2Wins_iff`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Section 4.1, Theorem 4.1 (`\label{thm:Swin}`, lines 205–249) — `f3_firstCol_isPPosition`,
    `f3_secondCol_isPPosition`
  * Section 4.1, Theorem 4.2 (`\label{thm:NSwin}`, lines 250–283) & Corollary 4.3
    (`\label{cor:NSwin}`, lines 284–289) — `f3_threeMul_one_isPPosition`,
    `f3_one_threeMul_isPPosition`, `f3_firstCol_isNPosition`, `f3_secondCol_isNPosition`
  * Section 4.2, Theorem 4.4 (`\label{thm:winequiv0}`, lines 295–320) —
    `f3_mod_zero_zero_isPPosition`
  * Section 4.2, Theorem 4.5 (`\label{thm:winequiv10}`, lines 322–369) —
    `f3_mod_one_zero_isPPosition`
  * Section 4.2, Theorem 4.6 (`\label{thm:SetupNSwins}`, lines 371–389) —
    `f3_isNPosition_of_cases`, `f3Player2Strategy`, `f3Player1Strategy`, `f3_isPPosition_iff`,
    `f3_isPPosition_iff_mod`, `f3_isNPosition_iff`
  * Section 4.3, Theorem 4.7 (`\label{thm: evensplit}`, lines 394–416) —
    `emptyBoardMove_three_iff`, `f3_tweedle_step`, `f3_player1Forces_mod9_three_six`,
    `f3_player2Forces_mod9_zero`, `f3_player1Forces_mod9_one`,
    `f3_player2Forces_mod9_four_seven`, `f3_player1Forces_mod9_two`,
    `f3_player1Forces_mod9_eight`, `f3_player2Forces_mod9_five`,
    `f3_mod9_five_not_player2Forces_singleton`
  * Section 4.3, Theorem 4.8 (`\label{thm: f3wins}`, lines 417–429) —
    `f3_emptyBoard_player1Strategy`, `f3_emptyBoard_player2Strategy`,
    `f3_emptyBoard_player1Wins_iff`, `f3_emptyBoard_player2Wins_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

/-! ### Section 4.1: Single-column winning board setups (Theorems 4.1–4.2, Corollary 4.3) -/

private lemma vec2_eq {a b c d : ℕ} (h0 : a = c) (h1 : b = d) :
    (![a, b] : Fin 2 → ℕ) = ![c, d] := by
  subst h0 h1; rfl

private lemma f3_isPPosition_of_reply {a b : ℕ}
    (h : ∀ s', BlackHoleMove 3 ![a, b] s' →
      ∃ t, BlackHoleMove 3 s' t ∧
        (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) t) :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![a, b] := by
  rw [Digraph.isPPosition_iff]
  intro s' hs' hP'
  obtain ⟨t, ht, hPt⟩ := h s' hs'
  exact Digraph.isPPosition_iff.mp hP' t ht hPt

private lemma f3_firstCol_aux (k : ℕ) (hk : k = 0 ∨ k = 1) :
    ∀ α : ℕ, (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3)
      ![3 * α + k, 0]
  | 0 => by
    refine Digraph.isPPosition_of_isSink (f3_isSink_iff.mpr ?_)
    rcases hk with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | α + 1 => by
    refine f3_isPPosition_of_reply fun s' hs' ↦ ?_
    rw [blackHoleMove_three_iff] at hs'
    rcases hs' with ⟨_, rfl⟩ | ⟨_, hb, _⟩ | ⟨hb, _⟩
    · exact ⟨![3 * α + k, 0], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_firstCol_aux k hk α⟩
    · omega
    · omega

/-- In the $F_3$ Black Hole Zeckendorf game, a single-column setup `![a, 0]` with `a % 3 = 0` or
`a % 3 = 1` is a P-position. -/
theorem f3_firstCol_isPPosition {a : ℕ} (ha : a % 3 = 0 ∨ a % 3 = 1) :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![a, 0] := by
  have h := f3_firstCol_aux (a % 3) ha (a / 3)
  have heq : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
  rwa [heq] at h

private lemma f3_secondCol_aux (k : ℕ) (hk : k = 0 ∨ k = 1) :
    ∀ β : ℕ, (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3)
      ![0, 3 * β + k]
  | 0 => by
    refine Digraph.isPPosition_of_isSink (f3_isSink_iff.mpr ?_)
    rcases hk with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
  | β + 1 => by
    refine f3_isPPosition_of_reply fun s' hs' ↦ ?_
    rw [blackHoleMove_three_iff] at hs'
    rcases hs' with ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨_, rfl⟩
    · omega
    · omega
    · exact ⟨![0, 3 * β + k], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_secondCol_aux k hk β⟩

/-- In the $F_3$ Black Hole Zeckendorf game, a single-column setup `![0, b]` with `b % 3 = 0` or
`b % 3 = 1` is a P-position. -/
theorem f3_secondCol_isPPosition {b : ℕ} (hb : b % 3 = 0 ∨ b % 3 = 1) :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![0, b] := by
  have h := f3_secondCol_aux (b % 3) hb (b / 3)
  have heq : 3 * (b / 3) + b % 3 = b := Nat.div_add_mod b 3
  rwa [heq] at h

/-- In the $F_3$ Black Hole Zeckendorf game, every setup `![3 * α, 1]` is a P-position. -/
theorem f3_threeMul_one_isPPosition :
    ∀ α : ℕ, (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![3 * α, 1]
  | 0 => Digraph.isPPosition_of_isSink (f3_isSink_iff.mpr (.inr (.inr rfl)))
  | α + 1 => by
    refine f3_isPPosition_of_reply fun s' hs' ↦ ?_
    rw [blackHoleMove_three_iff] at hs'
    rcases hs' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hb, _⟩
    · exact ⟨![3 * α, 1], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_one_isPPosition α⟩
    · exact ⟨![3 * α, 1], blackHoleMove_three_iff.mpr
        (.inl ⟨by omega, vec2_eq (by omega) (by omega)⟩),
        f3_threeMul_one_isPPosition α⟩
    · omega

/-- In the $F_3$ Black Hole Zeckendorf game, every setup `![1, 3 * β]` is a P-position. -/
theorem f3_one_threeMul_isPPosition :
    ∀ β : ℕ, (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![1, 3 * β]
  | 0 => Digraph.isPPosition_of_isSink (f3_isSink_iff.mpr (.inr (.inl rfl)))
  | β + 1 => by
    refine f3_isPPosition_of_reply fun s' hs' ↦ ?_
    rw [blackHoleMove_three_iff] at hs'
    rcases hs' with ⟨ha, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · omega
    · exact ⟨![1, 3 * β], blackHoleMove_three_iff.mpr
        (.inr (.inr ⟨by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_one_threeMul_isPPosition β⟩
    · exact ⟨![1, 3 * β], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_one_threeMul_isPPosition β⟩

/-- In the $F_3$ Black Hole Zeckendorf game, a single-column setup `![a, 0]` with `a % 3 = 2` is
an N-position. -/
theorem f3_firstCol_isNPosition {a : ℕ} (ha : a % 3 = 2) :
    (blackHoleDigraph 3).IsNPosition (blackHoleDigraph_wellFounded_flip 3) ![a, 0] :=
  Digraph.isNPosition_iff.mpr ⟨![3 * (a / 3), 1],
    blackHoleMove_three_iff.mpr (.inl ⟨by omega, vec2_eq (by omega) rfl⟩),
    f3_threeMul_one_isPPosition (a / 3)⟩

/-- In the $F_3$ Black Hole Zeckendorf game, a single-column setup `![0, b]` with `b % 3 = 2` is
an N-position. -/
theorem f3_secondCol_isNPosition {b : ℕ} (hb : b % 3 = 2) :
    (blackHoleDigraph 3).IsNPosition (blackHoleDigraph_wellFounded_flip 3) ![0, b] :=
  Digraph.isNPosition_iff.mpr ⟨![1, 3 * (b / 3)],
    blackHoleMove_three_iff.mpr (.inr (.inr ⟨by omega, vec2_eq rfl (by omega)⟩)),
    f3_one_threeMul_isPPosition (b / 3)⟩

/-! ### Section 4.2: General winning setups and constructive strategies (Theorems 4.4–4.6) -/

private lemma f3_threeMul_threeMul_isPPosition :
    ∀ β α : ℕ, (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3)
      ![3 * α, 3 * β]
  | 0, α => f3_firstCol_isPPosition (by omega)
  | β + 1, 0 => f3_secondCol_isPPosition (by omega)
  | β + 1, α + 1 => by
    refine f3_isPPosition_of_reply fun s' hs' ↦ ?_
    rw [blackHoleMove_three_iff] at hs'
    rcases hs' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨![3 * α, 3 * (β + 1)], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_threeMul_isPPosition (β + 1) α⟩
    · exact ⟨![3 * (α + 1), 3 * β], blackHoleMove_three_iff.mpr
        (.inr (.inr ⟨by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_threeMul_isPPosition β (α + 1)⟩
    · exact ⟨![3 * (α + 1), 3 * β], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_threeMul_isPPosition β (α + 1)⟩

/-- In the $F_3$ Black Hole Zeckendorf game, any setup `![a, b]` with `a % 3 = 0` and `b % 3 = 0`
is a P-position. -/
theorem f3_mod_zero_zero_isPPosition {a b : ℕ} (ha : a % 3 = 0) (hb : b % 3 = 0) :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![a, b] := by
  have h := f3_threeMul_threeMul_isPPosition (b / 3) (a / 3)
  have ha' : 3 * (a / 3) = a := by omega
  have hb' : 3 * (b / 3) = b := by omega
  rwa [ha', hb'] at h

private lemma f3_threeMul_add_one_threeMul_isPPosition :
    ∀ α β : ℕ, (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3)
      ![3 * α + 1, 3 * β]
  | 0, β => f3_one_threeMul_isPPosition β
  | α + 1, 0 => f3_firstCol_isPPosition (by omega)
  | α + 1, β + 1 => by
    refine f3_isPPosition_of_reply fun s' hs' ↦ ?_
    rw [blackHoleMove_three_iff] at hs'
    rcases hs' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨![3 * α + 1, 3 * (β + 1)], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_add_one_threeMul_isPPosition α (β + 1)⟩
    · exact ⟨![3 * α + 1, 3 * (β + 1)], blackHoleMove_three_iff.mpr
        (.inl ⟨by omega, vec2_eq (by omega) (by omega)⟩),
        f3_threeMul_add_one_threeMul_isPPosition α (β + 1)⟩
    · exact ⟨![3 * (α + 1) + 1, 3 * β], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_add_one_threeMul_isPPosition (α + 1) β⟩

private lemma f3_threeMul_threeMul_add_one_isPPosition :
    ∀ β α : ℕ, (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3)
      ![3 * α, 3 * β + 1]
  | 0, α => f3_threeMul_one_isPPosition α
  | β + 1, 0 => f3_secondCol_isPPosition (by omega)
  | β + 1, α + 1 => by
    refine f3_isPPosition_of_reply fun s' hs' ↦ ?_
    rw [blackHoleMove_three_iff] at hs'
    rcases hs' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨![3 * α, 3 * (β + 1) + 1], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_threeMul_add_one_isPPosition (β + 1) α⟩
    · exact ⟨![3 * (α + 1), 3 * β + 1], blackHoleMove_three_iff.mpr
        (.inr (.inr ⟨by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_threeMul_add_one_isPPosition β (α + 1)⟩
    · exact ⟨![3 * (α + 1), 3 * β + 1], blackHoleMove_three_iff.mpr
        (.inr (.inl ⟨by omega, by omega, vec2_eq (by omega) (by omega)⟩)),
        f3_threeMul_threeMul_add_one_isPPosition β (α + 1)⟩

/-- In the $F_3$ Black Hole Zeckendorf game, any setup `![a, b]` with `(a % 3, b % 3) = (1, 0)` or
`(0, 1)` is a P-position. -/
theorem f3_mod_one_zero_isPPosition {a b : ℕ}
    (h : (a % 3 = 1 ∧ b % 3 = 0) ∨ (a % 3 = 0 ∧ b % 3 = 1)) :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![a, b] := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hp := f3_threeMul_add_one_threeMul_isPPosition (a / 3) (b / 3)
    have ha' : 3 * (a / 3) + 1 = a := by omega
    have hb' : 3 * (b / 3) = b := by omega
    rwa [ha', hb'] at hp
  · have hp := f3_threeMul_threeMul_add_one_isPPosition (b / 3) (a / 3)
    have ha' : 3 * (a / 3) = a := by omega
    have hb' : 3 * (b / 3) + 1 = b := by omega
    rwa [ha', hb'] at hp

/-- In the $F_3$ Black Hole Zeckendorf game, all six remaining modulo-3 residue classes for
`(a % 3, b % 3)` are N-positions, witnessed directly by single opening moves to P-positions. -/
theorem f3_isNPosition_of_cases {a b : ℕ}
    (h : (a % 3 = 1 ∧ b % 3 = 1) ∨ (a % 3 = 2 ∧ b % 3 = 2) ∨
         (a % 3 = 2 ∧ b % 3 = 1) ∨ (a % 3 = 1 ∧ b % 3 = 2) ∨
         (a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 0)) :
    (blackHoleDigraph 3).IsNPosition (blackHoleDigraph_wellFounded_flip 3) ![a, b] := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Digraph.isNPosition_iff.mpr ⟨![a - 1, b - 1],
      blackHoleMove_three_iff.mpr (.inr (.inl ⟨by omega, by omega, rfl⟩)),
      f3_mod_zero_zero_isPPosition (by omega) (by omega)⟩
  · exact Digraph.isNPosition_iff.mpr ⟨![a - 2, b + 1],
      blackHoleMove_three_iff.mpr (.inl ⟨by omega, rfl⟩),
      f3_mod_zero_zero_isPPosition (by omega) (by omega)⟩
  · exact Digraph.isNPosition_iff.mpr ⟨![a - 1, b - 1],
      blackHoleMove_three_iff.mpr (.inr (.inl ⟨by omega, by omega, rfl⟩)),
      f3_mod_one_zero_isPPosition (.inl ⟨by omega, by omega⟩)⟩
  · exact Digraph.isNPosition_iff.mpr ⟨![a - 1, b - 1],
      blackHoleMove_three_iff.mpr (.inr (.inl ⟨by omega, by omega, rfl⟩)),
      f3_mod_one_zero_isPPosition (.inr ⟨by omega, by omega⟩)⟩
  · exact Digraph.isNPosition_iff.mpr ⟨![a + 1, b - 2],
      blackHoleMove_three_iff.mpr (.inr (.inr ⟨by omega, rfl⟩)),
      f3_mod_one_zero_isPPosition (.inl ⟨by omega, by omega⟩)⟩
  · exact Digraph.isNPosition_iff.mpr ⟨![a - 2, b + 1],
      blackHoleMove_three_iff.mpr (.inl ⟨by omega, rfl⟩),
      f3_mod_one_zero_isPPosition (.inr ⟨by omega, by omega⟩)⟩

/-- Computable winning response map for the $F_3$ Black Hole Zeckendorf game, sending every board
with `2 ≤ s 0 % 3 + s 1 % 3` in one legal move back to the P-position invariant
`s' 0 % 3 + s' 1 % 3 ≤ 1`. -/
def f3Reply (s : Fin 2 → ℕ) : Fin 2 → ℕ :=
  if s 0 % 3 = 2 ∧ (s 1 % 3 = 0 ∨ s 1 % 3 = 2) then
    ![s 0 - 2, s 1 + 1]
  else if s 0 % 3 = 0 ∧ s 1 % 3 = 2 then
    ![s 0 + 1, s 1 - 2]
  else
    ![s 0 - 1, s 1 - 1]

/-- Definitional unfolding of `f3Reply`. -/
theorem f3Reply_def (s : Fin 2 → ℕ) :
    f3Reply s =
      if s 0 % 3 = 2 ∧ (s 1 % 3 = 0 ∨ s 1 % 3 = 2) then
        ![s 0 - 2, s 1 + 1]
      else if s 0 % 3 = 0 ∧ s 1 % 3 = 2 then
        ![s 0 + 1, s 1 - 2]
      else
        ![s 0 - 1, s 1 - 1] := rfl

/-- Every legal move from an $F_3$ board satisfying `u 0 % 3 + u 1 % 3 ≤ 1` exits that invariant
into a board `v` with `2 ≤ v 0 % 3 + v 1 % 3`. -/
theorem f3_adj_of_invariant {u v : Fin 2 → ℕ} (hu : u 0 % 3 + u 1 % 3 ≤ 1)
    (huv : BlackHoleMove 3 u v) : 2 ≤ v 0 % 3 + v 1 % 3 := by
  have heq : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [heq, blackHoleMove_three_iff] at huv
  rcases huv with ⟨ha, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨hb, rfl⟩ <;> simp <;> omega

/-- From any $F_3$ board `v` with `2 ≤ v 0 % 3 + v 1 % 3`, `f3Reply v` is a legal move back into
the P-position invariant `(f3Reply v) 0 % 3 + (f3Reply v) 1 % 3 ≤ 1`. -/
theorem f3_reply_adj_and_invariant {v : Fin 2 → ℕ} (hv : 2 ≤ v 0 % 3 + v 1 % 3) :
    BlackHoleMove 3 v (f3Reply v) ∧ (f3Reply v) 0 % 3 + (f3Reply v) 1 % 3 ≤ 1 := by
  have heq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [f3Reply_def]
  split_ifs with h1 h2
  · exact ⟨heq ▸ blackHoleMove_three_iff.mpr (.inl ⟨by omega, rfl⟩), by simp; omega⟩
  · exact ⟨heq ▸ blackHoleMove_three_iff.mpr (.inr (.inr ⟨by omega, rfl⟩)), by simp; omega⟩
  · exact ⟨heq ▸ blackHoleMove_three_iff.mpr (.inr (.inl ⟨by omega, by omega, rfl⟩)),
      by simp; omega⟩

/-- Explicit constructive second-player strategy for any $F_3$ board `s` with
`s 0 % 3 + s 1 % 3 ≤ 1`. -/
def f3Player2Strategy_aux {s : Fin 2 → ℕ} (hs : s 0 % 3 + s 1 % 3 ≤ 1) :
    Player2Strategy (blackHoleDigraph 3) s where
  invariant u := u 0 % 3 + u 1 % 3 ≤ 1
  init := hs
  reply := f3Reply
  step hu huv := f3_reply_adj_and_invariant (f3_adj_of_invariant hu huv)

/-- Explicit constructive second-player strategy for an $F_3$ setup `![a, b]` with
`a % 3 + b % 3 ≤ 1`. -/
def f3Player2Strategy {a b : ℕ} (h : a % 3 + b % 3 ≤ 1) :
    Player2Strategy (blackHoleDigraph 3) ![a, b] :=
  f3Player2Strategy_aux (by simpa using h)

/-- Explicit constructive first-player strategy for an $F_3$ setup `![a, b]` with
`2 ≤ a % 3 + b % 3`. -/
def f3Player1Strategy {a b : ℕ} (h : 2 ≤ a % 3 + b % 3) :
    Player1Strategy (blackHoleDigraph 3) ![a, b] where
  opening := f3Reply ![a, b]
  adj_opening := (f3_reply_adj_and_invariant (v := ![a, b]) (by simpa using h)).1
  continuation :=
    f3Player2Strategy_aux (f3_reply_adj_and_invariant (v := ![a, b]) (by simpa using h)).2

/-- Complete classification of P-positions in the $F_3$ Black Hole Zeckendorf game in explicit
modulo-3 pair form. -/
theorem f3_isPPosition_iff_mod (a b : ℕ) :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![a, b] ↔
      (a % 3 = 0 ∧ b % 3 = 0) ∨ (a % 3 = 1 ∧ b % 3 = 0) ∨ (a % 3 = 0 ∧ b % 3 = 1) := by
  constructor
  · intro hP
    by_contra hnot
    have hcases :
        (a % 3 = 1 ∧ b % 3 = 1) ∨ (a % 3 = 2 ∧ b % 3 = 2) ∨
        (a % 3 = 2 ∧ b % 3 = 1) ∨ (a % 3 = 1 ∧ b % 3 = 2) ∨
        (a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 0) := by omega
    exact Digraph.isNPosition_iff_not_isPPosition.mp (f3_isNPosition_of_cases hcases) hP
  · rintro (⟨ha, hb⟩ | h10)
    · exact f3_mod_zero_zero_isPPosition ha hb
    · exact f3_mod_one_zero_isPPosition h10

/-- Complete classification of P-positions in the $F_3$ Black Hole Zeckendorf game. -/
theorem f3_isPPosition_iff (a b : ℕ) :
    (blackHoleDigraph 3).IsPPosition (blackHoleDigraph_wellFounded_flip 3) ![a, b] ↔
      a % 3 + b % 3 ≤ 1 := by
  rw [f3_isPPosition_iff_mod]
  omega

/-- Complete classification of N-positions in the $F_3$ Black Hole Zeckendorf game. -/
theorem f3_isNPosition_iff (a b : ℕ) :
    (blackHoleDigraph 3).IsNPosition (blackHoleDigraph_wellFounded_flip 3) ![a, b] ↔
      2 ≤ a % 3 + b % 3 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, f3_isPPosition_iff]
  omega

/-! ### Section 4.3: The Empty Board $F_3$ Black Hole Zeckendorf game (Theorems 4.7–4.8) -/

/-- Explicit transition characterization for `EmptyBoardMove 3`: place in column $F_1$ (cost `1`),
place in column $F_2$ (cost `2`), or once `r = 0` perform a move of `BlackHoleMove 3`. -/
theorem emptyBoardMove_three_iff {r : ℕ} {s : Fin 2 → ℕ} {y : ℕ × (Fin 2 → ℕ)} :
    EmptyBoardMove 3 (r, s) y ↔
      (1 ≤ r ∧ y = (r - 1, ![s 0 + 1, s 1])) ∨
      (2 ≤ r ∧ y = (r - 2, ![s 0, s 1 + 1])) ∨
      (r = 0 ∧ y.1 = 0 ∧ BlackHoleMove 3 s y.2) := by
  rw [emptyBoardMove_iff]
  have hf3 : Nat.fib 3 = 2 := rfl
  constructor
  · rintro (⟨_, hr, rfl⟩ | ⟨_, hr, rfl⟩ | ⟨rfl, hy1, hd⟩)
    · exact .inl ⟨hr, Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp)⟩
    · exact .inr (.inl ⟨by omega,
        Prod.ext (by simp [hf3]) (funext fun i ↦ by fin_cases i <;> simp)⟩)
    · exact .inr (.inr ⟨rfl, hy1, hd⟩)
  · rintro (⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨rfl, hy1, hd⟩)
    · exact .inl ⟨by decide, hr, Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp)⟩
    · exact .inr (.inl ⟨by decide, by omega,
        Prod.ext (by simp [hf3]) (funext fun i ↦ by fin_cases i <;> simp)⟩)
    · exact .inr (.inr ⟨rfl, hy1, hd⟩)

/-- Tweedledum–Tweedledee opposite-play reduction for the Empty Board $F_3$ placement phase:
starting on the opponent's turn (`false`) from `(3 * k + r₀, ![a, b])`, answering every $F_1$
placement with $F_2$ and every $F_2$ placement with $F_1$ reduces the reserve by `3 * k` into
`(r₀, ![a + k, b + k])` on the opponent's turn. -/
theorem f3_tweedle_step {target : Bool → (Fin 2 → ℕ) → Prop} :
    ∀ {k r₀ a b : ℕ},
      CanForcePlacement 3 target false r₀ ![a + k, b + k] →
      CanForcePlacement 3 target false (3 * k + r₀) ![a, b]
  | 0, r₀, a, b, h => by simpa using h
  | k + 1, r₀, a, b, h => by
    refine .stepOpp (by decide) (by omega) fun {r' s'} hmv ↦ ?_
    rw [emptyBoardMove_three_iff] at hmv
    have hvec2 : (![a + 1 + k, b + 1 + k] : Fin 2 → ℕ) = ![a + (k + 1), b + (k + 1)] :=
      vec2_eq (by omega) (by omega)
    rcases hmv with ⟨_, hpair⟩ | ⟨_, hpair⟩ | ⟨hr0, -⟩
    · injection hpair with hr' hs'; subst hr' hs'
      refine .stepSelf (by omega)
        (emptyBoardMove_three_iff.mpr (.inr (.inl ⟨by omega, Prod.ext rfl rfl⟩))) ?_
      rw [show 3 * (k + 1) + r₀ - 1 - 2 = 3 * k + r₀ by omega]
      simpa using f3_tweedle_step (k := k) (r₀ := r₀) (a := a + 1) (b := b + 1) (hvec2 ▸ h)
    · injection hpair with hr' hs'; subst hr' hs'
      refine .stepSelf (by omega)
        (emptyBoardMove_three_iff.mpr (.inl ⟨by omega, Prod.ext rfl rfl⟩)) ?_
      rw [show 3 * (k + 1) + r₀ - 2 - 1 = 3 * k + r₀ by omega]
      simpa using f3_tweedle_step (k := k) (r₀ := r₀) (a := a + 1) (b := b + 1) (hvec2 ▸ h)
    · omega

private lemma zero_eq_vec2 : (0 : Fin 2 → ℕ) = ![0, 0] := by
  ext i; fin_cases i <;> rfl

private lemma f3_force_one_left {target : Bool → (Fin 2 → ℕ) → Prop} {a b : ℕ}
    (ht : target false ![a + 1, b]) :
    CanForcePlacement 3 target false 1 ![a, b] := by
  refine .stepOpp (by decide) (by omega) fun {r' s'} hmv ↦ ?_
  rw [emptyBoardMove_three_iff] at hmv
  rcases hmv with ⟨_, hpair⟩ | ⟨h2, _⟩ | ⟨h0, -⟩
  · injection hpair with hr' hs'; subst hr' hs'
    exact .done (by simpa using ht)
  · omega
  · omega

private lemma f3_p1_open_f1 {target : Bool → (Fin 2 → ℕ) → Prop} {n : ℕ} (hn : 1 ≤ n)
    (h : CanForcePlacement 3 target false (n - 1) ![1, 0]) :
    Player1ForcesBoard 3 n target := by
  rw [player1ForcesBoard_def, zero_eq_vec2]
  exact .stepSelf hn
    (emptyBoardMove_three_iff.mpr (.inl ⟨hn, Prod.ext rfl rfl⟩)) (by simpa using h)

private lemma f3_p1_open_f2 {target : Bool → (Fin 2 → ℕ) → Prop} {n : ℕ} (hn : 2 ≤ n)
    (h : CanForcePlacement 3 target false (n - 2) ![0, 1]) :
    Player1ForcesBoard 3 n target := by
  rw [player1ForcesBoard_def, zero_eq_vec2]
  exact .stepSelf (by omega)
    (emptyBoardMove_three_iff.mpr (.inr (.inl ⟨hn, Prod.ext rfl rfl⟩))) (by simpa using h)

/-- For `n % 9 = 3 ∨ n % 9 = 6`, Player 1 can force Player 2 to complete the Empty Board $F_3$
placement phase with board `![n / 3, n / 3]`. -/
theorem f3_player1Forces_mod9_three_six {n : ℕ} (hn : n % 9 = 3 ∨ n % 9 = 6) :
    Player1ForcesBoard 3 n (fun b s ↦ b = false ∧ s = ![n / 3, n / 3]) := by
  refine f3_p1_open_f2 (by omega) ?_
  rw [show n - 2 = 3 * (n / 3 - 1) + 1 by omega]
  exact f3_tweedle_step (f3_force_one_left ⟨rfl, vec2_eq (by omega) (by omega)⟩)

/-- For `n % 9 = 0`, Player 2 can force the Empty Board $F_3$ placement phase to conclude on
Player 1's turn to decompose with board `![n / 3, n / 3]`. -/
theorem f3_player2Forces_mod9_zero {n : ℕ} (hn : n % 9 = 0) :
    Player2ForcesBoard 3 n (fun b s ↦ b = true ∧ s = ![n / 3, n / 3]) := by
  rw [player2ForcesBoard_def, zero_eq_vec2, show n = 3 * (n / 3) + 0 by omega]
  exact f3_tweedle_step (.done ⟨rfl, vec2_eq (by omega) (by omega)⟩)

/-- For `n % 9 = 1`, Player 1 can force the Empty Board $F_3$ placement phase to end with Player 1
placing the final piece on board `![(n - 1) / 3 + 1, (n - 1) / 3]`. -/
theorem f3_player1Forces_mod9_one {n : ℕ} (hn : n % 9 = 1) :
    Player1ForcesBoard 3 n
      (fun b s ↦ b = true ∧ s = ![(n - 1) / 3 + 1, (n - 1) / 3]) := by
  refine f3_p1_open_f1 (by omega) ?_
  rw [show n - 1 = 3 * ((n - 1) / 3) + 0 by omega]
  exact f3_tweedle_step (.done ⟨rfl, vec2_eq (by omega) (by omega)⟩)

/-- For `n % 9 = 4 ∨ n % 9 = 7`, Player 2 can force Player 1 to complete the Empty Board $F_3$
placement phase with board `![(n - 1) / 3 + 1, (n - 1) / 3]`. -/
theorem f3_player2Forces_mod9_four_seven {n : ℕ} (hn : n % 9 = 4 ∨ n % 9 = 7) :
    Player2ForcesBoard 3 n
      (fun b s ↦ b = false ∧ s = ![(n - 1) / 3 + 1, (n - 1) / 3]) := by
  rw [player2ForcesBoard_def, zero_eq_vec2, show n = 3 * ((n - 1) / 3) + 1 by omega]
  exact f3_tweedle_step (f3_force_one_left ⟨rfl, vec2_eq (by omega) (by omega)⟩)

/-- For `n % 9 = 2`, Player 1 can force the Empty Board $F_3$ placement phase to end with Player 1
placing the final piece on board `![(n - 2) / 3, (n - 2) / 3 + 1]`. -/
theorem f3_player1Forces_mod9_two {n : ℕ} (hn : n % 9 = 2) :
    Player1ForcesBoard 3 n
      (fun b s ↦ b = true ∧ s = ![(n - 2) / 3, (n - 2) / 3 + 1]) := by
  refine f3_p1_open_f2 (by omega) ?_
  rw [show n - 2 = 3 * ((n - 2) / 3) + 0 by omega]
  exact f3_tweedle_step (.done ⟨rfl, vec2_eq (by omega) (by omega)⟩)

/-- For `n % 9 = 8`, Player 1 can force Player 2 to complete the Empty Board $F_3$ placement phase
with board `![(n - 2) / 3 + 2, (n - 2) / 3]`. -/
theorem f3_player1Forces_mod9_eight {n : ℕ} (hn : n % 9 = 8) :
    Player1ForcesBoard 3 n
      (fun b s ↦ b = false ∧ s = ![(n - 2) / 3 + 2, (n - 2) / 3]) := by
  refine f3_p1_open_f1 (by omega) ?_
  rw [show n - 1 = 3 * ((n - 2) / 3) + 1 by omega]
  exact f3_tweedle_step (f3_force_one_left ⟨rfl, vec2_eq (by omega) (by omega)⟩)

/-- For `n % 9 = 5`, Player 2 can force the Empty Board $F_3$ placement phase to end either with
Player 2 placing `![(n - 2) / 3 + 2, (n - 2) / 3]` or with Player 1 placing
`![(n - 2) / 3, (n - 2) / 3 + 1]`. -/
theorem f3_player2Forces_mod9_five {n : ℕ} (hn : n % 9 = 5) :
    Player2ForcesBoard 3 n
      (fun b s ↦
        (b = true ∧ s = ![(n - 2) / 3 + 2, (n - 2) / 3]) ∨
        (b = false ∧ s = ![(n - 2) / 3, (n - 2) / 3 + 1])) := by
  rw [player2ForcesBoard_def, zero_eq_vec2, show n = 3 * ((n - 2) / 3) + 2 by omega]
  refine f3_tweedle_step (.stepOpp (by decide) (by omega) fun {r' s'} hmv ↦ ?_)
  rw [emptyBoardMove_three_iff] at hmv
  rcases hmv with ⟨_, hpair⟩ | ⟨_, hpair⟩ | ⟨h0, -⟩
  · injection hpair with hr' hs'; subst hr' hs'
    refine .stepSelf (by omega)
      (emptyBoardMove_three_iff.mpr (.inl ⟨by omega, Prod.ext rfl rfl⟩)) (.done (.inl ⟨rfl, ?_⟩))
    exact vec2_eq (by simp) (by simp)
  · injection hpair with hr' hs'; subst hr' hs'
    exact .done (.inr ⟨rfl, vec2_eq (by simp) (by simp)⟩)
  · omega

/-- For `n % 9 = 5`, Player 2 cannot force any single board setup `s₀` at the end of the Empty
Board $F_3$ placement phase, because Player 1 can force either `![(n - 2) / 3, (n - 2) / 3 + 1]`
or `![(n - 2) / 3 + 2, (n - 2) / 3]`. -/
theorem f3_mod9_five_not_player2Forces_singleton {n : ℕ} (hn : n % 9 = 5) :
    ¬ ∃ s₀ : Fin 2 → ℕ, Player2ForcesBoard 3 n (fun _ s ↦ s = s₀) := by
  rintro ⟨s₀, h2⟩
  have h1a : Player1ForcesBoard 3 n (fun _ s ↦ s = ![(n - 2) / 3, (n - 2) / 3 + 1]) := by
    refine f3_p1_open_f2 (by omega) ?_
    rw [show n - 2 = 3 * ((n - 2) / 3) + 0 by omega]
    exact f3_tweedle_step (.done (vec2_eq (by omega) (by omega)))
  have h1b : Player1ForcesBoard 3 n (fun _ s ↦ s = ![(n - 2) / 3 + 2, (n - 2) / 3]) := by
    refine f3_p1_open_f1 (by omega) ?_
    rw [show n - 1 = 3 * ((n - 2) / 3) + 1 by omega]
    exact f3_tweedle_step (f3_force_one_left (vec2_eq (by omega) (by omega)))
  obtain ⟨_, s₁, hs₁a, hs₁2⟩ := canForcePlacement_compatible h1a h2
  obtain ⟨_, s₂, hs₂b, hs₂2⟩ := canForcePlacement_compatible h1b h2
  have heq : (![(n - 2) / 3, (n - 2) / 3 + 1] : Fin 2 → ℕ) = ![(n - 2) / 3 + 2, (n - 2) / 3] :=
    hs₁a.symm.trans (hs₁2.trans (hs₂2.symm.trans hs₂b))
  have h0 := congr_fun heq 0
  simp at h0

/-- Computable two-phase reply map for the Empty Board $F_3$ Black Hole Zeckendorf game with
column offset `(δa, δb)`: answers opposite during placement and applies `f3Reply` once `r = 0`. -/
def f3EmptyReply (δa δb : ℕ) (v : ℕ × (Fin 2 → ℕ)) : ℕ × (Fin 2 → ℕ) :=
  if v.1 = 0 then
    (0, f3Reply v.2)
  else if v.1 = 1 then
    (0, ![v.2 0 + 1, v.2 1])
  else if v.2 1 + δa < v.2 0 + δb then
    (v.1 - 2, ![v.2 0, v.2 1 + 1])
  else
    (v.1 - 1, ![v.2 0 + 1, v.2 1])

/-- Definitional unfolding of `f3EmptyReply`. -/
theorem f3EmptyReply_def (δa δb : ℕ) (v : ℕ × (Fin 2 → ℕ)) :
    f3EmptyReply δa δb v =
      if v.1 = 0 then
        (0, f3Reply v.2)
      else if v.1 = 1 then
        (0, ![v.2 0 + 1, v.2 1])
      else if v.2 1 + δa < v.2 0 + δb then
        (v.1 - 2, ![v.2 0, v.2 1 + 1])
      else
        (v.1 - 1, ![v.2 0 + 1, v.2 1]) := rfl

/-- Two-phase winning P-position invariant for the Empty Board $F_3$ Black Hole Zeckendorf game
with column offset `(δa, δb)` during the placement phase. -/
def f3EmptyInvariant (δa δb : ℕ) (x : ℕ × (Fin 2 → ℕ)) : Prop :=
  if x.1 = 0 then
    x.2 0 % 3 + x.2 1 % 3 ≤ 1
  else
    x.2 0 + δb = x.2 1 + δa ∧
      ((x.1 % 3 = 0 ∧ (x.2 0 + x.1 / 3) % 3 + (x.2 1 + x.1 / 3) % 3 ≤ 1) ∨
       (x.1 % 3 = 1 ∧ 2 ≤ (x.2 0 + x.1 / 3 + 1) % 3 + (x.2 1 + x.1 / 3) % 3) ∨
       (x.1 % 3 = 2 ∧ (x.2 0 + x.1 / 3 + 2) % 3 + (x.2 1 + x.1 / 3) % 3 ≤ 1 ∧
         2 ≤ (x.2 0 + x.1 / 3) % 3 + (x.2 1 + x.1 / 3 + 1) % 3))

/-- Definitional unfolding of `f3EmptyInvariant`. -/
theorem f3EmptyInvariant_def (δa δb : ℕ) (x : ℕ × (Fin 2 → ℕ)) :
    f3EmptyInvariant δa δb x ↔
      if x.1 = 0 then
        x.2 0 % 3 + x.2 1 % 3 ≤ 1
      else
        x.2 0 + δb = x.2 1 + δa ∧
          ((x.1 % 3 = 0 ∧ (x.2 0 + x.1 / 3) % 3 + (x.2 1 + x.1 / 3) % 3 ≤ 1) ∨
           (x.1 % 3 = 1 ∧ 2 ≤ (x.2 0 + x.1 / 3 + 1) % 3 + (x.2 1 + x.1 / 3) % 3) ∨
           (x.1 % 3 = 2 ∧ (x.2 0 + x.1 / 3 + 2) % 3 + (x.2 1 + x.1 / 3) % 3 ≤ 1 ∧
             2 ≤ (x.2 0 + x.1 / 3) % 3 + (x.2 1 + x.1 / 3 + 1) % 3)) := .rfl

private lemma f3EmptyInvariant_sub_three {δa δb r : ℕ} {s : Fin 2 → ℕ}
    (hr : 3 ≤ r) (hu : f3EmptyInvariant δa δb (r, s)) :
    f3EmptyInvariant δa δb (r - 3, ![s 0 + 1, s 1 + 1]) := by
  rw [f3EmptyInvariant_def] at hu ⊢
  simp only [show r ≠ 0 by omega, ↓reduceIte] at hu
  obtain ⟨hbal, hmod⟩ := hu
  by_cases hr3 : r - 3 = 0
  · simp only [hr3, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hmod with ⟨_, hm⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  · simp only [hr3, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by omega, ?_⟩
    have hdiv : (r - 3) / 3 + 1 = r / 3 := by omega
    have hrm : (r - 3) % 3 = r % 3 := by omega
    rcases hmod with ⟨hm, hsum⟩ | ⟨hm, hsum⟩ | ⟨hm, h1, h2⟩
    · left; exact ⟨by omega, by omega⟩
    · right; left; exact ⟨by omega, by omega⟩
    · right; right; exact ⟨by omega, by omega, by omega⟩

/-- Step preservation for `f3EmptyInvariant` and `f3EmptyReply`: any legal opponent move from an
invariant state is answered by `f3EmptyReply` with a legal move back into the invariant. -/
theorem f3EmptyReply_step {δa δb : ℕ} {u v : ℕ × (Fin 2 → ℕ)}
    (hu : f3EmptyInvariant δa δb u) (huv : EmptyBoardMove 3 u v) :
    EmptyBoardMove 3 v (f3EmptyReply δa δb v) ∧
      f3EmptyInvariant δa δb (f3EmptyReply δa δb v) := by
  rcases u with ⟨r, s⟩
  rw [emptyBoardMove_three_iff] at huv
  rcases eq_or_ne r 0 with rfl | hr0
  · rcases huv with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hv1, hd⟩
    · omega
    · omega
    · rw [f3EmptyInvariant_def] at hu
      simp only [↓reduceIte] at hu
      obtain ⟨hadj, hinv⟩ := f3_reply_adj_and_invariant (f3_adj_of_invariant hu hd)
      rw [f3EmptyReply_def, hv1]
      simp only [↓reduceIte]
      refine ⟨?_, by rw [f3EmptyInvariant_def]; simpa using hinv⟩
      rcases v with ⟨rv, sv⟩
      simp only at hv1 hadj ⊢; subst hv1
      exact emptyBoardMove_three_iff.mpr (.inr (.inr ⟨rfl, rfl, hadj⟩))
  · have hu' := hu
    rw [f3EmptyInvariant_def] at hu
    simp only [hr0, ↓reduceIte] at hu
    obtain ⟨hbal, hmod⟩ := hu
    rcases huv with ⟨_, rfl⟩ | ⟨hr2, rfl⟩ | ⟨h0, -⟩
    · by_cases hr1 : r = 1
      · subst hr1
        have hge : 2 ≤ (s 0 + 1) % 3 + s 1 % 3 := by
          rcases hmod with ⟨hm, _⟩ | ⟨_, hm⟩ | ⟨hm, _⟩ <;> omega
        obtain ⟨hadj, hinv⟩ :=
          f3_reply_adj_and_invariant (v := ![s 0 + 1, s 1]) (by simpa using hge)
        rw [f3EmptyReply_def]; simp only [Nat.sub_self, ↓reduceIte]
        exact ⟨emptyBoardMove_three_iff.mpr (.inr (.inr ⟨rfl, rfl, hadj⟩)),
          by rw [f3EmptyInvariant_def]; simpa using hinv⟩
      · by_cases hr2 : r = 2
        · subst hr2
          have hle : (s 0 + 2) % 3 + s 1 % 3 ≤ 1 := by
            rcases hmod with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hm, _⟩ <;> omega
          rw [f3EmptyReply_def]
          simp only [show (2 - 1 : ℕ) = 1 by decide, Nat.one_ne_zero, ↓reduceIte]
          refine ⟨emptyBoardMove_three_iff.mpr (.inl ⟨by decide, rfl⟩), ?_⟩
          rw [f3EmptyInvariant_def]
          simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
        · have hlt : (![s 0 + 1, s 1] : Fin 2 → ℕ) 1 + δa <
              (![s 0 + 1, s 1] : Fin 2 → ℕ) 0 + δb := by simp; omega
          rw [f3EmptyReply_def]
          simp only [show r - 1 ≠ 0 by omega, show r - 1 ≠ 1 by omega, hlt, ↓reduceIte]
          refine ⟨emptyBoardMove_three_iff.mpr (.inr (.inl ⟨by omega, Prod.ext rfl rfl⟩)), ?_⟩
          rw [show r - 1 - 2 = r - 3 by omega]
          simpa using f3EmptyInvariant_sub_three (by omega) hu'
    · by_cases hr2' : r = 2
      · subst hr2'
        have hge : 2 ≤ s 0 % 3 + (s 1 + 1) % 3 := by
          rcases hmod with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, _, hm⟩ <;> omega
        obtain ⟨hadj, hinv⟩ :=
          f3_reply_adj_and_invariant (v := ![s 0, s 1 + 1]) (by simpa using hge)
        rw [f3EmptyReply_def]; simp only [Nat.sub_self, ↓reduceIte]
        exact ⟨emptyBoardMove_three_iff.mpr (.inr (.inr ⟨rfl, rfl, hadj⟩)),
          by rw [f3EmptyInvariant_def]; simpa using hinv⟩
      · by_cases hr3 : r = 3
        · subst hr3
          have hle : (s 0 + 1) % 3 + (s 1 + 1) % 3 ≤ 1 := by
            rcases hmod with ⟨_, hm⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
          rw [f3EmptyReply_def]
          simp only [show (3 - 2 : ℕ) = 1 by decide, Nat.one_ne_zero, ↓reduceIte]
          refine ⟨emptyBoardMove_three_iff.mpr (.inl ⟨by decide, rfl⟩), ?_⟩
          rw [f3EmptyInvariant_def]
          simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hle
        · have hnlt : ¬ ((![s 0, s 1 + 1] : Fin 2 → ℕ) 1 + δa <
              (![s 0, s 1 + 1] : Fin 2 → ℕ) 0 + δb) := by simp; omega
          rw [f3EmptyReply_def]
          simp only [show r - 2 ≠ 0 by omega, show r - 2 ≠ 1 by omega, hnlt, ↓reduceIte]
          refine ⟨emptyBoardMove_three_iff.mpr (.inl ⟨by omega, Prod.ext rfl rfl⟩), ?_⟩
          rw [show r - 2 - 1 = r - 3 by omega]
          simpa using f3EmptyInvariant_sub_three (by omega) hu'
    · exact (hr0 h0).elim

/-- Explicit constructive second-player strategy for any state `x₀` of `emptyBoardDigraph 3`
satisfying `f3EmptyInvariant δa δb x₀`. -/
def f3EmptyPlayer2StrategyAux (δa δb : ℕ) {x₀ : ℕ × (Fin 2 → ℕ)}
    (hx₀ : f3EmptyInvariant δa δb x₀) :
    Player2Strategy (emptyBoardDigraph 3) x₀ where
  invariant := f3EmptyInvariant δa δb
  init := hx₀
  reply := f3EmptyReply δa δb
  step hu huv := f3EmptyReply_step hu huv

/-- Explicit constructive second-player winning strategy for the Empty Board $F_3$ Black Hole
Zeckendorf game when `n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7`. -/
def f3_emptyBoard_player2Strategy {n : ℕ}
    (hn : n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7) :
    Player2Strategy (emptyBoardDigraph 3) (n, 0) :=
  f3EmptyPlayer2StrategyAux 0 0 <| by
    rw [f3EmptyInvariant_def]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Pi.zero_apply, zero_add, true_and]
      rcases hn with h | h | h | h
      · left; omega
      · right; left; omega
      · right; right; omega
      · right; left; omega

/-- Explicit constructive first-player winning strategy for the Empty Board $F_3$ Black Hole
Zeckendorf game when `n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 8`. -/
def f3_emptyBoard_player1Strategy {n : ℕ}
    (hn : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 8) :
    Player1Strategy (emptyBoardDigraph 3) (n, 0) :=
  if h18 : n % 9 = 1 ∨ n % 9 = 8 then
    { opening := (n - 1, ![1, 0])
      adj_opening := emptyBoardMove_three_iff.mpr (.inl ⟨by omega, by
        refine Prod.ext rfl ?_; ext i; fin_cases i <;> simp⟩)
      continuation := f3EmptyPlayer2StrategyAux 1 0 <| by
        rw [f3EmptyInvariant_def]
        by_cases h1 : n - 1 = 0
        · simp [h1]
        · simp only [h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
          rcases h18 with h | h
          · left; omega
          · right; left; omega }
  else
    { opening := (n - 2, ![0, 1])
      adj_opening := emptyBoardMove_three_iff.mpr (.inr (.inl ⟨by omega, by
        refine Prod.ext rfl ?_; ext i; fin_cases i <;> simp⟩))
      continuation := f3EmptyPlayer2StrategyAux 0 1 <| by
        rw [f3EmptyInvariant_def]
        by_cases h2 : n - 2 = 0
        · simp [h2]
        · simp only [h2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
          rcases hn with h | h | h | h | h
          · exact (h18 (.inl h)).elim
          · left; omega
          · right; left; omega
          · right; left; omega
          · exact (h18 (.inr h)).elim }

/-- Complete modulo-9 characterization of Player 1 wins in the Empty Board $F_3$ Black Hole
Zeckendorf game. -/
theorem f3_emptyBoard_player1Wins_iff (n : ℕ) :
    Player1WinsEmptyBoard 3 n ↔
      n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 8 := by
  have h1 : (n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 8) →
      Player1WinsEmptyBoard 3 n := by
    rintro (h | h | h | h | h)
    · refine (f3_player1Forces_mod9_one h).player1Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun _ ↦ (f3_isPPosition_iff _ _).mpr (by omega), fun h' ↦ Bool.noConfusion h'⟩
    · refine (f3_player1Forces_mod9_two h).player1Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun _ ↦ (f3_isPPosition_iff _ _).mpr (by omega), fun h' ↦ Bool.noConfusion h'⟩
    · refine (f3_player1Forces_mod9_three_six (.inl h)).player1Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun h' ↦ Bool.noConfusion h', fun _ ↦ (f3_isNPosition_iff _ _).mpr (by omega)⟩
    · refine (f3_player1Forces_mod9_three_six (.inr h)).player1Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun h' ↦ Bool.noConfusion h', fun _ ↦ (f3_isNPosition_iff _ _).mpr (by omega)⟩
    · refine (f3_player1Forces_mod9_eight h).player1Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun h' ↦ Bool.noConfusion h', fun _ ↦ (f3_isNPosition_iff _ _).mpr (by omega)⟩
  have h2 : (n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7) → Player2WinsEmptyBoard 3 n := by
    rintro (h | h | h | h)
    · refine (f3_player2Forces_mod9_zero h).player2Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun _ ↦ (f3_isPPosition_iff _ _).mpr (by omega), fun h' ↦ Bool.noConfusion h'⟩
    · refine (f3_player2Forces_mod9_four_seven (.inl h)).player2Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun h' ↦ Bool.noConfusion h', fun _ ↦ (f3_isNPosition_iff _ _).mpr (by omega)⟩
    · refine (f3_player2Forces_mod9_five h).player2Wins fun b s hcase ↦ ?_
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ ↦ (f3_isPPosition_iff _ _).mpr (by omega), fun h' ↦ Bool.noConfusion h'⟩
      · exact ⟨fun h' ↦ Bool.noConfusion h', fun _ ↦ (f3_isNPosition_iff _ _).mpr (by omega)⟩
    · refine (f3_player2Forces_mod9_four_seven (.inr h)).player2Wins fun b s ⟨hb, hs⟩ ↦ ?_
      subst hb hs
      exact ⟨fun h' ↦ Bool.noConfusion h', fun _ ↦ (f3_isNPosition_iff _ _).mpr (by omega)⟩
  refine ⟨fun hw ↦ ?_, h1⟩
  by_contra hnot
  have h0457 : n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 := by omega
  exact (player1WinsEmptyBoard_iff_not_player2Wins 3 n).mp hw (h2 h0457)

/-- Complete modulo-9 characterization of Player 2 wins in the Empty Board $F_3$ Black Hole
Zeckendorf game. -/
theorem f3_emptyBoard_player2Wins_iff (n : ℕ) :
    Player2WinsEmptyBoard 3 n ↔ n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 := by
  rw [← not_iff_not, ← player1WinsEmptyBoard_iff_not_player2Wins, f3_emptyBoard_player1Wins_iff]
  omega

end Papers.arxiv_2409_10981
