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
# Section 5.1, Lemma 5.5, and Appendices A–C: Single-Column and Non-Constructive $F_4$ Setups

This module formalizes the single-column $F_4$ Black Hole Zeckendorf game classifications
(Section 5.1, Appendices A and B) and the non-constructive $b = 1$ N-position lemma (Section 5.2,
Lemma 5.5, Figure 3, and Appendix C) of Cashman, Miller, Shuffleton, and Son, *Black Hole
Zeckendorf Games* (`arXiv:2409.10981`), proved under standard Lean axioms on
`Papers.arxiv_2409_10981.blackHoleDigraph 4`:

1. **$F_4$ move constructors and position-testing helpers**:
   `f4Move_M`, `f4Move_A1`, `f4Move_A2`, `f4Move_S2`, `f4Move_S3`, `f4_isNPosition_of_move`,
   `f4_isPPosition_of_all_adj`, `f4_isPPosition_of_b_zero`, and `f4_isPPosition_zero_one`,
   together with P-position certificates for the five terminal boards.
2. **Appendix A and Theorem 5.1 (`(a, 0, 0)` classification)**:
   explicit base-case game trees for $a \in \{0, 1, 2, 3, 4, 5, 6, 7\}$, the modulo-5 induction
   step, and full P/N characterizations `f4_allInFirst_isPPosition_of_ne_two`,
   `f4_two_zero_zero_isNPosition`, `f4_allInFirst_isPPosition_iff`, and
   `f4_allInFirst_isNPosition_iff`.
3. **Corollary 5.2 (near-first-column families)**:
   `f4_a_zero_one_isPPosition`, `f4_one_zero_two_isPPosition`, `f4_a_zero_two_isNPosition`,
   `f4_a_zero_two_isNPosition_iff`, `f4_a_zero_three_isNPosition`, `f4_a_one_one_isNPosition`,
   and `f4_a_one_two_isNPosition`.
4. **Appendix B and Theorem 5.3 (`(1, 0, c)` and `(0, 0, c)` classifications)**:
   explicit base-case game trees for $c \in \{0, 1, 2, 3, 4, 8\}$ and `(0, 0, 5)`, the modulo-5
   induction step, `f4_one_zero_c_isPPosition_of_ne_three`, `f4_one_zero_c_isPPosition_iff`,
   `f4_allInThird_isNPosition`, `f4_allInThird_isPPosition_iff`, and
   `f4_allInThird_isNPosition_iff`.
5. **Corollary 5.4 (near-third-column families)**:
   `f4_one_one_c_isNPosition`, `f4_two_one_c_isNPosition`, `f4_zero_one_c_isPPosition`,
   `f4_zero_one_c_isPPosition_iff`, `f4_two_zero_c_isNPosition`, and
   `f4_two_zero_c_isNPosition_iff`.
6. **Appendix C and Lemma 5.5 (`(3α + k₁, 1, 4γ + k₃)` N-positions)**:
   all eight Appendix C exception game trees and the non-constructive Figure 3 descent argument
   establishing `f4_bOne_mod3_ne_zero_isNPosition` and `f4_lemma_nck12`.

## Main declarations

* `Papers.arxiv_2409_10981.f4Move_M`, `Papers.arxiv_2409_10981.f4Move_A1`,
  `Papers.arxiv_2409_10981.f4Move_A2`, `Papers.arxiv_2409_10981.f4Move_S2`,
  `Papers.arxiv_2409_10981.f4Move_S3`, `Papers.arxiv_2409_10981.f4_isPPosition_of_all_adj`
* `Papers.arxiv_2409_10981.f4_allInFirst_isPPosition_of_ne_two`,
  `Papers.arxiv_2409_10981.f4_two_zero_zero_isNPosition`,
  `Papers.arxiv_2409_10981.f4_allInFirst_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_allInFirst_isNPosition_iff`
* `Papers.arxiv_2409_10981.f4_a_zero_one_isPPosition`,
  `Papers.arxiv_2409_10981.f4_one_zero_two_isPPosition`,
  `Papers.arxiv_2409_10981.f4_a_zero_two_isNPosition`,
  `Papers.arxiv_2409_10981.f4_a_zero_two_isNPosition_iff`,
  `Papers.arxiv_2409_10981.f4_a_zero_three_isNPosition`,
  `Papers.arxiv_2409_10981.f4_a_one_one_isNPosition`,
  `Papers.arxiv_2409_10981.f4_a_one_two_isNPosition`
* `Papers.arxiv_2409_10981.f4_one_zero_c_isPPosition_of_ne_three`,
  `Papers.arxiv_2409_10981.f4_one_zero_c_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_allInThird_isNPosition`,
  `Papers.arxiv_2409_10981.f4_allInThird_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_allInThird_isNPosition_iff`
* `Papers.arxiv_2409_10981.f4_zero_one_c_isPPosition`,
  `Papers.arxiv_2409_10981.f4_zero_one_c_isPPosition_iff`,
  `Papers.arxiv_2409_10981.f4_two_zero_c_isNPosition`,
  `Papers.arxiv_2409_10981.f4_two_zero_c_isNPosition_iff`,
  `Papers.arxiv_2409_10981.f4_one_one_c_isNPosition`,
  `Papers.arxiv_2409_10981.f4_two_one_c_isNPosition`
* `Papers.arxiv_2409_10981.f4_bOne_mod3_ne_zero_isNPosition`,
  `Papers.arxiv_2409_10981.f4_lemma_nck12`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Appendix A (`\label{bcaseallina}`, lines 1580–1630) & Theorem 5.1 (`\label{thrm: allina}`,
    lines 435–456) — base cases `a = 0, 1, 2, 3, 4, 5, 6, 7`,
    `f4_allInFirst_isPPosition_of_ne_two`, `f4_two_zero_zero_isNPosition`,
    `f4_allInFirst_isPPosition_iff`, `f4_allInFirst_isNPosition_iff`
  * Corollary 5.2 (`\label{coralla}`, lines 458–464) — `f4_a_zero_one_isPPosition`,
    `f4_one_zero_two_isPPosition`, `f4_a_zero_two_isNPosition`, `f4_a_zero_two_isNPosition_iff`,
    `f4_a_zero_three_isNPosition`, `f4_a_one_one_isNPosition`, `f4_a_one_two_isNPosition`
  * Appendix B (`\label{bcaseallinc}`, lines 1631–1678) & Theorem 5.3 (`\label{thrm: allinc}`,
    lines 466–490) — base cases `c = 0, 1, 2, 3, 4, 8`, `f4_zero_zero_five_isPPosition`,
    `f4_one_zero_c_isPPosition_of_ne_three`, `f4_one_zero_c_isPPosition_iff`,
    `f4_allInThird_isNPosition`, `f4_allInThird_isPPosition_iff`, `f4_allInThird_isNPosition_iff`
  * Corollary 5.4 (`\label{corallc}`, lines 491–497) — `f4_one_one_c_isNPosition`,
    `f4_two_one_c_isNPosition`, `f4_zero_one_c_isPPosition`, `f4_zero_one_c_isPPosition_iff`,
    `f4_two_zero_c_isNPosition`, `f4_two_zero_c_isNPosition_iff`
  * Appendix C (`\label{basecasea1c}`, lines 1679–1731) & Lemma 5.5 (`\label{lemma:nck12}`,
    Figure 3 `\label{fig:(3,1,4)}`, lines 503–541) — explicit Appendix C N-positions,
    `f4_bOne_mod3_ne_zero_isNPosition`, `f4_lemma_nck12`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

/-! ### Move constructors and position-testing helpers for the $F_4$ game -/

/-- Merge move `M` in the $F_4$ Black Hole Zeckendorf game:
`(a, b, c) → (a - 2, b + 1, c)` when `2 ≤ a`. -/
theorem f4Move_M {a b c : ℕ} (ha : 2 ≤ a) :
    BlackHoleMove 4 ![a, b, c] ![a - 2, b + 1, c] :=
  blackHoleMove_four_iff.mpr (.inl ⟨ha, rfl⟩)

/-- Add move `A₁` in the $F_4$ Black Hole Zeckendorf game:
`(a, b, c) → (a - 1, b - 1, c + 1)` when `1 ≤ a` and `1 ≤ b`. -/
theorem f4Move_A1 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    BlackHoleMove 4 ![a, b, c] ![a - 1, b - 1, c + 1] :=
  blackHoleMove_four_iff.mpr (.inr (.inl ⟨ha, hb, rfl⟩))

/-- Add move `A₂` in the $F_4$ Black Hole Zeckendorf game:
`(a, b, c) → (a, b - 1, c - 1)` when `1 ≤ b` and `1 ≤ c`. -/
theorem f4Move_A2 {a b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    BlackHoleMove 4 ![a, b, c] ![a, b - 1, c - 1] :=
  blackHoleMove_four_iff.mpr (.inr (.inr (.inl ⟨hb, hc, rfl⟩)))

/-- Split move `S₂` in the $F_4$ Black Hole Zeckendorf game:
`(a, b, c) → (a + 1, b - 2, c + 1)` when `2 ≤ b`. -/
theorem f4Move_S2 {a b c : ℕ} (hb : 2 ≤ b) :
    BlackHoleMove 4 ![a, b, c] ![a + 1, b - 2, c + 1] :=
  blackHoleMove_four_iff.mpr (.inr (.inr (.inr (.inl ⟨hb, rfl⟩))))

/-- Split move `S₃` in the $F_4$ Black Hole Zeckendorf game:
`(a, b, c) → (a + 1, b, c - 2)` when `2 ≤ c`. -/
theorem f4Move_S3 {a b c : ℕ} (hc : 2 ≤ c) :
    BlackHoleMove 4 ![a, b, c] ![a + 1, b, c - 2] :=
  blackHoleMove_four_iff.mpr (.inr (.inr (.inr (.inr ⟨hc, rfl⟩))))

/-- A single legal move to a P-position certifies an N-position in `blackHoleDigraph 4`. -/
theorem f4_isNPosition_of_move {s t : Fin 3 → ℕ} (h : BlackHoleMove 4 s t)
    (ht : (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) t) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) s :=
  Digraph.isNPosition_iff.mpr ⟨t, h, ht⟩

/-- An $F_4$ board `![a, b, c]` is a P-position once every legal move
(`M`, `A₁`, `A₂`, `S₂`, `S₃`) leads to an N-position. -/
theorem f4_isPPosition_of_all_adj {a b c : ℕ}
    (hM : 2 ≤ a → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a - 2, b + 1, c])
    (hA1 : 1 ≤ a → 1 ≤ b → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a - 1, b - 1, c + 1])
    (hA2 : 1 ≤ b → 1 ≤ c → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a, b - 1, c - 1])
    (hS2 : 2 ≤ b → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a + 1, b - 2, c + 1])
    (hS3 : 2 ≤ c → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a + 1, b, c - 2]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, b, c] := by
  rw [Digraph.isPPosition_iff_forall_isNPosition]
  intro s' hs'
  rw [blackHoleDigraph_adj, blackHoleMove_four_iff] at hs'
  rcases hs' with ⟨ha, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨hb, hc, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩
  · exact hM ha
  · exact hA1 ha hb
  · exact hA2 hb hc
  · exact hS2 hb
  · exact hS3 hc

/-- For an $F_4$ board `![a, 0, c]` with empty middle column, checking only `M` and `S₃` suffices
to establish a P-position. -/
theorem f4_isPPosition_of_b_zero {a c : ℕ}
    (hM : 2 ≤ a → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a - 2, 1, c])
    (hS3 : 2 ≤ c → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a + 1, 0, c - 2]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, c] :=
  f4_isPPosition_of_all_adj hM (fun _ hb ↦ by omega) (fun hb _ ↦ by omega)
    (fun hb ↦ by omega) hS3

/-- For an $F_4$ board `![0, 1, c]`, checking only `A₂` and `S₃` suffices to establish a
P-position. -/
theorem f4_isPPosition_zero_one {c : ℕ}
    (hA2 : 1 ≤ c → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![0, 0, c - 1])
    (hS3 : 2 ≤ c → (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![1, 1, c - 2]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 1, c] :=
  f4_isPPosition_of_all_adj (fun ha ↦ by omega) (fun ha _ ↦ by omega) (fun _ hc ↦ hA2 hc)
    (fun hb ↦ by omega) hS3

/-- The terminal board `![0, 0, 0]` is a P-position in the $F_4$ game. -/
theorem f4_zero_zero_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 0, 0] :=
  Digraph.isPPosition_of_isSink (f4_isSink_iff.mpr (.inl rfl))

/-- The terminal board `![1, 0, 0]` is a P-position in the $F_4$ game. -/
theorem f4_one_zero_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, 0] :=
  Digraph.isPPosition_of_isSink (f4_isSink_iff.mpr (.inr (.inl rfl)))

/-- The terminal board `![0, 1, 0]` is a P-position in the $F_4$ game. -/
theorem f4_zero_one_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 1, 0] :=
  Digraph.isPPosition_of_isSink (f4_isSink_iff.mpr (.inr (.inr (.inl rfl))))

/-- The terminal board `![0, 0, 1]` is a P-position in the $F_4$ game. -/
theorem f4_zero_zero_one_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 0, 1] :=
  Digraph.isPPosition_of_isSink (f4_isSink_iff.mpr (.inr (.inr (.inr (.inl rfl)))))

/-- The terminal board `![1, 0, 1]` is a P-position in the $F_4$ game. -/
theorem f4_one_zero_one_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, 1] :=
  Digraph.isPPosition_of_isSink (f4_isSink_iff.mpr (.inr (.inr (.inr (.inr rfl)))))

/-! ### Appendix A and Theorem 5.1: All pieces in the first column `(a, 0, 0)` -/

/-- The board `![2, 0, 0]` is an N-position via `M → ![0, 1, 0]`. -/
theorem f4_two_zero_zero_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![2, 0, 0] :=
  f4_isNPosition_of_move (f4Move_M (by omega)) f4_zero_one_zero_isPPosition

/-- The board `![1, 0, 2]` is a P-position since its unique move is `S₃ → ![2, 0, 0]`. -/
theorem f4_one_zero_two_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, 2] :=
  f4_isPPosition_of_b_zero (fun ha ↦ by omega) (fun _ ↦ f4_two_zero_zero_isNPosition)

/-- The board `![3, 0, 0]` is a P-position via `M → ![1, 1, 0] →[A₁] ![0, 0, 1]`. -/
theorem f4_three_zero_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![3, 0, 0] :=
  f4_isPPosition_of_b_zero
    (fun _ ↦ f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      f4_zero_zero_one_isPPosition)
    (fun hc ↦ by omega)

/-- The board `![4, 0, 0]` is a P-position via `M → ![2, 1, 0] →[A₁] ![1, 0, 1]`. -/
theorem f4_four_zero_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![4, 0, 0] :=
  f4_isPPosition_of_b_zero
    (fun _ ↦ f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      f4_one_zero_one_isPPosition)
    (fun hc ↦ by omega)

/-- Modulo-5 reduction step for first-column setups: if `![a, 0, 0]` is a P-position, then so is
`![a + 5, 0, 0]` via
`M → ![a + 3, 1, 0] →[A₁] ![a + 2, 0, 1] →[M] ![a, 1, 1] →[A₂] ![a, 0, 0]`. -/
theorem f4_allInFirst_add_five_isPPosition {a : ℕ}
    (hP : (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 0]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a + 5, 0, 0] := by
  refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun hc ↦ by omega)
  have h1 : a + 5 - 2 = a + 3 := by omega
  rw [h1]
  refine f4_isNPosition_of_move
    (f4Move_A1 (a := a + 3) (b := 1) (c := 0) (by omega) (by omega)) ?_
  have h2 : a + 3 - 1 = a + 2 := by omega
  rw [h2]
  refine f4_isPPosition_of_b_zero (fun _ ↦ ?_) (fun hc ↦ by omega)
  have h3 : a + 2 - 2 = a := by omega
  rw [h3]
  exact f4_isNPosition_of_move (f4Move_A2 (a := a) (b := 1) (c := 1) (by omega) (by omega)) hP

/-- The board `![5, 0, 0]` is a P-position via
`M → ![3, 1, 0] →[A₁] ![2, 0, 1] →[M] ![0, 1, 1] →[A₂] ![0, 0, 0]`. -/
theorem f4_five_zero_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![5, 0, 0] :=
  f4_allInFirst_add_five_isPPosition f4_zero_zero_zero_isPPosition

/-- The board `![6, 0, 0]` is a P-position via
`M → ![4, 1, 0] →[A₁] ![3, 0, 1] →[M] ![1, 1, 1] →[A₂] ![1, 0, 0]`. -/
theorem f4_six_zero_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![6, 0, 0] :=
  f4_allInFirst_add_five_isPPosition f4_one_zero_zero_isPPosition

/-- The board `![4, 0, 1]` is a P-position via `M → ![2, 1, 1] →[A₁] ![1, 0, 2]`. -/
theorem f4_four_zero_one_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![4, 0, 1] :=
  f4_isPPosition_of_b_zero
    (fun _ ↦ f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      f4_one_zero_two_isPPosition)
    (fun hc ↦ by omega)

/-- The board `![7, 0, 0]` is a P-position via `M → ![5, 1, 0] →[A₁] ![4, 0, 1]`. -/
theorem f4_seven_zero_zero_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![7, 0, 0] :=
  f4_isPPosition_of_b_zero
    (fun _ ↦ f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      f4_four_zero_one_isPPosition)
    (fun hc ↦ by omega)

/-- For every `a ≠ 2`, the single-column setup `![a, 0, 0]` is a P-position in the $F_4$ game. -/
theorem f4_allInFirst_isPPosition_of_ne_two {a : ℕ} (ha : a ≠ 2) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 0] := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    match a with
    | 0 => exact f4_zero_zero_zero_isPPosition
    | 1 => exact f4_one_zero_zero_isPPosition
    | 2 => exact absurd rfl ha
    | 3 => exact f4_three_zero_zero_isPPosition
    | 4 => exact f4_four_zero_zero_isPPosition
    | 5 => exact f4_five_zero_zero_isPPosition
    | 6 => exact f4_six_zero_zero_isPPosition
    | 7 => exact f4_seven_zero_zero_isPPosition
    | n + 8 =>
      have hprev := ih (n + 3) (by omega) (by omega)
      simpa [Nat.add_assoc] using f4_allInFirst_add_five_isPPosition hprev

/-- Complete P-position characterization for first-column $F_4$ setups: `![a, 0, 0]` is a
P-position if and only if `a ≠ 2`. -/
theorem f4_allInFirst_isPPosition_iff (a : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 0] ↔
      a ≠ 2 := by
  refine ⟨fun hP h2 ↦ ?_, f4_allInFirst_isPPosition_of_ne_two⟩
  subst h2
  exact Digraph.isNPosition_iff_not_isPPosition.mp f4_two_zero_zero_isNPosition hP

/-- Complete N-position characterization for first-column $F_4$ setups: `![a, 0, 0]` is an
N-position if and only if `a = 2`. -/
theorem f4_allInFirst_isNPosition_iff (a : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 0] ↔
      a = 2 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, f4_allInFirst_isPPosition_iff, not_not]

/-! ### Corollary 5.2: Families derived from `(a, 0, 0)` -/

/-- Every setup `![a, 0, 1]` is a P-position in the $F_4$ game. -/
theorem f4_a_zero_one_isPPosition (a : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 1] := by
  refine f4_isPPosition_of_b_zero (fun ha ↦ ?_) (fun hc ↦ by omega)
  by_cases ha4 : a = 4
  · subst ha4
    exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) f4_one_zero_two_isPPosition
  · exact f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
      (f4_allInFirst_isPPosition_of_ne_two (by omega))

/-- Every setup `![a, 0, 2]` with `a ≠ 1` is an N-position via `S₃ → ![a + 1, 0, 0]`. -/
theorem f4_a_zero_two_isNPosition {a : ℕ} (ha : a ≠ 1) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 2] :=
  f4_isNPosition_of_move (f4Move_S3 (by omega))
    (f4_allInFirst_isPPosition_of_ne_two (by omega))

/-- Complete N-position characterization for `![a, 0, 2]`: it is an N-position if and only if
`a ≠ 1`. -/
theorem f4_a_zero_two_isNPosition_iff (a : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 2] ↔
      a ≠ 1 := by
  refine ⟨fun hN h1 ↦ ?_, f4_a_zero_two_isNPosition⟩
  subst h1
  exact Digraph.isNPosition_iff_not_isPPosition.mp hN f4_one_zero_two_isPPosition

/-- Every setup `![a, 0, 3]` is an N-position via `S₃ → ![a + 1, 0, 1]`. -/
theorem f4_a_zero_three_isNPosition (a : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 0, 3] :=
  f4_isNPosition_of_move (f4Move_S3 (by omega)) (f4_a_zero_one_isPPosition (a + 1))

/-- Every setup `![a, 1, 1]` is an N-position (`A₁ → ![1, 0, 2]` if `a = 2`, else
`A₂ → ![a, 0, 0]`). -/
theorem f4_a_one_one_isNPosition (a : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 1, 1] := by
  by_cases ha2 : a = 2
  · subst ha2
    exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) f4_one_zero_two_isPPosition
  · exact f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
      (f4_allInFirst_isPPosition_of_ne_two ha2)

/-- Every setup `![a, 1, 2]` is an N-position via `A₂ → ![a, 0, 1]`. -/
theorem f4_a_one_two_isNPosition (a : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 1, 2] :=
  f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) (f4_a_zero_one_isPPosition a)

/-! ### Appendix B and Theorem 5.3: Setups `(1, 0, c)` and `(0, 0, c)` -/

/-- The board `![1, 0, 3]` is an N-position via `S₃ → ![2, 0, 1]`. -/
theorem f4_one_zero_three_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, 3] :=
  f4_isNPosition_of_move (f4Move_S3 (by omega)) (f4_a_zero_one_isPPosition 2)

/-- The board `![0, 0, 5]` is a P-position since its unique move is `S₃ → ![1, 0, 3]`. -/
theorem f4_zero_zero_five_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 0, 5] :=
  f4_isPPosition_of_b_zero (fun ha ↦ by omega) (fun _ ↦ f4_one_zero_three_isNPosition)

/-- The board `![1, 0, 4]` is a P-position via `S₃ → ![2, 0, 2] →[S₃] ![3, 0, 0]`. -/
theorem f4_one_zero_four_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, 4] :=
  f4_isPPosition_of_b_zero (fun ha ↦ by omega)
    (fun _ ↦ f4_isNPosition_of_move (f4Move_S3 (by omega)) f4_three_zero_zero_isPPosition)

/-- The board `![3, 0, 4]` is a P-position: `M → ![1, 1, 4] →[A₁] ![0, 0, 5]` and
`S₃ → ![4, 0, 2] →[S₃] ![5, 0, 0]`. -/
theorem f4_three_zero_four_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![3, 0, 4] :=
  f4_isPPosition_of_b_zero
    (fun _ ↦ f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      f4_zero_zero_five_isPPosition)
    (fun _ ↦ f4_isNPosition_of_move (f4Move_S3 (by omega)) f4_five_zero_zero_isPPosition)

/-- The board `![1, 0, 8]` is a P-position via `S₃ → ![2, 0, 6] →[S₃] ![3, 0, 4]`. -/
theorem f4_one_zero_eight_isPPosition :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, 8] :=
  f4_isPPosition_of_b_zero (fun ha ↦ by omega)
    (fun _ ↦ f4_isNPosition_of_move (f4Move_S3 (by omega)) f4_three_zero_four_isPPosition)

/-- Modulo-5 reduction step for `![1, 0, c]`: if `![1, 0, c]` is a P-position, then so is
`![1, 0, c + 5]` via `S₃ → ![2, 0, c + 3] →[M] ![0, 1, c + 3]`. -/
theorem f4_one_zero_add_five_isPPosition {c : ℕ}
    (hP : (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, c]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, c + 5] := by
  refine f4_isPPosition_of_b_zero (fun ha ↦ by omega) (fun _ ↦ ?_)
  have hc3 : c + 5 - 2 = c + 3 := by omega
  rw [hc3]
  refine f4_isNPosition_of_move (f4Move_M (a := 2) (b := 0) (c := c + 3) (by omega)) ?_
  refine f4_isPPosition_zero_one (fun _ ↦ ?_) (fun _ ↦ ?_)
  · have hc2 : c + 3 - 1 = c + 2 := by omega
    rw [hc2]
    exact f4_isNPosition_of_move (f4Move_S3 (a := 0) (b := 0) (c := c + 2) (by omega))
      (by simpa [show c + 2 - 2 = c by omega] using hP)
  · have hc1 : c + 3 - 2 = c + 1 := by omega
    rw [hc1]
    exact f4_isNPosition_of_move (f4Move_A2 (a := 1) (b := 1) (c := c + 1) (by omega) (by omega))
      (by simpa [show c + 1 - 1 = c by omega] using hP)

/-- For every `c ≠ 3`, the setup `![1, 0, c]` is a P-position in the $F_4$ game. -/
theorem f4_one_zero_c_isPPosition_of_ne_three {c : ℕ} (hc : c ≠ 3) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, c] := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    match c with
    | 0 => exact f4_one_zero_zero_isPPosition
    | 1 => exact f4_one_zero_one_isPPosition
    | 2 => exact f4_one_zero_two_isPPosition
    | 3 => exact absurd rfl hc
    | 4 => exact f4_one_zero_four_isPPosition
    | 5 => exact f4_one_zero_add_five_isPPosition f4_one_zero_zero_isPPosition
    | 6 => exact f4_one_zero_add_five_isPPosition f4_one_zero_one_isPPosition
    | 7 => exact f4_one_zero_add_five_isPPosition f4_one_zero_two_isPPosition
    | 8 => exact f4_one_zero_eight_isPPosition
    | n + 9 =>
      have hprev := ih (n + 4) (by omega) (by omega)
      simpa [Nat.add_assoc] using f4_one_zero_add_five_isPPosition hprev

/-- Complete P-position characterization for `![1, 0, c]`: it is a P-position if and only if
`c ≠ 3`. -/
theorem f4_one_zero_c_isPPosition_iff (c : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 0, c] ↔
      c ≠ 3 := by
  refine ⟨fun hP h3 ↦ ?_, f4_one_zero_c_isPPosition_of_ne_three⟩
  subst h3
  exact Digraph.isNPosition_iff_not_isPPosition.mp f4_one_zero_three_isNPosition hP

/-- For every `c ∉ {0, 1, 5}`, the third-column setup `![0, 0, c]` is an N-position via
`S₃ → ![1, 0, c - 2]`. -/
theorem f4_allInThird_isNPosition {c : ℕ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc5 : c ≠ 5) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 0, c] :=
  f4_isNPosition_of_move (f4Move_S3 (by omega))
    (f4_one_zero_c_isPPosition_of_ne_three (by omega))

/-- Complete P-position characterization for third-column $F_4$ setups: `![0, 0, c]` is a
P-position if and only if `c = 0 ∨ c = 1 ∨ c = 5`. -/
theorem f4_allInThird_isPPosition_iff (c : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 0, c] ↔
      c = 0 ∨ c = 1 ∨ c = 5 := by
  constructor
  · intro hP
    by_contra hnot
    push Not at hnot
    obtain ⟨hc0, hc1, hc5⟩ := hnot
    exact Digraph.isNPosition_iff_not_isPPosition.mp
      (f4_allInThird_isNPosition hc0 hc1 hc5) hP
  · rintro (rfl | rfl | rfl)
    · exact f4_zero_zero_zero_isPPosition
    · exact f4_zero_zero_one_isPPosition
    · exact f4_zero_zero_five_isPPosition

/-- Complete N-position characterization for third-column $F_4$ setups: `![0, 0, c]` is an
N-position if and only if `c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 5`. -/
theorem f4_allInThird_isNPosition_iff (c : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 0, c] ↔
      c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 5 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, f4_allInThird_isPPosition_iff]
  omega

/-! ### Corollary 5.4: Families derived from `(1, 0, c)` and `(0, 0, c)` -/

/-- Every setup `![1, 1, c]` is an N-position (`A₁ → ![0, 0, 1]` for `c = 0`, `A₁ → ![0, 0, 5]`
for `c = 4`, and `A₂ → ![1, 0, c - 1]` otherwise). -/
theorem f4_one_one_c_isNPosition (c : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 1, c] := by
  by_cases hc0 : c = 0
  · subst hc0
    exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) f4_zero_zero_one_isPPosition
  · by_cases hc4 : c = 4
    · subst hc4
      exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) f4_zero_zero_five_isPPosition
    · exact f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
        (f4_one_zero_c_isPPosition_of_ne_three (by omega))

/-- Every setup `![2, 1, c]` is an N-position (`A₂ → ![2, 0, 1]` for `c = 2`, and
`A₁ → ![1, 0, c + 1]` otherwise). -/
theorem f4_two_one_c_isNPosition (c : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![2, 1, c] := by
  by_cases hc2 : c = 2
  · subst hc2
    exact f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) (f4_a_zero_one_isPPosition 2)
  · exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      (f4_one_zero_c_isPPosition_of_ne_three (by omega))

/-- For every `c ∉ {1, 2, 6}`, the setup `![0, 1, c]` is a P-position in the $F_4$ game. -/
theorem f4_zero_one_c_isPPosition {c : ℕ} (hc1 : c ≠ 1) (hc2 : c ≠ 2) (hc6 : c ≠ 6) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 1, c] :=
  f4_isPPosition_zero_one
    (fun hc ↦ f4_allInThird_isNPosition (by omega) (by omega) (by omega))
    (fun _ ↦ f4_one_one_c_isNPosition (c - 2))

/-- Complete P-position characterization for `![0, 1, c]`: it is a P-position if and only if
`c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 6`. -/
theorem f4_zero_one_c_isPPosition_iff (c : ℕ) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![0, 1, c] ↔
      c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 6 := by
  refine ⟨fun hP ↦ ?_, fun ⟨h1, h2, h6⟩ ↦ f4_zero_one_c_isPPosition h1 h2 h6⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact Digraph.isNPosition_iff_not_isPPosition.mp
      (f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) f4_zero_zero_zero_isPPosition) hP
  · rintro rfl
    exact Digraph.isNPosition_iff_not_isPPosition.mp
      (f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) f4_zero_zero_one_isPPosition) hP
  · rintro rfl
    exact Digraph.isNPosition_iff_not_isPPosition.mp
      (f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) f4_zero_zero_five_isPPosition) hP

/-- For every `c ≠ 1`, the setup `![2, 0, c]` is an N-position (`S₃ → ![3, 0, 0]` for `c = 2`,
`S₃ → ![3, 0, 4]` for `c = 6`, and `M → ![0, 1, c]` otherwise). -/
theorem f4_two_zero_c_isNPosition {c : ℕ} (hc : c ≠ 1) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![2, 0, c] := by
  by_cases hc2 : c = 2
  · subst hc2
    exact f4_isNPosition_of_move (f4Move_S3 (by omega)) f4_three_zero_zero_isPPosition
  · by_cases hc6 : c = 6
    · subst hc6
      exact f4_isNPosition_of_move (f4Move_S3 (by omega)) f4_three_zero_four_isPPosition
    · exact f4_isNPosition_of_move (f4Move_M (by omega)) (f4_zero_one_c_isPPosition hc hc2 hc6)

/-- Complete N-position characterization for `![2, 0, c]`: it is an N-position if and only if
`c ≠ 1`. -/
theorem f4_two_zero_c_isNPosition_iff (c : ℕ) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![2, 0, c] ↔
      c ≠ 1 := by
  refine ⟨fun hN h1 ↦ ?_, f4_two_zero_c_isNPosition⟩
  subst h1
  exact Digraph.isNPosition_iff_not_isPPosition.mp hN (f4_a_zero_one_isPPosition 2)

/-! ### Appendix C and Lemma 5.5: Non-constructive N-position theorem for `(a, 1, c)` (`3 ∤ a`) -/

/-- The board `![1, 1, 4]` is an N-position via `A₁ → ![0, 0, 5]`. -/
theorem f4_one_one_four_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![1, 1, 4] :=
  f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) f4_zero_zero_five_isPPosition

/-- The board `![4, 1, 3]` is an N-position via `A₁ → ![3, 0, 4]`. -/
theorem f4_four_one_three_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![4, 1, 3] :=
  f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) f4_three_zero_four_isPPosition

/-- The board `![7, 1, 2]` is an N-position via `A₂ → ![7, 0, 1]`. -/
theorem f4_seven_one_two_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![7, 1, 2] :=
  f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) (f4_a_zero_one_isPPosition 7)

/-- The board `![10, 1, 1]` is an N-position via `A₂ → ![10, 0, 0]`. -/
theorem f4_ten_one_one_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![10, 1, 1] :=
  f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
    (f4_allInFirst_isPPosition_of_ne_two (by omega))

/-- The board `![13, 1, 0]` is an N-position via `A₁ → ![12, 0, 1]`. -/
theorem f4_thirteen_one_zero_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![13, 1, 0] :=
  f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) (f4_a_zero_one_isPPosition 12)

/-- The board `![2, 1, 2]` is an N-position via `A₂ → ![2, 0, 1]`. -/
theorem f4_two_one_two_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![2, 1, 2] :=
  f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) (f4_a_zero_one_isPPosition 2)

/-- The board `![5, 1, 1]` is an N-position via `A₂ → ![5, 0, 0]`. -/
theorem f4_five_one_one_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![5, 1, 1] :=
  f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega)) f4_five_zero_zero_isPPosition

/-- The board `![8, 1, 0]` is an N-position via `A₁ → ![7, 0, 1]`. -/
theorem f4_eight_one_zero_isNPosition :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![8, 1, 0] :=
  f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega)) (f4_a_zero_one_isPPosition 7)

/-- Single non-constructive descent step along `A₁` and `M`: if `![a, 1, c]` is a P-position with
`3 ≤ a` and `1 ≤ c`, then `![a - 3, 1, c + 1]` must also be a P-position because the alternative
`S₃` reply from `![a - 1, 0, c + 1]` is `![a, 0, c - 1]`, already an N-position via `A₂`. -/
private lemma f4_bOne_step_isPPosition {a c : ℕ} (ha : 3 ≤ a) (hc : 1 ≤ c)
    (hP : (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 1, c]) :
    (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4)
      ![a - 3, 1, c + 1] := by
  have hall := Digraph.isPPosition_iff_forall_isNPosition.mp hP
  have hA2_N := hall ![a, 0, c - 1] (f4Move_A2 (by omega) hc)
  have hA1_N := hall ![a - 1, 0, c + 1] (f4Move_A1 (by omega) (by omega))
  obtain ⟨s', hs'move, hs'P⟩ := Digraph.isNPosition_iff.mp hA1_N
  rw [blackHoleDigraph_adj, blackHoleMove_four_iff] at hs'move
  rcases hs'move with ⟨_, rfl⟩ | ⟨_, hb, -⟩ | ⟨hb, _, -⟩ | ⟨hb, -⟩ | ⟨_, rfl⟩
  · simpa [show a - 1 - 2 = a - 3 by omega] using hs'P
  · omega
  · omega
  · omega
  · have hcontra : ![a - 1 + 1, 0, c + 1 - 2] = ![a, 0, c - 1] := by
      rw [show a - 1 + 1 = a by omega, show c + 1 - 2 = c - 1 by omega]
    rw [hcontra] at hs'P
    exact (Digraph.isNPosition_iff_not_isPPosition.mp hA2_N hs'P).elim

/-- Iterated non-constructive descent: if `![3 * α + k, 1, c]` is a P-position with `1 ≤ c`, then
after `α` rounds `![k, 1, c + α]` is also a P-position. -/
private lemma f4_bOne_iter_isPPosition :
    ∀ (α k c : ℕ), 1 ≤ c →
      (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![3 * α + k, 1, c] →
      (blackHoleDigraph 4).IsPPosition (blackHoleDigraph_wellFounded_flip 4) ![k, 1, c + α]
  | 0, k, c, _, hP => by simpa using hP
  | α + 1, k, c, hc, hP => by
    have hstep := f4_bOne_step_isPPosition (a := 3 * (α + 1) + k) (c := c) (by omega) hc hP
    rw [show 3 * (α + 1) + k - 3 = 3 * α + k by omega] at hstep
    have hiter := f4_bOne_iter_isPPosition α k (c + 1) (by omega) hstep
    rwa [show c + 1 + α = c + (α + 1) by omega] at hiter

/-- For every `a, c : ℕ` with `a % 3 ≠ 0`, the board `![a, 1, c]` is an N-position in the $F_4$
game. -/
theorem f4_bOne_mod3_ne_zero_isNPosition {a c : ℕ} (ha : a % 3 ≠ 0) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4) ![a, 1, c] := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
      (f4_a_zero_one_isPPosition (a - 1))
  · rw [Digraph.isNPosition_iff_not_isPPosition]
    intro hP
    have haeq : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
    rw [← haeq] at hP
    have hbase := f4_bOne_iter_isPPosition (a / 3) (a % 3) c hc hP
    have hmod : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · rw [h1] at hbase
      exact Digraph.isNPosition_iff_not_isPPosition.mp
        (f4_one_one_c_isNPosition (c + a / 3)) hbase
    · rw [h2] at hbase
      exact Digraph.isNPosition_iff_not_isPPosition.mp
        (f4_two_one_c_isNPosition (c + a / 3)) hbase

/-- For all `α, γ, k₁, k₃ : ℕ` with `1 ≤ k₁ ≤ 2` and `k₃ ≤ 3`, the board
`![3 * α + k₁, 1, 4 * γ + k₃]` is an N-position in the $F_4$ game. -/
theorem f4_lemma_nck12 {α γ k₁ k₃ : ℕ} (hk₁_lo : 1 ≤ k₁) (hk₁_hi : k₁ ≤ 2) (hk₃ : k₃ ≤ 3) :
    (blackHoleDigraph 4).IsNPosition (blackHoleDigraph_wellFounded_flip 4)
      ![3 * α + k₁, 1, 4 * γ + k₃] := by
  have hk1 : k₁ = 1 ∨ k₁ = 2 := by omega
  rcases hk1 with rfl | rfl
  · by_cases hexc : 4 * γ + α + k₃ = 4
    · have hcases :
          (γ = 1 ∧ α = 0 ∧ k₃ = 0) ∨ (γ = 0 ∧ α = 1 ∧ k₃ = 3) ∨
          (γ = 0 ∧ α = 2 ∧ k₃ = 2) ∨ (γ = 0 ∧ α = 3 ∧ k₃ = 1) ∨
          (γ = 0 ∧ α = 4 ∧ k₃ = 0) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact f4_one_one_four_isNPosition
      · exact f4_four_one_three_isNPosition
      · exact f4_seven_one_two_isNPosition
      · exact f4_ten_one_one_isNPosition
      · exact f4_thirteen_one_zero_isNPosition
    · by_cases hc0 : 4 * γ + k₃ = 0
      · rw [hc0]
        exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
          (f4_a_zero_one_isPPosition (3 * α + 1 - 1))
      · rw [Digraph.isNPosition_iff_not_isPPosition]
        intro hP
        have hbase := f4_bOne_iter_isPPosition α 1 (4 * γ + k₃) (by omega) hP
        exact Digraph.isNPosition_iff_not_isPPosition.mp
          (f4_isNPosition_of_move (f4Move_A2 (by omega) (by omega))
            (f4_one_zero_c_isPPosition_of_ne_three (by omega))) hbase
  · by_cases hexc : 4 * γ + α + k₃ = 2
    · have hcases :
          (γ = 0 ∧ α = 0 ∧ k₃ = 2) ∨ (γ = 0 ∧ α = 1 ∧ k₃ = 1) ∨
          (γ = 0 ∧ α = 2 ∧ k₃ = 0) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact f4_two_one_two_isNPosition
      · exact f4_five_one_one_isNPosition
      · exact f4_eight_one_zero_isNPosition
    · by_cases hc0 : 4 * γ + k₃ = 0
      · rw [hc0]
        exact f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
          (f4_a_zero_one_isPPosition (3 * α + 2 - 1))
      · rw [Digraph.isNPosition_iff_not_isPPosition]
        intro hP
        have hbase := f4_bOne_iter_isPPosition α 2 (4 * γ + k₃) (by omega) hP
        exact Digraph.isNPosition_iff_not_isPPosition.mp
          (f4_isNPosition_of_move (f4Move_A1 (by omega) (by omega))
            (f4_one_zero_c_isPPosition_of_ne_three (by omega))) hbase

end Papers.arxiv_2409_10981
