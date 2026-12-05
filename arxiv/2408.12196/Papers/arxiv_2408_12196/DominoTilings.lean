module

/- Source paper attribution (adapted work):
   Adapted from: László Németh and László Szalay, "Explicit solution of system of two
   higher-order recurrences", arXiv:2408.12196v1 (2024-08-22), https://arxiv.org/abs/2408.12196v1.
   Copyright (c) 2024 László Németh and László Szalay, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.BoardTiling.Circular
public import Papers.arxiv_2408_12196.Defs

/-!
# Square-and-Domino and Black-and-White Domino Tilings (Section 3)

This module formalizes the combinatorial board-tiling models of Section 3 of László Németh and
László Szalay, *Explicit solution of system of two higher-order recurrences*
(`arXiv:2408.12196`), staged in `Recu_2xn_sys_arxiv.tex`:

1. **Colored square-and-domino tilings** of a `(1 × n)`-board using `a` square colors and `b`
   domino colors (`Finpartition.squareDominoTilings`, `Finpartition.squareDominoCount`),
   satisfying the binary recurrence `u (n + 2) = a * u (n + 1) + b * u n` with `u 0 = 1`,
   `u 1 = a`, and specializing at `a = b = 1` to `Nat.fib (n + 1)`.
2. **Black-and-white domino tilings** of a `(1 × n)`-board with tile lengths `1, ..., k` where a
   black domino never follows a white domino (`Finpartition.DominoColor`,
   `Finpartition.IsNoBlackAfterWhite`, `Finpartition.bwDominoTilings`), partitioned by final
   color into `Finpartition.bwTilingBlack` (`a_{n,k}`) and `Finpartition.bwTilingWhite`
   (`b_{n,k}`) summing to `Finpartition.bwTilingTotal` (`t_{n,k}`), together with the coupled
   recurrence system, initial values, stabilization for `n < k`, and identification of
   `bwTilingBlack n k` with the $k$-generalized Fibonacci sequence `Finpartition.kFib k n`.

## Main declarations

* `Finpartition.squareDominoTilings`, `Finpartition.squareDominoTilings_def`,
  `Finpartition.mem_squareDominoTilings`, `Finpartition.squareDominoTilings_zero`,
  `Finpartition.squareDominoCount`, `Finpartition.squareDominoCount_def`,
  `Finpartition.squareDominoCount_zero`, `Finpartition.squareDominoCount_one`,
  `Finpartition.squareDominoCount_add_two`, `Finpartition.squareDominoCount_one_one_eq_fib`:
  `(a, b)`-colored square-and-domino tilings of `[n]` and their recurrence.
* `Finpartition.DominoColor`, `Finpartition.IsNoBlackAfterWhite`,
  `Finpartition.isNoBlackAfterWhite_def`, `Finpartition.isNoBlackAfterWhite_iff`,
  `Finpartition.instDecidablePredIsNoBlackAfterWhite`,
  `Finpartition.isNoBlackAfterWhite_iff_forall_lt`,
  `Finpartition.isNoBlackAfterWhite_cons_iff`,
  `Finpartition.isNoBlackAfterWhite_concat_iff`:
  domino colors and the no-black-after-white adjacency constraint.
* `Finpartition.bwDominoTilings`, `Finpartition.bwDominoTilings_def`,
  `Finpartition.mem_bwDominoTilings`, `Finpartition.bwDominoTilings_zero`,
  `Finpartition.map_len_mem_boardWords_of_mem_bwDominoTilings`,
  `Finpartition.card_bwDominoTilings_filter_map_eq`,
  `Finpartition.card_bwDominoTilings_eq_sum_boardWords`,
  `Finpartition.card_bwDominoTilings_map_boardTilings`:
  black-and-white domino tilings and their projection onto `Finpartition.boardWords` and
  `Finpartition.boardTilings`.
* `Finpartition.bwTilingTotal`, `Finpartition.bwTilingTotal_def`,
  `Finpartition.bwTilingBlack`, `Finpartition.bwTilingBlack_def`,
  `Finpartition.bwTilingWhite`, `Finpartition.bwTilingWhite_def`,
  `Finpartition.bwTilingTotal_eq_add`:
  total, black-ending, and white-ending tiling counts.
* `Finpartition.bwTilingBlack_eq_sum_min`, `Finpartition.bwTilingBlack_eq_sum`,
  `Finpartition.bwTilingWhite_eq_sum_min`, `Finpartition.bwTilingWhite_eq_sum`,
  `Finpartition.bwTilingBlack_zero`, `Finpartition.bwTilingWhite_zero`,
  `Finpartition.bwTilingTotal_zero`, `Finpartition.bwTilingBlack_one`,
  `Finpartition.bwTilingWhite_one`, `Finpartition.bwTilingTotal_one`,
  `Finpartition.bwTilingBlack_two`, `Finpartition.bwTilingWhite_two`,
  `Finpartition.bwTilingTotal_two`, `Finpartition.bwTilingBlack_three`,
  `Finpartition.bwTilingWhite_three`, `Finpartition.bwTilingTotal_three`,
  `Finpartition.bwTilingBlack_eq_pred_of_lt`, `Finpartition.bwTilingWhite_eq_pred_of_lt`,
  `Finpartition.bwTilingTotal_eq_pred_of_lt`:
  coupled recurrence system, initial values, and stabilization for `n < k`.
* `Finpartition.kFib`, `Finpartition.kFib_def`, `Finpartition.kFib_zero`,
  `Finpartition.kFib_eq_sum_min`, `Finpartition.kFib_eq_sum`,
  `Finpartition.bwTilingBlack_eq_kFib`, `Finpartition.kFib_zero_eq`,
  `Finpartition.kFib_one_eq_one`, `Finpartition.kFib_two_eq_fib`,
  `Finpartition.bwTilingBlack_one_right`, `Finpartition.bwTilingWhite_one_right`,
  `Finpartition.bwTilingTotal_one_right`, `Finpartition.bwTilingBlack_two_right`:
  $k$-generalized Fibonacci sequence and specializations.
* `Finpartition.not_bwTilingWhite_one_eq_zero`,
  `Finpartition.bwTilingBlack_zero_zero_ne_zero`,
  `Finpartition.bwTilingBlack_two_one_ne_two`, `Finpartition.bwTilingBlack_two_two_ne_three`:
  counterexamples witnessing the typographical errata in Section 3.1 and Remark 2.

## Source correspondence

* `eq:u` (Section 3): `Finpartition.squareDominoTilings`, `Finpartition.squareDominoCount`,
  `Finpartition.squareDominoCount_zero`, `Finpartition.squareDominoCount_one`,
  `Finpartition.squareDominoCount_add_two`, `Finpartition.squareDominoCount_one_one_eq_fib`.
* `subsec:tiling` (Section 3.1): `Finpartition.DominoColor`, `Finpartition.IsNoBlackAfterWhite`,
  `Finpartition.bwDominoTilings`, `Finpartition.bwTilingTotal`, `Finpartition.bwTilingBlack`,
  `Finpartition.bwTilingWhite`, `Finpartition.bwTilingTotal_eq_add`.
* `eqsys:example` (Section 3.1): `Finpartition.bwTilingBlack_eq_sum_min`,
  `Finpartition.bwTilingBlack_eq_sum`, `Finpartition.bwTilingWhite_eq_sum_min`,
  `Finpartition.bwTilingWhite_eq_sum`.
* Section 3.1 initial values and stabilization: `Finpartition.bwTilingBlack_zero`,
  `Finpartition.bwTilingWhite_zero`, `Finpartition.bwTilingTotal_zero`,
  `Finpartition.bwTilingBlack_one`, `Finpartition.bwTilingWhite_one`,
  `Finpartition.bwTilingTotal_one`, `Finpartition.bwTilingBlack_two`,
  `Finpartition.bwTilingWhite_two`, `Finpartition.bwTilingTotal_two`,
  `Finpartition.bwTilingBlack_three`, `Finpartition.bwTilingWhite_three`,
  `Finpartition.bwTilingTotal_three`, `Finpartition.bwTilingBlack_eq_pred_of_lt`,
  `Finpartition.bwTilingWhite_eq_pred_of_lt`, `Finpartition.bwTilingTotal_eq_pred_of_lt`.
* Section 3.1, Remark 2: `Finpartition.kFib`, `Finpartition.bwTilingBlack_eq_kFib`,
  `Finpartition.kFib_one_eq_one`, `Finpartition.kFib_two_eq_fib`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2408_12196

namespace Finpartition

open _root_.Finpartition

/-! ### Colored Square-and-Domino Tilings (Section 3) -/

section SquareDomino

private lemma squareDominoLen_pos (a b : ℕ) (i : Fin a ⊕ Fin b) :
    0 < Sum.elim (fun _ : Fin a ↦ 1) (fun _ : Fin b ↦ 2) i := by
  cases i <;> exact Nat.succ_pos _

/-- The finite set of `(1 × n)`-board tilings using squares of `a` colors and dominoes of `b`
colors, represented as typed metatile words over `Fin a ⊕ Fin b`. -/
def squareDominoTilings (a b n : ℕ) : Finset (List (Fin a ⊕ Fin b)) :=
  typedBoardWords (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)) n

/-- Definitional unfolding of `Finpartition.squareDominoTilings`. -/
theorem squareDominoTilings_def (a b n : ℕ) :
    squareDominoTilings a b n = typedBoardWords (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)) n := rfl

/-- Membership characterization for `Finpartition.squareDominoTilings`. -/
@[simp, grind =]
theorem mem_squareDominoTilings {a b n : ℕ} {w : List (Fin a ⊕ Fin b)} :
    w ∈ squareDominoTilings a b n ↔
      (w.map (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))).sum = n :=
  mem_typedBoardWords (squareDominoLen_pos a b)

/-- The empty board has only the empty square-and-domino tiling `[]`. -/
@[simp]
theorem squareDominoTilings_zero (a b : ℕ) : squareDominoTilings a b 0 = {[]} :=
  typedBoardWords_zero _

/-- The number `u_n` of `(1 × n)`-board tilings using `a`-colored unit squares and `b`-colored
dominoes. -/
def squareDominoCount (a b n : ℕ) : ℕ :=
  #(squareDominoTilings a b n)

/-- Definitional unfolding of `Finpartition.squareDominoCount`. -/
theorem squareDominoCount_def (a b n : ℕ) :
    squareDominoCount a b n = #(squareDominoTilings a b n) := rfl

private lemma squareDominoCount_eq_typedBoardCount (a b n : ℕ) :
    squareDominoCount a b n =
      typedBoardCount (Sum.elim (fun _ : Fin a ↦ 1) (fun _ : Fin b ↦ 2)) n :=
  (typedBoardCount_ofNat _ n).symm

private lemma typedBoardCount_squareDomino_recurrence (a b : ℕ) (m : ℤ) :
    typedBoardCount (Sum.elim (fun _ : Fin a ↦ 1) (fun _ : Fin b ↦ 2)) m =
      (if m = 0 then 1 else 0) +
        a * typedBoardCount (Sum.elim (fun _ : Fin a ↦ 1) (fun _ : Fin b ↦ 2)) (m - 1) +
        b * typedBoardCount (Sum.elim (fun _ : Fin a ↦ 1) (fun _ : Fin b ↦ 2)) (m - 2) := by
  have hrec := typedBoardCount_recurrence (squareDominoLen_pos a b) m
  rw [Fintype.sum_sum_type] at hrec
  simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_one, Nat.cast_ofNat, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hrec
  omega

/-- Initial value `u_0 = 1` for square-and-domino tilings. -/
@[simp]
theorem squareDominoCount_zero (a b : ℕ) : squareDominoCount a b 0 = 1 := by
  rw [squareDominoCount_def, squareDominoTilings_zero, Finset.card_singleton]

/-- Initial value `u_1 = a` for square-and-domino tilings. -/
@[simp]
theorem squareDominoCount_one (a b : ℕ) : squareDominoCount a b 1 = a := by
  rw [squareDominoCount_eq_typedBoardCount]
  have hrec := typedBoardCount_squareDomino_recurrence a b 1
  have hneg :
      typedBoardCount (Sum.elim (fun _ : Fin a ↦ 1) (fun _ : Fin b ↦ 2)) ((1 : ℤ) - 2) = 0 :=
    typedBoardCount_of_neg _ (by omega)
  simp only [one_ne_zero, ↓reduceIte, sub_self, typedBoardCount_zero, mul_one, zero_add] at hrec
  rw [hneg, mul_zero, add_zero] at hrec; exact hrec

/-- Binary recurrence `u_{n+2} = a u_{n+1} + b u_n` for square-and-domino tilings. -/
theorem squareDominoCount_add_two (a b n : ℕ) :
    squareDominoCount a b (n + 2) =
      a * squareDominoCount a b (n + 1) + b * squareDominoCount a b n := by
  simp only [squareDominoCount_eq_typedBoardCount]
  have hrec := typedBoardCount_squareDomino_recurrence a b ((n + 2 : ℕ) : ℤ)
  rw [ite_eq_right (fun h ↦ by omega), zero_add,
    show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega,
    show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by omega] at hrec
  exact hrec

/-- With one square color and one domino color (`a = b = 1`), the tiling count equals the shifted
Fibonacci number `Nat.fib (n + 1)`. -/
theorem squareDominoCount_one_one_eq_fib (n : ℕ) :
    squareDominoCount 1 1 n = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Nat.fib_two]
  | more m ih0 ih1 =>
    rw [squareDominoCount_add_two, one_mul, one_mul, ih1, ih0,
      show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1), add_comm]

end SquareDomino

/-! ### Black-and-White Domino Colors and Adjacency Constraint -/

section DominoColorAndChain

/-- Constraint on a colored length word `w : List (DominoColor × Fin k)` requiring that a black
domino never follows a white domino, i.e., adjacent entries satisfy
`p.1 = DominoColor.white → q.1 = DominoColor.white`. -/
def IsNoBlackAfterWhite {k : ℕ} (w : List (DominoColor × Fin k)) : Prop :=
  w.IsChain fun p q ↦ p.1 = DominoColor.white → q.1 = DominoColor.white

/-- Definitional unfolding of `Finpartition.IsNoBlackAfterWhite`. -/
theorem isNoBlackAfterWhite_def {k : ℕ} (w : List (DominoColor × Fin k)) :
    IsNoBlackAfterWhite w =
      w.IsChain fun p q ↦ p.1 = DominoColor.white → q.1 = DominoColor.white := rfl

/-- Characterization of `Finpartition.IsNoBlackAfterWhite`. -/
@[simp, grind =]
theorem isNoBlackAfterWhite_iff {k : ℕ} {w : List (DominoColor × Fin k)} :
    IsNoBlackAfterWhite w ↔
      w.IsChain fun p q ↦ p.1 = DominoColor.white → q.1 = DominoColor.white := Iff.rfl

/-- The empty word satisfies `Finpartition.IsNoBlackAfterWhite`. -/
theorem isNoBlackAfterWhite_nil {k : ℕ} :
    IsNoBlackAfterWhite ([] : List (DominoColor × Fin k)) := by simp

/-- Every singleton word satisfies `Finpartition.IsNoBlackAfterWhite`. -/
theorem isNoBlackAfterWhite_singleton {k : ℕ} (p : DominoColor × Fin k) :
    IsNoBlackAfterWhite [p] := by simp

/-- Cons characterization of `Finpartition.IsNoBlackAfterWhite`. -/
theorem isNoBlackAfterWhite_cons_iff {k : ℕ} {p : DominoColor × Fin k}
    {w : List (DominoColor × Fin k)} :
    IsNoBlackAfterWhite (p :: w) ↔
      (∀ q ∈ w.head?, p.1 = DominoColor.white → q.1 = DominoColor.white) ∧
        IsNoBlackAfterWhite w := by
  cases w <;> simp [List.isChain_cons_cons]

/-- Right-append (concatenation) characterization of `Finpartition.IsNoBlackAfterWhite`. -/
theorem isNoBlackAfterWhite_concat_iff {k : ℕ} {w : List (DominoColor × Fin k)}
    {p : DominoColor × Fin k} :
    IsNoBlackAfterWhite (w ++ [p]) ↔
      IsNoBlackAfterWhite w ∧
        ∀ q ∈ w.getLast?, q.1 = DominoColor.white → p.1 = DominoColor.white := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp [List.isChain_cons_cons]
    | cons b rest =>
      simp only [List.cons_append, isNoBlackAfterWhite_iff, List.isChain_cons_cons,
        List.getLast?_cons_cons] at ih ⊢
      rw [ih]; tauto

private lemma isNoBlackAfterWhite_concat_white_iff {k : ℕ} {w : List (DominoColor × Fin k)}
    {l : Fin k} :
    IsNoBlackAfterWhite (w ++ [(DominoColor.white, l)]) ↔ IsNoBlackAfterWhite w := by
  rw [isNoBlackAfterWhite_concat_iff]
  simp

private lemma isNoBlackAfterWhite_concat_black_iff {k : ℕ} {w : List (DominoColor × Fin k)}
    {l : Fin k} :
    IsNoBlackAfterWhite (w ++ [(DominoColor.black, l)]) ↔
      IsNoBlackAfterWhite w ∧ ∀ q ∈ w.getLast?, q.1 = DominoColor.black := by
  rw [isNoBlackAfterWhite_concat_iff, and_congr_right_iff]
  intro _
  refine ⟨fun h q hq ↦ ?_, fun h q hq hqw ↦ ?_⟩
  · cases hc : q.1 with
    | black => rfl
    | white => exact absurd (h q hq hc) (by simp)
  · exact absurd (hqw.symm.trans (h q hq)) (by simp)

/-- Order-theoretic characterization of `Finpartition.IsNoBlackAfterWhite`: no white tile appears
strictly before a black tile, i.e., every white tile at position `i` forces all later positions
`j > i` to be white as well. -/
theorem isNoBlackAfterWhite_iff_forall_lt {k : ℕ} {w : List (DominoColor × Fin k)} :
    IsNoBlackAfterWhite w ↔
      ∀ i j, (hi : i < w.length) → (hj : j < w.length) → i < j →
        w[i].1 = DominoColor.white → w[j].1 = DominoColor.white := by
  induction w with
  | nil => simp
  | cons p t ih =>
    rw [isNoBlackAfterWhite_cons_iff, ih]
    constructor
    · rintro ⟨hp, ht⟩ i j hi hj hij hwi
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases t with
          | nil => simp at hj
          | cons q rest =>
            have hq : q.1 = DominoColor.white := hp q rfl hwi
            cases j' with
            | zero => exact hq
            | succ j'' =>
              exact ht 0 (j'' + 1) (by simp) (by simpa using hj) (Nat.succ_pos j'') hq
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ht i' j' (by simpa using hi) (by simpa using hj) (by omega) hwi
    · intro h
      refine ⟨fun q hq hp ↦ ?_, fun i j hi hj hij hti ↦ ?_⟩
      · cases t with
        | nil => simp at hq
        | cons b rest =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
          subst hq
          exact h 0 1 (by simp) (by simp) (by omega) hp
      · exact h (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hti

/-- Decidability of `Finpartition.IsNoBlackAfterWhite`. -/
instance instDecidablePredIsNoBlackAfterWhite (k : ℕ) :
    DecidablePred (@IsNoBlackAfterWhite k) := fun w ↦
  decidable_of_iff
    (∀ i j : Fin w.length, i.1 < j.1 →
      w[i.1].1 = DominoColor.white → w[j.1].1 = DominoColor.white)
    ⟨fun h ↦ isNoBlackAfterWhite_iff_forall_lt.mpr fun i j hi hj ↦ h ⟨i, hi⟩ ⟨j, hj⟩,
      fun h i j ↦ isNoBlackAfterWhite_iff_forall_lt.mp h i.1 j.1 i.2 j.2⟩

end DominoColorAndChain

/-! ### Black-and-White Domino Tilings and Board-Word Projection -/

section BWDominoTilings

/-- The finite set of valid black-and-white tilings of `[n]` using dominoes of lengths
`1, ..., k` such that a black domino never follows a white domino. -/
def bwDominoTilings (n k : ℕ) : Finset (List (DominoColor × Fin k)) :=
  (typedBoardWords (fun p : DominoColor × Fin k ↦ p.2.1 + 1) n).filter IsNoBlackAfterWhite

/-- Definitional unfolding of `Finpartition.bwDominoTilings`. -/
theorem bwDominoTilings_def (n k : ℕ) :
    bwDominoTilings n k =
      (typedBoardWords (fun p : DominoColor × Fin k ↦ p.2.1 + 1) n).filter
        IsNoBlackAfterWhite := rfl

private lemma bwDominoLen_pos (k : ℕ) (p : DominoColor × Fin k) : 0 < p.2.1 + 1 :=
  Nat.succ_pos p.2.1

/-- Membership characterization for `Finpartition.bwDominoTilings`. -/
@[simp, grind =]
theorem mem_bwDominoTilings {n k : ℕ} {w : List (DominoColor × Fin k)} :
    w ∈ bwDominoTilings n k ↔
      (w.map fun p : DominoColor × Fin k ↦ p.2.1 + 1).sum = n ∧ IsNoBlackAfterWhite w := by
  rw [bwDominoTilings_def, Finset.mem_filter, mem_typedBoardWords (bwDominoLen_pos k)]

/-- The empty board has only the empty black-and-white domino tiling `[]`. -/
@[simp]
theorem bwDominoTilings_zero (k : ℕ) : bwDominoTilings 0 k = {[]} := by
  ext w; simp only [mem_bwDominoTilings, Finset.mem_singleton]
  refine ⟨fun ⟨hsum, _⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  cases w with
  | nil => rfl
  | cons p _ => simp at hsum

/-- Projecting a valid black-and-white domino tiling of `[n]` to its tile lengths produces a
length word in `Finpartition.boardWords (Set.Icc 1 k) n`. -/
theorem map_len_mem_boardWords_of_mem_bwDominoTilings {n k : ℕ}
    {w : List (DominoColor × Fin k)} (hw : w ∈ bwDominoTilings n k) :
    w.map (fun p ↦ p.2.1 + 1) ∈ boardWords (Set.Icc 1 k) n := by
  rcases mem_bwDominoTilings.mp hw with ⟨hsum, _⟩
  refine mem_boardWords.mpr ⟨hsum, fun l hl ↦ ?_⟩
  rcases List.mem_map.mp hl with ⟨p, _, rfl⟩
  exact ⟨Nat.succ_pos _, Set.mem_Icc.mpr ⟨Nat.succ_pos _, p.2.isLt⟩⟩

private lemma exists_split_black_white_of_isNoBlackAfterWhite {k : ℕ} :
    ∀ w : List (DominoColor × Fin k), IsNoBlackAfterWhite w →
      ∃ r : ℕ, r ≤ w.length ∧
        ∀ (j : ℕ) (hj : j < w.length),
          w[j].1 = if j < r then DominoColor.black else DominoColor.white
  | [], _ => ⟨0, le_rfl, fun j hj ↦ by simp at hj⟩
  | (c, l) :: t, hw => by
    rw [isNoBlackAfterWhite_cons_iff] at hw
    cases c with
    | black =>
      rcases exists_split_black_white_of_isNoBlackAfterWhite t hw.2 with ⟨r, hr, hrt⟩
      refine ⟨r + 1, Nat.succ_le_succ hr, fun j hj ↦ ?_⟩
      cases j with
      | zero => simp
      | succ j' => simpa using hrt j' (by simpa using hj)
    | white =>
      refine ⟨0, Nat.zero_le _, fun j hj ↦ ?_⟩
      simp only [Nat.not_lt_zero, ↓reduceIte]
      cases j with
      | zero => rfl
      | succ j' =>
        exact (isNoBlackAfterWhite_iff_forall_lt.mp (isNoBlackAfterWhite_cons_iff.mpr hw)) 0
          (j' + 1) (by simp) hj (Nat.succ_pos j') rfl

/-- Each length word `u ∈ boardWords (Set.Icc 1 k) n` has exactly `u.length + 1` valid
black-and-white colorings in `Finpartition.bwDominoTilings n k`. -/
theorem card_bwDominoTilings_filter_map_eq {n k : ℕ} {u : List ℕ}
    (hu : u ∈ boardWords (Set.Icc 1 k) n) :
    #((bwDominoTilings n k).filter fun w ↦ w.map (fun p ↦ p.2.1 + 1) = u) = u.length + 1 := by
  have hu_mem := mem_boardWords.mp hu
  let mkWord (r : Fin (u.length + 1)) : List (DominoColor × Fin k) :=
    List.ofFn fun j : Fin u.length ↦
      (if (j : ℕ) < r.1 then DominoColor.black else DominoColor.white,
        ⟨u[j.1] - 1, by
          have hj := hu_mem.2 u[j.1] (List.getElem_mem j.2)
          have hjIcc := Set.mem_Icc.mp hj.2
          omega⟩)
  rw [← Fintype.card_fin (u.length + 1)]
  symm
  refine Finset.card_bij (fun r _ ↦ mkWord r) ?_ ?_ ?_
  · intro r _
    refine Finset.mem_filter.mpr ⟨mem_bwDominoTilings.mpr ⟨?_, ?_⟩, ?_⟩
    · have hmap : (mkWord r).map (fun p ↦ p.2.1 + 1) = u := by
        refine List.ext_getElem (by simp [mkWord]) fun i hi1 hi2 ↦ ?_
        have hi := hu_mem.2 u[i] (List.getElem_mem hi2)
        have hiIcc := Set.mem_Icc.mp hi.2
        simp only [mkWord, List.getElem_map, List.getElem_ofFn, Fin.val_mk]
        omega
      rw [hmap, hu_mem.1]
    · rw [isNoBlackAfterWhite_iff_forall_lt]
      intro i j hi hj hij hwi
      simp only [mkWord, List.getElem_ofFn] at hwi ⊢
      by_cases h1 : i < r.1
      · simp [h1] at hwi
      · have h2 : ¬ j < r.1 := by omega
        simp [h2]
    · refine List.ext_getElem (by simp [mkWord]) fun i hi1 hi2 ↦ ?_
      have hi := hu_mem.2 u[i] (List.getElem_mem hi2)
      have hiIcc := Set.mem_Icc.mp hi.2
      simp only [mkWord, List.getElem_map, List.getElem_ofFn, Fin.val_mk]
      omega
  · intro r₁ _ r₂ _ heq
    by_contra hne
    have hlt_ne : ∀ {a b : Fin (u.length + 1)}, a.1 < b.1 → mkWord a ≠ mkWord b := by
      intro a b hab heq'
      have hidx : a.1 < u.length := by omega
      have hget := congrArg (fun w : List (DominoColor × Fin k) ↦ w[a.1]?.map Prod.fst) heq'
      simp only [mkWord, List.getElem?_ofFn, hidx, ↓reduceDIte, Option.map_some, lt_irrefl,
        ↓reduceIte, hab, Option.some.injEq] at hget
      cases hget
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq_val | hgt
    · exact hlt_ne hlt heq
    · exact hne (Fin.ext heq_val)
    · exact hlt_ne hgt heq.symm
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_mem, hmap⟩
    have hchain := (mem_bwDominoTilings.mp hw_mem).2
    rcases exists_split_black_white_of_isNoBlackAfterWhite w hchain with ⟨r, hr, hcolor⟩
    have hlen : w.length = u.length := by simpa using congrArg List.length hmap
    refine ⟨⟨r, by omega⟩, Finset.mem_univ _, ?_⟩
    refine List.ext_getElem (by simp [mkWord, hlen]) fun i hi1 hi2 ↦ ?_
    have hiu : i < u.length := by simpa [mkWord] using hi1
    have hiw : i < w.length := hlen ▸ hiu
    have hci := hcolor i hiw
    have hli := congrArg (fun l : List ℕ ↦ l[i]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem hiw, List.getElem?_eq_getElem hiu,
      Option.map_some, Option.some.injEq] at hli
    refine Prod.ext ?_ (Fin.ext ?_)
    · simp only [mkWord, List.getElem_ofFn]
      exact hci.symm
    · simp only [mkWord, List.getElem_ofFn, Fin.val_mk]
      omega

/-- Total count of black-and-white domino tilings expressed as a sum over untyped length words
in `Finpartition.boardWords (Set.Icc 1 k) n`. -/
theorem card_bwDominoTilings_eq_sum_boardWords (n k : ℕ) :
    #(bwDominoTilings n k) = ∑ u ∈ boardWords (Set.Icc 1 k) n, (u.length + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ w.map fun p ↦ p.2.1 + 1)
    (t := boardWords (Set.Icc 1 k) n) (fun _ hw ↦ map_len_mem_boardWords_of_mem_bwDominoTilings hw)]
  exact Finset.sum_congr rfl fun _ hu ↦ card_bwDominoTilings_filter_map_eq hu

private lemma card_parts_boardTilingOfWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ boardWords Set.univ n) :
    #(boardTilingOfWord n u).parts = u.length := by
  have hu_mem := mem_boardWords.mp hu
  let f : Fin u.length → Finset ℕ := fun i ↦
    Finset.Icc ((u.take i.1).sum + 1) ((u.take i.1).sum + u[i.1])
  have hlt_ne : ∀ {a b : Fin u.length}, a.1 < b.1 → f a ≠ f b := by
    intro a b hab heq
    have ha1 : 1 ≤ u[a.1] := (hu_mem.2 u[a.1] (List.getElem_mem a.2)).1
    have htake : (u.take b.1).take (a.1 + 1) = u.take (a.1 + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hsum_le : (u.take (a.1 + 1)).sum ≤ (u.take b.1).sum := by
      rw [← htake]; have hsplit := List.sum_take_add_sum_drop (u.take b.1) (a.1 + 1); omega
    rw [List.take_succ_eq_append_getElem a.2, List.sum_append, List.sum_singleton] at hsum_le
    have hmem_a : (u.take a.1).sum + 1 ∈ f a := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have := (Finset.mem_Icc.mp (heq ▸ hmem_a)).1; omega
  symm; rw [← Fintype.card_fin u.length]
  refine Finset.card_bij (fun i _ ↦ f i) ?_ ?_ ?_
  · intro i _
    refine (mem_parts_boardTilingOfWord_iff hu).mpr ⟨u.take i.1, u[i.1], u.drop (i.1 + 1), ?_, rfl⟩
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  · intro i _ j _ hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hij (hlt_ne hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hlt_ne hgt)
  · intro I hI
    rcases (mem_parts_boardTilingOfWord_iff hu).mp hI with ⟨u₁, l, v, hsplit, rfl⟩
    have hlen : u₁.length < u.length := by rw [hsplit]; simp
    refine ⟨⟨u₁.length, hlen⟩, Finset.mem_univ _, ?_⟩
    simp only [f]
    rw [show u.take u₁.length = u₁ by rw [hsplit, List.take_left],
      show u[u₁.length] = l by simp [hsplit]]

/-- Total count of black-and-white domino tilings expressed as a sum over untyped board tilings
in `Finpartition.boardTilings (Set.Icc 1 k) n`. -/
theorem card_bwDominoTilings_map_boardTilings (n k : ℕ) :
    #(bwDominoTilings n k) = ∑ T ∈ boardTilings (Set.Icc 1 k) n, (#T.parts + 1) := by
  rw [card_bwDominoTilings_eq_sum_boardWords]
  refine Finset.sum_bij (fun u _ ↦ boardTilingOfWord n u)
    (fun _ hu ↦ boardTilingOfWord_mem_boardTilings hu) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    have h := congrArg wordOfBoardTiling heq
    rwa [wordOfBoardTiling_boardTilingOfWord hu₁, wordOfBoardTiling_boardTilingOfWord hu₂] at h
  · intro T hT
    have hT_iso := mem_boardTilings.mp hT
    exact ⟨wordOfBoardTiling T, wordOfBoardTiling_mem_boardWords hT_iso,
      boardTilingOfWord_wordOfBoardTiling hT_iso⟩
  · intro u hu; rw [card_parts_boardTilingOfWord (boardWords_mono (Set.subset_univ _) n hu)]

end BWDominoTilings

/-! ### Black-Ending, White-Ending, and Total Tiling Counts -/

section BWTilingCounts

/-- Total number `t_{n,k}` of valid black-and-white domino tilings of `[n]` with domino lengths
at most `k`. -/
def bwTilingTotal (n k : ℕ) : ℕ := #(bwDominoTilings n k)

/-- Definitional unfolding of `Finpartition.bwTilingTotal`. -/
theorem bwTilingTotal_def (n k : ℕ) : bwTilingTotal n k = #(bwDominoTilings n k) := rfl

/-- Number `a_{n,k}` of valid black-and-white domino tilings of `[n]` ending with a black
domino, with `a_{0,k} = 1`. -/
def bwTilingBlack (n k : ℕ) : ℕ :=
  if n = 0 then 1
  else #((bwDominoTilings n k).filter fun w ↦ ∃ l, w.getLast? = some (DominoColor.black, l))

/-- Definitional unfolding of `Finpartition.bwTilingBlack`. -/
theorem bwTilingBlack_def (n k : ℕ) :
    bwTilingBlack n k =
      if n = 0 then 1
      else #((bwDominoTilings n k).filter fun w ↦ ∃ l, w.getLast? = some (DominoColor.black, l)) :=
  rfl

/-- Number `b_{n,k}` of valid black-and-white domino tilings of `[n]` ending with a white
domino. -/
def bwTilingWhite (n k : ℕ) : ℕ :=
  #((bwDominoTilings n k).filter fun w ↦ ∃ l, w.getLast? = some (DominoColor.white, l))

/-- Definitional unfolding of `Finpartition.bwTilingWhite`. -/
theorem bwTilingWhite_def (n k : ℕ) :
    bwTilingWhite n k =
      #((bwDominoTilings n k).filter fun w ↦ ∃ l, w.getLast? = some (DominoColor.white, l)) :=
  rfl

/-- Initial value `a_{0,k} = 1` for every `k`. -/
@[simp]
theorem bwTilingBlack_zero (k : ℕ) : bwTilingBlack 0 k = 1 := by simp [bwTilingBlack]

/-- Initial value `b_{0,k} = 0` for every `k`. -/
@[simp]
theorem bwTilingWhite_zero (k : ℕ) : bwTilingWhite 0 k = 0 := by simp [bwTilingWhite]

/-- Initial value `t_{0,k} = 1` for every `k`. -/
@[simp]
theorem bwTilingTotal_zero (k : ℕ) : bwTilingTotal 0 k = 1 := by simp [bwTilingTotal]

/-- Partition identity `t_{n,k} = a_{n,k} + b_{n,k}` valid for all `n, k : ℕ`. -/
theorem bwTilingTotal_eq_add (n k : ℕ) :
    bwTilingTotal n k = bwTilingBlack n k + bwTilingWhite n k := by
  cases n with
  | zero => simp
  | succ m =>
    rw [bwTilingTotal_def, bwTilingBlack_def, bwTilingWhite_def,
      ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := bwDominoTilings (m + 1) k)
      (p := fun w ↦ ∃ l, w.getLast? = some (DominoColor.black, l))
    rw [← hpart]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun w hw ↦ ?_)
    have hsum := (mem_bwDominoTilings.mp hw).1
    have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hsum
    obtain ⟨q, hq⟩ : ∃ q, w.getLast? = some q := by
      cases hlast : w.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
      | some q => exact ⟨q, rfl⟩
    rw [hq]
    rcases q with ⟨c, l⟩
    cases c <;> simp

private lemma sum_Icc_min_eq_sum_filter_fin {k n : ℕ} (f : ℕ → ℕ) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l.1 + 1 ≤ n), f (l.1 + 1) =
      ∑ j ∈ Finset.Icc 1 (min n k), f j := by
  refine Finset.sum_bij (fun l _ ↦ l.1 + 1) ?_ ?_ ?_ ?_
  · intro l hl
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos l.1, le_min (Finset.mem_filter.mp hl).2 l.2⟩
  · intro l₁ _ l₂ _ h; exact Fin.ext (by omega)
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjmin⟩
    have hjn : j ≤ n := le_trans hjmin (min_le_left n k)
    have hjk : j ≤ k := le_trans hjmin (min_le_right n k)
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
      · dsimp only; omega
  · intro _ _; rfl

private lemma mem_bwDominoTilings_concat_iff {n k : ℕ} {u : List (DominoColor × Fin k)}
    {c : DominoColor} {l : Fin k} :
    u ++ [(c, l)] ∈ bwDominoTilings n k ↔
      l.1 + 1 ≤ n ∧
        (u.map fun p : DominoColor × Fin k ↦ p.2.1 + 1).sum = n - (l.1 + 1) ∧
        IsNoBlackAfterWhite (u ++ [(c, l)]) := by
  rw [mem_bwDominoTilings, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  dsimp only
  exact ⟨fun ⟨hs, hc⟩ ↦ ⟨by omega, by omega, hc⟩, fun ⟨_, hs, hc⟩ ↦ ⟨by omega, hc⟩⟩

private lemma dropLast_append_of_getLast?_eq {α : Type*} {w : List α} {p : α}
    (h : w.getLast? = some p) : w.dropLast ++ [p] = w := by
  have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at h
  have hget : w.getLast hne = p := by
    have hsome := List.getLast?_eq_some_getLast hne
    rw [h, Option.some.injEq] at hsome
    exact hsome.symm
  simpa [hget] using List.dropLast_append_getLast hne

private lemma disjoint_image_concat {k : ℕ} (c : DominoColor)
    (S₁ S₂ : Finset (List (DominoColor × Fin k))) {l₁ l₂ : Fin k} (hne : l₁ ≠ l₂) :
    Disjoint (S₁.image fun u ↦ u ++ [(c, l₁)]) (S₂.image fun u ↦ u ++ [(c, l₂)]) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rcases Finset.mem_image.mp hw₁ with ⟨u₁, _, rfl⟩
  rcases Finset.mem_image.mp hw₂ with ⟨u₂, _, heq⟩
  have hlast := congrArg List.getLast? heq
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.some.injEq, Prod.mk.injEq] at hlast
  exact hne hlast.2.symm

/-- First coupled tiling recurrence for arbitrary `1 ≤ n` and `k`:
`a_{n,k} = ∑ j ∈ Icc 1 (min n k), a_{n - j, k}`. -/
theorem bwTilingBlack_eq_sum_min {n k : ℕ} (hn : 1 ≤ n) :
    bwTilingBlack n k = ∑ j ∈ Finset.Icc 1 (min n k), bwTilingBlack (n - j) k := by
  rw [bwTilingBlack_def, ite_eq_right (fun h ↦ by omega)]
  let blackSet (m : ℕ) : Finset (List (DominoColor × Fin k)) :=
    if m = 0 then {[]}
    else (bwDominoTilings m k).filter fun w ↦ ∃ l, w.getLast? = some (DominoColor.black, l)
  have hcard_black (m : ℕ) : #(blackSet m) = bwTilingBlack m k := by
    rw [bwTilingBlack_def]; split_ifs <;> simp [blackSet, *]
  have hbiUnion :
      (bwDominoTilings n k).filter (fun w ↦ ∃ l, w.getLast? = some (DominoColor.black, l)) =
        (Finset.univ.filter fun l : Fin k ↦ l.1 + 1 ≤ n).biUnion fun l ↦
          (blackSet (n - (l.1 + 1))).image fun u ↦ u ++ [(DominoColor.black, l)] := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hw, l, hlast⟩
      have hsplit := dropLast_append_of_getLast?_eq hlast
      rcases mem_bwDominoTilings_concat_iff.mp (hsplit.symm ▸ hw) with ⟨hle, hsum, hchain⟩
      rcases isNoBlackAfterWhite_concat_black_iff.mp hchain with ⟨hchain_u, hlast_u⟩
      have hu_mem : w.dropLast ∈ bwDominoTilings (n - (l.1 + 1)) k :=
        mem_bwDominoTilings.mpr ⟨hsum, hchain_u⟩
      refine ⟨l, hle, w.dropLast, ?_, hsplit⟩
      dsimp only [blackSet]; split_ifs with hm
      · rwa [hm, bwDominoTilings_zero] at hu_mem
      · refine Finset.mem_filter.mpr ⟨hu_mem, ?_⟩
        have hne_u : w.dropLast ≠ [] := fun hnil ↦ by simp [hnil] at hsum; omega
        cases hlu : w.dropLast.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hlu) hne_u
        | some q => rcases q with ⟨c, l'⟩; cases hlast_u _ hlu; exact ⟨l', rfl⟩
    · rintro ⟨l, hle, u, hu, rfl⟩
      have hu_mem : u ∈ bwDominoTilings (n - (l.1 + 1)) k := by
        dsimp only [blackSet] at hu; split_ifs at hu with hm
        · rwa [hm, bwDominoTilings_zero]
        · exact (Finset.mem_filter.mp hu).1
      rcases mem_bwDominoTilings.mp hu_mem with ⟨hsum, hchain_u⟩
      have hlast_u : ∀ q ∈ u.getLast?, q.1 = DominoColor.black := fun q hq ↦ by
        dsimp only [blackSet] at hu; split_ifs at hu with hm
        · rw [Finset.mem_singleton.mp hu] at hq; simp at hq
        · rcases (Finset.mem_filter.mp hu).2 with ⟨l', hl'⟩
          rw [hl', Option.mem_def, Option.some.injEq] at hq; subst hq; rfl
      exact ⟨mem_bwDominoTilings_concat_iff.mpr
        ⟨hle, hsum, isNoBlackAfterWhite_concat_black_iff.mpr ⟨hchain_u, hlast_u⟩⟩, l, by simp⟩
  rw [hbiUnion, Finset.card_biUnion]
  · rw [← sum_Icc_min_eq_sum_filter_fin fun j ↦ bwTilingBlack (n - j) k]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun u₁ u₂ h ↦ List.append_cancel_right h, hcard_black]
  · exact fun _ _ _ _ hne ↦ disjoint_image_concat DominoColor.black _ _ hne

/-- First coupled tiling recurrence for `1 ≤ k ≤ n`:
`a_{n,k} = ∑ j ∈ Icc 1 k, a_{n - j, k}`. -/
theorem bwTilingBlack_eq_sum {n k : ℕ} (hkn : k ≤ n) (hk : 1 ≤ k) :
    bwTilingBlack n k = ∑ j ∈ Finset.Icc 1 k, bwTilingBlack (n - j) k := by
  rw [bwTilingBlack_eq_sum_min (le_trans hk hkn), min_eq_right hkn]

/-- Second coupled tiling recurrence for arbitrary `1 ≤ n` and `k`:
`b_{n,k} = ∑ j ∈ Icc 1 (min n k), (a_{n - j, k} + b_{n - j, k})`. -/
theorem bwTilingWhite_eq_sum_min {n k : ℕ} (hn : 1 ≤ n) :
    bwTilingWhite n k =
      ∑ j ∈ Finset.Icc 1 (min n k), (bwTilingBlack (n - j) k + bwTilingWhite (n - j) k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [bwTilingWhite_def]
  have hbiUnion :
      (bwDominoTilings (m + 1) k).filter
          (fun w ↦ ∃ l, w.getLast? = some (DominoColor.white, l)) =
        (Finset.univ.filter fun l : Fin k ↦ l.1 + 1 ≤ m + 1).biUnion fun l ↦
          (bwDominoTilings (m + 1 - (l.1 + 1)) k).image fun u ↦ u ++ [(DominoColor.white, l)] := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hw, l, hlast⟩
      have hsplit := dropLast_append_of_getLast?_eq hlast
      rcases mem_bwDominoTilings_concat_iff.mp (hsplit.symm ▸ hw) with ⟨hle, hsum, hchain⟩
      rw [isNoBlackAfterWhite_concat_white_iff] at hchain
      exact ⟨l, hle, w.dropLast, mem_bwDominoTilings.mpr ⟨hsum, hchain⟩, hsplit⟩
    · rintro ⟨l, hle, u, hu, rfl⟩
      rcases mem_bwDominoTilings.mp hu with ⟨hsum, hchain⟩
      exact ⟨mem_bwDominoTilings_concat_iff.mpr
        ⟨hle, hsum, isNoBlackAfterWhite_concat_white_iff.mpr hchain⟩, l, by simp⟩
  rw [hbiUnion, Finset.card_biUnion]
  · rw [← sum_Icc_min_eq_sum_filter_fin
      fun j ↦ bwTilingBlack (m + 1 - j) k + bwTilingWhite (m + 1 - j) k]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun u₁ u₂ h ↦ List.append_cancel_right h,
      ← bwTilingTotal_def, bwTilingTotal_eq_add]
  · exact fun _ _ _ _ hne ↦ disjoint_image_concat DominoColor.white _ _ hne

/-- Second coupled tiling recurrence for `1 ≤ k ≤ n`:
`b_{n,k} = ∑ j ∈ Icc 1 k, (a_{n - j, k} + b_{n - j, k})`. -/
theorem bwTilingWhite_eq_sum {n k : ℕ} (hkn : k ≤ n) (hk : 1 ≤ k) :
    bwTilingWhite n k =
      ∑ j ∈ Finset.Icc 1 k, (bwTilingBlack (n - j) k + bwTilingWhite (n - j) k) := by
  rw [bwTilingWhite_eq_sum_min (le_trans hk hkn), min_eq_right hkn]

/-- Initial value `a_{1,k} = 1` for `1 ≤ k`. -/
theorem bwTilingBlack_one {k : ℕ} (hk : 1 ≤ k) : bwTilingBlack 1 k = 1 := by
  rw [bwTilingBlack_eq_sum_min le_rfl, min_eq_left hk]; simp

/-- Initial value `b_{1,k} = 1` for `1 ≤ k`. -/
theorem bwTilingWhite_one {k : ℕ} (hk : 1 ≤ k) : bwTilingWhite 1 k = 1 := by
  rw [bwTilingWhite_eq_sum_min le_rfl, min_eq_left hk]; simp

/-- Initial value `t_{1,k} = 2` for `1 ≤ k`. -/
theorem bwTilingTotal_one {k : ℕ} (hk : 1 ≤ k) : bwTilingTotal 1 k = 2 := by
  rw [bwTilingTotal_eq_add, bwTilingBlack_one hk, bwTilingWhite_one hk]

/-- Initial value `a_{2,k} = 2` for `2 ≤ k`. -/
theorem bwTilingBlack_two {k : ℕ} (hk : 2 ≤ k) : bwTilingBlack 2 k = 2 := by
  rw [bwTilingBlack_eq_sum_min (by omega), min_eq_left hk,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp [bwTilingBlack_one (show 1 ≤ k by omega)]

/-- Initial value `b_{2,k} = 3` for `2 ≤ k`. -/
theorem bwTilingWhite_two {k : ℕ} (hk : 2 ≤ k) : bwTilingWhite 2 k = 3 := by
  have hk1 : 1 ≤ k := by omega
  rw [bwTilingWhite_eq_sum_min (by omega), min_eq_left hk,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp [bwTilingBlack_one hk1, bwTilingWhite_one hk1]

/-- Initial value `t_{2,k} = 5` for `2 ≤ k`. -/
theorem bwTilingTotal_two {k : ℕ} (hk : 2 ≤ k) : bwTilingTotal 2 k = 5 := by
  rw [bwTilingTotal_eq_add, bwTilingBlack_two hk, bwTilingWhite_two hk]

/-- Initial value `a_{3,k} = 4` for `3 ≤ k`. -/
theorem bwTilingBlack_three {k : ℕ} (hk : 3 ≤ k) : bwTilingBlack 3 k = 4 := by
  rw [bwTilingBlack_eq_sum_min (by omega), min_eq_left hk,
    show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
  simp [bwTilingBlack_one (show 1 ≤ k by omega), bwTilingBlack_two (show 2 ≤ k by omega)]

/-- Initial value `b_{3,k} = 8` for `3 ≤ k`. -/
theorem bwTilingWhite_three {k : ℕ} (hk : 3 ≤ k) : bwTilingWhite 3 k = 8 := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  rw [bwTilingWhite_eq_sum_min (by omega), min_eq_left hk,
    show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
  simp [bwTilingBlack_one hk1, bwTilingWhite_one hk1, bwTilingBlack_two hk2, bwTilingWhite_two hk2]

/-- Initial value `t_{3,k} = 12` for `3 ≤ k`. -/
theorem bwTilingTotal_three {k : ℕ} (hk : 3 ≤ k) : bwTilingTotal 3 k = 12 := by
  rw [bwTilingTotal_eq_add, bwTilingBlack_three hk, bwTilingWhite_three hk]

private lemma bwTiling_eq_pred_of_lt_aux :
    ∀ n k : ℕ, n < k →
      bwTilingBlack n k = bwTilingBlack n (k - 1) ∧
        bwTilingWhite n k = bwTilingWhite n (k - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hnk
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hmin1 : min (m + 1) k = m + 1 := min_eq_left (by omega)
      have hmin2 : min (m + 1) (k - 1) = m + 1 := min_eq_left (by omega)
      refine ⟨?_, ?_⟩
      · rw [bwTilingBlack_eq_sum_min hm1, bwTilingBlack_eq_sum_min hm1, hmin1, hmin2]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact (ih (m + 1 - j) (by omega) k (by omega)).1
      · rw [bwTilingWhite_eq_sum_min hm1, bwTilingWhite_eq_sum_min hm1, hmin1, hmin2]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hrec := ih (m + 1 - j) (by omega) k (by omega)
        rw [hrec.1, hrec.2]

/-- Stabilization of `a_{n,k}`: whenever `n < k` (i.e., `n ≤ k - 1`), `a_{n,k} = a_{n,k-1}`. -/
theorem bwTilingBlack_eq_pred_of_lt {n k : ℕ} (hnk : n < k) :
    bwTilingBlack n k = bwTilingBlack n (k - 1) := (bwTiling_eq_pred_of_lt_aux n k hnk).1

/-- Stabilization of `b_{n,k}`: whenever `n < k` (i.e., `n ≤ k - 1`), `b_{n,k} = b_{n,k-1}`. -/
theorem bwTilingWhite_eq_pred_of_lt {n k : ℕ} (hnk : n < k) :
    bwTilingWhite n k = bwTilingWhite n (k - 1) := (bwTiling_eq_pred_of_lt_aux n k hnk).2

/-- Stabilization of `t_{n,k}`: whenever `n < k` (i.e., `n ≤ k - 1`), `t_{n,k} = t_{n,k-1}`. -/
theorem bwTilingTotal_eq_pred_of_lt {n k : ℕ} (hnk : n < k) :
    bwTilingTotal n k = bwTilingTotal n (k - 1) := by
  rw [bwTilingTotal_eq_add, bwTilingTotal_eq_add,
    bwTilingBlack_eq_pred_of_lt hnk, bwTilingWhite_eq_pred_of_lt hnk]

end BWTilingCounts

/-! ### $k$-Generalized Fibonacci Sequence and Discrepancy Counterexamples -/

section KFibAndErrata

/-- The $k$-generalized Fibonacci ($k$-bonacci) sequence `kFib k n`, initialized at
`kFib k 0 = 1` and summing the previous `min n k` terms for `1 ≤ n`. -/
def kFib (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ j : Fin (min (n + 1) k), kFib k (n - j.1)

/-- Initial value `kFib k 0 = 1`. -/
@[simp]
theorem kFib_zero (k : ℕ) : kFib k 0 = 1 := by simp [kFib]

/-- Sum-over-`Icc` recurrence for `kFib k n` valid for `1 ≤ n`. -/
theorem kFib_eq_sum_min (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    kFib k n = ∑ j ∈ Finset.Icc 1 (min n k), kFib k (n - j) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [kFib]
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.2⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjle⟩
    have hjk : j ≤ k := le_trans hjle (min_le_right (m + 1) k)
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩; dsimp only; omega
  · intro j _; rw [show m + 1 - (j.1 + 1) = m - j.1 by omega]

/-- Definitional characterization of `Finpartition.kFib`. -/
theorem kFib_def (k n : ℕ) :
    kFib k n = if n = 0 then 1 else ∑ j ∈ Finset.Icc 1 (min n k), kFib k (n - j) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    exact kFib_eq_sum_min k (Nat.succ_pos m)

/-- Recurrence `kFib k n = ∑ j ∈ Icc 1 k, kFib k (n - j)` for `1 ≤ k ≤ n`. -/
theorem kFib_eq_sum (k : ℕ) {n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    kFib k n = ∑ j ∈ Finset.Icc 1 k, kFib k (n - j) := by
  rw [kFib_eq_sum_min k (le_trans hk hkn), min_eq_right hkn]

/-- The black-ending tiling count `bwTilingBlack n k` (`a_{n,k}`) equals the $k$-generalized
Fibonacci number `kFib k n` for all `n, k : ℕ`. -/
theorem bwTilingBlack_eq_kFib (n k : ℕ) : bwTilingBlack n k = kFib k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [bwTilingBlack_eq_sum_min hm1, kFib_eq_sum_min k hm1]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact ih (m + 1 - j) (by omega)

/-- For `k = 0`, `kFib 0 n` equals `1` at `n = 0` and `0` for `n ≥ 1` (OEIS A000007). -/
theorem kFib_zero_eq (n : ℕ) : kFib 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m => simp [kFib_eq_sum_min 0 (Nat.succ_pos m)]

/-- For `k = 1`, `kFib 1 n = 1` for all `n : ℕ` (OEIS A000012). -/
theorem kFib_one_eq_one (n : ℕ) : kFib 1 n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m => rw [kFib_eq_sum 1 le_rfl (Nat.succ_pos m)]; simp [ih m (Nat.lt_succ_self m)]

/-- For `k = 2`, `kFib 2 n = Nat.fib (n + 1)` for all `n : ℕ` (OEIS A000045). -/
theorem kFib_two_eq_fib (n : ℕ) : kFib 2 n = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [kFib_eq_sum_min 2 le_rfl]; simp [Nat.fib_two]
  | more m ih0 ih1 =>
    rw [kFib_eq_sum 2 (by omega) (by omega),
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, ih1, ih0,
      show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1), add_comm]

/-- For `k = 1`, `a_{n,1} = 1` for all `n : ℕ` (OEIS A000012). -/
theorem bwTilingBlack_one_right (n : ℕ) : bwTilingBlack n 1 = 1 := by
  rw [bwTilingBlack_eq_kFib, kFib_one_eq_one]

/-- For `k = 1`, `b_{n,1} = n` for all `n : ℕ` (OEIS A001477). -/
theorem bwTilingWhite_one_right (n : ℕ) : bwTilingWhite n 1 = n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [bwTilingWhite_eq_sum (by omega) le_rfl]
    simp [bwTilingBlack_one_right m, ih, add_comm]

/-- For `k = 1`, `t_{n,1} = n + 1` for all `n : ℕ` (OEIS A000027). -/
theorem bwTilingTotal_one_right (n : ℕ) : bwTilingTotal n 1 = n + 1 := by
  rw [bwTilingTotal_eq_add, bwTilingBlack_one_right, bwTilingWhite_one_right, add_comm]

/-- For `k = 2`, `a_{n,2} = Nat.fib (n + 1)` for all `n : ℕ` (OEIS A000045). -/
theorem bwTilingBlack_two_right (n : ℕ) : bwTilingBlack n 2 = Nat.fib (n + 1) := by
  rw [bwTilingBlack_eq_kFib, kFib_two_eq_fib]

/-- Positive non-vacuity witness for `Finpartition.IsNoBlackAfterWhite` on `n = 2, k = 1`:
a black domino followed by a white domino belongs to `bwDominoTilings 2 1`. -/
theorem exists_mem_bwDominoTilings :
    ∃ w ∈ typedBoardWords (fun p : DominoColor × Fin 1 ↦ p.2.1 + 1) 2, IsNoBlackAfterWhite w := by
  refine ⟨[(DominoColor.black, 0), (DominoColor.white, 0)], ?_, ?_⟩
  · rw [mem_typedBoardWords (bwDominoLen_pos 1)]; rfl
  · simp [List.isChain_cons_cons]

/-- Negative non-tautology witness for `Finpartition.IsNoBlackAfterWhite` on `n = 2, k = 1`:
a white domino followed by a black domino is a valid typed tiling word yet violates
`IsNoBlackAfterWhite`. -/
theorem exists_not_isNoBlackAfterWhite_mem_typedBoardWords :
    ∃ w ∈ typedBoardWords (fun p : DominoColor × Fin 1 ↦ p.2.1 + 1) 2,
      ¬ IsNoBlackAfterWhite w := by
  refine ⟨[(DominoColor.white, 0), (DominoColor.black, 0)], ?_, ?_⟩
  · rw [mem_typedBoardWords (bwDominoLen_pos 1)]; rfl
  · simp [List.isChain_cons_cons]

/-- For every `1 ≤ k`, the white-ending count `bwTilingWhite 1 k` equals `1 ≠ 0`, contrasting
with the initial value `bwTilingWhite 0 k = 0`. -/
theorem not_bwTilingWhite_one_eq_zero {k : ℕ} (hk : 1 ≤ k) : bwTilingWhite 1 k ≠ 0 := by
  rw [bwTilingWhite_one hk]; omega

/-- Concrete value `b_{2,1} = 2` (OEIS A001477 at index `2`). -/
theorem bwTilingWhite_two_one : bwTilingWhite 2 1 = 2 := bwTilingWhite_one_right 2

/-- Concrete value `b_{2,2} = 3` (OEIS A023610 at index `2`). -/
theorem bwTilingWhite_two_two : bwTilingWhite 2 2 = 3 := bwTilingWhite_two le_rfl

/-- At `n = 0` and `k = 0`, `bwTilingBlack 0 0 = 1 ≠ 0` (distinct from the all-zero OEIS A000004
sequence matched by `bwTilingWhite · 0`). -/
theorem bwTilingBlack_zero_zero_ne_zero : bwTilingBlack 0 0 ≠ 0 := by simp

/-- At `n = 2` and `k = 1`, `bwTilingBlack 2 1 = 1 ≠ 2`, whereas `bwTilingWhite 2 1 = 2`
matches OEIS A001477. -/
theorem bwTilingBlack_two_one_ne_two : bwTilingBlack 2 1 ≠ 2 := by
  rw [bwTilingBlack_one_right]; omega

/-- At `n = 2` and `k = 2`, `bwTilingBlack 2 2 = 2 ≠ 3`, whereas `bwTilingWhite 2 2 = 3`
matches OEIS A023610. -/
theorem bwTilingBlack_two_two_ne_three : bwTilingBlack 2 2 ≠ 3 := by
  rw [bwTilingBlack_two le_rfl]; omega

end KFibAndErrata

end Finpartition

end Papers.arxiv_2408_12196
