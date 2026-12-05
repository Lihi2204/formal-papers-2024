module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Marin, "Counting Polyominoes in a Rectangle b x h", arXiv:2406.16413 (v1),
https://arxiv.org/abs/2406.16413v1, EPTCS 403 (2024), pp. 145-149, DOI: 10.4204/EPTCS.403.30.
Original paper copyright (c) 2024 Louis Marin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Inscribed Polyominoes and Row-State Triplets for $\mathcal{A}_b$

This module defines polyominoes inscribed in a rectangle of size $b \times h$, binary row words
$\Sigma_b$, row-state words over $\{0, 1, \dots, \lceil b/2 \rceil\}$ satisfying the *Empty row*,
*Inscription*, *Separation*, and *Non-crossing* conditions ($\mathcal{T}_b$), the relabeling
equivalence relation $\equiv$ on words via $\mathfrak{S}_{\lceil b/2 \rceil}$, canonical
lexicographically minimal representatives $[w]$ (restricted growth strings), and the state space
$Q_b$ and accepting set $F_b$ of Marin's automaton $\mathcal{A}_b$.

## Main declarations

- `IsInscribedPolyomino`, `InscribedPolyomino`, `PolyominoRow`, `rowWeight`, `polyominoOfStack`,
  `stackOfPolyomino`: polyominoes inscribed in a $b \times h$ rectangle on
  `Combinatorics.Grid.gridGraphZ2` (via `Combinatorics.Grid.IsPolyomino`), row alphabet
  $\Sigma_b = \{u \in \{0,1\}^b : |u|_1 > 0\}$, and stack encoding inside $\{0, \dots, b - 1\}
  \times \{0, \dots, h - 1\}$.
- `maxCompLabel`, `RowWord`, `posSet`, `RowWord.IsSeparated`, `RowWord.IsNoncrossing`,
  `IsValidStateTuple`, `RowWord.Equiv`, `RowWord.IsCanonical`, `AutomatonState`,
  `AutomatonState.initial`, `AutomatonState.IsAccepting`: state triplets $\mathcal{T}_b$,
  permutation equivalence $\equiv$, canonical representatives $[w]$, state space $Q_b$, initial
  state $q_{0,b}$, and accepting set $F_b$.
- `rowRunStarts`, `runStartOf`, `card_rowRunStarts_le_maxCompLabel`,
  `RowWord.isCanonical_iff_isLeast_lex`, `RowWord.canonize`, `automatonStateEquivQuotient`:
  maximal $1$-run starts, lexicographic canonicality characterization, canonicalization, and
  quotient bijection $Q_b \simeq \mathcal{T}_b / {\equiv}$.
- `RowWord.IsSeparated.isNoncrossing_of_le_six`,
  `erratum_noncrossing_noZeroGuard_counterexample_b5`,
  `erratum_noncrossing_noZeroGuard_bounded_counterexample_b7`,
  `erratum_noncrossing_ceilBound_counterexample_b7`: automatic non-crossing for $b \le 6$ and
  counterexamples for the literal line-176 *Non-crossing* formula.

## Source correspondence

- `main.tex` (arXiv:2406.16413v1), Section 2 (lines 140–215).

## Formalization Notes

See `README.md#formalization-notes` regarding Section 2, line 176 of `main.tex`
(arXiv:2406.16413v1).
-/

@[expose] public section

namespace Papers.arxiv_2406_16413

open Combinatorics.Grid

/-! ### Inscribed Polyominoes and Binary Row Stacks -/

section InscribedPolyomino

/-- The integer rectangle $\{0, \dots, b - 1\} \times \{0, \dots, h - 1\} \subseteq \mathbb{Z}^2$
of width $b$ and height $h$. -/
def rectCells (b h : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range b).image (fun c : ℕ ↦ (c : ℤ)) ×ˢ (Finset.range h).image (fun r : ℕ ↦ (r : ℤ))

/-- Definitional unfolding of `rectCells`. -/
lemma rectCells_def (b h : ℕ) :
    rectCells b h =
      (Finset.range b).image (fun c : ℕ ↦ (c : ℤ)) ×ˢ
        (Finset.range h).image (fun r : ℕ ↦ (r : ℤ)) := rfl

/-- Membership characterization for `rectCells`. -/
@[simp, grind =] lemma mem_rectCells {b h : ℕ} {p : ℤ × ℤ} :
    p ∈ rectCells b h ↔ 0 ≤ p.1 ∧ p.1 < b ∧ 0 ≤ p.2 ∧ p.2 < h := by
  simp only [rectCells_def, Finset.mem_product, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨c, hc, hcp⟩, ⟨r, hr, hrp⟩⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨p.1.toNat, by omega, by omega⟩, ⟨p.2.toNat, by omega, by omega⟩⟩

/-- A finite set of lattice cells $P \subseteq \mathbb{Z}^2$ is a polyomino *inscribed* in a
rectangle of width $b$ and height $h$ if $P$ is a polyomino (`Combinatorics.Grid.IsPolyomino`),
$P \subseteq \{0, \dots, b - 1\} \times \{0, \dots, h - 1\}$, and $P$ contains at least one cell
touching each of the four sides ($x = 0$, $x = b - 1$, $y = 0$, and $y = h - 1$). -/
def IsInscribedPolyomino (b h : ℕ) (P : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino P ∧ P ⊆ rectCells b h ∧
    (∃ p ∈ P, p.1 = 0) ∧
    (∃ p ∈ P, p.1 = (b : ℤ) - 1) ∧
    (∃ p ∈ P, p.2 = 0) ∧
    (∃ p ∈ P, p.2 = (h : ℤ) - 1)

/-- Logical characterization of `IsInscribedPolyomino`. -/
@[simp, grind =] lemma isInscribedPolyomino_iff {b h : ℕ} {P : Finset (ℤ × ℤ)} :
    IsInscribedPolyomino b h P ↔
      IsPolyomino P ∧ P ⊆ rectCells b h ∧
        (∃ p ∈ P, p.1 = 0) ∧
        (∃ p ∈ P, p.1 = (b : ℤ) - 1) ∧
        (∃ p ∈ P, p.2 = 0) ∧
        (∃ p ∈ P, p.2 = (h : ℤ) - 1) := Iff.rfl

/-- An inscribed polyomino in a $b \times h$ rectangle has width $b > 0$ and height $h > 0$. -/
lemma IsInscribedPolyomino.pos_dims {b h : ℕ} {P : Finset (ℤ × ℤ)}
    (hP : IsInscribedPolyomino b h P) : 0 < b ∧ 0 < h := by
  obtain ⟨hpoly, hsub, _, _, _, _⟩ := hP
  obtain ⟨p, hp⟩ := hpoly.nonempty
  have hmem := mem_rectCells.mp (hsub hp)
  omega

/-- Every horizontal row $r \in \{0, \dots, h - 1\}$ of a polyomino inscribed in a $b \times h$
rectangle contains at least one cell of $P$. -/
lemma IsInscribedPolyomino.row_nonempty {b h : ℕ} {P : Finset (ℤ × ℤ)}
    (hP : IsInscribedPolyomino b h P) {r : ℕ} (hr : r < h) :
    ∃ c : ℕ, c < b ∧ ((c : ℤ), (r : ℤ)) ∈ P := by
  obtain ⟨hpoly, hsub, _, _, ⟨p0, hp0, hp0y⟩, ⟨pt, hpt, hpty⟩⟩ := hP
  have hreach := hpoly.connected.preconnected ⟨p0, hp0⟩ ⟨pt, hpt⟩
  obtain ⟨w⟩ := hreach
  have hstep : ∀ (u v : P) (walk : (polyominoGraph P).Walk u v) (y : ℤ),
      u.1.2 ≤ y → y ≤ v.1.2 → ∃ z ∈ walk.support, z.1.2 = y := by
    intro u v walk
    induction walk with
    | nil =>
      intro y h1 h2
      refine ⟨_, SimpleGraph.Walk.start_mem_support _, by omega⟩
    | @cons a d c hadj rest ih =>
      intro y h1 h2
      have hdiff : a.1.2 = d.1.2 ∨ a.1.2 = d.1.2 + 1 ∨ a.1.2 = d.1.2 - 1 := by
        rw [polyominoGraph_adj, gridGraphZ2_adj_iff] at hadj
        omega
      by_cases hay : a.1.2 = y
      · exact ⟨a, SimpleGraph.Walk.start_mem_support _, hay⟩
      · have hdy : d.1.2 ≤ y := by omega
        obtain ⟨z, hz, hzy⟩ := ih y hdy h2
        exact ⟨z, List.mem_cons_of_mem a hz, hzy⟩
  obtain ⟨z, -, hzy⟩ := hstep ⟨p0, hp0⟩ ⟨pt, hpt⟩ w (r : ℤ)
    (by change p0.2 ≤ (r : ℤ); omega) (by change (r : ℤ) ≤ pt.2; omega)
  have hzmem := mem_rectCells.mp (hsub z.2)
  refine ⟨z.1.1.toNat, by omega, ?_⟩
  have hzx : ((z.1.1.toNat : ℤ), (r : ℤ)) = z.1 := Prod.ext (by omega) hzy.symm
  rw [hzx]
  exact z.2

/-- The type of polyominoes inscribed in a $b \times h$ rectangle. -/
abbrev InscribedPolyomino (b h : ℕ) : Type :=
  { P : Finset (ℤ × ℤ) // IsInscribedPolyomino b h P }

/-- Number of $1$'s (selected cells) in a binary row word
$u : \mathrm{Fin}\,b \to \mathrm{Bool}$. -/
def rowWeight {b : ℕ} (u : Fin b → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin b ↦ u i = true).card

/-- Definitional unfolding of `rowWeight`. -/
lemma rowWeight_def {b : ℕ} (u : Fin b → Bool) :
    rowWeight u = (Finset.univ.filter fun i : Fin b ↦ u i = true).card := rfl

/-- A binary row word has positive weight iff some cell is selected. -/
@[simp, grind =] lemma rowWeight_pos_iff {b : ℕ} {u : Fin b → Bool} :
    0 < rowWeight u ↔ ∃ i : Fin b, u i = true := by
  simp [rowWeight_def, Finset.card_pos, Finset.Nonempty]

/-- The alphabet $\Sigma_b = \{u \in \{0, 1\}^b : |u|_1 > 0\}$ of nonempty binary rows of width $b$.
-/
abbrev PolyominoRow (b : ℕ) : Type :=
  { u : Fin b → Bool // 0 < rowWeight u }

/-- The `Finset` of lattice cells in $\{0, \dots, b - 1\} \times \{0, \dots, h - 1\}$ encoded by a
stack of $h$ binary rows read from top ($y = h - 1$, list index $0$) to bottom ($y = 0$, list
index $h - 1$). -/
def cellsOfRows {b : ℕ} (rows : List (Fin b → Bool)) : Finset (ℤ × ℤ) :=
  ((Finset.univ : Finset (Fin b × Fin rows.length)).filter
    (fun p ↦ rows[p.2] p.1 = true)).image
    (fun p ↦ ((p.1.1 : ℤ), ((rows.length - 1 - p.2.1 : ℕ) : ℤ)))

/-- Definitional unfolding of `cellsOfRows`. -/
lemma cellsOfRows_def {b : ℕ} (rows : List (Fin b → Bool)) :
    cellsOfRows rows =
      ((Finset.univ : Finset (Fin b × Fin rows.length)).filter
        (fun p ↦ rows[p.2] p.1 = true)).image
        (fun p ↦ ((p.1.1 : ℤ), ((rows.length - 1 - p.2.1 : ℕ) : ℤ))) := rfl

/-- Membership characterization for `cellsOfRows`. -/
lemma mem_cellsOfRows {b : ℕ} {rows : List (Fin b → Bool)} {z : ℤ × ℤ} :
    z ∈ cellsOfRows rows ↔
      ∃ (c : Fin b) (k : Fin rows.length),
        rows[k] c = true ∧ z = ((c.1 : ℤ), ((rows.length - 1 - k.1 : ℕ) : ℤ)) := by
  simp only [cellsOfRows_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨c, k, h1, h2⟩ ↦ ⟨c, k, h1, h2.symm⟩, fun ⟨c, k, h1, h2⟩ ↦ ⟨c, k, h1, h2.symm⟩⟩

/-- Every cell of `cellsOfRows` lies inside `rectCells b rows.length`. -/
lemma cellsOfRows_subset_rectCells {b : ℕ} (rows : List (Fin b → Bool)) :
    cellsOfRows rows ⊆ rectCells b rows.length := by
  intro z hz
  obtain ⟨c, k, -, rfl⟩ := mem_cellsOfRows.mp hz
  rw [mem_rectCells]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr c.2, Int.natCast_nonneg _,
    Int.ofNat_lt.mpr (by omega)⟩

/-- The `Finset` of lattice cells encoded by a stack of words in $\Sigma_b$. -/
def polyominoOfStack {b : ℕ} (stack : List (PolyominoRow b)) : Finset (ℤ × ℤ) :=
  cellsOfRows (stack.map Subtype.val)

/-- Definitional unfolding of `polyominoOfStack`. -/
lemma polyominoOfStack_def {b : ℕ} (stack : List (PolyominoRow b)) :
    polyominoOfStack stack = cellsOfRows (stack.map Subtype.val) := rfl

/-- Membership characterization for `polyominoOfStack`. -/
lemma mem_polyominoOfStack {b : ℕ} {stack : List (PolyominoRow b)} {z : ℤ × ℤ} :
    z ∈ polyominoOfStack stack ↔
      ∃ (c : Fin b) (k : Fin stack.length),
        (stack[k]).1 c = true ∧ z = ((c.1 : ℤ), ((stack.length - 1 - k.1 : ℕ) : ℤ)) := by
  rw [polyominoOfStack_def, mem_cellsOfRows]
  constructor
  · rintro ⟨c, ⟨k, hk⟩, hrow, rfl⟩
    have hk' : k < stack.length := by simpa using hk
    refine ⟨c, ⟨k, hk'⟩, ?_, by simp⟩
    simpa using hrow
  · rintro ⟨c, ⟨k, hk⟩, hrow, rfl⟩
    refine ⟨c, ⟨k, by simpa using hk⟩, ?_, by simp⟩
    simpa using hrow

/-- The top-to-bottom stack of $h$ binary rows extracted from a cell set $P \subseteq \mathbb{Z}^2$
in width $b$ and height $h$. -/
def rowsOfCells (b h : ℕ) (P : Finset (ℤ × ℤ)) : List (Fin b → Bool) :=
  List.ofFn fun k : Fin h ↦ fun c : Fin b ↦ decide (((c.1 : ℤ), ((h - 1 - k.1 : ℕ) : ℤ)) ∈ P)

/-- Definitional unfolding of `rowsOfCells`. -/
lemma rowsOfCells_def (b h : ℕ) (P : Finset (ℤ × ℤ)) :
    rowsOfCells b h P =
      List.ofFn fun k : Fin h ↦ fun c : Fin b ↦
        decide (((c.1 : ℤ), ((h - 1 - k.1 : ℕ) : ℤ)) ∈ P) := rfl

/-- Length of `rowsOfCells`. -/
@[simp, grind =] lemma length_rowsOfCells (b h : ℕ) (P : Finset (ℤ × ℤ)) :
    (rowsOfCells b h P).length = h := by
  simp [rowsOfCells_def]

/-- Element access on `rowsOfCells`. -/
lemma getElem_rowsOfCells {b h : ℕ} {P : Finset (ℤ × ℤ)} {k : ℕ}
    (hk : k < (rowsOfCells b h P).length) (c : Fin b) :
    (rowsOfCells b h P)[k] c = decide (((c.1 : ℤ), ((h - 1 - k : ℕ) : ℤ)) ∈ P) := by
  have hk' : k < h := by rwa [length_rowsOfCells] at hk
  have h1 : (rowsOfCells b h P)[k] =
      (List.ofFn fun j : Fin h ↦ fun d : Fin b ↦
        decide (((d.1 : ℤ), ((h - 1 - j.1 : ℕ) : ℤ)) ∈ P))[k]'(by simpa using hk') := by
    simp [rowsOfCells_def]
  rw [h1, List.getElem_ofFn]

/-- Recovering `rowsOfCells` from `cellsOfRows` is an exact left inverse. -/
lemma rowsOfCells_cellsOfRows {b : ℕ} (rows : List (Fin b → Bool)) :
    rowsOfCells b rows.length (cellsOfRows rows) = rows := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    funext c
    rw [getElem_rowsOfCells hk1 c, Bool.eq_iff_iff, decide_eq_true_iff, mem_cellsOfRows]
    constructor
    · rintro ⟨c', k', hrow, heq⟩
      have hc : c' = c := Fin.ext (by have := congrArg Prod.fst heq; omega)
      have hk' : k' = ⟨k, hk2⟩ := Fin.ext (by
        have h1 := congrArg Prod.snd heq
        have h2 := k'.2
        dsimp only at h1 ⊢
        omega)
      subst hc hk'
      exact hrow
    · intro hrow
      exact ⟨c, ⟨k, hk2⟩, hrow, rfl⟩

/-- Recovering `cellsOfRows` from `rowsOfCells` is exact on subsets of `rectCells b h`. -/
lemma cellsOfRows_rowsOfCells {b h : ℕ} {P : Finset (ℤ × ℤ)} (hsub : P ⊆ rectCells b h) :
    cellsOfRows (rowsOfCells b h P) = P := by
  ext z
  rw [mem_cellsOfRows]
  constructor
  · rintro ⟨c, k, hrow, rfl⟩
    have h1 := getElem_rowsOfCells k.2 c
    change (rowsOfCells b h P)[k.1] c = true at hrow
    rw [h1, decide_eq_true_iff] at hrow
    simpa [length_rowsOfCells] using hrow
  · intro hz
    have hmem := mem_rectCells.mp (hsub hz)
    let c : Fin b := ⟨z.1.toNat, by omega⟩
    let k : Fin (rowsOfCells b h P).length := ⟨h - 1 - z.2.toNat, by simp; omega⟩
    refine ⟨c, k, ?_, ?_⟩
    · change (rowsOfCells b h P)[k.1] c = true
      rw [getElem_rowsOfCells k.2 c, decide_eq_true_iff]
      have hcoord : ((c.1 : ℤ), ((h - 1 - k.1 : ℕ) : ℤ)) = z :=
        Prod.ext (by simp [c]; omega) (by simp [k]; omega)
      rw [hcoord]
      exact hz
    · simp only [length_rowsOfCells, c, k]
      exact Prod.ext (by omega) (by omega)

/-- Every row of `rowsOfCells b h P` has positive weight when $P$ is inscribed in $b \times h$. -/
lemma rowWeight_pos_of_isInscribedPolyomino {b h : ℕ} {P : Finset (ℤ × ℤ)}
    (hP : IsInscribedPolyomino b h P) (k : Fin h) :
    0 < rowWeight (fun c : Fin b ↦ decide (((c.1 : ℤ), ((h - 1 - k.1 : ℕ) : ℤ)) ∈ P)) := by
  rw [rowWeight_pos_iff]
  obtain ⟨c, hc, hmem⟩ := hP.row_nonempty (r := h - 1 - k.1) (by omega)
  exact ⟨⟨c, hc⟩, decide_eq_true hmem⟩

/-- The stack of words in $\Sigma_b$ of length $h$ associated to an inscribed polyomino. -/
def stackOfPolyomino {b h : ℕ} (P : InscribedPolyomino b h) : List (PolyominoRow b) :=
  List.ofFn fun k : Fin h ↦
    ⟨fun c : Fin b ↦ decide (((c.1 : ℤ), ((h - 1 - k.1 : ℕ) : ℤ)) ∈ P.1),
      rowWeight_pos_of_isInscribedPolyomino P.2 k⟩

/-- Definitional unfolding of `stackOfPolyomino`. -/
lemma stackOfPolyomino_def {b h : ℕ} (P : InscribedPolyomino b h) :
    stackOfPolyomino P =
      List.ofFn fun k : Fin h ↦
        ⟨fun c : Fin b ↦ decide (((c.1 : ℤ), ((h - 1 - k.1 : ℕ) : ℤ)) ∈ P.1),
          rowWeight_pos_of_isInscribedPolyomino P.2 k⟩ := rfl

/-- Length of `stackOfPolyomino`. -/
@[simp, grind =] lemma length_stackOfPolyomino {b h : ℕ} (P : InscribedPolyomino b h) :
    (stackOfPolyomino P).length = h := by
  simp [stackOfPolyomino_def]

/-- `polyominoOfStack` is a left inverse to `stackOfPolyomino`. -/
@[simp, grind =] lemma polyominoOfStack_stackOfPolyomino {b h : ℕ} (P : InscribedPolyomino b h) :
    polyominoOfStack (stackOfPolyomino P) = P.1 := by
  rw [polyominoOfStack_def]
  have hmap : (stackOfPolyomino P).map Subtype.val = rowsOfCells b h P.1 := by
    rw [stackOfPolyomino_def, rowsOfCells_def, List.map_ofFn]
    rfl
  rw [hmap]
  exact cellsOfRows_rowsOfCells P.2.2.1

/-- `polyominoOfStack` is injective on stacks of words of the same length (and in fact on all
stacks in $\Sigma_b^*$, since every row is nonempty so the height $h$ is uniquely determined). -/
lemma polyominoOfStack_injective {b : ℕ} :
    Function.Injective (polyominoOfStack (b := b)) := by
  intro s₁ s₂ h
  have hlen : s₁.length = s₂.length := by
    by_contra hne
    wlog hlt : s₁.length < s₂.length generalizing s₁ s₂
    · exact this h.symm (Ne.symm hne) (by omega)
    have hpos : 0 < s₂.length := by omega
    obtain ⟨c, hc⟩ := rowWeight_pos_iff.mp (s₂[0]'hpos).2
    have hmem2 : ((c.1 : ℤ), ((s₂.length - 1 - 0 : ℕ) : ℤ)) ∈ polyominoOfStack s₂ :=
      mem_polyominoOfStack.mpr ⟨c, ⟨0, hpos⟩, hc, rfl⟩
    rw [← h] at hmem2
    have hrect := mem_rectCells.mp (cellsOfRows_subset_rectCells (s₁.map Subtype.val) hmem2)
    simp only [List.length_map] at hrect
    omega
  have hrows : s₁.map Subtype.val = s₂.map Subtype.val := by
    have h1 := rowsOfCells_cellsOfRows (s₁.map Subtype.val)
    have h2 := rowsOfCells_cellsOfRows (s₂.map Subtype.val)
    simp only [List.length_map] at h1 h2
    rw [← h1, ← h2, hlen, ← polyominoOfStack_def, ← polyominoOfStack_def, h]
  exact List.map_injective_iff.mpr Subtype.val_injective hrows

end InscribedPolyomino

/-! ### Row-State Words, State Triplets $\mathcal{T}_b$, Equivalence $\equiv$, and $Q_b$ -/

section StateSpace

/-- The maximum connected-component label $\lceil b / 2 \rceil = (b + 1) / 2$ for width $b$. -/
def maxCompLabel (b : ℕ) : ℕ := (b + 1) / 2

/-- Definitional unfolding of `maxCompLabel`. -/
lemma maxCompLabel_def (b : ℕ) : maxCompLabel b = (b + 1) / 2 := rfl

/-- Basic values of `maxCompLabel`. -/
@[simp, grind =] lemma maxCompLabel_zero : maxCompLabel 0 = 0 := rfl

/-- `maxCompLabel 1 = 1`. -/
@[simp, grind =] lemma maxCompLabel_one : maxCompLabel 1 = 1 := rfl

/-- A row-state word $w \in \{0, 1, \dots, \lceil b / 2 \rceil\}^b$. -/
abbrev RowWord (b : ℕ) : Type := Fin b → Fin (maxCompLabel b + 1)

/-- The all-zero row-state word $0^b$. -/
def zeroRowWord (b : ℕ) : RowWord b := fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩

/-- Definitional unfolding of `zeroRowWord`. -/
lemma zeroRowWord_def (b : ℕ) : zeroRowWord b = fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩ := rfl

/-- Evaluation of `zeroRowWord`. -/
@[simp, grind =] lemma zeroRowWord_apply {b : ℕ} (i : Fin b) :
    (zeroRowWord b i).1 = 0 := rfl

/-- The set $\mathrm{Pos}_a(w) = \{i \in \mathrm{Fin}\,b \mid w_i = a\}$ of positions carrying
label $a$ in $w$. -/
def posSet {b : ℕ} {α : Type*} [DecidableEq α] (a : α) (w : Fin b → α) : Finset (Fin b) :=
  Finset.univ.filter fun i ↦ w i = a

/-- Definitional unfolding of `posSet`. -/
lemma posSet_def {b : ℕ} {α : Type*} [DecidableEq α] (a : α) (w : Fin b → α) :
    posSet a w = Finset.univ.filter fun i ↦ w i = a := rfl

/-- Membership characterization for `posSet`. -/
@[simp, grind =] lemma mem_posSet {b : ℕ} {α : Type*} [DecidableEq α]
    {a : α} {w : Fin b → α} {i : Fin b} :
    i ∈ posSet a w ↔ w i = a := by
  simp [posSet_def]

/-- The *Separation* condition on a row-state word $w$: any two horizontally adjacent nonzero
entries must carry the same component label. -/
def RowWord.IsSeparated {b : ℕ} (w : RowWord b) : Prop :=
  ∀ i j : Fin b, i.1 + 1 = j.1 → (w i).1 ≠ 0 → (w j).1 ≠ 0 → w i = w j

/-- Logical characterization of `RowWord.IsSeparated`. -/
@[simp, grind =] lemma RowWord.isSeparated_iff {b : ℕ} {w : RowWord b} :
    w.IsSeparated ↔
      ∀ i j : Fin b, i.1 + 1 = j.1 → (w i).1 ≠ 0 → (w j).1 ≠ 0 → w i = w j := Iff.rfl

/-- Decidability of `RowWord.IsSeparated`. -/
instance instDecidablePredRowWordIsSeparated {b : ℕ} :
    DecidablePred (RowWord.IsSeparated (b := b)) := fun _ ↦
  inferInstanceAs (Decidable (∀ i j : Fin b, i.1 + 1 = j.1 → _))

/-- The *Non-crossing* condition on a row-state word $w$: there are no positions $i < k < j < l$
in $\mathrm{Fin}\,b$ with nonzero labels $w_i = w_j \neq 0$ and $w_k = w_l \neq 0$ unless
$w_i = w_k$. -/
def RowWord.IsNoncrossing {b : ℕ} (w : RowWord b) : Prop :=
  ∀ i k j l : Fin b, i < k → k < j → j < l →
    (w i).1 ≠ 0 → (w k).1 ≠ 0 → w i = w j → w k = w l → w i = w k

/-- Logical characterization of `RowWord.IsNoncrossing`. -/
@[simp, grind =] lemma RowWord.isNoncrossing_iff {b : ℕ} {w : RowWord b} :
    w.IsNoncrossing ↔
      ∀ i k j l : Fin b, i < k → k < j → j < l →
        (w i).1 ≠ 0 → (w k).1 ≠ 0 → w i = w j → w k = w l → w i = w k := Iff.rfl

/-- Decidability of `RowWord.IsNoncrossing`. -/
instance instDecidablePredRowWordIsNoncrossing {b : ℕ} :
    DecidablePred (RowWord.IsNoncrossing (b := b)) := fun _ ↦
  inferInstanceAs (Decidable (∀ _ _ _ _ : Fin b, _))

/-- The *Empty row*, *Inscription*, *Separation*, and *Non-crossing* conditions defining
$\mathcal{T}_b$. -/
def IsValidStateTuple {b : ℕ} (w : RowWord b) (l r : Bool) : Prop :=
  (w = zeroRowWord b → l = false ∧ r = false) ∧
  (∀ h0 : 0 < b, (w ⟨0, h0⟩).1 ≠ 0 → l = true) ∧
  (∀ h0 : 0 < b, (w ⟨b - 1, Nat.sub_lt h0 Nat.one_pos⟩).1 ≠ 0 → r = true) ∧
  w.IsSeparated ∧
  w.IsNoncrossing

/-- Logical characterization of `IsValidStateTuple`. -/
@[simp, grind =] lemma isValidStateTuple_iff {b : ℕ} {w : RowWord b} {l r : Bool} :
    IsValidStateTuple w l r ↔
      (w = zeroRowWord b → l = false ∧ r = false) ∧
      (∀ h0 : 0 < b, (w ⟨0, h0⟩).1 ≠ 0 → l = true) ∧
      (∀ h0 : 0 < b, (w ⟨b - 1, Nat.sub_lt h0 Nat.one_pos⟩).1 ≠ 0 → r = true) ∧
      w.IsSeparated ∧
      w.IsNoncrossing := Iff.rfl

/-- Decidability of `IsValidStateTuple`. -/
instance instDecidableIsValidStateTuple {b : ℕ} (w : RowWord b) (l r : Bool) :
    Decidable (IsValidStateTuple w l r) := by
  unfold IsValidStateTuple
  infer_instance

/-- The permutation action of $\sigma \in \mathfrak{S}_{\lceil b/2 \rceil}$ on labels in
$\{0, 1, \dots, \lceil b/2 \rceil\}$, fixing $0$ and mapping $a + 1 \mapsto \sigma(a) + 1$. -/
def applyLabelPerm {b : ℕ} (σ : Equiv.Perm (Fin (maxCompLabel b)))
    (x : Fin (maxCompLabel b + 1)) : Fin (maxCompLabel b + 1) :=
  if h : x.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
  else ⟨(σ ⟨x.1 - 1, by omega⟩).1 + 1, Nat.succ_lt_succ (σ _).2⟩

/-- Definitional unfolding of `applyLabelPerm`. -/
lemma applyLabelPerm_def {b : ℕ} (σ : Equiv.Perm (Fin (maxCompLabel b)))
    (x : Fin (maxCompLabel b + 1)) :
    applyLabelPerm σ x =
      if h : x.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
      else ⟨(σ ⟨x.1 - 1, by omega⟩).1 + 1, Nat.succ_lt_succ (σ _).2⟩ := rfl

/-- `applyLabelPerm` fixes $0$. -/
lemma applyLabelPerm_zero {b : ℕ} (σ : Equiv.Perm (Fin (maxCompLabel b))) :
    applyLabelPerm σ ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := by
  simp [applyLabelPerm_def]

/-- `applyLabelPerm` maps $a + 1$ to $\sigma(a) + 1$. -/
@[simp, grind =] lemma applyLabelPerm_succ {b : ℕ} (σ : Equiv.Perm (Fin (maxCompLabel b)))
    (a : Fin (maxCompLabel b)) :
    applyLabelPerm σ ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩ =
      ⟨(σ a).1 + 1, Nat.succ_lt_succ (σ a).2⟩ := by
  simp [applyLabelPerm_def]

/-- `applyLabelPerm` preserves zero versus nonzero labels. -/
lemma applyLabelPerm_val_eq_zero_iff {b : ℕ}
    (σ : Equiv.Perm (Fin (maxCompLabel b))) (x : Fin (maxCompLabel b + 1)) :
    (applyLabelPerm σ x).1 = 0 ↔ x.1 = 0 := by
  rw [applyLabelPerm_def]
  split_ifs with h <;> simp [h]

/-- `applyLabelPerm` is a group action on labels: identity acts trivially. -/
@[simp, grind =] lemma applyLabelPerm_one {b : ℕ} (x : Fin (maxCompLabel b + 1)) :
    applyLabelPerm (1 : Equiv.Perm (Fin (maxCompLabel b))) x = x := by
  rw [applyLabelPerm_def]
  split_ifs with h
  · exact Fin.ext h.symm
  · apply Fin.ext; simp; omega

/-- `applyLabelPerm` respects permutation composition. -/
lemma applyLabelPerm_mul {b : ℕ} (σ τ : Equiv.Perm (Fin (maxCompLabel b)))
    (x : Fin (maxCompLabel b + 1)) :
    applyLabelPerm (σ * τ) x = applyLabelPerm σ (applyLabelPerm τ x) := by
  rw [applyLabelPerm_def]
  split_ifs with h
  · simp [applyLabelPerm_def, h]
  · simp [applyLabelPerm_def, h]

/-- `applyLabelPerm σ` is injective. -/
lemma applyLabelPerm_injective {b : ℕ} (σ : Equiv.Perm (Fin (maxCompLabel b))) :
    Function.Injective (applyLabelPerm σ) := by
  intro x y hxy
  have h := congrArg (applyLabelPerm σ⁻¹) hxy
  rw [← applyLabelPerm_mul, ← applyLabelPerm_mul, inv_mul_cancel, applyLabelPerm_one,
    applyLabelPerm_one] at h
  exact h

/-- Marin's relabeling equivalence $w \equiv w'$ on row-state words:
(i) $\mathrm{Pos}_0(w) = \mathrm{Pos}_0(w')$, and
(ii) there exists $\sigma \in \mathfrak{S}_{\lceil b/2 \rceil}$ such that
$\mathrm{Pos}_a(w) = \mathrm{Pos}_{\sigma(a)}(w')$ for all $a \in \{1, \dots, \lceil b/2 \rceil\}$.
-/
def RowWord.Equiv {b : ℕ} (w w' : RowWord b) : Prop :=
  posSet (⟨0, Nat.zero_lt_succ _⟩ : Fin (maxCompLabel b + 1)) w =
      posSet ⟨0, Nat.zero_lt_succ _⟩ w' ∧
    ∃ σ : Equiv.Perm (Fin (maxCompLabel b)),
      ∀ a : Fin (maxCompLabel b),
        posSet (⟨a.1 + 1, Nat.succ_lt_succ a.2⟩ : Fin (maxCompLabel b + 1)) w =
          posSet ⟨(σ a).1 + 1, Nat.succ_lt_succ (σ a).2⟩ w'

/-- Pointwise characterization of `RowWord.Equiv`: $w \equiv w'$ iff $w' = \sigma \circ w$ for
some label permutation $\sigma \in \mathfrak{S}_{\lceil b/2 \rceil}$. -/
lemma RowWord.equiv_iff_exists_perm {b : ℕ} {w w' : RowWord b} :
    w.Equiv w' ↔
      ∃ σ : Equiv.Perm (Fin (maxCompLabel b)), ∀ i : Fin b, w' i = applyLabelPerm σ (w i) := by
  constructor
  · rintro ⟨h0, σ, hσ⟩
    refine ⟨σ, fun i ↦ ?_⟩
    by_cases hw : (w i).1 = 0
    · have hi : i ∈ posSet ⟨0, Nat.zero_lt_succ _⟩ w := by simp [Fin.ext_iff, hw]
      rw [h0, mem_posSet] at hi
      rw [hi, applyLabelPerm_def, dite_eq_left hw]
    · let a : Fin (maxCompLabel b) := ⟨(w i).1 - 1, by omega⟩
      have hi : i ∈ posSet ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩ w := by
        rw [mem_posSet]; apply Fin.ext; simp [a]; omega
      rw [hσ a, mem_posSet] at hi
      rw [hi, applyLabelPerm_def, dite_eq_right hw]
  · rintro ⟨σ, hσ⟩
    refine ⟨?_, σ, ?_⟩
    · ext i
      simp only [mem_posSet, hσ i, Fin.ext_iff, applyLabelPerm_val_eq_zero_iff]
    · intro a
      ext i
      simp only [mem_posSet, hσ i]
      constructor
      · intro hwi; rw [hwi, applyLabelPerm_succ]
      · intro hwi
        rw [← applyLabelPerm_succ σ a] at hwi
        exact applyLabelPerm_injective σ hwi

/-- `RowWord.Equiv` is reflexive. -/
lemma RowWord.Equiv.refl {b : ℕ} (w : RowWord b) : w.Equiv w :=
  RowWord.equiv_iff_exists_perm.mpr ⟨1, fun i ↦ (applyLabelPerm_one (w i)).symm⟩

/-- `RowWord.Equiv` is symmetric. -/
lemma RowWord.Equiv.symm {b : ℕ} {w w' : RowWord b} (h : w.Equiv w') : w'.Equiv w := by
  obtain ⟨σ, hσ⟩ := RowWord.equiv_iff_exists_perm.mp h
  refine RowWord.equiv_iff_exists_perm.mpr ⟨σ⁻¹, fun i ↦ ?_⟩
  rw [hσ i, ← applyLabelPerm_mul, inv_mul_cancel, applyLabelPerm_one]

/-- `RowWord.Equiv` is transitive. -/
lemma RowWord.Equiv.trans {b : ℕ} {w₁ w₂ w₃ : RowWord b}
    (h12 : w₁.Equiv w₂) (h23 : w₂.Equiv w₃) : w₁.Equiv w₃ := by
  obtain ⟨σ, hσ⟩ := RowWord.equiv_iff_exists_perm.mp h12
  obtain ⟨τ, hτ⟩ := RowWord.equiv_iff_exists_perm.mp h23
  refine RowWord.equiv_iff_exists_perm.mpr ⟨τ * σ, fun i ↦ ?_⟩
  rw [hτ i, hσ i, applyLabelPerm_mul]

/-- `RowWord.Equiv` is an equivalence relation. -/
lemma RowWord.equiv_equivalence (b : ℕ) : Equivalence (RowWord.Equiv (b := b)) :=
  ⟨RowWord.Equiv.refl, RowWord.Equiv.symm, RowWord.Equiv.trans⟩

/-- `RowWord.Equiv` preserves `IsSeparated`. -/
lemma RowWord.Equiv.isSeparated {b : ℕ} {w w' : RowWord b}
    (heq : w.Equiv w') (hsep : w.IsSeparated) : w'.IsSeparated := by
  obtain ⟨σ, hσ⟩ := RowWord.equiv_iff_exists_perm.mp heq
  intro i j hij hwi hwj
  rw [hσ i, hσ j]
  have hwi' : (w i).1 ≠ 0 :=
    fun hz ↦ hwi ((hσ i).symm ▸ (applyLabelPerm_val_eq_zero_iff σ _).mpr hz)
  have hwj' : (w j).1 ≠ 0 :=
    fun hz ↦ hwj ((hσ j).symm ▸ (applyLabelPerm_val_eq_zero_iff σ _).mpr hz)
  exact congrArg (applyLabelPerm σ) (hsep i j hij hwi' hwj')

/-- `RowWord.Equiv` preserves `IsNoncrossing`. -/
lemma RowWord.Equiv.isNoncrossing {b : ℕ} {w w' : RowWord b}
    (heq : w.Equiv w') (hnc : w.IsNoncrossing) : w'.IsNoncrossing := by
  obtain ⟨σ, hσ⟩ := RowWord.equiv_iff_exists_perm.mp heq
  intro i k j l hik hkj hjl hwi hwk hwij hwkl
  rw [hσ i, hσ j] at hwij
  rw [hσ k, hσ l] at hwkl
  have hwi' : (w i).1 ≠ 0 :=
    fun hz ↦ hwi ((hσ i).symm ▸ (applyLabelPerm_val_eq_zero_iff σ _).mpr hz)
  have hwk' : (w k).1 ≠ 0 :=
    fun hz ↦ hwk ((hσ k).symm ▸ (applyLabelPerm_val_eq_zero_iff σ _).mpr hz)
  rw [hσ i, hσ k]
  exact congrArg (applyLabelPerm σ)
    (hnc i k j l hik hkj hjl hwi' hwk' (applyLabelPerm_injective σ hwij)
      (applyLabelPerm_injective σ hwkl))

/-- `RowWord.Equiv` preserves `IsValidStateTuple`. -/
lemma RowWord.Equiv.isValidStateTuple {b : ℕ} {w w' : RowWord b} {l r : Bool}
    (heq : w.Equiv w') (hv : IsValidStateTuple w l r) : IsValidStateTuple w' l r := by
  obtain ⟨σ, hσ⟩ := RowWord.equiv_iff_exists_perm.mp heq
  obtain ⟨hemp, hl, hr, hsep, hnc⟩ := hv
  refine ⟨fun hw' ↦ hemp ?_, fun h0 h1 ↦ hl h0 ?_, fun h0 h1 ↦ hr h0 ?_,
    heq.isSeparated hsep, heq.isNoncrossing hnc⟩
  · funext i
    have hi : (w' i).1 = 0 := by rw [hw']; rfl
    rw [hσ i, applyLabelPerm_val_eq_zero_iff] at hi
    exact Fin.ext hi
  · intro h0'; exact h1 ((hσ _).symm ▸ (applyLabelPerm_val_eq_zero_iff σ _).mpr h0')
  · intro h0'; exact h1 ((hσ _).symm ▸ (applyLabelPerm_val_eq_zero_iff σ _).mpr h0')

/-- Restricted-growth (canonical) condition on a row-state word $w$: whenever $w_i \ge 2$, every
smaller positive label $1 \le m < w_i$ already occurs at some position $j < i$. Equivalently,
first occurrences of nonzero labels appear in strictly increasing order $1, 2, \dots$. -/
def RowWord.IsCanonical {b : ℕ} (w : RowWord b) : Prop :=
  ∀ i : Fin b, ∀ m : ℕ, 1 ≤ m → m < (w i).1 → ∃ j : Fin b, j < i ∧ (w j).1 = m

/-- Logical characterization of `RowWord.IsCanonical`. -/
@[simp, grind =] lemma RowWord.isCanonical_iff {b : ℕ} {w : RowWord b} :
    w.IsCanonical ↔
      ∀ i : Fin b, ∀ m : ℕ, 1 ≤ m → m < (w i).1 → ∃ j : Fin b, j < i ∧ (w j).1 = m := Iff.rfl

/-- Decidability of `RowWord.IsCanonical`. -/
instance instDecidablePredRowWordIsCanonical {b : ℕ} :
    DecidablePred (RowWord.IsCanonical (b := b)) := fun w ↦
  decidable_of_iff
    (∀ i : Fin b, ∀ m : Fin (maxCompLabel b + 1),
      1 ≤ m.1 → m.1 < (w i).1 → ∃ j : Fin b, j < i ∧ (w j).1 = m.1)
    ⟨fun h i m hm1 hm2 ↦ h i ⟨m, lt_trans hm2 (w i).2⟩ hm1 hm2,
     fun h i m hm1 hm2 ↦ h i m.1 hm1 hm2⟩

/-- The all-zero word is canonical. -/
lemma RowWord.isCanonical_zeroRowWord (b : ℕ) :
    (zeroRowWord b).IsCanonical := by
  intro i m hm1 hm2
  simp only [zeroRowWord_apply] at hm2
  omega

/-- Every word taking values only in $\{0, 1\}$ is canonical. -/
lemma RowWord.isCanonical_of_le_one {b : ℕ} {w : RowWord b} (hw : ∀ i, (w i).1 ≤ 1) :
    w.IsCanonical := by
  intro i m hm1 hm2
  have := hw i
  omega

/-- Every canonical word has entries bounded by `1 +` the number of distinct nonzero labels
preceding it; in particular, if two canonical words are equivalent under `RowWord.Equiv`, they
are equal. -/
lemma RowWord.eq_of_equiv_of_isCanonical {b : ℕ} {w w' : RowWord b}
    (heq : w.Equiv w') (hw : w.IsCanonical) (hw' : w'.IsCanonical) : w = w' := by
  obtain ⟨σ, hσ⟩ := RowWord.equiv_iff_exists_perm.mp heq
  funext i
  induction hidx : i.1 using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases h0 : (w i).1 = 0
    · rw [hσ i, applyLabelPerm_def, dite_eq_left h0]
      exact Fin.ext h0
    · have h0' : (w' i).1 ≠ 0 := fun hz ↦ h0 ((applyLabelPerm_val_eq_zero_iff σ (w i)).mp
        (by rwa [← hσ i]))
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨j, hji, hw'j⟩ := hw' i (w i).1 (by omega) hlt
        have hj : w j = w' j := ih j.1 (by omega) j rfl
        have hwij : w' j = w' i := by
          rw [hσ j, hσ i]
          have : w j = w i := Fin.ext (by rw [hj, hw'j])
          rw [this]
        have : (w' j).1 = (w' i).1 := congrArg Fin.val hwij
        omega
      · obtain ⟨j, hji, hwj⟩ := hw i (w' i).1 (by omega) hgt
        have hj : w j = w' j := ih j.1 (by omega) j rfl
        have hwij : w j = w i := by
          apply applyLabelPerm_injective σ
          rw [← hσ j, ← hσ i]
          exact Fin.ext (by rw [← hj, hwj])
        have : (w j).1 = (w i).1 := congrArg Fin.val hwij
        omega

/-- Lexicographic order on `RowWord b` (comparing at the first index where two words differ). -/
def RowWord.LexLt {b : ℕ} (w₁ w₂ : RowWord b) : Prop :=
  ∃ i : Fin b, (∀ j : Fin b, j < i → w₁ j = w₂ j) ∧ w₁ i < w₂ i

/-- Lexicographic `≤` on `RowWord b`. -/
def RowWord.LexLe {b : ℕ} (w₁ w₂ : RowWord b) : Prop :=
  w₁ = w₂ ∨ w₁.LexLt w₂

/-- A canonical word is strictly lexicographically smaller than every distinct equivalent word. -/
lemma RowWord.lexLe_of_isCanonical_of_equiv {b : ℕ} {w w' : RowWord b}
    (hw : w.IsCanonical) (heq : w.Equiv w') : w.LexLe w' := by
  by_cases h : w = w'
  · exact Or.inl h
  · right
    obtain ⟨σ, hσ⟩ := RowWord.equiv_iff_exists_perm.mp heq
    have hex : ∃ i : Fin b, w i ≠ w' i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    let S : Finset (Fin b) := Finset.univ.filter fun i ↦ w i ≠ w' i
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀_mem : i₀ ∈ S := S.min'_mem hSne
    have hi₀_ne : w i₀ ≠ w' i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hprev : ∀ j : Fin b, j < i₀ → w j = w' j := by
      intro j hji
      by_contra hne
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact (not_lt_of_ge (S.min'_le j hmem)) hji
    refine ⟨i₀, hprev, ?_⟩
    by_contra hnotlt
    have hgt : (w' i₀).1 < (w i₀).1 := by
      have : (w i₀).1 ≠ (w' i₀).1 := fun heq' ↦ hi₀_ne (Fin.ext heq')
      have : ¬ (w i₀).1 < (w' i₀).1 := hnotlt
      omega
    have h0' : (w' i₀).1 ≠ 0 := by
      intro h0'
      have h0 : (w i₀).1 = 0 := (applyLabelPerm_val_eq_zero_iff σ (w i₀)).mp (by rwa [← hσ i₀])
      omega
    obtain ⟨j, hji, hwj⟩ := hw i₀ (w' i₀).1 (by omega) hgt
    have hj_eq : w j = w' j := hprev j hji
    have hwi_eq : w j = w i₀ := by
      apply applyLabelPerm_injective σ
      rw [← hσ j, ← hσ i₀]
      exact Fin.ext (by rw [← hj_eq, hwj])
    have : (w j).1 = (w i₀).1 := congrArg Fin.val hwi_eq
    omega

/-- One step in collecting distinct nonzero labels of `w` in order of first appearance. -/
def firstLabelsStep {b : ℕ} (w : RowWord b) (acc : List (Fin (maxCompLabel b))) (i : Fin b) :
    List (Fin (maxCompLabel b)) :=
  if h : (w i).1 = 0 then acc
  else
    let a : Fin (maxCompLabel b) := ⟨(w i).1 - 1, by omega⟩
    if a ∈ acc then acc else acc ++ [a]

/-- The list of distinct nonzero labels of $w$ in order of first appearance. -/
def firstLabels {b : ℕ} (w : RowWord b) : List (Fin (maxCompLabel b)) :=
  (List.finRange b).foldl (firstLabelsStep w) []

private lemma foldl_firstLabelsStep {b : ℕ} (w : RowWord b) (L : List (Fin b))
    (acc : List (Fin (maxCompLabel b))) (hnd : acc.Nodup) :
    let res := L.foldl (firstLabelsStep w) acc
    res.Nodup ∧
      (∀ x, x ∈ res ↔ x ∈ acc ∨ ∃ i ∈ L, (w i).1 = x.1 + 1) ∧
      (∀ k (hk : k < acc.length),
        ∃ hk' : k < res.length, res[k]'hk' = acc[k]'hk) := by
  induction L generalizing acc with
  | nil =>
    refine ⟨hnd, fun x ↦ by simp, fun k hk ↦ ⟨hk, rfl⟩⟩
  | cons i rest ih =>
    dsimp only [List.foldl_cons]
    by_cases h0 : (w i).1 = 0
    · have hstep : firstLabelsStep w acc i = acc := by simp [firstLabelsStep, h0]
      rw [hstep]
      obtain ⟨hnd', hmem', hpre'⟩ := ih acc hnd
      refine ⟨hnd', fun x ↦ ?_, hpre'⟩
      rw [hmem']
      constructor
      · rintro (hx | ⟨j, hj, hwj⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, hwj⟩
      · rintro (hx | ⟨j, hj, hwj⟩)
        · exact Or.inl hx
        · rcases List.mem_cons.mp hj with rfl | hj'
          · omega
          · exact Or.inr ⟨j, hj', hwj⟩
    · let a : Fin (maxCompLabel b) := ⟨(w i).1 - 1, by omega⟩
      by_cases hmem : a ∈ acc
      · have hstep : firstLabelsStep w acc i = acc := by
          simp [firstLabelsStep, h0, a, hmem]
        rw [hstep]
        obtain ⟨hnd', hmem', hpre'⟩ := ih acc hnd
        refine ⟨hnd', fun x ↦ ?_, hpre'⟩
        rw [hmem']
        constructor
        · rintro (hx | ⟨j, hj, hwj⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, hwj⟩
        · rintro (hx | ⟨j, hj, hwj⟩)
          · exact Or.inl hx
          · rcases List.mem_cons.mp hj with rfl | hj'
            · left
              have hx : x = a := Fin.ext (by simp [a]; omega)
              rwa [hx]
            · exact Or.inr ⟨j, hj', hwj⟩
      · have hstep : firstLabelsStep w acc i = acc ++ [a] := by
          simp [firstLabelsStep, h0, a, hmem]
        rw [hstep]
        have hnd1 : (acc ++ [a]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
          rw [List.mem_singleton.mp hy] at hxy
          exact hmem (hxy ▸ hx)
        obtain ⟨hnd', hmem', hpre'⟩ := ih (acc ++ [a]) hnd1
        refine ⟨hnd', fun x ↦ ?_, fun k hk ↦ ?_⟩
        · rw [hmem']
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ((hx | rfl) | ⟨j, hj, hwj⟩)
            · exact Or.inl hx
            · exact Or.inr ⟨i, Or.inl rfl, by simp [a]; omega⟩
            · exact Or.inr ⟨j, Or.inr hj, hwj⟩
          · rintro (hx | ⟨j, rfl | hj', hwj⟩)
            · exact Or.inl (Or.inl hx)
            · exact Or.inl (Or.inr (Fin.ext (by simp [a]; omega)))
            · exact Or.inr ⟨j, hj', hwj⟩
        · have hk1 : k < (acc ++ [a]).length := by simp; omega
          obtain ⟨hk', hget⟩ := hpre' k hk1
          refine ⟨hk', ?_⟩
          rw [hget, List.getElem_append_left hk]

/-- `firstLabels w` has no duplicate labels. -/
lemma firstLabels_nodup {b : ℕ} (w : RowWord b) : (firstLabels w).Nodup :=
  (foldl_firstLabelsStep w (List.finRange b) [] List.nodup_nil).1

private lemma mem_firstLabels_iff {b : ℕ} {w : RowWord b} {a : Fin (maxCompLabel b)} :
    a ∈ firstLabels w ↔ ∃ i : Fin b, (w i).1 = a.1 + 1 := by
  have h := (foldl_firstLabelsStep w (List.finRange b) [] List.nodup_nil).2.1 a
  simpa [firstLabels] using h

private lemma exists_lt_of_idxOf_lt_foldl {b : ℕ} (w : RowWord b)
    (i : Fin b) (hi : (w i).1 ≠ 0) (m : ℕ)
    (L : List (Fin b)) (acc : List (Fin (maxCompLabel b)))
    (hnd : acc.Nodup)
    (hord : ∀ k (hk : k < acc.length), ∃ j : Fin b, j < i ∧ (w j).1 = (acc[k]'hk).1 + 1)
    (hiL : i ∈ L) (hsorted : L.Pairwise (· < ·))
    (hm' : m < (L.foldl (firstLabelsStep w) acc).idxOf ⟨(w i).1 - 1, by omega⟩) :
    ∃ j : Fin b, j < i ∧
      (w j).1 =
        ((L.foldl (firstLabelsStep w) acc)[m]'(lt_trans hm' (List.idxOf_lt_length_of_mem
          ((foldl_firstLabelsStep w L acc hnd).2.1 _ |>.mpr
            (Or.inr ⟨i, hiL, by simp; omega⟩))))).1 + 1 := by
  induction L generalizing acc with
  | nil => simp at hiL
  | cons x rest ih =>
    have hpw := List.pairwise_cons.mp hsorted
    rcases List.mem_cons.mp hiL with hxi | hirest
    · subst hxi
      let a : Fin (maxCompLabel b) := ⟨(w i).1 - 1, by omega⟩
      have hres_of : ∀ (acc1 : List (Fin (maxCompLabel b))) (hnd1 : acc1.Nodup) (_ : a ∈ acc1),
          (rest.foldl (firstLabelsStep w) acc1).idxOf a = acc1.idxOf a ∧
          ∀ k (hk : k < acc1.length), ∃ hk' : k < (rest.foldl (firstLabelsStep w) acc1).length,
            (rest.foldl (firstLabelsStep w) acc1)[k]'hk' = acc1[k]'hk := by
        intro acc1 hnd1 ha1
        have hidx1 : acc1.idxOf a < acc1.length := List.idxOf_lt_length_of_mem ha1
        have hstep := foldl_firstLabelsStep w rest acc1 hnd1
        obtain ⟨hk', hget⟩ := hstep.2.2 (acc1.idxOf a) hidx1
        rw [List.getElem_idxOf hidx1] at hget
        have heq_idx : (rest.foldl (firstLabelsStep w) acc1).idxOf a = acc1.idxOf a := by
          have := hstep.1.idxOf_getElem (acc1.idxOf a) hk'
          rwa [hget] at this
        exact ⟨heq_idx, hstep.2.2⟩
      by_cases ha : a ∈ acc
      · have hfold : (i :: rest).foldl (firstLabelsStep w) acc =
            rest.foldl (firstLabelsStep w) acc := by
          rw [List.foldl_cons]; congr 1; simp [firstLabelsStep, hi, a, ha]
        obtain ⟨heq_idx, hpre⟩ := hres_of acc hnd ha
        have hm1 : m < acc.idxOf a := by rwa [hfold, heq_idx] at hm'
        have hm_len : m < acc.length := lt_trans hm1 (List.idxOf_lt_length_of_mem ha)
        obtain ⟨j, hjx, hwj⟩ := hord m hm_len
        obtain ⟨hk', hget⟩ := hpre m hm_len
        refine ⟨j, hjx, ?_⟩
        have hget' : ((i :: rest).foldl (firstLabelsStep w) acc)[m]'(by
            rw [hfold]; exact hk') = acc[m]'hm_len := by
          simp only [hfold]; exact hget
        rw [hget']; exact hwj
      · have hfold : (i :: rest).foldl (firstLabelsStep w) acc =
            rest.foldl (firstLabelsStep w) (acc ++ [a]) := by
          rw [List.foldl_cons]; congr 1; simp [firstLabelsStep, hi, a, ha]
        have hnd1 : (acc ++ [a]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun u hu v hv huv ↦ ?_⟩
          rw [List.mem_singleton.mp hv] at huv
          exact ha (huv ▸ hu)
        have ha1 : a ∈ acc ++ [a] := by simp
        obtain ⟨heq_idx, hpre⟩ := hres_of (acc ++ [a]) hnd1 ha1
        have hidx_eq : (acc ++ [a]).idxOf a = acc.length := by
          have := hnd1.idxOf_getElem acc.length (by simp)
          simpa using this
        have hm1 : m < acc.length := by rwa [hfold, heq_idx, hidx_eq] at hm'
        obtain ⟨j, hjx, hwj⟩ := hord m hm1
        obtain ⟨hk', hget⟩ := hpre m (by simp; omega)
        refine ⟨j, hjx, ?_⟩
        have hget' : ((i :: rest).foldl (firstLabelsStep w) acc)[m]'(by
            rw [hfold]; exact hk') = (acc ++ [a])[m]'(by simp; omega) := by
          simp only [hfold]; exact hget
        rw [hget', List.getElem_append_left hm1]
        exact hwj
    · have hxi : x < i := hpw.1 i hirest
      by_cases hx0 : (w x).1 = 0
      · have hfold : (x :: rest).foldl (firstLabelsStep w) acc =
            rest.foldl (firstLabelsStep w) acc := by
          rw [List.foldl_cons]; congr 1; simp [firstLabelsStep, hx0]
        have hm1 : m < (rest.foldl (firstLabelsStep w) acc).idxOf ⟨(w i).1 - 1, by omega⟩ := by
          rwa [hfold] at hm'
        obtain ⟨j, hji, hwj⟩ := ih acc hnd hord hirest hpw.2 hm1
        refine ⟨j, hji, ?_⟩
        simpa [hfold] using hwj
      · let ax : Fin (maxCompLabel b) := ⟨(w x).1 - 1, by omega⟩
        by_cases hax : ax ∈ acc
        · have hfold : (x :: rest).foldl (firstLabelsStep w) acc =
              rest.foldl (firstLabelsStep w) acc := by
            rw [List.foldl_cons]; congr 1; simp [firstLabelsStep, hx0, ax, hax]
          have hm1 : m < (rest.foldl (firstLabelsStep w) acc).idxOf ⟨(w i).1 - 1, by omega⟩ := by
            rwa [hfold] at hm'
          obtain ⟨j, hji, hwj⟩ := ih acc hnd hord hirest hpw.2 hm1
          refine ⟨j, hji, ?_⟩
          simpa [hfold] using hwj
        · have hfold : (x :: rest).foldl (firstLabelsStep w) acc =
              rest.foldl (firstLabelsStep w) (acc ++ [ax]) := by
            rw [List.foldl_cons]; congr 1; simp [firstLabelsStep, hx0, ax, hax]
          have hnd1 : (acc ++ [ax]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun u hu v hv huv ↦ ?_⟩
            rw [List.mem_singleton.mp hv] at huv
            exact hax (huv ▸ hu)
          have hord1 : ∀ k (hk : k < (acc ++ [ax]).length),
              ∃ j : Fin b, j < i ∧ (w j).1 = ((acc ++ [ax])[k]'hk).1 + 1 := by
            intro k hk
            by_cases hk' : k < acc.length
            · obtain ⟨j, hji, hwj⟩ := hord k hk'
              exact ⟨j, hji, by rw [List.getElem_append_left hk']; exact hwj⟩
            · have hkeq : k = acc.length := by simp at hk; omega
              subst hkeq
              exact ⟨x, hxi, by simp [ax]; omega⟩
          have hm1 : m < (rest.foldl (firstLabelsStep w) (acc ++ [ax])).idxOf
              ⟨(w i).1 - 1, by omega⟩ := by
            rwa [hfold] at hm'
          obtain ⟨j, hji, hwj⟩ := ih (acc ++ [ax]) hnd1 hord1 hirest hpw.2 hm1
          refine ⟨j, hji, ?_⟩
          simpa [hfold] using hwj

/-- The permutation $\sigma \in \mathfrak{S}_{\lceil b/2 \rceil}$ mapping each nonzero label
occurring in $w$ to its $1$-based rank of first appearance from left to right. -/
def canonPerm {b : ℕ} (w : RowWord b) : Equiv.Perm (Fin (maxCompLabel b)) :=
  let used := firstLabels w
  let unused := (List.finRange (maxCompLabel b)).filter fun a ↦ a ∉ used
  let full := used ++ unused
  have hnd_used : used.Nodup := firstLabels_nodup w
  have hnd_unused : unused.Nodup := (List.nodup_finRange _).filter _
  have hdisj : ∀ a ∈ used, ∀ c ∈ unused, a ≠ c := by
    intro a ha c hc hac
    subst hac
    have hnot : a ∉ used := by simpa using (List.mem_filter.mp hc).2
    exact hnot ha
  have hnd_full : full.Nodup := List.nodup_append.mpr ⟨hnd_used, hnd_unused, hdisj⟩
  have hmem_full : ∀ a : Fin (maxCompLabel b), a ∈ full := by
    intro a
    by_cases ha : a ∈ used
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange a, by simpa using ha⟩)
  have hlen_full : full.length = maxCompLabel b := by
    have hperm : full.Perm (List.finRange (maxCompLabel b)) :=
      (List.perm_ext_iff_of_nodup hnd_full (List.nodup_finRange _)).mpr fun a ↦
        ⟨fun _ ↦ List.mem_finRange a, fun _ ↦ hmem_full a⟩
    rw [hperm.length_eq, List.length_finRange]
  let f : Fin (maxCompLabel b) → Fin (maxCompLabel b) :=
    fun a ↦ ⟨full.idxOf a, by
      have hlt : full.idxOf a < full.length := List.idxOf_lt_length_of_mem (hmem_full a)
      omega⟩
  let g : Fin (maxCompLabel b) → Fin (maxCompLabel b) :=
    fun k ↦ full[k.1]'(by omega)
  { toFun := f
    invFun := g
    left_inv := fun a ↦ List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_full a))
    right_inv := fun k ↦ Fin.ext (hnd_full.idxOf_getElem k.1 (by omega)) }

private lemma canonPerm_apply_of_mem {b : ℕ} (w : RowWord b) {a : Fin (maxCompLabel b)}
    (ha : a ∈ firstLabels w) : (canonPerm w a).1 = (firstLabels w).idxOf a := by
  dsimp only [canonPerm, Equiv.coe_fn_mk]
  exact List.idxOf_append_of_mem ha

/-- Canonicalization $[w]$ of any row-state word $w$: replaces each nonzero label by its $1$-based
rank of first occurrence from left to right. -/
def RowWord.canonize {b : ℕ} (w : RowWord b) : RowWord b :=
  fun i ↦ applyLabelPerm (canonPerm w) (w i)

/-- Definitional unfolding of `RowWord.canonize`. -/
lemma RowWord.canonize_def {b : ℕ} (w : RowWord b) :
    w.canonize = fun i ↦ applyLabelPerm (canonPerm w) (w i) := rfl

/-- `w.canonize` is equivalent to `w` under `RowWord.Equiv`. -/
lemma RowWord.equiv_canonize {b : ℕ} (w : RowWord b) : w.Equiv w.canonize :=
  RowWord.equiv_iff_exists_perm.mpr ⟨canonPerm w, fun _ ↦ rfl⟩

/-- `w.canonize` is always canonical. -/
lemma RowWord.isCanonical_canonize {b : ℕ} (w : RowWord b) :
    w.canonize.IsCanonical := by
  intro i m hm1 hm2
  have hwi0 : (w i).1 ≠ 0 := by
    intro h0
    simp only [RowWord.canonize_def, applyLabelPerm_def, dite_eq_left h0] at hm2
    omega
  let ai : Fin (maxCompLabel b) := ⟨(w i).1 - 1, by omega⟩
  have hai : ai ∈ firstLabels w := mem_firstLabels_iff.mpr ⟨i, by simp [ai]; omega⟩
  have hval : (w.canonize i).1 = (firstLabels w).idxOf ai + 1 := by
    change (applyLabelPerm (canonPerm w) (w i)).1 = _
    rw [applyLabelPerm_def, dite_eq_right hwi0]
    exact congrArg (· + 1) (canonPerm_apply_of_mem w hai)
  have hm_lt : m - 1 < (firstLabels w).idxOf ai := by omega
  obtain ⟨j, hji, hwj⟩ := exists_lt_of_idxOf_lt_foldl w i hwi0 (m - 1) (List.finRange b) []
    List.nodup_nil (fun _ hk ↦ by simp at hk) (List.mem_finRange i) (List.pairwise_lt_finRange b)
    hm_lt
  refine ⟨j, hji, ?_⟩
  have hwj' : (w j).1 = ((firstLabels w)[m - 1]'(lt_trans hm_lt
      (List.idxOf_lt_length_of_mem hai))).1 + 1 := hwj
  have hwj0 : (w j).1 ≠ 0 := by omega
  let aj : Fin (maxCompLabel b) := ⟨(w j).1 - 1, by omega⟩
  have haj_eq : aj = (firstLabels w)[m - 1]'(lt_trans hm_lt (List.idxOf_lt_length_of_mem hai)) :=
    Fin.ext (by simp [aj]; omega)
  have haj_mem : aj ∈ firstLabels w := by rw [haj_eq]; exact List.getElem_mem _
  change (applyLabelPerm (canonPerm w) (w j)).1 = m
  rw [applyLabelPerm_def, dite_eq_right hwj0]
  have hidx_aj : (canonPerm w aj).1 = m - 1 := by
    rw [canonPerm_apply_of_mem w haj_mem, haj_eq]
    exact (firstLabels_nodup w).idxOf_getElem (m - 1) _
  change (canonPerm w aj).1 + 1 = m
  rw [hidx_aj]; omega

/-- Canonicalizing a canonical word leaves it unchanged. -/
lemma RowWord.canonize_eq_self_of_isCanonical {b : ℕ} {w : RowWord b}
    (hw : w.IsCanonical) : w.canonize = w :=
  RowWord.eq_of_equiv_of_isCanonical w.equiv_canonize.symm w.isCanonical_canonize hw

/-- Two row-state words are equivalent iff they have the same canonical representative $[w]$. -/
lemma RowWord.canonize_eq_iff_equiv {b : ℕ} {w w' : RowWord b} :
    w.canonize = w'.canonize ↔ w.Equiv w' := by
  constructor
  · intro h
    exact w.equiv_canonize.trans (h ▸ w'.equiv_canonize.symm)
  · intro heq
    exact RowWord.eq_of_equiv_of_isCanonical
      (w.equiv_canonize.symm.trans (heq.trans w'.equiv_canonize))
      w.isCanonical_canonize w'.isCanonical_canonize

/-- Equivalence between `RowWord.IsCanonical` and being the lexicographic minimum of one's
$\equiv$-equivalence class. -/
theorem RowWord.isCanonical_iff_isLeast_lex {b : ℕ} {w : RowWord b} :
    w.IsCanonical ↔ ∀ w' : RowWord b, w.Equiv w' → w.LexLe w' := by
  constructor
  · intro hw w' heq
    exact RowWord.lexLe_of_isCanonical_of_equiv hw heq
  · intro hmin
    have hle := hmin w.canonize w.equiv_canonize
    have hle' := RowWord.lexLe_of_isCanonical_of_equiv w.isCanonical_canonize w.equiv_canonize.symm
    rcases hle with heq | ⟨i₁, hp₁, hlt₁⟩
    · rw [heq]; exact w.isCanonical_canonize
    · rcases hle' with heq' | ⟨i₂, hp₂, hlt₂⟩
      · rw [← heq']; exact w.isCanonical_canonize
      · exfalso
        rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
        · have := hp₂ i₁ h12; exact (ne_of_lt hlt₁) this.symm
        · exact lt_asymm hlt₁ hlt₂
        · have := hp₁ i₂ h21; exact (ne_of_lt hlt₂) this.symm

/-- A state $q = ([w], l, r) \in Q_b$ of the automaton $\mathcal{A}_b$: a valid state triplet
in $\mathcal{T}_b$ whose word $w$ is the canonical lexicographically minimal representative $[w]$
of its $\equiv$-equivalence class. -/
@[ext]
structure AutomatonState (b : ℕ) where
  /-- Canonical row-state word $[w] \in \{0, 1, \dots, \lceil b/2 \rceil\}^b$. -/
  word : RowWord b
  /-- Boolean flag $l$: whether the leftmost column has been touched so far. -/
  touchedLeft : Bool
  /-- Boolean flag $r$: whether the rightmost column has been touched so far. -/
  touchedRight : Bool
  /-- Validity of the triplet $(w, l, r) \in \mathcal{T}_b$. -/
  valid : IsValidStateTuple word touchedLeft touchedRight
  /-- Canonicality of the representative $w = [w]$. -/
  canonical : word.IsCanonical

/-- Decidable equality on `AutomatonState`. -/
instance instDecidableEqAutomatonState (b : ℕ) : DecidableEq (AutomatonState b) :=
  fun s₁ s₂ ↦
    decidable_of_iff
      (s₁.word = s₂.word ∧ s₁.touchedLeft = s₂.touchedLeft ∧ s₁.touchedRight = s₂.touchedRight)
      ⟨fun ⟨h1, h2, h3⟩ ↦ AutomatonState.ext h1 h2 h3,
       fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Canonical equivalence between `AutomatonState b` and the finite subtype of canonical valid
triplets. -/
def automatonStateEquivSubtype (b : ℕ) :
    AutomatonState b ≃
      { p : RowWord b × Bool × Bool //
        IsValidStateTuple p.1 p.2.1 p.2.2 ∧ p.1.IsCanonical } where
  toFun q := ⟨(q.word, q.touchedLeft, q.touchedRight), ⟨q.valid, q.canonical⟩⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2⟩
  left_inv q := by cases q; rfl
  right_inv p := by rcases p with ⟨⟨w, l, r⟩, h⟩; rfl

@[simp, grind =] lemma automatonStateEquivSubtype_apply {b : ℕ} (q : AutomatonState b) :
    (automatonStateEquivSubtype b q).1 = (q.word, q.touchedLeft, q.touchedRight) := rfl

@[simp, grind =] lemma automatonStateEquivSubtype_symm_apply_word {b : ℕ}
    (p : { p : RowWord b × Bool × Bool //
      IsValidStateTuple p.1 p.2.1 p.2.2 ∧ p.1.IsCanonical }) :
    ((automatonStateEquivSubtype b).symm p).word = p.1.1 := rfl

/-- Finiteness of `AutomatonState`. -/
instance instFintypeAutomatonState (b : ℕ) : Fintype (AutomatonState b) :=
  Fintype.ofEquiv _ (automatonStateEquivSubtype b).symm

/-- The `Setoid` on valid triplets $\mathcal{T}_b$ identifying $(w, l, r)$ and $(w', l', r')$ when
$w \equiv w'$, $l = l'$, and $r = r'$. -/
def validStateTupleSetoid (b : ℕ) :
    Setoid { p : RowWord b × Bool × Bool // IsValidStateTuple p.1 p.2.1 p.2.2 } where
  r p q := p.1.1.Equiv q.1.1 ∧ p.1.2 = q.1.2
  iseqv :=
    ⟨fun _ ↦ ⟨RowWord.Equiv.refl _, rfl⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
     fun ⟨h1, h2⟩ ⟨g1, g2⟩ ↦ ⟨h1.trans g1, h2.trans g2⟩⟩

/-- Canonical bijection between `AutomatonState b` and the quotient $\mathcal{T}_b / {\equiv}$ of
valid state triplets by label-permutation equivalence. -/
def automatonStateEquivQuotient (b : ℕ) :
    AutomatonState b ≃ Quotient (validStateTupleSetoid b) where
  toFun q :=
    Quotient.mk (validStateTupleSetoid b) ⟨(q.word, q.touchedLeft, q.touchedRight), q.valid⟩
  invFun :=
    Quotient.lift
      (fun p ↦
        { word := p.1.1.canonize
          touchedLeft := p.1.2.1
          touchedRight := p.1.2.2
          valid := p.1.1.equiv_canonize.isValidStateTuple p.2
          canonical := p.1.1.isCanonical_canonize })
      (fun _ _ ⟨heq, hlr⟩ ↦
        AutomatonState.ext (RowWord.canonize_eq_iff_equiv.mpr heq)
          (congrArg Prod.fst hlr) (congrArg Prod.snd hlr))
  left_inv q :=
    AutomatonState.ext (RowWord.canonize_eq_self_of_isCanonical q.canonical) rfl rfl
  right_inv :=
    Quotient.ind fun p ↦ Quotient.sound ⟨p.1.1.equiv_canonize.symm, Prod.ext rfl rfl⟩

@[simp, grind =] lemma automatonStateEquivQuotient_apply {b : ℕ} (q : AutomatonState b) :
    automatonStateEquivQuotient b q =
      Quotient.mk (validStateTupleSetoid b) ⟨(q.word, q.touchedLeft, q.touchedRight), q.valid⟩ :=
  rfl

/-- The initial state $q_{0, b} = (0^b, \mathbf{F}, \mathbf{F}) \in Q_b$. -/
def AutomatonState.initial (b : ℕ) : AutomatonState b where
  word := zeroRowWord b
  touchedLeft := false
  touchedRight := false
  valid := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ hw ↦ by simp at hw, fun _ hw ↦ by simp at hw,
    fun _ _ _ hwi ↦ by simp at hwi, fun _ _ _ _ _ _ _ hwi ↦ by simp at hwi⟩
  canonical := RowWord.isCanonical_zeroRowWord b

/-- Definitional unfolding of `AutomatonState.initial`. -/
lemma AutomatonState.initial_def (b : ℕ) :
    (AutomatonState.initial b).word = zeroRowWord b ∧
      (AutomatonState.initial b).touchedLeft = false ∧
      (AutomatonState.initial b).touchedRight = false :=
  ⟨rfl, rfl, rfl⟩

@[simp, grind =] lemma AutomatonState.initial_word (b : ℕ) :
    (AutomatonState.initial b).word = zeroRowWord b := rfl

@[simp, grind =] lemma AutomatonState.initial_touchedLeft (b : ℕ) :
    (AutomatonState.initial b).touchedLeft = false := rfl

@[simp, grind =] lemma AutomatonState.initial_touchedRight (b : ℕ) :
    (AutomatonState.initial b).touchedRight = false := rfl

/-- Acceptance predicate $F_b = \{([w], l, r) \in Q_b : w \in \{0, 1\}^b,\; l = r = \mathbf{T}\}$.
-/
def AutomatonState.IsAccepting {b : ℕ} (q : AutomatonState b) : Prop :=
  (∀ i : Fin b, (q.word i).1 ≤ 1) ∧ q.touchedLeft = true ∧ q.touchedRight = true

/-- Logical characterization of `AutomatonState.IsAccepting`. -/
@[simp, grind =] lemma AutomatonState.isAccepting_iff {b : ℕ} {q : AutomatonState b} :
    q.IsAccepting ↔
      (∀ i : Fin b, (q.word i).1 ≤ 1) ∧ q.touchedLeft = true ∧ q.touchedRight = true := Iff.rfl

/-- Decidability of `AutomatonState.IsAccepting`. -/
instance instDecidablePredAutomatonStateIsAccepting {b : ℕ} :
    DecidablePred (AutomatonState.IsAccepting (b := b)) := fun _ ↦
  inferInstanceAs (Decidable ((∀ _ : Fin b, _) ∧ _ ∧ _))

/-- The initial state $q_{0, b}$ is never accepting. -/
lemma AutomatonState.not_isAccepting_initial (b : ℕ) :
    ¬ (AutomatonState.initial b).IsAccepting := fun h ↦ by
  have := h.2.1; simp at this

end StateSpace

/-! ### Maximal Contiguous Runs of $1$'s in Binary Row Words -/

section RowRuns

/-- The set of starting indices of maximal contiguous runs of $1$'s in a binary row word
$u : \mathrm{Fin}\,b \to \mathrm{Bool}$: columns $i$ with $u_i = \mathbf{T}$ and either
$i = 0$ or $u_{i-1} = \mathbf{F}$. -/
def rowRunStarts {b : ℕ} (u : Fin b → Bool) : Finset (Fin b) :=
  Finset.univ.filter fun i : Fin b ↦
    u i = true ∧ ∀ h : 0 < i.1, u ⟨i.1 - 1, by omega⟩ = false

/-- Definitional unfolding of `rowRunStarts`. -/
lemma rowRunStarts_def {b : ℕ} (u : Fin b → Bool) :
    rowRunStarts u =
      Finset.univ.filter fun i : Fin b ↦
        u i = true ∧ ∀ h : 0 < i.1, u ⟨i.1 - 1, by omega⟩ = false := rfl

/-- Membership characterization for `rowRunStarts`. -/
@[simp, grind =] lemma mem_rowRunStarts {b : ℕ} {u : Fin b → Bool} {i : Fin b} :
    i ∈ rowRunStarts u ↔ u i = true ∧ ∀ h : 0 < i.1, u ⟨i.1 - 1, by omega⟩ = false := by
  simp [rowRunStarts_def]

/-- Every selected column $i$ of $u$ is preceded by at least one run start $r \le i$. -/
lemma exists_rowRunStart_le {b : ℕ} (u : Fin b → Bool) (i : Fin b) (hi : u i = true) :
    ((rowRunStarts u).filter fun r ↦ r ≤ i).Nonempty := by
  suffices ∀ m (hm : m < b), u ⟨m, hm⟩ = true →
      ∃ r ∈ rowRunStarts u, r ≤ (⟨m, hm⟩ : Fin b) by
    obtain ⟨r, hr, hri⟩ := this i.1 i.2 hi
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hri⟩⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hum
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨⟨0, hm⟩, mem_rowRunStarts.mpr ⟨hum, fun h ↦ by dsimp only at h; omega⟩, le_rfl⟩
    · by_cases hprev : u ⟨m - 1, by omega⟩ = false
      · exact ⟨⟨m, hm⟩, mem_rowRunStarts.mpr ⟨hum, fun _ ↦ hprev⟩, le_rfl⟩
      · have hprev_true : u ⟨m - 1, by omega⟩ = true := by
          cases h : u ⟨m - 1, by omega⟩ <;> simp_all
        obtain ⟨r, hr, hrle⟩ := ih (m - 1) (by omega) (by omega) hprev_true
        exact ⟨r, hr, le_trans hrle (by change m - 1 ≤ m; omega)⟩

/-- The run-start index preceding or equal to a selected position $i$ in a binary row $u$: the
largest $r \le i$ in `rowRunStarts u`. -/
def runStartOf {b : ℕ} (u : Fin b → Bool) (i : Fin b) (hi : u i = true) : Fin b :=
  ((rowRunStarts u).filter fun r ↦ r ≤ i).max' (exists_rowRunStart_le u i hi)

/-- `runStartOf u i hi` belongs to `rowRunStarts u` and satisfies `runStartOf u i hi ≤ i`. -/
lemma runStartOf_mem_and_le {b : ℕ} (u : Fin b → Bool) (i : Fin b) (hi : u i = true) :
    runStartOf u i hi ∈ rowRunStarts u ∧ runStartOf u i hi ≤ i :=
  Finset.mem_filter.mp
    (Finset.max'_mem ((rowRunStarts u).filter fun r ↦ r ≤ i) (exists_rowRunStart_le u i hi))

/-- Any run start $r \in \mathrm{rowRunStarts}(u)$ with $r \le i$ satisfies
$r \le \mathrm{runStartOf}(u, i, h_i)$. -/
lemma le_runStartOf {b : ℕ} {u : Fin b → Bool} {i : Fin b} (hi : u i = true) {r : Fin b}
    (hr : r ∈ rowRunStarts u) (hri : r ≤ i) :
    r ≤ runStartOf u i hi :=
  Finset.le_max' ((rowRunStarts u).filter fun x ↦ x ≤ i) r (Finset.mem_filter.mpr ⟨hr, hri⟩)

/-- Every position between `runStartOf u i hi` and `i` is selected in `u`. -/
lemma runStartOf_all_true {b : ℕ} (u : Fin b → Bool) (i : Fin b) (hi : u i = true)
    {k : Fin b} (hk1 : runStartOf u i hi ≤ k) (hk2 : k ≤ i) : u k = true := by
  by_contra hne
  have hkfalse : u k = false := by cases h : u k <;> simp_all
  let S := Finset.univ.filter fun m : Fin b ↦ k < m ∧ m ≤ i ∧ u m = true
  have hki : k ≠ i := fun heq ↦ by subst heq; rw [hi] at hkfalse; exact Bool.noConfusion hkfalse
  have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne hk2 hki, le_rfl, hi⟩⟩
  let m₀ := S.min' hSne
  have hm₀ := Finset.mem_filter.mp (S.min'_mem hSne)
  have hm₀_start : m₀ ∈ rowRunStarts u := by
    rw [mem_rowRunStarts]
    refine ⟨hm₀.2.2.2, fun hpos ↦ ?_⟩
    let prev : Fin b := ⟨m₀.1 - 1, by omega⟩
    by_cases hp : prev = k
    · change u prev = false; rw [hp]; exact hkfalse
    · by_contra hpt
      have hptrue : u prev = true := by
        change u prev ≠ false at hpt; cases h : u prev <;> simp_all
      have hkprev : k < prev := by
        have hkm : k.1 < m₀.1 := hm₀.2.1
        have hne' : prev.1 ≠ k.1 := fun h ↦ hp (Fin.ext h)
        have hpv : prev.1 = m₀.1 - 1 := rfl
        change k.1 < prev.1; omega
      have hprev_le : prev ≤ m₀ := by
        have hpv : prev.1 = m₀.1 - 1 := rfl
        change prev.1 ≤ m₀.1; omega
      have hle : m₀.1 ≤ prev.1 := S.min'_le prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkprev,
        le_trans hprev_le hm₀.2.2.1, hptrue⟩)
      have hpv : prev.1 = m₀.1 - 1 := rfl
      omega
  exact (not_lt_of_ge (le_trans (le_runStartOf hi hm₀_start hm₀.2.2.1) hk1)) hm₀.2.1

/-- For a run start `r ∈ rowRunStarts u`, `runStartOf u r _ = r`. -/
@[simp, grind =] lemma runStartOf_self {b : ℕ} {u : Fin b → Bool} {r : Fin b}
    (hr : r ∈ rowRunStarts u) :
    runStartOf u r (mem_rowRunStarts.mp hr).1 = r :=
  Fin.ext (Nat.le_antisymm (runStartOf_mem_and_le u r _).2 (le_runStartOf _ hr le_rfl))

/-- Horizontally adjacent selected positions belong to the same maximal $1$-run. -/
lemma runStartOf_eq_of_succ {b : ℕ} {u : Fin b → Bool} {i j : Fin b}
    (hij : i.1 + 1 = j.1) (hui : u i = true) (huj : u j = true) :
    runStartOf u i hui = runStartOf u j huj := by
  have h1 : runStartOf u i hui ≤ runStartOf u j huj :=
    le_runStartOf huj (runStartOf_mem_and_le u i hui).1
      (le_trans (runStartOf_mem_and_le u i hui).2 (by change i.1 ≤ j.1; omega))
  have hjle : runStartOf u j huj ≤ j := (runStartOf_mem_and_le u j huj).2
  have hne : runStartOf u j huj ≠ j := fun heq ↦ by
    have hjstart := heq ▸ (runStartOf_mem_and_le u j huj).1
    have hprev := (mem_rowRunStarts.mp hjstart).2 (by omega : 0 < j.1)
    have hieq : (⟨j.1 - 1, by omega⟩ : Fin b) = i := Fin.ext (by dsimp only; omega)
    rw [hieq, hui] at hprev
    exact Bool.noConfusion hprev
  have hjlt : runStartOf u j huj ≤ i := by
    have hlt : (runStartOf u j huj).1 < j.1 := lt_of_le_of_ne hjle (Fin.val_ne_of_ne hne)
    change (runStartOf u j huj).1 ≤ i.1; omega
  have h2 : runStartOf u j huj ≤ runStartOf u i hui :=
    le_runStartOf hui (runStartOf_mem_and_le u j huj).1 hjlt
  exact Fin.ext (Nat.le_antisymm h1 h2)

/-- The cardinality of `rowRunStarts u` is at most `maxCompLabel b = ⌈b / 2⌉`. -/
lemma card_rowRunStarts_le_maxCompLabel {b : ℕ} (u : Fin b → Bool) :
    (rowRunStarts u).card ≤ maxCompLabel b := by
  let S := rowRunStarts u
  have hno_adj : ∀ x ∈ S, ∀ y ∈ S, x.1 + 1 ≠ y.1 := fun x hx y hy hxy ↦ by
    have hx' := mem_rowRunStarts.mp hx
    have hy' := mem_rowRunStarts.mp hy
    have hprev := hy'.2 (by omega : 0 < y.1)
    have hxeq : (⟨y.1 - 1, by omega⟩ : Fin b) = x := Fin.ext (by dsimp only; omega)
    rw [hxeq, hx'.1] at hprev
    exact Bool.noConfusion hprev
  have hdisj : Disjoint (S.image fun x : Fin b ↦ x.1) (S.image fun x : Fin b ↦ x.1 + 1) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_image] at hn1 hn2
    obtain ⟨y, hy, rfl⟩ := hn1
    obtain ⟨x, hx, hxy⟩ := hn2
    exact hno_adj x hx y hy hxy
  have hsub :
      (S.image fun x : Fin b ↦ x.1) ∪ (S.image fun x : Fin b ↦ x.1 + 1) ⊆
        Finset.range (b + 1) := fun n hn ↦ by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hn ⊢
    rcases hn with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega
  have hcard1 : (S.image fun x : Fin b ↦ x.1).card = S.card :=
    Finset.card_image_of_injective S Fin.val_injective
  have hcard2 : (S.image fun x : Fin b ↦ x.1 + 1).card = S.card :=
    Finset.card_image_of_injective S fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  have hle : 2 * S.card ≤ b + 1 := by
    calc 2 * S.card
        = (S.image fun x : Fin b ↦ x.1).card + (S.image fun x : Fin b ↦ x.1 + 1).card := by omega
      _ = ((S.image fun x : Fin b ↦ x.1) ∪ (S.image fun x : Fin b ↦ x.1 + 1)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range (b + 1)).card := Finset.card_le_card hsub
      _ = b + 1 := Finset.card_range (b + 1)
  have hle' : 2 * (rowRunStarts u).card ≤ b + 1 := hle
  rw [maxCompLabel_def]; omega

end RowRuns

/-! ### Non-Crossing Width Threshold and Literal Formula Discrepancies -/

section NoncrossingErrata

/-- For any width $b \le 6$, every separated row-state word $w : \mathrm{RowWord}\,b$ is
automatically non-crossing, because four alternating nonzero runs separated by zeros require at
least $7$ columns. -/
theorem RowWord.IsSeparated.isNoncrossing_of_le_six {b : ℕ} {w : RowWord b}
    (hb : b ≤ 6) (hsep : w.IsSeparated) : w.IsNoncrossing := by
  intro i k j l hik hkj hjl hwi hwk hwij hwkl
  by_contra hne
  have hgap : ∀ {a c : Fin b}, a < c → (w a).1 ≠ 0 → (w c).1 ≠ 0 → w a ≠ w c →
      a.1 + 2 ≤ c.1 := fun hac hwa hwc hwac ↦ by
    have hlt : _ < _ := hac
    by_contra hlt2
    exact hwac (hsep _ _ (by omega) hwa hwc)
  have hwj : (w j).1 ≠ 0 := hwij ▸ hwi
  have hwl : (w l).1 ≠ 0 := hwkl ▸ hwk
  have h1 := hgap hik hwi hwk hne
  have h2 := hgap hkj hwk hwj (fun h ↦ hne (hwij.trans h.symm))
  have h3 := hgap hjl hwj hwl (fun h ↦ hne (hwij.trans (h.trans hwkl.symm)))
  have hl_lt : l.1 < b := l.2
  omega

/-- The literal unguarded *Non-crossing* predicate over $\mathrm{Fin}\,b$ (omitting the nonzero
hypotheses $w_i \neq 0$ and $w_k \neq 0$). -/
def RowWord.IsLiteralNoncrossingNoZeroGuard {b : ℕ} (w : RowWord b) : Prop :=
  ∀ i k j l : Fin b, i < k → k < j → j < l → w i = w j → w k = w l → w i = w k

/-- The literal $\lceil b/2 \rceil$-bounded *Non-crossing* predicate (restricting the column
indices $i < k < j < l$ to $\{0, \dots, \lceil b/2 \rceil - 1\}$, with the nonzero guards
$w_i \neq 0$ and $w_k \neq 0$). -/
def RowWord.IsLiteralNoncrossingBounded {b : ℕ} (w : RowWord b) : Prop :=
  ∀ i k j l : Fin b, i < k → k < j → j < l → l.1 < maxCompLabel b →
    (w i).1 ≠ 0 → (w k).1 ≠ 0 → w i = w j → w k = w l → w i = w k

/-- Decidability of `RowWord.IsLiteralNoncrossingBounded`. -/
instance instDecidablePredRowWordIsLiteralNoncrossingBounded {b : ℕ} :
    DecidablePred (RowWord.IsLiteralNoncrossingBounded (b := b)) := fun _ ↦
  inferInstanceAs (Decidable (∀ _ _ _ _ : Fin b, _))

/-- Counterexample to the unguarded *Non-crossing* predicate at width $b = 5$: the canonical valid
word $w = 10101$ (giving the accepting state $(10101, \mathbf{T}, \mathbf{T}) \in Q_5$) satisfies
`IsValidStateTuple w true true` and `w.IsCanonical`, yet violates
`IsLiteralNoncrossingNoZeroGuard` at indices $0 < 1 < 2 < 3$ since $w_0 = w_2 = 1$ and
$w_1 = w_3 = 0$. -/
theorem erratum_noncrossing_noZeroGuard_counterexample_b5 :
    ∃ q : AutomatonState 5,
      q.IsAccepting ∧ ¬ q.word.IsLiteralNoncrossingNoZeroGuard := by
  refine ⟨⟨![1, 0, 1, 0, 1], true, true, by decide, by decide⟩,
    ⟨fun i ↦ by fin_cases i <;> decide, rfl, rfl⟩, fun h ↦ ?_⟩
  have h01 := h 0 1 2 3 (by decide) (by decide) (by decide) rfl rfl
  exact absurd (congrArg Fin.val h01) (by decide)

/-- Counterexample to the unguarded *Non-crossing* predicate even when restricted to indices below
$\lceil b/2 \rceil$: at width $b = 7$ ($\lceil 7/2 \rceil = 4$), the canonical valid word
$w = 1010101$ gives an accepting state in $Q_7$, yet indices $0 < 1 < 2 < 3 < 4$ satisfy
$w_0 = w_2 = 1$ and $w_1 = w_3 = 0$ with $w_0 \neq w_1$. -/
theorem erratum_noncrossing_noZeroGuard_bounded_counterexample_b7 :
    ∃ q : AutomatonState 7,
      q.IsAccepting ∧
      ¬ (∀ i k j l : Fin 7, i < k → k < j → j < l → l.1 < maxCompLabel 7 →
          q.word i = q.word j → q.word k = q.word l → q.word i = q.word k) := by
  let w : RowWord 7 := ![1, 0, 1, 0, 1, 0, 1]
  have hnc : w.IsNoncrossing := by
    intro i k j l _ _ _ hwi hwk _ _
    have hval : ∀ x : Fin 7, (w x).1 = 0 ∨ (w x).1 = 1 := by decide
    rcases hval i with hi | hi <;> rcases hval k with hk | hk
    · exact absurd hi hwi
    · exact absurd hi hwi
    · exact absurd hk hwk
    · exact Fin.ext (hi.trans hk.symm)
  have hv : IsValidStateTuple w true true :=
    ⟨fun h0 ↦ absurd (congrArg (fun f : RowWord 7 ↦ (f 0).1) h0) (by decide),
     fun _ _ ↦ rfl, fun _ _ ↦ rfl, by decide, hnc⟩
  refine ⟨⟨w, true, true, hv, by decide⟩,
    ⟨fun i ↦ by change (w i).1 ≤ 1; fin_cases i <;> decide, rfl, rfl⟩, fun h ↦ ?_⟩
  have h01 : w 0 = w 1 := h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact absurd (congrArg Fin.val h01) (by decide)

/-- Counterexample to the $\lceil b/2 \rceil$-bounded *Non-crossing* predicate at the minimal
crossing width $b = 7$ ($\lceil 7/2 \rceil = 4$): the canonical separated crossing word
$w = 1020102$ satisfies the *Empty row*, *Inscription* ($l = r = \mathbf{T}$), *Separation*,
`IsCanonical`, and `IsLiteralNoncrossingBounded` conditions, yet violates `IsNoncrossing` at
columns $0 < 2 < 4 < 6$. -/
theorem erratum_noncrossing_ceilBound_counterexample_b7 :
    ∃ w : RowWord 7,
      (w = zeroRowWord 7 → false = true) ∧
      (w ⟨0, by omega⟩).1 ≠ 0 ∧
      (w ⟨6, by omega⟩).1 ≠ 0 ∧
      w.IsSeparated ∧
      w.IsCanonical ∧
      w.IsLiteralNoncrossingBounded ∧
      ¬ w.IsNoncrossing := by
  let w : RowWord 7 := ![1, 0, 2, 0, 1, 0, 2]
  refine ⟨w, fun h0 ↦ absurd (congrArg (fun f : RowWord 7 ↦ (f 0).1) h0) (by decide),
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro i k j l hik hkj hjl hl4 _ hwk _ _
    have hk_eq : k = 1 := Fin.ext (by
      have : i.1 < k.1 := hik; have : k.1 < j.1 := hkj
      have : j.1 < l.1 := hjl; have : l.1 < 4 := hl4; change k.1 = 1; omega)
    rw [hk_eq] at hwk
    exact absurd (rfl : (w 1).1 = 0) hwk
  · intro hnc
    have h02 := hnc 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    exact absurd (congrArg Fin.val h02) (by decide)

end NoncrossingErrata

end Papers.arxiv_2406_16413
