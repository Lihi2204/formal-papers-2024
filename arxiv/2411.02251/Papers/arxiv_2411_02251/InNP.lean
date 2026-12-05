module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2411_02251.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Parks Is in NP and Park Contiguity Is in P

Formalizes Section 4 of `arXiv:2411.02251`: concrete binary row-major encodings of
$(c, r)$-tree Parks puzzles (`ParksInstance`, `encParksInstance`, and the uniform
`GeneralParksInstance`, `encGeneralParksInstance`), polynomial-time certificate verification,
polynomial-time park contiguity checking via bounded BFS, and membership in
`Cslib.Complexity.NP`.

## Main definitions

- `Papers.arxiv_2411_02251.ParksInstance`,
  `Papers.arxiv_2411_02251.encParksInstance`: row-major binary puzzle instance and encoding.
- `Papers.arxiv_2411_02251.ParksInstance.IsWellFormed`,
  `Papers.arxiv_2411_02251.ParksInstance.toPuzzle`,
  `Papers.arxiv_2411_02251.ParksPuzzle.toInstance`: bijection with positive-dimension
  `ParksPuzzle`s.
- `Papers.arxiv_2411_02251.parksLanguage`,
  `Papers.arxiv_2411_02251.contiguousParksLanguage`: fixed-`(c, r)` decision languages.
- `Papers.arxiv_2411_02251.GeneralParksInstance`,
  `Papers.arxiv_2411_02251.encGeneralParksInstance`,
  `Papers.arxiv_2411_02251.generalParksLanguage`: uniform language with `(c, r)` in input.

## Main results

- `Papers.arxiv_2411_02251.parksLanguage_mem_NP`: for all `c, r`, `parksLanguage c r` belongs
  to `Cslib.Complexity.NP encParksInstance`.
- `Papers.arxiv_2411_02251.isContiguousSet_mem_P`: well-formedness + park contiguity is
  decidable in `Cslib.Complexity.P encParksInstance`.
- `Papers.arxiv_2411_02251.contiguousParksLanguage_mem_NP`: for all `c, r`,
  `contiguousParksLanguage c r` belongs to `Cslib.Complexity.NP encParksInstance`.
- `Papers.arxiv_2411_02251.generalParksLanguage_mem_NP`: the uniform Parks language belongs
  to `Cslib.Complexity.NP encGeneralParksInstance`.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Row-Major Binary Instance Encoding -/

/-- A concrete row-major instance of a Parks puzzle: board dimensions `rows`, `cols` and the
row-major list `colors` of park color indices. -/
@[ext]
structure ParksInstance where
  /-- Number of rows (and parks) of the board. -/
  rows : ℕ
  /-- Number of columns of the board. -/
  cols : ℕ
  /-- Row-major list of park color numbers, starting at row 0 left-to-right. -/
  colors : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary row-major encoding of `ParksInstance`: `rows` and `cols` in binary (`encNat`),
followed by `colors` as a framed list of binary naturals (`encList encNat`). -/
enc_structure encParksInstance : ParksInstance where
  rows : encNat,
  cols : encNat,
  colors : (encList encNat)

/-- Well-formedness of a `ParksInstance`: positive dimensions, exact row-major length
`rows * cols`, and every color index strictly less than `rows`. -/
@[expose]
def ParksInstance.IsWellFormed (x : ParksInstance) : Prop :=
  0 < x.rows ∧ 0 < x.cols ∧ x.colors.length = x.rows * x.cols ∧
  ∀ k ∈ x.colors, k < x.rows

/-- Convert a well-formed `ParksInstance` to a `ParksPuzzle c r`. -/
@[expose]
def ParksInstance.toPuzzle (c r : ℕ) (x : ParksInstance) (hx : x.IsWellFormed) :
    ParksPuzzle c r where
  rows := x.rows
  cols := x.cols
  parkOf := fun p ↦
    ⟨x.colors.getD (p.1.val * x.cols + p.2.val) 0, by
      have hidx : p.1.val * x.cols + p.2.val < x.colors.length := by
        rw [hx.2.2.1]
        have hp1 := p.1.isLt; have hp2 := p.2.isLt
        calc p.1.val * x.cols + p.2.val
            < p.1.val * x.cols + x.cols := Nat.add_lt_add_left hp2 _
          _ = (p.1.val + 1) * x.cols := by rw [Nat.succ_mul]
          _ ≤ x.rows * x.cols := Nat.mul_le_mul_right _ hp1
      rw [List.getD_eq_getElem _ _ hidx]
      exact hx.2.2.2 _ (List.getElem_mem hidx)⟩

/-- Convert a `ParksPuzzle c r` to its row-major `ParksInstance`. -/
@[expose]
def ParksPuzzle.toInstance {c r : ℕ} (π : ParksPuzzle c r) : ParksInstance where
  rows := π.rows
  cols := π.cols
  colors := (List.range π.rows).flatMap fun i ↦
    (List.range π.cols).map fun j ↦
      if hi : i < π.rows then
        if hj : j < π.cols then (π.parkOf (⟨i, hi⟩, ⟨j, hj⟩)).val else 0
      else 0

/-- `ParksPuzzle.toInstance` produces a well-formed `ParksInstance` whenever `rows, cols > 0`. -/
theorem ParksPuzzle.toInstance_isWellFormed {c r : ℕ} (π : ParksPuzzle c r)
    (hm : 0 < π.rows) (hn : 0 < π.cols) : π.toInstance.IsWellFormed := by
  refine ⟨hm, hn, ?_, ?_⟩
  · simp [ParksPuzzle.toInstance, List.length_flatMap]
  · intro k hk
    simp only [ParksPuzzle.toInstance, List.mem_flatMap, List.mem_range, List.mem_map] at hk
    rcases hk with ⟨i, hi, j, hj, rfl⟩
    simp only [hi, hj, ↓reduceDIte]
    exact (π.parkOf (⟨i, hi⟩, ⟨j, hj⟩)).isLt

/-- Round-trip identity `(π.toInstance).toPuzzle c r _ = π`. -/
theorem ParksPuzzle.toInstance_toPuzzle {c r : ℕ} (π : ParksPuzzle c r)
    (hm : 0 < π.rows) (hn : 0 < π.cols) :
    π.toInstance.toPuzzle c r (π.toInstance_isWellFormed hm hn) = π := by
  refine ParksPuzzle.ext (by rfl) (by rfl) (heq_of_eq ?_)
  funext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  dsimp only [ParksInstance.toPuzzle, ParksPuzzle.toInstance] at hi hj
  apply Fin.ext
  change π.toInstance.colors.getD (i * π.cols + j) 0 = (π.parkOf (⟨i, hi⟩, ⟨j, hj⟩)).val
  have hget : ∀ (m : ℕ), i < m → m ≤ π.rows →
      ((List.range m).flatMap fun i' ↦
        (List.range π.cols).map fun j' ↦
          if hi' : i' < π.rows then
            if hj' : j' < π.cols then (π.parkOf (⟨i', hi'⟩, ⟨j', hj'⟩)).val else 0
          else 0).getD (i * π.cols + j) 0 =
        (π.parkOf (⟨i, hi⟩, ⟨j, hj⟩)).val := by
    intro m him hmle
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range m).flatMap fun i' ↦
          (List.range π.cols).map fun j' ↦
            if hi' : i' < π.rows then
              if hj' : j' < π.cols then (π.parkOf (⟨i', hi'⟩, ⟨j', hj'⟩)).val else 0
            else 0).length = m * π.cols := by
        simp [List.length_flatMap]
      by_cases hlt : i < m
      · have hidx : i * π.cols + j < m * π.cols := by
          calc i * π.cols + j < i * π.cols + π.cols := Nat.add_lt_add_left hj _
            _ = (i + 1) * π.cols := by rw [Nat.succ_mul]
            _ ≤ m * π.cols := Nat.mul_le_mul_right _ hlt
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
          List.getElem_append_left (by rw [hlen]; exact hidx),
          ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hidx)]
        exact ih hlt (by omega)
      · have him_eq : i = m := by omega
        subst him_eq
        have hsub : i * π.cols + j - i * π.cols = j := Nat.add_sub_cancel_left _ _
        have hlen_app : i * π.cols + j <
            (((List.range i).flatMap fun i' ↦
              (List.range π.cols).map fun j' ↦
                if hi' : i' < π.rows then
                  if hj' : j' < π.cols then (π.parkOf (⟨i', hi'⟩, ⟨j', hj'⟩)).val else 0
                else 0) ++
              (List.range π.cols).map fun j' ↦
                if hi' : i < π.rows then
                  if hj' : j' < π.cols then (π.parkOf (⟨i, hi'⟩, ⟨j', hj'⟩)).val else 0
                else 0).length := by
          rw [List.length_append, hlen, List.length_map, List.length_range]; omega
        rw [List.getD_eq_getElem _ _ hlen_app,
          List.getElem_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
          List.getElem_map]
        simp only [hlen, hsub, List.getElem_range, hi, hj, ↓reduceDIte]
  exact hget π.rows hi (le_refl _)

/-- The `(c, r)`-tree Parks decision language (possibly non-contiguous parks). -/
@[expose]
def parksLanguage (c r : ℕ) : Set ParksInstance :=
  {x | ∃ hx : x.IsWellFormed, (x.toPuzzle c r hx).HasSolution}

/-- The contiguous `(c, r)`-tree Parks decision language. -/
@[expose]
def contiguousParksLanguage (c r : ℕ) : Set ParksInstance :=
  {x | ∃ hx : x.IsWellFormed, (x.toPuzzle c r hx).IsContiguous ∧ (x.toPuzzle c r hx).HasSolution}

/-- Uniform Parks instance including parameters `(c, r)` in the input (Section 4, line 815). -/
@[ext]
structure GeneralParksInstance where
  /-- Trees per column. -/
  c : ℕ
  /-- Trees per row and per park. -/
  r : ℕ
  /-- Number of rows (and parks). -/
  rows : ℕ
  /-- Number of columns. -/
  cols : ℕ
  /-- Row-major list of park color indices. -/
  colors : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `GeneralParksInstance`. -/
enc_structure encGeneralParksInstance : GeneralParksInstance where
  c : encNat,
  r : encNat,
  rows : encNat,
  cols : encNat,
  colors : (encList encNat)

/-- Project a `GeneralParksInstance` to its `ParksInstance`. -/
@[expose]
def GeneralParksInstance.toParksInstance (x : GeneralParksInstance) : ParksInstance :=
  ⟨x.rows, x.cols, x.colors⟩

/-- The uniform Parks decision language with positive `(c, r)` given in the input. -/
@[expose]
def generalParksLanguage : Set GeneralParksInstance :=
  {x | 0 < x.c ∧ 0 < x.r ∧ x.toParksInstance ∈ parksLanguage x.c x.r}

/-! ### Polynomial-Time Well-Formedness and Certificate Verification -/

/-- Unary row count bounded by `colors.length`. -/
private def uRows (x : ParksInstance) : ℕ := min x.colors.length x.rows

/-- Unary column count bounded by `colors.length`. -/
private def uCols (x : ParksInstance) : ℕ := min x.colors.length x.cols

private lemma computableInPolyTime_uRows :
    ComputableInPolyTime uRows encParksInstance encUnary := by
  unfold uRows
  fun_prop

private lemma computableInPolyTime_uCols :
    ComputableInPolyTime uCols encParksInstance encUnary := by
  unfold uCols
  fun_prop

/-- Executable well-formedness check for `ParksInstance`. -/
private def wellFormedCheck (x : ParksInstance) : Bool :=
  let m := uRows x
  let n := uCols x
  decide (0 < m) && decide (0 < n) &&
    decide ((m : ℕ) = x.rows) && decide ((n : ℕ) = x.cols) &&
    decide (m * n = x.colors.length) &&
    x.colors.all (fun k ↦ decide (k < x.rows))

private lemma wellFormedCheck_eq_true_iff (x : ParksInstance) :
    wellFormedCheck x = true ↔ x.IsWellFormed := by
  simp only [wellFormedCheck, ParksInstance.IsWellFormed, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  simp only [uRows, uCols]
  constructor
  · rintro ⟨⟨⟨⟨⟨hm, hn⟩, hmeq⟩, hneq⟩, hmul⟩, hall⟩
    exact ⟨by omega, by omega, by rw [← hmul, hmeq, hneq], hall⟩
  · rintro ⟨hr, hc, hlen, hall⟩
    have hmle : x.rows ≤ x.colors.length := by
      rw [hlen]; exact Nat.le_mul_of_pos_right _ hc
    have hnle : x.cols ≤ x.colors.length := by
      rw [hlen]; exact Nat.le_mul_of_pos_left _ hr
    have hmeq : min x.colors.length x.rows = x.rows := Nat.min_eq_right hmle
    have hneq : min x.colors.length x.cols = x.cols := Nat.min_eq_right hnle
    exact ⟨⟨⟨⟨⟨by omega, by omega⟩, hmeq⟩, hneq⟩, by rw [hmeq, hneq, hlen]⟩, hall⟩

private lemma computableInPolyTime_wellFormedCheck :
    ComputableInPolyTime wellFormedCheck encParksInstance encBool := by
  have hm : ComputableInPolyTime (fun x : ParksInstance ↦ uRows x) encParksInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_uRows
  have hn : ComputableInPolyTime (fun x : ParksInstance ↦ uCols x) encParksInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_uCols
  unfold wellFormedCheck
  have h1 : ComputableInPolyTime (fun x : ParksInstance ↦ decide (0 < uRows x))
      encParksInstance encBool := by
    have := computableInPolyTime_uRows
    fun_prop
  have h2 : ComputableInPolyTime (fun x : ParksInstance ↦ decide (0 < uCols x))
      encParksInstance encBool := by
    have := computableInPolyTime_uCols
    fun_prop
  have h3 : ComputableInPolyTime (fun x : ParksInstance ↦ decide (uRows x = x.rows))
      encParksInstance encBool :=
    ComputableInPolyTime.decide_eq' hm (by fun_prop)
  have h4 : ComputableInPolyTime (fun x : ParksInstance ↦ decide (uCols x = x.cols))
      encParksInstance encBool :=
    ComputableInPolyTime.decide_eq' hn (by fun_prop)
  have h5 : ComputableInPolyTime
      (fun x : ParksInstance ↦ decide (uRows x * uCols x = x.colors.length))
      encParksInstance encBool := by
    have hmul : ComputableInPolyTime (fun x : ParksInstance ↦ uRows x * uCols x)
        encParksInstance encUnary :=
      ComputableInPolyTime.unary_mul' computableInPolyTime_uRows computableInPolyTime_uCols
    have hlen : ComputableInPolyTime (fun x : ParksInstance ↦ x.colors.length)
        encParksInstance encUnary := by fun_prop
    exact ComputableInPolyTime.decide_eq' hmul hlen
  have h6 : ComputableInPolyTime
      (fun x : ParksInstance ↦ x.colors.all (fun k ↦ decide (k < x.rows)))
      encParksInstance encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hl : ComputableInPolyTime (fun p : ParksInstance × ℕ ↦ p.2)
        (encPair encParksInstance encNat) encNat := by fun_prop
    have hr : ComputableInPolyTime (fun p : ParksInstance × ℕ ↦ p.1.rows)
        (encPair encParksInstance encNat) encNat := by fun_prop
    exact ComputableInPolyTime.binary_lt.comp (hl.prod hr)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5) h6

/-- Candidate list of all board coordinates `(i, j)` in unary encoding. -/
private def boardCandidates (x : ParksInstance) : List (ℕ × ℕ) :=
  (List.range (uRows x)).flatMap fun i ↦
    (List.range (uCols x)).map fun j ↦ (i, j)

private lemma computableInPolyTime_boardCandidates :
    ComputableInPolyTime boardCandidates encParksInstance
      (encList (encPair encUnary encUnary)) := by
  unfold boardCandidates
  have hrows : ComputableInPolyTime (fun x : ParksInstance ↦ List.range (uRows x))
      encParksInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp computableInPolyTime_uRows
  refine ComputableInPolyTime.flatMapWithInput hrows ?_
  have hcols : ComputableInPolyTime (fun p : ParksInstance × ℕ ↦ List.range (uCols p.1))
      (encPair encParksInstance encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_uCols.comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.mapWithInput hcols ?_
  exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _)

private lemma mem_boardCandidates_iff {x : ParksInstance} {sq : ℕ × ℕ} :
    sq ∈ boardCandidates x ↔ sq.1 < uRows x ∧ sq.2 < uCols x := by
  simp only [boardCandidates, List.mem_flatMap, List.mem_range, List.mem_map, Prod.ext_iff]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩; exact ⟨sq.1, hi, sq.2, hj, rfl, rfl⟩

/-- Executable King-adjacency check on raw coordinate pairs. -/
private def kingAdjCheck (p q : ℕ × ℕ) : Bool :=
  decide (p ≠ q ∧ p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1)

/-- Executable verifier check for a `(c, r)`-tree Parks puzzle with binary targets `c, r`
given a duplicate-free candidate list `l` of tree coordinates. -/
private def checkTreeSolutionBin (p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) : Bool :=
  let c := p.1.1
  let r := p.1.2
  let x := p.2.1
  let l := p.2.2
  let m := uRows x
  let n := uCols x
  wellFormedCheck x &&
    ((List.range n).all fun j ↦ decide (l.countP (fun sq ↦ decide (sq.2 = j)) = c)) &&
    ((List.range m).all fun i ↦ decide (l.countP (fun sq ↦ decide (sq.1 = i)) = r)) &&
    ((List.range m).all fun k ↦
      decide (l.countP (fun sq ↦ decide (x.colors.getD (sq.1 * n + sq.2) 0 = k)) = r)) &&
    (l.all fun a ↦ l.all fun b ↦ !kingAdjCheck a b)

private lemma computableInPolyTime_checkTreeSolutionBin :
    ComputableInPolyTime checkTreeSolutionBin
      (encPair (encPair encNat encNat)
        (encWithEntries encParksInstance (encPair encUnary encUnary))) encBool := by
  unfold checkTreeSolutionBin kingAdjCheck
  let encP := encPair (encPair encNat encNat)
    (encWithEntries encParksInstance (encPair encUnary encUnary))
  have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦ p.1.1)
      encP encNat := by fun_prop
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦ p.1.2)
      encP encNat := by fun_prop
  have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦ p.2.1)
      encP encParksInstance := by fun_prop
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦ p.2.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦ uRows p.2.1)
      encP encUnary := computableInPolyTime_uRows.comp hx
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦ uCols p.2.1)
      encP encUnary := computableInPolyTime_uCols.comp hx
  have hwf : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦ wellFormedCheck p.2.1)
      encP encBool := computableInPolyTime_wellFormedCheck.comp hx
  have hcol : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦
        (List.range (uCols p.2.1)).all fun j ↦
          decide (p.2.2.countP (fun sq ↦ decide (sq.2 = j)) = p.1.1))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hcnt : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ ↦
          q.1.2.2.countP (fun sq ↦ decide (sq.2 = q.2)))
        (encPair encP encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (by fun_prop) ?_
      fun_prop
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp hcnt)
      (hc.comp (ComputableInPolyTime.fst _ _))
  have hrow : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦
        (List.range (uRows p.2.1)).all fun i ↦
          decide (p.2.2.countP (fun sq ↦ decide (sq.1 = i)) = p.1.2))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hcnt : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ ↦
          q.1.2.2.countP (fun sq ↦ decide (sq.1 = q.2)))
        (encPair encP encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (by fun_prop) ?_
      fun_prop
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp hcnt)
      (hr.comp (ComputableInPolyTime.fst _ _))
  have hpark : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦
        (List.range (uRows p.2.1)).all fun k ↦
          decide (p.2.2.countP
            (fun sq ↦ decide (p.2.1.colors.getD (sq.1 * uCols p.2.1 + sq.2) 0 = k)) = p.1.2))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hm) ?_
    have hcnt : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ ↦
          q.1.2.2.countP (fun sq ↦
            decide (q.1.2.1.colors.getD (sq.1 * uCols q.1.2.1 + sq.2) 0 = q.2)))
        (encPair encP encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (by fun_prop) ?_
      have hidx : ComputableInPolyTime
          (fun z : (((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ) × (ℕ × ℕ) ↦
            z.2.1 * uCols z.1.1.2.1 + z.2.2)
          (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encUnary := by
        have huc : ComputableInPolyTime
            (fun z : (((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ) × (ℕ × ℕ) ↦
              uCols z.1.1.2.1)
            (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encUnary :=
          hn.comp (by fun_prop)
        have hz1 : ComputableInPolyTime
            (fun z : (((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ) × (ℕ × ℕ) ↦ z.2.1)
            (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
        have hz2 : ComputableInPolyTime
            (fun z : (((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ) × (ℕ × ℕ) ↦ z.2.2)
            (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
        exact ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hz1 huc) hz2
      have hcol_at : ComputableInPolyTime
          (fun z : (((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ) × (ℕ × ℕ) ↦
            z.1.1.2.1.colors.getD (z.2.1 * uCols z.1.1.2.1 + z.2.2) 0)
          (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) hidx 0
      have hk_bin : ComputableInPolyTime
          (fun z : (((ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ))) × ℕ) × (ℕ × ℕ) ↦ z.1.2)
          (encPair (encPair encP encUnary) (encPair encUnary encUnary)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact ComputableInPolyTime.decide_eq' hcol_at hk_bin
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp hcnt)
      (hr.comp (ComputableInPolyTime.fst _ _))
  have hka : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ParksInstance × List (ℕ × ℕ)) ↦
        p.2.2.all fun a ↦ p.2.2.all fun b ↦
          !decide (a ≠ b ∧ a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1 ∧ a.2 ≤ b.2 + 1 ∧ b.2 ≤ a.2 + 1))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput hl ?_
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    fun_prop
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hwf hcol) hrow) hpark) hka

private lemma checkTreeSolutionBin_iff (c r : ℕ) {x : ParksInstance} {l : List (ℕ × ℕ)}
    (hnodup : l.Nodup) (hsub : ∀ sq ∈ l, sq ∈ boardCandidates x) :
    checkTreeSolutionBin ((c, r), (x, l)) = true ↔
      ∃ hx : x.IsWellFormed, (x.toPuzzle c r hx).IsValidSolution
        (Finset.univ.filter fun p : Square (x.toPuzzle c r hx).rows (x.toPuzzle c r hx).cols ↦
          (p.1.val, p.2.val) ∈ l.toFinset) := by
  have hcount (P : ℕ × ℕ → Bool) :
      l.countP P = (l.toFinset.filter (fun sq ↦ P sq = true)).card := by
    rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hnodup.filter _),
      List.countP_eq_length_filter]
  simp only [checkTreeSolutionBin, Bool.and_eq_true, wellFormedCheck_eq_true_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hx, hcol⟩, hrow⟩, hpark⟩, hka⟩
    have hm : uRows x = (x.toPuzzle c r hx).rows :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_right _ hx.2.1)
    have hn : uCols x = (x.toPuzzle c r hx).cols :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_left _ hx.1)
    refine ⟨hx, ParksPuzzle.isValidSolution_iff.mpr
      ⟨isValidTreeConfig_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_, fun p hp q hq hkpq ↦ ?_⟩,
        fun k ↦ ?_⟩⟩
    · have hj := hcol j.val (hn.symm ▸ j.isLt)
      rw [hcount] at hj
      convert hj using 1
      refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hp ⊢
        exact ⟨hp.1, by simp [hp.2]⟩
      · intro p _ q _ h
        exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · intro sq hsq
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hsq
        have hbd := mem_boardCandidates_iff.mp (hsub sq hsq.1)
        refine ⟨(⟨sq.1, hm ▸ hbd.1⟩, ⟨sq.2, hn ▸ hbd.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨hsq.1, Fin.ext hsq.2⟩
    · have hi := hrow i.val (hm.symm ▸ i.isLt)
      rw [hcount] at hi
      convert hi using 1
      refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hp ⊢
        exact ⟨hp.1, by simp [hp.2]⟩
      · intro p _ q _ h
        exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · intro sq hsq
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hsq
        have hbd := mem_boardCandidates_iff.mp (hsub sq hsq.1)
        refine ⟨(⟨sq.1, hm ▸ hbd.1⟩, ⟨sq.2, hn ▸ hbd.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨hsq.1, Fin.ext hsq.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hp hq
      have hbad := hka _ hp _ hq
      simp only [kingAdjCheck, Bool.not_eq_true', decide_eq_false_iff_not] at hbad
      rw [isKingAdj_iff] at hkpq
      apply hbad
      refine ⟨fun heq ↦ hkpq.1 (Prod.ext (Fin.ext (congrArg Prod.fst heq))
        (Fin.ext (congrArg Prod.snd heq))), hkpq.2.1, hkpq.2.2.1, hkpq.2.2.2.1, hkpq.2.2.2.2⟩
    · have hk := hpark k.val (hm.symm ▸ k.isLt)
      rw [hcount] at hk
      convert hk using 1
      refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hp ⊢
        refine ⟨hp.1, ?_⟩
        have hpk := congrArg Fin.val hp.2
        simpa [ParksInstance.toPuzzle, hn] using hpk
      · intro p _ q _ h
        exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · intro sq hsq
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hsq
        have hbd := mem_boardCandidates_iff.mp (hsub sq hsq.1)
        refine ⟨(⟨sq.1, hm ▸ hbd.1⟩, ⟨sq.2, hn ▸ hbd.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨hsq.1, Fin.ext (by simpa [ParksInstance.toPuzzle, hn] using hsq.2)⟩
  · rintro ⟨hx, hsol⟩
    rw [ParksPuzzle.isValidSolution_iff, isValidTreeConfig_iff] at hsol
    rcases hsol with ⟨⟨hcol, hrow, hka⟩, hpark⟩
    have hm : uRows x = (x.toPuzzle c r hx).rows :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_right _ hx.2.1)
    have hn : uCols x = (x.toPuzzle c r hx).cols :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_left _ hx.1)
    refine ⟨⟨⟨⟨hx, fun j hj ↦ ?_⟩, fun i hi ↦ ?_⟩, fun k hk ↦ ?_⟩, fun a ha b hb ↦ ?_⟩
    · rw [hcount, ← hcol ⟨j, hn ▸ hj⟩]
      symm
      refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hp ⊢
        exact ⟨hp.1, by simp [hp.2]⟩
      · intro p _ q _ h
        exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · intro sq hsq
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hsq
        have hbd := mem_boardCandidates_iff.mp (hsub sq hsq.1)
        refine ⟨(⟨sq.1, hm ▸ hbd.1⟩, ⟨sq.2, hn ▸ hbd.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨hsq.1, Fin.ext hsq.2⟩
    · rw [hcount, ← hrow ⟨i, hm ▸ hi⟩]
      symm
      refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hp ⊢
        exact ⟨hp.1, by simp [hp.2]⟩
      · intro p _ q _ h
        exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · intro sq hsq
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hsq
        have hbd := mem_boardCandidates_iff.mp (hsub sq hsq.1)
        refine ⟨(⟨sq.1, hm ▸ hbd.1⟩, ⟨sq.2, hn ▸ hbd.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨hsq.1, Fin.ext hsq.2⟩
    · rw [hcount, ← hpark ⟨k, hm ▸ hk⟩]
      symm
      refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hp ⊢
        refine ⟨hp.1, ?_⟩
        have hpk := congrArg Fin.val hp.2
        simpa [ParksInstance.toPuzzle, hn] using hpk
      · intro p _ q _ h
        exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · intro sq hsq
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hsq
        have hbd := mem_boardCandidates_iff.mp (hsub sq hsq.1)
        refine ⟨(⟨sq.1, hm ▸ hbd.1⟩, ⟨sq.2, hn ▸ hbd.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨hsq.1, Fin.ext (by simpa [ParksInstance.toPuzzle, hn] using hsq.2)⟩
    · simp only [kingAdjCheck, Bool.not_eq_true', decide_eq_false_iff_not]
      intro hbad
      have hba := mem_boardCandidates_iff.mp (hsub a ha)
      have hbb := mem_boardCandidates_iff.mp (hsub b hb)
      let pa : Square (x.toPuzzle c r hx).rows (x.toPuzzle c r hx).cols :=
        (⟨a.1, hm ▸ hba.1⟩, ⟨a.2, hn ▸ hba.2⟩)
      let pb : Square (x.toPuzzle c r hx).rows (x.toPuzzle c r hx).cols :=
        (⟨b.1, hm ▸ hbb.1⟩, ⟨b.2, hn ▸ hbb.2⟩)
      have hpa : pa ∈ Finset.univ.filter fun p : Square (x.toPuzzle c r hx).rows
          (x.toPuzzle c r hx).cols ↦ (p.1.val, p.2.val) ∈ l.toFinset := by simp [pa, ha]
      have hpb : pb ∈ Finset.univ.filter fun p : Square (x.toPuzzle c r hx).rows
          (x.toPuzzle c r hx).cols ↦ (p.1.val, p.2.val) ∈ l.toFinset := by simp [pb, hb]
      exact hka pa hpa pb hpb (isKingAdj_iff.mpr ⟨fun heq ↦ hbad.1 (by
        have h1 := congrArg (fun p : Square (x.toPuzzle c r hx).rows (x.toPuzzle c r hx).cols ↦
          p.1.val) heq
        have h2 := congrArg (fun p : Square (x.toPuzzle c r hx).rows (x.toPuzzle c r hx).cols ↦
          p.2.val) heq
        exact Prod.ext h1 h2), hbad.2.1, hbad.2.2.1, hbad.2.2.2.1, hbad.2.2.2.2⟩)

private lemma parksLanguage_eq_subset (c r : ℕ) :
    parksLanguage c r =
      {x | ∃ S : Finset (ℕ × ℕ), (∀ sq ∈ S, sq ∈ boardCandidates x) ∧
        ∃ hx : x.IsWellFormed,
          (x.toPuzzle c r hx).IsValidSolution
            (Finset.univ.filter fun p : Square (x.toPuzzle c r hx).rows (x.toPuzzle c r hx).cols ↦
              (p.1.val, p.2.val) ∈ S)} := by
  ext x
  simp only [parksLanguage, ParksPuzzle.hasSolution_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, T, hT⟩
    refine ⟨T.image (fun p ↦ (p.1.val, p.2.val)), ?_, hx, ?_⟩
    · intro sq hsq
      rcases Finset.mem_image.mp hsq with ⟨p, _, rfl⟩
      rw [mem_boardCandidates_iff]
      have hm : uRows x = x.rows :=
        Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_right _ hx.2.1)
      have hn : uCols x = x.cols :=
        Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_left _ hx.1)
      rw [hm, hn]; exact ⟨p.1.isLt, p.2.isLt⟩
    · convert hT using 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨q, hq, hqp⟩ ↦ (Prod.ext (Fin.ext (congrArg Prod.fst hqp))
        (Fin.ext (congrArg Prod.snd hqp))) ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
  · rintro ⟨S, _, hx, hT⟩
    exact ⟨hx, _, hT⟩

/-! ### Membership in `Cslib.Complexity.NP` -/

/-- **Section 4**: for any `c, r`, the `(c, r)`-tree Parks puzzle decision
problem belongs to `Cslib.Complexity.NP`. -/
theorem parksLanguage_mem_NP (c r : ℕ) :
    parksLanguage c r ∈ NP encParksInstance := by
  rw [parksLanguage_eq_subset]
  have hcheck : ComputableInPolyTime (fun p : ParksInstance × List (ℕ × ℕ) ↦
      checkTreeSolutionBin ((c, r), p))
      (encWithEntries encParksInstance (encPair encUnary encUnary)) encBool :=
    computableInPolyTime_checkTreeSolutionBin.comp
      ((ComputableInPolyTime.const (c, r)).prod (ComputableInPolyTime.id'))
  exact mem_NP_of_subsetWitness computableInPolyTime_boardCandidates hcheck
    (fun _ _ hnodup hsub ↦ checkTreeSolutionBin_iff c r hnodup hsub)

/-- Uniform `(c, r)`-tree Parks with `(c, r)` given in the input belongs to
`Cslib.Complexity.NP`. -/
theorem generalParksLanguage_mem_NP :
    generalParksLanguage ∈ NP encGeneralParksInstance := by
  have hsub_eq : generalParksLanguage =
      {x : GeneralParksInstance | ∃ S : Finset (ℕ × ℕ),
        (∀ sq ∈ S, sq ∈ boardCandidates x.toParksInstance) ∧
        0 < x.c ∧ 0 < x.r ∧ ∃ hx : x.toParksInstance.IsWellFormed,
          (x.toParksInstance.toPuzzle x.c x.r hx).IsValidSolution
            (Finset.univ.filter fun p : Square x.rows x.cols ↦ (p.1.val, p.2.val) ∈ S)} := by
    ext x
    simp only [generalParksLanguage, Set.mem_ofPred_eq]
    rw [parksLanguage_eq_subset]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hc, hr, S, hS, hx, hsol⟩; exact ⟨S, hS, hc, hr, hx, hsol⟩
    · rintro ⟨S, hS, hc, hr, hx, hsol⟩; exact ⟨hc, hr, S, hS, hx, hsol⟩
  rw [hsub_eq]
  have hproj : ComputableInPolyTime GeneralParksInstance.toParksInstance
      encGeneralParksInstance encParksInstance := by
    unfold GeneralParksInstance.toParksInstance
    fun_prop
  have hcand : ComputableInPolyTime
      (fun x : GeneralParksInstance ↦ boardCandidates x.toParksInstance)
      encGeneralParksInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_boardCandidates.comp hproj
  have hcheck : ComputableInPolyTime
      (fun p : GeneralParksInstance × List (ℕ × ℕ) ↦
        decide (0 < p.1.c) && decide (0 < p.1.r) &&
          checkTreeSolutionBin ((p.1.c, p.1.r), (p.1.toParksInstance, p.2)))
      (encWithEntries encGeneralParksInstance (encPair encUnary encUnary)) encBool := by
    have hc0 : ComputableInPolyTime
        (fun p : GeneralParksInstance × List (ℕ × ℕ) ↦ decide (0 < p.1.c))
        (encWithEntries encGeneralParksInstance (encPair encUnary encUnary)) encBool := by
      have h1 : ComputableInPolyTime
          (fun p : GeneralParksInstance × List (ℕ × ℕ) ↦ p.1.c)
          (encWithEntries encGeneralParksInstance (encPair encUnary encUnary)) encNat := by fun_prop
      exact ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 0).prod h1)
    have hr0 : ComputableInPolyTime
        (fun p : GeneralParksInstance × List (ℕ × ℕ) ↦ decide (0 < p.1.r))
        (encWithEntries encGeneralParksInstance (encPair encUnary encUnary)) encBool := by
      have h1 : ComputableInPolyTime
          (fun p : GeneralParksInstance × List (ℕ × ℕ) ↦ p.1.r)
          (encWithEntries encGeneralParksInstance (encPair encUnary encUnary)) encNat := by fun_prop
      exact ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 0).prod h1)
    have hsol : ComputableInPolyTime
        (fun p : GeneralParksInstance × List (ℕ × ℕ) ↦
          checkTreeSolutionBin ((p.1.c, p.1.r), (p.1.toParksInstance, p.2)))
        (encWithEntries encGeneralParksInstance (encPair encUnary encUnary)) encBool :=
      computableInPolyTime_checkTreeSolutionBin.comp
        ((((ComputableInPolyTime.of_eq (fun _ ↦ rfl)).comp (by fun_prop) :
            ComputableInPolyTime (fun p : GeneralParksInstance × List (ℕ × ℕ) ↦ p.1.c)
              _ encNat).prod
          (by fun_prop)).prod
          ((hproj.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc0 hr0) hsol
  refine mem_NP_of_subsetWitness hcand hcheck fun x l hnodup hsub ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    checkTreeSolutionBin_iff x.c x.r hnodup hsub, and_assoc]
  rfl

/-! ### Park Contiguity in P and Contiguous Parks in NP -/

/-- One BFS expansion step on a visited-coordinate bitmask `vis` aligned with `boardCandidates x`,
using the coordinate list `cands = boardCandidates x` and park color `k`. -/
private def bfsExpandStep (par : (ParksInstance × ℕ) × List (ℕ × ℕ)) (vis : List Bool) (_ : Bool) :
    List Bool :=
  let x := par.1.1
  let k := par.1.2
  let cands := par.2
  let n := uCols x
  (cands.zipIdx).map fun sqi ↦
    let sq := sqi.1
    let idx := sqi.2
    vis.getD idx false ||
      (decide (x.colors.getD (sq.1 * n + sq.2) 0 = k) &&
        ((cands.zipIdx).any fun sqj ↦
          vis.getD sqj.2 false &&
            (decide (sqj.1.1 = sq.1 ∧ (sqj.1.2 + 1 = sq.2 ∨ sq.2 + 1 = sqj.1.2)) ||
             decide (sqj.1.2 = sq.2 ∧ (sqj.1.1 + 1 = sq.1 ∨ sq.1 + 1 = sqj.1.1)))))

private lemma length_bfsExpandStep (par : (ParksInstance × ℕ) × List (ℕ × ℕ))
    (vis : List Bool) (b : Bool) :
    (bfsExpandStep par vis b).length = par.2.length := by
  simp [bfsExpandStep]

/-- Executable contiguity check for a single park `k` of a well-formed `ParksInstance`. -/
private def parkContiguousCheck (x : ParksInstance) (k : ℕ) : Bool :=
  let cands := boardCandidates x
  let n := uCols x
  let N := cands.length
  let startIdx :=
    (cands.map fun sq ↦ decide (x.colors.getD (sq.1 * n + sq.2) 0 = k)).idxOf true
  decide (startIdx < N) &&
    let init : List Bool := (List.range N).map fun idx ↦ decide (idx = startIdx)
    let final : List Bool := (List.replicate N true).foldl (bfsExpandStep ((x, k), cands)) init
    (cands.zipIdx).all fun sqi ↦
      !decide (x.colors.getD (sqi.1.1 * n + sqi.1.2) 0 = k) || final.getD sqi.2 false

/-- Executable contiguity check for all parks of a `ParksInstance`. -/
def isContiguousCheck (x : ParksInstance) : Bool :=
  wellFormedCheck x && (List.range (uRows x)).all (fun k ↦ parkContiguousCheck x k)

private lemma computableInPolyTime_bfsExpandStep :
    ComputableInPolyTime
      (fun p : (((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool ↦
        bfsExpandStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encParksInstance encUnary)
        (encList (encPair encUnary encUnary))) encBits) encBool) encBits := by
  unfold bfsExpandStep
  let encS := encPair (encPair (encPair (encPair encParksInstance encUnary)
    (encList (encPair encUnary encUnary))) encBits) encBool
  have hzip : ComputableInPolyTime
      (fun p : (((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool ↦ p.1.1.2.zipIdx)
      encS (encList (encPair (encPair encUnary encUnary) encUnary)) := by
    have hc : ComputableInPolyTime
        (fun p : (((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool ↦ p.1.1.2)
        encS (encList (encPair encUnary encUnary)) := by fun_prop
    exact (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hc
  refine (bits_encList_polyTime encBool).2.comp ?_
  refine ComputableInPolyTime.mapWithInput hzip ?_
  let encT := encPair encS (encPair (encPair encUnary encUnary) encUnary)
  have hvis1 : ComputableInPolyTime
      (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
        ((ℕ × ℕ) × ℕ) ↦ q.1.1.2.getD q.2.2 false) encT encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hcol1 : ComputableInPolyTime
      (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
        ((ℕ × ℕ) × ℕ) ↦
        decide (q.1.1.1.1.1.colors.getD (q.2.1.1 * uCols q.1.1.1.1.1 + q.2.1.2) 0 =
          q.1.1.1.1.2)) encT encBool := by
    have huc : ComputableInPolyTime
        (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
          ((ℕ × ℕ) × ℕ) ↦ uCols q.1.1.1.1.1) encT encUnary :=
      computableInPolyTime_uCols.comp (by fun_prop)
    have hidx : ComputableInPolyTime
        (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
          ((ℕ × ℕ) × ℕ) ↦ q.2.1.1 * uCols q.1.1.1.1.1 + q.2.1.2) encT encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (by fun_prop) huc)
        (by fun_prop)
    have hcols : ComputableInPolyTime
        (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
          ((ℕ × ℕ) × ℕ) ↦ q.1.1.1.1.1.colors) encT (encList encNat) := by fun_prop
    have hget : ComputableInPolyTime
        (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
          ((ℕ × ℕ) × ℕ) ↦
          q.1.1.1.1.1.colors.getD (q.2.1.1 * uCols q.1.1.1.1.1 + q.2.1.2) 0) encT encNat :=
      ComputableInPolyTime.listGetDWithInput hcols hidx 0
    have hk : ComputableInPolyTime
        (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
          ((ℕ × ℕ) × ℕ) ↦ q.1.1.1.1.2) encT encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact ComputableInPolyTime.decide_eq' hget hk
  have hany : ComputableInPolyTime
      (fun q : ((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
        ((ℕ × ℕ) × ℕ) ↦
        (q.1.1.1.2.zipIdx).any fun sqj ↦
          q.1.1.2.getD sqj.2 false &&
            (decide (sqj.1.1 = q.2.1.1 ∧ (sqj.1.2 + 1 = q.2.1.2 ∨ q.2.1.2 + 1 = sqj.1.2)) ||
             decide (sqj.1.2 = q.2.1.2 ∧ (sqj.1.1 + 1 = q.2.1.1 ∨ q.2.1.1 + 1 = sqj.1.1))))
      encT encBool := by
    refine ComputableInPolyTime.anyWithInput (hzip.comp (ComputableInPolyTime.fst _ _)) ?_
    have hvis2 : ComputableInPolyTime
        (fun z : (((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
          ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) ↦ z.1.1.1.2.getD z.2.2 false)
        (encPair encT (encPair (encPair encUnary encUnary) encUnary)) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
    have hadj : ComputableInPolyTime
        (fun z : (((((ParksInstance × ℕ) × List (ℕ × ℕ)) × List Bool) × Bool) ×
          ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) ↦
          decide (z.2.1.1 = z.1.2.1.1 ∧ (z.2.1.2 + 1 = z.1.2.1.2 ∨ z.1.2.1.2 + 1 = z.2.1.2)) ||
          decide (z.2.1.2 = z.1.2.1.2 ∧ (z.2.1.1 + 1 = z.1.2.1.1 ∨ z.1.2.1.1 + 1 = z.2.1.1)))
        (encPair encT (encPair (encPair encUnary encUnary) encUnary)) encBool := by
      fun_prop
    exact ComputableInPolyTime.bool_and' hvis2 hadj
  exact ComputableInPolyTime.bool_or' hvis1 (ComputableInPolyTime.bool_and' hcol1 hany)

private lemma computableInPolyTime_parkContiguousCheck :
    ComputableInPolyTime (fun p : ParksInstance × ℕ ↦ parkContiguousCheck p.1 p.2)
      (encPair encParksInstance encUnary) encBool := by
  unfold parkContiguousCheck
  let encPK := encPair encParksInstance encUnary
  have hcands : ComputableInPolyTime (fun p : ParksInstance × ℕ ↦ boardCandidates p.1)
      encPK (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_boardCandidates.comp (ComputableInPolyTime.fst _ _)
  have hN : ComputableInPolyTime (fun p : ParksInstance × ℕ ↦ (boardCandidates p.1).length)
      encPK encUnary := (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hcands
  have hmask : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦
        (boardCandidates p.1).map fun sq ↦
          decide (p.1.colors.getD (sq.1 * uCols p.1 + sq.2) 0 = p.2))
      encPK (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput hcands ?_
    have huc : ComputableInPolyTime (fun q : (ParksInstance × ℕ) × (ℕ × ℕ) ↦ uCols q.1.1)
        (encPair encPK (encPair encUnary encUnary)) encUnary :=
      computableInPolyTime_uCols.comp (by fun_prop)
    have hidx : ComputableInPolyTime
        (fun q : (ParksInstance × ℕ) × (ℕ × ℕ) ↦ q.2.1 * uCols q.1.1 + q.2.2)
        (encPair encPK (encPair encUnary encUnary)) encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (by fun_prop) huc)
        (by fun_prop)
    have hcols : ComputableInPolyTime (fun q : (ParksInstance × ℕ) × (ℕ × ℕ) ↦ q.1.1.colors)
        (encPair encPK (encPair encUnary encUnary)) (encList encNat) := by fun_prop
    have hget : ComputableInPolyTime
        (fun q : (ParksInstance × ℕ) × (ℕ × ℕ) ↦
          q.1.1.colors.getD (q.2.1 * uCols q.1.1 + q.2.2) 0)
        (encPair encPK (encPair encUnary encUnary)) encNat :=
      ComputableInPolyTime.listGetDWithInput hcols hidx 0
    have hk : ComputableInPolyTime (fun q : (ParksInstance × ℕ) × (ℕ × ℕ) ↦ q.1.2)
        (encPair encPK (encPair encUnary encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact ComputableInPolyTime.decide_eq' hget hk
  have hstart : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦
        ((boardCandidates p.1).map fun sq ↦
          decide (p.1.colors.getD (sq.1 * uCols p.1 + sq.2) 0 = p.2)).idxOf true)
      encPK encUnary :=
    ComputableInPolyTime.idxOfWithInput hmask (ComputableInPolyTime.const true)
  have hinit : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦
        (List.range (boardCandidates p.1).length).map fun idx ↦
          decide (idx = ((boardCandidates p.1).map fun sq ↦
            decide (p.1.colors.getD (sq.1 * uCols p.1 + sq.2) 0 = p.2)).idxOf true))
      encPK encBits := by
    refine (bits_encList_polyTime encBool).2.comp ?_
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
      (hstart.comp (ComputableInPolyTime.fst _ _))
  have hpar : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦ ((p.1, p.2), boardCandidates p.1))
      encPK (encPair (encPair encParksInstance encUnary) (encList (encPair encUnary encUnary))) :=
    ComputableInPolyTime.id'.prod hcands
  have hrep : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦ List.replicate (boardCandidates p.1).length true)
      encPK encBits :=
    (ComputableInPolyTime.of_eq (fun _ ↦ rfl)).comp hN
  have hfinal : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦
        (List.replicate (boardCandidates p.1).length true).foldl
          (bfsExpandStep ((p.1, p.2), boardCandidates p.1))
          ((List.range (boardCandidates p.1).length).map fun idx ↦
            decide (idx = ((boardCandidates p.1).map fun sq ↦
              decide (p.1.colors.getD (sq.1 * uCols p.1 + sq.2) 0 = p.2)).idxOf true)))
      encPK encBits := by
    refine ComputableInPolyTime.foldlWith (encA := encBool) (encL := encBits)
      (encB := encBits) (encP := encPair (encPair encParksInstance encUnary)
        (encList (encPair encUnary encUnary)))
      hpar hrep hinit computableInPolyTime_bfsExpandStep
      (B := fun p ↦ (boardCandidates p.1).length)
      (by simpa only [encUnary_apply, List.length_replicate] using hN.polyBounded_length)
      (fun p i _ ↦ ?_)
    have hfold_len : ∀ (l : List Bool) (v : List Bool),
        v.length = (boardCandidates p.1).length →
        (l.foldl (bfsExpandStep ((p.1, p.2), boardCandidates p.1)) v).length =
          (boardCandidates p.1).length := by
      intro l
      induction l with
      | nil => intro v hv; exact hv
      | cons b t ih => intro v _; exact ih _ (length_bfsExpandStep _ _ _)
    simp only [encBits_apply]
    exact (hfold_len _ _ (by simp)).le
  have hnonempty : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦
        decide (((boardCandidates p.1).map fun sq ↦
          decide (p.1.colors.getD (sq.1 * uCols p.1 + sq.2) 0 = p.2)).idxOf true <
          (boardCandidates p.1).length)) encPK encBool :=
    ComputableInPolyTime.unary_lt.comp (hstart.prod hN)
  have hall : ComputableInPolyTime
      (fun p : ParksInstance × ℕ ↦
        ((boardCandidates p.1).zipIdx).all fun sqi ↦
          !decide (p.1.colors.getD (sqi.1.1 * uCols p.1 + sqi.1.2) 0 = p.2) ||
          ((List.replicate (boardCandidates p.1).length true).foldl
            (bfsExpandStep ((p.1, p.2), boardCandidates p.1))
            ((List.range (boardCandidates p.1).length).map fun idx ↦
              decide (idx = ((boardCandidates p.1).map fun sq ↦
                decide (p.1.colors.getD (sq.1 * uCols p.1 + sq.2) 0 = p.2)).idxOf
                  true))).getD sqi.2 false)
      encPK encBool := by
    refine ComputableInPolyTime.allWithInput
      ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hcands) ?_
    have hget_f : ComputableInPolyTime
        (fun q : (ParksInstance × ℕ) × ((ℕ × ℕ) × ℕ) ↦
          ((List.replicate (boardCandidates q.1.1).length true).foldl
            (bfsExpandStep ((q.1.1, q.1.2), boardCandidates q.1.1))
            ((List.range (boardCandidates q.1.1).length).map fun idx ↦
              decide (idx = ((boardCandidates q.1.1).map fun sq ↦
                decide (q.1.1.colors.getD (sq.1 * uCols q.1.1 + sq.2) 0 =
                  q.1.2)).idxOf true))).getD q.2.2 false)
        (encPair encPK (encPair (encPair encUnary encUnary) encUnary)) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        (hfinal.comp
          (ComputableInPolyTime.fst encPK (encPair (encPair encUnary encUnary) encUnary)))
        (by fun_prop) false
    have hcol_q : ComputableInPolyTime
        (fun q : (ParksInstance × ℕ) × ((ℕ × ℕ) × ℕ) ↦
          !decide (q.1.1.colors.getD (q.2.1.1 * uCols q.1.1 + q.2.1.2) 0 = q.1.2))
        (encPair encPK (encPair (encPair encUnary encUnary) encUnary)) encBool := by
      have huc : ComputableInPolyTime (fun q : (ParksInstance × ℕ) × ((ℕ × ℕ) × ℕ) ↦ uCols q.1.1)
          (encPair encPK (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
        computableInPolyTime_uCols.comp (by fun_prop)
      have hidx : ComputableInPolyTime
          (fun q : (ParksInstance × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1 * uCols q.1.1 + q.2.1.2)
          (encPair encPK (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (by fun_prop) huc)
          (by fun_prop)
      have hcols : ComputableInPolyTime
          (fun q : (ParksInstance × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.1.1.colors)
          (encPair encPK (encPair (encPair encUnary encUnary) encUnary)) (encList encNat) := by
        fun_prop
      have hget : ComputableInPolyTime
          (fun q : (ParksInstance × ℕ) × ((ℕ × ℕ) × ℕ) ↦
            q.1.1.colors.getD (q.2.1.1 * uCols q.1.1 + q.2.1.2) 0)
          (encPair encPK (encPair (encPair encUnary encUnary) encUnary)) encNat :=
        ComputableInPolyTime.listGetDWithInput hcols hidx 0
      have hk : ComputableInPolyTime (fun q : (ParksInstance × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.1.2)
          (encPair encPK (encPair (encPair encUnary encUnary) encUnary)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hget hk)
    exact ComputableInPolyTime.bool_or' hcol_q hget_f
  exact ComputableInPolyTime.bool_and' hnonempty hall

private lemma computableInPolyTime_isContiguousCheck :
    ComputableInPolyTime isContiguousCheck encParksInstance encBool := by
  unfold isContiguousCheck
  refine ComputableInPolyTime.bool_and' computableInPolyTime_wellFormedCheck ?_
  exact ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_uRows)
    computableInPolyTime_parkContiguousCheck

private lemma isContiguousCheck_eq_true_iff (x : ParksInstance) :
    isContiguousCheck x = true ↔
      ∃ hx : x.IsWellFormed, (x.toPuzzle 1 1 hx).IsContiguous := by
  simp only [isContiguousCheck, Bool.and_eq_true, wellFormedCheck_eq_true_iff,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, ParksPuzzle.isContiguous_iff.mpr fun k ↦ ?_⟩
    have hm : uRows x = x.rows :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_right _ hx.2.1)
    have hn : uCols x = x.cols :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_left _ hx.1)
    have hk := hall k.val (hm.symm ▸ k.isLt)
    simp only [parkContiguousCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
    rcases hk with ⟨hstart, hreach⟩
    set cands := boardCandidates x
    set N := cands.length
    set mask := cands.map fun sq ↦ decide (x.colors.getD (sq.1 * uCols x + sq.2) 0 =
      k.val)
    set startIdx := mask.idxOf true
    set init : List Bool := (List.range N).map fun idx ↦ decide (idx = startIdx)
    have hN_pos : cands.length = x.rows * x.cols := by
      simp [cands, boardCandidates, List.length_flatMap, hm, hn]
    have hidx_get : ∀ idx (hidx : idx < N),
        (cands[idx]).1 * x.cols + (cands[idx]).2 = idx := by
      intro idx hidx
      have hlen_row : ∀ m' : ℕ, ((List.range m').flatMap fun i ↦
          (List.range x.cols).map fun j ↦ (i, j)).length = m' * x.cols := fun m' ↦ by
        simp [List.length_flatMap]
      have hget_pair : ∀ (m' idx' : ℕ) (h' : idx' < m' * x.cols),
          ((List.range m').flatMap fun i ↦ (List.range x.cols).map fun j ↦ (i, j))[idx']'(by
            rw [hlen_row]; exact h') = (idx' / x.cols, idx' % x.cols) := by
        intro m'
        induction m' with
        | zero => intro idx' h'; omega
        | succ m' ih =>
          intro idx' h'
          simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          by_cases hlt : idx' < m' * x.cols
          · rw [List.getElem_append_left (by rw [hlen_row]; exact hlt)]
            exact ih idx' hlt
          · rw [List.getElem_append_right (by rw [hlen_row]; omega), List.getElem_map]
            simp only [hlen_row, List.getElem_range]
            have hdiv : idx' / x.cols = m' := by
              have := hx.2.1
              have hlt_s : idx' / x.cols < m' + 1 :=
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h')
              have hge_s : m' ≤ idx' / x.cols := Nat.le_div_iff_mul_le this |>.mpr (by omega)
              omega
            have hmod : idx' % x.cols = idx' - m' * x.cols := by
              have hdm := Nat.div_add_mod idx' x.cols
              rw [hdiv, Nat.mul_comm] at hdm; omega
            exact Prod.ext hdiv.symm hmod.symm
      have hpair := hget_pair x.rows idx (by rw [← hN_pos]; exact hidx)
      have hcand_eq : cands = (List.range x.rows).flatMap fun i ↦
          (List.range x.cols).map fun j ↦ (i, j) := by simp [cands, boardCandidates, hm, hn]
      simp only [hcand_eq] at hpair ⊢
      rw [hpair]
      dsimp only
      rw [Nat.mul_comm]
      exact Nat.div_add_mod idx x.cols
    -- Extract the starting square `s0` in park `k`
    have hstart_len : startIdx < mask.length := by
      change startIdx < (cands.map _).length; rw [List.length_map]; exact hstart
    have hstart_true : mask[startIdx]'hstart_len = true :=
      List.getElem_idxOf hstart_len
    simp only [mask, List.getElem_map, decide_eq_true_eq] at hstart_true
    have hbd0 := mem_boardCandidates_iff.mp (List.getElem_mem (by exact hstart))
    let π := x.toPuzzle 1 1 hx
    let s0 : Square π.rows π.cols :=
      (⟨(cands[startIdx]'hstart).1, show _ < x.rows from hm ▸ hbd0.1⟩,
       ⟨(cands[startIdx]'hstart).2, show _ < x.cols from hn ▸ hbd0.2⟩)
    have hs0_park : π.parkOf s0 = k := by
      apply Fin.ext
      simp only [π, ParksInstance.toPuzzle, s0, ← hn]
      have hlt_c : (cands[startIdx]'hstart).1 * uCols x + (cands[startIdx]'hstart).2 <
          x.colors.length := by
        rw [hx.2.2.1, hn]
        have h1 := hidx_get startIdx hstart
        omega
      rw [List.getD_eq_getElem _ _ hlt_c] at hstart_true ⊢
      exact hstart_true
    -- Soundness of BFS: every bit `idx` set in `t` steps is reachable from `s0` in park `k`.
    have hsound : ∀ (steps : ℕ) (idx : ℕ) (hidx : idx < N),
        ((List.replicate steps true).foldl (bfsExpandStep ((x, k.val), cands)) init).getD idx
          false = true →
        let hbd := mem_boardCandidates_iff.mp (List.getElem_mem hidx)
        let sq : Square π.rows π.cols :=
          (⟨(cands[idx]'hidx).1, show _ < x.rows from hm ▸ hbd.1⟩,
           ⟨(cands[idx]'hidx).2, show _ < x.cols from hn ▸ hbd.2⟩)
        ∃ hpk : π.parkOf sq = k,
          ((gridGraph π.rows π.cols).induce {p | π.parkOf p = k}).Reachable
            ⟨s0, hs0_park⟩ ⟨sq, hpk⟩ := by
      intro steps
      induction steps with
      | zero =>
        intro idx hidx hget
        rw [List.replicate_zero, List.foldl_nil] at hget
        dsimp only [init] at hget
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hidx),
          List.getElem_map, List.getElem_range, decide_eq_true_eq] at hget
        subst hget
        exact ⟨hs0_park, SimpleGraph.Reachable.refl _⟩
      | succ steps ih =>
        intro idx hidx hget
        rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil] at hget
        set prev := (List.replicate steps true).foldl (bfsExpandStep ((x, k.val), cands)) init
        have hlen_prev : prev.length = N := by
          have hlen_aux : ∀ (l : List Bool) (v : List Bool), v.length = N →
              (l.foldl (bfsExpandStep ((x, k.val), cands)) v).length = N := by
            intro l; induction l with
            | nil => intro v hv; exact hv
            | cons b t ih' => intro v _; exact ih' _ (length_bfsExpandStep _ _ _)
          exact hlen_aux _ _ (by simp [init])
        have hidx_z : idx < (cands.zipIdx).length := by simpa [N] using hidx
        rw [bfsExpandStep, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx_z),
          List.getElem_map] at hget
        simp only [List.getElem_zipIdx, zero_add, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, List.any_eq_true] at hget
        rcases hget with hprev | ⟨hcol_eq, ⟨sqj, hsqj_mem, hprev_j, hadj_j⟩⟩
        · exact ih idx hidx hprev
        · rcases List.mem_iff_getElem.mp hsqj_mem with ⟨j, hj_lt, rfl⟩
          have hj : j < N := by simpa [N] using hj_lt
          simp only [List.getElem_zipIdx, zero_add] at hprev_j hadj_j
          obtain ⟨hpk_j, hreach_j⟩ := ih j hj hprev_j
          have hpk_i : π.parkOf
              (⟨(cands[idx]'hidx).1,
                show _ < x.rows from hm ▸ (mem_boardCandidates_iff.mp (List.getElem_mem hidx)).1⟩,
               ⟨(cands[idx]'hidx).2,
                show _ < x.cols from hn ▸ (mem_boardCandidates_iff.mp (List.getElem_mem hidx)).2⟩) =
              k := by
            apply Fin.ext
            simp only [π, ParksInstance.toPuzzle, ← hn]
            have hlt_c : (cands[idx]'hidx).1 * uCols x + (cands[idx]'hidx).2 <
                x.colors.length := by
              rw [hx.2.2.1, hn]
              have h1 := hidx_get idx hidx
              omega
            rw [List.getD_eq_getElem _ _ hlt_c] at hcol_eq ⊢
            exact hcol_eq
          refine ⟨hpk_i, hreach_j.trans (SimpleGraph.Adj.reachable ?_)⟩
          rw [SimpleGraph.induce_adj, gridGraph_adj_iff, isOrthAdj_iff]
          simp only [Fin.ext_iff] at hadj_j ⊢
          exact hadj_j
    -- Every square of park `k` is marked in `final`, hence reachable from `s0`.
    have hall_reach : ∀ a : {p : Square π.rows π.cols // π.parkOf p = k},
        ((gridGraph π.rows π.cols).induce {p | π.parkOf p = k}).Reachable
          ⟨s0, hs0_park⟩ a := by
      rintro ⟨⟨i, j⟩, ha⟩
      let idx := i.val * x.cols + j.val
      have hidx : idx < N := by
        change idx < cands.length
        rw [hN_pos]
        calc i.val * x.cols + j.val < i.val * x.cols + x.cols := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * x.cols := by rw [Nat.succ_mul]
          _ ≤ x.rows * x.cols := Nat.mul_le_mul_right _ i.isLt
      have hcands_idx : cands[idx]'hidx = (i.val, j.val) := by
        have hlen_row : ∀ m' : ℕ, ((List.range m').flatMap fun i' ↦
            (List.range x.cols).map fun j' ↦ (i', j')).length = m' * x.cols := fun m' ↦ by
          simp [List.length_flatMap]
        have hcand_eq : cands = (List.range x.rows).flatMap fun i' ↦
            (List.range x.cols).map fun j' ↦ (i', j') := by simp [cands, boardCandidates, hm, hn]
        have h1 := hidx_get idx hidx
        have hdiv : idx / x.cols = i.val := by
          simp only [idx]
          rw [Nat.mul_comm i.val x.cols, Nat.mul_add_div hx.2.1,
            Nat.div_eq_of_lt (show j.val < x.cols from j.isLt), add_zero]
        have hmod : idx % x.cols = j.val := by
          simp only [idx]
          rw [Nat.mul_comm i.val x.cols, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (show j.val < x.cols from j.isLt)]
        have hget_pair : ∀ (m' idx' : ℕ) (h' : idx' < m' * x.cols),
            ((List.range m').flatMap fun i' ↦ (List.range x.cols).map fun j' ↦ (i', j'))[idx']'(by
              rw [hlen_row]; exact h') = (idx' / x.cols, idx' % x.cols) := by
          intro m'
          induction m' with
          | zero => intro idx' h'; omega
          | succ m' ih =>
            intro idx' h'
            simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            by_cases hlt : idx' < m' * x.cols
            · rw [List.getElem_append_left (by rw [hlen_row]; exact hlt)]; exact ih idx' hlt
            · rw [List.getElem_append_right (by rw [hlen_row]; omega), List.getElem_map]
              simp only [hlen_row, List.getElem_range]
              have hd : idx' / x.cols = m' := by
                have := hx.2.1
                have hlt_s : idx' / x.cols < m' + 1 :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h')
                have hge_s : m' ≤ idx' / x.cols := Nat.le_div_iff_mul_le this |>.mpr (by omega)
                omega
              have hmd : idx' % x.cols = idx' - m' * x.cols := by
                have hdm := Nat.div_add_mod idx' x.cols; rw [hd, Nat.mul_comm] at hdm; omega
              exact Prod.ext hd.symm hmd.symm
        simp only [hcand_eq]
        rw [hget_pair x.rows idx (by rw [← hN_pos]; exact hidx), hdiv, hmod]
      have hmem_z : ((i.val, j.val), idx) ∈ cands.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simpa [N] using hidx, by simp [hcands_idx]⟩
      have hhr := hreach ((i.val, j.val), idx) hmem_z
      have hcol_eq : x.colors.getD (i.val * uCols x + j.val) 0 = k.val := by
        have hlt_c : i.val * x.cols + j.val < x.colors.length := by
          rw [hx.2.2.1]; exact hN_pos ▸ hidx
        rw [hn, List.getD_eq_getElem _ _ hlt_c]
        have hpk := congrArg Fin.val ha
        simp only [π, ParksInstance.toPuzzle] at hpk
        rw [List.getD_eq_getElem _ _ hlt_c] at hpk
        exact hpk
      simp only [hcol_eq, decide_true, Bool.not_true, Bool.false_or] at hhr
      obtain ⟨hpk', hreach'⟩ := hsound N idx hidx hhr
      refine Eq.mpr ?_ hreach'
      congr 1
      apply Subtype.ext
      exact Prod.ext (Fin.ext (by simp [hcands_idx])) (Fin.ext (by simp [hcands_idx]))
    have : Nonempty ↑{p : Square π.rows π.cols | π.parkOf p = k} :=
      ⟨⟨s0, hs0_park⟩⟩
    exact ⟨fun a b ↦ (hall_reach a).symm.trans (hall_reach b)⟩
  · rintro ⟨hx, hconn⟩
    rw [ParksPuzzle.isContiguous_iff] at hconn
    have hm : uRows x = x.rows :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_right _ hx.2.1)
    have hn : uCols x = x.cols :=
      Nat.min_eq_right (by rw [hx.2.2.1]; exact Nat.le_mul_of_pos_left _ hx.1)
    refine ⟨hx, fun k hk ↦ ?_⟩
    let π := x.toPuzzle 1 1 hx
    set kfin : Fin π.rows := ⟨k, show k < x.rows from hm ▸ hk⟩
    set cands := boardCandidates x
    set N := cands.length
    set mask := cands.map fun sq ↦ decide (x.colors.getD (sq.1 * uCols x + sq.2) 0 = k)
    set startIdx := mask.idxOf true
    set init : List Bool := (List.range N).map fun idx ↦ decide (idx = startIdx)
    have hN_pos : cands.length = x.rows * x.cols := by
      simp [cands, boardCandidates, List.length_flatMap, hm, hn]
    have hcand_eq : cands = (List.range x.rows).flatMap fun i' ↦
        (List.range x.cols).map fun j' ↦ (i', j') := by simp [cands, boardCandidates, hm, hn]
    have hget_pair : ∀ (idx : ℕ) (hidx : idx < N),
        cands[idx]'hidx = (idx / x.cols, idx % x.cols) := by
      have hlen_row : ∀ m' : ℕ, ((List.range m').flatMap fun i' ↦
          (List.range x.cols).map fun j' ↦ (i', j')).length = m' * x.cols := fun m' ↦ by
        simp [List.length_flatMap]
      have aux : ∀ (m' idx' : ℕ) (h' : idx' < m' * x.cols),
          ((List.range m').flatMap fun i' ↦ (List.range x.cols).map fun j' ↦ (i', j'))[idx']'(by
            rw [hlen_row]; exact h') = (idx' / x.cols, idx' % x.cols) := by
        intro m'
        induction m' with
        | zero => intro idx' h'; omega
        | succ m' ih =>
          intro idx' h'
          simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          by_cases hlt : idx' < m' * x.cols
          · rw [List.getElem_append_left (by rw [hlen_row]; exact hlt)]; exact ih idx' hlt
          · rw [List.getElem_append_right (by rw [hlen_row]; omega), List.getElem_map]
            simp only [hlen_row, List.getElem_range]
            have hd : idx' / x.cols = m' := by
              have := hx.2.1
              have hlt_s : idx' / x.cols < m' + 1 :=
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h')
              have hge_s : m' ≤ idx' / x.cols := Nat.le_div_iff_mul_le this |>.mpr (by omega)
              omega
            have hmd : idx' % x.cols = idx' - m' * x.cols := by
              have hdm := Nat.div_add_mod idx' x.cols; rw [hd, Nat.mul_comm] at hdm; omega
            exact Prod.ext hd.symm hmd.symm
      intro idx hidx
      simp only [hcand_eq]
      exact aux x.rows idx (by rw [← hN_pos]; exact hidx)
    -- Park `kfin` is nonempty, so `true ∈ mask` and `startIdx < N`.
    obtain ⟨⟨p0, hp0⟩⟩ := (hconn kfin).nonempty
    have htrue_mem : true ∈ mask := by
      simp only [mask, List.mem_map, decide_eq_true_eq]
      refine ⟨(p0.1.val, p0.2.val), mem_boardCandidates_iff.mpr ⟨hm.symm ▸ p0.1.isLt,
        hn.symm ▸ p0.2.isLt⟩, ?_⟩
      have hlt_c : p0.1.val * x.cols + p0.2.val < x.colors.length := by
        rw [hx.2.2.1]
        calc p0.1.val * x.cols + p0.2.val < p0.1.val * x.cols + x.cols :=
              Nat.add_lt_add_left p0.2.isLt _
          _ = (p0.1.val + 1) * x.cols := by rw [Nat.succ_mul]
          _ ≤ x.rows * x.cols := Nat.mul_le_mul_right _ p0.1.isLt
      rw [hn, List.getD_eq_getElem _ _ hlt_c]
      have hpk := congrArg Fin.val hp0
      simp only [ParksInstance.toPuzzle] at hpk
      rw [List.getD_eq_getElem _ _ hlt_c] at hpk
      exact hpk
    have hstart_lt : startIdx < N := by
      change mask.idxOf true < cands.length
      rw [← List.length_map
        (fun sq ↦ decide (x.colors.getD (sq.1 * uCols x + sq.2) 0 = k))]
      exact List.idxOf_lt_length_of_mem htrue_mem
    -- Completeness of BFS: any vertex at walk distance `d` from `s0` is visited after `d` steps,
    -- and every visited bit stays `true` on further steps.
    have hmono : ∀ (t : ℕ) (idx : ℕ) (hidx : idx < N),
        ((List.replicate t true).foldl (bfsExpandStep ((x, k), cands)) init).getD idx false = true →
        ((List.replicate (t + 1) true).foldl (bfsExpandStep ((x, k), cands)) init).getD idx false =
          true := by
      intro t idx hidx hget
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [bfsExpandStep,
        List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_zipIdx]; exact hidx),
        List.getElem_map]
      simp only [List.getElem_zipIdx, zero_add, Bool.or_eq_true]
      exact Or.inl hget
    have hmono_le : ∀ (t₁ t₂ : ℕ), t₁ ≤ t₂ → ∀ (idx : ℕ) (hidx : idx < N),
        ((List.replicate t₁ true).foldl (bfsExpandStep ((x, k), cands)) init).getD idx false =
          true →
        ((List.replicate t₂ true).foldl (bfsExpandStep ((x, k), cands)) init).getD idx false =
          true := by
      intro t₁ t₂ hle idx hidx hget
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => simpa using hget
      | succ d ih => exact hmono (t₁ + d) idx hidx ih
    have hstart_len : startIdx < mask.length := by
      change startIdx < (cands.map _).length; rw [List.length_map]; exact hstart_lt
    have hstart_true : mask[startIdx]'hstart_len = true :=
      List.getElem_idxOf hstart_len
    simp only [mask, List.getElem_map, decide_eq_true_eq] at hstart_true
    have hbd0 := mem_boardCandidates_iff.mp (List.getElem_mem hstart_lt)
    let s0 : Square π.rows π.cols :=
      (⟨(cands[startIdx]'hstart_lt).1, show _ < x.rows from hm ▸ hbd0.1⟩,
       ⟨(cands[startIdx]'hstart_lt).2, show _ < x.cols from hn ▸ hbd0.2⟩)
    have hs0_park : π.parkOf s0 = kfin := by
      apply Fin.ext
      simp only [π, ParksInstance.toPuzzle, s0, ← hn, kfin]
      have hlt_c : (cands[startIdx]'hstart_lt).1 * uCols x + (cands[startIdx]'hstart_lt).2 <
          x.colors.length := by
        rw [hx.2.2.1, hn, hget_pair startIdx hstart_lt]
        dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod]
        exact hN_pos ▸ hstart_lt
      rw [List.getD_eq_getElem _ _ hlt_c] at hstart_true ⊢
      exact hstart_true
    have hwalk : ∀ {a b : {p : Square π.rows π.cols // π.parkOf p = kfin}}
        (w : ((gridGraph π.rows π.cols).induce {p | π.parkOf p = kfin}).Walk a b)
        (t : ℕ),
        ((List.replicate t true).foldl (bfsExpandStep ((x, k), cands)) init).getD
          (a.1.1.val * x.cols + a.1.2.val) false = true →
        ((List.replicate (t + w.length) true).foldl (bfsExpandStep ((x, k), cands)) init).getD
          (b.1.1.val * x.cols + b.1.2.val) false = true := by
      intro a b w
      induction w with
      | nil => intro t ht; rw [SimpleGraph.Walk.length_nil, add_zero]; exact ht
      | @cons u v w' hadj rest ih =>
        intro t ht
        have hstep : ((List.replicate (t + 1) true).foldl (bfsExpandStep ((x, k), cands))
            init).getD (v.1.1.val * x.cols + v.1.2.val) false = true := by
          have hv_lt : v.1.1.val * x.cols + v.1.2.val < N := by
            change v.1.1.val * x.cols + v.1.2.val < cands.length
            rw [hN_pos]
            calc v.1.1.val * x.cols + v.1.2.val < v.1.1.val * x.cols + x.cols :=
                  Nat.add_lt_add_left v.1.2.isLt _
              _ = (v.1.1.val + 1) * x.cols := by rw [Nat.succ_mul]
              _ ≤ x.rows * x.cols := Nat.mul_le_mul_right _ v.1.1.isLt
          have hu_lt : u.1.1.val * x.cols + u.1.2.val < N := by
            change u.1.1.val * x.cols + u.1.2.val < cands.length
            rw [hN_pos]
            calc u.1.1.val * x.cols + u.1.2.val < u.1.1.val * x.cols + x.cols :=
                  Nat.add_lt_add_left u.1.2.isLt _
              _ = (u.1.1.val + 1) * x.cols := by rw [Nat.succ_mul]
              _ ≤ x.rows * x.cols := Nat.mul_le_mul_right _ u.1.1.isLt
          rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [bfsExpandStep,
            List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_zipIdx]; exact hv_lt),
            List.getElem_map]
          simp only [List.getElem_zipIdx, zero_add, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, List.any_eq_true]
          right
          have hv_pair : cands[v.1.1.val * x.cols + v.1.2.val]'hv_lt = (v.1.1.val, v.1.2.val) := by
            rw [hget_pair _ hv_lt, Nat.mul_comm v.1.1.val x.cols,
              Nat.mul_add_div hx.2.1, Nat.div_eq_of_lt (show v.1.2.val < x.cols from v.1.2.isLt),
              add_zero, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (show v.1.2.val < x.cols from v.1.2.isLt)]
          have hu_pair : cands[u.1.1.val * x.cols + u.1.2.val]'hu_lt = (u.1.1.val, u.1.2.val) := by
            rw [hget_pair _ hu_lt, Nat.mul_comm u.1.1.val x.cols,
              Nat.mul_add_div hx.2.1, Nat.div_eq_of_lt (show u.1.2.val < x.cols from u.1.2.isLt),
              add_zero, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (show u.1.2.val < x.cols from u.1.2.isLt)]
          refine ⟨?_, ?_⟩
          · rw [hv_pair, hn]
            have hlt_c : v.1.1.val * x.cols + v.1.2.val < x.colors.length := by
              rw [hx.2.2.1]; exact hN_pos ▸ hv_lt
            have hpk := congrArg Fin.val v.2
            simp only [π, ParksInstance.toPuzzle] at hpk
            rw [List.getD_eq_getElem _ _ hlt_c] at hpk ⊢
            exact hpk
          · refine ⟨((u.1.1.val, u.1.2.val), u.1.1.val * x.cols + u.1.2.val), ?_, ht, ?_⟩
            · rw [List.mem_iff_getElem]
              exact ⟨u.1.1.val * x.cols + u.1.2.val, by simpa [N] using hu_lt,
                by simp [hu_pair]⟩
            · rw [hv_pair]
              rw [SimpleGraph.induce_adj, gridGraph_adj_iff, isOrthAdj_iff] at hadj
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg Fin.val h1, h2⟩
              · exact Or.inr ⟨congrArg Fin.val h1, h2⟩
        have hres := ih (t + 1) hstep
        rw [SimpleGraph.Walk.length_cons]
        rw [Nat.add_assoc, Nat.add_comm 1] at hres
        exact hres
    simp only [parkContiguousCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hstart_lt, fun sqi hsqi ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hsqi with ⟨idx, hidx_z, rfl⟩
    have hidx : idx < N := by simpa [N] using hidx_z
    simp only [List.getElem_zipIdx, zero_add, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases hcol_k : x.colors.getD ((cands[idx]'hidx).1 * uCols x + (cands[idx]'hidx).2)
        0 = k
    · right
      have hbd := mem_boardCandidates_iff.mp (List.getElem_mem hidx)
      let sq : Square π.rows π.cols :=
        (⟨(cands[idx]'hidx).1, show _ < x.rows from hm ▸ hbd.1⟩,
         ⟨(cands[idx]'hidx).2, show _ < x.cols from hn ▸ hbd.2⟩)
      have hsq_park : π.parkOf sq = kfin := by
        apply Fin.ext
        simp only [π, ParksInstance.toPuzzle, sq, ← hn, kfin]
        have hlt_c : (cands[idx]'hidx).1 * uCols x + (cands[idx]'hidx).2 < x.colors.length := by
          rw [hx.2.2.1, hn, hget_pair idx hidx]
          dsimp only
          rw [Nat.mul_comm, Nat.div_add_mod]
          exact hN_pos ▸ hidx
        rw [List.getD_eq_getElem _ _ hlt_c] at hcol_k ⊢
        exact hcol_k
      obtain ⟨w⟩ := (hconn kfin).preconnected ⟨s0, hs0_park⟩ ⟨sq, hsq_park⟩
      let p := w.toPath
      have hp_len : p.1.length ≤ N := by
        have hnodup_p := p.2.support_nodup
        have hcard_le : p.1.support.length ≤ Fintype.card
            {q : Square π.rows π.cols // π.parkOf q = kfin} := by
          rw [← List.toFinset_card_of_nodup hnodup_p]
          exact Finset.card_le_univ _
        have hcard_sub : Fintype.card
            {q : Square π.rows π.cols // π.parkOf q = kfin} ≤ N := by
          change Fintype.card _ ≤ cands.length
          rw [hN_pos]
          calc Fintype.card {q : Square π.rows π.cols // π.parkOf q = kfin}
              ≤ Fintype.card (Square π.rows π.cols) := Fintype.card_subtype_le _
            _ = x.rows * x.cols := by
              rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl
        have hsup := p.1.length_support
        omega
      have hs0_idx : s0.1.val * x.cols + s0.2.val = startIdx := by
        simp only [s0]; rw [hget_pair startIdx hstart_lt]; dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hsq_idx : sq.1.val * x.cols + sq.2.val = idx := by
        simp only [sq]; rw [hget_pair idx hidx]; dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod]
      have h0 : init.getD startIdx false = true := by
        dsimp only [init]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hstart_lt),
          List.getElem_map, List.getElem_range, decide_eq_true_eq]
      have hreached := hwalk p.1 0 (by simpa [hs0_idx] using h0)
      rw [hsq_idx, zero_add] at hreached
      exact hmono_le p.1.length N hp_len idx hidx hreached
    · exact Or.inl hcol_k

/-- Well-formedness and park contiguity are decidable in `Cslib.Complexity.P`. -/
theorem isContiguousSet_mem_P :
    {x : ParksInstance | ∃ hx : x.IsWellFormed, (x.toPuzzle 1 1 hx).IsContiguous} ∈
      P encParksInstance :=
  ⟨isContiguousCheck, computableInPolyTime_isContiguousCheck,
    fun x ↦ (isContiguousCheck_eq_true_iff x).symm⟩

/-- Contiguous `(c, r)`-tree Parks belongs to `Cslib.Complexity.NP`. -/
theorem contiguousParksLanguage_mem_NP (c r : ℕ) :
    contiguousParksLanguage c r ∈ NP encParksInstance := by
  have hsub : contiguousParksLanguage c r =
      {x | isContiguousCheck x = true ∧ x ∈ parksLanguage c r} := by
    ext x
    simp only [contiguousParksLanguage, parksLanguage, Set.mem_ofPred_eq,
      isContiguousCheck_eq_true_iff]
    constructor
    · rintro ⟨hx, hconn, hsol⟩
      exact ⟨⟨hx, ParksPuzzle.isContiguous_iff.mpr fun k ↦
        ParksPuzzle.isContiguous_iff.mp hconn k⟩, hx, hsol⟩
    · rintro ⟨⟨_, hconn⟩, hx, hsol⟩
      exact ⟨hx, ParksPuzzle.isContiguous_iff.mpr fun k ↦
        ParksPuzzle.isContiguous_iff.mp hconn k, hsol⟩
  rw [hsub]
  obtain ⟨p, V, hV, hisV⟩ := mem_NP.mp (parksLanguage_mem_NP c r)
  refine mem_NP.mpr ⟨p, fun y ↦ isContiguousCheck y.1 && V y, ?_, hisV.guard⟩
  exact ComputableInPolyTime.bool_and'
    (computableInPolyTime_isContiguousCheck.comp (ComputableInPolyTime.fst _ _)) hV

end Papers.arxiv_2411_02251
