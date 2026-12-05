module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
public import Papers.arxiv_2410_22102.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Bit-String Sorting and Polynomial-Time Raw Monomial Calculus

This module develops canonical multi-tape Turing machine sorting of encoded finite sets via
length-lexicographic bit comparison (`bitsLt`, `canonSortByEnc`, `finsetToCanonList`, `encFinset`)
together with the canonical sorted variable-index representation `RawMonom` of monomials in
`Fin n →₀ ℕ` and multi-tape Turing machine polynomial-time graded-lexicographic comparison,
multiplication, divisibility/quotient, and bounded-degree enumeration.

## Main definitions

* `Papers.arxiv_2410_22102.bitsLt`, `Papers.arxiv_2410_22102.canonSortByEnc`,
  `Papers.arxiv_2410_22102.finsetToCanonList`, `Papers.arxiv_2410_22102.encFinset`:
  length-lexicographic bit-string order and canonical polynomial-time deduplicated sorting.
* `Papers.arxiv_2410_22102.RawMonom`, `Papers.arxiv_2410_22102.encRawMonom`,
  `Papers.arxiv_2410_22102.monomToRaw`, `Papers.arxiv_2410_22102.rawToMonom`: canonical sorted
  variable-index representation of monomials in `Fin n →₀ ℕ`.
* `Papers.arxiv_2410_22102.rawMonomLt`, `Papers.arxiv_2410_22102.rawMonomMul`,
  `Papers.arxiv_2410_22102.rawMonomDiv`, `Papers.arxiv_2410_22102.nextMonomLevel`,
  `Papers.arxiv_2410_22102.enumMonomsDeg`, `Papers.arxiv_2410_22102.enumMonomsPosUpTo`,
  `Papers.arxiv_2410_22102.enumMonomsUpTo`: executable `degLex` comparison, multiplication,
  divisibility/quotient, and degree-bounded enumeration of monomials.

## Main results

* `Papers.arxiv_2410_22102.polytime_canonSortByEnc`: canonical sorting under any injective binary
  encoding is computable in polynomial time.
* `Papers.arxiv_2410_22102.rawMonomLt_iff_degLex_lt`: `rawMonomLt` decides strict
  `MonomialOrder.degLex` inequality on well-formed monomials.
* `Papers.arxiv_2410_22102.polytime_rawMonomLt`, `Papers.arxiv_2410_22102.polytime_rawMonomMul`,
  `Papers.arxiv_2410_22102.polytime_rawMonomDiv`,
  `Papers.arxiv_2410_22102.polytime_nextMonomLevel`,
  `Papers.arxiv_2410_22102.polytime_enumMonomsPosUpTo`,
  `Papers.arxiv_2410_22102.polytime_enumMonomsUpTo`: multi-tape Turing machine polynomial-time
  certificates for raw monomial operations.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.MonomialOrder
open scoped _root_.MonomialOrder

/-! ### Lexicographic order on raw bit strings (for canonical Finset sorting) -/

section BitOrder

/-- One step of lexicographic comparison on zipped Boolean pairs. -/
@[expose]
def bitsCmpStep (acc : Option Bool) (p : Bool × Bool) : Option Bool :=
  match acc with
  | some b => some b
  | none =>
      if !p.1 && p.2 then some true
      else if p.1 && !p.2 then some false
      else none

/-- Strict length-then-lexicographic order on `List Bool`, implemented via a constant-state left
fold over `List.zip`. -/
@[expose]
def bitsLt (a b : List Bool) : Bool :=
  decide (a.length < b.length) ||
    (decide (a.length = b.length) && ((a.zip b).foldl bitsCmpStep none == some true))

private theorem foldl_bitsCmpStep_some (b : Bool) (l : List (Bool × Bool)) :
    l.foldl bitsCmpStep (some b) = some b := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_bitsCmpStep_irrefl : ∀ a : List Bool,
    (a.zip a).foldl bitsCmpStep none = none
  | [] => rfl
  | x :: xs => by
    cases x <;> simpa [bitsCmpStep] using foldl_bitsCmpStep_irrefl xs

private theorem foldl_bitsCmpStep_trichotomy : ∀ {a b : List Bool}, a.length = b.length →
    ((a.zip b).foldl bitsCmpStep none = none ∧ a = b) ∨
    ((a.zip b).foldl bitsCmpStep none = some true ∧
      (b.zip a).foldl bitsCmpStep none = some false) ∨
    ((a.zip b).foldl bitsCmpStep none = some false ∧
      (b.zip a).foldl bitsCmpStep none = some true)
  | [], [], _ => Or.inl ⟨rfl, rfl⟩
  | x :: xs, y :: ys, hlen => by
    have htl : xs.length = ys.length := Nat.succ.inj hlen
    cases x <;> cases y
    · rcases foldl_bitsCmpStep_trichotomy htl with ⟨h0, rfl⟩ | h1 | h2
      · exact Or.inl ⟨h0, rfl⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl ⟨by simp [bitsCmpStep, foldl_bitsCmpStep_some],
        by simp [bitsCmpStep, foldl_bitsCmpStep_some]⟩)
    · exact Or.inr (Or.inr ⟨by simp [bitsCmpStep, foldl_bitsCmpStep_some],
        by simp [bitsCmpStep, foldl_bitsCmpStep_some]⟩)
    · rcases foldl_bitsCmpStep_trichotomy htl with ⟨h0, rfl⟩ | h1 | h2
      · exact Or.inl ⟨h0, rfl⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)

private theorem foldl_bitsCmpStep_trans : ∀ {a b c : List Bool},
    a.length = b.length → b.length = c.length →
    (a.zip b).foldl bitsCmpStep none = some true →
    (b.zip c).foldl bitsCmpStep none = some true →
    (a.zip c).foldl bitsCmpStep none = some true
  | [], [], [], _, _, h1, _ => by simp at h1
  | x :: xs, y :: ys, z :: zs, h12, h23, hab, hbc => by
    cases x <;> cases y <;> cases z <;>
      simp only [List.zip_cons_cons, List.foldl_cons, bitsCmpStep, Bool.not_false, Bool.not_true,
        Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        foldl_bitsCmpStep_some] at hab hbc ⊢
    all_goals first
      | simp at hab
      | simp at hbc
      | exact foldl_bitsCmpStep_trans (Nat.succ.inj h12) (Nat.succ.inj h23) hab hbc

/-- `bitsLt` is irreflexive. -/
theorem bitsLt_irrefl (a : List Bool) : bitsLt a a = false := by
  simp [bitsLt, foldl_bitsCmpStep_irrefl]

/-- `bitsLt` is transitive. -/
theorem bitsLt_trans {a b c : List Bool} (hab : bitsLt a b = true) (hbc : bitsLt b c = true) :
    bitsLt a c = true := by
  simp only [bitsLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, foldl_bitsCmpStep_trans h1 h2 h1' h2'⟩

/-- `bitsLt` is trichotomous on all `List Bool`. -/
theorem bitsLt_trichotomy (a b : List Bool) :
    bitsLt a b = true ∨ a = b ∨ bitsLt b a = true := by
  rcases lt_trichotomy a.length b.length with hlt | heq | hgt
  · exact Or.inl (by simp [bitsLt, hlt])
  · rcases foldl_bitsCmpStep_trichotomy heq with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by simp [bitsLt, heq, h1])
    · exact Or.inr (Or.inr (by simp [bitsLt, heq.symm, h2]))
  · exact Or.inr (Or.inr (by simp [bitsLt, hgt]))

/-- `bitsLt` is asymmetric. -/
theorem bitsLt_asymm {a b : List Bool} (hab : bitsLt a b = true) : bitsLt b a = false := by
  cases hba : bitsLt b a
  · rfl
  · have := bitsLt_trans hab hba
    rw [bitsLt_irrefl] at this
    cases this

/-- Polynomial-time computability of `bitsLt`. -/
theorem polytime_bitsLt :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ bitsLt p.1 p.2)
      (encPair encBits encBits) encBool := by
  have htoList1 : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.1)
      (encPair encBits encBits) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.fst encBits encBits)
  have htoList2 : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.2)
      (encPair encBits encBits) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd encBits encBits)
  have hzip : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.1.zip p.2)
      (encPair encBits encBits) (encList (encPair encBool encBool)) :=
    (ComputableInPolyTime.zip encBool encBool).comp (htoList1.prod htoList2)
  have hstep : ComputableInPolyTime
      (fun q : Option Bool × (Bool × Bool) ↦ bitsCmpStep q.1 q.2)
      (encPair (encOption encBool) (encPair encBool encBool)) (encOption encBool) :=
    ComputableInPolyTime.of_finite _
  have hfold : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦ (p.1.zip p.2).foldl bitsCmpStep none)
      (encPair encBits encBits) (encOption encBool) :=
    ComputableInPolyTime.foldl' hzip (ComputableInPolyTime.const none) hstep
      (.const 2) (fun _ _ _ ↦ by
        rcases ((_ : List (Bool × Bool)).foldl bitsCmpStep none) with _ | b <;> simp)
  have hlen1 : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.1.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)
  have hlen2 : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.2.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)
  have hcmp : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦ (p.1.zip p.2).foldl bitsCmpStep none == some true)
      (encPair encBits encBits) encBool :=
    hfold.beq (ComputableInPolyTime.const (some true))
  dsimp only [bitsLt]
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_lt' hlen1 hlen2)
    (ComputableInPolyTime.bool_and.comp ((hlen1.decide_eq' hlen2).prod hcmp))

/-- Deduplicated strictly-increasing insertion of `x` with respect to an encoding `enc` and
`bitsLt`. -/
@[expose]
def insertByEnc {α : Type} (enc : α ↪ List Bool) (l : List α) (x : α) : List α :=
  let ex := enc x
  if l.any (fun y ↦ enc y == ex) then l
  else l.filter (fun y ↦ bitsLt (enc y) ex) ++ x :: l.filter (fun y ↦ bitsLt ex (enc y))

/-- Canonical deduplicated `bitsLt`-sorted list formed from `l` under encoding `enc`. -/
@[expose]
def canonSortByEnc {α : Type} (enc : α ↪ List Bool) (l : List α) : List α :=
  l.foldl (insertByEnc enc) []

private theorem mem_insertByEnc {α : Type} (enc : α ↪ List Bool) {l : List α} {x z : α} :
    z ∈ insertByEnc enc l x ↔ z = x ∨ z ∈ l := by
  dsimp only [insertByEnc]
  by_cases hany : l.any (fun y ↦ enc y == enc x) = true
  · rw [ite_eq_left hany]
    simp only [List.any_eq_true, beq_iff_eq] at hany
    obtain ⟨y, hyl, hyx⟩ := hany
    obtain rfl : y = x := enc.injective hyx
    exact ⟨Or.inr, fun h ↦ h.elim (fun hz ↦ hz ▸ hyl) id⟩
  · rw [ite_eq_right hany]
    simp only [List.mem_append, List.mem_cons, List.mem_filter]
    constructor
    · rintro (⟨hzl, _⟩ | rfl | ⟨hzl, _⟩)
      · exact Or.inr hzl
      · exact Or.inl rfl
      · exact Or.inr hzl
    · rintro (rfl | hzl)
      · exact Or.inr (Or.inl rfl)
      · rcases bitsLt_trichotomy (enc z) (enc x) with hlt | heq | hgt
        · exact Or.inl ⟨hzl, hlt⟩
        · exact Or.inr (Or.inl (enc.injective heq))
        · exact Or.inr (Or.inr ⟨hzl, hgt⟩)

private theorem pairwise_insertByEnc {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hl : l.Pairwise fun a b ↦ bitsLt (enc a) (enc b) = true) :
    (insertByEnc enc l x).Pairwise fun a b ↦ bitsLt (enc a) (enc b) = true := by
  dsimp only [insertByEnc]
  split_ifs
  · exact hl
  · rw [List.pairwise_append]
    refine ⟨hl.filter _, List.pairwise_cons.2 ⟨fun b hb ↦ (List.mem_filter.1 hb).2, hl.filter _⟩,
      fun a ha b hb ↦ ?_⟩
    have ha' : bitsLt (enc a) (enc x) = true := (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ha'
    · exact bitsLt_trans ha' (List.mem_filter.1 hb').2

/-- `canonSortByEnc enc l` is strictly sorted by `bitsLt (enc ·) (enc ·)` and has the exact same
elements as `l`. -/
theorem canonSortByEnc_spec {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (canonSortByEnc enc l).Pairwise (fun a b ↦ bitsLt (enc a) (enc b) = true) ∧
      ∀ z, z ∈ canonSortByEnc enc l ↔ z ∈ l := by
  have haux : ∀ (acc rest : List α),
      acc.Pairwise (fun a b ↦ bitsLt (enc a) (enc b) = true) →
      (rest.foldl (insertByEnc enc) acc).Pairwise (fun a b ↦ bitsLt (enc a) (enc b) = true) ∧
        ∀ z, z ∈ rest.foldl (insertByEnc enc) acc ↔ z ∈ acc ∨ z ∈ rest := by
    intro acc rest hacc
    induction rest generalizing acc with
    | nil => simp [hacc]
    | cons x xs ih =>
      obtain ⟨hpw, hmem⟩ := ih (insertByEnc enc acc x) (pairwise_insertByEnc enc hacc)
      refine ⟨hpw, fun z ↦ ?_⟩
      simp only [List.foldl_cons]
      rw [hmem, mem_insertByEnc enc]
      simp [or_left_comm, or_assoc]
  obtain ⟨hpw, hmem⟩ := haux [] l .nil
  dsimp only [canonSortByEnc]
  exact ⟨hpw, fun z ↦ by simpa using hmem z⟩

/-- Two strictly `bitsLt`-sorted lists with the same elements are equal. -/
theorem eq_of_pairwise_bitsLt {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise fun a b ↦ bitsLt (enc a) (enc b) = true)
    (h₂ : l₂.Pairwise fun a b ↦ bitsLt (enc a) (enc b) = true)
    (hmem : ∀ z, z ∈ l₁ ↔ z ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).2 List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).1 List.mem_cons_self) (by simp)
    | cons b bs =>
      obtain ⟨ha_lt, has⟩ := List.pairwise_cons.1 h₁
      obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.1 h₂
      have hab : a = b := by
        have hab_mem : a ∈ b :: bs := (hmem a).1 List.mem_cons_self
        have hba_mem : b ∈ a :: as := (hmem b).2 List.mem_cons_self
        rcases List.mem_cons.1 hab_mem with rfl | habs
        · rfl
        · rcases List.mem_cons.1 hba_mem with h | hbas
          · exact h.symm
          · have := bitsLt_trans (ha_lt b hbas) (hb_lt a habs)
            rw [bitsLt_irrefl] at this
            cases this
      subst hab
      congr 1
      refine ih has hbs fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases List.mem_cons.1 ((hmem z).1 (List.mem_cons_of_mem a hz)) with rfl | hzb
        · have := ha_lt z hz; rw [bitsLt_irrefl] at this; cases this
        · exact hzb
      · rcases List.mem_cons.1 ((hmem z).2 (List.mem_cons_of_mem a hz)) with rfl | hza
        · have := hb_lt z hz; rw [bitsLt_irrefl] at this; cases this
        · exact hza

/-- Encoded bit-length partition inequality for disjoint Boolean filters on a list. -/
theorem length_encList_filter_partition {α : Type} (enc : α ↪ List Bool)
    (p q : α → Bool) (hdisj : ∀ y, !(p y && q y) = true) (l : List α) :
    (encList enc (l.filter p)).length + (encList enc (l.filter q)).length ≤
      (encList enc l).length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hd := hdisj y
    cases hpy : p y <;> cases hqy : q y
    · simp only [List.filter_cons, hpy, hqy, Bool.false_eq_true, ↓reduceIte, encList_cons,
        List.length_append]
      omega
    · simp only [List.filter_cons, hpy, hqy, Bool.false_eq_true, ↓reduceIte, encList_cons,
        List.length_append]
      omega
    · simp only [List.filter_cons, hpy, hqy, Bool.false_eq_true, ↓reduceIte, encList_cons,
        List.length_append]
      omega
    · simp [hpy, hqy] at hd

/-- Polynomial-time computability of `canonSortByEnc enc` for every encoding `enc : α ↪ List Bool`.
-/
theorem polytime_canonSortByEnc {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (canonSortByEnc enc) (encList enc) (encList enc) := by
  have henc : ComputableInPolyTime enc enc encBits :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (fun p : List α × α ↦ insertByEnc enc p.1 p.2)
      (encPair (encList enc) enc) (encList enc) := by
    have hany : ComputableInPolyTime
        (fun p : List α × α ↦ p.1.any fun y ↦ enc y == enc p.2)
        (encPair (encList enc) enc) encBool :=
      ComputableInPolyTime.anyWith
        ((henc.comp (ComputableInPolyTime.snd _ _)).beq
          (henc.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    have hflt1 : ComputableInPolyTime
        (fun p : List α × α ↦ p.1.filter fun y ↦ bitsLt (enc y) (enc p.2))
        (encPair (encList enc) enc) (encList enc) :=
      ComputableInPolyTime.filterWith
        (polytime_bitsLt.comp ((henc.comp (ComputableInPolyTime.snd _ _)).prod
          (henc.comp (ComputableInPolyTime.fst _ _))))
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    have hflt2 : ComputableInPolyTime
        (fun p : List α × α ↦ p.1.filter fun y ↦ bitsLt (enc p.2) (enc y))
        (encPair (encList enc) enc) (encList enc) :=
      ComputableInPolyTime.filterWith
        (polytime_bitsLt.comp ((henc.comp (ComputableInPolyTime.fst _ _)).prod
          (henc.comp (ComputableInPolyTime.snd _ _))))
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    dsimp only [insertByEnc]
    exact hany.ite (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.listAppend enc).comp
        (hflt1.prod ((ComputableInPolyTime.cons enc).comp
          ((ComputableInPolyTime.snd _ _).prod hflt2))))
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := fun (_ : Bool) ↦ insertByEnc enc)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])
    (hstep.comp ((ComputableInPolyTime.fst (encPair encBool (encList enc)) enc).snd'.prod
      (ComputableInPolyTime.snd _ _)))
    (growth := fun l ↦ 2 * (encList enc l).length + 1)
    (by
      have hlen := (ComputableInPolyTime.id' (encIn := encList enc)).polyBounded_length
      exact ((PolyBounded.const 2).mul hlen).add (.const 1))
    (fun l st x hxl ↦ ?_)
  have hxlen : (enc x).length ≤ (encList enc l).length :=
    SizedListEncoding.length_elem_le l x hxl
  dsimp only [insertByEnc]
  split_ifs
  · omega
  · have hpart := length_encList_filter_partition enc
      (fun y ↦ bitsLt (enc y) (enc x)) (fun y ↦ bitsLt (enc x) (enc y))
      (fun y ↦ by
        cases h1 : bitsLt (enc y) (enc x)
        · simp
        · simp [bitsLt_asymm h1]) st
    simp only [encList_append, List.length_append, encList_cons, length_frame]
    omega

/-- Canonical list representation of a `Finset α` sorted strictly by `bitsLt (enc ·) (enc ·)`. -/
@[expose]
noncomputable def finsetToCanonList {α : Type} (enc : α ↪ List Bool) (s : Finset α) : List α :=
  canonSortByEnc enc s.toList

/-- `finsetToCanonList enc s` is strictly sorted by `bitsLt` and contains exactly the elements of
`s`. -/
theorem finsetToCanonList_spec {α : Type} (enc : α ↪ List Bool) (s : Finset α) :
    (finsetToCanonList enc s).Pairwise (fun a b ↦ bitsLt (enc a) (enc b) = true) ∧
      ∀ z, z ∈ finsetToCanonList enc s ↔ z ∈ s := by
  obtain ⟨hpw, hmem⟩ := canonSortByEnc_spec enc s.toList
  exact ⟨hpw, fun z ↦ (hmem z).trans Finset.mem_toList⟩

/-- For any list `l : List α`, `canonSortByEnc enc l` equals `finsetToCanonList enc l.toFinset`. -/
theorem canonSortByEnc_eq_finsetToCanonList {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (l : List α) :
    canonSortByEnc enc l = finsetToCanonList enc l.toFinset :=
  eq_of_pairwise_bitsLt enc (canonSortByEnc_spec enc l).1 (finsetToCanonList_spec enc l.toFinset).1
    fun z ↦ (canonSortByEnc_spec enc l).2 z |>.trans <|
      List.mem_toFinset.symm.trans ((finsetToCanonList_spec enc l.toFinset).2 z).symm

/-- `finsetToCanonList enc` is injective. -/
theorem finsetToCanonList_injective {α : Type} (enc : α ↪ List Bool) :
    Function.Injective (finsetToCanonList enc) := by
  intro s₁ s₂ h
  ext z
  rw [← (finsetToCanonList_spec enc s₁).2 z, h, (finsetToCanonList_spec enc s₂).2 z]

/-- Canonical binary encoding `Finset α ↪ List Bool` derived from any element encoding `enc`. -/
@[expose]
noncomputable def encFinset {α : Type} (enc : α ↪ List Bool) : Finset α ↪ List Bool where
  toFun s := encList enc (finsetToCanonList enc s)
  inj' _ _ h := finsetToCanonList_injective enc ((encList enc).injective h)

/-- Length of `finsetToCanonList enc s` equals `s.card`. -/
theorem length_finsetToCanonList {α : Type} (enc : α ↪ List Bool) (s : Finset α) :
    (finsetToCanonList enc s).length = s.card := by
  classical
  obtain ⟨hpw, hmem⟩ := finsetToCanonList_spec enc s
  have hnd : (finsetToCanonList enc s).Nodup :=
    hpw.imp fun h heq ↦ by rw [heq, bitsLt_irrefl] at h; cases h
  have hfs : (finsetToCanonList enc s).toFinset = s := by
    ext z
    rw [List.mem_toFinset, hmem]
  calc (finsetToCanonList enc s).length
      = (finsetToCanonList enc s).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = s.card := by rw [hfs]

end BitOrder

/-! ### Raw monomials (`RawMonom := List ℕ`) and `degLex` calculus -/

section RawMonomials

/-- Sparse monomial represented as a non-decreasing list of variable indices `[i₁, …, i_k]` with
`0 ≤ i₁ ≤ … ≤ i_k < n`, representing `X i₁ * ⋯ * X i_k`. -/
abbrev RawMonom : Type := List ℕ

/-- Binary encoding of `RawMonom` as a framed list of unary variable indices. -/
abbrev encRawMonom : RawMonom ↪ List Bool := encList encUnary

/-- Well-formedness of a raw monomial on `n` variables: sorted in non-decreasing order with every
variable index `< n`. -/
@[expose]
def RawMonom.WF (n : ℕ) (m : RawMonom) : Prop :=
  m.Pairwise (· ≤ ·) ∧ ∀ i ∈ m, i < n

/-- The empty raw monomial `[]` is well-formed on any `n` variables. -/
theorem RawMonom.wf_nil (n : ℕ) : RawMonom.WF n [] :=
  ⟨.nil, by simp⟩

/-- Convert a monomial exponent `α : Fin n →₀ ℕ` into its canonical sorted variable list. -/
@[expose]
def monomToRaw {n : ℕ} (α : Fin n →₀ ℕ) : RawMonom :=
  (List.finRange n).flatMap fun i ↦ List.replicate (α i) i.val

/-- Interpret a `RawMonom` as an exponent vector in `Fin n →₀ ℕ`. -/
@[expose]
noncomputable def rawToMonom (n : ℕ) (m : RawMonom) : Fin n →₀ ℕ :=
  (m.map fun i ↦ if h : i < n then Finsupp.single (⟨i, h⟩ : Fin n) 1 else 0).sum

/-- `rawToMonom` maps `[]` to the zero exponent `0`. -/
theorem rawToMonom_nil (n : ℕ) : rawToMonom n [] = 0 := rfl

/-- `rawToMonom` turns list concatenation into addition of exponent vectors. -/
theorem rawToMonom_append {n : ℕ} (l₁ l₂ : RawMonom) :
    rawToMonom n (l₁ ++ l₂) = rawToMonom n l₁ + rawToMonom n l₂ := by
  simp [rawToMonom]

/-- `rawToMonom` on `a :: as` with `a < n` adds `Finsupp.single ⟨a, ha⟩ 1`. -/
theorem rawToMonom_cons_of_lt {n a : ℕ} (ha : a < n) (as : RawMonom) :
    rawToMonom n (a :: as) = Finsupp.single ⟨a, ha⟩ 1 + rawToMonom n as := by
  simp [rawToMonom, dite_eq_left ha]

/-- `rawToMonom` on a single variable `[a]` (`a < n`) equals `Finsupp.single ⟨a, ha⟩ 1`. -/
theorem rawToMonom_singleton {n a : ℕ} (ha : a < n) :
    rawToMonom n [a] = Finsupp.single ⟨a, ha⟩ 1 := by
  simp [rawToMonom, dite_eq_left ha]

/-- `rawToMonom` on a two-variable list `[a, b]` (`a < n`, `b < n`). -/
theorem rawToMonom_pair {n a b : ℕ} (ha : a < n) (hb : b < n) :
    rawToMonom n [a, b] = Finsupp.single ⟨a, ha⟩ 1 + Finsupp.single ⟨b, hb⟩ 1 := by
  simp [rawToMonom, dite_eq_left ha, dite_eq_left hb]

/-- Coordinate evaluation of `rawToMonom n m`: exponent of variable `i` is `m.count i.val`. -/
@[simp]
theorem rawToMonom_apply (n : ℕ) (m : RawMonom) (i : Fin n) :
    rawToMonom n m i = m.count i.val := by
  induction m with
  | nil => simp [rawToMonom]
  | cons a as ih =>
    simp only [rawToMonom, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [ih, List.count_cons]
    simp only [beq_iff_eq]
    by_cases ha : a < n
    · rw [dite_eq_left ha, Finsupp.single_apply]
      by_cases hai : (⟨a, ha⟩ : Fin n) = i
      · have hval : a = i.val := congrArg Fin.val hai
        simp [hval, Nat.add_comm]
      · have hval : a ≠ i.val := fun h ↦ hai (Fin.ext h)
        simp [hai, hval]
    · have hval : a ≠ i.val := fun h ↦ ha (h ▸ i.2)
      simp [ha, hval]

private theorem count_monomToRaw {n : ℕ} (α : Fin n →₀ ℕ) (k : ℕ) :
    (monomToRaw α).count k = if h : k < n then α ⟨k, h⟩ else 0 := by
  have haux : ∀ (l : List (Fin n)) (_ : l.Nodup),
      (l.flatMap fun i ↦ List.replicate (α i) i.val).count k =
        if h : k < n then (if (⟨k, h⟩ : Fin n) ∈ l then α ⟨k, h⟩ else 0) else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons j js ih =>
      obtain ⟨hj_not, hjs⟩ := List.nodup_cons.1 hl
      rw [List.flatMap_cons, List.count_append, ih hjs, List.count_replicate]
      simp only [beq_iff_eq]
      by_cases hk : k < n
      · rw [dite_eq_left hk, dite_eq_left hk]
        by_cases hjk : j.val = k
        · have hfeq : (⟨k, hk⟩ : Fin n) = j := Fin.ext hjk.symm
          simp [hjk, hfeq, hj_not]
        · have hfne : (⟨k, hk⟩ : Fin n) ≠ j := fun h ↦ hjk (congrArg Fin.val h.symm)
          simp [hjk, hfne]
      · have hjk : j.val ≠ k := fun h ↦ hk (h ▸ j.2)
        simp [hk, hjk]
  simpa [monomToRaw] using haux (List.finRange n) (List.nodup_finRange n)

/-- `monomToRaw α` is well-formed on `n` variables. -/
theorem monomToRaw_wf {n : ℕ} (α : Fin n →₀ ℕ) : RawMonom.WF n (monomToRaw α) := by
  refine ⟨?_, ?_⟩
  · have haux : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
        (l.flatMap fun i ↦ List.replicate (α i) i.val).Pairwise (· ≤ ·) := by
      intro l hl
      induction l with
      | nil => simp
      | cons j js ih =>
        obtain ⟨hj_lt, hjs⟩ := List.pairwise_cons.1 hl
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), ih hjs, fun a ha b hb ↦ ?_⟩
        rw [List.eq_of_mem_replicate ha]
        obtain ⟨j', hj's, hbj'⟩ := List.mem_flatMap.1 hb
        rw [List.eq_of_mem_replicate hbj']
        exact (Fin.lt_def.1 (hj_lt j' hj's)).le
    exact haux (List.finRange n) (List.pairwise_lt_finRange n)
  · intro k hk
    obtain ⟨j, _, hkj⟩ := List.mem_flatMap.1 hk
    rw [List.eq_of_mem_replicate hkj]
    exact j.2

/-- Left inverse: `rawToMonom n (monomToRaw α) = α`. -/
@[simp]
theorem rawToMonom_monomToRaw {n : ℕ} (α : Fin n →₀ ℕ) :
    rawToMonom n (monomToRaw α) = α := by
  ext i
  rw [rawToMonom_apply, count_monomToRaw, dite_eq_left i.2]

private theorem eq_of_sorted_count_eq : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
    (∀ k, l₁.count k = l₂.count k) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, hc => by
    have := hc a
    simp at this
  | [], b :: _, _, _, hc => by
    have := hc b
    simp at this
  | a :: as, b :: bs, h₁, h₂, hc => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.1 h₁
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.1 h₂
    have hab : a = b := by
      have hba : b ≤ a := by
        have hpos : 0 < (b :: bs).count a := by rw [← hc a]; simp
        rcases List.mem_cons.1 (List.count_pos_iff.1 hpos) with rfl | hmem
        · exact le_rfl
        · exact hb a hmem
      have hab' : a ≤ b := by
        have hpos : 0 < (a :: as).count b := by rw [hc b]; simp
        rcases List.mem_cons.1 (List.count_pos_iff.1 hpos) with rfl | hmem
        · exact le_rfl
        · exact ha b hmem
      exact le_antisymm hab' hba
    subst hab
    congr 1
    refine eq_of_sorted_count_eq has hbs fun k ↦ ?_
    have hk := hc k
    simp only [List.count_cons] at hk
    omega

/-- Right inverse on well-formed monomials: `monomToRaw (rawToMonom n m) = m`. -/
theorem monomToRaw_rawToMonom {n : ℕ} {m : RawMonom} (hm : RawMonom.WF n m) :
    monomToRaw (rawToMonom n m) = m := by
  refine eq_of_sorted_count_eq (monomToRaw_wf _).1 hm.1 fun k ↦ ?_
  rw [count_monomToRaw]
  by_cases hk : k < n
  · simp [hk]
  · rw [dite_eq_right hk, eq_comm, List.count_eq_zero]
    exact fun hkm ↦ hk (hm.2 k hkm)

/-- Length of `monomToRaw α` equals `α.degree`. -/
@[simp]
theorem length_monomToRaw {n : ℕ} (α : Fin n →₀ ℕ) :
    (monomToRaw α).length = α.degree := by
  rw [finsupp_degree_eq_sum, Finsupp.sum]
  simp only [monomToRaw, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.1 hi

/-- For any well-formed `m`, `(rawToMonom n m).degree = m.length`. -/
theorem degree_rawToMonom {n : ℕ} {m : RawMonom} (hm : RawMonom.WF n m) :
    (rawToMonom n m).degree = m.length := by
  rw [← length_monomToRaw, monomToRaw_rawToMonom hm]

/-- One step of reverse-lexicographic comparison on zipped natural-number pairs. -/
@[expose]
def monomCmpStep (acc : Option Bool) (p : ℕ × ℕ) : Option Bool :=
  match acc with
  | some b => some b
  | none =>
      if p.2 < p.1 then some true
      else if p.1 < p.2 then some false
      else none

/-- Strict `degLex` comparison on `RawMonom`: compares total degree (`length`) first, then breaks
ties by reverse lexicographic order on variable indices (so `[1] < [0]`, i.e., `X 1 ≺ X 0`). -/
@[expose]
def rawMonomLt (m₁ m₂ : RawMonom) : Bool :=
  decide (m₁.length < m₂.length) ||
    (decide (m₁.length = m₂.length) && ((m₁.zip m₂).foldl monomCmpStep none == some true))

private theorem foldl_monomCmpStep_some (b : Bool) (l : List (ℕ × ℕ)) :
    l.foldl monomCmpStep (some b) = some b := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_monomCmpStep_irrefl : ∀ m : RawMonom,
    (m.zip m).foldl monomCmpStep none = none
  | [] => rfl
  | x :: xs => by simpa [monomCmpStep] using foldl_monomCmpStep_irrefl xs

private theorem foldl_monomCmpStep_trichotomy : ∀ {a b : RawMonom}, a.length = b.length →
    ((a.zip b).foldl monomCmpStep none = none ∧ a = b) ∨
    ((a.zip b).foldl monomCmpStep none = some true ∧
      (b.zip a).foldl monomCmpStep none = some false) ∨
    ((a.zip b).foldl monomCmpStep none = some false ∧
      (b.zip a).foldl monomCmpStep none = some true)
  | [], [], _ => Or.inl ⟨rfl, rfl⟩
  | x :: xs, y :: ys, hlen => by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hnyx : ¬ y < x := not_lt_of_gt hxy
      exact Or.inr (Or.inr ⟨by simp [monomCmpStep, hxy, hnyx, foldl_monomCmpStep_some],
        by simp [monomCmpStep, hxy, foldl_monomCmpStep_some]⟩)
    · rcases foldl_monomCmpStep_trichotomy (Nat.succ.inj hlen) with ⟨h0, rfl⟩ | h1 | h2
      · exact Or.inl ⟨by simpa [monomCmpStep] using h0, rfl⟩
      · exact Or.inr (Or.inl ⟨by simpa [monomCmpStep] using h1.1,
          by simpa [monomCmpStep] using h1.2⟩)
      · exact Or.inr (Or.inr ⟨by simpa [monomCmpStep] using h2.1,
          by simpa [monomCmpStep] using h2.2⟩)
    · have hnxy : ¬ x < y := not_lt_of_gt hyx
      exact Or.inr (Or.inl ⟨by simp [monomCmpStep, hyx, foldl_monomCmpStep_some],
        by simp [monomCmpStep, hyx, hnxy, foldl_monomCmpStep_some]⟩)

private theorem foldl_monomCmpStep_trans : ∀ {a b c : RawMonom},
    a.length = b.length → b.length = c.length →
    (a.zip b).foldl monomCmpStep none = some true →
    (b.zip c).foldl monomCmpStep none = some true →
    (a.zip c).foldl monomCmpStep none = some true
  | [], [], [], _, _, h1, _ => by simp at h1
  | x :: xs, y :: ys, z :: zs, h12, h23, hab, hbc => by
    simp only [List.zip_cons_cons, List.foldl_cons, monomCmpStep] at hab hbc ⊢
    by_cases hyx : y < x
    · by_cases hzy : z < y
      · simp [lt_trans hzy hyx, foldl_monomCmpStep_some]
      · by_cases hyz : y < z
        · simp [hzy, hyz, foldl_monomCmpStep_some] at hbc
        · obtain rfl : y = z := le_antisymm (not_lt.1 hzy) (not_lt.1 hyz)
          simp [hyx, foldl_monomCmpStep_some]
    · by_cases hxy : x < y
      · simp [hyx, hxy, foldl_monomCmpStep_some] at hab
      · obtain rfl : x = y := le_antisymm (not_lt.1 hyx) (not_lt.1 hxy)
        simp only [lt_irrefl, ite_false] at hab
        by_cases hzx : z < x
        · simp [hzx, foldl_monomCmpStep_some]
        · by_cases hxz : x < z
          · simp [hzx, hxz, foldl_monomCmpStep_some] at hbc
          · obtain rfl : x = z := le_antisymm (not_lt.1 hzx) (not_lt.1 hxz)
            simp only [lt_irrefl, ite_false] at hbc ⊢
            exact foldl_monomCmpStep_trans (Nat.succ.inj h12) (Nat.succ.inj h23) hab hbc

/-- `rawMonomLt` is irreflexive on all `RawMonom`. -/
theorem rawMonomLt_irrefl (m : RawMonom) : rawMonomLt m m = false := by
  simp [rawMonomLt, foldl_monomCmpStep_irrefl]

/-- Strict length inequality implies `rawMonomLt m₁ m₂ = true`. -/
theorem rawMonomLt_of_length_lt {m₁ m₂ : RawMonom} (h : m₁.length < m₂.length) :
    rawMonomLt m₁ m₂ = true := by
  simp [rawMonomLt, h]

/-- No raw monomial is strictly smaller than `[]`. -/
theorem not_rawMonomLt_nil (m : RawMonom) : rawMonomLt m [] = false := by
  simp [rawMonomLt]

/-- No longer raw monomial is strictly smaller than a shorter one. -/
theorem not_rawMonomLt_of_length_lt {m₁ m₂ : RawMonom} (h : m₂.length < m₁.length) :
    rawMonomLt m₁ m₂ = false := by
  simp [rawMonomLt, not_lt_of_gt h, ne_of_gt h]

/-- `rawMonomLt m₁ m₂ = true` implies `m₁.length ≤ m₂.length`. -/
theorem length_le_of_rawMonomLt {m₁ m₂ : RawMonom} (h : rawMonomLt m₁ m₂ = true) :
    m₁.length ≤ m₂.length := by
  simp only [rawMonomLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | ⟨h1, _⟩ <;> omega

/-- On singleton monomials, `rawMonomLt [a] [b] = true` whenever `b < a` (`X a ≺ X b`). -/
theorem rawMonomLt_singleton {a b : ℕ} (h : b < a) : rawMonomLt [a] [b] = true := by
  simp [rawMonomLt, monomCmpStep, h]

/-- Any strictly order-preserving index map preserves `rawMonomLt`. -/
theorem rawMonomLt_map_of_strictMono {f : ℕ → ℕ} {m₁ m₂ : RawMonom}
    (hf : ∀ a ∈ m₁, ∀ b ∈ m₂, (f a < f b ↔ a < b) ∧ (f b < f a ↔ b < a)) :
    rawMonomLt (m₁.map f) (m₂.map f) = rawMonomLt m₁ m₂ := by
  have hlex : ∀ (u v : RawMonom) (acc : Option Bool),
      (∀ a ∈ u, ∀ b ∈ v, (f a < f b ↔ a < b) ∧ (f b < f a ↔ b < a)) →
      ((u.map f).zip (v.map f)).foldl monomCmpStep acc = (u.zip v).foldl monomCmpStep acc := by
    intro u
    induction u with
    | nil => simp
    | cons a as ih =>
      intro v acc huv
      cases v with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have hab := huv a List.mem_cons_self b List.mem_cons_self
        have hstep : monomCmpStep acc (f a, f b) = monomCmpStep acc (a, b) := by
          cases acc with
          | some _ => rfl
          | none => simp [monomCmpStep, hab.1, hab.2]
        rw [hstep]
        exact ih bs _ fun x hx y hy ↦
          huv x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem b hy)
  simp only [rawMonomLt, List.length_map, hlex m₁ m₂ none hf]

/-- `rawMonomLt` is transitive on all `RawMonom`. -/
theorem rawMonomLt_trans {a b c : RawMonom}
    (hab : rawMonomLt a b = true) (hbc : rawMonomLt b c = true) :
    rawMonomLt a c = true := by
  simp only [rawMonomLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, foldl_monomCmpStep_trans h1 h2 h1' h2'⟩

/-- `rawMonomLt` is trichotomous on all `RawMonom`. -/
theorem rawMonomLt_trichotomy (a b : RawMonom) :
    rawMonomLt a b = true ∨ a = b ∨ rawMonomLt b a = true := by
  rcases lt_trichotomy a.length b.length with hlt | heq | hgt
  · exact Or.inl (by simp [rawMonomLt, hlt])
  · rcases foldl_monomCmpStep_trichotomy heq with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by simp [rawMonomLt, heq, h1])
    · exact Or.inr (Or.inr (by simp [rawMonomLt, heq.symm, h2]))
  · exact Or.inr (Or.inr (by simp [rawMonomLt, hgt]))

/-- `rawMonomLt` is asymmetric. -/
theorem rawMonomLt_asymm {a b : RawMonom} (h : rawMonomLt a b = true) :
    rawMonomLt b a = false := by
  cases hba : rawMonomLt b a
  · rfl
  · have := rawMonomLt_trans h hba
    rw [rawMonomLt_irrefl] at this
    cases this

private theorem foldl_monomCmpStep_true_of_sorted {n : ℕ} :
    ∀ {m₁ m₂ : RawMonom}, RawMonom.WF n m₁ → RawMonom.WF n m₂ → m₁.length = m₂.length →
    (m₁.zip m₂).foldl monomCmpStep none = some true →
    toLex (rawToMonom n m₁) < toLex (rawToMonom n m₂)
  | [], [], _, _, _, h => by simp at h
  | a :: as, b :: bs, hm₁, hm₂, hlen, hcmp => by
    obtain ⟨hpw₁, ha_lt⟩ := hm₁
    obtain ⟨hpw₂, hb_lt⟩ := hm₂
    obtain ⟨ha_le, has_pw⟩ := List.pairwise_cons.1 hpw₁
    obtain ⟨hb_le, hbs_pw⟩ := List.pairwise_cons.1 hpw₂
    have has_wf : RawMonom.WF n as := ⟨has_pw, fun i hi ↦ ha_lt i (List.mem_cons_of_mem a hi)⟩
    have hbs_wf : RawMonom.WF n bs := ⟨hbs_pw, fun i hi ↦ hb_lt i (List.mem_cons_of_mem b hi)⟩
    simp only [List.zip_cons_cons, List.foldl_cons, monomCmpStep] at hcmp
    by_cases hba : b < a
    · have hbn : b < n := hb_lt b List.mem_cons_self
      refine ⟨⟨b, hbn⟩, fun j hj ↦ ?_, ?_⟩
      · have hj1 : (a :: as).count j.val = 0 := List.count_eq_zero.2 fun hmem ↦ by
          have hle : a ≤ j.val := by
            rcases List.mem_cons.1 hmem with rfl | h'
            · exact le_rfl
            · exact ha_le j.val h'
          exact not_lt_of_ge hle (lt_trans (Fin.lt_def.1 hj) hba)
        have hj2 : (b :: bs).count j.val = 0 := List.count_eq_zero.2 fun hmem ↦ by
          have hle : b ≤ j.val := by
            rcases List.mem_cons.1 hmem with rfl | h'
            · exact le_rfl
            · exact hb_le j.val h'
          exact not_lt_of_ge hle (Fin.lt_def.1 hj)
        simp [hj1, hj2]
      · have hb1 : (a :: as).count b = 0 := List.count_eq_zero.2 fun hmem ↦ by
          rcases List.mem_cons.1 hmem with rfl | h'
          · exact lt_irrefl _ hba
          · exact not_lt_of_ge (ha_le b h') hba
        simp [hb1]
    · by_cases hab : a < b
      · simp [hba, hab, foldl_monomCmpStep_some] at hcmp
      · obtain rfl : a = b := le_antisymm (not_lt.1 hba) (not_lt.1 hab)
        simp only [lt_irrefl, ite_false] at hcmp
        obtain ⟨j, hprev, hjlt⟩ :=
          foldl_monomCmpStep_true_of_sorted has_wf hbs_wf (Nat.succ.inj hlen) hcmp
        refine ⟨j, fun k hk ↦ ?_, ?_⟩
        · have hk' := hprev k hk
          simp only [ofLex_toLex, rawToMonom_apply, List.count_cons] at hk' ⊢
          omega
        · simp only [ofLex_toLex, rawToMonom_apply, List.count_cons] at hjlt ⊢
          omega

/-- Exact soundness of `rawMonomLt`: on well-formed monomials, `rawMonomLt m₁ m₂ = true` if and
only if `rawToMonom n m₁ ≺[MonomialOrder.degLex] rawToMonom n m₂`. -/
theorem rawMonomLt_iff_degLex_lt {n : ℕ} {m₁ m₂ : RawMonom}
    (hm₁ : RawMonom.WF n m₁) (hm₂ : RawMonom.WF n m₂) :
    rawMonomLt m₁ m₂ = true ↔
      rawToMonom n m₁ ≺[_root_.MonomialOrder.degLex] rawToMonom n m₂ := by
  have hfwd : ∀ {a b : RawMonom}, RawMonom.WF n a → RawMonom.WF n b → rawMonomLt a b = true →
      rawToMonom n a ≺[_root_.MonomialOrder.degLex] rawToMonom n b := by
    intro a b ha hb h
    rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    simp only [ofDegLex_toDegLex, degree_rawToMonom ha, degree_rawToMonom hb]
    simp only [rawMonomLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with hlt | ⟨heq, hcmp⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, foldl_monomCmpStep_true_of_sorted ha hb heq hcmp⟩
  refine ⟨hfwd hm₁ hm₂, fun hlt ↦ ?_⟩
  rcases rawMonomLt_trichotomy m₁ m₂ with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (hfwd hm₂ hm₁ h)) (lt_irrefl _)

/-- Polynomial-time computability of `rawMonomLt`. -/
theorem polytime_rawMonomLt :
    ComputableInPolyTime (fun p : RawMonom × RawMonom ↦ rawMonomLt p.1 p.2)
      (encPair encRawMonom encRawMonom) encBool := by
  have hzip : ComputableInPolyTime (fun p : RawMonom × RawMonom ↦ p.1.zip p.2)
      (encPair encRawMonom encRawMonom) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.zip encUnary encUnary
  have hstep : ComputableInPolyTime
      (fun q : Option Bool × (ℕ × ℕ) ↦ monomCmpStep q.1 q.2)
      (encPair (encOption encBool) (encPair encUnary encUnary)) (encOption encBool) := by
    have hfst := ComputableInPolyTime.fst (encOption encBool) (encPair encUnary encUnary)
    have hsnd := ComputableInPolyTime.snd (encOption encBool) (encPair encUnary encUnary)
    have hisSome : ComputableInPolyTime
        (fun q : Option Bool × (ℕ × ℕ) ↦ q.1.isSome)
        (encPair (encOption encBool) (encPair encUnary encUnary)) encBool :=
      ComputableInPolyTime.optionIsSome hfst
    have hlt21 : ComputableInPolyTime
        (fun q : Option Bool × (ℕ × ℕ) ↦ decide (q.2.2 < q.2.1))
        (encPair (encOption encBool) (encPair encUnary encUnary)) encBool :=
      ComputableInPolyTime.unary_lt' hsnd.snd' hsnd.fst'
    have hlt12 : ComputableInPolyTime
        (fun q : Option Bool × (ℕ × ℕ) ↦ decide (q.2.1 < q.2.2))
        (encPair (encOption encBool) (encPair encUnary encUnary)) encBool :=
      ComputableInPolyTime.unary_lt' hsnd.fst' hsnd.snd'
    refine (hisSome.ite hfst
      (hlt21.ite (ComputableInPolyTime.const (some true))
        (hlt12.ite (ComputableInPolyTime.const (some false))
          (ComputableInPolyTime.const none)))).of_enc_eq fun ⟨acc, _, _⟩ ↦ ?_
    cases acc <;> simp [monomCmpStep]
  have hfold : ComputableInPolyTime
      (fun p : RawMonom × RawMonom ↦ (p.1.zip p.2).foldl monomCmpStep none)
      (encPair encRawMonom encRawMonom) (encOption encBool) :=
    ComputableInPolyTime.foldl' hzip (ComputableInPolyTime.const none) hstep
      (.const 2) (fun _ _ _ ↦ by
        rcases ((_ : List (ℕ × ℕ)).foldl monomCmpStep none) with _ | b <;> simp)
  have hlen1 : ComputableInPolyTime (fun p : RawMonom × RawMonom ↦ p.1.length)
      (encPair encRawMonom encRawMonom) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.fst encRawMonom encRawMonom)
  have hlen2 : ComputableInPolyTime (fun p : RawMonom × RawMonom ↦ p.2.length)
      (encPair encRawMonom encRawMonom) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.snd encRawMonom encRawMonom)
  have hcmp : ComputableInPolyTime
      (fun p : RawMonom × RawMonom ↦ (p.1.zip p.2).foldl monomCmpStep none == some true)
      (encPair encRawMonom encRawMonom) encBool :=
    hfold.beq (ComputableInPolyTime.const (some true))
  dsimp only [rawMonomLt]
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_lt' hlen1 hlen2)
    (ComputableInPolyTime.bool_and.comp
      ((hlen1.decide_eq' hlen2).prod hcmp))

/-- Non-decreasing insertion of a variable index `x` into a sorted monomial `l`. -/
@[expose]
def insertMonomVar (l : RawMonom) (x : ℕ) : RawMonom :=
  l.filter (fun y ↦ decide (y ≤ x)) ++ x :: l.filter (fun y ↦ decide (x < y))

/-- Monomial multiplication (`rawToMonom n m₁ + rawToMonom n m₂`), preserving canonical sorting. -/
@[expose]
def rawMonomMul (m₁ m₂ : RawMonom) : RawMonom :=
  m₂.foldl insertMonomVar m₁

private theorem perm_insertMonomVar (l : RawMonom) (x : ℕ) :
    (insertMonomVar l x).Perm (x :: l) := by
  dsimp only [insertMonomVar]
  have hpart :
      (l.filter (fun y ↦ decide (y ≤ x)) ++ l.filter (fun y ↦ decide (x < y))).Perm l := by
    have hnot : (fun y : ℕ ↦ decide (x < y)) = (fun y : ℕ ↦ !decide (y ≤ x)) := by
      funext y
      by_cases h : y ≤ x
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    rw [hnot]
    exact List.filter_append_perm (fun y ↦ decide (y ≤ x)) l
  exact List.perm_middle.trans (hpart.cons x)

private theorem wf_insertMonomVar {n : ℕ} {l : RawMonom} {x : ℕ}
    (hl : RawMonom.WF n l) (hx : x < n) : RawMonom.WF n (insertMonomVar l x) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · dsimp only [insertMonomVar]
    rw [List.pairwise_append]
    refine ⟨hl.1.filter _, List.pairwise_cons.2
      ⟨fun y hy ↦ (of_decide_eq_true (List.mem_filter.1 hy).2).le, hl.1.filter _⟩,
      fun a ha b hb ↦ ?_⟩
    have hax : a ≤ x := of_decide_eq_true (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact hax
    · exact hax.trans (of_decide_eq_true (List.mem_filter.1 hb').2).le
  · rcases List.mem_cons.1 ((perm_insertMonomVar l x).mem_iff.1 hy) with rfl | hyl
    · exact hx
    · exact hl.2 y hyl

/-- `rawMonomMul` preserves `RawMonom.WF n`, adds lengths, and multiplies monomials (`+` on
`Fin n →₀ ℕ`). -/
theorem rawMonomMul_spec {n : ℕ} {m₁ m₂ : RawMonom}
    (hm₁ : RawMonom.WF n m₁) (hm₂ : RawMonom.WF n m₂) :
    RawMonom.WF n (rawMonomMul m₁ m₂) ∧
      (rawMonomMul m₁ m₂).length = m₁.length + m₂.length ∧
      rawToMonom n (rawMonomMul m₁ m₂) = rawToMonom n m₁ + rawToMonom n m₂ := by
  have haux : ∀ (acc rest : RawMonom), RawMonom.WF n acc → (∀ x ∈ rest, x < n) →
      RawMonom.WF n (rest.foldl insertMonomVar acc) ∧
        (rest.foldl insertMonomVar acc).Perm (acc ++ rest) := by
    intro acc rest hacc hrest
    induction rest generalizing acc with
    | nil => simp [hacc]
    | cons x xs ih =>
      obtain ⟨hwf, hperm⟩ := ih (insertMonomVar acc x)
        (wf_insertMonomVar hacc (hrest x List.mem_cons_self))
        (fun y hy ↦ hrest y (List.mem_cons_of_mem x hy))
      refine ⟨hwf, hperm.trans ?_⟩
      exact ((perm_insertMonomVar acc x).append_right xs).trans
        (by simpa using List.perm_middle.symm)
  obtain ⟨hwf, hperm⟩ := haux m₁ m₂ hm₁ hm₂.2
  dsimp only [rawMonomMul]
  refine ⟨hwf, hperm.length_eq.trans (List.length_append ..), ?_⟩
  ext i
  simp only [Finsupp.add_apply, rawToMonom_apply, hperm.count_eq, List.count_append]

/-- Polynomial-time computability of `rawMonomMul`. -/
theorem polytime_rawMonomMul :
    ComputableInPolyTime (fun p : RawMonom × RawMonom ↦ rawMonomMul p.1 p.2)
      (encPair encRawMonom encRawMonom) encRawMonom := by
  have hstep : ComputableInPolyTime (fun p : RawMonom × ℕ ↦ insertMonomVar p.1 p.2)
      (encPair encRawMonom encUnary) encRawMonom := by
    have hf1 : ComputableInPolyTime
        (fun p : RawMonom × ℕ ↦ p.1.filter fun y ↦ decide (y ≤ p.2))
        (encPair encRawMonom encUnary) encRawMonom :=
      ComputableInPolyTime.filterWith
        (ComputableInPolyTime.unary_le'
          (ComputableInPolyTime.snd encUnary encUnary)
          (ComputableInPolyTime.fst encUnary encUnary))
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    have hf2 : ComputableInPolyTime
        (fun p : RawMonom × ℕ ↦ p.1.filter fun y ↦ decide (p.2 < y))
        (encPair encRawMonom encUnary) encRawMonom :=
      ComputableInPolyTime.filterWith
        (ComputableInPolyTime.unary_lt'
          (ComputableInPolyTime.fst encUnary encUnary)
          (ComputableInPolyTime.snd encUnary encUnary))
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    dsimp only [insertMonomVar]
    exact (ComputableInPolyTime.listAppend encUnary).comp
      (hf1.prod ((ComputableInPolyTime.cons encUnary).comp
        ((ComputableInPolyTime.snd _ _).prod hf2)))
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := fun (_ : Bool) ↦ insertMonomVar)
    (ComputableInPolyTime.const false)
    (ComputableInPolyTime.snd encRawMonom encRawMonom)
    (ComputableInPolyTime.fst encRawMonom encRawMonom)
    (hstep.comp ((ComputableInPolyTime.fst (encPair encBool encRawMonom) encUnary).snd'.prod
      (ComputableInPolyTime.snd _ _)))
    (growth := fun p ↦ 2 * (encRawMonom p.2).length + 1)
    (by
      have hlen := (ComputableInPolyTime.snd encRawMonom encRawMonom).polyBounded_length
      exact ((PolyBounded.const 2).mul hlen).add (.const 1))
    (fun p st x hx ↦ ?_)
  have hxlen : (encUnary x).length ≤ (encRawMonom p.2).length :=
    SizedListEncoding.length_elem_le p.2 x hx
  have hpart := length_encList_filter_partition encUnary
    (fun y ↦ decide (y ≤ x)) (fun y ↦ decide (x < y))
    (fun y ↦ by by_cases h : y ≤ x <;> simp [h, not_lt_of_ge, lt_of_not_ge]) st
  dsimp only [encRawMonom, insertMonomVar] at hxlen ⊢
  simp only [encList_append, List.length_append, encList_cons, length_frame]
  omega

/-- Remove the first occurrence of `x` from `l`, returning `(found, remaining)`. -/
@[expose]
def eraseOneVar (l : RawMonom) (x : ℕ) : Bool × RawMonom :=
  l.foldl (fun st y ↦ if !st.1 && decide (y = x) then (true, st.2) else (st.1, st.2 ++ [y]))
    (false, [])

/-- One step of monomial division: erase `x` from the remaining target monomial if present. -/
@[expose]
def monomDivStep (st : Option RawMonom) (x : ℕ) : Option RawMonom :=
  match st with
  | none => none
  | some cur =>
      let res := eraseOneVar cur x
      if res.1 then some res.2 else none

/-- Monomial divisibility and quotient: `rawMonomDiv target pat = some q` iff `pat` divides
`target` with quotient `q`. -/
@[expose]
def rawMonomDiv (target pat : RawMonom) : Option RawMonom :=
  pat.foldl monomDivStep (some target)

private theorem eraseOneVar_eq (l : RawMonom) (x : ℕ) :
    eraseOneVar l x = (decide (x ∈ l), l.erase x) := by
  have haux : ∀ (rest acc : RawMonom) (found : Bool),
      rest.foldl
        (fun st y ↦ if !st.1 && decide (y = x) then (true, st.2) else (st.1, st.2 ++ [y]))
        (found, acc) =
      if found then (true, acc ++ rest)
      else (decide (x ∈ rest), acc ++ rest.erase x) := by
    intro rest
    induction rest with
    | nil =>
      intro acc found
      cases found <;> simp
    | cons y ys ih =>
      intro acc found
      cases found
      · by_cases hyx : y = x
        · subst hyx
          simpa using ih acc true
        · have hne : x ≠ y := Ne.symm hyx
          have hbeq : (y == x) = false := beq_false_of_ne hyx
          simpa [hyx, hne, List.erase_cons, hbeq, List.append_assoc] using ih (acc ++ [y]) false
      · simpa [List.append_assoc] using ih (acc ++ [y]) true
  simpa [eraseOneVar] using haux l [] false

/-- Exact soundness of `rawMonomDiv` on well-formed monomials. -/
theorem rawMonomDiv_spec {n : ℕ} {target pat : RawMonom}
    (ht : RawMonom.WF n target) (hp : RawMonom.WF n pat) :
    (∀ q, rawMonomDiv target pat = some q →
      RawMonom.WF n q ∧ rawToMonom n pat + rawToMonom n q = rawToMonom n target ∧
      q.length + pat.length = target.length) ∧
    (rawMonomDiv target pat = none → ¬ rawToMonom n pat ≤ rawToMonom n target) := by
  have haux : ∀ (rest cur : RawMonom), RawMonom.WF n cur → (∀ x ∈ rest, x < n) →
      (∀ q, rest.foldl monomDivStep (some cur) = some q →
        RawMonom.WF n q ∧ rawToMonom n rest + rawToMonom n q = rawToMonom n cur ∧
        q.length + rest.length = cur.length) ∧
      (rest.foldl monomDivStep (some cur) = none → ¬ rawToMonom n rest ≤ rawToMonom n cur) := by
    intro rest
    induction rest with
    | nil =>
      intro cur hcur _
      refine ⟨fun q hq ↦ ?_, fun h ↦ by simp at h⟩
      cases hq
      exact ⟨hcur, by ext i; simp, by simp⟩
    | cons x xs ih =>
      intro cur hcur hrest
      have hxn : x < n := hrest x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y < n := fun y hy ↦ hrest y (List.mem_cons_of_mem x hy)
      simp only [List.foldl_cons, monomDivStep, eraseOneVar_eq]
      by_cases hxc : x ∈ cur
      · simp only [decide_eq_true hxc, ite_true]
        have hsub : (cur.erase x).Sublist cur := List.erase_sublist
        have her_wf : RawMonom.WF n (cur.erase x) :=
          ⟨hcur.1.sublist hsub, fun y hy ↦ hcur.2 y (hsub.subset hy)⟩
        obtain ⟨h1, h2⟩ := ih (cur.erase x) her_wf hxs
        have hcnt : ∀ i : Fin n,
            (cur.erase x).count i.val + (if x = i.val then 1 else 0) = cur.count i.val := by
          intro i
          by_cases hxi : i.val = x
          · rw [hxi, List.count_erase_self, ite_eq_left rfl]
            exact Nat.sub_add_cancel (List.count_pos_iff.2 hxc)
          · rw [List.count_erase_of_ne hxi, ite_eq_right (Ne.symm hxi), add_zero]
        refine ⟨fun q hq ↦ ?_, fun hn hle ↦ h2 hn fun i ↦ ?_⟩
        · obtain ⟨hq_wf, hq_add, hq_len⟩ := h1 q hq
          refine ⟨hq_wf, ?_, ?_⟩
          · ext i
            have hi := DFunLike.congr_fun hq_add i
            have hci := hcnt i
            simp only [Finsupp.add_apply, rawToMonom_apply, List.count_cons,
              beq_iff_eq] at hi ⊢
            omega
          · have hcl := List.length_erase_of_mem hxc
            have hpos : 1 ≤ cur.length := List.length_pos_of_mem hxc
            simp only [List.length_cons]
            omega
        · have hi := hle i
          have hci := hcnt i
          simp only [rawToMonom_apply, List.count_cons, beq_iff_eq] at hi ⊢
          omega
      · have hnone : ∀ l : RawMonom, l.foldl monomDivStep none = none := by
          intro l; induction l <;> simp_all [monomDivStep]
        simp only [decide_eq_false hxc, Bool.false_eq_true, ite_false, hnone]
        refine ⟨fun _ h ↦ by simp at h, fun _ hle ↦ ?_⟩
        have hi := hle ⟨x, hxn⟩
        simp only [rawToMonom_apply, List.count_cons_self,
          List.count_eq_zero.2 hxc] at hi
        omega
  exact haux pat target ht hp.2

/-- Divisibility equivalence for `rawMonomDiv`. -/
theorem rawMonomDiv_isSome_iff {n : ℕ} {target pat : RawMonom}
    (ht : RawMonom.WF n target) (hp : RawMonom.WF n pat) :
    (rawMonomDiv target pat).isSome = true ↔ rawToMonom n pat ≤ rawToMonom n target := by
  obtain ⟨hsome, hnone⟩ := rawMonomDiv_spec ht hp
  cases h : rawMonomDiv target pat with
  | none =>
    simp [hnone h]
  | some q =>
    obtain ⟨_, hadd, _⟩ := hsome q h
    simp only [Option.isSome_some, true_iff]
    rw [← hadd]
    exact le_self_add

/-- Polynomial-time computability of `rawMonomDiv`. -/
theorem polytime_rawMonomDiv :
    ComputableInPolyTime (fun p : RawMonom × RawMonom ↦ rawMonomDiv p.1 p.2)
      (encPair encRawMonom encRawMonom) (encOption encRawMonom) := by
  have herase : ComputableInPolyTime (fun p : RawMonom × ℕ ↦ eraseOneVar p.1 p.2)
      (encPair encRawMonom encUnary) (encPair encBool encRawMonom) := by
    have hst : ComputableInPolyTime
        (fun q : (ℕ × (Bool × RawMonom)) × ℕ ↦
          if !q.1.2.1 && decide (q.2 = q.1.1) then (true, q.1.2.2)
          else (q.1.2.1, q.1.2.2 ++ [q.2]))
        (encPair (encPair encUnary (encPair encBool encRawMonom)) encUnary)
        (encPair encBool encRawMonom) := by
      have hp1 :=
        ComputableInPolyTime.fst (encPair encUnary (encPair encBool encRawMonom)) encUnary
      have hy :=
        ComputableInPolyTime.snd (encPair encUnary (encPair encBool encRawMonom)) encUnary
      have hcond : ComputableInPolyTime
          (fun q : (ℕ × (Bool × RawMonom)) × ℕ ↦ !q.1.2.1 && decide (q.2 = q.1.1))
          (encPair (encPair encUnary (encPair encBool encRawMonom)) encUnary) encBool :=
        ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_not.comp hp1.snd'.fst').prod (hy.decide_eq' hp1.fst'))
      have hsing : ComputableInPolyTime
          (fun q : (ℕ × (Bool × RawMonom)) × ℕ ↦ [q.2])
          (encPair (encPair encUnary (encPair encBool encRawMonom)) encUnary) encRawMonom :=
        (ComputableInPolyTime.cons encUnary).comp (hy.prod (ComputableInPolyTime.const []))
      exact hcond.ite
        ((ComputableInPolyTime.const true).prod hp1.snd'.snd')
        (hp1.snd'.fst'.prod ((ComputableInPolyTime.listAppend encUnary).comp
          (hp1.snd'.snd'.prod hsing)))
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun p : RawMonom × ℕ ↦ p.2)
      (list := fun p : RawMonom × ℕ ↦ p.1)
      (init := fun _ ↦ (false, ([] : RawMonom)))
      (step := fun x st y ↦
        if !st.1 && decide (y = x) then (true, st.2) else (st.1, st.2 ++ [y]))
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.const (false, [])) hst
      (growth := fun p ↦ 2 * (encRawMonom p.1).length + 1)
      (by
        have hlen := (ComputableInPolyTime.fst encRawMonom encUnary).polyBounded_length
        exact ((PolyBounded.const 2).mul hlen).add (.const 1))
      (fun p st y hy ↦ ?_)
    have hylen : (encUnary y).length ≤ (encRawMonom p.1).length :=
      SizedListEncoding.length_elem_le p.1 y hy
    dsimp only [encRawMonom] at hylen
    split_ifs
    · simp
    · simp only [length_encPair, encRawMonom, encList_append, List.length_append, encList_cons,
        encList_nil, length_frame, List.length_nil]
      omega
  have hstep : ComputableInPolyTime (fun p : Option RawMonom × ℕ ↦ monomDivStep p.1 p.2)
      (encPair (encOption encRawMonom) encUnary) (encOption encRawMonom) := by
    have hfst := ComputableInPolyTime.fst (encOption encRawMonom) encUnary
    have hsnd := ComputableInPolyTime.snd (encOption encRawMonom) encUnary
    have hisSome : ComputableInPolyTime (fun p : Option RawMonom × ℕ ↦ p.1.isSome)
        (encPair (encOption encRawMonom) encUnary) encBool :=
      ComputableInPolyTime.optionIsSome hfst
    have hcur : ComputableInPolyTime (fun p : Option RawMonom × ℕ ↦ p.1.getD [])
        (encPair (encOption encRawMonom) encUnary) encRawMonom :=
      ComputableInPolyTime.optionGetDWithInput hfst (ComputableInPolyTime.const [])
    have hres := herase.comp (hcur.prod hsnd)
    have hsomeRes : ComputableInPolyTime
        (fun p : Option RawMonom × ℕ ↦ some (eraseOneVar (p.1.getD []) p.2).2)
        (encPair (encOption encRawMonom) encUnary) (encOption encRawMonom) :=
      (ComputableInPolyTime.optionSome encRawMonom).comp hres.snd'
    refine (hisSome.ite
      (hres.fst'.ite hsomeRes (ComputableInPolyTime.const none))
      (ComputableInPolyTime.const none)).of_enc_eq fun ⟨st, _⟩ ↦ ?_
    cases st <;> simp [monomDivStep]
  refine ComputableInPolyTime.foldl_of_bounded_growth
    (ComputableInPolyTime.snd encRawMonom encRawMonom)
    ((ComputableInPolyTime.optionSome encRawMonom).comp
      (ComputableInPolyTime.fst encRawMonom encRawMonom))
    hstep (growth := 0) (fun st x ↦ ?_)
  cases st with
  | none => simp [monomDivStep]
  | some cur =>
    simp only [monomDivStep, eraseOneVar_eq]
    split_ifs
    · have hsub := length_encList_sublist encUnary (List.erase_sublist (l := cur) (a := x))
      simp only [encOption_some, List.length_cons, encRawMonom]
      omega
    · simp

/-- Given the list `prev` of all degree-`k` monomials on `n` variables in strictly increasing
`degLex` order, produce all degree-`(k + 1)` monomials in strictly increasing `degLex` order. -/
@[expose]
def nextMonomLevel (n : ℕ) (prev : List RawMonom) : List RawMonom :=
  (List.range n).reverse.flatMap fun i ↦
    (prev.filter fun m ↦ m.all fun j ↦ decide (i ≤ j)).map (fun m ↦ i :: m)

/-- All monomials of exact total degree `k` on `n` variables in strictly increasing `degLex`
order. -/
@[expose]
def enumMonomsDeg (n : ℕ) : ℕ → List RawMonom
  | 0 => [[]]
  | k + 1 => nextMonomLevel n (enumMonomsDeg n k)

/-- All nonconstant monomials `q` (`1 ≤ deg(q) ≤ d`) on `n` variables in strictly increasing
`degLex` order (the queue `Q` of Algorithm 1). -/
@[expose]
def enumMonomsPosUpTo (n d : ℕ) : List RawMonom :=
  ((List.range d).map fun k ↦ enumMonomsDeg n (k + 1)).flatten

/-- All monomials `q` (`0 ≤ deg(q) ≤ d`) on `n` variables in strictly increasing `degLex` order. -/
@[expose]
def enumMonomsUpTo (n d : ℕ) : List RawMonom :=
  [[]] ++ enumMonomsPosUpTo n d

/-- Base case `enumMonomsDeg n 0 = [[]]`. -/
theorem enumMonomsDeg_zero (n : ℕ) : enumMonomsDeg n 0 = [[]] := rfl

/-- Step equation `enumMonomsDeg n (k + 1) = nextMonomLevel n (enumMonomsDeg n k)`. -/
theorem enumMonomsDeg_succ (n k : ℕ) :
    enumMonomsDeg n (k + 1) = nextMonomLevel n (enumMonomsDeg n k) := rfl

/-- Explicit `flatMap` formula for `nextMonomLevel`. -/
theorem nextMonomLevel_eq_flatMap (n : ℕ) (prev : List RawMonom) :
    nextMonomLevel n prev =
      (List.range n).reverse.flatMap fun i ↦
        (prev.filter fun m ↦ m.all fun j ↦ decide (i ≤ j)).map (fun m ↦ i :: m) := rfl

/-- Base case `enumMonomsPosUpTo n 0 = []`. -/
theorem enumMonomsPosUpTo_zero (n : ℕ) : enumMonomsPosUpTo n 0 = [] := rfl

/-- Step equation `enumMonomsPosUpTo n (d + 1) = enumMonomsPosUpTo n d ++ enumMonomsDeg n (d + 1)`.
-/
theorem enumMonomsPosUpTo_succ (n d : ℕ) :
    enumMonomsPosUpTo n (d + 1) = enumMonomsPosUpTo n d ++ enumMonomsDeg n (d + 1) := by
  simp [enumMonomsPosUpTo, List.range_succ]

/-- `enumMonomsUpTo n d` prepends `[]` to `enumMonomsPosUpTo n d`. -/
theorem enumMonomsUpTo_eq_cons (n d : ℕ) :
    enumMonomsUpTo n d = [] :: enumMonomsPosUpTo n d := rfl

/-- Completeness, well-formedness, strictly increasing `degLex` order, and cardinality bound for
`enumMonomsDeg n k`. -/
theorem enumMonomsDeg_spec (n k : ℕ) :
    (∀ m, m ∈ enumMonomsDeg n k ↔ RawMonom.WF n m ∧ m.length = k) ∧
      (enumMonomsDeg n k).Pairwise (fun m₁ m₂ ↦ rawMonomLt m₁ m₂ = true) ∧
      (enumMonomsDeg n k).length ≤ n ^ k := by
  induction k with
  | zero =>
    refine ⟨fun m ↦ ?_, by simp [enumMonomsDeg], by simp [enumMonomsDeg]⟩
    simp only [enumMonomsDeg, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h ▸ ⟨.nil, by simp⟩, h⟩, fun h ↦ h.2⟩
  | succ k ih =>
    obtain ⟨hmem, hpw, hlen⟩ := ih
    have hmem_succ : ∀ m, m ∈ enumMonomsDeg n (k + 1) ↔ RawMonom.WF n m ∧ m.length = k + 1 := by
      intro m
      simp only [enumMonomsDeg, nextMonomLevel, List.mem_flatMap, List.mem_reverse,
        List.mem_range, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hin, rest, ⟨hrest_mem, hall⟩, rfl⟩
        obtain ⟨hrest_wf, hrest_len⟩ := (hmem rest).1 hrest_mem
        refine ⟨⟨List.pairwise_cons.2 ⟨hall, hrest_wf.1⟩, fun j hj ↦ ?_⟩, by simp [hrest_len]⟩
        rcases List.mem_cons.1 hj with rfl | hj'
        · exact hin
        · exact hrest_wf.2 j hj'
      · rintro ⟨⟨hpw_m, hlt_m⟩, hlen_m⟩
        cases m with
        | nil => simp at hlen_m
        | cons i rest =>
          obtain ⟨hi_le, hrest_pw⟩ := List.pairwise_cons.1 hpw_m
          refine ⟨i, hlt_m i List.mem_cons_self, rest,
            ⟨(hmem rest).2 ⟨⟨hrest_pw, fun j hj ↦ hlt_m j (List.mem_cons_of_mem i hj)⟩,
              Nat.succ.inj hlen_m⟩, hi_le⟩, rfl⟩
    have hpw_rev : (List.range n).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.2 List.pairwise_lt_range
    have hpw_succ : (enumMonomsDeg n (k + 1)).Pairwise
        (fun m₁ m₂ ↦ rawMonomLt m₁ m₂ = true) := by
      dsimp only [enumMonomsDeg, nextMonomLevel]
      rw [List.pairwise_flatMap]
      refine ⟨fun i _ ↦ List.pairwise_map.2 ((hpw.filter _).imp fun {a b} hab ↦ ?_),
        hpw_rev.imp fun {i j} hgt a ha b hb ↦ ?_⟩
      · simp only [rawMonomLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hab ⊢
        rcases hab with hlt | ⟨heq, hcmp⟩
        · exact Or.inl (by simp [hlt])
        · exact Or.inr ⟨by simp [heq], by simpa [monomCmpStep] using hcmp⟩
      · simp only [List.mem_map, List.mem_filter] at ha hb
        obtain ⟨ra, ⟨hra, _⟩, rfl⟩ := ha
        obtain ⟨rb, ⟨hrb, _⟩, rfl⟩ := hb
        have hla : ra.length = k := ((hmem ra).1 hra).2
        have hlb : rb.length = k := ((hmem rb).1 hrb).2
        have hji : j < i := hgt
        simp [rawMonomLt, hla, hlb, monomCmpStep, hji, foldl_monomCmpStep_some]
    have hlen_succ : (enumMonomsDeg n (k + 1)).length ≤ n ^ (k + 1) := by
      dsimp only [enumMonomsDeg, nextMonomLevel]
      rw [List.length_flatMap]
      have hbound : ∀ x ∈ (List.range n).reverse.map
          (fun i ↦ ((List.filter (fun m ↦ m.all fun j ↦ decide (i ≤ j))
            (enumMonomsDeg n k)).map (fun m ↦ i :: m)).length), x ≤ n ^ k := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans hlen
      have hsum := List.sum_le_length_nsmul _ (n ^ k) hbound
      simpa [smul_eq_mul, pow_succ, mul_comm] using hsum
    exact ⟨hmem_succ, hpw_succ, hlen_succ⟩

/-- Completeness, well-formedness, strictly increasing `degLex` order, and cardinality bound for
`enumMonomsPosUpTo n d`. -/
theorem enumMonomsPosUpTo_spec (n d : ℕ) :
    (∀ m, m ∈ enumMonomsPosUpTo n d ↔ RawMonom.WF n m ∧ 1 ≤ m.length ∧ m.length ≤ d) ∧
      (enumMonomsPosUpTo n d).Pairwise (fun m₁ m₂ ↦ rawMonomLt m₁ m₂ = true) ∧
      (enumMonomsPosUpTo n d).length ≤ d * (n + 1) ^ d := by
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · simp only [enumMonomsPosUpTo, List.mem_flatten, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨k, hkd, rfl⟩, hm⟩
      obtain ⟨hwf, hlen⟩ := ((enumMonomsDeg_spec n (k + 1)).1 m).1 hm
      exact ⟨hwf, by omega, by omega⟩
    · rintro ⟨hwf, h1, hd⟩
      refine ⟨enumMonomsDeg n m.length, ⟨m.length - 1, by omega, by congr 1; omega⟩,
        ((enumMonomsDeg_spec n m.length).1 m).2 ⟨hwf, rfl⟩⟩
  · dsimp only [enumMonomsPosUpTo]
    rw [List.pairwise_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
      exact (enumMonomsDeg_spec n (k + 1)).2.1
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp fun {k₁ k₂} hk a ha b hb ↦ ?_
      have hla := (((enumMonomsDeg_spec n (k₁ + 1)).1 a).1 ha).2
      have hlb := (((enumMonomsDeg_spec n (k₂ + 1)).1 b).1 hb).2
      have hlt : a.length < b.length := by omega
      simp [rawMonomLt, hlt]
  · dsimp only [enumMonomsPosUpTo]
    rw [List.length_flatten, List.map_map]
    have hbound : ∀ x ∈ (List.range d).map (List.length ∘ fun k ↦ enumMonomsDeg n (k + 1)),
        x ≤ (n + 1) ^ d := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      dsimp only [Function.comp_apply]
      have hkd : k + 1 ≤ d := Nat.succ_le_of_lt (List.mem_range.1 hk)
      calc (enumMonomsDeg n (k + 1)).length
          ≤ n ^ (k + 1) := (enumMonomsDeg_spec n (k + 1)).2.2
        _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ n) _
        _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hkd
    simpa [smul_eq_mul] using List.sum_le_length_nsmul _ ((n + 1) ^ d) hbound

/-- Completeness, well-formedness, and strictly increasing `degLex` order for `enumMonomsUpTo`. -/
theorem enumMonomsUpTo_spec (n d : ℕ) :
    (∀ m, m ∈ enumMonomsUpTo n d ↔ RawMonom.WF n m ∧ m.length ≤ d) ∧
      (enumMonomsUpTo n d).Pairwise (fun m₁ m₂ ↦ rawMonomLt m₁ m₂ = true) ∧
      (enumMonomsUpTo n d).length ≤ (d + 1) * (n + 1) ^ d := by
  obtain ⟨hmem, hpw, hlen⟩ := enumMonomsPosUpTo_spec n d
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · simp only [enumMonomsUpTo, List.singleton_append, List.mem_cons, hmem]
    rcases Nat.eq_zero_or_pos m.length with h0 | hpos
    · obtain rfl : m = [] := List.eq_nil_of_length_eq_zero h0
      simp [RawMonom.WF]
    · have hne : m ≠ [] := fun h ↦ by simp [h] at hpos
      simp [hne, Nat.succ_le_of_lt hpos]
  · simp only [enumMonomsUpTo, List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, hpw⟩
    have hpos : 0 < b.length := (hmem b).1 hb |>.2.1
    simp [rawMonomLt, hpos]
  · simp only [enumMonomsUpTo, List.singleton_append, List.length_cons]
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    nlinarith

/-- Uniform (`d`-independent) polynomial-time computability of `nextMonomLevel`. -/
theorem polytime_nextMonomLevel :
    ComputableInPolyTime (fun p : ℕ × List RawMonom ↦ nextMonomLevel p.1 p.2)
      (encPair encUnary (encList encRawMonom)) (encList encRawMonom) := by
  have hrev : ComputableInPolyTime (fun p : ℕ × List RawMonom ↦ (List.range p.1).reverse)
      (encPair encUnary (encList encRawMonom)) (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
  have hinner : ComputableInPolyTime
      (fun q : List RawMonom × ℕ ↦
        (q.1.filter fun m ↦ m.all fun j ↦ decide (q.2 ≤ j)).map fun m ↦ q.2 :: m)
      (encPair (encList encRawMonom) encUnary) (encList encRawMonom) := by
    have hall : ComputableInPolyTime
        (fun r : ℕ × RawMonom ↦ r.2.all fun j ↦ decide (r.1 ≤ j))
        (encPair encUnary encRawMonom) encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.unary_le'
          (ComputableInPolyTime.fst encUnary encUnary)
          (ComputableInPolyTime.snd encUnary encUnary))
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    have hflt : ComputableInPolyTime
        (fun q : List RawMonom × ℕ ↦ q.1.filter fun m ↦ m.all fun j ↦ decide (q.2 ≤ j))
        (encPair (encList encRawMonom) encUnary) (encList encRawMonom) :=
      ComputableInPolyTime.filterWith hall
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.mapWith (ComputableInPolyTime.cons encUnary)
      (ComputableInPolyTime.snd _ _) hflt
  exact (ComputableInPolyTime.flatten encRawMonom).comp
    (ComputableInPolyTime.mapWith hinner (ComputableInPolyTime.snd _ _) hrev)

/-- For every fixed `k : ℕ`, `enumMonomsDeg · k` is computable in polynomial time. -/
theorem polytime_enumMonomsDeg (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ enumMonomsDeg n k) encUnary (encList encRawMonom) := by
  induction k with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ _ ih =>
    exact polytime_nextMonomLevel.comp (ComputableInPolyTime.id'.prod ih)

/-- For every fixed `d : ℕ`, `enumMonomsPosUpTo · d` is computable in polynomial time. -/
theorem polytime_enumMonomsPosUpTo (d : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ enumMonomsPosUpTo n d) encUnary (encList encRawMonom) :=
  (ComputableInPolyTime.flatten encRawMonom).comp
    (ComputableInPolyTime.mapConst (List.range d) fun k _ ↦ polytime_enumMonomsDeg (k + 1))

/-- For every fixed `d : ℕ`, `enumMonomsUpTo · d` is computable in polynomial time. -/
theorem polytime_enumMonomsUpTo (d : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ enumMonomsUpTo n d) encUnary (encList encRawMonom) :=
  (ComputableInPolyTime.cons encRawMonom).comp
    ((ComputableInPolyTime.const []).prod (polytime_enumMonomsPosUpTo d))

/-- Encoded length upper bound for a well-formed raw monomial `m` on `n` variables. -/
theorem length_encRawMonom_le {n : ℕ} {m : RawMonom} (hm : RawMonom.WF n m) :
    (encRawMonom m).length ≤ m.length * (2 * n + 1) :=
  length_encList_le encUnary m fun i hi ↦ by
    simp only [encUnary_apply, List.length_replicate]
    exact (hm.2 i hi).le

end RawMonomials

end Papers.arxiv_2410_22102
