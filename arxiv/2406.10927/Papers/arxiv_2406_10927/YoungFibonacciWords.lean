module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, "Ungar Games on
   the Young-Fibonacci and the Shifted Staircase Lattices", arXiv:2406.10927,
   https://arxiv.org/abs/2406.10927. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card

/-!
# Words over `{1, 2}`, Subwords, and Fibonacci Rank Slices

This module formalizes the underlying word representation, 1-indexed subword operation `v_{i:j}`,
`1`-counting statistics, and Fibonacci-enumerated rank slices `YF_r` of the Young-Fibonacci lattice
`\mathbb{YF}` from Sections 1 and 3 of Yunseo Choi and Katelyn Gan, *"Ungar Games on the
Young-Fibonacci and the Shifted Staircase Lattices"* (`arXiv:2406.10927v1`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».YFLetter`, `Papers.«arxiv-2406.10927».YF`: words over the alphabet
  `{1, 2}` with word length `YF.length`, word-sum rank `YF.rank`, `YF.ones`, and `YF.twos`.
- `Papers.«arxiv-2406.10927».YF.subword`, `Papers.«arxiv-2406.10927».YF.countOnes`,
  `Papers.«arxiv-2406.10927».YF.onesLeftOfFirstTwo`: 1-indexed subwords `v_{i:j}`, total `1`-count,
  and number of `1`s to the left of the leftmost `2`.
- `Papers.«arxiv-2406.10927».combFib`, `Papers.«arxiv-2406.10927».yfRank`,
  `Papers.«arxiv-2406.10927».yfRankFinset`, `Papers.«arxiv-2406.10927».ncard_yfRank`: combinatorial
  Fibonacci numbers `f_n = Nat.fib (n + 1)` and rank slices `YF_r` with `|YF_r| = f_r`.

## Source correspondence

- `bjourdoc.tex`, Section 1 (line 115) and Section 3
  (`\label{proof1}`, lines 154–160): word alphabet `{1, 2}`, subword notation `v_{i:j}`, rank
  `\rho(v) = \sum v_i`, and rank slices `\mathbb{YF}_r`.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-- The two-letter alphabet `{1, 2}` underlying the Young-Fibonacci lattice `YF`. -/
inductive YFLetter : Type
  | one : YFLetter
  | two : YFLetter
  deriving DecidableEq, Repr

/-- Equivalence between `YFLetter` and `Bool` (`one ↦ false`, `two ↦ true`). -/
def YFLetter.equivBool : YFLetter ≃ Bool where
  toFun
    | .one => false
    | .two => true
  invFun
    | false => .one
    | true => .two
  left_inv a := by cases a <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeYFLetter : Fintype YFLetter :=
  Fintype.ofEquiv Bool YFLetter.equivBool.symm

/-- Numerical weight `1` or `2` of a letter in `YFLetter`. -/
def YFLetter.val : YFLetter → ℕ
  | .one => 1
  | .two => 2

/-- Definitional unfolding of `YFLetter.val`. -/
lemma YFLetter.val_def (a : YFLetter) :
    a.val = match a with | .one => 1 | .two => 2 := rfl

/-- Weight of `YFLetter.one` is `1`. -/
@[simp, grind =] theorem YFLetter.val_one : YFLetter.one.val = 1 := rfl

/-- Weight of `YFLetter.two` is `2`. -/
@[simp, grind =] theorem YFLetter.val_two : YFLetter.two.val = 2 := rfl

/-- Every letter in `YFLetter` has positive weight. -/
theorem YFLetter.val_pos (a : YFLetter) : 0 < a.val := by
  cases a <;> decide

/-- Elements of the Young-Fibonacci lattice `YF`, represented as finite words over `{1, 2}`. -/
@[ext]
structure YF : Type where
  /-- Underlying list of letters in `{1, 2}`. -/
  toList : List YFLetter
  deriving DecidableEq, Repr

/-- Word length `|v|` of an element `v : YF`. -/
def YF.length (v : YF) : ℕ := v.toList.length

/-- Definitional unfolding of `YF.length`. -/
lemma YF.length_def (v : YF) : v.length = v.toList.length := rfl

/-- Length of `⟨l⟩` is `l.length`. -/
@[simp, grind =] theorem YF.length_mk (l : List YFLetter) : (⟨l⟩ : YF).length = l.length := rfl

/-- Length of the empty word `⟨[]⟩` is `0`. -/
@[simp] theorem YF.length_nil : (⟨[]⟩ : YF).length = 0 := rfl

/-- Word-sum rank `ρ(v) = ∑_{i=1}^{|v|} v_i` of `v : YF`. -/
def YF.rank (v : YF) : ℕ := (v.toList.map YFLetter.val).sum

/-- Definitional unfolding of `YF.rank`. -/
lemma YF.rank_def (v : YF) : v.rank = (v.toList.map YFLetter.val).sum := rfl

/-- Rank of the empty word `⟨[]⟩` is `0`. -/
@[simp, grind =] theorem YF.rank_nil : (⟨[]⟩ : YF).rank = 0 := rfl

/-- Prepending a letter `a : YFLetter` to a word `v : YF`. -/
def YF.cons (a : YFLetter) (v : YF) : YF := ⟨a :: v.toList⟩

/-- Definitional unfolding of `YF.cons`. -/
lemma YF.cons_def (a : YFLetter) (v : YF) : YF.cons a v = ⟨a :: v.toList⟩ := rfl

/-- Underlying list of `YF.cons a v`. -/
@[simp, grind =] theorem YF.toList_cons (a : YFLetter) (v : YF) :
    (YF.cons a v).toList = a :: v.toList := rfl

/-- `YF.cons` is injective in both arguments. -/
@[simp] theorem YF.cons_inj {a b : YFLetter} {u v : YF} :
    YF.cons a u = YF.cons b v ↔ a = b ∧ u = v := by
  simp [YF.ext_iff]

/-- `YF.cons a v` is never the empty word `⟨[]⟩`. -/
@[simp] theorem YF.cons_ne_nil (a : YFLetter) (v : YF) : YF.cons a v ≠ ⟨[]⟩ := by
  simp [YF.ext_iff]

/-- Length of `YF.cons a v` is `v.length + 1`. -/
@[simp, grind =] theorem YF.length_cons (a : YFLetter) (v : YF) :
    (YF.cons a v).length = v.length + 1 :=
  List.length_cons

/-- Rank of `YF.cons a v` is `a.val + v.rank`. -/
@[simp, grind =] theorem YF.rank_cons (a : YFLetter) (v : YF) :
    (YF.cons a v).rank = a.val + v.rank := by
  simp [YF.rank]

/-- Rank of `⟨a :: l⟩` is `a.val + (⟨l⟩ : YF).rank`. -/
@[simp] theorem YF.rank_cons_mk (a : YFLetter) (l : List YFLetter) :
    (⟨a :: l⟩ : YF).rank = a.val + (⟨l⟩ : YF).rank :=
  YF.rank_cons a ⟨l⟩

/-- Rank of a word equals `0` if and only if the word is empty. -/
@[simp] theorem YF.rank_eq_zero_iff {v : YF} : v.rank = 0 ↔ v = ⟨[]⟩ := by
  rcases v with ⟨_ | ⟨a, l⟩⟩
  · simp
  · have hpos : 0 < a.val := a.val_pos
    simp [YF.ext_iff]
    omega

/-- Word length is bounded above by rank. -/
theorem YF.length_le_rank (v : YF) : v.length ≤ v.rank := by
  rcases v with ⟨l⟩
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a.val := a.val_pos
    simp only [YF.length_mk] at ih
    simp only [YF.length_mk, List.length_cons, YF.rank_cons_mk]
    omega

/-- The word `1^k` of `k` copies of `YFLetter.one`. -/
def YF.ones (k : ℕ) : YF := ⟨List.replicate k .one⟩

/-- Definitional unfolding of `YF.ones`. -/
lemma YF.ones_def (k : ℕ) : YF.ones k = ⟨List.replicate k .one⟩ := rfl

/-- Underlying list of `YF.ones k`. -/
@[simp, grind =] theorem YF.toList_ones (k : ℕ) :
    (YF.ones k).toList = List.replicate k .one := rfl

/-- `YF.ones 0` is the empty word. -/
@[simp] theorem YF.ones_zero : YF.ones 0 = ⟨[]⟩ := rfl

/-- `YF.ones (k + 1)` is `YF.cons .one (YF.ones k)`. -/
@[simp] theorem YF.ones_succ (k : ℕ) : YF.ones (k + 1) = YF.cons .one (YF.ones k) := rfl

/-- Length of `YF.ones k` is `k`. -/
@[simp] theorem YF.length_ones (k : ℕ) : (YF.ones k).length = k := by
  simp [YF.ones]

/-- Rank of `YF.ones k` is `k`. -/
@[simp] theorem YF.rank_ones (k : ℕ) : (YF.ones k).rank = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]; omega

/-- The word `2^k` of `k` copies of `YFLetter.two`. -/
def YF.twos (k : ℕ) : YF := ⟨List.replicate k .two⟩

/-- Definitional unfolding of `YF.twos`. -/
lemma YF.twos_def (k : ℕ) : YF.twos k = ⟨List.replicate k .two⟩ := rfl

/-- Underlying list of `YF.twos k`. -/
@[simp, grind =] theorem YF.toList_twos (k : ℕ) :
    (YF.twos k).toList = List.replicate k .two := rfl

/-- `YF.twos 0` is the empty word. -/
@[simp] theorem YF.twos_zero : YF.twos 0 = ⟨[]⟩ := rfl

/-- `YF.twos (k + 1)` is `YF.cons .two (YF.twos k)`. -/
@[simp] theorem YF.twos_succ (k : ℕ) : YF.twos (k + 1) = YF.cons .two (YF.twos k) := rfl

/-- Length of `YF.twos k` is `k`. -/
@[simp] theorem YF.length_twos (k : ℕ) : (YF.twos k).length = k := by
  simp [YF.twos]

/-- Rank of `YF.twos k` is `2 * k`. -/
@[simp] theorem YF.rank_twos (k : ℕ) : (YF.twos k).rank = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]; omega

/-- The 1-indexed subword `v_{i:j} = v_i v_{i+1} ⋯ v_j` of `v : YF`, returning `⟨[]⟩` when `i = 0`
or `j < i`. -/
def YF.subword (v : YF) (i j : ℕ) : YF :=
  if i = 0 ∨ j < i then ⟨[]⟩ else ⟨(v.toList.take j).drop (i - 1)⟩

/-- Definitional unfolding of `YF.subword`. -/
lemma YF.subword_def (v : YF) (i j : ℕ) :
    v.subword i j = if i = 0 ∨ j < i then ⟨[]⟩ else ⟨(v.toList.take j).drop (i - 1)⟩ := rfl

/-- `v.subword 0 j` is empty. -/
@[simp] theorem YF.subword_zero_left (v : YF) (j : ℕ) : v.subword 0 j = ⟨[]⟩ := by
  simp [YF.subword]

/-- `v.subword i j` is empty whenever `j < i`. -/
@[simp] theorem YF.subword_of_lt (v : YF) {i j : ℕ} (h : j < i) : v.subword i j = ⟨[]⟩ := by
  simp [YF.subword, h]

/-- Prefix subword `v_{1:j}` equals `⟨v.toList.take j⟩`. -/
theorem YF.subword_one (v : YF) (j : ℕ) : v.subword 1 j = ⟨v.toList.take j⟩ := by
  rcases j with _ | j
  · simp [YF.subword]
  · simp [YF.subword]

/-- Suffix subword `v_{i+1:|v|}` equals `⟨v.toList.drop i⟩`. -/
theorem YF.subword_succ_length (v : YF) (i : ℕ) :
    v.subword (i + 1) v.length = ⟨v.toList.drop i⟩ := by
  by_cases hlt : v.length < i + 1
  · rw [v.subword_of_lt hlt]
    have hge : v.toList.length ≤ i := by rw [← YF.length_def]; omega
    exact YF.ext (List.drop_eq_nil_of_le hge).symm
  · have hcond : ¬(i + 1 = 0 ∨ v.length < i + 1) := by omega
    rw [YF.subword_def, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, YF.length_def,
      List.take_length, Nat.add_sub_cancel]

/-- Prefix `v_{1:|v|-1}` equals `⟨v.toList.dropLast⟩`. -/
theorem YF.subword_one_length_sub_one (v : YF) :
    v.subword 1 (v.length - 1) = ⟨v.toList.dropLast⟩ := by
  rw [YF.subword_one, YF.length_def, List.dropLast_eq_take]

/-- Suffix `v_{2:|v|}` equals `⟨v.toList.tail⟩`. -/
theorem YF.subword_two_length (v : YF) : v.subword 2 v.length = ⟨v.toList.tail⟩ := by
  simpa [List.drop_one] using v.subword_succ_length 1

/-- Number of occurrences of `1` in `v : YF`. -/
def YF.countOnes (v : YF) : ℕ := v.toList.count .one

/-- Definitional unfolding of `YF.countOnes`. -/
lemma YF.countOnes_def (v : YF) : v.countOnes = v.toList.count .one := rfl

/-- `YF.countOnes` of the empty word is `0`. -/
@[simp, grind =] theorem YF.countOnes_nil : (⟨[]⟩ : YF).countOnes = 0 := rfl

/-- `YF.countOnes` after prepending `YFLetter.one`. -/
@[simp, grind =] theorem YF.countOnes_cons_one (v : YF) :
    (YF.cons .one v).countOnes = v.countOnes + 1 := by
  simp [YF.countOnes]

/-- `YF.countOnes` after prepending `YFLetter.two`. -/
@[simp, grind =] theorem YF.countOnes_cons_two (v : YF) :
    (YF.cons .two v).countOnes = v.countOnes := by
  simp [YF.countOnes]

/-- `YF.ones k` contains exactly `k` ones. -/
@[simp] theorem YF.countOnes_ones (k : ℕ) : (YF.ones k).countOnes = k := by
  simp [YF.countOnes, YF.ones]

/-- Number of `1`s strictly to the left of the leftmost `2` in `v : YF` (or all `1`s if `v` has no
`2`). -/
def YF.onesLeftOfFirstTwo (v : YF) : ℕ :=
  (v.toList.take (v.toList.idxOf .two)).count .one

/-- Definitional unfolding of `YF.onesLeftOfFirstTwo`. -/
lemma YF.onesLeftOfFirstTwo_def (v : YF) :
    v.onesLeftOfFirstTwo = (v.toList.take (v.toList.idxOf .two)).count .one := rfl

/-- `onesLeftOfFirstTwo` of the empty word is `0`. -/
@[simp] theorem YF.onesLeftOfFirstTwo_nil : (⟨[]⟩ : YF).onesLeftOfFirstTwo = 0 := rfl

/-- `onesLeftOfFirstTwo` of a word starting with `2` is `0`. -/
@[simp, grind =] theorem YF.onesLeftOfFirstTwo_cons_two (w : YF) :
    (YF.cons .two w).onesLeftOfFirstTwo = 0 := by
  simp [YF.onesLeftOfFirstTwo, List.idxOf_cons_self]

/-- `onesLeftOfFirstTwo` after prepending `1` increments by `1`. -/
@[simp, grind =] theorem YF.onesLeftOfFirstTwo_cons_one (w : YF) :
    (YF.cons .one w).onesLeftOfFirstTwo = w.onesLeftOfFirstTwo + 1 := by
  have hidx : (YFLetter.one :: w.toList).idxOf .two = w.toList.idxOf .two + 1 := by
    rw [List.idxOf_cons_ne _ (by decide)]
  simp [YF.onesLeftOfFirstTwo, hidx]

/-- Combinatorial Fibonacci numbers `f_n = F_{n+1}` (`f_0 = 1`, `f_1 = 1`, `f_2 = 2`, ...). -/
def combFib (n : ℕ) : ℕ := Nat.fib (n + 1)

/-- Definitional unfolding of `combFib`. -/
lemma combFib_def (n : ℕ) : combFib n = Nat.fib (n + 1) := rfl

/-- `f_0 = 1`. -/
@[simp, grind =] theorem combFib_zero : combFib 0 = 1 := rfl

/-- `f_1 = 1`. -/
@[simp, grind =] theorem combFib_one : combFib 1 = 1 := rfl

/-- Fibonacci recurrence `f_{n+2} = f_{n+1} + f_n`. -/
theorem combFib_add_two (n : ℕ) : combFib (n + 2) = combFib (n + 1) + combFib n := by
  rw [combFib, combFib, combFib, Nat.fib_add_two, add_comm]

/-- The `r`-th rank slice `YF_r = {v : YF | v.rank = r}` of the Young-Fibonacci lattice. -/
def yfRank (r : ℕ) : Set YF := {v : YF | v.rank = r}

/-- Definitional unfolding of `yfRank`. -/
lemma yfRank_def (r : ℕ) : yfRank r = {v : YF | v.rank = r} := rfl

/-- Membership in `yfRank r` holds iff `v.rank = r`. -/
@[simp, grind =] theorem mem_yfRank_iff {r : ℕ} {v : YF} : v ∈ yfRank r ↔ v.rank = r := .rfl

/-- Embedding `w ↦ YF.cons a w` on `YF`. -/
def YF.consEmb (a : YFLetter) : YF ↪ YF :=
  ⟨YF.cons a, fun _ _ h ↦ (YF.cons_inj.mp h).2⟩

/-- Evaluation of `YF.consEmb`. -/
@[simp] theorem YF.consEmb_apply (a : YFLetter) (v : YF) : YF.consEmb a v = YF.cons a v := rfl

/-- Computable enumeration of `yfRank r` as a `Finset YF`. -/
def yfRankFinset : ℕ → Finset YF
  | 0 => {⟨[]⟩}
  | 1 => {⟨[.one]⟩}
  | r + 2 => (yfRankFinset (r + 1)).map (YF.consEmb .one) ∪ (yfRankFinset r).map (YF.consEmb .two)

/-- Membership in `yfRankFinset r` agrees with `v.rank = r`. -/
@[simp, grind =] theorem mem_yfRankFinset_iff {r : ℕ} {v : YF} :
    v ∈ yfRankFinset r ↔ v.rank = r := by
  induction r using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    match r with
    | 0 =>
      simp [yfRankFinset]
    | 1 =>
      rcases v with ⟨_ | ⟨a, _ | ⟨b, l⟩⟩⟩
      · simp [yfRankFinset, YF.ext_iff]
      · cases a <;> simp [yfRankFinset, YF.ext_iff]
      · have ha := a.val_pos
        have hb := b.val_pos
        have hrk : (⟨a :: b :: l⟩ : YF).rank ≥ 2 := by
          simp only [YF.rank_cons_mk]
          omega
        have hne : (⟨a :: b :: l⟩ : YF) ∉ yfRankFinset 1 := by
          simp [yfRankFinset, YF.ext_iff]
        exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
    | r + 2 =>
      simp only [yfRankFinset, Finset.mem_union, Finset.mem_map, YF.consEmb_apply]
      constructor
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · have hwr : w.rank = r + 1 := (ih (r + 1) (by omega)).mp hw
          rw [YF.rank_cons, YFLetter.val_one, hwr]; omega
        · have hwr : w.rank = r := (ih r (by omega)).mp hw
          rw [YF.rank_cons, YFLetter.val_two, hwr]; omega
      · intro hvr
        rcases v with ⟨_ | ⟨a, l⟩⟩
        · simp at hvr
        · cases a
          · left
            refine ⟨⟨l⟩, (ih (r + 1) (by omega)).mpr ?_, rfl⟩
            simp at hvr; omega
          · right
            refine ⟨⟨l⟩, (ih r (by omega)).mpr ?_, rfl⟩
            simp at hvr; omega

/-- Coercion of `yfRankFinset r` to `Set YF` equals `yfRank r`. -/
@[simp] theorem coe_yfRankFinset (r : ℕ) : (yfRankFinset r : Set YF) = yfRank r := by
  ext v; simp

/-- Every rank slice `yfRank r` is finite. -/
theorem finite_yfRank (r : ℕ) : (yfRank r).Finite :=
  coe_yfRankFinset r ▸ (yfRankFinset r).finite_toSet

/-- Cardinality of `yfRankFinset r` equals `combFib r`. -/
@[simp] theorem card_yfRankFinset (r : ℕ) : (yfRankFinset r).card = combFib r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => rfl
    | 1 => rfl
    | r + 2 =>
      rw [yfRankFinset, Finset.card_union_of_disjoint]
      · rw [Finset.card_map, Finset.card_map, ih (r + 1) (by omega), ih r (by omega),
          combFib_add_two]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨u, -, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨w, -, h⟩
        rw [YF.consEmb_apply, YF.consEmb_apply] at h
        exact absurd (YF.cons_inj.mp h.symm).1 (by decide)

/-- The `r`-th rank slice `yfRank r` has cardinality `combFib r`. -/
@[simp] theorem ncard_yfRank (r : ℕ) : (yfRank r).ncard = combFib r := by
  rw [← coe_yfRankFinset, Set.ncard_coe_finset, card_yfRankFinset]

/-- Explicit enumeration of `yfRankFinset 2 = {11, 2}`. -/
theorem yfRankFinset_two : yfRankFinset 2 = {⟨[.one, .one]⟩, ⟨[.two]⟩} := by decide

/-- Explicit enumeration of `yfRankFinset 3 = {111, 12, 21}`. -/
theorem yfRankFinset_three :
    yfRankFinset 3 = {⟨[.one, .one, .one]⟩, ⟨[.one, .two]⟩, ⟨[.two, .one]⟩} := by decide

end Papers.arxiv_2406_10927
