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

public import Papers.arxiv_2406_10927.UngarGame
public import PaperLib.Order.UpperLower.Covering
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.TypeTags
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.LocallyFinite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Shifted Staircase Posets and Binary Representations of Order Ideals

This module formalizes the `n`-th shifted staircase poset `\mathrm{SS}_n`, its distributive lattice
of order ideals `LowerSet (ShiftedStaircase n)` (`J(\mathrm{SS}_n)`), the canonical binary
representation bijection with length-`n` binary words `BinaryWord n`, the `directlyBelow` path-step
generator characterization, and the weighted rank formula `\rho(s)` from Section 4 of Yunseo Choi
and Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the Shifted Staircase Lattices"*
(`arXiv:2406.10927v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».ShiftedStaircase`: the shifted staircase poset `\mathrm{SS}_n` of
  lattice points `(i, j)` with `1 ≤ i ≤ j ≤ n` under componentwise order, together with `Fintype`
  and `GradeMinOrder ℕ (LowerSet (ShiftedStaircase n))` instances.
- `Papers.«arxiv-2406.10927».BinaryWord`, `Papers.«arxiv-2406.10927».binarySubword`,
  `Papers.«arxiv-2406.10927».directlyBelowCoord`, `Papers.«arxiv-2406.10927».directlyBelowPt`:
  length-`n` binary words, 1-indexed subwords `s_{i:j}`, and lattice coordinates directly below the
  `i`-th step of the boundary path.
- `Papers.«arxiv-2406.10927».toBinary`, `Papers.«arxiv-2406.10927».fromBinary`,
  `Papers.«arxiv-2406.10927».orderIdealEquivBinary`,
  `Papers.«arxiv-2406.10927».mem_fromBinary_iff_exists_directlyBelow`: the binary representation
  bijection between `LowerSet (ShiftedStaircase n)` and `BinaryWord n` and its generator
  characterization.
- `Papers.«arxiv-2406.10927».binaryRank`, `Papers.«arxiv-2406.10927».grade_eq_binaryRank`: weighted
  rank `\rho(s) = 1 \cdot s_{|s|} + 2 \cdot s_{|s|-1} + \cdots + |s| \cdot s_1` and agreement with
  order-ideal grade.

## Source correspondence

- `bjourdoc.tex`, Section 4 (`\label{proof2}`, lines 239–300,
  `\label{ss5}`): `\mathrm{SS}_n`, binary representations of order ideals, `directlyBelow`
  coordinates, path example `10100` on `\mathrm{SS}_5`, and weighted rank `\rho(s)`.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-! ### Shifted staircase poset `\mathrm{SS}_n` and lattice `J(\mathrm{SS}_n)` -/

/-- A point `(row, col)` of the `n`-th shifted staircase `\mathrm{SS}_n`, satisfying
`1 ≤ row ≤ col ≤ n`. -/
@[ext]
structure ShiftedStaircase (n : ℕ) : Type where
  /-- The 1-indexed row coordinate `i`. -/
  row : ℕ
  /-- The 1-indexed column coordinate `j`. -/
  col : ℕ
  /-- Positivity of the row coordinate (`1 ≤ i`). -/
  one_le_row : 1 ≤ row
  /-- Upper-triangular shifted-staircase bound (`i ≤ j`). -/
  row_le_col : row ≤ col
  /-- Upper bound on the column coordinate (`j ≤ n`). -/
  col_le : col ≤ n
  deriving DecidableEq

/-- Coordinate pair projection `(p.row, p.col)` on `ShiftedStaircase n`. -/
def ShiftedStaircase.toProd {n : ℕ} (p : ShiftedStaircase n) : ℕ × ℕ := (p.row, p.col)

/-- Definitional unfolding of `ShiftedStaircase.toProd`. -/
lemma ShiftedStaircase.toProd_def {n : ℕ} (p : ShiftedStaircase n) :
    p.toProd = (p.row, p.col) := rfl

@[simp, grind =]
theorem ShiftedStaircase.toProd_apply {n : ℕ} (p : ShiftedStaircase n) :
    p.toProd = (p.row, p.col) := rfl

/-- Coordinate projection `ShiftedStaircase.toProd` is injective. -/
theorem ShiftedStaircase.toProd_injective {n : ℕ} :
    Function.Injective (ShiftedStaircase.toProd (n := n)) := by
  intro p q h
  ext
  · exact (Prod.mk.inj h).1
  · exact (Prod.mk.inj h).2

/-- Componentwise partial order on `ShiftedStaircase n`: `p ≤ q ↔ p.row ≤ q.row ∧ p.col ≤ q.col`. -/
instance instPartialOrderShiftedStaircase (n : ℕ) : PartialOrder (ShiftedStaircase n) :=
  PartialOrder.lift ShiftedStaircase.toProd ShiftedStaircase.toProd_injective

@[simp, grind =]
theorem ShiftedStaircase.le_iff {n : ℕ} {p q : ShiftedStaircase n} :
    p ≤ q ↔ p.row ≤ q.row ∧ p.col ≤ q.col := .rfl

/-- Strict inequality characterization on `ShiftedStaircase n`. -/
theorem ShiftedStaircase.lt_iff {n : ℕ} {p q : ShiftedStaircase n} :
    p < q ↔ (p.row ≤ q.row ∧ p.col ≤ q.col) ∧ (p.row < q.row ∨ p.col < q.col) := by
  rw [lt_iff_le_and_ne, ShiftedStaircase.le_iff]
  refine and_congr_right fun ⟨_, _⟩ ↦ ?_
  rw [ne_eq, ShiftedStaircase.ext_iff]; omega

/-- Decidable `≤` on `ShiftedStaircase n`. -/
instance instDecidableLEShiftedStaircase (n : ℕ) :
    DecidableRel ((· ≤ ·) : ShiftedStaircase n → ShiftedStaircase n → Prop) :=
  fun p q ↦ inferInstanceAs (Decidable (p.row ≤ q.row ∧ p.col ≤ q.col))

/-- Decidable `<` on `ShiftedStaircase n`. -/
instance instDecidableLTShiftedStaircase (n : ℕ) :
    DecidableRel ((· < ·) : ShiftedStaircase n → ShiftedStaircase n → Prop) :=
  fun p q ↦ decidable_of_iff (p ≤ q ∧ ¬ q ≤ p) lt_iff_le_not_ge.symm

/-- Equivalence between `ShiftedStaircase n` and the filtered product finset
`((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun x ↦ x.1 ≤ x.2)`. -/
def shiftedStaircaseEquivFinset (n : ℕ) :
    ShiftedStaircase n ≃
      {x : ℕ × ℕ // x ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun x ↦ x.1 ≤ x.2} where
  toFun p := ⟨(p.row, p.col), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨p.one_le_row, p.row_le_col.trans p.col_le⟩,
      Finset.mem_Icc.mpr ⟨p.one_le_row.trans p.row_le_col, p.col_le⟩⟩, p.row_le_col⟩⟩
  invFun x :=
    have hx := Finset.mem_filter.mp x.2
    have hprod := Finset.mem_product.mp hx.1
    ⟨x.1.1, x.1.2, (Finset.mem_Icc.mp hprod.1).1, hx.2, (Finset.mem_Icc.mp hprod.2).2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

/-- Finite type instance on `ShiftedStaircase n`. -/
instance instFintypeShiftedStaircase (n : ℕ) : Fintype (ShiftedStaircase n) :=
  Fintype.ofEquiv _ (shiftedStaircaseEquivFinset n).symm

/-- `ShiftedStaircase 0` is empty. -/
instance instIsEmptyShiftedStaircaseZero : IsEmpty (ShiftedStaircase 0) :=
  ⟨fun p ↦ by linarith [p.one_le_row, p.row_le_col, p.col_le]⟩

/-- `LowerSet (ShiftedStaircase n)` is finite. -/
instance instFiniteLowerSetShiftedStaircase (n : ℕ) : Finite (LowerSet (ShiftedStaircase n)) :=
  Finite.of_injective SetLike.coe SetLike.coe_injective

/-- `<` on `LowerSet (ShiftedStaircase n)` is well-founded. -/
instance instWellFoundedLTLowerSetShiftedStaircase (n : ℕ) :
    WellFoundedLT (LowerSet (ShiftedStaircase n)) := Finite.to_wellFoundedLT

/-- `>` on `LowerSet (ShiftedStaircase n)` is well-founded. -/
instance instWellFoundedGTLowerSetShiftedStaircase (n : ℕ) :
    WellFoundedGT (LowerSet (ShiftedStaircase n)) := Finite.to_wellFoundedGT

/-- `LowerSet (ShiftedStaircase n)` is `ℕ`-graded by set cardinality
`grade ℕ v = (v : Set (ShiftedStaircase n)).ncard`. -/
noncomputable instance instGradeMinOrderLowerSetShiftedStaircase (n : ℕ) :
    GradeMinOrder ℕ (LowerSet (ShiftedStaircase n)) where
  grade v := (v : Set (ShiftedStaircase n)).ncard
  grade_strictMono _ _ huv := Set.ncard_lt_ncard huv (Set.toFinite _)
  covBy_grade u v huv := by
    obtain ⟨t, ht, rfl⟩ := LowerSet.covBy_iff.mp huv
    have hcard : (LowerSet.eraseMax v ht : Set (ShiftedStaircase n)).ncard + 1 =
        (v : Set (ShiftedStaircase n)).ncard := by
      rw [LowerSet.coe_eraseMax]; exact Set.ncard_sdiff_singleton_add_one ht.prop (Set.toFinite _)
    exact ⟨by omega, fun k hk₁ hk₂ ↦ by omega⟩
  isMin_grade v hv := by rw [hv.eq_bot, LowerSet.coe_bot, Set.ncard_empty]; exact isMin_bot

/-- The grade of an order ideal `v : LowerSet (ShiftedStaircase n)` equals `(v : Set _).ncard`. -/
@[simp, grind =]
theorem grade_lowerSet_shiftedStaircase {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    grade ℕ v = (v : Set (ShiftedStaircase n)).ncard := rfl

/-! ### Binary words, `directlyBelow`, binary representation bijection, and `binaryRank` -/

/-- A binary word of length `n`, represented as `{s : List Bool // s.length = n}` where `true`
denotes `1` and `false` denotes `0`. -/
abbrev BinaryWord (n : ℕ) : Type := {s : List Bool // s.length = n}

/-- Numeric value `0` or `1` of a bit `b : Bool`. -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

/-- Definitional unfolding of `bitNat`. -/
lemma bitNat_def (b : Bool) : bitNat b = if b then 1 else 0 := rfl

@[simp, grind =] theorem bitNat_false : bitNat false = 0 := rfl
@[simp, grind =] theorem bitNat_true : bitNat true = 1 := rfl

/-- Every bit has numeric value at most `1`. -/
theorem bitNat_le_one (b : Bool) : bitNat b ≤ 1 := by cases b <;> decide

/-- The 1-indexed subword `s_{i:j} = s_i s_{i+1} ⋯ s_j` of a binary string `s : List Bool`, equal
to `[]` when `i = 0` or `j < i`. -/
def binarySubword (s : List Bool) (i j : ℕ) : List Bool :=
  if i = 0 ∨ j < i then [] else (s.take j).drop (i - 1)

/-- Definitional unfolding of `binarySubword`. -/
lemma binarySubword_def (s : List Bool) (i j : ℕ) :
    binarySubword s i j = if i = 0 ∨ j < i then [] else (s.take j).drop (i - 1) := rfl

@[simp, grind =]
theorem binarySubword_of_gt (s : List Bool) {i j : ℕ} (h : j < i) :
    binarySubword s i j = [] := by
  rw [binarySubword_def]; split_ifs with hc; · rfl
  · exact absurd (.inr h) hc

/-- For any binary string `s`, the prefix `s_{1:|s|-1}` equals `s.dropLast`. -/
@[simp, grind =]
theorem binarySubword_one_pred_length (s : List Bool) :
    binarySubword s 1 (s.length - 1) = s.dropLast := by
  rcases s with _ | ⟨b, s'⟩
  · rfl
  · simp [binarySubword_def, List.dropLast_eq_take]

/-- The lattice coordinates `(\sum_{j=1}^i s_j, |s| - i + \sum_{j=1}^i s_j)` directly below the
`i`-th step of the path with binary representation `s`. -/
def directlyBelowCoord (s : List Bool) (i : ℕ) : ℕ × ℕ :=
  let ones := ((s.take i).map bitNat).sum
  (ones, s.length - i + ones)

/-- Definitional unfolding of `directlyBelowCoord`. -/
lemma directlyBelowCoord_def (s : List Bool) (i : ℕ) :
    directlyBelowCoord s i =
      (((s.take i).map bitNat).sum, s.length - i + ((s.take i).map bitNat).sum) := rfl

/-- Benchmark check: `(2, 4)` is directly below the 3rd step of `10100`. -/
theorem directlyBelowCoord_example :
    directlyBelowCoord [true, false, true, false, false] 3 = (2, 4) := rfl

private lemma sum_map_bitNat_le_length (l : List Bool) :
    (l.map bitNat).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hb := bitNat_le_one b
    omega

private lemma one_le_sum_take_bitNat {s : List Bool} {i : ℕ} (hi : 1 ≤ i)
    (hs : s[i - 1]? = some true) : 1 ≤ ((s.take i).map bitNat).sum := by
  have hlt : i - 1 < s.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs
    cases hs
  have hmem : true ∈ s.take i := by
    rw [List.mem_take_iff_getElem]
    exact ⟨i - 1, by omega, Option.some.inj (hs.symm.trans (List.getElem?_eq_getElem hlt)).symm⟩
  have hmem1 : (1 : ℕ) ∈ (s.take i).map bitNat := List.mem_map.mpr ⟨true, hmem, rfl⟩
  exact le_trans (by decide : 1 ≤ 1) (List.le_sum_of_mem hmem1)

/-- Coordinate bounds showing `directlyBelowCoord s i` lies in `\mathrm{SS}_n` when `s_i = 1`. -/
theorem directlyBelowCoord_bounds {s : List Bool} {n i : ℕ} (hlen : s.length = n)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) (hs : s[i - 1]? = some true) :
    1 ≤ (directlyBelowCoord s i).1 ∧
      (directlyBelowCoord s i).1 ≤ (directlyBelowCoord s i).2 ∧
      (directlyBelowCoord s i).2 ≤ n := by
  rw [directlyBelowCoord_def]
  have h1 : 1 ≤ ((s.take i).map bitNat).sum := one_le_sum_take_bitNat hi₁ hs
  have h2 : ((s.take i).map bitNat).sum ≤ i := by
    have := sum_map_bitNat_le_length (s.take i)
    have htl : (s.take i).length = i := List.length_take_of_le (hlen ▸ hi₂)
    omega
  refine ⟨h1, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The point of `ShiftedStaircase n` directly below the `i`-th step of `s` when `s.length = n`,
`1 ≤ i ≤ n`, and `s[i - 1]? = some true`. -/
def directlyBelowPt {n : ℕ} (s : List Bool) (hlen : s.length = n) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) (hs : s[i - 1]? = some true) : ShiftedStaircase n :=
  let hb := directlyBelowCoord_bounds hlen hi₁ hi₂ hs
  ⟨(directlyBelowCoord s i).1, (directlyBelowCoord s i).2, hb.1, hb.2.1, hb.2.2⟩

@[simp, grind =]
theorem directlyBelowPt_row {n : ℕ} (s : List Bool) (hlen : s.length = n) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) (hs : s[i - 1]? = some true) :
    (directlyBelowPt s hlen hi₁ hi₂ hs).row = (directlyBelowCoord s i).1 := rfl

@[simp, grind =]
theorem directlyBelowPt_col {n : ℕ} (s : List Bool) (hlen : s.length = n) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) (hs : s[i - 1]? = some true) :
    (directlyBelowPt s hlen hi₁ hi₂ hs).col = (directlyBelowCoord s i).2 := rfl

/-- The top-right corner `(1, n + 1)` of `ShiftedStaircase (n + 1)`. -/
def cornerPt (n : ℕ) : ShiftedStaircase (n + 1) :=
  ⟨1, n + 1, le_rfl, Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero n), le_rfl⟩

/-- Inclusion of `ShiftedStaircase n` into `ShiftedStaircase (n + 1)` via `(i, j) ↦ (i, j)`. -/
def castSuccPt {n : ℕ} (p : ShiftedStaircase n) : ShiftedStaircase (n + 1) :=
  ⟨p.row, p.col, p.one_le_row, p.row_le_col, Nat.le_succ_of_le p.col_le⟩

@[simp] theorem castSuccPt_row {n : ℕ} (p : ShiftedStaircase n) : (castSuccPt p).row = p.row := rfl
@[simp] theorem castSuccPt_col {n : ℕ} (p : ShiftedStaircase n) : (castSuccPt p).col = p.col := rfl

/-- Diagonal shift of `ShiftedStaircase n` into `ShiftedStaircase (n + 1)` via
`(i, j) ↦ (i + 1, j + 1)`. -/
def shiftSuccPt {n : ℕ} (p : ShiftedStaircase n) : ShiftedStaircase (n + 1) :=
  ⟨p.row + 1, p.col + 1, Nat.le_add_left 1 p.row, Nat.add_le_add_right p.row_le_col 1,
    Nat.add_le_add_right p.col_le 1⟩

@[simp]
theorem shiftSuccPt_row {n : ℕ} (p : ShiftedStaircase n) : (shiftSuccPt p).row = p.row + 1 := rfl
@[simp]
theorem shiftSuccPt_col {n : ℕ} (p : ShiftedStaircase n) : (shiftSuccPt p).col = p.col + 1 := rfl

/-- Restriction of an order ideal `v : LowerSet (ShiftedStaircase (n + 1))` along `castSuccPt`. -/
def restrictFalse {n : ℕ} (v : LowerSet (ShiftedStaircase (n + 1))) :
    LowerSet (ShiftedStaircase n) where
  carrier := {p | castSuccPt p ∈ v}
  lower' p q hpq hp := by
    rw [ShiftedStaircase.le_iff] at hpq
    exact v.lower (b := castSuccPt q) (a := castSuccPt p)
      (ShiftedStaircase.le_iff.mpr ⟨hpq.1, hpq.2⟩) hp

/-- Restriction of an order ideal `v : LowerSet (ShiftedStaircase (n + 1))` along `shiftSuccPt`. -/
def restrictTrue {n : ℕ} (v : LowerSet (ShiftedStaircase (n + 1))) :
    LowerSet (ShiftedStaircase n) where
  carrier := {p | shiftSuccPt p ∈ v}
  lower' p q hpq hp := by
    rw [ShiftedStaircase.le_iff] at hpq
    exact v.lower (b := shiftSuccPt q) (a := shiftSuccPt p) (ShiftedStaircase.le_iff.mpr
      ⟨Nat.add_le_add_right hpq.1 1, Nat.add_le_add_right hpq.2 1⟩) hp

/-- Extension of an order ideal `v : LowerSet (ShiftedStaircase n)` to `ShiftedStaircase (n + 1)`
corresponding to prepending `0` (`false`). -/
def extendFalse {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    LowerSet (ShiftedStaircase (n + 1)) where
  carrier := {p | ∃ h : p.col ≤ n, ⟨p.row, p.col, p.one_le_row, p.row_le_col, h⟩ ∈ v}
  lower' p q hpq := by
    rw [ShiftedStaircase.le_iff] at hpq
    rintro ⟨hpn, hpv⟩
    have hqn : q.col ≤ n := hpq.2.trans hpn
    exact ⟨hqn, v.lower (ShiftedStaircase.le_iff.mpr hpq) hpv⟩

/-- Extension of an order ideal `v : LowerSet (ShiftedStaircase n)` to `ShiftedStaircase (n + 1)`
corresponding to prepending `1` (`true`). -/
def extendTrue {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    LowerSet (ShiftedStaircase (n + 1)) where
  carrier := {p | p.row = 1 ∨ ∃ h : 2 ≤ p.row,
    ⟨p.row - 1, p.col - 1, by omega, by have := p.row_le_col; omega,
      by have := p.row_le_col; have := p.col_le; omega⟩ ∈ v}
  lower' p q hpq := by
    rw [ShiftedStaircase.le_iff] at hpq
    rintro (hp1 | ⟨hp2, hpv⟩)
    · have hq1 : q.row = 1 := by have := q.one_le_row; have := hpq.1; omega
      exact .inl hq1
    · rcases eq_or_ne q.row 1 with hq1 | hq1
      · exact .inl hq1
      · have hq2 : 2 ≤ q.row := by have := q.one_le_row; omega
        refine .inr ⟨hq2, v.lower (ShiftedStaircase.le_iff.mpr ⟨?_, ?_⟩) hpv⟩
        · dsimp; have := hpq.1; omega
        · dsimp; have := hpq.2; omega

/-- Recursive map sending an order ideal `v : LowerSet (ShiftedStaircase n)` to its length-`n`
binary representation `toBinary v : List Bool`. -/
noncomputable def toBinary : {n : ℕ} → LowerSet (ShiftedStaircase n) → List Bool
  | 0, _ => []
  | n + 1, v =>
    let _ : Decidable (cornerPt n ∈ v) := Classical.propDecidable _
    if cornerPt n ∈ v then true :: toBinary (restrictTrue v)
    else false :: toBinary (restrictFalse v)

@[simp, grind =]
theorem toBinary_zero (v : LowerSet (ShiftedStaircase 0)) : toBinary v = [] := rfl

/-- Recursive unfolding of `toBinary` on `ShiftedStaircase (n + 1)`. -/
theorem toBinary_succ {n : ℕ} (v : LowerSet (ShiftedStaircase (n + 1))) :
    toBinary v =
      @ite _ (cornerPt n ∈ v) (Classical.propDecidable _)
        (true :: toBinary (restrictTrue v)) (false :: toBinary (restrictFalse v)) := rfl

@[simp, grind =]
theorem length_toBinary {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    (toBinary v).length = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [toBinary_succ]
    split_ifs <;> simp [ih]

/-- Inverse map reconstructing an order ideal of `ShiftedStaircase s.length` from a binary string
`s : List Bool`. -/
def fromBinaryList : (s : List Bool) → LowerSet (ShiftedStaircase s.length)
  | [] => ⊥
  | false :: s => extendFalse (fromBinaryList s)
  | true :: s => extendTrue (fromBinaryList s)

@[simp, grind =]
theorem fromBinaryList_nil : fromBinaryList [] = ⊥ := rfl

@[simp, grind =]
theorem fromBinaryList_cons_false (s : List Bool) :
    fromBinaryList (false :: s) = extendFalse (fromBinaryList s) := rfl

@[simp, grind =]
theorem fromBinaryList_cons_true (s : List Bool) :
    fromBinaryList (true :: s) = extendTrue (fromBinaryList s) := rfl

/-- Order ideal of `ShiftedStaircase n` associated to a length-`n` binary word `BinaryWord n`. -/
def fromBinary {n : ℕ} (w : BinaryWord n) : LowerSet (ShiftedStaircase n) :=
  w.2 ▸ fromBinaryList w.1

private lemma cornerPt_notMem_extendFalse {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    cornerPt n ∉ extendFalse v := by rintro ⟨h, -⟩; change n + 1 ≤ n at h; omega

private lemma cornerPt_mem_extendTrue {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    cornerPt n ∈ extendTrue v := .inl rfl

private lemma restrictFalse_extendFalse {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    restrictFalse (extendFalse v) = v := by
  ext p; exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨p.col_le, hp⟩⟩

private lemma restrictTrue_extendTrue {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    restrictTrue (extendTrue v) = v := by
  ext p; change (p.row + 1 = 1 ∨ _) ↔ p ∈ v
  refine ⟨?_, fun hp ↦ .inr ⟨by dsimp [shiftSuccPt]; have := p.one_le_row; omega, hp⟩⟩
  rintro (h | ⟨_, hp⟩); · have := p.one_le_row; omega
  · exact hp

private lemma extendFalse_restrictFalse {n : ℕ} {v : LowerSet (ShiftedStaircase (n + 1))}
    (hc : cornerPt n ∉ v) : extendFalse (restrictFalse v) = v := by
  ext p
  change (∃ h : p.col ≤ n, castSuccPt ⟨p.row, p.col, p.one_le_row, p.row_le_col, h⟩ ∈ v) ↔ p ∈ v
  refine ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨?_, hp⟩⟩
  by_contra hgt
  exact hc (v.lower (ShiftedStaircase.le_iff.mpr
    ⟨p.one_le_row, by have := p.col_le; change n + 1 ≤ p.col; omega⟩) hp)

private lemma extendTrue_restrictTrue {n : ℕ} {v : LowerSet (ShiftedStaircase (n + 1))}
    (hc : cornerPt n ∈ v) : extendTrue (restrictTrue v) = v := by
  ext p
  change (p.row = 1 ∨ ∃ h : 2 ≤ p.row, shiftSuccPt ⟨p.row - 1, p.col - 1, _, _, _⟩ ∈ v) ↔ p ∈ v
  constructor
  · rintro (hp1 | ⟨hp2, hp⟩)
    · exact v.lower (ShiftedStaircase.le_iff.mpr ⟨by change p.row ≤ 1; omega, p.col_le⟩) hc
    · rwa [show shiftSuccPt ⟨p.row - 1, p.col - 1, by omega, by have := p.row_le_col; omega,
        by have := p.row_le_col; have := p.col_le; omega⟩ = p by
        ext <;> (dsimp [shiftSuccPt]; have := p.row_le_col; omega)] at hp
  · intro hp
    rcases eq_or_ne p.row 1 with hp1 | hp1
    · exact .inl hp1
    · have hp2 : 2 ≤ p.row := by have := p.one_le_row; omega
      refine .inr ⟨hp2, ?_⟩
      rwa [show shiftSuccPt ⟨p.row - 1, p.col - 1, by omega, by have := p.row_le_col; omega,
        by have := p.row_le_col; have := p.col_le; omega⟩ = p by
        ext <;> (dsimp [shiftSuccPt]; have := p.row_le_col; omega)]

/-- Unfolding `fromBinary` after prepending `false`. -/
theorem fromBinary_cons_false {n : ℕ} (s : List Bool) (hs : (false :: s).length = n + 1) :
    fromBinary ⟨false :: s, hs⟩ = extendFalse (fromBinary ⟨s, Nat.succ.inj hs⟩) := by
  have hs' : s.length = n := Nat.succ.inj hs; subst hs'; rfl

/-- Unfolding `fromBinary` after prepending `true`. -/
theorem fromBinary_cons_true {n : ℕ} (s : List Bool) (hs : (true :: s).length = n + 1) :
    fromBinary ⟨true :: s, hs⟩ = extendTrue (fromBinary ⟨s, Nat.succ.inj hs⟩) := by
  have hs' : s.length = n := Nat.succ.inj hs; subst hs'; rfl

/-- Left inverse law `fromBinary (toBinary v) = v`. -/
theorem fromBinary_toBinary {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    fromBinary ⟨toBinary v, length_toBinary v⟩ = v := by
  induction n with
  | zero => ext p; exact isEmptyElim p
  | succ n ih =>
    by_cases hc : cornerPt n ∈ v
    · have h1 : (⟨toBinary v, length_toBinary v⟩ : BinaryWord (n + 1)) =
          ⟨true :: toBinary (restrictTrue v), by simp⟩ := Subtype.ext (by simp [toBinary_succ, hc])
      rw [h1, fromBinary_cons_true, ih, extendTrue_restrictTrue hc]
    · have h1 : (⟨toBinary v, length_toBinary v⟩ : BinaryWord (n + 1)) =
          ⟨false :: toBinary (restrictFalse v), by simp⟩ :=
        Subtype.ext (by simp [toBinary_succ, hc])
      rw [h1, fromBinary_cons_false, ih, extendFalse_restrictFalse hc]

@[simp, grind =]
theorem toBinary_fromBinaryList (s : List Bool) : toBinary (fromBinaryList s) = s := by
  induction s with
  | nil => simp
  | cons b s ih =>
    cases b <;> simp only [fromBinaryList_cons_false, fromBinaryList_cons_true, toBinary_succ]
    · split_ifs with h
      · exact absurd h (cornerPt_notMem_extendFalse _)
      · rw [restrictFalse_extendFalse, ih]
    · split_ifs with h
      · rw [restrictTrue_extendTrue, ih]
      · exact absurd (cornerPt_mem_extendTrue _) h

@[simp, grind =]
theorem toBinary_fromBinary {n : ℕ} (w : BinaryWord n) : toBinary (fromBinary w) = w.1 := by
  rcases w with ⟨s, rfl⟩; exact toBinary_fromBinaryList s

/-- The canonical bijection between order ideals `LowerSet (ShiftedStaircase n)`
(`J(\mathrm{SS}_n)`) and length-`n` binary words `BinaryWord n`. -/
noncomputable def orderIdealEquivBinary (n : ℕ) :
    LowerSet (ShiftedStaircase n) ≃ BinaryWord n where
  toFun v := ⟨toBinary v, length_toBinary v⟩
  invFun := fromBinary
  left_inv := fromBinary_toBinary
  right_inv w := Subtype.ext (toBinary_fromBinary w)

@[simp, grind =]
theorem orderIdealEquivBinary_apply {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    (orderIdealEquivBinary n v).1 = toBinary v := rfl

@[simp, grind =]
theorem orderIdealEquivBinary_symm_apply {n : ℕ} (w : BinaryWord n) :
    (orderIdealEquivBinary n).symm w = fromBinary w := rfl

/-- `toBinary` is injective on `LowerSet (ShiftedStaircase n)`. -/
theorem toBinary_injective {n : ℕ} : Function.Injective (toBinary (n := n)) :=
  fun _ _ h ↦ (orderIdealEquivBinary n).injective (Subtype.ext h)

@[simp, grind =]
theorem toBinary_bot (n : ℕ) :
    toBinary (⊥ : LowerSet (ShiftedStaircase n)) = List.replicate n false := by
  have hbot : ∀ m, fromBinary ⟨List.replicate m false, List.length_replicate⟩ =
      (⊥ : LowerSet (ShiftedStaircase m)) := fun m ↦ by
    induction m with
    | zero => ext p; exact isEmptyElim p
    | succ m ih =>
      rw [show (⟨List.replicate (m + 1) false, List.length_replicate⟩ : BinaryWord (m + 1)) =
        ⟨false :: List.replicate m false, by simp⟩ from rfl, fromBinary_cons_false, ih]
      ext p; simp [extendFalse]
  rw [← hbot n, toBinary_fromBinary]

@[simp, grind =]
theorem toBinary_top (n : ℕ) :
    toBinary (⊤ : LowerSet (ShiftedStaircase n)) = List.replicate n true := by
  have htop : ∀ m, fromBinary ⟨List.replicate m true, List.length_replicate⟩ =
      (⊤ : LowerSet (ShiftedStaircase m)) := fun m ↦ by
    induction m with
    | zero => ext p; exact isEmptyElim p
    | succ m ih =>
      rw [show (⟨List.replicate (m + 1) true, List.length_replicate⟩ : BinaryWord (m + 1)) =
        ⟨true :: List.replicate m true, by simp⟩ from rfl, fromBinary_cons_true, ih]
      ext p
      change (p.row = 1 ∨ _) ↔ True
      simp only [iff_true]
      rcases eq_or_ne p.row 1 with hp1 | hp1
      · exact .inl hp1
      · exact .inr ⟨by have := p.one_le_row; omega, trivial⟩
  rw [← htop n, toBinary_fromBinary]

/-- `directlyBelowCoord` under prepending `false`. -/
theorem directlyBelowCoord_cons_false (s : List Bool) (k : ℕ) :
    directlyBelowCoord (false :: s) (k + 1) = directlyBelowCoord s k := by
  simp [directlyBelowCoord_def, Nat.succ_sub_succ]

/-- `directlyBelowCoord` under prepending `true`. -/
theorem directlyBelowCoord_cons_true (s : List Bool) (k : ℕ) :
    directlyBelowCoord (true :: s) (k + 1) =
      ((directlyBelowCoord s k).1 + 1, (directlyBelowCoord s k).2 + 1) := by
  simp only [directlyBelowCoord_def, List.take_succ_cons, List.map_cons, bitNat_true, List.sum_cons,
    List.length_cons, Nat.succ_sub_succ]
  ext <;> dsimp <;> omega

/-- Membership in `fromBinaryList s` holds iff the lattice point lies below the `directlyBelowPt`
of some `'1'` step of `s`. -/
theorem mem_fromBinaryList_iff_exists_directlyBelow (s : List Bool)
    (p : ShiftedStaircase s.length) :
    p ∈ fromBinaryList s ↔
      ∃ (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i ≤ s.length) (hs : s[i - 1]? = some true),
        p ≤ directlyBelowPt s rfl hi₁ hi₂ hs := by
  induction s with
  | nil => exact absurd (p.one_le_row.trans (p.row_le_col.trans p.col_le)) (by decide)
  | cons b s ih =>
    cases b
    · rw [fromBinaryList_cons_false]
      change (∃ h : p.col ≤ s.length, _) ↔ _
      constructor
      · rintro ⟨hcol, hp⟩
        obtain ⟨k, hk₁, hk₂, hsk, hple⟩ := (ih _).mp hp
        have hs' : (false :: s)[k + 1 - 1]? = some true := by
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, List.getElem?_cons_succ]; exact hsk
        refine ⟨k + 1, by omega, by simp; omega, hs', ?_⟩
        rw [ShiftedStaircase.le_iff] at hple ⊢
        simpa [directlyBelowCoord_cons_false s k] using hple
      · rintro ⟨i, hi₁, hi₂, hsi, hple⟩
        rcases eq_or_ne i 1 with rfl | hi_ne
        · simp at hsi
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          have hk₁ : 1 ≤ k := by omega
          have hk₂ : k ≤ s.length := by simp at hi₂; omega
          have hsk : s[k - 1]? = some true := by
            rwa [show k + 1 - 1 = (k - 1) + 1 by omega, List.getElem?_cons_succ] at hsi
          have hple' : p.row ≤ (directlyBelowCoord s k).1 ∧ p.col ≤ (directlyBelowCoord s k).2 := by
            rw [ShiftedStaircase.le_iff] at hple
            simpa [directlyBelowCoord_cons_false s k] using hple
          exact ⟨hple'.2.trans (directlyBelowCoord_bounds rfl hk₁ hk₂ hsk).2.2,
            (ih _).mpr ⟨k, hk₁, hk₂, hsk, ShiftedStaircase.le_iff.mpr hple'⟩⟩
    · rw [fromBinaryList_cons_true]
      change (p.row = 1 ∨ ∃ h : 2 ≤ p.row, _) ↔ _
      constructor
      · rintro (hp1 | ⟨hp2, hp⟩)
        · refine ⟨1, le_rfl, by simp, rfl, ShiftedStaircase.le_iff.mpr ?_⟩
          have h1 : directlyBelowCoord (true :: s) 1 = (1, s.length + 1) := by
            simp [directlyBelowCoord_def]
          rw [directlyBelowPt_row, directlyBelowPt_col, h1]
          exact ⟨hp1.le, p.col_le⟩
        · obtain ⟨k, hk₁, hk₂, hsk, hple⟩ := (ih _).mp hp
          have hs' : (true :: s)[k + 1 - 1]? = some true := by
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, List.getElem?_cons_succ]; exact hsk
          refine ⟨k + 1, by omega, by simp; omega, hs', ?_⟩
          rw [ShiftedStaircase.le_iff] at hple ⊢
          rw [directlyBelowPt_row, directlyBelowPt_col, directlyBelowCoord_cons_true s k]
          dsimp at hple ⊢; omega
      · rintro ⟨i, hi₁, hi₂, hsi, hple⟩
        rcases eq_or_ne p.row 1 with hp1 | hp_ne
        · exact .inl hp1
        · have hp2 : 2 ≤ p.row := by have := p.one_le_row; omega
          rcases eq_or_ne i 1 with rfl | hi_ne
          · rw [ShiftedStaircase.le_iff] at hple
            have h1 : (directlyBelowCoord (true :: s) 1).1 = 1 := rfl
            rw [directlyBelowPt_row, h1] at hple; omega
          · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
            have hsk : s[k - 1]? = some true := by
              rwa [show k + 1 - 1 = (k - 1) + 1 by omega, List.getElem?_cons_succ] at hsi
            refine .inr ⟨hp2, (ih _).mpr ⟨k, by omega, by simp at hi₂; omega, hsk, ?_⟩⟩
            rw [ShiftedStaircase.le_iff] at hple ⊢
            rw [directlyBelowPt_row, directlyBelowPt_col, directlyBelowCoord_cons_true s k] at hple
            dsimp at hple ⊢; omega

/-- Membership in `fromBinary w` holds iff the lattice point lies below the `directlyBelowPt`
of some `'1'` step of `w.1`. -/
theorem mem_fromBinary_iff_exists_directlyBelow {n : ℕ} (w : BinaryWord n)
    (p : ShiftedStaircase n) :
    p ∈ fromBinary w ↔
      ∃ (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) (hs : w.1[i - 1]? = some true),
        p ≤ directlyBelowPt w.1 w.2 hi₁ hi₂ hs := by
  rcases w with ⟨s, rfl⟩; exact mem_fromBinaryList_iff_exists_directlyBelow s p

/-- Benchmark check on `\mathrm{SS}_5`: the order ideal with binary representation `10100`
consists of the `8` points `(1, 1..5)` and `(2, 2..4)` lying below `(1, 5)` and `(2, 4)`. -/
theorem mem_fromBinary_ss5_example (p : ShiftedStaircase 5) :
    p ∈ fromBinary ⟨[true, false, true, false, false], rfl⟩ ↔
      p.row = 1 ∨ (p.row = 2 ∧ p.col ≤ 4) := by
  rw [mem_fromBinary_iff_exists_directlyBelow]
  have hr1 := p.one_le_row
  have hrc := p.row_le_col
  have hc5 := p.col_le
  constructor
  · rintro ⟨i, hi1, hi5, hsi, hle⟩
    have hi5' : i ≤ 5 := hi5
    rw [ShiftedStaircase.le_iff, directlyBelowPt_row, directlyBelowPt_col] at hle
    obtain rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    · have h1 : directlyBelowCoord [true, false, true, false, false] 1 = (1, 5) := rfl
      rw [h1] at hle; exact .inl (by dsimp at hle; omega)
    · simp at hsi
    · rw [directlyBelowCoord_example] at hle
      dsimp at hle
      rcases eq_or_ne p.row 1 with hp1 | hp1
      · exact .inl hp1
      · exact .inr ⟨by omega, by omega⟩
    · simp at hsi
    · simp at hsi
  · rintro (hp1 | ⟨hp2, hc4⟩)
    · refine ⟨1, le_rfl, by decide, rfl, ShiftedStaircase.le_iff.mpr ?_⟩
      have h1 : directlyBelowCoord [true, false, true, false, false] 1 = (1, 5) := rfl
      rw [directlyBelowPt_row, directlyBelowPt_col, h1]; exact ⟨hp1.le, hc5⟩
    · refine ⟨3, by decide, by decide, rfl, ShiftedStaircase.le_iff.mpr ?_⟩
      rw [directlyBelowPt_row, directlyBelowPt_col, directlyBelowCoord_example]
      exact ⟨hp2.le, hc4⟩

/-- Weighted rank `\rho(s) = 1 \cdot s_{|s|} + 2 \cdot s_{|s|-1} + \cdots + |s| \cdot s_1` of a
binary string `s : List Bool`. -/
def binaryRank : List Bool → ℕ
  | [] => 0
  | b :: s => (s.length + 1) * bitNat b + binaryRank s

/-- Definitional unfolding of `binaryRank` on `[]`. -/
@[simp, grind =] theorem binaryRank_nil : binaryRank [] = 0 := rfl

/-- Definitional unfolding of `binaryRank` on `b :: s`. -/
@[simp, grind =]
theorem binaryRank_cons (b : Bool) (s : List Bool) :
    binaryRank (b :: s) = (s.length + 1) * bitNat b + binaryRank s := rfl

/-- Benchmark check: the rank of `1010` is `6`. -/
theorem binaryRank_example : binaryRank [true, false, true, false] = 6 := rfl

/-- Summation formula `\rho(s) = \sum_{k=1}^{|s|} (|s| + 1 - k) \cdot s_k` for `binaryRank`. -/
theorem binaryRank_eq_sum (s : List Bool) :
    binaryRank s =
      ∑ k ∈ Finset.Icc 1 s.length, (s.length + 1 - k) * bitNat (s[k - 1]?.getD false) := by
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [binaryRank_cons, ih, List.length_cons]
    have hsplit : Finset.Icc 1 (s.length + 1) =
        insert 1 ((Finset.Icc 1 s.length).map ⟨(· + 1), add_left_injective 1⟩) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hx ↦ if h1 : x = 1 then .inl h1 else .inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
        by rintro (rfl | ⟨y, hy, rfl⟩) <;> omega⟩
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some, show s.length + 1 + 1 - 1 = s.length + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, List.getElem?_cons_succ]
    congr 1; omega

private lemma ncard_extendFalse {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    (extendFalse v : Set (ShiftedStaircase (n + 1))).ncard =
      (v : Set (ShiftedStaircase n)).ncard := by
  have himg : (extendFalse v : Set (ShiftedStaircase (n + 1))) = castSuccPt '' (v : Set _) := by
    ext p
    change (∃ h : p.col ≤ n, _) ↔ ∃ q ∈ v, castSuccPt q = p
    exact ⟨fun ⟨hcol, hp⟩ ↦ ⟨⟨p.row, p.col, p.one_le_row, p.row_le_col, hcol⟩, hp, by ext <;> rfl⟩,
      fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.col_le, hq⟩⟩
  rw [himg]
  refine Set.ncard_image_of_injective _ fun p q h ↦ ?_
  ext
  · simpa using congrArg ShiftedStaircase.row h
  · simpa using congrArg ShiftedStaircase.col h

private lemma ncard_extendTrue {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    (extendTrue v : Set (ShiftedStaircase (n + 1))).ncard =
      (n + 1) + (v : Set (ShiftedStaircase n)).ncard := by
  let rowOne : Set (ShiftedStaircase (n + 1)) := {p | p.row = 1}
  let shifted : Set (ShiftedStaircase (n + 1)) := shiftSuccPt '' (v : Set (ShiftedStaircase n))
  have hunion : (extendTrue v : Set (ShiftedStaircase (n + 1))) = rowOne ∪ shifted := by
    ext p
    change (p.row = 1 ∨ ∃ h : 2 ≤ p.row, _) ↔ p.row = 1 ∨ ∃ q ∈ v, shiftSuccPt q = p
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨hp2, hp⟩
      refine ⟨⟨p.row - 1, p.col - 1, by omega, by have := p.row_le_col; omega,
        by have := p.row_le_col; have := p.col_le; omega⟩, hp, ?_⟩
      ext <;> (dsimp [shiftSuccPt]; have := p.row_le_col; omega)
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by dsimp [shiftSuccPt]; have := q.one_le_row; omega, hq⟩
  have hdisj : Disjoint rowOne shifted := by
    refine Set.disjoint_left.mpr ?_
    rintro p hp1 ⟨q, -, rfl⟩
    change q.row + 1 = 1 at hp1; have := q.one_le_row; omega
  have hrow_card : rowOne.ncard = n + 1 := by
    have hcol_img : ShiftedStaircase.col '' rowOne = (Finset.Icc 1 (n + 1) : Set ℕ) := by
      ext c
      simp only [rowOne, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
      constructor
      · rintro ⟨p, hp1, rfl⟩; exact ⟨p.one_le_row.trans p.row_le_col, p.col_le⟩
      · rintro ⟨hc1, hc2⟩; exact ⟨⟨1, c, le_rfl, hc1, hc2⟩, rfl, rfl⟩
    have hinj : Set.InjOn ShiftedStaircase.col rowOne := fun p₁ hp₁ p₂ hp₂ hcol ↦ by
      ext
      · exact hp₁.trans hp₂.symm
      · exact hcol
    let e : rowOne ≃ (ShiftedStaircase.col '' rowOne) := Set.BijOn.equiv ShiftedStaircase.col
      ⟨fun p hp ↦ ⟨p, hp, rfl⟩, hinj, fun _ hc ↦ hc⟩
    have heq : rowOne.ncard = (ShiftedStaircase.col '' rowOne).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e]
    rw [heq, hcol_img, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hshift_card : shifted.ncard = (v : Set (ShiftedStaircase n)).ncard :=
    Set.ncard_image_of_injective _ fun p q h ↦ by
      ext
      · have := congrArg ShiftedStaircase.row h; dsimp [shiftSuccPt] at this; omega
      · have := congrArg ShiftedStaircase.col h; dsimp [shiftSuccPt] at this; omega
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hrow_card, hshift_card]

/-- Cardinality of `fromBinaryList s` equals `binaryRank s`. -/
theorem ncard_fromBinaryList (s : List Bool) :
    (fromBinaryList s : Set (ShiftedStaircase s.length)).ncard = binaryRank s := by
  induction s with
  | nil => rw [fromBinaryList_nil, LowerSet.coe_bot, Set.ncard_empty, binaryRank_nil]
  | cons b s ih =>
    cases b
    · rw [fromBinaryList_cons_false, ncard_extendFalse, ih]; simp
    · rw [fromBinaryList_cons_true, ncard_extendTrue, ih]; simp

/-- Cardinality of `fromBinary w` equals `binaryRank w.1`. -/
theorem ncard_fromBinary {n : ℕ} (w : BinaryWord n) :
    (fromBinary w : Set (ShiftedStaircase n)).ncard = binaryRank w.1 := by
  rcases w with ⟨s, rfl⟩; exact ncard_fromBinaryList s

/-- The grade of an order ideal `v : LowerSet (ShiftedStaircase n)` equals
`binaryRank (toBinary v)`. -/
theorem grade_eq_binaryRank {n : ℕ} (v : LowerSet (ShiftedStaircase n)) :
    grade ℕ v = binaryRank (toBinary v) := by
  have hv := fromBinary_toBinary v
  have hc := ncard_fromBinary ⟨toBinary v, length_toBinary v⟩
  rw [hv] at hc
  rw [grade_lowerSet_shiftedStaircase, hc]

end Papers.arxiv_2406_10927
