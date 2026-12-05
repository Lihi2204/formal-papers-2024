module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, "Generalizations of wreath
   product identities via Garsia-Gessel bijections", arXiv:2408.13941 (v1),
   https://arxiv.org/abs/2408.13941. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.FinCases

/-!
# Colored Permutations, Positive-Dominant Orderings, Statistics, and Subset Reordering

This module formalizes the foundational objects, total orderings, permutation statistics, and
subset-reordering machinery for $\mathfrak{G}(r, n) = \mathbb{Z}_r \wr S_n$ in Lean with
standard axioms: 1-based classical statistics on `Equiv.Perm (Fin n)`, colored nonnegative integers
`ColoredNat r`, colored entries `ColoredEntry r n` ($\mathfrak{C}(r, n)$), $r$-colored
permutations `ColoredPerm r n` ($\mathfrak{G}(r, n)$) with symbolic inverse `symInv` and weight
`colWeight`, positive-dominant orderings `IsPositiveDominant` including Adin--Roichman
(`arColoredNatOrder`, `arLinearOrder`) and Biagioli--Zeng (`bzLinearOrder`), parameterized
statistics `descentSet`, `des`, `maj`, `inv`, `len`, `subsetInv`, and subset reordering
`reorderSubset` / `reorderPosColors` via 1-based `orderRank`.

## Main declarations

* `permOneBasedDescentSet`, `perm_majorIndex_eq_sum_descentSet`, `perm_invCount_eq_card_lt`.
* `ColoredNat`, `ColoredEntry`, `card_coloredEntry`, `ColoredEntry.toColoredNat`,
  `ColoredPerm`, `card_coloredPerm`, `ColoredPerm.entry`, `ColoredPerm.extEntry`,
  `ColoredPerm.symInv`, `ColoredPerm.symInvEquiv`, `ColoredPerm.colWeight`.
* `IsPositiveDominant`, `arColoredNatOrder`, `arLinearOrder`, `isPositiveDominant_arLinearOrder`,
  `bzLinearOrder`, `isPositiveDominant_bzLinearOrder`, `customPosDomOrder`.
* `descentSet`, `des`, `maj`, `inv`, `len`, `subsetInv`, `maj_le_mul_des`,
  `des_one_eq_descentCount`, `maj_one_eq_majorIndex`, `inv_one_eq_invCount`, `len_one_eq_invCount`.
* `orderRank`, `reorderSubset`, `subsetInv_reorderSubset`, `reorderSubset_symm`,
  `posColorEntries`, `reorderPosColors`, `inv_reorderPosColors`, `len_reorderPosColors`,
  `strictMonoOn_entry_reorderPosColors`.

## Source correspondence

- `main.tex` (Sections 1 and 2, lines 56--325):
  - `\label{descendent}`: `permOneBasedDescentSet`, `mem_permOneBasedDescentSet_iff`,
    `card_permOneBasedDescentSet`, `perm_descentCount_eq_sum_ite`,
    `perm_majorIndex_eq_sum_descentSet`, `perm_majorIndex_eq_sum_ite`,
    `perm_invCount_eq_card_lt`, `perm_invCount_eq_sum_ite`.
  - `\label{wreath}`: `ColoredPerm`, `ColoredPerm.equivProd`, `card_coloredPerm`.
  - `\label{col}`: `ColoredPerm.entry`, `ColoredPerm.extEntry`, `ColoredPerm.symInv`,
    `ColoredPerm.symInvEquiv`, `ColoredPerm.symInv_symInv`, `ColoredPerm.entry_symInv`,
    `ColoredPerm.colWeight`, `ColoredPerm.colWeight_symInv`.
  - `\label{inverse and color}`: `witnessPermFin7`, `symInv_colWeight_fin7_witness`.
  - `\label{positive-do}`: `ColoredNat`, `ColoredEntry`, `card_coloredEntry`,
    `IsPositiveDominant`, `arColoredNatOrder`, `arLinearOrder`,
    `isPositiveDominant_arLinearOrder`, `bzLinearOrder`, `isPositiveDominant_bzLinearOrder`.
  - `\label{+dominant}`: `customPosDomOrder`, `isPositiveDominant_customPosDomOrder`,
    `customPosDomOrder_chain_witness`.
  - `\label{colored per}`: `descentSet`, `des`, `maj`, `inv`, `len`, `maj_le_mul_des`,
    `len_eq_inv_add_sum_one_based`, `zero_notMem_descentSet_one`, `des_one_eq_descentCount`,
    `maj_one_eq_majorIndex`, `inv_one_eq_invCount`, `len_one_eq_invCount`.
  - `\label{example of inv}`: `stats_customPosDomOrder_witness`.
  - `\label{inv on subset}`: `subsetInv`, `subsetInv_univ`, `subsetInv_empty`.
  - `\label{subset inv}`: `subsetInv_arLinearOrder_witness`.
  - `\label{rank under an order}`: `orderRank`, `orderRank_lt_iff`, `orderRank_eq_iff`,
    `orderRank_orderIsoOfFin`, `image_orderRank_eq_Icc`, `orderRankEquivIcc`.
  - `\label{rank example}`: `orderRank_finset_witness`.
  - `\label{reorder under another}`: `reorderSubset`, `entry_reorderSubset_mem`,
    `orderRank_entry_reorderSubset`, `entry_reorderSubset_of_notMem`,
    `image_entry_reorderSubset`, `colWeight_reorderSubset`, `subsetInv_reorderSubset`,
    `reorderSubset_symm`, `posColorEntries`, `reorderPosColors`, `reorderPosColors_symm`,
    `posColorEntries_reorderPosColors`, `colWeight_reorderPosColors`, `inv_reorderPosColors`,
    `len_reorderPosColors`, `strictMonoOn_entry_reorderPosColors`.
  - `\label{part change}`: `reorderSubset_ar_bz_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Equiv.Perm

/-- Position `i : Fin n` is a descent of `σ : Equiv.Perm (Fin n)` if `i + 1 < n` and
`σ (i + 1) < σ i`. -/
def isDescentAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∃ h : i.val + 1 < n, σ ⟨i.val + 1, h⟩ < σ i

instance instDecidableIsDescentAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Decidable (σ.isDescentAt i) :=
  inferInstanceAs (Decidable (∃ h : i.val + 1 < n, σ ⟨i.val + 1, h⟩ < σ i))

private theorem isDescentAt_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ.isDescentAt i ↔ ∃ h : i.val + 1 < n, σ ⟨i.val + 1, h⟩ < σ i := Iff.rfl

/-- The 0-based descent set of `σ : Equiv.Perm (Fin n)`. -/
def descentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ σ.isDescentAt i

private theorem mem_descentSet_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ σ.descentSet ↔ σ.isDescentAt i := by simp [descentSet]

/-- The descent count $\mathrm{des}(\sigma)$ of `σ : Equiv.Perm (Fin n)`. -/
def descentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := σ.descentSet.card

private theorem descentCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.descentCount = σ.descentSet.card := rfl

private theorem descentSet_succ_eq_map {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.descentSet =
      (Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc).map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases (by simp [mem_descentSet_iff, isDescentAt_iff]) (fun j ↦ ?_) i
  simp only [mem_descentSet_iff, isDescentAt_iff, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
    Fin.val_castSucc]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.succ_lt_succ j.isLt, h⟩⟩

private theorem descentCount_succ_eq_card_filter {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.descentCount = (Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc).card := by
  rw [descentCount_def, descentSet_succ_eq_map, Finset.card_map]

/-- The major index $\mathrm{maj}(\sigma) = \sum_{i \in \mathrm{Des}(\sigma)} (i + 1)$. -/
def majorIndex {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := ∑ i ∈ σ.descentSet, (i.val + 1)

private theorem majorIndex_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.majorIndex = ∑ i ∈ σ.descentSet, (i.val + 1) := rfl

private theorem majorIndex_succ_eq_sum_filter {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.majorIndex =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ σ j.succ < σ j.castSucc), (j.val + 1) := by
  rw [majorIndex_def, descentSet_succ_eq_map, Finset.sum_map]; rfl

/-- The inversion count $\mathrm{inv}(\sigma)$ of `σ : Equiv.Perm (Fin n)`. -/
def invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

private theorem invCount_eq_card_filter {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.invCount =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := rfl

end Equiv.Perm

namespace Papers.arxiv_2408_13941

/-- Scoped decidability of strict comparison `O.lt a b` for an explicit `LinearOrder`. -/
@[instance_reducible]
scoped instance instDecidableLTLinearOrder {α : Type*} (O : LinearOrder α) (a b : α) :
    Decidable (O.lt a b) := O.toDecidableLT a b

/-- Scoped decidability of weak comparison `O.le a b` for an explicit `LinearOrder`. -/
@[instance_reducible]
scoped instance instDecidableLELinearOrder {α : Type*} (O : LinearOrder α) (a b : α) :
    Decidable (O.le a b) := O.toDecidableLE a b

private lemma lt_irrefl_of {α : Type*} (O : LinearOrder α) (a : α) : ¬ O.lt a a :=
  @lt_irrefl α O.toPreorder a
private lemma lt_asymm_of {α : Type*} (O : LinearOrder α) {a b : α} (h : O.lt a b) : ¬ O.lt b a :=
  @lt_asymm α O.toPreorder a b h
private lemma lt_trans_of {α : Type*} (O : LinearOrder α) {a b c : α}
    (hab : O.lt a b) (hbc : O.lt b c) : O.lt a c := @lt_trans α O.toPreorder a b c hab hbc
private lemma lt_trichotomy_of {α : Type*} (O : LinearOrder α) (a b : α) :
    O.lt a b ∨ a = b ∨ O.lt b a := @lt_trichotomy α O a b
private lemma not_lt_of {α : Type*} (O : LinearOrder α) {a b : α} : ¬ O.lt a b ↔ O.le b a :=
  @not_lt α O a b
private lemma le_iff_lt_or_eq_of {α : Type*} (O : LinearOrder α) {a b : α} :
    O.le a b ↔ O.lt a b ∨ a = b := @le_iff_lt_or_eq α O.toPartialOrder a b

/-! ### Classical 1-based permutation statistics bridge -/

/-- The 1-based descent set $\{j \in \{1, \dots, n - 1\} \mid \sigma(j) > \sigma(j + 1)\}$ of a
permutation `σ : Equiv.Perm (Fin n)`. -/
def permOneBasedDescentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  σ.descentSet.image fun i : Fin n ↦ i.val + 1

/-- Membership in `permOneBasedDescentSet σ` characterizes 1-based descent positions
$1 \le j < n$ with $\sigma(j - 1) > \sigma(j)$. -/
theorem mem_permOneBasedDescentSet_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    j ∈ permOneBasedDescentSet σ ↔
      1 ≤ j ∧ ∃ h₂ : j < n, σ ⟨j, h₂⟩ < σ ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) h₂⟩ := by
  simp only [permOneBasedDescentSet, Finset.mem_image, Equiv.Perm.mem_descentSet_iff,
    Equiv.Perm.isDescentAt_iff]
  constructor
  · rintro ⟨i, ⟨hi, hlt⟩, rfl⟩
    refine ⟨Nat.le_add_left 1 i.val, hi, ?_⟩
    have hsub : (⟨i.val + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hi⟩ : Fin n) = i :=
      Fin.ext (Nat.add_sub_cancel i.val 1)
    simpa [hsub] using hlt
  · rintro ⟨h₁, h₂, hlt⟩
    have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel h₁
    refine ⟨⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) h₂⟩, ⟨by simpa [hj1] using h₂, ?_⟩, hj1⟩
    have hadd : (⟨j - 1 + 1, by simpa [hj1] using h₂⟩ : Fin n) = ⟨j, h₂⟩ := Fin.ext hj1
    simpa [hadd] using hlt

@[simp, grind =]
theorem card_permOneBasedDescentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permOneBasedDescentSet σ).card = σ.descentCount := by
  rw [permOneBasedDescentSet, Finset.card_image_of_injective _ fun i j h ↦ Fin.ext (by omega),
    Equiv.Perm.descentCount_def]

/-- Indicator-sum formula for `Equiv.Perm.descentCount` on `Fin (n + 1)`. -/
theorem perm_descentCount_eq_sum_ite {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.descentCount = ∑ j : Fin n, if σ j.succ < σ j.castSucc then 1 else 0 := by
  rw [Equiv.Perm.descentCount_succ_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- `σ.majorIndex` equals the sum of all 1-based descent positions in `permOneBasedDescentSet σ`. -/
theorem perm_majorIndex_eq_sum_descentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.majorIndex = ∑ j ∈ permOneBasedDescentSet σ, j := by
  rw [permOneBasedDescentSet, Finset.sum_image fun i _ j _ h ↦ Fin.ext (by omega),
    Equiv.Perm.majorIndex_def]

/-- Indicator-sum formula for `Equiv.Perm.majorIndex` on `Fin (n + 1)`. -/
theorem perm_majorIndex_eq_sum_ite {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ.majorIndex = ∑ j : Fin n, if σ j.succ < σ j.castSucc then j.val + 1 else 0 := by
  rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Finset.sum_filter]

/-- Ordered-pair cardinality characterization of `Equiv.Perm.invCount`. -/
theorem perm_invCount_eq_card_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.invCount =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card :=
  Equiv.Perm.invCount_eq_card_filter σ

/-- Double indicator-sum formula for `Equiv.Perm.invCount`. -/
theorem perm_invCount_eq_sum_ite {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.invCount =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), if σ j < σ i then 1 else 0 := by
  rw [perm_invCount_eq_card_lt, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i < j <;> simp [hij]

/-! ### Colored nonnegative integers `ColoredNat` and colored entries `ColoredEntry` -/

/-- An $r$-colored nonnegative integer $m^c$ ($m \in \mathbb{N}$, $c \in \mathrm{Fin}\ r$) subject
to $0^c = 0^0$ (value $0$ carries color $0$). -/
@[ext]
structure ColoredNat (r : ℕ) where
  /-- Underlying nonnegative integer value. -/
  val : ℕ
  /-- Color index in `Fin r`. -/
  color : Fin r
  /-- Normalization condition that value `0` carries color `0`. -/
  color_eq_zero_of_val_eq_zero : val = 0 → color.val = 0
  deriving DecidableEq

namespace ColoredNat
variable {r : ℕ}

theorem val_pos_of_color_pos {x : ColoredNat r} (hc : 0 < x.color.val) : 0 < x.val :=
  Nat.pos_of_ne_zero fun hv ↦ hc.ne' (x.color_eq_zero_of_val_eq_zero hv)

/-- The colored zero element $0^0$. -/
def zero [NeZero r] : ColoredNat r := ⟨0, 0, fun _ ↦ rfl⟩
@[simp, grind =] theorem zero_val [NeZero r] : (zero : ColoredNat r).val = 0 := rfl
@[simp, grind =] theorem zero_color [NeZero r] : (zero : ColoredNat r).color = 0 := rfl
@[simp, grind =] theorem zero_color_val [NeZero r] : (zero : ColoredNat r).color.val = 0 := rfl

/-- An uncolored (color-$0$) nonnegative integer $m^0$. -/
def uncolored [NeZero r] (m : ℕ) : ColoredNat r := ⟨m, 0, fun _ ↦ rfl⟩
@[simp, grind =] theorem uncolored_val [NeZero r] (m : ℕ) : (uncolored m : ColoredNat r).val = m :=
  rfl
@[simp, grind =] theorem uncolored_color [NeZero r] (m : ℕ) :
    (uncolored m : ColoredNat r).color = 0 := rfl
@[simp, grind =] theorem uncolored_color_val [NeZero r] (m : ℕ) :
    (uncolored m : ColoredNat r).color.val = 0 := rfl
@[simp, grind =] theorem uncolored_zero [NeZero r] : (uncolored 0 : ColoredNat r) = zero := rfl

theorem uncolored_injective [NeZero r] : Function.Injective (uncolored (r := r)) :=
  fun _ _ h ↦ congrArg ColoredNat.val h
@[simp, grind =] theorem uncolored_inj [NeZero r] {m₁ m₂ : ℕ} :
    (uncolored m₁ : ColoredNat r) = uncolored m₂ ↔ m₁ = m₂ := uncolored_injective.eq_iff

/-- Constructor for a strictly positive integer $m > 0$ carrying an arbitrary color $c$. -/
def mkPos (m : ℕ) (hm : 0 < m) (c : Fin r) : ColoredNat r := ⟨m, c, fun hv ↦ absurd hv hm.ne'⟩
@[simp, grind =] theorem mkPos_val (m : ℕ) (hm : 0 < m) (c : Fin r) : (mkPos m hm c).val = m := rfl
@[simp, grind =] theorem mkPos_color (m : ℕ) (hm : 0 < m) (c : Fin r) : (mkPos m hm c).color = c :=
  rfl
@[simp, grind =] theorem mkPos_inj {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {c₁ c₂ : Fin r} :
    mkPos m₁ hm₁ c₁ = mkPos m₂ hm₂ c₂ ↔ m₁ = m₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨congrArg ColoredNat.val h, congrArg ColoredNat.color h⟩,
    fun ⟨hm, hc⟩ ↦ hm ▸ hc ▸ rfl⟩

theorem eq_uncolored_of_color_eq_zero [NeZero r] {x : ColoredNat r} (hc : x.color.val = 0) :
    x = uncolored x.val := by ext <;> [rfl; exact hc]

theorem eq_mkPos_of_color_pos {x : ColoredNat r} (hc : 0 < x.color.val) :
    x = mkPos x.val (val_pos_of_color_pos hc) x.color := by ext <;> rfl

end ColoredNat

/-- An element of the colored entry alphabet $\mathfrak{C}(r, n)$: a pair $(j, c)$ with
$j \in \{0, \dots, n\}$, $c \in \{0, \dots, r - 1\}$, and $j = 0 \implies c = 0$. -/
@[ext]
structure ColoredEntry (r n : ℕ) where
  /-- Base value in `Fin (n + 1)`, representing $\{0, \dots, n\}$. -/
  val : Fin (n + 1)
  /-- Color index in `Fin r`, representing $\{0, \dots, r - 1\}$. -/
  color : Fin r
  /-- Normalization condition that value `0` carries color `0`. -/
  color_eq_zero_of_val_eq_zero : val.val = 0 → color.val = 0
  deriving DecidableEq

namespace ColoredEntry
variable {r n : ℕ}

/-- Canonical equivalence between `ColoredEntry r n` and valid pairs in `Fin (n + 1) × Fin r`. -/
def equivSubtype (r n : ℕ) :
    ColoredEntry r n ≃ {p : Fin (n + 1) × Fin r // p.1.val = 0 → p.2.val = 0} :=
  ⟨fun x ↦ ⟨(x.val, x.color), x.color_eq_zero_of_val_eq_zero⟩,
    fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintype (r n : ℕ) : Fintype (ColoredEntry r n) :=
  Fintype.ofEquiv _ (equivSubtype r n).symm

theorem val_pos_of_color_pos {x : ColoredEntry r n} (hc : 0 < x.color.val) : 0 < x.val.val :=
  Nat.pos_of_ne_zero fun hv ↦ hc.ne' (x.color_eq_zero_of_val_eq_zero hv)

/-- The colored entry $0 = 0^0 \in \mathfrak{C}(r, n)$. -/
def zero [NeZero r] : ColoredEntry r n := ⟨0, 0, fun _ ↦ rfl⟩
@[simp, grind =] theorem zero_val [NeZero r] : (zero : ColoredEntry r n).val = 0 := rfl
@[simp, grind =] theorem zero_color [NeZero r] : (zero : ColoredEntry r n).color = 0 := rfl
@[simp, grind =] theorem zero_color_val [NeZero r] : (zero : ColoredEntry r n).color.val = 0 := rfl

/-- The color-$0$ entry $i^0 \in \mathfrak{C}(r, n)$ for $i \in \mathrm{Fin}\ (n + 1)$. -/
def ofFin [NeZero r] (i : Fin (n + 1)) : ColoredEntry r n := ⟨i, 0, fun _ ↦ rfl⟩
@[simp, grind =] theorem ofFin_val [NeZero r] (i : Fin (n + 1)) :
    (ofFin i : ColoredEntry r n).val = i := rfl
@[simp, grind =] theorem ofFin_color [NeZero r] (i : Fin (n + 1)) :
    (ofFin i : ColoredEntry r n).color = 0 := rfl
@[simp, grind =] theorem ofFin_color_val [NeZero r] (i : Fin (n + 1)) :
    (ofFin i : ColoredEntry r n).color.val = 0 := rfl
@[simp, grind =] theorem ofFin_zero [NeZero r] : (ofFin 0 : ColoredEntry r n) = zero := rfl

theorem ofFin_injective [NeZero r] : Function.Injective (ofFin (r := r) (n := n)) :=
  fun _ _ h ↦ congrArg ColoredEntry.val h
@[simp, grind =] theorem ofFin_inj [NeZero r] {i j : Fin (n + 1)} :
    (ofFin i : ColoredEntry r n) = ofFin j ↔ i = j := ofFin_injective.eq_iff

/-- Positive-base colored entry $(i + 1)^c \in \mathfrak{C}(r, n)$ for $i \in \mathrm{Fin}\ n$. -/
def posEntry (i : Fin n) (c : Fin r) : ColoredEntry r n :=
  ⟨i.succ, c, fun hv ↦ absurd hv (Nat.succ_ne_zero i.val)⟩
@[simp, grind =] theorem posEntry_val (i : Fin n) (c : Fin r) : (posEntry i c).val = i.succ := rfl
@[simp, grind =] theorem posEntry_val_val (i : Fin n) (c : Fin r) :
    (posEntry i c).val.val = i.val + 1 := rfl
@[simp, grind =] theorem posEntry_color (i : Fin n) (c : Fin r) : (posEntry i c).color = c := rfl
theorem posEntry_zero_color [NeZero r] (i : Fin n) : posEntry i (0 : Fin r) = ofFin i.succ := rfl
@[simp] theorem posEntry_ne_zero [NeZero r] (i : Fin n) (c : Fin r) : posEntry i c ≠ zero :=
  fun h ↦ Fin.succ_ne_zero i (congrArg ColoredEntry.val h)

theorem posEntry_injective : Function.Injective (fun p : Fin n × Fin r ↦ posEntry p.1 p.2) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Fin.succ_inj.mp (congrArg ColoredEntry.val h)) (congrArg ColoredEntry.color h)
@[simp, grind =] theorem posEntry_inj {i₁ i₂ : Fin n} {c₁ c₂ : Fin r} :
    posEntry i₁ c₁ = posEntry i₂ c₂ ↔ i₁ = i₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨Fin.succ_inj.mp (congrArg ColoredEntry.val h), congrArg ColoredEntry.color h⟩,
    fun ⟨hi, hc⟩ ↦ hi ▸ hc ▸ rfl⟩

/-- Canonical embedding of `ColoredEntry r n` into `ColoredNat r`. -/
def toColoredNat (x : ColoredEntry r n) : ColoredNat r :=
  ⟨x.val.val, x.color, x.color_eq_zero_of_val_eq_zero⟩
@[simp, grind =] theorem toColoredNat_val (x : ColoredEntry r n) :
    x.toColoredNat.val = x.val.val := rfl
@[simp, grind =] theorem toColoredNat_color (x : ColoredEntry r n) :
    x.toColoredNat.color = x.color := rfl
@[simp, grind =] theorem toColoredNat_zero [NeZero r] :
    (zero : ColoredEntry r n).toColoredNat = ColoredNat.zero := rfl
@[simp, grind =] theorem toColoredNat_ofFin [NeZero r] (i : Fin (n + 1)) :
    (ofFin i : ColoredEntry r n).toColoredNat = ColoredNat.uncolored i.val := rfl
@[simp, grind =] theorem toColoredNat_posEntry (i : Fin n) (c : Fin r) :
    (posEntry i c).toColoredNat = ColoredNat.mkPos (i.val + 1) (Nat.succ_pos _) c := rfl

theorem toColoredNat_injective : Function.Injective (toColoredNat (r := r) (n := n)) :=
  fun _ _ h ↦
    ColoredEntry.ext (Fin.ext (congrArg ColoredNat.val h))
      (Fin.ext (congrArg (fun z ↦ z.color.val) h))
@[simp, grind =] theorem toColoredNat_inj {x y : ColoredEntry r n} :
    x.toColoredNat = y.toColoredNat ↔ x = y := toColoredNat_injective.eq_iff

/-- Inclusion of $\mathfrak{C}(r, n)$ into $\mathfrak{C}(r, n + 1)$ along `Fin.castSucc`. -/
def castSucc (x : ColoredEntry r n) : ColoredEntry r (n + 1) :=
  ⟨x.val.castSucc, x.color, x.color_eq_zero_of_val_eq_zero⟩
@[simp, grind =] theorem castSucc_val (x : ColoredEntry r n) : x.castSucc.val = x.val.castSucc :=
  rfl
@[simp, grind =] theorem castSucc_color (x : ColoredEntry r n) : x.castSucc.color = x.color := rfl
@[simp, grind =] theorem toColoredNat_castSucc (x : ColoredEntry r n) :
    x.castSucc.toColoredNat = x.toColoredNat := rfl

theorem eq_ofFin_of_color_eq_zero [NeZero r] {x : ColoredEntry r n} (hc : x.color.val = 0) :
    x = ofFin x.val := by ext <;> [rfl; exact hc]

theorem eq_posEntry_of_val_pos {x : ColoredEntry r n} (hv : 0 < x.val.val) :
    x = posEntry ⟨x.val.val - 1, by omega⟩ x.color := by
  ext <;> [exact Nat.eq_of_beq_eq_true (by simp; omega); rfl]

theorem eq_posEntry_of_color_pos {x : ColoredEntry r n} (hc : 0 < x.color.val) :
    x = posEntry ⟨x.val.val - 1, by have := val_pos_of_color_pos hc; omega⟩ x.color :=
  eq_posEntry_of_val_pos (val_pos_of_color_pos hc)

/-- Color dichotomy on `ColoredEntry r n`. -/
theorem eq_ofFin_or_eq_posEntry [NeZero r] (x : ColoredEntry r n) :
    (x.color.val = 0 ∧ x = ofFin x.val) ∨
      ∃ hc : 0 < x.color.val,
        x = posEntry ⟨x.val.val - 1, by have := val_pos_of_color_pos hc; omega⟩ x.color := by
  rcases Nat.eq_zero_or_pos x.color.val with hc | hc
  · exact Or.inl ⟨hc, eq_ofFin_of_color_eq_zero hc⟩
  · exact Or.inr ⟨hc, eq_posEntry_of_color_pos hc⟩

/-- Explicit equivalence `Unit ⊕ (Fin n × Fin r) ≃ ColoredEntry r n`. -/
def equivSum (r n : ℕ) [NeZero r] : Unit ⊕ (Fin n × Fin r) ≃ ColoredEntry r n where
  toFun | Sum.inl () => zero | Sum.inr (i, c) => posEntry i c
  invFun x :=
    if hv : x.val.val = 0 then Sum.inl () else Sum.inr (⟨x.val.val - 1, by omega⟩, x.color)
  left_inv | Sum.inl () => by simp | Sum.inr (i, c) => by simp
  right_inv x := by
    by_cases hv : x.val.val = 0
    · simp only [hv, ↓reduceDIte]
      ext <;> [exact hv.symm; exact (x.color_eq_zero_of_val_eq_zero hv).symm]
    · simp only [hv, ↓reduceDIte]; exact (eq_posEntry_of_val_pos (Nat.pos_of_ne_zero hv)).symm

/-- For $r > 0$, the colored entry alphabet $\mathfrak{C}(r, n)$ has cardinality $r n + 1$. -/
@[simp, grind =]
theorem card_coloredEntry (r n : ℕ) [NeZero r] : Fintype.card (ColoredEntry r n) = r * n + 1 := by
  rw [← Fintype.card_congr (equivSum r n), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n r, add_comm]

end ColoredEntry

export ColoredEntry (card_coloredEntry)

/-! ### Colored permutations `ColoredPerm` ($\mathfrak{G}(r, n)$), symbolic inverse, and weight -/

/-- An $r$-colored permutation $\gamma \in \mathfrak{G}(r, n) = \mathbb{Z}_r \wr S_n$. -/
@[ext]
structure ColoredPerm (r n : ℕ) where
  /-- Underlying permutation $\pi_\gamma \in S_n$. -/
  perm : Equiv.Perm (Fin n)
  /-- Color vector $\langle c_1, \dots, c_n \rangle \in \{0, \dots, r - 1\}^n$. -/
  colorVec : Fin n → Fin r
  deriving DecidableEq

namespace ColoredPerm
variable {r n : ℕ}

/-- Canonical equivalence between `ColoredPerm r n` and `Equiv.Perm (Fin n) × (Fin n → Fin r)`. -/
def equivProd (r n : ℕ) : ColoredPerm r n ≃ Equiv.Perm (Fin n) × (Fin n → Fin r) :=
  ⟨fun γ ↦ (γ.perm, γ.colorVec), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintype (r n : ℕ) : Fintype (ColoredPerm r n) :=
  Fintype.ofEquiv _ (equivProd r n).symm

/-- Cardinality of the $r$-colored symmetric group: $|\mathfrak{G}(r, n)| = r^n \cdot n!$. -/
@[simp, grind =]
theorem card_coloredPerm (r n : ℕ) : Fintype.card (ColoredPerm r n) = r ^ n * n.factorial := by
  rw [Fintype.card_congr (equivProd r n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- The $i$-th colored entry $\gamma(i) = (\pi(i) + 1)^{c_i} \in \mathfrak{C}(r, n)$ of $\gamma$. -/
def entry (γ : ColoredPerm r n) (i : Fin n) : ColoredEntry r n :=
  ColoredEntry.posEntry (γ.perm i) (γ.colorVec i)

@[simp, grind =] theorem entry_val (γ : ColoredPerm r n) (i : Fin n) :
    (γ.entry i).val = (γ.perm i).succ := rfl
@[simp, grind =] theorem entry_val_val (γ : ColoredPerm r n) (i : Fin n) :
    (γ.entry i).val.val = (γ.perm i).val + 1 := rfl
@[simp, grind =] theorem entry_color (γ : ColoredPerm r n) (i : Fin n) :
    (γ.entry i).color = γ.colorVec i := rfl

theorem entry_injective (γ : ColoredPerm r n) : Function.Injective γ.entry :=
  fun _ _ h ↦ γ.perm.injective (Fin.succ_inj.mp (congrArg ColoredEntry.val h))
@[simp, grind =] theorem entry_inj (γ : ColoredPerm r n) {i j : Fin n} :
    γ.entry i = γ.entry j ↔ i = j := (entry_injective γ).eq_iff

theorem ext_entry {γ η : ColoredPerm r n} (h : ∀ i : Fin n, γ.entry i = η.entry i) : γ = η :=
  ColoredPerm.ext (Equiv.ext fun i ↦ Fin.succ_inj.mp (congrArg ColoredEntry.val (h i)))
    (funext fun i ↦ congrArg ColoredEntry.color (h i))

/-- Extended entry sequence $\gamma(0), \gamma(1), \dots, \gamma(n)$ with $\gamma(0) = 0$. -/
def extEntry [NeZero r] (γ : ColoredPerm r n) (j : Fin (n + 1)) : ColoredEntry r n :=
  Fin.cases ColoredEntry.zero γ.entry j

@[simp, grind =] theorem extEntry_zero [NeZero r] (γ : ColoredPerm r n) :
    γ.extEntry 0 = ColoredEntry.zero := rfl
@[simp, grind =] theorem extEntry_succ [NeZero r] (γ : ColoredPerm r n) (i : Fin n) :
    γ.extEntry i.succ = γ.entry i := rfl

/-- Symbolic inverse $\gamma^{-1}$ of a colored permutation $\gamma$. -/
def symInv (γ : ColoredPerm r n) : ColoredPerm r n := ⟨γ.perm⁻¹, fun i ↦ γ.colorVec (γ.perm⁻¹ i)⟩

@[simp, grind =] theorem symInv_perm (γ : ColoredPerm r n) : γ.symInv.perm = γ.perm⁻¹ := rfl
@[simp, grind =] theorem symInv_colorVec (γ : ColoredPerm r n) (i : Fin n) :
    γ.symInv.colorVec i = γ.colorVec (γ.perm⁻¹ i) := rfl
@[simp, grind =] theorem symInv_symInv (γ : ColoredPerm r n) : γ.symInv.symInv = γ := by
  ext i <;> simp [symInv]

/-- Symbolic inversion bundled as a self-equivalence `ColoredPerm r n ≃ ColoredPerm r n`. -/
def symInvEquiv (r n : ℕ) : ColoredPerm r n ≃ ColoredPerm r n :=
  ⟨symInv, symInv, symInv_symInv, symInv_symInv⟩

@[simp, grind =] theorem symInvEquiv_apply (γ : ColoredPerm r n) :
    symInvEquiv r n γ = γ.symInv := rfl
@[simp, grind =] theorem symInvEquiv_symm : (symInvEquiv r n).symm = symInvEquiv r n := rfl

theorem entry_symInv (γ : ColoredPerm r n) (i : Fin n) :
    γ.symInv.entry i = ColoredEntry.posEntry (γ.perm⁻¹ i) (γ.colorVec (γ.perm⁻¹ i)) := rfl

@[simp, grind =] theorem entry_symInv_perm (γ : ColoredPerm r n) (i : Fin n) :
    γ.symInv.entry (γ.perm i) = ColoredEntry.posEntry i (γ.colorVec i) := by simp [entry_symInv]

/-- The color weight $\mathrm{col}(\gamma) = \sum_{i = 1}^n c_i$ of a colored permutation. -/
def colWeight (γ : ColoredPerm r n) : ℕ := ∑ i : Fin n, (γ.colorVec i).val

theorem colWeight_def (γ : ColoredPerm r n) : γ.colWeight = ∑ i : Fin n, (γ.colorVec i).val := rfl

@[simp, grind =] theorem colWeight_symInv (γ : ColoredPerm r n) :
    γ.symInv.colWeight = γ.colWeight := by
  simpa [colWeight] using Equiv.sum_comp γ.perm⁻¹ (fun i : Fin n ↦ (γ.colorVec i).val)

end ColoredPerm

export ColoredPerm (card_coloredPerm)

/-- Construct a computable `Equiv.Perm (Fin n)` from forward and inverse maps on `Fin n`. -/
def mkPermFin {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ i : Fin n, g (f i) = i) (hgf : ∀ i : Fin n, f (g i) = i) : Equiv.Perm (Fin n) :=
  ⟨f, g, hfg, hgf⟩

@[simp, grind =]
theorem mkPermFin_apply {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ i : Fin n, g (f i) = i) (hgf : ∀ i : Fin n, f (g i) = i) (i : Fin n) :
    mkPermFin f g hfg hgf i = f i := rfl

@[simp, grind =]
theorem mkPermFin_symm_apply {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ i : Fin n, g (f i) = i) (hgf : ∀ i : Fin n, f (g i) = i) (i : Fin n) :
    (mkPermFin f g hfg hgf).symm i = g i := rfl

/-- Concrete element $\gamma = (5^2, 2^3, 4, 3^1, 7^2, 1, 6^1) \in \mathfrak{G}(4, 7)$. -/
def witnessPermFin7 : ColoredPerm 4 7 :=
  ⟨mkPermFin ![4, 1, 3, 2, 6, 0, 5] ![5, 1, 3, 2, 0, 6, 4] (by decide) (by decide),
    ![2, 3, 0, 1, 2, 0, 1]⟩

/-- Concrete verification of symbolic inversion and color weight on `witnessPermFin7`. -/
theorem symInv_colWeight_fin7_witness :
    witnessPermFin7.colWeight = 9 ∧
      (List.finRange 7).map (fun i ↦ (witnessPermFin7.symInv.perm i).val + 1) =
        [6, 2, 4, 3, 1, 7, 5] ∧
      (List.finRange 7).map (fun i ↦ (witnessPermFin7.symInv.colorVec i).val) =
        [0, 3, 1, 0, 2, 1, 2] := by decide

/-! ### Positive-dominant, Adin--Roichman, and Biagioli--Zeng orderings -/

/-- A linear order `O` on $\mathfrak{C}(r, n)$ is *positive-dominant* if color-$0$ entries satisfy
$0 < 1 < \dots < n$ and every positive-colored entry $(j + 1)^c$ ($c > 0$) is strictly smaller than
every color-$0$ entry $i^0$. -/
def IsPositiveDominant {r n : ℕ} [NeZero r] (O : LinearOrder (ColoredEntry r n)) : Prop :=
  (∀ i j : Fin (n + 1), i < j → O.lt (ColoredEntry.ofFin i) (ColoredEntry.ofFin j)) ∧
    (∀ (i : Fin (n + 1)) (j : Fin n) (c : Fin r),
      0 < c.val → O.lt (ColoredEntry.posEntry j c) (ColoredEntry.ofFin i))

namespace IsPositiveDominant
variable {r n : ℕ} [NeZero r] {O : LinearOrder (ColoredEntry r n)}

theorem ofFin_lt_ofFin_iff (hO : IsPositiveDominant O) {i j : Fin (n + 1)} :
    O.lt (ColoredEntry.ofFin i) (ColoredEntry.ofFin j) ↔ i < j := by
  refine ⟨fun hlt ↦ ?_, hO.1 i j⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact absurd hlt (lt_irrefl_of O _)
  · exact absurd hlt (lt_asymm_of O (hO.1 j i hji))

theorem ofFin_le_ofFin_iff (hO : IsPositiveDominant O) {i j : Fin (n + 1)} :
    O.le (ColoredEntry.ofFin i) (ColoredEntry.ofFin j) ↔ i ≤ j := by
  rw [← not_lt_of O, hO.ofFin_lt_ofFin_iff, not_lt]

theorem lt_iff_val_lt_of_color_eq_zero (hO : IsPositiveDominant O) {x y : ColoredEntry r n}
    (hx : x.color.val = 0) (hy : y.color.val = 0) : O.lt x y ↔ x.val < y.val := by
  conv_lhs =>
    rw [ColoredEntry.eq_ofFin_of_color_eq_zero hx, ColoredEntry.eq_ofFin_of_color_eq_zero hy]
  exact hO.ofFin_lt_ofFin_iff

theorem lt_of_color_pos_of_color_eq_zero (hO : IsPositiveDominant O) {x y : ColoredEntry r n}
    (hx : 0 < x.color.val) (hy : y.color.val = 0) : O.lt x y := by
  rw [ColoredEntry.eq_posEntry_of_color_pos hx, ColoredEntry.eq_ofFin_of_color_eq_zero hy]
  exact hO.2 y.val _ x.color hx

theorem lt_zero_iff (hO : IsPositiveDominant O) {x : ColoredEntry r n} :
    O.lt x ColoredEntry.zero ↔ 0 < x.color.val := by
  refine ⟨fun hlt ↦ ?_, fun hc ↦ hO.lt_of_color_pos_of_color_eq_zero hc rfl⟩
  rcases Nat.eq_zero_or_pos x.color.val with hc | hc
  · exact absurd ((hO.lt_iff_val_lt_of_color_eq_zero hc rfl).mp hlt) (Fin.not_lt_zero _)
  · exact hc

theorem zero_le_iff (hO : IsPositiveDominant O) {x : ColoredEntry r n} :
    O.le ColoredEntry.zero x ↔ x.color.val = 0 := by rw [← not_lt_of O, hO.lt_zero_iff]; omega

end IsPositiveDominant

/-- The Adin--Roichman linear order on `ColoredNat r`, induced via `LinearOrder.lift'` into
`ℤ ×ₗ ℕ`. -/
@[instance_reducible]
def arColoredNatOrder (r : ℕ) : LinearOrder (ColoredNat r) :=
  LinearOrder.lift' (fun x : ColoredNat r ↦ toLex (-(x.color.val : ℤ), x.val)) <| by
    intro x y h
    have hp := Prod.ext_iff.mp (congrArg ofLex h)
    ext <;> [exact hp.2; (have hc : -(x.color.val : ℤ) = -(y.color.val : ℤ) := hp.1; omega)]

theorem arColoredNatOrder_lt_iff {r : ℕ} (x y : ColoredNat r) :
    (arColoredNatOrder r).lt x y ↔
      y.color.val < x.color.val ∨ (x.color = y.color ∧ x.val < y.val) := by
  change toLex (-(x.color.val : ℤ), x.val) < toLex (-(y.color.val : ℤ), y.val) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]; simp only [Fin.ext_iff]; omega

theorem arColoredNatOrder_le_iff {r : ℕ} (x y : ColoredNat r) :
    (arColoredNatOrder r).le x y ↔
      y.color.val < x.color.val ∨ (x.color = y.color ∧ x.val ≤ y.val) := by
  change toLex (-(x.color.val : ℤ), x.val) ≤ toLex (-(y.color.val : ℤ), y.val) ↔ _
  rw [Prod.Lex.toLex_le_toLex]; simp only [Fin.ext_iff]; omega

/-- The Adin--Roichman linear order on $\mathfrak{C}(r, n)$:
$1^{r - 1} < \dots < n^{r - 1} < \dots < 1^1 < \dots < n^1 < 0 < 1 < \dots < n$. -/
@[instance_reducible]
def arLinearOrder (r n : ℕ) : LinearOrder (ColoredEntry r n) :=
  LinearOrder.lift' (fun x : ColoredEntry r n ↦ toLex (-(x.color.val : ℤ), x.val.val)) <| by
    intro x y h
    have hp := Prod.ext_iff.mp (congrArg ofLex h)
    ext <;> [exact hp.2; (have hc : -(x.color.val : ℤ) = -(y.color.val : ℤ) := hp.1; omega)]

theorem arLinearOrder_lt_iff {r n : ℕ} (x y : ColoredEntry r n) :
    (arLinearOrder r n).lt x y ↔
      y.color.val < x.color.val ∨ (x.color = y.color ∧ x.val < y.val) := by
  change toLex (-(x.color.val : ℤ), x.val.val) < toLex (-(y.color.val : ℤ), y.val.val) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]; simp only [Fin.ext_iff, Fin.lt_def]; omega

theorem arLinearOrder_le_iff {r n : ℕ} (x y : ColoredEntry r n) :
    (arLinearOrder r n).le x y ↔
      y.color.val < x.color.val ∨ (x.color = y.color ∧ x.val ≤ y.val) := by
  change toLex (-(x.color.val : ℤ), x.val.val) ≤ toLex (-(y.color.val : ℤ), y.val.val) ↔ _
  rw [Prod.Lex.toLex_le_toLex]; simp only [Fin.ext_iff, Fin.le_def]; omega

@[simp, grind =]
theorem arColoredNatOrder_lt_toColoredNat_iff {r n : ℕ} (x y : ColoredEntry r n) :
    (arColoredNatOrder r).lt x.toColoredNat y.toColoredNat ↔ (arLinearOrder r n).lt x y := Iff.rfl

@[simp, grind =]
theorem arColoredNatOrder_le_toColoredNat_iff {r n : ℕ} (x y : ColoredEntry r n) :
    (arColoredNatOrder r).le x.toColoredNat y.toColoredNat ↔ (arLinearOrder r n).le x y := Iff.rfl

@[simp, grind =]
theorem arLinearOrder_lt_castSucc_iff {r n : ℕ} (x y : ColoredEntry r n) :
    (arLinearOrder r (n + 1)).lt x.castSucc y.castSucc ↔ (arLinearOrder r n).lt x y := Iff.rfl

/-- The Adin--Roichman ordering `arLinearOrder r n` is positive-dominant. -/
theorem isPositiveDominant_arLinearOrder (r n : ℕ) [NeZero r] :
    IsPositiveDominant (arLinearOrder r n) :=
  ⟨fun _ _ hij ↦ (arLinearOrder_lt_iff _ _).mpr (Or.inr ⟨rfl, hij⟩),
    fun _ _ _ hc ↦ (arLinearOrder_lt_iff _ _).mpr (Or.inl hc)⟩

/-- The Biagioli--Zeng linear order on $\mathfrak{C}(r, n)$:
$n^{r - 1} < \dots < n^1 < \dots < 1^{r - 1} < \dots < 1^1 < 0 < 1 < \dots < n$. -/
@[instance_reducible]
def bzLinearOrder (r n : ℕ) : LinearOrder (ColoredEntry r n) :=
  LinearOrder.lift'
    (fun x : ColoredEntry r n ↦
      toLex (if x.color.val = 0 then (0 : ℤ) else -(x.val.val : ℤ),
        if x.color.val = 0 then (x.val.val : ℤ) else -(x.color.val : ℤ))) <| by
    intro x y h
    have hp := Prod.ext_iff.mp (congrArg ofLex h)
    have h1 : (if x.color.val = 0 then (0 : ℤ) else -(x.val.val : ℤ)) =
        (if y.color.val = 0 then (0 : ℤ) else -(y.val.val : ℤ)) := hp.1
    have h2 : (if x.color.val = 0 then (x.val.val : ℤ) else -(x.color.val : ℤ)) =
        (if y.color.val = 0 then (y.val.val : ℤ) else -(y.color.val : ℤ)) := hp.2
    by_cases hx : x.color.val = 0 <;> by_cases hy : y.color.val = 0
    · simp only [hx, hy, ↓reduceIte] at h2; ext <;> omega
    · have hypos := ColoredEntry.val_pos_of_color_pos (Nat.pos_of_ne_zero hy)
      simp only [hx, hy, ↓reduceIte] at h1; omega
    · have hxpos := ColoredEntry.val_pos_of_color_pos (Nat.pos_of_ne_zero hx)
      simp only [hx, hy, ↓reduceIte] at h1; omega
    · simp only [hx, hy, ↓reduceIte] at h1 h2; ext <;> omega

/-- Complete strict-inequality characterization of `bzLinearOrder`. -/
theorem bzLinearOrder_lt_iff {r n : ℕ} (x y : ColoredEntry r n) :
    (bzLinearOrder r n).lt x y ↔
      (0 < x.color.val ∧ y.color.val = 0) ∨
        (x.color.val = 0 ∧ y.color.val = 0 ∧ x.val < y.val) ∨
        (0 < x.color.val ∧ 0 < y.color.val ∧
          (y.val < x.val ∨ (x.val = y.val ∧ y.color < x.color))) := by
  change toLex (if x.color.val = 0 then (0 : ℤ) else -(x.val.val : ℤ),
      if x.color.val = 0 then (x.val.val : ℤ) else -(x.color.val : ℤ)) <
    toLex (if y.color.val = 0 then (0 : ℤ) else -(y.val.val : ℤ),
      if y.color.val = 0 then (y.val.val : ℤ) else -(y.color.val : ℤ)) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  rcases Nat.eq_zero_or_pos x.color.val with hx | hx <;>
    rcases Nat.eq_zero_or_pos y.color.val with hy | hy
  · simp [hx, hy]
  · have hypos : 0 < y.val.val := ColoredEntry.val_pos_of_color_pos hy
    simp [hx, hy.ne']
  · have hxpos : 0 < x.val.val := ColoredEntry.val_pos_of_color_pos hx
    simp only [hx.ne', hy, ↓reduceIte, lt_self_iff_false, and_false, false_and, or_false]
    exact ⟨fun _ ↦ ⟨hx, trivial⟩, fun _ ↦ Or.inl (by omega)⟩
  · simp [hx, hy, hx.ne', hy.ne', Fin.ext_iff, Int.ofNat_inj]

theorem bzLinearOrder_posEntry_lt_posEntry_iff {r n : ℕ} {i j : Fin n} {c d : Fin r}
    (hc : 0 < c.val) (hd : 0 < d.val) :
    (bzLinearOrder r n).lt (ColoredEntry.posEntry i c) (ColoredEntry.posEntry j d) ↔
      j < i ∨ (i = j ∧ d < c) := by
  rw [bzLinearOrder_lt_iff]; simp [hc, hd, hc.ne', hd.ne', Fin.succ_lt_succ_iff, Fin.succ_inj]

@[simp, grind =]
theorem bzLinearOrder_lt_castSucc_iff {r n : ℕ} (x y : ColoredEntry r n) :
    (bzLinearOrder r (n + 1)).lt x.castSucc y.castSucc ↔ (bzLinearOrder r n).lt x y := Iff.rfl

/-- The Biagioli--Zeng ordering `bzLinearOrder r n` is positive-dominant. -/
theorem isPositiveDominant_bzLinearOrder (r n : ℕ) [NeZero r] :
    IsPositiveDominant (bzLinearOrder r n) :=
  ⟨fun _ _ hij ↦ (bzLinearOrder_lt_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, hij⟩)),
    fun _ _ _ hc ↦ (bzLinearOrder_lt_iff _ _).mpr (Or.inl ⟨hc, rfl⟩)⟩

/-- Under `bzLinearOrder r n`, `ColoredEntry.ofFin (Fin.last n)` ($n^0$) is strictly greater than
every other entry in $\mathfrak{C}(r, n)$. -/
theorem bzLinearOrder_lt_ofFin_last {r n : ℕ} [NeZero r] {x : ColoredEntry r n}
    (hx : x ≠ ColoredEntry.ofFin (Fin.last n)) :
    (bzLinearOrder r n).lt x (ColoredEntry.ofFin (Fin.last n)) := by
  rw [bzLinearOrder_lt_iff]
  rcases Nat.eq_zero_or_pos x.color.val with hc | hc
  · refine Or.inr (Or.inl ⟨hc, rfl, lt_of_le_of_ne (Fin.le_last _) fun hv ↦ hx ?_⟩)
    rw [ColoredEntry.eq_ofFin_of_color_eq_zero hc, hv]
    rfl
  · exact Or.inl ⟨hc, rfl⟩

theorem bzLinearOrder_le_ofFin_last {r n : ℕ} [NeZero r] (x : ColoredEntry r n) :
    (bzLinearOrder r n).le x (ColoredEntry.ofFin (Fin.last n)) := by
  rw [le_iff_lt_or_eq_of]
  exact if hx : x = ColoredEntry.ofFin (Fin.last n) then Or.inr hx
    else Or.inl (bzLinearOrder_lt_ofFin_last hx)

/-- In `bzLinearOrder r (n + 1)`, any positive-colored top-base entry `(n + 1)^c` is strictly
smaller than every entry with base value `< n + 1`. -/
theorem bzLinearOrder_posEntry_last_lt {r n : ℕ} {x : ColoredEntry r (n + 1)} {c : Fin r}
    (hc : 0 < c.val) (hx : x.val.val < n + 1) :
    (bzLinearOrder r (n + 1)).lt (ColoredEntry.posEntry (Fin.last n) c) x := by
  rw [bzLinearOrder_lt_iff]
  rcases Nat.eq_zero_or_pos x.color.val with hxc | hxc
  · exact Or.inl ⟨hc, hxc⟩
  · exact Or.inr (Or.inr ⟨hc, hxc, Or.inl (by simp [Fin.lt_def, hx])⟩)

/-- Rank key for $2^1 < 1^2 < 3^2 < 3^1 < 2^2 < 1^1 < 0 < 1 < 2 < 3$ on $\mathfrak{C}(3, 3)$. -/
def customPosDomRank (x : ColoredEntry 3 3) : ℕ :=
  match x.val.val, x.color.val with
  | 2, 1 => 0 | 1, 2 => 1 | 3, 2 => 2 | 3, 1 => 3 | 2, 2 => 4
  | 1, 1 => 5 | 0, _ => 6 | 1, 0 => 7 | 2, 0 => 8 | _, _ => 9

/-- Custom positive-dominant linear order on $\mathfrak{C}(3, 3)$. -/
@[instance_reducible]
def customPosDomOrder : LinearOrder (ColoredEntry 3 3) :=
  LinearOrder.lift' customPosDomRank (by decide)

theorem isPositiveDominant_customPosDomOrder : IsPositiveDominant customPosDomOrder :=
  ⟨by decide, by decide⟩

/-- Verification of the full 10-element chain and distinctness from AR and BZ orderings. -/
theorem customPosDomOrder_chain_witness :
    let e := ColoredEntry.posEntry (r := 3) (n := 3)
    let u := ColoredEntry.ofFin (r := 3) (n := 3)
    customPosDomOrder.lt (e 1 1) (e 0 2) ∧ customPosDomOrder.lt (e 0 2) (e 2 2) ∧
      customPosDomOrder.lt (e 2 2) (e 2 1) ∧ customPosDomOrder.lt (e 2 1) (e 1 2) ∧
      customPosDomOrder.lt (e 1 2) (e 0 1) ∧ customPosDomOrder.lt (e 0 1) ColoredEntry.zero ∧
      customPosDomOrder.lt ColoredEntry.zero (u 1) ∧ customPosDomOrder.lt (u 1) (u 2) ∧
      customPosDomOrder.lt (u 2) (u 3) ∧
      customPosDomOrder ≠ arLinearOrder 3 3 ∧ customPosDomOrder ≠ bzLinearOrder 3 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_, ?_⟩
  · intro h
    have hlt : (arLinearOrder 3 3).lt (ColoredEntry.posEntry 1 1) (ColoredEntry.posEntry 0 2) := by
      rw [← h]; decide
    exact absurd hlt (by decide)
  · intro h
    have hlt : (bzLinearOrder 3 3).lt (ColoredEntry.posEntry 1 1) (ColoredEntry.posEntry 2 2) := by
      rw [← h]; decide
    exact absurd hlt (by decide)

/-! ### Colored permutation statistics and $r = 1$ classical specialization -/

section ColoredStats
variable {r n : ℕ}

/-- The $\mathcal{O}$-descent set $\mathrm{Des}_{\mathcal{O}}(\gamma)$. -/
def descentSet [NeZero r] (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ O.lt (γ.extEntry j.succ) (γ.extEntry j.castSucc)

@[simp, grind =]
theorem mem_descentSet_iff [NeZero r] (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (j : Fin n) :
    j ∈ descentSet O γ ↔ O.lt (γ.extEntry j.succ) (γ.extEntry j.castSucc) := by
  simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]

@[grind =]
theorem zero_mem_descentSet_iff [NeZero r] (O : LinearOrder (ColoredEntry r (n + 1)))
    (γ : ColoredPerm r (n + 1)) :
    (0 : Fin (n + 1)) ∈ descentSet O γ ↔ O.lt (γ.entry 0) ColoredEntry.zero := by
  rw [mem_descentSet_iff, Fin.succ_zero_eq_one, Fin.castSucc_zero, ColoredPerm.extEntry_zero]; rfl

theorem IsPositiveDominant.zero_mem_descentSet_iff [NeZero r]
    {O : LinearOrder (ColoredEntry r (n + 1))} (hO : IsPositiveDominant O)
    (γ : ColoredPerm r (n + 1)) :
    (0 : Fin (n + 1)) ∈ descentSet O γ ↔ 0 < (γ.colorVec 0).val := by
  rw [Papers.arxiv_2408_13941.zero_mem_descentSet_iff, hO.lt_zero_iff, ColoredPerm.entry_color]

@[grind =]
theorem succ_mem_descentSet_iff [NeZero r] (O : LinearOrder (ColoredEntry r (n + 1)))
    (γ : ColoredPerm r (n + 1)) (j : Fin n) :
    j.succ ∈ descentSet O γ ↔ O.lt (γ.entry j.succ) (γ.entry j.castSucc) := by
  rw [mem_descentSet_iff, ColoredPerm.extEntry_succ, Fin.castSucc_succ, ColoredPerm.extEntry_succ]

/-- The $\mathcal{O}$-descent number $\mathrm{des}_{\mathcal{O}}(\gamma)$. -/
def des [NeZero r] (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) : ℕ :=
  (descentSet O γ).card

theorem des_def [NeZero r] (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    des O γ = (descentSet O γ).card := rfl

@[simp, grind =]
theorem descentSet_zero_len [NeZero r] (O : LinearOrder (ColoredEntry r 0))
    (γ : ColoredPerm r 0) : descentSet O γ = ∅ := by
  ext i; exact Fin.elim0 i

@[simp, grind =]
theorem des_zero_len [NeZero r] (O : LinearOrder (ColoredEntry r 0))
    (γ : ColoredPerm r 0) : des O γ = 0 := by
  rw [des_def, descentSet_zero_len, Finset.card_empty]

theorem des_le [NeZero r] (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    des O γ ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The $\mathcal{O}$-major index $\mathrm{maj}_{\mathcal{O}}(\gamma)$. -/
def maj [NeZero r] (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) : ℕ :=
  ∑ j ∈ descentSet O γ, j.val

theorem maj_def [NeZero r] (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    maj O γ = ∑ j ∈ descentSet O γ, j.val := rfl

theorem maj_lt_mul_des_of_pos [NeZero r] (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (hpos : 0 < des O γ) : maj O γ < n * des O γ :=
  calc
    maj O γ = ∑ j ∈ descentSet O γ, j.val := rfl
    _ < ∑ _j ∈ descentSet O γ, n :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hpos) fun j _ ↦ j.isLt
    _ = n * des O γ := by rw [Finset.sum_const, smul_eq_mul, mul_comm, des_def]

/-- Upper bound `maj O γ ≤ n * des O γ`. -/
theorem maj_le_mul_des [NeZero r] (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    maj O γ ≤ n * des O γ := by
  rcases Nat.eq_zero_or_pos (des O γ) with h0 | hpos
  · simp [maj, h0, Finset.card_eq_zero.mp h0]
  · exact (maj_lt_mul_des_of_pos O γ hpos).le

/-- The $\mathcal{O}$-inversion number $\mathrm{inv}_{\mathcal{O}}(\gamma)$. -/
def inv (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ O.lt (γ.entry p.2) (γ.entry p.1)).card

theorem inv_def (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    inv O γ = (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ O.lt (γ.entry p.2) (γ.entry p.1)).card := rfl

/-- The $\mathcal{O}$-length $\mathrm{len}_{\mathcal{O}}(\gamma)$. -/
def len (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) : ℕ :=
  inv O γ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (γ.colorVec i).val),
    ((γ.perm i).val + (γ.colorVec i).val)

theorem len_def (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    len O γ = inv O γ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (γ.colorVec i).val),
      ((γ.perm i).val + (γ.colorVec i).val) := rfl

theorem len_summand_eq_one_based (γ : ColoredPerm r n) (i : Fin n) :
    (γ.perm i).val + (γ.colorVec i).val = ((γ.perm i).val + 1) + (γ.colorVec i).val - 1 := by
  omega

/-- 1-based formulation of `len O γ` matching $\mathrm{inv}_{\mathcal{O}}(\gamma) +
\sum_{c_i > 0} (\pi(i) + c_i - 1)$. -/
theorem len_eq_inv_add_sum_one_based (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    len O γ = inv O γ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < (γ.colorVec i).val),
      (((γ.perm i).val + 1) + (γ.colorVec i).val - 1) := by
  rw [len_def]
  exact congrArg (inv O γ + ·) (Finset.sum_congr rfl fun i _ ↦ len_summand_eq_one_based γ i)

/-- The subset inversion number $\mathrm{inv}_{\mathcal{O}}(\gamma[B])$. -/
def subsetInv (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n)
    (B : Finset (ColoredEntry r n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ γ.entry p.1 ∈ B ∧ γ.entry p.2 ∈ B ∧ O.lt (γ.entry p.2) (γ.entry p.1)).card

theorem subsetInv_def (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n)
    (B : Finset (ColoredEntry r n)) :
    subsetInv O γ B = (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ γ.entry p.1 ∈ B ∧ γ.entry p.2 ∈ B ∧ O.lt (γ.entry p.2) (γ.entry p.1)).card :=
  rfl

@[simp, grind =] theorem subsetInv_univ (O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    subsetInv O γ Finset.univ = inv O γ := by simp [subsetInv, inv]
@[simp, grind =] theorem subsetInv_empty (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) : subsetInv O γ ∅ = 0 := by simp [subsetInv]

/-! #### Specialization to $r = 1$ (uncolored symmetric group $S_n$) -/

/-- For $r = 1$ and positive-dominant `O`, `0` is not a descent of `γ : ColoredPerm 1 (n + 1)`. -/
theorem zero_notMem_descentSet_one {O : LinearOrder (ColoredEntry 1 (n + 1))}
    (hO : IsPositiveDominant O) (γ : ColoredPerm 1 (n + 1)) :
    (0 : Fin (n + 1)) ∉ descentSet O γ := by
  rw [hO.zero_mem_descentSet_iff]; have := Fin.val_eq_zero (γ.colorVec 0); omega

theorem descentSet_one_eq_map {O : LinearOrder (ColoredEntry 1 (n + 1))}
    (hO : IsPositiveDominant O) (γ : ColoredPerm 1 (n + 1)) :
    descentSet O γ =
      (Finset.univ.filter fun j : Fin n ↦ γ.perm j.succ < γ.perm j.castSucc).map
        (Fin.succEmb n) := by
  ext i
  refine Fin.cases (by simp [zero_notMem_descentSet_one hO γ]) (fun j ↦ ?_) i
  rw [succ_mem_descentSet_iff,
    hO.lt_iff_val_lt_of_color_eq_zero (Fin.val_eq_zero _) (Fin.val_eq_zero _)]
  simp [Fin.succ_lt_succ_iff]

theorem des_one_eq_descentCount {O : LinearOrder (ColoredEntry 1 n)}
    (hO : IsPositiveDominant O) (γ : ColoredPerm 1 n) : des O γ = γ.perm.descentCount := by
  rcases n with _ | m
  · simp [des, descentSet, Equiv.Perm.descentCount, Equiv.Perm.descentSet]
  · rw [des_def, descentSet_one_eq_map hO γ, Finset.card_map,
      Equiv.Perm.descentCount_succ_eq_card_filter]

theorem maj_one_eq_majorIndex {O : LinearOrder (ColoredEntry 1 n)}
    (hO : IsPositiveDominant O) (γ : ColoredPerm 1 n) : maj O γ = γ.perm.majorIndex := by
  rcases n with _ | m
  · simp [maj, descentSet, Equiv.Perm.majorIndex, Equiv.Perm.descentSet]
  · rw [maj_def, descentSet_one_eq_map hO γ, Finset.sum_map,
      Equiv.Perm.majorIndex_succ_eq_sum_filter]; rfl

theorem inv_one_eq_invCount {O : LinearOrder (ColoredEntry 1 n)}
    (hO : IsPositiveDominant O) (γ : ColoredPerm 1 n) : inv O γ = γ.perm.invCount := by
  rw [inv_def, Equiv.Perm.invCount_eq_card_filter]; congr 1; ext ⟨i, j⟩
  simp [hO.lt_iff_val_lt_of_color_eq_zero (Fin.val_eq_zero _) (Fin.val_eq_zero _),
    Fin.succ_lt_succ_iff]

theorem len_one_eq_invCount {O : LinearOrder (ColoredEntry 1 n)}
    (hO : IsPositiveDominant O) (γ : ColoredPerm 1 n) : len O γ = γ.perm.invCount := by
  rw [len_def, inv_one_eq_invCount hO γ]
  have hemp : (Finset.univ.filter fun i : Fin n ↦ 0 < (γ.colorVec i).val) = ∅ := by ext i; simp
  rw [hemp]; simp

end ColoredStats

theorem stats_customPosDomOrder_witness :
    let γ : ColoredPerm 3 3 :=
      ⟨mkPermFin ![2, 0, 1] ![1, 2, 0] (by decide) (by decide), ![1, 2, 2]⟩
    descentSet customPosDomOrder γ = ({0, 1} : Finset (Fin 3)) ∧
      des customPosDomOrder γ = 2 ∧ maj customPosDomOrder γ = 1 ∧
      inv customPosDomOrder γ = 1 ∧ len customPosDomOrder γ = 9 := by decide

theorem subsetInv_arLinearOrder_witness :
    let γ : ColoredPerm 3 6 :=
      ⟨mkPermFin ![0, 5, 2, 3, 1, 4] ![0, 4, 2, 3, 5, 1] (by decide) (by decide),
        ![0, 1, 1, 0, 2, 2]⟩
    let B : Finset (ColoredEntry 3 6) :=
      {ColoredEntry.ofFin 1, ColoredEntry.posEntry 1 2, ColoredEntry.posEntry 2 1,
        ColoredEntry.posEntry 3 2}
    inv (arLinearOrder 3 6) γ = 11 ∧ subsetInv (arLinearOrder 3 6) γ B = 3 := by decide

/-! ### Order rank `orderRank` and subset reordering `reorderSubset` ($\gamma[\mathcal{O}(B)]$) -/

section OrderRankAndReorder

/-- The 1-based order rank $\mathcal{O}_S(a) = 1 + \#\{b \in S \mid b <_{\mathcal{O}} a\}$. -/
def orderRank {α : Type*} (O : LinearOrder α) (S : Finset α) (a : α) : ℕ :=
  1 + (S.filter fun b ↦ O.lt b a).card

theorem orderRank_def {α : Type*} (O : LinearOrder α) (S : Finset α) (a : α) :
    orderRank O S a = 1 + (S.filter fun b ↦ O.lt b a).card := rfl

theorem orderRank_pos {α : Type*} (O : LinearOrder α) (S : Finset α) (a : α) :
    0 < orderRank O S a := by rw [orderRank_def]; omega

theorem orderRank_le_card {α : Type*} (O : LinearOrder α) {S : Finset α} {a : α} (ha : a ∈ S) :
    orderRank O S a ≤ S.card := by
  classical
  have hnot : a ∉ S.filter (fun b ↦ O.lt b a) := fun h ↦ lt_irrefl_of O a (Finset.mem_filter.mp h).2
  have hsub : insert a (S.filter fun b ↦ O.lt b a) ⊆ S :=
    Finset.insert_subset ha (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, add_comm] at hcard; exact hcard

theorem orderRank_mem_Icc {α : Type*} (O : LinearOrder α) {S : Finset α} {a : α} (ha : a ∈ S) :
    orderRank O S a ∈ Finset.Icc 1 S.card :=
  Finset.mem_Icc.mpr ⟨orderRank_pos O S a, orderRank_le_card O ha⟩

private lemma orderRank_lt_of_lt {α : Type*} (O : LinearOrder α) {S : Finset α} {a b : α}
    (ha : a ∈ S) (hab : O.lt a b) : orderRank O S a < orderRank O S b := by
  rw [orderRank_def, orderRank_def, Nat.add_lt_add_iff_left]
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      lt_trans_of O (Finset.mem_filter.mp hx).2 hab⟩
  · have ha_mem : a ∈ S.filter (fun x ↦ O.lt x b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    exact lt_irrefl_of O a (Finset.mem_filter.mp (hsub ha_mem)).2

theorem orderRank_lt_iff {α : Type*} (O : LinearOrder α) {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) : O.lt a b ↔ orderRank O S a < orderRank O S b := by
  refine ⟨orderRank_lt_of_lt O ha, fun hlt ↦ ?_⟩
  rcases lt_trichotomy_of O a b with hab | rfl | hba
  · exact hab
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (lt_asymm (orderRank_lt_of_lt O hb hba))

theorem orderRank_eq_iff {α : Type*} (O : LinearOrder α) {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) : orderRank O S a = orderRank O S b ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy_of O a b with hab | rfl | hba
  · exact absurd heq (orderRank_lt_of_lt O ha hab).ne
  · rfl
  · exact absurd heq (orderRank_lt_of_lt O hb hba).ne'

theorem orderRank_le_iff {α : Type*} (O : LinearOrder α) {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) : O.le a b ↔ orderRank O S a ≤ orderRank O S b := by
  rw [← not_lt_of O, orderRank_lt_iff O hb ha, not_lt]

theorem orderRank_orderIsoOfFin {α : Type*} (O : LinearOrder α) (S : Finset α) (i : Fin S.card) :
    orderRank O S ((@Finset.orderIsoOfFin α O S S.card rfl) i).val = i.val + 1 := by
  let _ : LinearOrder α := O
  let e : Fin S.card ≃o {x // x ∈ S} := Finset.orderIsoOfFin S rfl
  have hbij : (S.filter fun b ↦ O.lt b (e i).val).card =
      (Finset.univ.filter fun j : Fin S.card ↦ j < i).card := by
    refine Finset.card_bij (fun b hb ↦ e.symm ⟨b, (Finset.mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩; rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hb.2
    · intro b₁ _ b₂ _ heq; exact congrArg Subtype.val (e.symm.injective heq)
    · intro j hj; rw [Finset.mem_filter] at hj
      exact ⟨(e j).val, Finset.mem_filter.mpr ⟨(e j).2, e.lt_iff_lt.mpr hj.2⟩, e.symm_apply_apply j⟩
  have hfin : (Finset.univ.filter fun j : Fin S.card ↦ j < i) = Finset.Iio i := by ext j; simp
  rw [orderRank_def, hbij, hfin, Fin.card_Iio, add_comm]

/-- For `x : {a // a ∈ S}`, `orderRank O S x.val` equals the `orderIsoOfFin` index + `1`. -/
theorem orderRank_subtype_eq {α : Type*} (O : LinearOrder α) (S : Finset α) (x : {a // a ∈ S}) :
    orderRank O S x.val = ((@Finset.orderIsoOfFin α O S S.card rfl).symm x).val + 1 := by
  let e := @Finset.orderIsoOfFin α O S S.card rfl
  have hx : x.val = (e (e.symm x)).val := congrArg Subtype.val (e.apply_symm_apply x).symm
  rw [hx, orderRank_orderIsoOfFin]

/-- Bijection `{a // a ∈ S} ≃ {k // k ∈ Finset.Icc 1 S.card}` induced by `orderRank O S`. -/
def orderRankEquivIcc {α : Type*} (O : LinearOrder α) (S : Finset α) :
    {a // a ∈ S} ≃ {k // k ∈ Finset.Icc 1 S.card} where
  toFun x := ⟨orderRank O S x.val, orderRank_mem_Icc O x.2⟩
  invFun k :=
    (@Finset.orderIsoOfFin α O S S.card rfl)
      ⟨k.val - 1, by have hk := Finset.mem_Icc.mp k.2; omega⟩
  left_inv x := by
    let e := @Finset.orderIsoOfFin α O S S.card rfl
    have hr : orderRank O S x.val = (e.symm x).val + 1 := orderRank_subtype_eq O S x
    have hlt : orderRank O S x.val - 1 < S.card := by
      have := orderRank_le_card O x.2; have := orderRank_pos O S x.val; omega
    have hidx : (⟨orderRank O S x.val - 1, hlt⟩ : Fin S.card) = e.symm x :=
      Fin.ext (by dsimp; omega)
    exact Subtype.ext (congrArg Subtype.val ((congrArg e hidx).trans (e.apply_symm_apply x)))
  right_inv k := by
    ext1; have hk := Finset.mem_Icc.mp k.2; simp only [orderRank_orderIsoOfFin]; omega

theorem image_orderRank_eq_Icc {α : Type*} (O : LinearOrder α) (S : Finset α) :
    S.image (orderRank O S) = Finset.Icc 1 S.card := by
  ext k; simp only [Finset.mem_image]
  refine ⟨fun ⟨a, ha, hka⟩ ↦ hka ▸ orderRank_mem_Icc O ha, fun hk ↦ ?_⟩
  let x := (orderRankEquivIcc O S).symm ⟨k, hk⟩
  exact ⟨x.val, x.2, congrArg Subtype.val ((orderRankEquivIcc O S).apply_symm_apply ⟨k, hk⟩)⟩

theorem orderRank_finset_witness :
    let S : Finset ℕ := {1, 2, 3}
    let O : LinearOrder ℕ := inferInstance
    let P : LinearOrder ℕ :=
      LinearOrder.lift' (fun k : ℕ ↦ if k = 3 then (0 : ℕ) else k + 1) (by
        intro a b h; by_cases ha : a = 3 <;> by_cases hb : b = 3 <;> simp_all)
    orderRank O S 2 = 2 ∧ orderRank P S 2 = 3 := by decide

/-! #### Rank-matching equivalence and subset reordering $\gamma[\mathcal{O}(B)]$ -/

/-- The computable rank-matching bijection `{x // x ∈ B} ≃ {x // x ∈ B}` from `P` to `O`. -/
def rankTransferEquiv {α : Type*} (P O : LinearOrder α) (B : Finset α) :
    {x // x ∈ B} ≃ {x // x ∈ B} :=
  (@Finset.orderIsoOfFin α P B B.card rfl).toEquiv.symm.trans
    (@Finset.orderIsoOfFin α O B B.card rfl).toEquiv

@[simp, grind =] theorem rankTransferEquiv_symm {α : Type*} (P O : LinearOrder α) (B : Finset α) :
    (rankTransferEquiv P O B).symm = rankTransferEquiv O P B := rfl

@[simp, grind =] theorem rankTransferEquiv_apply_symm {α : Type*} (P O : LinearOrder α)
    (B : Finset α) (x : {x // x ∈ B}) :
    rankTransferEquiv O P B (rankTransferEquiv P O B x) = x :=
  (rankTransferEquiv P O B).symm_apply_apply x

theorem orderRank_rankTransferEquiv {α : Type*} (P O : LinearOrder α) (B : Finset α)
    (x : {x // x ∈ B}) : orderRank O B (rankTransferEquiv P O B x).val = orderRank P B x.val := by
  let i : Fin B.card := (@Finset.orderIsoOfFin α P B B.card rfl).toEquiv.symm x
  have hval : (rankTransferEquiv P O B x).val =
      ((@Finset.orderIsoOfFin α O B B.card rfl) i).val := rfl
  rw [hval, orderRank_orderIsoOfFin, orderRank_subtype_eq]; rfl

theorem lt_rankTransferEquiv_iff {α : Type*} (P O : LinearOrder α) (B : Finset α)
    (x y : {x // x ∈ B}) :
    O.lt (rankTransferEquiv P O B x).val (rankTransferEquiv P O B y).val ↔ P.lt x.val y.val := by
  rw [orderRank_lt_iff O (rankTransferEquiv P O B x).2 (rankTransferEquiv P O B y).2,
    orderRank_rankTransferEquiv, orderRank_rankTransferEquiv, ← orderRank_lt_iff P x.2 y.2]

/-- Computable inverse of `γ.entry` on `Finset.univ.image γ.entry` via `γ.perm.symm`. -/
def entryIndex {r n : ℕ} (γ : ColoredPerm r n) (x : ColoredEntry r n)
    (hx : x ∈ Finset.univ.image γ.entry) : Fin n :=
  γ.perm.symm ⟨x.val.val - 1, by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; simp⟩

theorem entry_entryIndex {r n : ℕ} (γ : ColoredPerm r n) {x : ColoredEntry r n}
    (hx : x ∈ Finset.univ.image γ.entry) : γ.entry (entryIndex γ x hx) = x := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  have hidx : entryIndex γ (γ.entry j) hx = j := by simp [entryIndex]
  rw [hidx]

/-- Action of the rank-matching rearrangement on `{i : Fin n | γ.entry i ∈ B}`. -/
def reorderPosFun {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) (i : Fin n) : Fin n :=
  if hi : γ.entry i ∈ B then
    entryIndex γ (rankTransferEquiv P O B ⟨γ.entry i, hi⟩).val
      (hB (rankTransferEquiv P O B ⟨γ.entry i, hi⟩).2)
  else i

theorem reorderPosFun_inv {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) (i : Fin n) :
    reorderPosFun O P γ B hB (reorderPosFun P O γ B hB i) = i := by
  by_cases hi : γ.entry i ∈ B
  · have hstep1 : reorderPosFun P O γ B hB i =
        entryIndex γ (rankTransferEquiv P O B ⟨γ.entry i, hi⟩).val
          (hB (rankTransferEquiv P O B ⟨γ.entry i, hi⟩).2) := by
      dsimp [reorderPosFun]; split_ifs; rfl
    rw [hstep1]
    set y := rankTransferEquiv P O B ⟨γ.entry i, hi⟩
    set k := entryIndex γ y.val (hB y.2)
    have hent : γ.entry k = y.val := entry_entryIndex γ (hB y.2)
    have hyB : γ.entry k ∈ B := hent.symm ▸ y.2
    have hstep2 : reorderPosFun O P γ B hB k =
        entryIndex γ (rankTransferEquiv O P B ⟨γ.entry k, hyB⟩).val
          (hB (rankTransferEquiv O P B ⟨γ.entry k, hyB⟩).2) := by
      dsimp [reorderPosFun]; split_ifs; rfl
    rw [hstep2]
    have hsub : (⟨γ.entry k, hyB⟩ : {x // x ∈ B}) = y := Subtype.ext hent
    have hback : (rankTransferEquiv O P B ⟨γ.entry k, hyB⟩).val = γ.entry i := by
      rw [hsub]; exact congrArg Subtype.val (rankTransferEquiv_apply_symm P O B ⟨γ.entry i, hi⟩)
    exact γ.entry_injective ((entry_entryIndex γ _).trans hback)
  · have hstep1 : reorderPosFun P O γ B hB i = i := by simp [reorderPosFun, hi]
    rw [hstep1]; simp [reorderPosFun, hi]

/-- Position permutation on `Fin n` implementing `reorderSubset`. -/
def reorderPosPerm {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) : Equiv.Perm (Fin n) :=
  ⟨reorderPosFun P O γ B hB, reorderPosFun O P γ B hB,
    reorderPosFun_inv P O γ B hB, reorderPosFun_inv O P γ B hB⟩

/-- Subset-reordered colored permutation $\eta = \gamma[\mathcal{O}(B)]$. -/
def reorderSubset {r n : ℕ} (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n)
    (B : Finset (ColoredEntry r n)) (hB : B ⊆ Finset.univ.image γ.entry) : ColoredPerm r n :=
  ⟨γ.perm * reorderPosPerm P O γ B hB, fun i ↦ γ.colorVec (reorderPosPerm P O γ B hB i)⟩

private lemma entry_reorderSubset_eq_comp {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) (i : Fin n) :
    (reorderSubset P O γ B hB).entry i = γ.entry (reorderPosPerm P O γ B hB i) := by ext <;> rfl

theorem entry_reorderSubset {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) (i : Fin n) :
    (reorderSubset P O γ B hB).entry i =
      if hi : γ.entry i ∈ B then (rankTransferEquiv P O B ⟨γ.entry i, hi⟩).val else γ.entry i := by
  rw [entry_reorderSubset_eq_comp]; change γ.entry (reorderPosFun P O γ B hB i) = _
  dsimp [reorderPosFun]; split_ifs with hi <;> [exact entry_entryIndex γ _; rfl]

theorem entry_reorderSubset_of_mem {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) {i : Fin n} (hi : γ.entry i ∈ B) :
    (reorderSubset P O γ B hB).entry i = (rankTransferEquiv P O B ⟨γ.entry i, hi⟩).val := by
  rw [entry_reorderSubset]; split_ifs; rfl

theorem entry_reorderSubset_mem {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) {i : Fin n} (hi : γ.entry i ∈ B) :
    (reorderSubset P O γ B hB).entry i ∈ B := by
  rw [entry_reorderSubset_of_mem P O γ B hB hi]
  exact (rankTransferEquiv P O B ⟨γ.entry i, hi⟩).2

theorem entry_reorderSubset_of_notMem {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) {i : Fin n} (hi : γ.entry i ∉ B) :
    (reorderSubset P O γ B hB).entry i = γ.entry i := by
  simp [entry_reorderSubset, hi]

@[simp, grind =] theorem entry_reorderSubset_mem_iff {r n : ℕ}
    (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) (i : Fin n) :
    (reorderSubset P O γ B hB).entry i ∈ B ↔ γ.entry i ∈ B := by
  by_cases hi : γ.entry i ∈ B
  · exact ⟨fun _ ↦ hi, entry_reorderSubset_mem P O γ B hB⟩
  · rw [entry_reorderSubset_of_notMem P O γ B hB hi]

/-- Rank-matching property of `reorderSubset`: $\mathcal{O}_B(\eta(i)) =
\mathcal{P}_B(\gamma(i))$. -/
theorem orderRank_entry_reorderSubset {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) {i : Fin n} (hi : γ.entry i ∈ B) :
    orderRank O B ((reorderSubset P O γ B hB).entry i) = orderRank P B (γ.entry i) := by
  rw [entry_reorderSubset_of_mem P O γ B hB hi]
  exact orderRank_rankTransferEquiv P O B ⟨γ.entry i, hi⟩

theorem lt_entry_reorderSubset_iff {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) {i j : Fin n} (hi : γ.entry i ∈ B) (hj : γ.entry j ∈ B) :
    O.lt ((reorderSubset P O γ B hB).entry i) ((reorderSubset P O γ B hB).entry j) ↔
      P.lt (γ.entry i) (γ.entry j) := by
  rw [entry_reorderSubset_of_mem P O γ B hB hi, entry_reorderSubset_of_mem P O γ B hB hj]
  exact lt_rankTransferEquiv_iff P O B ⟨γ.entry i, hi⟩ ⟨γ.entry j, hj⟩

@[simp, grind =] theorem image_entry_reorderSubset {r n : ℕ}
    (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) :
    Finset.univ.image (reorderSubset P O γ B hB).entry = Finset.univ.image γ.entry := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, entry_reorderSubset_eq_comp]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨reorderPosPerm P O γ B hB i, hi⟩,
    fun ⟨j, hj⟩ ↦ ⟨(reorderPosPerm P O γ B hB).symm j, by simpa using hj⟩⟩

@[simp, grind =] theorem colWeight_reorderSubset {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) :
    (reorderSubset P O γ B hB).colWeight = γ.colWeight := by
  simpa [ColoredPerm.colWeight, reorderSubset] using
    Equiv.sum_comp (reorderPosPerm P O γ B hB) (fun i : Fin n ↦ (γ.colorVec i).val)

/-- Subset inversion invariance: $\mathrm{inv}_{\mathcal{O}}(\gamma[\mathcal{O}(B)][B]) =
\mathrm{inv}_{\mathcal{P}}(\gamma[B])$. -/
theorem subsetInv_reorderSubset {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n))
    (hB : B ⊆ Finset.univ.image γ.entry) :
    subsetInv O (reorderSubset P O γ B hB) B = subsetInv P γ B := by
  rw [subsetInv_def, subsetInv_def]; congr 1; ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, entry_reorderSubset_mem_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun hi ↦ and_congr_right fun hj ↦
    lt_entry_reorderSubset_iff P O γ B hB hj hi

@[simp, grind =] theorem reorderSubset_symm {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) (B : Finset (ColoredEntry r n)) (hB : B ⊆ Finset.univ.image γ.entry)
    (hB' : B ⊆ Finset.univ.image (reorderSubset P O γ B hB).entry :=
      (image_entry_reorderSubset P O γ B hB).symm ▸ hB) :
    reorderSubset O P (reorderSubset P O γ B hB) B hB' = γ := by
  refine ColoredPerm.ext_entry fun i ↦ ?_
  by_cases hi : γ.entry i ∈ B
  · have hi' : (reorderSubset P O γ B hB).entry i ∈ B := entry_reorderSubset_mem P O γ B hB hi
    have hsub : (⟨(reorderSubset P O γ B hB).entry i, hi'⟩ : {x // x ∈ B}) =
        rankTransferEquiv P O B ⟨γ.entry i, hi⟩ :=
      Subtype.ext (entry_reorderSubset_of_mem P O γ B hB hi)
    rw [entry_reorderSubset_of_mem O P _ B hB' hi', hsub]
    exact congrArg Subtype.val (rankTransferEquiv_apply_symm P O B ⟨γ.entry i, hi⟩)
  · have hi' : (reorderSubset P O γ B hB).entry i ∉ B := by rwa [entry_reorderSubset_mem_iff]
    rw [entry_reorderSubset_of_notMem O P _ B hB' hi',
      entry_reorderSubset_of_notMem P O γ B hB hi]

/-! #### Positive-colored subset reordering `reorderPosColors` -/

/-- The subset $\{\gamma(i) \mid c_i > 0\} \subseteq \mathfrak{C}(r, n)$ of positive-colored
entries occurring in `γ : ColoredPerm r n`. -/
def posColorEntries {r n : ℕ} (γ : ColoredPerm r n) : Finset (ColoredEntry r n) :=
  (Finset.univ.filter fun i : Fin n ↦ 0 < (γ.colorVec i).val).image γ.entry

theorem posColorEntries_subset_image_entry {r n : ℕ} (γ : ColoredPerm r n) :
    posColorEntries γ ⊆ Finset.univ.image γ.entry :=
  Finset.image_subset_image (Finset.filter_subset _ _)

theorem color_pos_of_mem_posColorEntries {r n : ℕ} {γ : ColoredPerm r n} {x : ColoredEntry r n}
    (hx : x ∈ posColorEntries γ) : 0 < x.color.val := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2

@[simp, grind =] theorem entry_mem_posColorEntries_iff {r n : ℕ} (γ : ColoredPerm r n) (i : Fin n) :
    γ.entry i ∈ posColorEntries γ ↔ 0 < (γ.colorVec i).val := by
  simp only [posColorEntries, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    ColoredPerm.entry_inj]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

theorem len_eq_inv_add_sum_posColorEntries {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) :
    len O γ = inv O γ + ∑ x ∈ posColorEntries γ, (x.val.val + x.color.val - 1) := by
  rw [len_def, posColorEntries, Finset.sum_image fun i _ j _ h ↦ γ.entry_injective h]
  refine congrArg (inv O γ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [ColoredPerm.entry_val_val, ColoredPerm.entry_color]; omega

/-- Reordering `posColorEntries γ` from `P` to `O` while keeping color-$0$ entries fixed. -/
def reorderPosColors {r n : ℕ} (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    ColoredPerm r n :=
  reorderSubset P O γ (posColorEntries γ) (posColorEntries_subset_image_entry γ)

@[simp, grind =] theorem colorVec_pos_reorderPosColors_iff {r n : ℕ}
    (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) (i : Fin n) :
    0 < ((reorderPosColors P O γ).colorVec i).val ↔ 0 < (γ.colorVec i).val := by
  by_cases hi : 0 < (γ.colorVec i).val
  · have hmem' := entry_reorderSubset_mem P O γ (posColorEntries γ)
      (posColorEntries_subset_image_entry γ) ((entry_mem_posColorEntries_iff γ i).mpr hi)
    exact ⟨fun _ ↦ hi, fun _ ↦ color_pos_of_mem_posColorEntries hmem'⟩
  · have hnot : γ.entry i ∉ posColorEntries γ := by rwa [entry_mem_posColorEntries_iff]
    have heq : (reorderPosColors P O γ).entry i = γ.entry i :=
      entry_reorderSubset_of_notMem P O γ (posColorEntries γ)
        (posColorEntries_subset_image_entry γ) hnot
    exact (congrArg (fun x : ColoredEntry r n ↦ 0 < x.color.val) heq).to_iff

@[simp, grind =] theorem colorVec_eq_zero_reorderPosColors_iff {r n : ℕ}
    (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) (i : Fin n) :
    ((reorderPosColors P O γ).colorVec i).val = 0 ↔ (γ.colorVec i).val = 0 := by
  have h := colorVec_pos_reorderPosColors_iff P O γ i; omega

@[simp, grind =] theorem posColorEntries_reorderPosColors {r n : ℕ}
    (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    posColorEntries (reorderPosColors P O γ) = posColorEntries γ := by
  have hsub : posColorEntries (reorderPosColors P O γ) ⊆ posColorEntries γ := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hpos := (colorVec_pos_reorderPosColors_iff P O γ i).mp (Finset.mem_filter.mp hi).2
    exact entry_reorderSubset_mem P O γ (posColorEntries γ)
      (posColorEntries_subset_image_entry γ) ((entry_mem_posColorEntries_iff γ i).mpr hpos)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [posColorEntries, posColorEntries,
    Finset.card_image_of_injective _ (reorderPosColors P O γ).entry_injective,
    Finset.card_image_of_injective _ γ.entry_injective]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ 0 < ((reorderPosColors P O γ).colorVec i).val) =
      Finset.univ.filter fun i : Fin n ↦ 0 < (γ.colorVec i).val := by ext i; simp
  rw [hfilt]

@[simp, grind =] theorem reorderPosColors_symm {r n : ℕ} (P O : LinearOrder (ColoredEntry r n))
    (γ : ColoredPerm r n) : reorderPosColors O P (reorderPosColors P O γ) = γ := by
  dsimp [reorderPosColors]
  have hEq : posColorEntries (reorderSubset P O γ (posColorEntries γ)
      (posColorEntries_subset_image_entry γ)) = posColorEntries γ :=
    posColorEntries_reorderPosColors P O γ
  have hrew : ∀ (B : Finset (ColoredEntry r n))
      (hB : B ⊆ Finset.univ.image
        (reorderSubset P O γ (posColorEntries γ) (posColorEntries_subset_image_entry γ)).entry),
      B = posColorEntries γ →
      reorderSubset O P
        (reorderSubset P O γ (posColorEntries γ) (posColorEntries_subset_image_entry γ)) B hB =
        γ := by
    rintro B hB rfl
    exact reorderSubset_symm P O γ (posColorEntries γ) (posColorEntries_subset_image_entry γ) hB
  exact hrew _ _ hEq

@[simp, grind =] theorem colWeight_reorderPosColors {r n : ℕ}
    (P O : LinearOrder (ColoredEntry r n)) (γ : ColoredPerm r n) :
    (reorderPosColors P O γ).colWeight = γ.colWeight :=
  colWeight_reorderSubset P O γ (posColorEntries γ) (posColorEntries_subset_image_entry γ)

/-- Pointwise comparison equivalence of `reorderPosColors` between any two positive-dominant
orderings `P` and `O` on all pairs of indices `i, j : Fin n`. -/
theorem lt_entry_reorderPosColors_iff {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) (i j : Fin n) :
    O.lt ((reorderPosColors P O γ).entry i) ((reorderPosColors P O γ).entry j) ↔
      P.lt (γ.entry i) (γ.entry j) := by
  rcases Nat.eq_zero_or_pos (γ.colorVec i).val with hci | hci <;>
    rcases Nat.eq_zero_or_pos (γ.colorVec j).val with hcj | hcj
  · have hni : γ.entry i ∉ posColorEntries γ := by rw [entry_mem_posColorEntries_iff]; omega
    have hnj : γ.entry j ∉ posColorEntries γ := by rw [entry_mem_posColorEntries_iff]; omega
    have hei := entry_reorderSubset_of_notMem P O γ (posColorEntries γ)
      (posColorEntries_subset_image_entry γ) hni
    have hej := entry_reorderSubset_of_notMem P O γ (posColorEntries γ)
      (posColorEntries_subset_image_entry γ) hnj
    rw [show (reorderPosColors P O γ).entry i = γ.entry i from hei,
      show (reorderPosColors P O γ).entry j = γ.entry j from hej,
      hO.lt_iff_val_lt_of_color_eq_zero hci hcj, hP.lt_iff_val_lt_of_color_eq_zero hci hcj]
  · have hci' : ((reorderPosColors P O γ).entry i).color.val = 0 := by
      simpa using (colorVec_eq_zero_reorderPosColors_iff P O γ i).mpr hci
    have hcj' : 0 < ((reorderPosColors P O γ).entry j).color.val := by
      simpa using (colorVec_pos_reorderPosColors_iff P O γ j).mpr hcj
    exact iff_of_false (lt_asymm_of O (hO.lt_of_color_pos_of_color_eq_zero hcj' hci'))
      (lt_asymm_of P (hP.lt_of_color_pos_of_color_eq_zero hcj hci))
  · have hci' : 0 < ((reorderPosColors P O γ).entry i).color.val := by
      simpa using (colorVec_pos_reorderPosColors_iff P O γ i).mpr hci
    have hcj' : ((reorderPosColors P O γ).entry j).color.val = 0 := by
      simpa using (colorVec_eq_zero_reorderPosColors_iff P O γ j).mpr hcj
    exact iff_of_true (hO.lt_of_color_pos_of_color_eq_zero hci' hcj')
      (hP.lt_of_color_pos_of_color_eq_zero hci hcj)
  · exact lt_entry_reorderSubset_iff P O γ (posColorEntries γ)
      (posColorEntries_subset_image_entry γ)
      ((entry_mem_posColorEntries_iff γ i).mpr hci) ((entry_mem_posColorEntries_iff γ j).mpr hcj)

theorem inv_reorderPosColors {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) : inv O (reorderPosColors P O γ) = inv P γ := by
  rw [inv_def, inv_def]; congr 1; ext ⟨i, j⟩; simp [lt_entry_reorderPosColors_iff hP hO γ j i]

theorem len_reorderPosColors {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) : len O (reorderPosColors P O γ) = len P γ := by
  rw [len_eq_inv_add_sum_posColorEntries, len_eq_inv_add_sum_posColorEntries,
    inv_reorderPosColors hP hO γ, posColorEntries_reorderPosColors]

theorem descentSet_reorderPosColors {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) : descentSet O (reorderPosColors P O γ) = descentSet P γ := by
  rcases n with _ | m
  · ext j; exact Fin.elim0 j
  · ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [hO.zero_mem_descentSet_iff, hP.zero_mem_descentSet_iff, colorVec_pos_reorderPosColors_iff]
    · rw [succ_mem_descentSet_iff, succ_mem_descentSet_iff, lt_entry_reorderPosColors_iff hP hO γ]

theorem des_reorderPosColors {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) : des O (reorderPosColors P O γ) = des P γ := by
  rw [des_def, des_def, descentSet_reorderPosColors hP hO γ]

theorem maj_reorderPosColors {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) : maj O (reorderPosColors P O γ) = maj P γ := by
  rw [maj_def, maj_def, descentSet_reorderPosColors hP hO γ]

theorem strictMonoOn_entry_reorderPosColors_iff {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) (S : Set (Fin n)) :
    (∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i < j →
      O.lt ((reorderPosColors P O γ).entry i) ((reorderPosColors P O γ).entry j)) ↔
    (∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i < j → P.lt (γ.entry i) (γ.entry j)) := by
  simp only [lt_entry_reorderPosColors_iff hP hO γ]

theorem strictMonoOn_entry_reorderPosColors {r n : ℕ} [NeZero r]
    {P O : LinearOrder (ColoredEntry r n)} (hP : IsPositiveDominant P) (hO : IsPositiveDominant O)
    (γ : ColoredPerm r n) {S : Set (Fin n)}
    (hS : ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i < j → P.lt (γ.entry i) (γ.entry j)) :
    ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i < j →
      O.lt ((reorderPosColors P O γ).entry i) ((reorderPosColors P O γ).entry j) :=
  (strictMonoOn_entry_reorderPosColors_iff hP hO γ S).mpr hS

end OrderRankAndReorder

theorem reorderSubset_ar_bz_witness :
    let γ : ColoredPerm 3 6 :=
      ⟨mkPermFin ![0, 5, 2, 3, 1, 4] ![0, 4, 2, 3, 5, 1] (by decide) (by decide),
        ![0, 1, 1, 0, 2, 2]⟩
    let ηExpected : ColoredPerm 3 6 :=
      ⟨mkPermFin ![0, 5, 1, 3, 2, 4] ![0, 2, 4, 3, 5, 1] (by decide) (by decide),
        ![0, 1, 2, 0, 1, 2]⟩
    let B : Finset (ColoredEntry 3 6) :=
      {ColoredEntry.ofFin 1, ColoredEntry.posEntry 1 2, ColoredEntry.posEntry 2 1}
    have hB : B ⊆ Finset.univ.image γ.entry := by decide
    reorderSubset (arLinearOrder 3 6) (bzLinearOrder 3 6) γ B hB = ηExpected ∧
      subsetInv (arLinearOrder 3 6) γ B = 3 ∧
      subsetInv (bzLinearOrder 3 6) ηExpected B = 3 := by
  intro γ ηExpected B hB
  refine ⟨ColoredPerm.ext_entry fun i ↦ ?_, by decide, by decide⟩
  fin_cases i
  · exact (entry_reorderSubset_of_mem (arLinearOrder 3 6) (bzLinearOrder 3 6) γ B hB
      (by decide)).trans <| (orderRank_eq_iff (bzLinearOrder 3 6)
        (rankTransferEquiv _ _ B _).2 (by decide : ηExpected.entry 0 ∈ B)).mp <|
      (orderRank_rankTransferEquiv (arLinearOrder 3 6) (bzLinearOrder 3 6) B _).trans (by decide)
  · exact entry_reorderSubset_of_notMem _ _ γ B hB (by decide)
  · exact (entry_reorderSubset_of_mem (arLinearOrder 3 6) (bzLinearOrder 3 6) γ B hB
      (by decide)).trans <| (orderRank_eq_iff (bzLinearOrder 3 6)
        (rankTransferEquiv _ _ B _).2 (by decide : ηExpected.entry 2 ∈ B)).mp <|
      (orderRank_rankTransferEquiv (arLinearOrder 3 6) (bzLinearOrder 3 6) B _).trans (by decide)
  · exact entry_reorderSubset_of_notMem _ _ γ B hB (by decide)
  · exact (entry_reorderSubset_of_mem (arLinearOrder 3 6) (bzLinearOrder 3 6) γ B hB
      (by decide)).trans <| (orderRank_eq_iff (bzLinearOrder 3 6)
        (rankTransferEquiv _ _ B _).2 (by decide : ηExpected.entry 4 ∈ B)).mp <|
      (orderRank_rankTransferEquiv (arLinearOrder 3 6) (bzLinearOrder 3 6) B _).trans (by decide)
  · exact entry_reorderSubset_of_notMem _ _ γ B hB (by decide)

end Papers.arxiv_2408_13941
