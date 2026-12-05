module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Kravitz, "Relative sizes of iterated
   sumsets", arXiv:2412.18598, https://arxiv.org/abs/2412.18598, DOI:
   https://doi.org/10.1016/j.jnt.2025.01.007. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Shared Infrastructure for Relative Sizes of Iterated Sumsets

Shared definitions and elementary additive-combinatorics lemmas for the formalization of
Noah Kravitz, *Relative sizes of iterated sumsets* (`arXiv:2412.18598`).

## Main declarations

* `HasSameRelOrder`, `hasSameRelOrder_def`, `hasSameRelOrder_iff`: coordinatewise preorder
  equivalence on `Fin n`-indexed tuples, with reflexivity, symmetry, transitivity, strict-order
  and permutation characterizations (`HasSameRelOrder.lt_iff`, `HasSameRelOrder.perm_iff_lt`),
  and invariance under strictly monotone maps (`HasSameRelOrder.comp_strictMonoOn`,
  `HasSameRelOrder.comp_strictMono`, `HasSameRelOrder.add_right`,
  `HasSameRelOrder.mul_left_of_pos`).
* `nsmul_image_addMonoidHom`, `card_nsmul_image_of_injOn`, `nsmul_piFinset`,
  `card_nsmul_piFinset`, `nsmul_union_eq_biUnion`: iterated sumset calculus for additive
  homomorphisms, Cartesian product finsets, and binary unions.
* `Icc_add_Icc_int`, `nsmul_Icc_int`, `card_nsmul_Icc_int`: exact sumset and cardinality formulas
  for discrete integer intervals.
* `baseBHom`, `baseBHom_apply`, `baseBHom_injOn_Icc`, `baseBHom_bijOn_Icc`,
  `card_nsmul_image_baseBHom`: base-`B` Freiman homomorphism embedding `[0, M]^t ⊆ ℤ^t` into
  `[0, B^t - 1] ⊆ ℤ`.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2412_18598

/-! ### Relative order of finite tuples -/

section RelOrder

/-- Two `Fin n`-indexed tuples `u : Fin n → α` and `v : Fin n → β` into preorders have the same
relative order if `u i ≤ u j ↔ v i ≤ v j` for all `i, j : Fin n`. -/
def HasSameRelOrder {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (u : Fin n → α) (v : Fin n → β) : Prop :=
  ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j

/-- Definitional unfolding of `HasSameRelOrder`. -/
theorem hasSameRelOrder_def {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (u : Fin n → α) (v : Fin n → β) :
    HasSameRelOrder u v ↔ ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j :=
  Iff.rfl

/-- Characterization of `HasSameRelOrder`. -/
@[grind =]
theorem hasSameRelOrder_iff {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (u : Fin n → α) (v : Fin n → β) :
    HasSameRelOrder u v ↔ ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j :=
  Iff.rfl

/-- Reflexivity of `HasSameRelOrder`. -/
@[refl]
theorem HasSameRelOrder.refl {n : ℕ} {α : Type*} [Preorder α] (u : Fin n → α) :
    HasSameRelOrder u u := fun _ _ ↦ Iff.rfl

/-- Symmetry of `HasSameRelOrder`. -/
@[symm]
theorem HasSameRelOrder.symm {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {u : Fin n → α} {v : Fin n → β} (h : HasSameRelOrder u v) :
    HasSameRelOrder v u := fun i j ↦ (h i j).symm

/-- Transitivity of `HasSameRelOrder`. -/
@[trans]
theorem HasSameRelOrder.trans {n : ℕ} {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {u : Fin n → α} {v : Fin n → β} {w : Fin n → γ}
    (h₁ : HasSameRelOrder u v) (h₂ : HasSameRelOrder v w) :
    HasSameRelOrder u w := fun i j ↦ (h₁ i j).trans (h₂ i j)

/-- For tuples into linear orders, `HasSameRelOrder` preserves and reflects strict inequality. -/
theorem HasSameRelOrder.lt_iff {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u : Fin n → α} {v : Fin n → β} (h : HasSameRelOrder u v) (i j : Fin n) :
    u i < u j ↔ v i < v j := by
  rw [← not_le, ← not_le, h j i]

/-- For tuples into partial orders, `HasSameRelOrder` preserves and reflects coordinate equality. -/
theorem HasSameRelOrder.eq_iff {n : ℕ} {α β : Type*} [PartialOrder α] [PartialOrder β]
    {u : Fin n → α} {v : Fin n → β} (h : HasSameRelOrder u v) (i j : Fin n) :
    u i = u j ↔ v i = v j := by
  rw [le_antisymm_iff, le_antisymm_iff, h i j, h j i]

/-- For a tuple `u` into a linear order and a permutation `σ : Equiv.Perm (Fin n)`,
`HasSameRelOrder u σ` holds if and only if `u i < u j ↔ σ i < σ j` for all `i, j`. -/
theorem HasSameRelOrder.perm_iff_lt {n : ℕ} {α : Type*} [LinearOrder α]
    (u : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    HasSameRelOrder u σ ↔ ∀ i j : Fin n, u i < u j ↔ σ i < σ j := by
  refine ⟨fun h i j ↦ h.lt_iff i j, fun h i j ↦ ?_⟩
  rw [← not_lt, ← not_lt, h j i]

/-- Composing a tuple with a map that is strictly monotone on its range preserves relative
order. -/
theorem HasSameRelOrder.comp_strictMonoOn {n : ℕ} {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} {s : Set α} (hf : StrictMonoOn f s) {u : Fin n → α} (hu : ∀ i, u i ∈ s) :
    HasSameRelOrder (f ∘ u) u :=
  fun i j ↦ hf.le_iff_le (hu i) (hu j)

/-- Composing a tuple with a strictly monotone map preserves relative order. -/
theorem HasSameRelOrder.comp_strictMono {n : ℕ} {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) (u : Fin n → α) :
    HasSameRelOrder (f ∘ u) u :=
  HasSameRelOrder.comp_strictMonoOn (hf.strictMonoOn Set.univ) fun _ ↦ Set.mem_univ _

/-- Adding a constant to every coordinate preserves relative order. -/
theorem HasSameRelOrder.add_right {n : ℕ} {α : Type*} [Add α] [LinearOrder α]
    [AddRightStrictMono α] (u : Fin n → α) (c : α) :
    HasSameRelOrder (fun i ↦ u i + c) u :=
  HasSameRelOrder.comp_strictMono (fun _ _ h ↦ add_lt_add_left h c) u

/-- Multiplying every coordinate by a positive constant preserves relative order. -/
theorem HasSameRelOrder.mul_left_of_pos {n : ℕ} {α : Type*} [Mul α] [Zero α] [LinearOrder α]
    [PosMulStrictMono α] {c : α} (hc : 0 < c) (u : Fin n → α) :
    HasSameRelOrder (fun i ↦ c * u i) u :=
  HasSameRelOrder.comp_strictMono (fun _ _ h ↦ mul_lt_mul_of_pos_left h hc) u

end RelOrder

/-! ### Iterated sumsets under homomorphisms, products, and unions -/

section SumsetCalculus

/-- An additive monoid homomorphism commutes with `h • A` on finsets. -/
theorem nsmul_image_addMonoidHom {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] (φ : G →+ H) (A : Finset G) (h : ℕ) :
    h • A.image φ = (h • A).image φ := by
  induction h with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    ext x
    simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih, ← Finset.image_add φ]

/-- If an additive monoid homomorphism `φ` is injective on `h • A`, then `#(h • A.image φ) =
#(h • A)`. -/
theorem card_nsmul_image_of_injOn {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] (φ : G →+ H) {A : Finset G} {h : ℕ}
    (hinj : (↑(h • A) : Set G).InjOn φ) :
    #(h • A.image φ) = #(h • A) := by
  rw [nsmul_image_addMonoidHom, Finset.card_image_of_injOn hinj]

/-- Iterated sumsets distribute over Cartesian product finsets `Fintype.piFinset`. -/
theorem nsmul_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, DecidableEq (G i)] (A : ∀ i, Finset (G i)) (h : ℕ) :
    h • Fintype.piFinset A = Fintype.piFinset (fun i ↦ h • A i) := by
  classical
  induction h with
  | zero =>
    rw [zero_nsmul]
    ext f
    simp only [Finset.mem_zero, Fintype.mem_piFinset, zero_nsmul, funext_iff, Pi.zero_apply]
  | succ k ih =>
    rw [succ_nsmul, ih]
    ext f
    simp only [Finset.mem_add, Fintype.mem_piFinset]
    constructor
    · rintro ⟨g, hg, a, ha, rfl⟩ i
      rw [succ_nsmul]
      exact Finset.mem_add.mpr ⟨g i, hg i, a i, ha i, rfl⟩
    · intro hf
      have hf' : ∀ i, ∃ x ∈ k • A i, ∃ y ∈ A i, x + y = f i := fun i ↦ by
        have hi := hf i
        rw [succ_nsmul, Finset.mem_add] at hi
        exact hi
      choose g hg a ha hga using hf'
      exact ⟨g, hg, a, ha, funext hga⟩

/-- Cardinality of the `h`-fold iterated sumset of a Cartesian product finset. -/
theorem card_nsmul_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, DecidableEq (G i)] (A : ∀ i, Finset (G i)) (h : ℕ) :
    #(h • Fintype.piFinset A) = ∏ i, #(h • A i) := by
  rw [nsmul_piFinset, Fintype.card_piFinset]

/-- Binomial-style union expansion `j • (A ∪ B) = ⋃_{0 ≤ k ≤ j} ((j - k) • A + k • B)`. -/
theorem nsmul_union_eq_biUnion {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (j : ℕ) (A B : Finset G) :
    j • (A ∪ B) = (Finset.range (j + 1)).biUnion fun k ↦ (j - k) • A + k • B := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ih, add_union]
    ext x
    simp only [mem_union, mem_add, mem_biUnion, mem_range]
    constructor
    · rintro (⟨y, ⟨k, hk, hy⟩, a, ha, rfl⟩ | ⟨y, ⟨k, hk, hy⟩, b, hb, rfl⟩)
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k, Nat.lt_succ_of_lt hk, u + a, ?_, v, hv, by ac_rfl⟩
        rw [show j + 1 - k = (j - k) + 1 by omega, succ_nsmul]
        exact add_mem_add hu ha
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k + 1, Nat.succ_lt_succ hk, u, ?_, v + b, ?_, by ac_rfl⟩
        · rwa [show j + 1 - (k + 1) = j - k by omega]
        · rw [succ_nsmul]
          exact add_mem_add hv hb
    · rintro ⟨k, hk, u, hu, v, hv, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · left
        rw [Nat.sub_zero, succ_nsmul] at hu
        obtain ⟨u', hu', a, ha, rfl⟩ := mem_add.mp hu
        refine ⟨u' + v, ⟨0, Nat.succ_pos j, u', hu', v, hv, rfl⟩, a, ha, by ac_rfl⟩
      · right
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [succ_nsmul] at hv
        obtain ⟨v', hv', b, hb, rfl⟩ := mem_add.mp hv
        refine ⟨u + v', ⟨k', by omega, u, ?_, v', hv', rfl⟩, b, hb, by ac_rfl⟩
        rwa [show j - k' = j + 1 - (k' + 1) by omega]

end SumsetCalculus

/-! ### Integer interval sumsets -/

section IntInterval

/-- Exact formula for the pointwise sumset of two nonempty integer intervals `Finset.Icc`. -/
theorem Icc_add_Icc_int {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨hac, hbd⟩
    by_cases hbc : z ≤ b + c
    · exact ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

/-- Exact formula for the `h`-fold pointwise sumset of a nonempty integer interval `Finset.Icc`. -/
theorem nsmul_Icc_int {a b : ℤ} (hab : a ≤ b) (h : ℕ) :
    h • Icc a b = Icc ((h : ℤ) * a) ((h : ℤ) * b) := by
  induction h with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul, zero_mul]
    ext x
    simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, ih, Icc_add_Icc_int (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)) hab,
      Nat.cast_succ]
    congr 1 <;> ring

/-- Exact cardinality of the `h`-fold pointwise sumset of a nonempty integer interval
`Finset.Icc a b` (`a ≤ b`). -/
theorem card_nsmul_Icc_int {a b : ℤ} (hab : a ≤ b) (h : ℕ) :
    (#(h • Icc a b) : ℤ) = (h : ℤ) * (b - a) + 1 := by
  rw [nsmul_Icc_int hab h]
  have hle : (h : ℤ) * a ≤ (h : ℤ) * b + 1 := by nlinarith
  rw [Int.card_Icc_of_le _ _ hle]
  ring

end IntInterval

/-! ### Base-`B` Freiman homomorphism embedding `ℤ^t` into `ℤ` -/

section BaseBHom

/-- Base-`B` linear map `(Fin t → ℤ) →+ ℤ` sending `x ↦ ∑ i : Fin t, (B : ℤ) ^ (i : ℕ) * x i`. -/
def baseBHom (B t : ℕ) : (Fin t → ℤ) →+ ℤ where
  toFun x := ∑ i : Fin t, (B : ℤ) ^ (i : ℕ) * x i
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Evaluation formula for `baseBHom`. -/
@[simp]
theorem baseBHom_apply (B t : ℕ) (x : Fin t → ℤ) :
    baseBHom B t x = ∑ i : Fin t, (B : ℤ) ^ (i : ℕ) * x i := rfl

private lemma baseBHom_nonneg {B t : ℕ} (x : Fin t → ℤ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ baseBHom B t x := by
  rw [baseBHom_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg B) _) (hx i)

private lemma baseBHom_lt_pow {B t : ℕ} (_hB : 1 ≤ B) (x : Fin t → ℤ)
    (hx0 : ∀ i, 0 ≤ x i) (hxB : ∀ i, x i < B) :
    baseBHom B t x < (B : ℤ) ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [baseBHom_apply, Fin.sum_univ_castSucc]
    have hhead : baseBHom B k (x ∘ Fin.castSucc) < (B : ℤ) ^ k :=
      ih (x ∘ Fin.castSucc) (fun i ↦ hx0 i.castSucc) (fun i ↦ hxB i.castSucc)
    have hlast : x (Fin.last k) ≤ (B : ℤ) - 1 := by
      have := hxB (Fin.last k); omega
    have hpow_nn : (0 : ℤ) ≤ (B : ℤ) ^ k := pow_nonneg (Nat.cast_nonneg B) k
    have hmul : (B : ℤ) ^ k * x (Fin.last k) ≤ (B : ℤ) ^ k * ((B : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hlast hpow_nn
    simp only [baseBHom_apply, Function.comp_apply, Fin.val_castSucc, Fin.val_last] at hhead ⊢
    rw [pow_succ']
    linarith

/-- On `[0, B - 1]^t ⊆ (Fin t → ℤ)`, `baseBHom B t` is injective. -/
theorem baseBHom_injOn_Icc {B t : ℕ} (hB : 1 ≤ B) :
    ({x : Fin t → ℤ | ∀ i, 0 ≤ x i ∧ x i < B}).InjOn (baseBHom B t) := by
  induction t with
  | zero =>
    intro x _ y _ _
    exact Subsingleton.elim x y
  | succ k ih =>
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy
    have hsplit_x : baseBHom B (k + 1) x =
        baseBHom B k (x ∘ Fin.castSucc) + (B : ℤ) ^ k * x (Fin.last k) := by
      rw [baseBHom_apply, baseBHom_apply, Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    have hsplit_y : baseBHom B (k + 1) y =
        baseBHom B k (y ∘ Fin.castSucc) + (B : ℤ) ^ k * y (Fin.last k) := by
      rw [baseBHom_apply, baseBHom_apply, Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    have hBk_pos : (0 : ℤ) < (B : ℤ) ^ k := pow_pos (by exact_mod_cast hB) k
    have hpx_lo : 0 ≤ baseBHom B k (x ∘ Fin.castSucc) :=
      baseBHom_nonneg _ fun i ↦ (hx i.castSucc).1
    have hpx_hi : baseBHom B k (x ∘ Fin.castSucc) < (B : ℤ) ^ k :=
      baseBHom_lt_pow hB _ (fun i ↦ (hx i.castSucc).1) (fun i ↦ (hx i.castSucc).2)
    have hpy_lo : 0 ≤ baseBHom B k (y ∘ Fin.castSucc) :=
      baseBHom_nonneg _ fun i ↦ (hy i.castSucc).1
    have hpy_hi : baseBHom B k (y ∘ Fin.castSucc) < (B : ℤ) ^ k :=
      baseBHom_lt_pow hB _ (fun i ↦ (hy i.castSucc).1) (fun i ↦ (hy i.castSucc).2)
    rw [hsplit_x, hsplit_y] at hxy
    have hmod := congrArg (· % (B : ℤ) ^ k) hxy
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hpx_lo hpx_hi, Int.emod_eq_of_lt hpy_lo hpy_hi] at hmod
    have hcast_eq : x ∘ Fin.castSucc = y ∘ Fin.castSucc :=
      ih (fun i ↦ hx i.castSucc) (fun i ↦ hy i.castSucc) hmod
    have hprefix_eq : baseBHom B k (x ∘ Fin.castSucc) = baseBHom B k (y ∘ Fin.castSucc) := by
      rw [hcast_eq]
    have hlast_mul : (B : ℤ) ^ k * x (Fin.last k) = (B : ℤ) ^ k * y (Fin.last k) := by
      linarith
    have hlast_eq : x (Fin.last k) = y (Fin.last k) :=
      mul_left_cancel₀ hBk_pos.ne' hlast_mul
    ext i
    induction i using Fin.lastCases with
    | last => exact hlast_eq
    | cast j => exact congrFun hcast_eq j

/-- Base-`B` representation restricts to a bijection from `[0, B - 1]^t ⊆ (Fin t → ℤ)` onto
`[0, B^t - 1] ⊆ ℤ`. -/
theorem baseBHom_bijOn_Icc {B t : ℕ} (hB : 1 ≤ B) :
    Set.BijOn (baseBHom B t) {x : Fin t → ℤ | ∀ i, 0 ≤ x i ∧ x i < B}
      (Set.Icc 0 ((B : ℤ) ^ t - 1)) := by
  refine ⟨fun x hx ↦ ?_, baseBHom_injOn_Icc hB, ?_⟩
  · simp only [Set.mem_ofPred_eq] at hx
    refine ⟨baseBHom_nonneg x fun i ↦ (hx i).1, ?_⟩
    have hlt := baseBHom_lt_pow hB x (fun i ↦ (hx i).1) (fun i ↦ (hx i).2)
    omega
  · induction t with
    | zero =>
      intro z hz
      simp only [pow_zero, sub_self, Set.mem_Icc] at hz
      exact ⟨0, by simp, by simp; omega⟩
    | succ k ih =>
      intro z hz
      simp only [Set.mem_Icc] at hz
      have hBk_pos : (0 : ℤ) < (B : ℤ) ^ k := pow_pos (by exact_mod_cast hB) k
      have hdiv_nonneg : 0 ≤ z / (B : ℤ) ^ k := Int.ediv_nonneg hz.1 hBk_pos.le
      have hdiv_lt : z / (B : ℤ) ^ k < B := by
        rw [Int.ediv_lt_iff_lt_mul hBk_pos]
        rw [pow_succ, mul_comm ((B : ℤ) ^ k)] at hz
        omega
      have hmod_nonneg : 0 ≤ z % (B : ℤ) ^ k := Int.emod_nonneg z hBk_pos.ne'
      have hmod_lt : z % (B : ℤ) ^ k < (B : ℤ) ^ k := Int.emod_lt_of_pos z hBk_pos
      obtain ⟨y, hy_mem, hy_eq⟩ := ih ⟨hmod_nonneg, by omega⟩
      refine ⟨Fin.snoc y (z / (B : ℤ) ^ k), fun i ↦ ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using ⟨hdiv_nonneg, hdiv_lt⟩
        | cast j => simpa [Fin.snoc_castSucc] using hy_mem j
      · rw [baseBHom_apply, Fin.sum_univ_castSucc]
        have hy_sum : ∑ j : Fin k,
            (B : ℤ) ^ (j : ℕ) * Fin.snoc (α := fun _ ↦ ℤ) y (z / (B : ℤ) ^ k) j.castSucc =
            baseBHom B k y := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Fin.snoc_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_last] at hy_sum ⊢
        rw [hy_sum, hy_eq, Int.emod_add_mul_ediv]

/-- If `A ⊆ [0, M]^t ⊆ (Fin t → ℤ)` and `h * M < B`, then `baseBHom B t` preserves the cardinality
of `h • A`. -/
theorem card_nsmul_image_baseBHom {t M B h : ℕ} {A : Finset (Fin t → ℤ)}
    (hA : ∀ x ∈ A, ∀ i, 0 ≤ x i ∧ x i ≤ M) (hB : h * M < B) :
    #(h • A.image (baseBHom B t)) = #(h • A) := by
  refine card_nsmul_image_of_injOn (baseBHom B t) ?_
  have hB1 : 1 ≤ B := by omega
  refine (baseBHom_injOn_Icc (t := t) hB1).mono fun y hy ↦ ?_
  have hy_bounds : ∀ y ∈ h • A, ∀ i : Fin t, 0 ≤ y i ∧ y i ≤ (h : ℤ) * M := by
    clear hB hy y
    induction h with
    | zero =>
      intro y hy i
      rw [zero_nsmul, Finset.mem_zero] at hy
      subst hy
      simp
    | succ k ih =>
      intro y hy i
      rw [succ_nsmul, Finset.mem_add] at hy
      obtain ⟨y₁, hy₁, a, ha, rfl⟩ := hy
      have h1 := ih y₁ hy₁ i
      have h2 := hA a ha i
      simp only [Pi.add_apply]
      push_cast
      constructor <;> linarith
  intro i
  have h1 := hy_bounds y hy i
  have hB_cast : (h : ℤ) * M < B := by exact_mod_cast hB
  exact ⟨h1.1, lt_of_le_of_lt h1.2 hB_cast⟩

end BaseBHom

end Papers.arxiv_2412_18598

end
