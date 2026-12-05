module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.Zorn

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Poset Tolerances and 2-Uniformity

This module provides the foundational definitions and properties of tolerances on partially ordered
sets (`Order.Tolerance`), their order duals, maximal blocks (`Order.Tolerance.IsBlock`),
`2`-uniformity (`Order.Tolerance.IsTwoUniform`), lower/upper `T`-neighbors, and the two-element
antichain counterexample (`Order.TwoAntichain`), supporting the formalization of `arXiv:2402.09496`.
-/

@[expose] public section

namespace Order

/-- A tolerance on a partially ordered set `P`: a reflexive, symmetric binary relation compatible
with existing binary joins and meets and satisfying the local chain- and pair-bounding axioms
whenever the tolerance is not total. -/
@[ext]
structure Tolerance (P : Type*) [PartialOrder P] where
  /-- The underlying binary relation of the tolerance. -/
  rel : P → P → Prop
  /-- Reflexivity of `rel`. -/
  refl : ∀ x : P, rel x x
  /-- Symmetry of `rel`. -/
  symm : ∀ {x y : P}, rel x y → rel y x
  /-- Compatibility with existing binary least upper bounds. -/
  lub_compat : ∀ {x y z u w₁ w₂ : P}, rel x y → rel z u →
    IsLUB {x, z} w₁ → IsLUB {y, u} w₂ → rel w₁ w₂
  /-- Compatibility with existing binary greatest lower bounds. -/
  glb_compat : ∀ {x y z u w₁ w₂ : P}, rel x y → rel z u →
    IsGLB {x, z} w₁ → IsGLB {y, u} w₂ → rel w₁ w₂
  /-- Two-step chain bounding axiom for non-total tolerances. -/
  chain_bound : (∃ a b : P, ¬ rel a b) → ∀ {x y z : P}, rel x y → rel y z →
    ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧ rel u y ∧ rel y v
  /-- Common-bound extension axiom for non-total tolerances. -/
  pair_bound : (∃ a b : P, ¬ rel a b) → ∀ {x y : P}, rel x y →
    ∃ z u : P, rel z u ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
      ∀ v : P, rel v x → rel v y → rel v z ∧ rel v u

namespace Tolerance

variable {P : Type*} [PartialOrder P]

/-- Coercion from `Tolerance P` to its underlying binary relation `P → P → Prop`. -/
instance : CoeFun (Tolerance P) (fun _ ↦ P → P → Prop) where
  coe T := T.rel

/-- The total (universal) tolerance on `P`. -/
instance : Top (Tolerance P) where
  top :=
    { rel := fun _ _ ↦ True
      refl := fun _ ↦ trivial
      symm := fun _ ↦ trivial
      lub_compat := fun _ _ _ _ ↦ trivial
      glb_compat := fun _ _ _ _ ↦ trivial
      chain_bound := fun ⟨_, _, h⟩ ↦ False.elim (h trivial)
      pair_bound := fun ⟨_, _, h⟩ ↦ False.elim (h trivial) }

private theorem ne_top_iff_exists_not_rel (T : Tolerance P) :
    T ≠ ⊤ ↔ ∃ a b : P, ¬ T a b := by
  constructor
  · intro hne
    by_contra! hall
    apply hne
    ext x y
    exact ⟨fun _ ↦ trivial, fun _ ↦ hall x y⟩
  · rintro ⟨a, b, hab⟩ rfl
    exact hab trivial

/-- The order-dual tolerance on `Pᵒᵈ`. -/
def dual (T : Tolerance P) : Tolerance Pᵒᵈ where
  rel x y := T.rel (OrderDual.ofDual x) (OrderDual.ofDual y)
  refl x := T.refl (OrderDual.ofDual x)
  symm h := T.symm h
  lub_compat {x y z u w₁ w₂} hxy hzu hw₁ hw₂ := by
    refine T.glb_compat hxy hzu ?_ ?_
    · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases ht with rfl | rfl
        · exact hw₁.1 (Set.mem_insert _ _)
        · exact hw₁.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · refine @hw₁.2 (OrderDual.toDual t) fun s hs ↦ ?_
        rcases hs with rfl | rfl
        · exact ht (Set.mem_insert _ _)
        · exact ht (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases ht with rfl | rfl
        · exact hw₂.1 (Set.mem_insert _ _)
        · exact hw₂.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · refine @hw₂.2 (OrderDual.toDual t) fun s hs ↦ ?_
        rcases hs with rfl | rfl
        · exact ht (Set.mem_insert _ _)
        · exact ht (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  glb_compat {x y z u w₁ w₂} hxy hzu hw₁ hw₂ := by
    refine T.lub_compat hxy hzu ?_ ?_
    · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases ht with rfl | rfl
        · exact hw₁.1 (Set.mem_insert _ _)
        · exact hw₁.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · refine @hw₁.2 (OrderDual.toDual t) fun s hs ↦ ?_
        rcases hs with rfl | rfl
        · exact ht (Set.mem_insert _ _)
        · exact ht (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases ht with rfl | rfl
        · exact hw₂.1 (Set.mem_insert _ _)
        · exact hw₂.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · refine @hw₂.2 (OrderDual.toDual t) fun s hs ↦ ?_
        rcases hs with rfl | rfl
        · exact ht (Set.mem_insert _ _)
        · exact ht (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  chain_bound := fun ⟨a, b, hab⟩ {x y z} hxy hyz ↦ by
    obtain ⟨u, v, hux, huy, huz, hxv, hyv, hzv, huyT, hyvT⟩ :=
      T.chain_bound ⟨OrderDual.ofDual a, OrderDual.ofDual b, hab⟩ hxy hyz
    exact ⟨OrderDual.toDual v, OrderDual.toDual u, hxv, hyv, hzv, hux, huy, huz, T.symm hyvT,
      T.symm huyT⟩
  pair_bound := fun ⟨a, b, hab⟩ {x y} hxy ↦ by
    obtain ⟨z, u, hzu, hzx, hzy, hxu, hyu, hv⟩ :=
      T.pair_bound ⟨OrderDual.ofDual a, OrderDual.ofDual b, hab⟩ hxy
    exact ⟨OrderDual.toDual u, OrderDual.toDual z, T.symm hzu, hxu, hyu, hzx, hzy,
      fun v hvx hvy ↦ (hv (OrderDual.ofDual v) hvx hvy).symm⟩

/-- Evaluation of `T.dual` on elements of `Pᵒᵈ`. -/
@[simp]
theorem dual_apply (T : Tolerance P) (x y : Pᵒᵈ) :
    T.dual x y ↔ T (OrderDual.ofDual x) (OrderDual.ofDual y) :=
  Iff.rfl

/-- A subset `B ⊆ P` is a block of `T` when it is maximal among `T`-coherent subsets. -/
def IsBlock (T : Tolerance P) (B : Set P) : Prop :=
  (∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B → T x y) ∧
    ∀ S : Set P, (∀ u ∈ S, ∀ v ∈ S, T u v) → B ⊆ S → B = S

/-- Elements of a block are pairwise `T`-related. -/
theorem IsBlock.rel {T : Tolerance P} {B : Set P} (hB : T.IsBlock B)
    {x y : P} (hx : x ∈ B) (hy : y ∈ B) : T x y :=
  hB.1 hx hy

/-- Maximality of a block among `T`-coherent subsets. -/
theorem IsBlock.eq_of_subset {T : Tolerance P} {B S : Set P} (hB : T.IsBlock B)
    (hS : ∀ u ∈ S, ∀ v ∈ S, T u v) (hsub : B ⊆ S) : B = S :=
  hB.2 S hS hsub

/-- Every `T`-coherent subset of `P` extends to a block of `T`. -/
theorem exists_isBlock_superset (T : Tolerance P) {S : Set P}
    (hS : ∀ x ∈ S, ∀ y ∈ S, T x y) :
    ∃ B : Set P, T.IsBlock B ∧ S ⊆ B := by
  let coherent : Set (Set P) := {C | ∀ x ∈ C, ∀ y ∈ C, T x y}
  have hzorn : ∃ B, S ⊆ B ∧ Maximal (· ∈ coherent) B := by
    refine zorn_subset_nonempty coherent (fun c hc_sub hc_chain hc_ne ↦ ?_) S hS
    refine ⟨⋃₀ c, fun x hx y hy ↦ ?_, fun C hC ↦ Set.subset_sUnion_of_mem hC⟩
    rcases Set.mem_sUnion.mp hx with ⟨C₁, hC₁, hx₁⟩
    rcases Set.mem_sUnion.mp hy with ⟨C₂, hC₂, hy₂⟩
    rcases hc_chain.total hC₁ hC₂ with h12 | h21
    · exact hc_sub hC₂ x (h12 hx₁) y hy₂
    · exact hc_sub hC₁ x hx₁ y (h21 hy₂)
  obtain ⟨B, hSB, hmax⟩ := hzorn
  refine ⟨B, ⟨fun x hx y hy ↦ hmax.prop x hx y hy, fun S' hS' hBS' ↦ ?_⟩, hSB⟩
  exact Set.Subset.antisymm hBS' (hmax.le_of_ge hS' hBS')

/-- `T` is `2`-uniform when every block of `T` has cardinality `2`. -/
def IsTwoUniform (T : Tolerance P) : Prop :=
  ∀ B : Set P, T.IsBlock B → B.ncard = 2

/-- The dual of a `2`-uniform tolerance is `2`-uniform. -/
theorem IsTwoUniform.dual {T : Tolerance P} (hT : T.IsTwoUniform) : T.dual.IsTwoUniform := by
  intro B hB
  let B' : Set P := OrderDual.ofDual '' B
  have hB' : T.IsBlock B' := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hB.rel hx hy
    · intro S hS hsub
      have hsub' : B ⊆ OrderDual.toDual '' S := by
        intro x hx
        exact ⟨OrderDual.ofDual x, hsub ⟨x, hx, rfl⟩, OrderDual.toDual_ofDual x⟩
      have hS' : ∀ u ∈ OrderDual.toDual '' S, ∀ v ∈ OrderDual.toDual '' S, T.dual u v := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact hS x hx y hy
      have heq := hB.eq_of_subset hS' hsub'
      calc B' = OrderDual.ofDual '' (OrderDual.toDual '' S) := by rw [← heq]
        _ = S := by
          ext x
          simp
  have hcard : B'.ncard = B.ncard := Set.ncard_image_of_injective B OrderDual.ofDual.injective
  rw [← hcard]
  exact hT B' hB'

private theorem isBlock_univ_top : (⊤ : Tolerance P).IsBlock Set.univ :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ hsub ↦ Set.Subset.antisymm hsub (Set.subset_univ _)⟩

/-- A `2`-uniform tolerance on a poset with three distinct elements is not total. -/
theorem IsTwoUniform.ne_top_of_three_distinct {T : Tolerance P} (hT : T.IsTwoUniform)
    {a b c : P} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : T ≠ ⊤ := by
  rintro rfl
  have huniv : (Set.univ : Set P).ncard = 2 := hT Set.univ isBlock_univ_top
  have hfin : (Set.univ : Set P).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hle : ({a, b, c} : Set P).ncard ≤ (Set.univ : Set P).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) hfin
  have h3 : ({a, b, c} : Set P).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  omega

/-- `a` is a lower `T`-neighbor of `b` when `a ⋖ b` and `T a b`. -/
def IsLowerNeighbor (T : Tolerance P) (a b : P) : Prop :=
  a ⋖ b ∧ T a b

/-- `b` is an upper `T`-neighbor of `a` when `a ⋖ b` and `T a b`. -/
def IsUpperNeighbor (T : Tolerance P) (b a : P) : Prop :=
  a ⋖ b ∧ T a b

/-- Definitional expansion of `IsLowerNeighbor`. -/
theorem isLowerNeighbor_iff (T : Tolerance P) (a b : P) :
    T.IsLowerNeighbor a b ↔ a ⋖ b ∧ T a b :=
  Iff.rfl

/-- Definitional expansion of `IsUpperNeighbor`. -/
theorem isUpperNeighbor_iff (T : Tolerance P) (b a : P) :
    T.IsUpperNeighbor b a ↔ a ⋖ b ∧ T a b :=
  Iff.rfl

/-- Lower `T.dual`-neighbors in `Pᵒᵈ` correspond to upper `T`-neighbors in `P`. -/
@[simp]
theorem dual_isLowerNeighbor_iff (T : Tolerance P) (a b : Pᵒᵈ) :
    T.dual.IsLowerNeighbor a b ↔ T.IsUpperNeighbor (OrderDual.ofDual a) (OrderDual.ofDual b) := by
  simp only [IsLowerNeighbor, IsUpperNeighbor, dual_apply]
  constructor
  · rintro ⟨hcov, hrel⟩
    exact ⟨ofDual_covBy_ofDual_iff.mp hcov, T.symm hrel⟩
  · rintro ⟨hcov, hrel⟩
    exact ⟨ofDual_covBy_ofDual_iff.mpr hcov, T.symm hrel⟩

/-- Upper `T.dual`-neighbors in `Pᵒᵈ` correspond to lower `T`-neighbors in `P`. -/
@[simp]
theorem dual_isUpperNeighbor_iff (T : Tolerance P) (b a : Pᵒᵈ) :
    T.dual.IsUpperNeighbor b a ↔ T.IsLowerNeighbor (OrderDual.ofDual b) (OrderDual.ofDual a) := by
  simp only [IsUpperNeighbor, IsLowerNeighbor, dual_apply]
  constructor
  · rintro ⟨hcov, hrel⟩
    exact ⟨ofDual_covBy_ofDual_iff.mp hcov, T.symm hrel⟩
  · rintro ⟨hcov, hrel⟩
    exact ⟨ofDual_covBy_ofDual_iff.mpr hcov, T.symm hrel⟩

private lemma not_rel_of_lt_of_lt_twoUniform {T : Tolerance P} (hT : T.IsTwoUniform)
    {x y z : P} (hxy : x < y) (hyz : y < z) : ¬ T x z := by
  intro hxz
  have hxy_rel : T x y := by
    have h1 : IsGLB ({x, y} : Set P) x := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ hw (Set.mem_insert x _)⟩
      rcases hw with rfl | rfl
      · exact le_rfl
      · exact hxy.le
    have h2 : IsGLB ({z, y} : Set P) y := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ hw (Set.mem_insert_of_mem z (Set.mem_singleton y))⟩
      rcases hw with rfl | rfl
      · exact hyz.le
      · exact le_rfl
    exact T.glb_compat hxz (T.refl y) h1 h2
  have hyz_rel : T y z := by
    have h1 : IsLUB ({x, y} : Set P) y := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ hw (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
      rcases hw with rfl | rfl
      · exact hxy.le
      · exact le_rfl
    have h2 : IsLUB ({z, y} : Set P) z := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ hw (Set.mem_insert z _)⟩
      rcases hw with rfl | rfl
      · exact le_rfl
      · exact hyz.le
    exact T.lub_compat hxz (T.refl y) h1 h2
  have hcoh : ∀ u ∈ ({x, y, z} : Set P), ∀ v ∈ ({x, y, z} : Set P), T u v := by
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl)
    · exact T.refl _
    · exact hxy_rel
    · exact hxz
    · exact T.symm hxy_rel
    · exact T.refl _
    · exact hyz_rel
    · exact T.symm hxz
    · exact T.symm hyz_rel
    · exact T.refl _
  obtain ⟨B, hB, hsub⟩ := T.exists_isBlock_superset hcoh
  have hBcard : B.ncard = 2 := hT B hB
  have hBfin : B.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hle : ({x, y, z} : Set P).ncard ≤ B.ncard := Set.ncard_le_ncard hsub hBfin
  have h3 : ({x, y, z} : Set P).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne]),
      Set.ncard_pair hyz.ne]
  omega

/-- For a non-total `2`-uniform tolerance `T`, any two `T`-related elements are equal or one
covers the other. -/
theorem IsTwoUniform.eq_or_covBy_of_ne_top {T : Tolerance P} (hT : T.IsTwoUniform)
    (hne : T ≠ ⊤) {a b : P} (hab : T a b) : a = b ∨ a ⋖ b ∨ b ⋖ a := by
  by_cases heq : a = b
  · exact Or.inl heq
  obtain ⟨z, u, hzu, hza, hzb, hau, hbu, hv⟩ :=
    T.pair_bound ((ne_top_iff_exists_not_rel T).mp hne) hab
  have hza_rel : T a z := (hv a (T.refl a) hab).1
  have hua_rel : T a u := (hv a (T.refl a) hab).2
  have hzb_rel : T b z := (hv b (T.symm hab) (T.refl b)).1
  have hub_rel : T b u := (hv b (T.symm hab) (T.refl b)).2
  have hcoh : ∀ x ∈ ({a, b, z, u} : Set P), ∀ y ∈ ({a, b, z, u} : Set P), T x y := by
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl)
    · exact T.refl _
    · exact hab
    · exact hza_rel
    · exact hua_rel
    · exact T.symm hab
    · exact T.refl _
    · exact hzb_rel
    · exact hub_rel
    · exact T.symm hza_rel
    · exact T.symm hzb_rel
    · exact T.refl _
    · exact hzu
    · exact T.symm hua_rel
    · exact T.symm hub_rel
    · exact T.symm hzu
    · exact T.refl _
  obtain ⟨B, hB, hsub⟩ := T.exists_isBlock_superset hcoh
  have hBcard : B.ncard = 2 := hT B hB
  have hBfin : B.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hab_sub : ({a, b} : Set P) ⊆ B := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hsub (by simp)
    · exact hsub (by simp)
  have hBeq : ({a, b} : Set P) = B :=
    Set.eq_of_subset_of_ncard_le hab_sub (by rw [hBcard, Set.ncard_pair heq]) hBfin
  have hz_mem : z ∈ ({a, b} : Set P) := hBeq ▸ hsub (by simp)
  rcases hz_mem with rfl | rfl
  · refine Or.inr (Or.inl ⟨lt_of_le_of_ne hzb heq, fun w haw hwb ↦ ?_⟩)
    exact not_rel_of_lt_of_lt_twoUniform hT haw hwb hab
  · refine Or.inr (Or.inr ⟨lt_of_le_of_ne hza (Ne.symm heq), fun w hbw hwa ↦ ?_⟩)
    exact not_rel_of_lt_of_lt_twoUniform hT hbw hwa (T.symm hab)

/-- For a `2`-uniform tolerance on a poset with `Nat.card P ≠ 2`, any two `T`-related elements are
equal or one covers the other. -/
theorem IsTwoUniform.eq_or_covBy_of_card_ne_two {T : Tolerance P} (hT : T.IsTwoUniform)
    (hcard : Nat.card P ≠ 2) {a b : P} (hab : T a b) : a = b ∨ a ⋖ b ∨ b ⋖ a := by
  apply hT.eq_or_covBy_of_ne_top _ hab
  rintro rfl
  have huniv : (Set.univ : Set P).ncard = 2 := hT Set.univ isBlock_univ_top
  rw [Set.ncard_univ] at huniv
  exact hcard huniv

/-- In a `2`-uniform tolerance, every element has at most one lower `T`-neighbor. -/
theorem IsTwoUniform.lowerNeighbor_unique {T : Tolerance P} (hT : T.IsTwoUniform)
    {a c d : P} (hc : T.IsLowerNeighbor c a) (hd : T.IsLowerNeighbor d a) : c = d := by
  by_contra hcd
  have hne : T ≠ ⊤ := hT.ne_top_of_three_distinct hcd hd.1.ne hc.1.ne
  obtain ⟨u, _, huc, _, hud, _, _, _, hua, _⟩ :=
    T.chain_bound ((ne_top_iff_exists_not_rel T).mp hne) hc.2 (T.symm hd.2)
  have huc_eq : u = c := by
    rcases eq_or_lt_of_le huc with rfl | hlt
    · rfl
    · exact False.elim (not_rel_of_lt_of_lt_twoUniform hT hlt hc.1.lt hua)
  have hud_eq : u = d := by
    rcases eq_or_lt_of_le hud with rfl | hlt
    · rfl
    · exact False.elim (not_rel_of_lt_of_lt_twoUniform hT hlt hd.1.lt hua)
  exact hcd (huc_eq.symm.trans hud_eq)

/-- In a `2`-uniform tolerance, every element has at most one upper `T`-neighbor. -/
theorem IsTwoUniform.upperNeighbor_unique {T : Tolerance P} (hT : T.IsTwoUniform)
    {a c d : P} (hc : T.IsUpperNeighbor c a) (hd : T.IsUpperNeighbor d a) : c = d := by
  have hc' : T.dual.IsLowerNeighbor (OrderDual.toDual c) (OrderDual.toDual a) :=
    (dual_isLowerNeighbor_iff T (OrderDual.toDual c) (OrderDual.toDual a)).mpr hc
  have hd' : T.dual.IsLowerNeighbor (OrderDual.toDual d) (OrderDual.toDual a) :=
    (dual_isLowerNeighbor_iff T (OrderDual.toDual d) (OrderDual.toDual a)).mpr hd
  exact OrderDual.toDual.injective (hT.dual.lowerNeighbor_unique hc' hd')

/-- In a non-total `2`-uniform tolerance, every element has either a lower or an upper
`T`-neighbor. -/
theorem IsTwoUniform.exists_lower_or_upper_neighbor {T : Tolerance P} (hT : T.IsTwoUniform)
    (hne : T ≠ ⊤) (a : P) :
    (∃ b : P, T.IsUpperNeighbor a b) ∨ (∃ b : P, T.IsLowerNeighbor a b) := by
  have hcoh : ∀ x ∈ ({a} : Set P), ∀ y ∈ ({a} : Set P), T x y := by
    rintro _ rfl _ rfl
    exact T.refl _
  obtain ⟨B, hB, hsub⟩ := T.exists_isBlock_superset hcoh
  have haB : a ∈ B := hsub (Set.mem_singleton a)
  have hBcard : B.ncard = 2 := hT B hB
  have hne_single : ∃ b : P, b ∈ B ∧ b ≠ a := by
    by_contra! hall
    have hBeq : B = {a} := Set.Subset.antisymm (fun x hx ↦ hall x hx) hsub
    rw [hBeq, Set.ncard_singleton] at hBcard
    omega
  obtain ⟨b, hbB, hba⟩ := hne_single
  have hTab : T a b := hB.rel haB hbB
  rcases hT.eq_or_covBy_of_ne_top hne hTab with hab | hab | hba_cov
  · exact False.elim (hba hab.symm)
  · exact Or.inr ⟨b, hab, hTab⟩
  · exact Or.inl ⟨b, hba_cov, T.symm hTab⟩

end Tolerance

/-- The two-element antichain `(Fin 2, =)` used as a counterexample to Lemma 1(ii) without
`T ≠ ⊤`. -/
@[ext]
structure TwoAntichain where
  /-- The underlying element of `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

/-- Discrete partial order on `TwoAntichain`. -/
instance : PartialOrder TwoAntichain where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

/-- The total tolerance `⊤` on `TwoAntichain` is `2`-uniform. -/
theorem top_isTwoUniform_twoAntichain : (⊤ : Tolerance TwoAntichain).IsTwoUniform := by
  intro B hB
  have hBeq : B = Set.univ := hB.eq_of_subset (fun _ _ _ _ ↦ trivial) (Set.subset_univ B)
  rw [hBeq]
  have huniv : (Set.univ : Set TwoAntichain) = {⟨0⟩, ⟨1⟩} := by
    ext ⟨x⟩
    match x with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  rw [huniv, Set.ncard_pair (by decide)]

/-- In `TwoAntichain`, `⟨0⟩` and `⟨1⟩` are distinct and neither covers the other. -/
theorem not_eq_or_covBy_twoAntichain :
    ¬ ((⟨0⟩ : TwoAntichain) = ⟨1⟩ ∨ (⟨0⟩ : TwoAntichain) ⋖ ⟨1⟩ ∨ (⟨1⟩ : TwoAntichain) ⋖ ⟨0⟩) := by
  rintro (h | h | h)
  · exact absurd h (by decide)
  · exact absurd (show (⟨0⟩ : TwoAntichain) = ⟨1⟩ from h.le) (by decide)
  · exact absurd (show (⟨1⟩ : TwoAntichain) = ⟨0⟩ from h.le) (by decide)

end Order
