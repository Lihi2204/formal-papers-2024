module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Beltrán, María José Felipe, Carmen
   Melchor, "An Arad and Fisman's theorem on products of conjugacy classes revisited",
   arXiv:2410.02393 (v1), https://arxiv.org/abs/2410.02393v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2410_02393.Preliminaries
public import Papers.arxiv_2410_02393.TheoremC

import PaperLib.GroupTheory.Coset.ConjugateCoset
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.GroupTheory.Solvable

/-!
# Conjugacy Classes Satisfying $K^2 = K \cup K^{-1}$

This module formalizes Theorem 3.1 of *An Arad and Fisman's theorem on products of conjugacy
classes revisited* (`arXiv:2410.02393v1`), its class-sum decomposition helpers, $p$-nilpotency
extension lemmas, and structural dichotomy under standard Lean axioms, together with the concrete
non-vacuity witness on the non-abelian group of order `21`.

## Main declarations

* `Papers.arxiv_2410_02393.theorem_3_1`: if $K = x^G$ is a conjugacy class of a finite group $G$
  satisfying $K^2 = K \cup K^{-1}$, then $\langle K \rangle$ is solvable and there exists a prime
  $p$ such that $x$ is a $p$-element and $\langle K \rangle$ is $p$-nilpotent.
* `Papers.arxiv_2410_02393.isPNilpotent_of_normal_of_quotient_isPGroup`: extension of
  $p$-nilpotency along a normal subgroup with $p$-group quotient.
* `Papers.arxiv_2410_02393.theorem_3_1_structure`: structural dichotomy under standard Lean
  axioms for a conjugacy class $K = x^G$ satisfying $K^2 = K \cup K^{-1}$: either
  $\langle K \rangle$ is an elementary abelian $p$-group with $x$ a $p$-element, or there exist a
  prime $p$ and a normal subgroup $M \trianglelefteq G$ with $M \le \langle K \rangle$ such that
  $x$ is a $p$-element, $\forall y \in M,\, x \sim_G x y$, and
  $\langle K \rangle / (M \cap \langle K \rangle)$ is a $p$-group.
* `Papers.arxiv_2410_02393.group21ClassA_theorem_3_1_witness`: concrete non-vacuity witness in
  `group21` (order `21`, non-abelian) at $p = 7$.

## Source correspondence

* `main.tex`:
  * Lines 295–297 (Theorem 3.1): `theorem_3_1`, `theorem_3_1_structure`,
    `isPNilpotent_of_normal_of_quotient_isPGroup`.
  * Line 228 (`group21` witness satisfying $K^2 = K \cup K^{-1}$):
    `group21ClassA_theorem_3_1_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise IsMulCommutative

namespace Papers.arxiv_2410_02393

universe u

/-! ### 1. Carrier, Class-Sum, and Pairing Helpers -/

section Helpers

private lemma carrier_nonempty {G : Type*} [Group G] (C : ConjClasses G) : C.carrier.Nonempty := by
  obtain ⟨g, rfl⟩ := C.exists_rep; exact ⟨g, ConjClasses.mem_carrier_mk⟩

private lemma carrier_one {G : Type*} [Group G] : (1 : ConjClasses G).carrier = (1 : Set G) := by
  rw [ConjClasses.one_eq_mk_one, ConjClasses.carrier_mk_one]; rfl

private lemma one_mem_carrier_iff {G : Type*} [Group G] {C : ConjClasses G} :
    (1 : G) ∈ C.carrier ↔ C = 1 := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ← ConjClasses.one_eq_mk_one, eq_comm]

private lemma conj_mem_carrier {G : Type*} [Group G] {C : ConjClasses G} {x : G}
    (hx : x ∈ C.carrier) (g : G) : g * x * g⁻¹ ∈ C.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hx ⊢
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm.trans hx

private lemma normal_closure_biUnion {G : Type*} [Group G] (S : Finset (ConjClasses G)) :
    (Subgroup.closure (⋃ C ∈ S, C.carrier)).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩; induction hn using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    exact Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨C, hC, conj_mem_carrier hxC g⟩)
  | one => simp
  | mul x y _ _ ihx ihy => simpa [mul_assoc] using Subgroup.mul_mem _ ihx ihy
  | inv x _ ihx => convert Subgroup.inv_mem _ ihx using 1; group

private lemma conjClasses_map_inv {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (C : ConjClasses G) : (C.map f)⁻¹ = C⁻¹.map f := by
  obtain ⟨g, rfl⟩ := C.exists_rep
  rw [ConjClasses.map_mk, ConjClasses.inv_mk, ConjClasses.inv_mk, ConjClasses.map_mk, map_inv]

private lemma carrier_map_surjective {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) (C : ConjClasses G) : (C.map f).carrier = f '' C.carrier := by
  obtain ⟨c, rfl⟩ := C.exists_rep; rw [ConjClasses.map_mk]; ext q; constructor
  · intro hq; rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hq
    obtain ⟨u, rfl⟩ := isConj_iff.mp hq; obtain ⟨g, rfl⟩ := hf u
    exact ⟨g * c * g⁻¹, conj_mem_carrier ConjClasses.mem_carrier_mk g, by simp [map_mul, map_inv]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
    exact f.map_isConj hx

private lemma classSum_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    TauCeti.classSum ℚ (1 : ConjClasses G) = 1 := by
  rw [ConjClasses.one_eq_mk_one, TauCeti.classSum_mk_one]

/-- An element `g : G` belongs to `C₁.carrier * C₂.carrier` if and only if the structure constant
`TauCeti.structureConstant C₁ C₂ (ConjClasses.mk g)` is positive. -/
lemma mem_carrier_mul_iff_structureConstant_pos {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {C₁ C₂ : ConjClasses G} {g : G} :
    g ∈ C₁.carrier * C₂.carrier ↔ 0 < TauCeti.structureConstant C₁ C₂ (ConjClasses.mk g) := by
  rw [TauCeti.structureConstant_mk_eq_card_filter, Finset.card_pos]
  exact ⟨fun hg ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ConjClasses.mem_carrier_iff_mk_eq.mp hx, ConjClasses.mem_carrier_iff_mk_eq.mp hy, rfl⟩⟩,
    fun ⟨⟨x, y⟩, hxy⟩ ↦ by
      rw [Finset.mem_filter] at hxy; exact ⟨x, ConjClasses.mem_carrier_iff_mk_eq.mpr hxy.2.1,
        y, ConjClasses.mem_carrier_iff_mk_eq.mpr hxy.2.2.1, hxy.2.2.2⟩⟩

/-- Positivity of `TauCeti.structureConstant C₁ C₂ C₃` is equivalent to the carrier containment
`C₃.carrier ⊆ C₁.carrier * C₂.carrier`. -/
lemma structureConstant_pos_iff_subset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {C₁ C₂ C₃ : ConjClasses G} :
    0 < TauCeti.structureConstant C₁ C₂ C₃ ↔ C₃.carrier ⊆ C₁.carrier * C₂.carrier := by
  obtain ⟨g, rfl⟩ := C₃.exists_rep
  exact ⟨fun h x hx ↦ mem_carrier_mul_iff_structureConstant_pos.mpr
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm ▸ h),
    fun h ↦ mem_carrier_mul_iff_structureConstant_pos.mp (h ConjClasses.mem_carrier_mk)⟩

/-- Whenever `A.carrier * B.carrier = X.carrier ∪ Y.carrier`, all structure constants
`TauCeti.structureConstant A B C` for `C ∉ {X, Y}` vanish. -/
lemma structureConstant_eq_zero_of_subset_two {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {A B X Y : ConjClasses G}
    (h : A.carrier * B.carrier = X.carrier ∪ Y.carrier) :
    ∀ C ∉ ({X, Y} : Finset (ConjClasses G)), TauCeti.structureConstant A B C = 0 := by
  intro C hC; by_contra hne; obtain ⟨z, hzC⟩ := carrier_nonempty C
  have hzm : z ∈ X.carrier ∪ Y.carrier :=
    h ▸ (structureConstant_pos_iff_subset.mp (Nat.pos_of_ne_zero hne) hzC)
  apply hC; rcases hzm with hzX | hzY
  · exact Finset.mem_insert.mpr (Or.inl ((ConjClasses.mem_carrier_iff_mk_eq.mp hzC).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hzX)))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hzC).symm.trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hzY)))

/-- Self-inversion multiplicity equalities `a(D, D⁻¹, D) = a(D, D, D)` and
`a(D, D⁻¹, D⁻¹) = a(D, D, D)`. -/
lemma structureConstant_self_inv_self {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : ConjClasses G) :
    TauCeti.structureConstant D D⁻¹ D = TauCeti.structureConstant D D D ∧
      TauCeti.structureConstant D D⁻¹ D⁻¹ = TauCeti.structureConstant D D D := by
  have h1 : TauCeti.structureConstant D D⁻¹ D⁻¹ = TauCeti.structureConstant D D D := by
    have hr := structureConstant_mul_card D D⁻¹ D⁻¹; rw [inv_inv] at hr
    exact Nat.mul_right_cancel (ConjClasses.card_carrier_pos D⁻¹) hr
  exact ⟨by rw [← structureConstant_self_inv_inv D D, h1], h1⟩

/-- Rational division form of structure-constant reciprocity:
`a(C₁, C₂, C₃) = a(C₁, C₃⁻¹, C₂⁻¹) * |C₂| / |C₃|` in `ℚ`. -/
lemma structureConstant_cast_eq_div {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (C₁ C₂ C₃ : ConjClasses G) :
    (TauCeti.structureConstant C₁ C₂ C₃ : ℚ) =
      (TauCeti.structureConstant C₁ C₃⁻¹ C₂⁻¹ : ℚ) *
        (Nat.card C₂.carrier : ℚ) / (Nat.card C₃.carrier : ℚ) := by
  refine eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos C₃).ne') ?_
  exact_mod_cast structureConstant_mul_card C₁ C₂ C₃

/-- Splits the product of two rational class sums across a chosen finite set `S₀` of classes and
its complement. -/
lemma classSum_mul_decomp {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B : ConjClasses G) (S₀ : Finset (ConjClasses G)) :
    TauCeti.classSum ℚ A * TauCeti.classSum ℚ B =
      (∑ C ∈ S₀, (TauCeti.structureConstant A B C : ℚ) • TauCeti.classSum ℚ C) +
        ∑ C ∈ Finset.univ \ S₀,
          (TauCeti.structureConstant A B C : ℚ) • TauCeti.classSum ℚ C := by
  rw [TauCeti.classSum_mul, ← Finset.sum_sdiff (Finset.subset_univ S₀), add_comm]

/-- Restricts the class-sum product `classSum ℚ A * classSum ℚ B` to `S₀` when all structure
constants outside `S₀` vanish. -/
lemma classSum_mul_decomp_outside_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {A B : ConjClasses G} {S₀ : Finset (ConjClasses G)}
    (h0 : ∀ C ∉ S₀, TauCeti.structureConstant A B C = 0) :
    TauCeti.classSum ℚ A * TauCeti.classSum ℚ B =
      ∑ C ∈ S₀, (TauCeti.structureConstant A B C : ℚ) • TauCeti.classSum ℚ C := by
  rw [classSum_mul_decomp A B S₀]
  have hs0 : ∑ C ∈ Finset.univ \ S₀,
      (TauCeti.structureConstant A B C : ℚ) • TauCeti.classSum ℚ C = 0 :=
    Finset.sum_eq_zero fun C hC ↦ by rw [h0 C (Finset.mem_sdiff.mp hC).2, Nat.cast_zero, zero_smul]
  rw [hs0, add_zero]

/-- Two-class expansion of `classSum ℚ A * classSum ℚ B` when `A * B = X ∪ Y` with `X ≠ Y`. -/
lemma classSum_mul_eq_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {A B X Y : ConjClasses G} (h : A.carrier * B.carrier = X.carrier ∪ Y.carrier) (hXY : X ≠ Y) :
    TauCeti.classSum ℚ A * TauCeti.classSum ℚ B =
      (TauCeti.structureConstant A B X : ℚ) • TauCeti.classSum ℚ X +
        (TauCeti.structureConstant A B Y : ℚ) • TauCeti.classSum ℚ Y := by
  rw [classSum_mul_decomp_outside_zero (structureConstant_eq_zero_of_subset_two h),
    Finset.sum_pair hXY]

/-- Four-class plus remainder decomposition of `classSum ℚ A * classSum ℚ B` along
`{1, D₁, D₂, D₃}`. -/
lemma classSum_mul_decomp_4 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B D₁ D₂ D₃ : ConjClasses G)
    (h1 : (1 : ConjClasses G) ∉ ({D₁, D₂, D₃} : Finset (ConjClasses G)))
    (h2 : D₁ ∉ ({D₂, D₃} : Finset (ConjClasses G))) (h23 : D₂ ≠ D₃) :
    TauCeti.classSum ℚ A * TauCeti.classSum ℚ B =
      (TauCeti.structureConstant A B 1 : ℚ) • (1 : MonoidAlgebra ℚ G) +
        (TauCeti.structureConstant A B D₁ : ℚ) • TauCeti.classSum ℚ D₁ +
        (TauCeti.structureConstant A B D₂ : ℚ) • TauCeti.classSum ℚ D₂ +
        (TauCeti.structureConstant A B D₃ : ℚ) • TauCeti.classSum ℚ D₃ +
        ∑ C ∈ Finset.univ \ ({1, D₁, D₂, D₃} : Finset (ConjClasses G)),
          (TauCeti.structureConstant A B C : ℚ) • TauCeti.classSum ℚ C := by
  rw [classSum_mul_decomp A B {1, D₁, D₂, D₃}, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_pair h23, classSum_one]; abel

/-- Five-class plus remainder decomposition of `classSum ℚ A * classSum ℚ B` along
`{1, D₁, D₂, D₃, D₄}`. -/
lemma classSum_mul_decomp_5 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A B D₁ D₂ D₃ D₄ : ConjClasses G)
    (h1 : (1 : ConjClasses G) ∉ ({D₁, D₂, D₃, D₄} : Finset (ConjClasses G)))
    (h2 : D₁ ∉ ({D₂, D₃, D₄} : Finset (ConjClasses G)))
    (h3 : D₂ ∉ ({D₃, D₄} : Finset (ConjClasses G))) (h34 : D₃ ≠ D₄) :
    TauCeti.classSum ℚ A * TauCeti.classSum ℚ B =
      (TauCeti.structureConstant A B 1 : ℚ) • (1 : MonoidAlgebra ℚ G) +
        (TauCeti.structureConstant A B D₁ : ℚ) • TauCeti.classSum ℚ D₁ +
        (TauCeti.structureConstant A B D₂ : ℚ) • TauCeti.classSum ℚ D₂ +
        (TauCeti.structureConstant A B D₃ : ℚ) • TauCeti.classSum ℚ D₃ +
        (TauCeti.structureConstant A B D₄ : ℚ) • TauCeti.classSum ℚ D₄ +
        ∑ C ∈ Finset.univ \ ({1, D₁, D₂, D₃, D₄} : Finset (ConjClasses G)),
          (TauCeti.structureConstant A B C : ℚ) • TauCeti.classSum ℚ C := by
  rw [classSum_mul_decomp A B {1, D₁, D₂, D₃, D₄}, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_pair h34, classSum_one]; abel

private lemma pairing_eq_one_self {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (C : ConjClasses G) : classSumPairing (TauCeti.classSum ℚ C) C = 1 := by
  rw [classSumPairing_classSum, ite_eq_left rfl]

private lemma pairing_eq_zero_of_ne {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {C D : ConjClasses G} (h : C ≠ D) : classSumPairing (TauCeti.classSum ℚ C) D = 0 := by
  rw [classSumPairing_classSum, ite_eq_right h]

/-- Coordinate pairing of a class-sum combination supported outside `S₀` vanishes at every
`E ∈ S₀`. -/
lemma pairing_sdiff_eq_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S₀ : Finset (ConjClasses G)) (f : ConjClasses G → ℚ) {E : ConjClasses G} (hE : E ∈ S₀) :
    classSumPairing (∑ C ∈ Finset.univ \ S₀, f C • TauCeti.classSum ℚ C) E = 0 := by
  rw [classSumPairing_sum]; exact Finset.sum_eq_zero fun C hC ↦ by
    have hCE : C ≠ E := fun heq ↦ by subst heq; exact (Finset.mem_sdiff.mp hC).2 hE
    rw [classSumPairing_smul, pairing_eq_zero_of_ne hCE, mul_zero]

/-- Coordinate pairing of a class-sum combination supported on `Finset.univ \ S₀` recovers `f C`
at every `C ∉ S₀`. -/
lemma pairing_sdiff_eq_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S₀ : Finset (ConjClasses G)) (f : ConjClasses G → ℚ) {C : ConjClasses G} (hC : C ∉ S₀) :
    classSumPairing (∑ B ∈ Finset.univ \ S₀, f B • TauCeti.classSum ℚ B) C = f C := by
  rw [classSumPairing_sum, Finset.sum_eq_single C]
  · rw [classSumPairing_smul, pairing_eq_one_self, mul_one]
  · intro B _ hBC; rw [classSumPairing_smul, pairing_eq_zero_of_ne hBC, mul_zero]
  · intro hnot; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hC⟩) hnot

/-- A central element `Z ∈ Z(ℚ[G])` whose coordinate pairing vanishes outside a single class `D`
is a scalar multiple of `classSum ℚ D`. -/
lemma eq_smul_classSum_of_vanishing {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Z : MonoidAlgebra ℚ G} (hZc : Z ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ G))
    (D : ConjClasses G) (h0 : ∀ E : ConjClasses G, E ≠ D → classSumPairing Z E = 0) :
    Z = classSumPairing Z D • TauCeti.classSum ℚ D := by
  ext g; rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, TauCeti.classSum_coeff,
    ← classSumPairing_eq_coeff_of_mem_center hZc (ConjClasses.mem_carrier_mk (a := g))]
  by_cases hg : ConjClasses.mk g = D
  · rw [ite_eq_left hg, mul_one, hg]
  · rw [ite_eq_right hg, mul_zero, h0 _ hg]

/-- Expands the coordinate pairing of `classSum ℚ A * ∑ C ∈ s, f C • classSum ℚ C` at `E` in
terms of structure constants. -/
lemma classSumPairing_mul_sum_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : ConjClasses G) (s : Finset (ConjClasses G)) (f : ConjClasses G → ℚ) (E : ConjClasses G) :
    classSumPairing (TauCeti.classSum ℚ A * ∑ C ∈ s, f C • TauCeti.classSum ℚ C) E =
      ∑ C ∈ s, f C * (TauCeti.structureConstant A C E : ℚ) := by
  rw [Finset.mul_sum, classSumPairing_sum]; exact Finset.sum_congr rfl fun C _ ↦ by
    rw [Algebra.mul_smul_comm, classSumPairing_smul, classSumPairing_classSum_mul]

/-- Expands the coordinate pairing of `(∑ C ∈ s, f C • classSum ℚ C) * classSum ℚ B` at `E` in
terms of structure constants. -/
lemma classSumPairing_sum_mul_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (s : Finset (ConjClasses G)) (f : ConjClasses G → ℚ) (B E : ConjClasses G) :
    classSumPairing ((∑ C ∈ s, f C • TauCeti.classSum ℚ C) * TauCeti.classSum ℚ B) E =
      ∑ C ∈ s, f C * (TauCeti.structureConstant C B E : ℚ) := by
  rw [Finset.sum_mul, classSumPairing_sum]; exact Finset.sum_congr rfl fun C _ ↦ by
    rw [Algebra.smul_mul_assoc, classSumPairing_smul, classSumPairing_classSum_mul]

/-- Nonnegativity of the coordinate pairing of `classSum ℚ A` times a nonnegative integer
combination of class sums. -/
lemma classSumPairing_mul_sum_nonneg {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : ConjClasses G) (s : Finset (ConjClasses G)) (f : ConjClasses G → ℕ) (E : ConjClasses G) :
    0 ≤ classSumPairing (TauCeti.classSum ℚ A * ∑ C ∈ s, (f C : ℚ) • TauCeti.classSum ℚ C) E :=
  (classSumPairing_mul_sum_eq A s _ E).symm ▸ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of the coordinate pairing of a nonnegative integer combination of class sums
times `classSum ℚ B`. -/
lemma classSumPairing_sum_mul_nonneg {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (s : Finset (ConjClasses G)) (f : ConjClasses G → ℕ) (B E : ConjClasses G) :
    0 ≤ classSumPairing ((∑ C ∈ s, (f C : ℚ) • TauCeti.classSum ℚ C) * TauCeti.classSum ℚ B) E :=
  (classSumPairing_sum_mul_eq s _ B E).symm ▸ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Vanishing at `1` of `classSum ℚ A * ∑ C ∈ s, f C • classSum ℚ C` when `A⁻¹ ∉ s`. -/
lemma classSumPairing_mul_sum_one_eq_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {A : ConjClasses G} {s : Finset (ConjClasses G)} (f : ConjClasses G → ℚ) (hA : A⁻¹ ∉ s) :
    classSumPairing (TauCeti.classSum ℚ A * ∑ C ∈ s, f C • TauCeti.classSum ℚ C) 1 = 0 := by
  rw [classSumPairing_mul_sum_eq]; exact Finset.sum_eq_zero fun C hC ↦ by
    rw [structureConstant_one_right, ite_eq_right (fun heq ↦ hA (by rw [heq, inv_inv]; exact hC)),
      Nat.cast_zero, mul_zero]

/-- If `classSum ℚ A` absorbs a nonnegative integer class-sum combination up to a rational scalar,
then `A.carrier` absorbs every class `C₀` appearing with positive coefficient. -/
lemma absorbs_class_of_smul_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {A : ConjClasses G} {s : Finset (ConjClasses G)} {f : ConjClasses G → ℕ} {k : ℚ}
    (hsmul : TauCeti.classSum ℚ A * ∑ C ∈ s, (f C : ℚ) • TauCeti.classSum ℚ C =
      k • TauCeti.classSum ℚ A)
    {C₀ : ConjClasses G} (hC₀s : C₀ ∈ s) (hC₀_pos : 0 < f C₀) :
    ∀ c ∈ C₀.carrier, ∀ a ∈ A.carrier, a * c ∈ A.carrier := by
  intro c hc a ha
  have hpos_pair : 0 < classSumPairing
      (TauCeti.classSum ℚ A * ∑ C ∈ s, (f C : ℚ) • TauCeti.classSum ℚ C)
      (ConjClasses.mk (a * c)) := by
    rw [classSumPairing_mul_sum_eq]
    exact Finset.sum_pos' (fun C _ ↦ by positivity) ⟨C₀, hC₀s, mul_pos (Nat.cast_pos.mpr hC₀_pos)
      (Nat.cast_pos.mpr (mem_carrier_mul_iff_structureConstant_pos.mp (Set.mul_mem_mul ha hc)))⟩
  rw [hsmul, classSumPairing_smul, classSumPairing_classSum] at hpos_pair
  rw [ConjClasses.mem_carrier_iff_mk_eq]; by_contra hne
  rw [ite_eq_right (fun heq ↦ hne heq.symm), mul_zero] at hpos_pair; exact lt_irrefl 0 hpos_pair

/-- Characterizes `A.carrier * A⁻¹.carrier = 1 ∪ D.carrier ∪ D⁻¹.carrier` from positivity of the
structure constants at `D` and `D⁻¹` and vanishing outside `{1, D, D⁻¹}`. -/
lemma carrier_mul_inv_eq_three_union {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A D : ConjClasses G) (hD_pos : 0 < TauCeti.structureConstant A A⁻¹ D)
    (hDi_pos : 0 < TauCeti.structureConstant A A⁻¹ D⁻¹)
    (hvan : ∀ C ∉ ({1, D, D⁻¹} : Finset (ConjClasses G)),
      TauCeti.structureConstant A A⁻¹ C = 0) :
    A.carrier * A⁻¹.carrier = (1 : Set G) ∪ D.carrier ∪ D⁻¹.carrier := by
  ext z; constructor
  · intro hz; have hsc := mem_carrier_mul_iff_structureConstant_pos.mp hz
    by_cases hzS : ConjClasses.mk z ∈ ({1, D, D⁻¹} : Finset (ConjClasses G))
    · rcases Finset.mem_insert.mp hzS with hz1 | hz'
      · exact Or.inl (Or.inl (by
          rw [← carrier_one]; exact ConjClasses.mem_carrier_iff_mk_eq.mpr hz1))
      · rcases Finset.mem_insert.mp hz' with hzD | hzDi
        · exact Or.inl (Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr hzD))
        · exact Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr (Finset.mem_singleton.mp hzDi))
    · rw [hvan _ hzS] at hsc; exact absurd hsc (lt_irrefl 0)
  · rintro ((hz1 | hzD) | hzDi)
    · have hz1' : z = 1 := hz1; rw [hz1']; obtain ⟨a, ha⟩ := carrier_nonempty A
      exact ⟨a, ha, a⁻¹, ConjClasses.mem_carrier_inv_iff.mpr (by simpa using ha), mul_inv_cancel a⟩
    · exact (structureConstant_pos_iff_subset.mp hD_pos) hzD
    · exact (structureConstant_pos_iff_subset.mp hDi_pos) hzDi

end Helpers

/-! ### 2. $p$-Element and $p$-Nilpotency Helpers -/

section PGroupHelpers

private lemma isPrimePowerElement_of_isPGroup_mem {G : Type*} [Group G] {N : Subgroup G}
    {p : ℕ} (hp : p.Prime) (hNP : IsPGroup p N) {x : G} (hx : x ∈ N) :
    Group.IsPrimePowerElement p x := by
  obtain ⟨k, hk⟩ := hNP ⟨x, hx⟩
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp
    (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk))
  exact ⟨hp, r, hr⟩

private lemma isPNilpotent_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hG : IsPGroup p G) :
    Group.IsPNilpotent p G :=
  Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hG.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _))

/-- If $K \trianglelefteq G$ is a normal $p$-nilpotent subgroup of a finite group $G$ ($p$ prime)
and $G / K$ is a $p$-group, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_normal_of_quotient_isPGroup {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} [K.Normal] {p : ℕ} (hp : p.Prime)
    (hK : Group.IsPNilpotent p K) (hQ : IsPGroup p (G ⧸ K)) : Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  let OK := Subgroup.piCore ({p}ᶜ : Set ℕ) K; let L : Subgroup G := OK.map K.subtype
  have hL_norm : L.Normal := ConjAct.normal_of_characteristic_of_normal
  have hLO : L ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
    Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) K).map K.subtype)
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hK)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQ
  have hcard_L : Nat.card L = Nat.card OK :=
    Nat.card_congr (Subgroup.equivMapOfInjective OK K.subtype K.subtype_injective).symm.toEquiv
  have hcard_K : Nat.card K = Nat.card L * p ^ a := by
    rw [hcard_L, ← ha, ← OK.index_eq_card, Subgroup.card_mul_index]
  have hcard_G : Nat.card G = Nat.card L * p ^ (a + b) := by
    rw [pow_add, ← mul_assoc, ← hcard_K, ← hb, ← K.index_eq_card, Subgroup.card_mul_index]
  have hcard_GL : Nat.card G = Nat.card L * Nat.card (G ⧸ L) := by
    rw [← L.index_eq_card, Subgroup.card_mul_index]
  have hGL_p : IsPGroup p (G ⧸ L) := IsPGroup.iff_card.mpr
    ⟨a + b, Nat.mul_left_cancel Nat.card_pos (hcard_GL.symm.trans hcard_G)⟩
  refine Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hGL_p.of_surjective (QuotientGroup.map L _ (MonoidHom.id G) (by simpa using hLO)) fun q ↦ ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q; exact ⟨QuotientGroup.mk' L g, rfl⟩

private lemma isPGroup_of_isElementaryAbelianPGroup {G : Type*} [Group G] {p : ℕ}
    (hEA : Group.IsElementaryAbelianPGroup p G) : IsPGroup p G :=
  fun g ↦ ⟨1, by simpa using hEA.2 g⟩

end PGroupHelpers

/-! ### 3. Structural Dichotomy for $K^2 = K \cup K^{-1}$ and Order-21 Witness -/

section Theorem31

private lemma theorem31_mul_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : ConjClasses G) (m n qK : ℚ) (S_sum : MonoidAlgebra ℚ G)
    (hKK : TauCeti.classSum ℚ K * TauCeti.classSum ℚ K =
      m • TauCeti.classSum ℚ K + n • TauCeti.classSum ℚ K⁻¹)
    (hKiKi : TauCeti.classSum ℚ K⁻¹ * TauCeti.classSum ℚ K⁻¹ =
      m • TauCeti.classSum ℚ K⁻¹ + n • TauCeti.classSum ℚ K)
    (hKKi : TauCeti.classSum ℚ K * TauCeti.classSum ℚ K⁻¹ =
      qK • (1 : MonoidAlgebra ℚ G) + m • TauCeti.classSum ℚ K +
        m • TauCeti.classSum ℚ K⁻¹ + S_sum) :
    TauCeti.classSum ℚ K * S_sum = (n ^ 2 - m ^ 2 - qK) • TauCeti.classSum ℚ K := by
  let K₁ := TauCeti.classSum ℚ K; let K₁i := TauCeti.classSum ℚ K⁻¹
  change K₁ * K₁ = m • K₁ + n • K₁i at hKK; change K₁i * K₁i = m • K₁i + n • K₁ at hKiKi
  change K₁ * K₁i = qK • (1 : MonoidAlgebra ℚ G) + m • K₁ + m • K₁i + S_sum at hKKi
  let R₀ : MonoidAlgebra ℚ G := (m * qK) • (1 : MonoidAlgebra ℚ G) +
    (qK + (m * m + m * m)) • K₁ + (m * m + m * n) • K₁i + m • S_sum
  have hK₁_eq : (qK + (m * m + m * m)) • K₁ + (n ^ 2 - m ^ 2 - qK) • K₁ =
      (m * m + n * n) • K₁ := by rw [← add_smul]; congr 1; ring
  have h1 : (K₁ * K₁) * K₁i = R₀ + (n ^ 2 - m ^ 2 - qK) • K₁ := by
    rw [hKK, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hKKi, hKiKi]
    simp only [smul_add, smul_smul, mul_comm n m]
    calc (m * qK) • (1 : MonoidAlgebra ℚ G) + (m * m) • K₁ + (m * m) • K₁i + m • S_sum +
          ((m * n) • K₁i + (n * n) • K₁)
        = (m * qK) • (1 : MonoidAlgebra ℚ G) + (m * m + n * n) • K₁ +
            (m * m + m * n) • K₁i + m • S_sum := by simp only [add_smul]; abel
      _ = R₀ + (n ^ 2 - m ^ 2 - qK) • K₁ := by rw [← hK₁_eq]; dsimp [R₀]; abel
  have h2 : K₁ * (K₁ * K₁i) = R₀ + K₁ * S_sum := by
    rw [hKKi, mul_add, mul_add, mul_add, Algebra.mul_smul_comm, mul_one,
      Algebra.mul_smul_comm, hKK, Algebra.mul_smul_comm, hKKi]
    simp only [smul_add, smul_smul]; dsimp [R₀]; simp only [add_smul]; abel
  exact add_left_cancel (h2.symm.trans ((mul_assoc K₁ K₁ K₁i).symm.trans h1))

private lemma theorem31_kk_inv_decomp {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : G) (h : (ConjClasses.mk x).carrier * (ConjClasses.mk x).carrier =
      (ConjClasses.mk x).carrier ∪ (ConjClasses.mk x)⁻¹.carrier)
    (hK_real : ConjClasses.mk x ≠ (ConjClasses.mk x)⁻¹) :
    let K := ConjClasses.mk x
    let m := TauCeti.structureConstant K K K
    let n := TauCeti.structureConstant K K K⁻¹
    let S₀ : Finset (ConjClasses G) := {1, K, K⁻¹}
    let S_classes := (Finset.univ \ S₀).filter (fun C ↦ 0 < TauCeti.structureConstant K K⁻¹ C)
    (TauCeti.classSum ℚ K * TauCeti.classSum ℚ K =
      (m : ℚ) • TauCeti.classSum ℚ K + (n : ℚ) • TauCeti.classSum ℚ K⁻¹) ∧
    (TauCeti.classSum ℚ K⁻¹ * TauCeti.classSum ℚ K⁻¹ =
      (m : ℚ) • TauCeti.classSum ℚ K⁻¹ + (n : ℚ) • TauCeti.classSum ℚ K) ∧
    (TauCeti.classSum ℚ K * TauCeti.classSum ℚ K⁻¹ =
      (Nat.card K.carrier : ℚ) • (1 : MonoidAlgebra ℚ G) +
        (m : ℚ) • TauCeti.classSum ℚ K + (m : ℚ) • TauCeti.classSum ℚ K⁻¹ +
        ∑ C ∈ S_classes, (TauCeti.structureConstant K K⁻¹ C : ℚ) • TauCeti.classSum ℚ C) ∧
    (K.carrier * K⁻¹.carrier =
      (1 : Set G) ∪ K.carrier ∪ K⁻¹.carrier ∪ (⋃ C ∈ S_classes, C.carrier)) := by
  let K := ConjClasses.mk x
  change K.carrier * K.carrier = K.carrier ∪ K⁻¹.carrier at h
  change K ≠ K⁻¹ at hK_real
  have hK1 : K ≠ 1 := fun h1 ↦ hK_real (by rw [h1, ConjClasses.inv_one])
  have hKi1 : K⁻¹ ≠ 1 := fun heq ↦ hK1 (by rw [← inv_inv K, heq, ConjClasses.inv_one])
  let m := TauCeti.structureConstant K K K; let n := TauCeti.structureConstant K K K⁻¹
  have hm_pos : 0 < m := structureConstant_pos_iff_subset.mpr (h ▸ Set.subset_union_left)
  have hvanKK := structureConstant_eq_zero_of_subset_two h
  have hKK_sum := classSum_mul_eq_two h hK_real
  have hKiKi_sum : TauCeti.classSum ℚ K⁻¹ * TauCeti.classSum ℚ K⁻¹ =
      (m : ℚ) • TauCeti.classSum ℚ K⁻¹ + (n : ℚ) • TauCeti.classSum ℚ K := by
    have hvanKi : ∀ C ∉ ({K⁻¹, K} : Finset (ConjClasses G)),
        TauCeti.structureConstant K⁻¹ K⁻¹ C = 0 := fun C hC ↦ by
      rw [← inv_inv C, structureConstant_inv]; refine hvanKK C⁻¹ fun hmem ↦ hC ?_
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (by rw [← inv_inv C, h1]))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (by rw [← inv_inv C, Finset.mem_singleton.mp h2, inv_inv]))
    rw [classSum_mul_decomp_outside_zero hvanKi, Finset.sum_pair (Ne.symm hK_real),
      structureConstant_inv K K K, show TauCeti.structureConstant K⁻¹ K⁻¹ K = n from
        by simpa [inv_inv] using structureConstant_inv K K K⁻¹]
  obtain ⟨hsc_KKi_K, hsc_KKi_Ki⟩ := structureConstant_self_inv_self K
  have hsc_KKi_1 : TauCeti.structureConstant K K⁻¹ 1 = Nat.card K.carrier := by
    rw [structureConstant_one_right, ite_eq_left (inv_inv K).symm]
  let S₀ : Finset (ConjClasses G) := {1, K, K⁻¹}
  let S_classes : Finset (ConjClasses G) :=
    (Finset.univ \ S₀).filter (fun C ↦ 0 < TauCeti.structureConstant K K⁻¹ C)
  have h1_not : (1 : ConjClasses G) ∉ ({K, K⁻¹} : Finset (ConjClasses G)) := by
    simp [hK1.symm, hKi1.symm]
  have hKKi_decomp : TauCeti.classSum ℚ K * TauCeti.classSum ℚ K⁻¹ =
      (Nat.card K.carrier : ℚ) • (1 : MonoidAlgebra ℚ G) +
        (m : ℚ) • TauCeti.classSum ℚ K + (m : ℚ) • TauCeti.classSum ℚ K⁻¹ +
        ∑ C ∈ S_classes, (TauCeti.structureConstant K K⁻¹ C : ℚ) • TauCeti.classSum ℚ C := by
    rw [classSum_mul_decomp K K⁻¹ S₀]
    have hS₀_sum : ∑ C ∈ S₀, (TauCeti.structureConstant K K⁻¹ C : ℚ) • TauCeti.classSum ℚ C =
        (Nat.card K.carrier : ℚ) • (1 : MonoidAlgebra ℚ G) +
          (m : ℚ) • TauCeti.classSum ℚ K + (m : ℚ) • TauCeti.classSum ℚ K⁻¹ := by
      dsimp [S₀]; rw [Finset.sum_insert h1_not, Finset.sum_pair hK_real, hsc_KKi_1, hsc_KKi_K,
        hsc_KKi_Ki, classSum_one, add_assoc]; rfl
    have hS_eq : ∑ C ∈ Finset.univ \ S₀,
          (TauCeti.structureConstant K K⁻¹ C : ℚ) • TauCeti.classSum ℚ C =
        ∑ C ∈ S_classes, (TauCeti.structureConstant K K⁻¹ C : ℚ) • TauCeti.classSum ℚ C := by
      dsimp [S_classes]; rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ S₀)
        (fun C ↦ 0 < TauCeti.structureConstant K K⁻¹ C)]
      have hzero : ∑ C ∈ (Finset.univ \ S₀).filter
          (fun C ↦ ¬ 0 < TauCeti.structureConstant K K⁻¹ C),
          (TauCeti.structureConstant K K⁻¹ C : ℚ) • TauCeti.classSum ℚ C = 0 :=
        Finset.sum_eq_zero fun C hC ↦ by
          rw [Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hC).2, Nat.cast_zero, zero_smul]
      rw [hzero, add_zero]
    rw [hS₀_sum, hS_eq]
  refine ⟨hKK_sum, hKiKi_sum, hKKi_decomp, ?_⟩
  ext z; constructor
  · intro hz; have hsc := mem_carrier_mul_iff_structureConstant_pos.mp hz
    by_cases hzS₀ : ConjClasses.mk z ∈ S₀
    · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS₀
      rcases hzS₀ with hz1 | hzK | hzKi
      · exact Or.inl (Or.inl (Or.inl (by
          rw [← carrier_one]; exact ConjClasses.mem_carrier_iff_mk_eq.mpr hz1)))
      · exact Or.inl (Or.inl (Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr hzK)))
      · exact Or.inl (Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr hzKi))
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨ConjClasses.mk z, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzS₀⟩, hsc⟩, ConjClasses.mem_carrier_mk⟩)
  · rintro (((hz1 | hzK) | hzKi) | hzS)
    · rw [(hz1 : z = 1)]; exact ⟨x, ConjClasses.mem_carrier_mk, x⁻¹,
        ConjClasses.mem_carrier_inv_iff.mpr (by simpa using ConjClasses.mem_carrier_mk),
        mul_inv_cancel x⟩
    · exact (structureConstant_pos_iff_subset.mp (hsc_KKi_K ▸ hm_pos)) hzK
    · exact (structureConstant_pos_iff_subset.mp (hsc_KKi_Ki ▸ hm_pos)) hzKi
    · obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hzS
      exact (structureConstant_pos_iff_subset.mp (Finset.mem_filter.mp hC).2) hzC

/-- If `x` is an element of a finite group `G` whose conjugacy class `K = ConjClasses.mk x`
satisfies `K^2 = K ∪ K⁻¹`, then either `⟨K⟩` is an elementary abelian `p`-group for some prime `p`
with `x` a `p`-element, or there exist a prime `p` and a normal subgroup `M ◁ G` with `M ≤ ⟨K⟩`
such that `x` is a `p`-element, `∀ y ∈ M, IsConj x (x * y)`, and `⟨K⟩ ⧸ M.subgroupOf ⟨K⟩` is a
`p`-group. -/
theorem theorem_3_1_structure {G : Type u} [Group G] [Finite G] (x : G)
    (h : (ConjClasses.mk x).carrier * (ConjClasses.mk x).carrier =
      (ConjClasses.mk x).carrier ∪ (ConjClasses.mk x)⁻¹.carrier) :
    (∃ p : ℕ, p.Prime ∧ Group.IsPrimePowerElement p x ∧
      Group.IsElementaryAbelianPGroup p (Subgroup.closure (ConjClasses.mk x).carrier)) ∨
    (∃ (p : ℕ) (M : Subgroup G) (_ : M.Normal), p.Prime ∧
      M ≤ Subgroup.closure (ConjClasses.mk x).carrier ∧
      Group.IsPrimePowerElement p x ∧ (∀ y ∈ M, IsConj x (x * y)) ∧
      IsPGroup p (Subgroup.closure (ConjClasses.mk x).carrier ⧸
        M.subgroupOf (Subgroup.closure (ConjClasses.mk x).carrier))) := by
  let K := ConjClasses.mk x; let N := Subgroup.closure K.carrier
  by_cases hK_real : K = K⁻¹
  · change K.carrier * K.carrier = K.carrier ∪ K⁻¹.carrier at h
    have hKK : K.carrier * K⁻¹.carrier = K.carrier := by
      rw [← hK_real, Set.union_self] at h; simpa [← hK_real] using h
    have hK1 : K = 1 := one_mem_carrier_iff.mp (hKK ▸ ⟨x, ConjClasses.mem_carrier_mk, x⁻¹,
      ConjClasses.mem_carrier_inv_iff.mpr (by simpa using ConjClasses.mem_carrier_mk),
      mul_inv_cancel x⟩)
    have hx1 : x = 1 := by
      have hxK : x ∈ (1 : ConjClasses G).carrier := hK1 ▸ ConjClasses.mem_carrier_mk
      rwa [carrier_one] at hxK
    have hN_bot : Subgroup.closure K.carrier = ⊥ := by
      rw [hK1, carrier_one, Subgroup.closure_eq_bot_iff]; exact fun z hz ↦ hz
    refine Or.inl ⟨2, Nat.prime_two, hx1 ▸ Group.isPrimePowerElement_one Nat.prime_two, ?_⟩
    rw [hN_bot]
    exact ⟨⟨⟨fun a b ↦ by simp [Subsingleton.elim a b]⟩⟩, fun a ↦ by simp [Subsingleton.elim a 1]⟩
  · classical
    let hfin : Fintype G := Fintype.ofFinite G
    obtain ⟨hKK_sum, hKiKi_sum, hKKi_decomp, hKKi_eq⟩ := theorem31_kk_inv_decomp x h hK_real
    let m := TauCeti.structureConstant K K K; let n := TauCeti.structureConstant K K K⁻¹
    let S₀ : Finset (ConjClasses G) := {1, K, K⁻¹}
    let S_classes : Finset (ConjClasses G) :=
      (Finset.univ \ S₀).filter (fun C ↦ 0 < TauCeti.structureConstant K K⁻¹ C)
    change K.carrier * K⁻¹.carrier =
      (1 : Set G) ∪ K.carrier ∪ K⁻¹.carrier ∪ (⋃ C ∈ S_classes, C.carrier) at hKKi_eq
    by_cases hS_empty : S_classes = ∅
    · obtain ⟨-, p, hp, hEA⟩ := theorem_C K (by rw [hKKi_eq, hS_empty]; simp)
      have hNP : IsPGroup p N := isPGroup_of_isElementaryAbelianPGroup hEA
      exact Or.inl ⟨p, hp, isPrimePowerElement_of_isPGroup_mem hp hNP
        (Subgroup.subset_closure ConjClasses.mem_carrier_mk), hEA⟩
    · let S_sum : MonoidAlgebra ℚ G := ∑ C ∈ S_classes,
        (TauCeti.structureConstant K K⁻¹ C : ℚ) • TauCeti.classSum ℚ C
      have hKS_eq := theorem31_mul_eq K m n (Nat.card K.carrier) S_sum hKK_sum hKiKi_sum hKKi_decomp
      let M_set : Set G := ⋃ C ∈ S_classes, C.carrier
      let M : Subgroup G := Subgroup.closure M_set
      have hM_norm : M.Normal := normal_closure_biUnion S_classes
      have hM_inv : ∀ y ∈ M_set, y⁻¹ ∈ M_set := fun y hy ↦ by
        obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hy; obtain ⟨hCs, _⟩ := Finset.mem_filter.mp hC
        have hCi_not : C⁻¹ ∉ S₀ := fun hmem ↦ (Finset.mem_sdiff.mp hCs).2 <| by
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h2 | h3
          · exact Or.inl (by rw [← inv_inv C, h1, ConjClasses.inv_one])
          · exact Or.inr (Or.inr (by rw [← inv_inv C, h2]))
          · exact Or.inr (Or.inl (by rw [← inv_inv C, h3, inv_inv]))
        exact Set.mem_iUnion₂.mpr ⟨C⁻¹, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCi_not⟩,
            by rwa [structureConstant_self_inv_inv]⟩,
          by rwa [ConjClasses.mem_carrier_inv_iff, inv_inv]⟩
      have hM_abs : ∀ y ∈ M, ∀ a ∈ K.carrier, a * y ∈ K.carrier := by
        have hgen : ∀ y ∈ M_set, ∀ a ∈ K.carrier, a * y ∈ K.carrier := fun y hy a ha ↦ by
          obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hy
          exact absorbs_class_of_smul_eq hKS_eq hC (Finset.mem_filter.mp hC).2 y hyC a ha
        suffices hind : ∀ y ∈ M,
            (∀ a ∈ K.carrier, a * y ∈ K.carrier) ∧ (∀ a ∈ K.carrier, a * y⁻¹ ∈ K.carrier) from
          fun y hy ↦ (hind y hy).1
        intro y hy; induction hy using Subgroup.closure_induction with
        | mem z hz => exact ⟨hgen z hz, hgen z⁻¹ (hM_inv z hz)⟩
        | one => simp
        | mul u v _ _ ihu ihv =>
          exact ⟨fun a ha ↦ by rw [← mul_assoc]; exact ihv.1 (a * u) (ihu.1 a ha),
            fun a ha ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ihu.2 (a * v⁻¹) (ihv.2 a ha)⟩
        | inv u _ ihu => exact ⟨ihu.2, fun a ha ↦ by simpa using ihu.1 a ha⟩
      have hM_le_N : M ≤ N := by
        rw [Subgroup.closure_le]; intro y hy; obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp
          ((structureConstant_pos_iff_subset.mp (Finset.mem_filter.mp hC).2) hyC)
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ha) (by
          simpa using N.inv_mem (Subgroup.subset_closure (ConjClasses.mem_carrier_inv_iff.mp hb)))
      let q := QuotientGroup.mk' M; let Kbar := K.map q
      have hKbar_car : Kbar.carrier = q '' K.carrier :=
        carrier_map_surjective (QuotientGroup.mk'_surjective M) K
      have hKbar_inv_car : Kbar⁻¹.carrier = q '' K⁻¹.carrier := by
        rw [conjClasses_map_inv]; exact carrier_map_surjective (QuotientGroup.mk'_surjective M) K⁻¹
      have hKbar_mul_inv :
          Kbar.carrier * Kbar⁻¹.carrier = (1 : Set (G ⧸ M)) ∪ Kbar.carrier ∪ Kbar⁻¹.carrier := by
        rw [hKbar_car, hKbar_inv_car, ← Set.image_mul, hKKi_eq]; ext z; constructor
        · rintro ⟨w, ((hw1 | hwK) | hwKi) | hwM, rfl⟩
          · rw [(hw1 : w = 1), map_one]; exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Set.mem_image_of_mem q hwK))
          · exact Or.inr (Set.mem_image_of_mem q hwKi)
          · exact Or.inl (Or.inl ((QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_closure hwM)))
        · rintro ((hz1 | ⟨w, hwK, rfl⟩) | ⟨w, hwKi, rfl⟩)
          · rw [(hz1 : z = 1)]; exact ⟨1, Or.inl (Or.inl (Or.inl rfl)), map_one q⟩
          · exact ⟨w, Or.inl (Or.inl (Or.inr hwK)), rfl⟩
          · exact ⟨w, Or.inl (Or.inr hwKi), rfl⟩
      obtain ⟨-, p, hp, hEA_bar⟩ := theorem_C Kbar hKbar_mul_inv
      have hNbar_p : IsPGroup p (Subgroup.closure Kbar.carrier) :=
        isPGroup_of_isElementaryAbelianPGroup hEA_bar
      obtain ⟨y, hy_p, hy_eq⟩ := Group.exists_isPrimePowerElement_mk'_eq
        (isPrimePowerElement_of_isPGroup_mem hp hNbar_p
          (Subgroup.subset_closure (hKbar_car ▸ Set.mem_image_of_mem q ConjClasses.mem_carrier_mk)))
      have hy_K : y ∈ K.carrier := by
        have hxy_M : x⁻¹ * y ∈ M := (QuotientGroup.eq_one_iff (x⁻¹ * y)).mp
          (by change q (x⁻¹ * y) = 1; rw [map_mul, map_inv, hy_eq, inv_mul_cancel])
        simpa using hM_abs (x⁻¹ * y) hxy_M x ConjClasses.mem_carrier_mk
      have hx_p : Group.IsPrimePowerElement p x := by
        obtain ⟨g, hg⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
          ((ConjClasses.mem_carrier_iff_mk_eq.mp hy_K).trans
            (ConjClasses.mem_carrier_iff_mk_eq.mp ConjClasses.mem_carrier_mk).symm)
        rw [← hg]; exact Group.isPrimePowerElement_conj hy_p g
      have hx_M : ∀ y ∈ M, IsConj x (x * y) := fun y hy ↦ ConjClasses.mk_eq_mk_iff_isConj.mp
        ((ConjClasses.mem_carrier_iff_mk_eq.mp ConjClasses.mem_carrier_mk).trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp (hM_abs y hy x ConjClasses.mem_carrier_mk)).symm)
      let M' : Subgroup N := M.subgroupOf N; have hM'_norm : M'.Normal := Subgroup.normal_subgroupOf
      let f : N →* G ⧸ M := q.comp N.subtype
      have hf_ker : f.ker = M' := by ext z; exact QuotientGroup.eq_one_iff (z : G)
      have hf_range : f.range = Subgroup.closure Kbar.carrier := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.map_closure, hKbar_car]
      have hNM'_p : IsPGroup p (N ⧸ M') := hNbar_p.of_equiv
        ((((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
          (QuotientGroup.quotientKerEquivRange f)).trans (MulEquiv.subgroupCongr hf_range)).symm)
      exact Or.inr ⟨p, M, hM_norm, hp, hM_le_N, hx_p, hx_M, hNM'_p⟩

/-- If $x$ is an element of a finite group $G$ whose conjugacy class $K = x^G$ satisfies
$K^2 = K \cup K^{-1}$, then $\langle K \rangle$ is solvable and there exists a prime $p$ such that
$x$ is a $p$-element and $\langle K \rangle$ is $p$-nilpotent. -/
theorem theorem_3_1 {G : Type u} [Group G] [Finite G] (x : G)
    (h : (ConjClasses.mk x).carrier * (ConjClasses.mk x).carrier =
      (ConjClasses.mk x).carrier ∪ (ConjClasses.mk x)⁻¹.carrier) :
    Group.IsSolvable (Subgroup.closure (ConjClasses.mk x).carrier) ∧
      ∃ p : ℕ, p.Prime ∧ Group.IsPrimePowerElement p x ∧
        Group.IsPNilpotent p (Subgroup.closure (ConjClasses.mk x).carrier) := by
  rcases theorem_3_1_structure x h with ⟨p, hp, hx_p, hEA⟩ |
      ⟨p, M, hM_norm, hp, hM_le, hx_p, hx_M, hNM'_p⟩
  · have hNP : IsPGroup p (Subgroup.closure (ConjClasses.mk x).carrier) :=
      isPGroup_of_isElementaryAbelianPGroup hEA
    have hcomm : IsMulCommutative (Subgroup.closure (ConjClasses.mk x).carrier) := hEA.1
    exact ⟨inferInstance, p, hp, hx_p, isPNilpotent_of_isPGroup hNP⟩
  · let N := Subgroup.closure (ConjClasses.mk x).carrier
    let M' : Subgroup N := M.subgroupOf N
    have hM'_norm : M'.Normal := Subgroup.normal_subgroupOf
    let eM : M' ≃* M := Subgroup.subgroupOfEquivOfLe hM_le
    have hx_smul : ∀ y ∈ x • (M : Set G), ∀ z ∈ x • (M : Set G), IsConj y z :=
      (M.forall_mem_smul_isConj_iff_forall_mem_isConj_mul x).mpr hx_M
    have hM'_solv : Group.IsSolvable M' :=
      eM.isSolvable_congr.mpr (theorem_2_1_a M x hx_smul)
    have hM'_pnilp : Group.IsPNilpotent p M' :=
      eM.isPNilpotent_congr.mpr (theorem_2_1_b M x hx_p hx_smul)
    have : Fact p.Prime := ⟨hp⟩
    have hNM'_nilp : Group.IsNilpotent (N ⧸ M') := hNM'_p.isNilpotent
    exact ⟨(Group.isSolvable_iff_subgroup_quotient M').mpr ⟨hM'_solv, inferInstance⟩, p, hp, hx_p,
      isPNilpotent_of_normal_of_quotient_isPGroup hp hM'_pnilp hNM'_p⟩

/-- Concrete non-vacuity witness in the non-abelian group `group21` of order `21`: there exists a
nontrivial element `x : group21` with `ConjClasses.mk x = group21ClassA` whose conjugacy class `K`
is non-real, satisfies `K^2 = K ∪ K⁻¹`, and generates a solvable and `7`-nilpotent normal subgroup
`⟨K⟩` of order `7` with `x` a `7`-element. -/
theorem group21ClassA_theorem_3_1_witness :
    Nat.card group21 = 21 ∧ ¬ IsMulCommutative group21 ∧
      ∃ x : group21, x ≠ 1 ∧ ConjClasses.mk x = group21ClassA ∧
        ConjClasses.mk x ≠ (ConjClasses.mk x)⁻¹ ∧
        (ConjClasses.mk x).carrier * (ConjClasses.mk x).carrier =
          (ConjClasses.mk x).carrier ∪ (ConjClasses.mk x)⁻¹.carrier ∧
        Group.IsSolvable (Subgroup.closure (ConjClasses.mk x).carrier) ∧
        Nat.Prime 7 ∧ Group.IsPrimePowerElement 7 x ∧
        Group.IsPNilpotent 7 (Subgroup.closure (ConjClasses.mk x).carrier) := by
  have : Finite group21 := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hcard, hnc, hne, -, -, -, hEA⟩ := group21ClassA_theorem_C
  obtain ⟨x, hx⟩ := group21ClassA.exists_rep
  have hx_ne : x ≠ 1 := by
    rintro rfl
    exact hne (by rw [← hx, ← ConjClasses.one_eq_mk_one, ConjClasses.inv_one])
  have hNP : IsPGroup 7 (Subgroup.closure (ConjClasses.mk x).carrier) := by
    rw [hx]; exact isPGroup_of_isElementaryAbelianPGroup hEA
  have hsolv : Group.IsSolvable (Subgroup.closure (ConjClasses.mk x).carrier) := by
    rw [hx]; have hcomm := hEA.1; infer_instance
  exact ⟨hcard, hnc, x, hx_ne, hx, hx.symm ▸ hne, hx.symm ▸ group21ClassA_sq, hsolv, by decide,
    isPrimePowerElement_of_isPGroup_mem (by decide) hNP
      (Subgroup.subset_closure ConjClasses.mem_carrier_mk),
    isPNilpotent_of_isPGroup hNP⟩

end Theorem31

end Papers.arxiv_2410_02393
