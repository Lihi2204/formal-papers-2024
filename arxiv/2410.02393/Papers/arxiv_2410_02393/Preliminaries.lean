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

public import PaperLib.GroupTheory.Finite.PrimePowerCovering
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.PGroup.ConjClassProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.StructureConstants

import PaperLib.GroupTheory.Coset.ConjugateCoset
import TauCeti.Algebra.Group.ConjFinite

/-!
# Preliminaries on Cosets, Real Class Products, and Class-Sum Pairings

This module develops the preliminary machinery from Section 2 of *An Arad and Fisman's theorem on
products of conjugacy classes revisited* (`arXiv:2410.02393v1`).

Specifically, this file provides:
1. **Theorem 2.1(a)–(b)** (`theorem_2_1_a`, `theorem_2_1_b`) and coset-conjugacy equivalences
   relating $x N \subseteq x^G$ with pointwise conjugacy $\forall n \in N,\, x \sim x n$.
2. **Lemma 2.2** (`lemma_2_2`, `lemma_2_2_isRealClass`, `lemma_2_2_mulInvCarrier`): if $K$ and $D$
   are conjugacy classes of a finite group $G$ with $K K^{-1} = 1 \cup D \cup D^{-1}$ and $K$ is
   real, then $D$ is real (proved under standard Lean axioms).
3. **Class-sum pairing** (`classSumPairing`) on $k[G]$ (in particular $\mathbb{C}[G]$): the linear
   coordinate functional $(\widehat{S}, \widehat{D}) = |D|^{-1} \sum_{x \in D} S_x$, which equals
   $n_D$ on any class-sum combination $\widehat{S} = \sum_C n_C \widehat{C}$, together with its
   `_def` and `@[simp, grind =]` APIs.
4. **Structure-constant identities and Lemma 2.3** (`lemma_2_3_i`, `lemma_2_3_ii`,
   `lemma_2_3_iii`, plus polymorphic `k` and `TauCeti.structureConstant` forms): the inversion and
   reciprocity formulas for $(\widehat{D_1} \widehat{D_2}, \widehat{D_3})$ in $\mathbb{C}[G]$,
   proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_02393.theorem_2_1_a`, `Papers.arxiv_2410_02393.theorem_2_1_b`:
  solvability and normal $p$-complement conclusions for a normal subgroup $N \trianglelefteq G$
  when all elements of $x N$ are conjugate in $G$.
* `Papers.arxiv_2410_02393.forall_mem_isConj_leftCoset_iff`: equivalence of coset conjugacy with
  `∀ n ∈ N, IsConj x (x * n)`.
* `Papers.arxiv_2410_02393.lemma_2_2`, `Papers.arxiv_2410_02393.lemma_2_2_isRealClass`,
  `Papers.arxiv_2410_02393.lemma_2_2_mulInvCarrier`: reality propagation along
  $K K^{-1} = 1 \cup D \cup D^{-1}$.
* `Papers.arxiv_2410_02393.classSumPairing`, `Papers.arxiv_2410_02393.classSumPairing_def`,
  `Papers.arxiv_2410_02393.classSumPairing_classSum`,
  `Papers.arxiv_2410_02393.classSumPairing_classSum_mul`: the class-sum coordinate pairing and its
  evaluation rules.
* `Papers.arxiv_2410_02393.structureConstant_mul_card`,
  `Papers.arxiv_2410_02393.structureConstant_inv`,
  `Papers.arxiv_2410_02393.structureConstant_self_inv_inv`,
  `Papers.arxiv_2410_02393.structureConstant_one_right`,
  `Papers.arxiv_2410_02393.sum_structureConstant_mul_card`: natural-number structure-constant
  reciprocity and augmentation identities.
* `Papers.arxiv_2410_02393.lemma_2_3_i`, `Papers.arxiv_2410_02393.lemma_2_3_ii`,
  `Papers.arxiv_2410_02393.lemma_2_3_iii`: class-sum pairing identities in $\mathbb{C}[G]$.

## Source correspondence

* `main.tex`:
  * Lines 121–128 (Theorem 2.1(a)–(b) and coset equivalence helpers):
    `theorem_2_1_a`, `theorem_2_1_b`, `forall_mem_isConj_leftCoset_iff`,
    `forall_mem_isConj_smul_iff`.
  * Lines 133–135 (Lemma 2.2): `lemma_2_2`, `lemma_2_2_isRealClass`, `lemma_2_2_mulInvCarrier`.
  * Line 137 (class-sum pairing): `classSumPairing`, `classSumPairing_sum_classSum`.
  * Lines 140–145 (Lemma 2.3): `lemma_2_3_i`, `lemma_2_3_ii`, `lemma_2_3_iii`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2410_02393

/-! ### 1. Coset Conjugacy Equivalences -/

section CosetConjugacy

/-- All elements of the left coset `{x} * (N : Set G)` are mutually conjugate in `G` if and only
if every `x * n` (`n ∈ N`) is conjugate to `x`. -/
theorem forall_mem_isConj_leftCoset_iff {G : Type*} [Group G] (N : Subgroup G) (x : G) :
    (∀ y ∈ ({x} : Set G) * (N : Set G), ∀ z ∈ ({x} : Set G) * (N : Set G), IsConj y z) ↔
      ∀ n ∈ N, IsConj x (x * n) := by
  constructor
  · intro h n hn
    exact h x ⟨x, Set.mem_singleton x, 1, N.one_mem, mul_one x⟩
      (x * n) ⟨x, Set.mem_singleton x, n, hn, rfl⟩
  · intro h y hy z hz
    obtain ⟨x₁, hx₁, n₁, hn₁, rfl⟩ := Set.mem_mul.mp hy
    obtain ⟨x₂, hx₂, n₂, hn₂, rfl⟩ := Set.mem_mul.mp hz
    rw [Set.mem_singleton_iff.mp hx₁, Set.mem_singleton_iff.mp hx₂]
    exact (h n₁ hn₁).symm.trans (h n₂ hn₂)

/-- Pointwise-coset formulation of `forall_mem_isConj_leftCoset_iff`: all elements of
`x • (N : Set G)` are conjugate to `x` if and only if `∀ n ∈ N, IsConj x (x * n)`. -/
theorem forall_mem_isConj_smul_iff {G : Type*} [Group G] (N : Subgroup G) (x : G) :
    (∀ y ∈ x • (N : Set G), IsConj x y) ↔ ∀ n ∈ N, IsConj x (x * n) := by
  simp [Set.mem_smul_set, smul_eq_mul]

/-- If `N` is a normal subgroup of a finite group `G` and `x : G` is an element such that all
elements of the left coset `x • (N : Set G)` are conjugate in `G`, then `N` is solvable. -/
theorem theorem_2_1_a {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G)
    (h : ∀ y ∈ x • (N : Set G), ∀ z ∈ x • (N : Set G), IsConj y z) :
    Group.IsSolvable N :=
  N.isSolvable_of_forall_mem_isConj_mul x
    ((N.forall_mem_smul_isConj_iff_forall_mem_isConj_mul x).mp h)

/-- If `N` is a normal subgroup of a finite group `G` and `x : G` is a `p`-element for some prime
`p` such that all elements of the left coset `x • (N : Set G)` are conjugate in `G`, then `N` has
a normal `p`-complement (`Group.IsPNilpotent p N`). Proved under standard Lean axioms. -/
theorem theorem_2_1_b {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {p : ℕ}
    (x : G) (hx : Group.IsPrimePowerElement p x)
    (h : ∀ y ∈ x • (N : Set G), ∀ z ∈ x • (N : Set G), IsConj y z) :
    Group.IsPNilpotent p N :=
  N.isPNilpotent_of_forall_mem_isConj_mul hx
    ((N.forall_mem_smul_isConj_iff_forall_mem_isConj_mul x).mp h)

end CosetConjugacy

/-! ### 2. Structure-Constant Reciprocity and Augmentation Identities -/

section StructureConstants

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private def ProductTriple (C₁ C₂ C₃ : ConjClasses G) : Type _ :=
  {t : C₁.carrier × C₂.carrier × C₃.carrier // (t.1 : G) * t.2.1 * t.2.2 = 1}

private instance (C₁ C₂ C₃ : ConjClasses G) : Fintype (ProductTriple C₁ C₂ C₃) := by
  unfold ProductTriple
  infer_instance

private def productTripleSigmaEquiv (C₁ C₂ C₃ : ConjClasses G) :
    ProductTriple C₁ C₂ C₃⁻¹ ≃
      Σ z : (C₃⁻¹).carrier, {p : C₁.carrier × C₂.carrier // (p.1 : G) * p.2 = (z : G)⁻¹} where
  toFun t := ⟨t.1.2.2, ⟨(t.1.1, t.1.2.1), mul_eq_one_iff_eq_inv.mp t.2⟩⟩
  invFun s := ⟨(s.2.1.1, s.2.1.2, s.1), mul_eq_one_iff_eq_inv.mpr s.2.2⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl

private def productTripleCyclicEquiv (C₁ C₂ C₃ : ConjClasses G) :
    ProductTriple C₁ C₂ C₃ ≃ ProductTriple C₃ C₁ C₂ where
  toFun t := ⟨(t.1.2.2, t.1.1, t.1.2.1), by
    have h := t.2
    calc (t.1.2.2 : G) * t.1.1 * t.1.2.1
        = (t.1.2.2 : G) * ((t.1.1 : G) * t.1.2.1 * t.1.2.2) * (t.1.2.2 : G)⁻¹ := by group
      _ = 1 := by rw [h]; group⟩
  invFun t := ⟨(t.1.2.1, t.1.2.2, t.1.1), by
    have h := t.2
    calc (t.1.2.1 : G) * t.1.2.2 * t.1.1
        = (t.1.1 : G)⁻¹ * ((t.1.1 : G) * t.1.2.1 * t.1.2.2) * (t.1.1 : G) := by group
      _ = 1 := by rw [h]; group⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl

private lemma card_productTriple (C₁ C₂ C₃ : ConjClasses G) :
    Fintype.card (ProductTriple C₁ C₂ C₃⁻¹) =
      TauCeti.structureConstant C₁ C₂ C₃ * Nat.card C₃.carrier := by
  rw [Fintype.card_congr (productTripleSigmaEquiv C₁ C₂ C₃), Fintype.card_sigma]
  have hfib : ∀ z : (C₃⁻¹).carrier,
      Fintype.card {p : C₁.carrier × C₂.carrier // (p.1 : G) * p.2 = (z : G)⁻¹} =
        TauCeti.structureConstant C₁ C₂ C₃ := fun z ↦ by
    have hz : ConjClasses.mk (z : G)⁻¹ = C₃ :=
      ConjClasses.mem_carrier_iff_mk_eq.mp (ConjClasses.mem_carrier_inv_iff.mp z.2)
    have h1 : Fintype.card {p : C₁.carrier × C₂.carrier // (p.1 : G) * p.2 = (z : G)⁻¹} =
        TauCeti.structureConstant C₁ C₂ (ConjClasses.mk (z : G)⁻¹) := by
      rw [TauCeti.structureConstant_mk]
      exact Fintype.card_of_subtype _ (by simp)
    exact h1.trans (congrArg (TauCeti.structureConstant C₁ C₂) hz)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    ← Nat.card_eq_fintype_card, ConjClasses.card_carrier_inv]

/-- Reciprocity identity for structure constants:
`a(C₁, C₂, C₃) * |C₃| = a(C₁, C₃⁻¹, C₂⁻¹) * |C₂|`. -/
theorem structureConstant_mul_card (C₁ C₂ C₃ : ConjClasses G) :
    TauCeti.structureConstant C₁ C₂ C₃ * Nat.card C₃.carrier =
      TauCeti.structureConstant C₁ C₃⁻¹ C₂⁻¹ * Nat.card C₂.carrier := by
  rw [← card_productTriple C₁ C₂ C₃]
  have heq : Fintype.card (ProductTriple C₁ C₂ C₃⁻¹) =
      Fintype.card (ProductTriple C₃⁻¹ C₁ (C₂⁻¹)⁻¹) := by
    rw [inv_inv]
    exact Fintype.card_congr (productTripleCyclicEquiv C₁ C₂ C₃⁻¹)
  rw [heq, card_productTriple C₃⁻¹ C₁ C₂⁻¹, TauCeti.structureConstant_comm C₃⁻¹ C₁ C₂⁻¹,
    ConjClasses.card_carrier_inv]

/-- Inversion invariance of structure constants:
`a(C₁⁻¹, C₂⁻¹, C₃⁻¹) = a(C₁, C₂, C₃)`. -/
theorem structureConstant_inv (C₁ C₂ C₃ : ConjClasses G) :
    TauCeti.structureConstant C₁⁻¹ C₂⁻¹ C₃⁻¹ = TauCeti.structureConstant C₁ C₂ C₃ := by
  obtain ⟨g, rfl⟩ := C₃.exists_rep
  rw [ConjClasses.inv_mk, TauCeti.structureConstant_comm C₁ C₂ (ConjClasses.mk g),
    TauCeti.structureConstant_mk_eq_card_filter, TauCeti.structureConstant_mk_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.2⁻¹, p.1⁻¹)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by rw [← ConjClasses.inv_mk, hp.2.2.1, inv_inv],
      by rw [← ConjClasses.inv_mk, hp.2.1, inv_inv], by rw [← mul_inv_rev, hp.2.2.2, inv_inv]⟩
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    rw [Prod.mk.injEq, inv_inj, inv_inj] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨a, b⟩ hq
    rw [Finset.mem_filter] at hq
    exact ⟨(b⁻¹, a⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [← ConjClasses.inv_mk, hq.2.2.1], by rw [← ConjClasses.inv_mk, hq.2.1],
      by rw [← mul_inv_rev, hq.2.2.2]⟩, by simp⟩

/-- Symmetry of structure constants for `C * C⁻¹` under class inversion:
`a(C, C⁻¹, E⁻¹) = a(C, C⁻¹, E)`. -/
theorem structureConstant_self_inv_inv (C E : ConjClasses G) :
    TauCeti.structureConstant C C⁻¹ E⁻¹ = TauCeti.structureConstant C C⁻¹ E := by
  calc TauCeti.structureConstant C C⁻¹ E⁻¹
      = TauCeti.structureConstant C⁻¹ (C⁻¹)⁻¹ E⁻¹ := by
          rw [inv_inv, TauCeti.structureConstant_comm]
    _ = TauCeti.structureConstant C C⁻¹ E := structureConstant_inv C C⁻¹ E

/-- Structure constant at the identity class `1`:
`a(C₁, C₂, 1) = |C₁|` if `C₁ = C₂⁻¹` and `0` otherwise. -/
theorem structureConstant_one_right (C₁ C₂ : ConjClasses G) :
    TauCeti.structureConstant C₁ C₂ 1 = if C₁ = C₂⁻¹ then Nat.card C₁.carrier else 0 := by
  have h := structureConstant_mul_card C₁ C₂ 1
  have hcard1 : Nat.card (1 : ConjClasses G).carrier = 1 := by
    rw [ConjClasses.one_eq_mk_one, ConjClasses.card_carrier_mk_one]
  rw [hcard1, mul_one, ConjClasses.inv_one, ConjClasses.one_eq_mk_one,
    TauCeti.structureConstant_mk_one_right] at h
  rw [ConjClasses.one_eq_mk_one, h]
  by_cases hC : C₁ = C₂⁻¹
  · have hC' : C₂⁻¹ = C₁ := hC.symm
    rw [ite_eq_left hC, ite_eq_left hC', one_mul, hC, ConjClasses.card_carrier_inv]
  · have hC' : C₂⁻¹ ≠ C₁ := fun heq ↦ hC heq.symm
    rw [ite_eq_right hC, ite_eq_right hC', zero_mul]

/-- Augmentation identity for structure constants:
`∑ C₃, a(C₁, C₂, C₃) * |C₃| = |C₁| * |C₂|`. -/
theorem sum_structureConstant_mul_card (C₁ C₂ : ConjClasses G) :
    (∑ C₃ : ConjClasses G, TauCeti.structureConstant C₁ C₂ C₃ * Nat.card C₃.carrier) =
      Nat.card C₁.carrier * Nat.card C₂.carrier := by
  simp_rw [← card_productTriple]
  rw [Fintype.sum_equiv (Equiv.inv (ConjClasses G))
    (fun C₃ ↦ Fintype.card (ProductTriple C₁ C₂ C₃⁻¹))
    (fun D ↦ Fintype.card (ProductTriple C₁ C₂ D)) (fun _ ↦ rfl)]
  rw [← Fintype.card_sigma, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun s ↦ (s.2.1.1, s.2.1.2.1)
      invFun := fun p ↦ ⟨ConjClasses.mk ((p.1 : G) * p.2)⁻¹,
        ⟨(p.1, p.2, ⟨((p.1 : G) * p.2)⁻¹, ConjClasses.mem_carrier_mk⟩), mul_inv_cancel _⟩⟩
      left_inv := fun ⟨D, ⟨⟨x, y, z⟩, h⟩⟩ ↦ by
        have hz : (z : G) = ((x : G) * y)⁻¹ := eq_inv_of_mul_eq_one_right h
        have hD : D = ConjClasses.mk ((x : G) * y)⁻¹ := by
          rw [← hz]
          exact (ConjClasses.mem_carrier_iff_mk_eq.mp z.2).symm
        subst hD
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl (Prod.ext rfl
          (Subtype.ext hz.symm)))))
      right_inv := fun ⟨_, _⟩ ↦ rfl }

end StructureConstants

/-! ### 3. Class-Sum Coordinate Pairing -/

section ClassSumPairing

/-- The class-sum coordinate pairing `(S, D̂)` on the group algebra `k[G]`, defined as the average
coefficient `|D|⁻¹ * ∑_{x ∈ D} S_x` over the conjugacy class `D`. On any linear combination
`S = ∑ C, n_C • classSum k C` for finite `G`, this equals `n_D`. -/
noncomputable def classSumPairing {k G : Type*} [DivisionSemiring k] [Group G]
    (S : MonoidAlgebra k G) (D : ConjClasses G) : k :=
  (Nat.card D.carrier : k)⁻¹ * ∑ᶠ x : D.carrier, S.coeff (x : G)

/-- Unfolding identity for `classSumPairing`. -/
theorem classSumPairing_def {k G : Type*} [DivisionSemiring k] [Group G]
    (S : MonoidAlgebra k G) (D : ConjClasses G) :
    classSumPairing S D = (Nat.card D.carrier : k)⁻¹ * ∑ᶠ x : D.carrier, S.coeff (x : G) := by
  rfl

/-- Explicit `Finset.sum` formula for `classSumPairing`. -/
theorem classSumPairing_eq_sum {k G : Type*} [DivisionSemiring k] [Group G]
    (S : MonoidAlgebra k G) (D : ConjClasses G) [Fintype D.carrier] :
    classSumPairing S D = (Nat.card D.carrier : k)⁻¹ * ∑ x : D.carrier, S.coeff (x : G) := by
  rw [classSumPairing_def, finsum_eq_sum_of_fintype]

/-- The class-sum pairing vanishes on `0`. -/
@[simp]
theorem classSumPairing_zero {k G : Type*} [DivisionSemiring k] [Group G]
    (D : ConjClasses G) :
    classSumPairing (0 : MonoidAlgebra k G) D = 0 := by
  simp [classSumPairing_def]

/-- The class-sum pairing is additive in the group-algebra argument. -/
@[simp]
theorem classSumPairing_add {k G : Type*} [DivisionSemiring k] [Group G] [Finite G]
    (S₁ S₂ : MonoidAlgebra k G) (D : ConjClasses G) :
    classSumPairing (S₁ + S₂) D = classSumPairing S₁ D + classSumPairing S₂ D := by
  classical
  let _ : Fintype D.carrier := Fintype.ofFinite D.carrier
  simp only [classSumPairing_eq_sum, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    Finset.sum_add_distrib, mul_add]

/-- The class-sum pairing distributes over finite sums in the group algebra. -/
@[simp]
theorem classSumPairing_sum {ι k G : Type*} [DivisionSemiring k] [Group G] [Finite G]
    (s : Finset ι) (f : ι → MonoidAlgebra k G) (D : ConjClasses G) :
    classSumPairing (∑ i ∈ s, f i) D = ∑ i ∈ s, classSumPairing (f i) D := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, classSumPairing_add, ih, Finset.sum_insert ha]

/-- The class-sum pairing is `k`-linear with respect to scalar multiplication. -/
@[simp]
theorem classSumPairing_smul {k G : Type*} [DivisionSemiring k] [Group G] [Finite G]
    (c : k) (S : MonoidAlgebra k G) (D : ConjClasses G) :
    classSumPairing (c • S) D = c * classSumPairing S D := by
  classical
  let _ : Fintype D.carrier := Fintype.ofFinite D.carrier
  simp only [classSumPairing_eq_sum, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  have hcomm : Commute c (Nat.card D.carrier : k)⁻¹ :=
    (Nat.cast_commute (Nat.card D.carrier) c).symm.inv_right₀
  rw [← mul_assoc, hcomm.symm.eq, mul_assoc]

/-- Evaluation of `classSumPairing` on `1 : MonoidAlgebra k G`. -/
@[simp]
theorem classSumPairing_one {k G : Type*} [DivisionSemiring k] [Group G]
    [Fintype G] [DecidableEq G] (D : ConjClasses G) :
    classSumPairing (1 : MonoidAlgebra k G) D = if D = 1 then 1 else 0 := by
  classical
  by_cases hD : D = 1
  · subst hD
    let _ : Fintype (1 : ConjClasses G).carrier := Fintype.ofFinite _
    have hcard1 : Nat.card (1 : ConjClasses G).carrier = 1 := by
      rw [ConjClasses.one_eq_mk_one, ConjClasses.card_carrier_mk_one]
    rw [classSumPairing_eq_sum, ite_eq_left rfl, hcard1, Nat.cast_one, inv_one, one_mul]
    rw [Finset.sum_eq_single
      (⟨1, ConjClasses.mem_carrier_iff_mk_eq.mpr ConjClasses.one_eq_mk_one.symm⟩ :
        (1 : ConjClasses G).carrier)]
    · simp [MonoidAlgebra.one_def]
    · intro x _ hx
      have hx1 : (x : G) ≠ 1 := fun h ↦ hx (Subtype.ext h)
      simp [MonoidAlgebra.one_def, hx1]
    · simp
  · let _ : Fintype D.carrier := Fintype.ofFinite D.carrier
    rw [classSumPairing_eq_sum, ite_eq_right hD]
    suffices hsum : ∑ x : D.carrier, (1 : MonoidAlgebra k G).coeff (x : G) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx1 : (x : G) ≠ 1 := by
      intro hx
      apply hD
      have hmk := ConjClasses.mem_carrier_iff_mk_eq.mp x.2
      rw [hx, ← ConjClasses.one_eq_mk_one] at hmk
      exact hmk.symm
    simp [MonoidAlgebra.one_def, hx1]

/-- Evaluation of `classSumPairing` on a single class sum `TauCeti.classSum k C`. -/
@[simp, grind =]
theorem classSumPairing_classSum {k G : Type*} [DivisionSemiring k] [CharZero k]
    [Group G] [Fintype G] [DecidableEq G] (C D : ConjClasses G) :
    classSumPairing (TauCeti.classSum k C) D = if C = D then 1 else 0 := by
  classical
  let _ : Fintype D.carrier := Fintype.ofFinite D.carrier
  rw [classSumPairing_eq_sum]
  have hcard_ne : (Nat.card D.carrier : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos D).ne'
  by_cases hCD : C = D
  · subst hCD
    rw [ite_eq_left rfl]
    have hcoeff : ∀ x : C.carrier, (TauCeti.classSum k C).coeff (x : G) = 1 := fun x ↦ by
      rw [TauCeti.classSum_coeff, ite_eq_left (ConjClasses.mem_carrier_iff_mk_eq.mp x.2)]
    simp_rw [hcoeff, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_one]
    exact inv_mul_cancel₀ hcard_ne
  · rw [ite_eq_right hCD]
    suffices hsum : ∑ x : D.carrier, (TauCeti.classSum k C).coeff (x : G) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [TauCeti.classSum_coeff, ite_eq_right]
    exact (ConjClasses.mem_carrier_iff_mk_eq.mp x.2).symm ▸ fun h ↦ hCD h.symm

/-- Evaluation of `classSumPairing` on a product of two class sums recovers the structure
constant. -/
@[simp, grind =]
theorem classSumPairing_classSum_mul {k G : Type*} [DivisionSemiring k] [CharZero k]
    [Group G] [Fintype G] [DecidableEq G] (D₁ D₂ D₃ : ConjClasses G) :
    classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₂) D₃ =
      (TauCeti.structureConstant D₁ D₂ D₃ : k) := by
  rw [TauCeti.classSum_mul, classSumPairing_sum]
  simp only [classSumPairing_smul, classSumPairing_classSum]
  rw [Finset.sum_eq_single D₃]
  · simp
  · intro C _ hC
    rw [ite_eq_right hC, mul_zero]
  · simp

/-- On any linear combination of class sums, `classSumPairing` recovers the multiplicity of `D̂`. -/
theorem classSumPairing_sum_classSum {k G : Type*} [DivisionSemiring k] [CharZero k]
    [Group G] [Fintype G] [DecidableEq G] (f : ConjClasses G → k) (D : ConjClasses G) :
    classSumPairing (∑ C : ConjClasses G, f C • TauCeti.classSum k C) D = f D := by
  rw [classSumPairing_sum]
  simp only [classSumPairing_smul, classSumPairing_classSum]
  rw [Finset.sum_eq_single D]
  · simp
  · intro C _ hC
    rw [ite_eq_right hC, mul_zero]
  · simp

/-- On a central element of `k[G]`, `classSumPairing S D` equals `S.coeff g` for every
`g ∈ D.carrier`. -/
theorem classSumPairing_eq_coeff_of_mem_center {k G : Type*} [Field k] [CharZero k]
    [Group G] [Finite G] {S : MonoidAlgebra k G}
    (hS : S ∈ Subalgebra.center k (MonoidAlgebra k G)) {D : ConjClasses G} {g : G}
    (hg : g ∈ D.carrier) :
    classSumPairing S D = S.coeff g := by
  classical
  let _ : Fintype D.carrier := Fintype.ofFinite D.carrier
  rw [classSumPairing_eq_sum]
  have hconst : ∀ x : D.carrier, S.coeff (x : G) = S.coeff g := fun x ↦ by
    have hconj : IsConj (x : G) g := ConjClasses.mk_eq_mk_iff_isConj.mp <|
      (ConjClasses.mem_carrier_iff_mk_eq.mp x.2).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hg).symm
    exact TauCeti.center_coeff_eq_of_isConj ⟨S, hS⟩ hconj
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hcard_ne : (Nat.card D.carrier : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos D).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

end ClassSumPairing

/-! ### 4. Lemma 2.3: Class-Sum Pairing Identities -/

section Lemma23

variable {k G : Type*} [Field k] [CharZero k] [Group G] [Fintype G] [DecidableEq G]

/-- Inversion invariance of class-sum pairings over any characteristic-zero field `k`:
`(\widehat{D₁} \widehat{D₂}, \widehat{D₃}) = (\widehat{D₁⁻¹} \widehat{D₂⁻¹}, \widehat{D₃⁻¹})`. -/
theorem classSumPairing_classSum_mul_inv (D₁ D₂ D₃ : ConjClasses G) :
    classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₂) D₃ =
      classSumPairing (TauCeti.classSum k D₁⁻¹ * TauCeti.classSum k D₂⁻¹) D₃⁻¹ := by
  rw [classSumPairing_classSum_mul, classSumPairing_classSum_mul, structureConstant_inv]

/-- Reciprocity identity for class-sum pairings over any characteristic-zero field `k`:
`(\widehat{D₁} \widehat{D₂}, \widehat{D₃}) =
|D₂| |D₃|⁻¹ (\widehat{D₁} \widehat{D₃⁻¹}, \widehat{D₂⁻¹})`. -/
theorem classSumPairing_classSum_mul_reciprocity (D₁ D₂ D₃ : ConjClasses G) :
    classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₂) D₃ =
      (Nat.card D₂.carrier : k) * (Nat.card D₃.carrier : k)⁻¹ *
        classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₃⁻¹) D₂⁻¹ := by
  rw [classSumPairing_classSum_mul, classSumPairing_classSum_mul]
  have hcard3 : (Nat.card D₃.carrier : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos D₃).ne'
  have hm : (TauCeti.structureConstant D₁ D₂ D₃ : k) * (Nat.card D₃.carrier : k) =
      (TauCeti.structureConstant D₁ D₃⁻¹ D₂⁻¹ : k) * (Nat.card D₂.carrier : k) := by
    exact_mod_cast structureConstant_mul_card D₁ D₂ D₃
  calc (TauCeti.structureConstant D₁ D₂ D₃ : k)
      = ((TauCeti.structureConstant D₁ D₂ D₃ : k) * (Nat.card D₃.carrier : k)) *
          (Nat.card D₃.carrier : k)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hcard3, mul_one]
    _ = ((TauCeti.structureConstant D₁ D₃⁻¹ D₂⁻¹ : k) * (Nat.card D₂.carrier : k)) *
          (Nat.card D₃.carrier : k)⁻¹ := by rw [hm]
    _ = (Nat.card D₂.carrier : k) * (Nat.card D₃.carrier : k)⁻¹ *
          (TauCeti.structureConstant D₁ D₃⁻¹ D₂⁻¹ : k) := by ring

/-- Self-pairing reciprocity identities over any characteristic-zero field `k`:
`(\widehat{D₁} \widehat{D₂}, \widehat{D₁}) =
|D₂| |D₁|⁻¹ (\widehat{D₁} \widehat{D₁⁻¹}, \widehat{D₂⁻¹}) =
(\widehat{D₂} \widehat{D₁⁻¹}, \widehat{D₁⁻¹}) =
(\widehat{D₂⁻¹} \widehat{D₁}, \widehat{D₁})`. -/
theorem classSumPairing_classSum_mul_self_eq (D₁ D₂ : ConjClasses G) :
    classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₂) D₁ =
        (Nat.card D₂.carrier : k) * (Nat.card D₁.carrier : k)⁻¹ *
          classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₁⁻¹) D₂⁻¹ ∧
      classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₂) D₁ =
        classSumPairing (TauCeti.classSum k D₂ * TauCeti.classSum k D₁⁻¹) D₁⁻¹ ∧
      classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₂) D₁ =
        classSumPairing (TauCeti.classSum k D₂⁻¹ * TauCeti.classSum k D₁) D₁ := by
  have h1 := classSumPairing_classSum_mul_reciprocity (k := k) D₁ D₂ D₁
  have h2 : classSumPairing (TauCeti.classSum k D₂ * TauCeti.classSum k D₁⁻¹) D₁⁻¹ =
      classSumPairing (TauCeti.classSum k D₁ * TauCeti.classSum k D₂) D₁ := by
    have hrec := classSumPairing_classSum_mul_reciprocity (k := k) D₂ D₁⁻¹ D₁⁻¹
    have hcard : (Nat.card D₁⁻¹.carrier : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos D₁⁻¹).ne'
    have hcomm : TauCeti.classSum k D₂ * TauCeti.classSum k D₁ =
        TauCeti.classSum k D₁ * TauCeti.classSum k D₂ :=
      Subalgebra.mem_center_iff.mp (TauCeti.classSum_mem_center k D₁) (TauCeti.classSum k D₂)
    rw [inv_inv, mul_inv_cancel₀ hcard, one_mul, hcomm] at hrec
    exact hrec
  have h3 : classSumPairing (TauCeti.classSum k D₂ * TauCeti.classSum k D₁⁻¹) D₁⁻¹ =
      classSumPairing (TauCeti.classSum k D₂⁻¹ * TauCeti.classSum k D₁) D₁ := by
    simpa [inv_inv] using classSumPairing_classSum_mul_inv (k := k) D₂ D₁⁻¹ D₁⁻¹
  exact ⟨h1, h2.symm, h2.symm.trans h3⟩

/-- First class-sum pairing identity in `ℂ[G]`: inversion invariance
`(\widehat{D₁} \widehat{D₂}, \widehat{D₃}) = (\widehat{D₁⁻¹} \widehat{D₂⁻¹}, \widehat{D₃⁻¹})`. -/
theorem lemma_2_3_i (D₁ D₂ D₃ : ConjClasses G) :
    classSumPairing (TauCeti.classSum ℂ D₁ * TauCeti.classSum ℂ D₂) D₃ =
      classSumPairing (TauCeti.classSum ℂ D₁⁻¹ * TauCeti.classSum ℂ D₂⁻¹) D₃⁻¹ :=
  classSumPairing_classSum_mul_inv (k := ℂ) D₁ D₂ D₃

/-- Second class-sum pairing identity in `ℂ[G]`: reciprocity
`(\widehat{D₁} \widehat{D₂}, \widehat{D₃}) =
|D₂| |D₃|⁻¹ (\widehat{D₁} \widehat{D₃⁻¹}, \widehat{D₂⁻¹})`. -/
theorem lemma_2_3_ii (D₁ D₂ D₃ : ConjClasses G) :
    classSumPairing (TauCeti.classSum ℂ D₁ * TauCeti.classSum ℂ D₂) D₃ =
      (Nat.card D₂.carrier : ℂ) * (Nat.card D₃.carrier : ℂ)⁻¹ *
        classSumPairing (TauCeti.classSum ℂ D₁ * TauCeti.classSum ℂ D₃⁻¹) D₂⁻¹ :=
  classSumPairing_classSum_mul_reciprocity (k := ℂ) D₁ D₂ D₃

/-- Third class-sum pairing identity in `ℂ[G]`:
`(\widehat{D₁} \widehat{D₂}, \widehat{D₁}) =
|D₂| |D₁|⁻¹ (\widehat{D₁} \widehat{D₁⁻¹}, \widehat{D₂⁻¹}) =
(\widehat{D₂} \widehat{D₁⁻¹}, \widehat{D₁⁻¹}) =
(\widehat{D₂⁻¹} \widehat{D₁}, \widehat{D₁})`. -/
theorem lemma_2_3_iii (D₁ D₂ : ConjClasses G) :
    classSumPairing (TauCeti.classSum ℂ D₁ * TauCeti.classSum ℂ D₂) D₁ =
        (Nat.card D₂.carrier : ℂ) * (Nat.card D₁.carrier : ℂ)⁻¹ *
          classSumPairing (TauCeti.classSum ℂ D₁ * TauCeti.classSum ℂ D₁⁻¹) D₂⁻¹ ∧
      classSumPairing (TauCeti.classSum ℂ D₁ * TauCeti.classSum ℂ D₂) D₁ =
        classSumPairing (TauCeti.classSum ℂ D₂ * TauCeti.classSum ℂ D₁⁻¹) D₁⁻¹ ∧
      classSumPairing (TauCeti.classSum ℂ D₁ * TauCeti.classSum ℂ D₂) D₁ =
        classSumPairing (TauCeti.classSum ℂ D₂⁻¹ * TauCeti.classSum ℂ D₁) D₁ :=
  classSumPairing_classSum_mul_self_eq (k := ℂ) D₁ D₂

end Lemma23

/-! ### 5. Lemma 2.2: Reality Propagation for $K K^{-1} = 1 \cup D \cup D^{-1}$ -/

section Lemma22

private lemma exists_fixed_of_involutive_odd {α : Type*}
    {f : α → α} (hf : Function.Involutive f) (S : Finset α)
    (hclosed : ∀ x ∈ S, f x ∈ S) (hodd : Odd S.card) :
    ∃ x ∈ S, f x = x := by
  classical
  by_contra hno
  push Not at hno
  have heven : ∀ (n : ℕ) (T : Finset α), T.card = n → (∀ x ∈ T, f x ∈ T) →
      (∀ x ∈ T, f x ≠ x) → Even T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hTn hTcl hTne
      rcases T.eq_empty_or_nonempty with rfl | ⟨x, hxT⟩
      · exact ⟨0, by simp⟩
      · have hfx : f x ∈ T := hTcl x hxT
        have hne : f x ≠ x := hTne x hxT
        let T' := (T.erase x).erase (f x)
        have hT'_card : T'.card = n - 2 := by
          have h1 : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hxT, hTn]
          omega
        have hlt : T'.card < n := by
          have h1 : 1 < T.card := Finset.one_lt_card.mpr ⟨x, hxT, f x, hfx, hne.symm⟩
          omega
        have hT'cl : ∀ y ∈ T', f y ∈ T' := by
          intro y hy
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyT : y ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr
            ⟨fun hfy ↦ hy2 ((hf y).symm.trans ((congrArg f hfy).trans (hf x))),
              Finset.mem_erase.mpr
                ⟨fun hfy ↦ hy1 ((hf y).symm.trans (congrArg f hfy)), hTcl y hyT⟩⟩
        have hT'ne : ∀ y ∈ T', f y ≠ y := fun y hy ↦
          hTne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        obtain ⟨k, hk⟩ := ih T'.card hlt T' rfl hT'cl hT'ne
        rw [hT'_card] at hk
        have h2le : 2 ≤ n := hTn ▸ Finset.one_lt_card.mpr ⟨x, hxT, f x, hfx, hne.symm⟩
        refine ⟨k + 1, ?_⟩
        omega
  exact Nat.not_even_iff_odd.mpr hodd (heven S.card S rfl hclosed hno)

/-- If $K$ and $D$ are conjugacy classes of a finite group $G$ satisfying
$K K^{-1} = 1 \cup D \cup D^{-1}$ and $K$ is real ($K = K^{-1}$), then $D$ is real ($D = D^{-1}$).
-/
theorem lemma_2_2 {G : Type*} [Group G] [Finite G] (K D : ConjClasses G)
    (h : K.carrier * K⁻¹.carrier = (1 : Set G) ∪ D.carrier ∪ D⁻¹.carrier)
    (hK : K = K⁻¹) : D = D⁻¹ := by
  by_contra hD
  have hD1 : D ≠ 1 := by
    rintro rfl
    exact hD ConjClasses.inv_one.symm
  have hDi1 : D⁻¹ ≠ 1 := fun heq ↦ hD1 (by rw [← inv_inv D, heq, ConjClasses.inv_one])
  have h1D : (1 : ConjClasses G) ≠ D := hD1.symm
  have h1Di : (1 : ConjClasses G) ≠ D⁻¹ := hDi1.symm
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hKK : K.carrier * K.carrier = (1 : Set G) ∪ D.carrier ∪ D⁻¹.carrier := by
    simpa [← hK] using h
  have hvan : ∀ C : ConjClasses G, C ∉ ({1, D, D⁻¹} : Finset (ConjClasses G)) →
      TauCeti.structureConstant K K C = 0 := by
    intro C hC
    by_contra hne0
    obtain ⟨g, rfl⟩ := C.exists_rep
    have hpos : 0 < TauCeti.structureConstant K K (ConjClasses.mk g) := Nat.pos_of_ne_zero hne0
    rw [TauCeti.structureConstant_mk_eq_card_filter, Finset.card_pos] at hpos
    obtain ⟨⟨x, y⟩, hxy⟩ := hpos
    rw [Finset.mem_filter] at hxy
    have hmul : g ∈ K.carrier * K.carrier := by
      rw [← hxy.2.2.2]
      exact ⟨x, ConjClasses.mem_carrier_iff_mk_eq.mpr hxy.2.1,
        y, ConjClasses.mem_carrier_iff_mk_eq.mpr hxy.2.2.1, rfl⟩
    rw [hKK] at hmul
    apply hC
    rcases hmul with (h1 | hDmem) | hDimem
    · have hg1 : g = 1 := Set.mem_one.mp h1
      simp [hg1, ← ConjClasses.one_eq_mk_one]
    · simp [ConjClasses.mem_carrier_iff_mk_eq.mp hDmem]
    · simp [ConjClasses.mem_carrier_iff_mk_eq.mp hDimem]
  have hsum : ∑ C : ConjClasses G,
      TauCeti.structureConstant K K C * Nat.card C.carrier =
        Nat.card K.carrier * Nat.card K.carrier :=
    sum_structureConstant_mul_card K K
  let S₀ : Finset (ConjClasses G) := {1, D, D⁻¹}
  rw [← Finset.sum_sdiff (Finset.subset_univ S₀)] at hsum
  have hsdiff0 : ∑ C ∈ Finset.univ \ S₀,
      TauCeti.structureConstant K K C * Nat.card C.carrier = 0 := by
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    rw [hvan C (Finset.mem_sdiff.mp hC).2, zero_mul]
  rw [hsdiff0, zero_add] at hsum
  have h1_not : (1 : ConjClasses G) ∉ ({D, D⁻¹} : Finset (ConjClasses G)) := by
    simp [h1D, h1Di]
  have hS₀ : ∑ C ∈ S₀, TauCeti.structureConstant K K C * Nat.card C.carrier =
      TauCeti.structureConstant K K 1 * Nat.card (1 : ConjClasses G).carrier +
        TauCeti.structureConstant K K D * Nat.card D.carrier +
        TauCeti.structureConstant K K D⁻¹ * Nat.card D⁻¹.carrier := by
    dsimp [S₀]
    rw [Finset.sum_insert h1_not, Finset.sum_pair hD, add_assoc]
  rw [hS₀] at hsum
  have hsc1 : TauCeti.structureConstant K K 1 = Nat.card K.carrier := by
    rw [structureConstant_one_right, ite_eq_left hK]
  have hcard1 : Nat.card (1 : ConjClasses G).carrier = 1 := by
    rw [ConjClasses.one_eq_mk_one, ConjClasses.card_carrier_mk_one]
  have hm_inv : TauCeti.structureConstant K K D⁻¹ = TauCeti.structureConstant K K D := by
    have hinv := structureConstant_inv K K D
    rwa [← hK] at hinv
  rw [hsc1, hcard1, mul_one, hm_inv, ConjClasses.card_carrier_inv] at hsum
  set m := TauCeti.structureConstant K K D
  have hrec : m * Nat.card D.carrier =
      TauCeti.structureConstant K D⁻¹ K * Nat.card K.carrier := by
    have hr := structureConstant_mul_card K K D
    rwa [← hK] at hr
  set r := TauCeti.structureConstant K D⁻¹ K
  have hk_pos : 0 < Nat.card K.carrier := ConjClasses.card_carrier_pos K
  have hsum2 : Nat.card K.carrier + 2 * (r * Nat.card K.carrier) =
      Nat.card K.carrier * Nat.card K.carrier := by
    calc Nat.card K.carrier + 2 * (r * Nat.card K.carrier)
        = Nat.card K.carrier + 2 * (m * Nat.card D.carrier) := by rw [hrec]
      _ = Nat.card K.carrier + m * Nat.card D.carrier + m * Nat.card D.carrier := by ring
      _ = Nat.card K.carrier * Nat.card K.carrier := hsum
  have hmul_eq : (Nat.card K.carrier - 1) * Nat.card K.carrier =
      (2 * r) * Nat.card K.carrier := by
    have hsub : Nat.card K.carrier - 1 + 1 = Nat.card K.carrier := by omega
    calc (Nat.card K.carrier - 1) * Nat.card K.carrier
        = (Nat.card K.carrier - 1 + 1) * Nat.card K.carrier - Nat.card K.carrier := by
            rw [add_mul, one_mul, Nat.add_sub_cancel]
      _ = Nat.card K.carrier * Nat.card K.carrier - Nat.card K.carrier := by rw [hsub]
      _ = (Nat.card K.carrier + 2 * (r * Nat.card K.carrier)) - Nat.card K.carrier := by
            rw [hsum2]
      _ = 2 * (r * Nat.card K.carrier) := Nat.add_sub_cancel_left _ _
      _ = (2 * r) * Nat.card K.carrier := (mul_assoc 2 r _).symm
  have hk_odd_sub : Nat.card K.carrier - 1 = 2 * r := Nat.mul_right_cancel hk_pos hmul_eq
  have hk_odd : Odd (Nat.card K.carrier) := ⟨r, by omega⟩
  let _ : Fintype K.carrier := Fintype.ofFinite K.carrier
  let S : Finset G := Finset.univ.filter (· ∈ K.carrier)
  have hS_card : S.card = Nat.card K.carrier := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype S (fun x ↦ Finset.mem_filter.trans
      (and_iff_right (Finset.mem_univ x)))]
  have hS_closed : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← ConjClasses.mem_carrier_inv_iff, ← hK]
    exact hx.2
  obtain ⟨x₀, hx₀S, hx₀_inv⟩ :=
    exists_fixed_of_involutive_odd inv_involutive S hS_closed (hS_card ▸ hk_odd)
  have hx₀K : x₀ ∈ K.carrier := (Finset.mem_filter.mp hx₀S).2
  have hall_inv : ∀ a ∈ K.carrier, a⁻¹ = a := by
    intro a ha
    have hconj : IsConj x₀ a := ConjClasses.mk_eq_mk_iff_isConj.mp <|
      (ConjClasses.mem_carrier_iff_mk_eq.mp hx₀K).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp ha).symm
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    rw [← hc]
    calc (c * x₀ * c⁻¹)⁻¹ = c * x₀⁻¹ * c⁻¹ := by group
      _ = c * x₀ * c⁻¹ := by rw [hx₀_inv]
  obtain ⟨d, rfl⟩ := D.exists_rep
  have hd_prod : d ∈ K.carrier * K.carrier := by
    rw [hKK]
    exact Or.inl (Or.inr ConjClasses.mem_carrier_mk)
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hd_prod
  have hconj_d : IsConj (a * b) (a * b)⁻¹ := by
    refine isConj_iff.mpr ⟨a, ?_⟩
    calc a * (a * b) * a⁻¹ = (a * a) * b * a⁻¹ := by group
      _ = (a * a⁻¹) * b * a⁻¹ := by rw [hall_inv a ha]
      _ = b * a := by rw [mul_inv_cancel, one_mul, hall_inv a ha]
      _ = b⁻¹ * a⁻¹ := by rw [hall_inv b hb, hall_inv a ha]
      _ = (a * b)⁻¹ := (mul_inv_rev a b).symm
  exact hD (by rw [ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj]; exact hconj_d)

/-- `TauCeti.IsRealClass` variant of `lemma_2_2`. -/
theorem lemma_2_2_isRealClass {G : Type*} [Group G] [Finite G] (K D : ConjClasses G)
    (h : K.carrier * K⁻¹.carrier = (1 : Set G) ∪ D.carrier ∪ D⁻¹.carrier)
    (hK : TauCeti.IsRealClass K) : TauCeti.IsRealClass D := by
  rw [TauCeti.isRealClass_iff_inv_eq] at hK ⊢
  exact (lemma_2_2 K D h hK.symm).symm

/-- `ConjClasses.mulInvCarrier` variant of `lemma_2_2`. -/
theorem lemma_2_2_mulInvCarrier {G : Type*} [Group G] [Finite G] (K D : ConjClasses G)
    (h : K.mulInvCarrier = (1 : Set G) ∪ D.carrier ∪ D⁻¹.carrier)
    (hK : K = K⁻¹) : D = D⁻¹ := by
  rw [ConjClasses.mulInvCarrier_eq_carrier_mul_inv] at h
  exact lemma_2_2 K D h hK

end Lemma22

end Papers.arxiv_2410_02393
