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
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Coset.ConjugateCoset
import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.Subgroup.ChiefSeries
import Papers.arxiv_2410_02393.Preliminaries
import Papers.arxiv_2410_02393.Theorem31
import TauCeti.GroupTheory.Solvable
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.StructureConstants
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Products of Two Conjugacy Classes Equal to Their Union

This module formalizes the structure theorem for pairs of conjugacy classes $A, B$ in a finite
group $G$ satisfying $A B = A \cup B$ (`arXiv:2410.02393v1`, Theorem A and Example 1).

All class-sum reciprocity identities, reality of $A$ and $B$, the elementary abelian case
($M_1 = \emptyset$, via Burnside's $p^a q^b$ theorem), the non-empty residual class-sum reduction
($M_1 = M_2$, $A \langle M_1 \rangle = A$, $B \langle M_1 \rangle = B$), the quotient induction,
the normal $p$-complement step on $\langle M_1 \rangle$, and the order-$10$ dihedral non-vacuity
witness (`DihedralGroup 5`) are proved under standard Lean axioms. The solvability step on the
normal subgroup $\langle M_1 \rangle$ invokes `theorem_2_1_a`, which rests on the Guralnick–Navarro
coset solvability megatheorem (`Subgroup.isSolvable_of_forall_mem_isConj_mul`).

## Main declarations

- `Papers.arxiv_2410_02393.theorem_A`: if $A, B$ are conjugacy classes of a finite group $G$
  with $A B = A \cup B$, then $\langle A \rangle = \langle B \rangle$ is solvable, and for some
  prime $p$ all elements of $A$ and $B$ are $p$-elements and $\langle A \rangle$ is $p$-nilpotent.
- `Papers.arxiv_2410_02393.dihedralFiveClassA`,
  `Papers.arxiv_2410_02393.dihedralFiveClassB`,
  `Papers.arxiv_2410_02393.dihedralFive_card`,
  `Papers.arxiv_2410_02393.dihedralFive_not_isMulCommutative`,
  `Papers.arxiv_2410_02393.dihedralFiveClassA_card`,
  `Papers.arxiv_2410_02393.dihedralFiveClassB_card`,
  `Papers.arxiv_2410_02393.dihedralFive_mul_eq_union`,
  `Papers.arxiv_2410_02393.dihedralFive_witness`: concrete non-abelian order-$10$ witness on
  `DihedralGroup 5` at $p = 5$.

## Source correspondence

- `main.tex`:
  - Lines 91 & 233–281 (Theorem A): `theorem_A`.
  - Line 286 (Example 1, `DihedralGroup 5`): `dihedralFive_mul_eq_union`, `dihedralFive_witness`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise BigOperators IsMulCommutative

namespace Papers.arxiv_2410_02393

universe u

/-! ### 1. Conjugacy-class set and subgroup closure helpers -/

section CarrierHelpers

variable {G : Type*} [Group G]

private lemma carrier_nonempty (C : ConjClasses G) : C.carrier.Nonempty := by
  obtain ⟨g, rfl⟩ := C.exists_rep; exact ⟨g, ConjClasses.mem_carrier_mk⟩

private lemma carrier_one : (1 : ConjClasses G).carrier = (1 : Set G) := by
  rw [ConjClasses.one_eq_mk_one, ConjClasses.carrier_mk_one]; rfl

private lemma one_mem_carrier_iff {C : ConjClasses G} : (1 : G) ∈ C.carrier ↔ C = 1 := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ← ConjClasses.one_eq_mk_one, eq_comm]

private lemma carrier_inv (C : ConjClasses G) : (C⁻¹).carrier = (C.carrier)⁻¹ := by
  ext x; simp [ConjClasses.mem_carrier_inv_iff]

private lemma conj_mem_carrier {C : ConjClasses G} {x : G} (hx : x ∈ C.carrier) (g : G) :
    g * x * g⁻¹ ∈ C.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hx ⊢
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm.trans hx

private lemma carrier_mul_comm (C₁ C₂ : ConjClasses G) :
    C₁.carrier * C₂.carrier = C₂.carrier * C₁.carrier := by
  suffices hsub : ∀ X Y : ConjClasses G, X.carrier * Y.carrier ⊆ Y.carrier * X.carrier from
    Set.Subset.antisymm (hsub C₁ C₂) (hsub C₂ C₁)
  intro X Y z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
  exact Set.mem_mul.mpr ⟨y, hy, y⁻¹ * x * y, by simpa using conj_mem_carrier hx y⁻¹, by group⟩

private lemma normal_closure_carrier (C : ConjClasses G) :
    (Subgroup.closure C.carrier).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  induction hn using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (conj_mem_carrier hx g)
  | one => simp
  | mul x y _ _ ihx ihy => simpa [mul_assoc] using Subgroup.mul_mem _ ihx ihy
  | inv x _ ihx => convert Subgroup.inv_mem _ ihx using 1; group

private lemma normal_closure_biUnion (S : Finset (ConjClasses G)) :
    (Subgroup.closure (⋃ C ∈ S, C.carrier)).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    exact Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨C, hC, conj_mem_carrier hxC g⟩)
  | one => simp
  | mul x y _ _ ihx ihy => simpa [mul_assoc] using Subgroup.mul_mem _ ihx ihy
  | inv x _ ihx => convert Subgroup.inv_mem _ ihx using 1; group

private lemma carrier_map_surjective {Q : Type*} [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) (C : ConjClasses G) :
    (C.map f).carrier = f '' C.carrier := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  rw [ConjClasses.map_mk]
  ext q; constructor
  · intro hq
    rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hq
    obtain ⟨u, rfl⟩ := isConj_iff.mp hq
    obtain ⟨g, rfl⟩ := hf u
    exact ⟨g * c * g⁻¹, conj_mem_carrier ConjClasses.mem_carrier_mk g, by simp [map_mul, map_inv]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
    exact f.map_isConj hx

private lemma closure_le_closure_of_mul_eq_union {A B : ConjClasses G}
    (h : A.carrier * B.carrier = A.carrier ∪ B.carrier) :
    Subgroup.closure B.carrier ≤ Subgroup.closure A.carrier := by
  have hnorm : (Subgroup.closure A.carrier).Normal := normal_closure_carrier A
  obtain ⟨a₀, ha₀⟩ := carrier_nonempty A
  obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := Set.mem_mul.mp (h.symm ▸ Set.mem_union_left _ ha₀)
  have hb₁_mem : b₁ ∈ Subgroup.closure A.carrier := by
    rw [eq_inv_mul_of_mul_eq hab]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ha₁))
      (Subgroup.subset_closure ha₀)
  rw [Subgroup.closure_le]
  intro b hb
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
    ((ConjClasses.mem_carrier_iff_mk_eq.mp hb₁).trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hb).symm)
  exact hnorm.conj_mem b₁ hb₁_mem g

private lemma closure_eq_closure_of_mul_eq_union (A B : ConjClasses G)
    (h : A.carrier * B.carrier = A.carrier ∪ B.carrier) :
    Subgroup.closure A.carrier = Subgroup.closure B.carrier := by
  have hsymm : B.carrier * A.carrier = B.carrier ∪ A.carrier := by
    rw [carrier_mul_comm, Set.union_comm, h]
  exact le_antisymm (closure_le_closure_of_mul_eq_union hsymm)
    (closure_le_closure_of_mul_eq_union h)

private lemma eq_one_of_one_mul_eq_union {B : ConjClasses G}
    (h : (1 : ConjClasses G).carrier * B.carrier = (1 : ConjClasses G).carrier ∪ B.carrier) :
    B = 1 := by
  rw [carrier_one, one_mul] at h
  exact one_mem_carrier_iff.mp (h ▸ Set.mem_union_left _ (Set.mem_singleton 1))

private lemma eq_one_of_self_mul_eq_self [Finite G] {A : ConjClasses G}
    (h : A.carrier * A.carrier = A.carrier) : A = 1 := by
  obtain ⟨a, ha⟩ := carrier_nonempty A
  have hpow : ∀ n : ℕ, a ^ (n + 1) ∈ A.carrier := fun n ↦ by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [pow_succ, ← h]; exact Set.mul_mem_mul ih ha
  have hmem := hpow (orderOf a - 1)
  rw [Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one] at hmem
  exact one_mem_carrier_iff.mp hmem

private lemma ne_inv_of_mul_eq_union {A B : ConjClasses G}
    (h : A.carrier * B.carrier = A.carrier ∪ B.carrier) (hA1 : A ≠ 1) (hB1 : B ≠ 1) :
    A ≠ B⁻¹ := by
  intro hABi
  obtain ⟨b, hb⟩ := carrier_nonempty B
  have hbi : b⁻¹ ∈ A.carrier := by rwa [hABi, ConjClasses.mem_carrier_inv_iff, inv_inv]
  have h1 : (1 : G) ∈ A.carrier ∪ B.carrier := h ▸ ⟨b⁻¹, hbi, b, hb, inv_mul_cancel b⟩
  exact h1.elim (fun hA ↦ hA1 (one_mem_carrier_iff.mp hA))
    (fun hB ↦ hB1 (one_mem_carrier_iff.mp hB))

private lemma closure_subset_one_union_of_sq_subset {A B : ConjClasses G}
    (hAB : A.carrier * B.carrier = A.carrier ∪ B.carrier)
    (hAinv : (A.carrier)⁻¹ = A.carrier)
    (hA2 : A.carrier * A.carrier ⊆ (1 : Set G) ∪ A.carrier ∪ B.carrier) :
    (Subgroup.closure A.carrier : Set G) ⊆ (1 : Set G) ∪ A.carrier ∪ B.carrier := by
  let U : Set G := (1 : Set G) ∪ A.carrier ∪ B.carrier
  have hUA : ∀ u ∈ U, ∀ a ∈ A.carrier, u * a ∈ U := by
    intro u hu a ha
    rcases hu with (hu1 | huA) | huB
    · have hu_eq : u = 1 := hu1
      rw [hu_eq, one_mul]; exact Or.inl (Or.inr ha)
    · exact hA2 (Set.mul_mem_mul huA ha)
    · have hmem : u * a ∈ A.carrier ∪ B.carrier := by
        rw [← hAB, carrier_mul_comm]; exact Set.mul_mem_mul huB ha
      exact hmem.elim (fun hA ↦ Or.inl (Or.inr hA)) Or.inr
  have hind : ∀ x ∈ Subgroup.closure A.carrier,
      (∀ u ∈ U, u * x ∈ U) ∧ (∀ u ∈ U, u * x⁻¹ ∈ U) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem a ha =>
      exact ⟨fun u hu ↦ hUA u hu a ha,
        fun u hu ↦ hUA u hu a⁻¹ (hAinv ▸ Set.inv_mem_inv.mpr ha)⟩
    | one => simp
    | mul x y _ _ ihx ihy =>
      exact ⟨fun u hu ↦ by rw [← mul_assoc]; exact ihy.1 (u * x) (ihx.1 u hu),
        fun u hu ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ihx.2 (u * y⁻¹) (ihy.2 u hu)⟩
    | inv x _ ihx => exact ⟨ihx.2, fun u hu ↦ by simpa using ihx.1 u hu⟩
  intro x hx
  have h1 := (hind x hx).1 1 (Or.inl (Or.inl rfl))
  rwa [one_mul] at h1

private lemma coeff_add_apply (a b : MonoidAlgebra ℚ G) (g : G) :
    (a + b).coeff g = a.coeff g + b.coeff g := by simp

private lemma coeff_smul_apply' (c : ℚ) (a : MonoidAlgebra ℚ G) (g : G) :
    (c • a).coeff g = c * a.coeff g := by simp

end CarrierHelpers

/-! ### 2. Structure-constant reciprocity identities and class-sum helpers -/

section StructureConstantHelpers

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private lemma card_carrier_inv' (C : ConjClasses G) :
    Fintype.card C⁻¹.carrier = Fintype.card C.carrier := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ConjClasses.card_carrier_inv]

private lemma card_carrier_pos' (C : ConjClasses G) : 0 < Fintype.card C.carrier := by
  rw [← Nat.card_eq_fintype_card]; exact ConjClasses.card_carrier_pos C

private lemma structureConstant_mul_card' (C₁ C₂ C₃ : ConjClasses G) :
    TauCeti.structureConstant C₁ C₂ C₃ * Fintype.card C₃.carrier =
      TauCeti.structureConstant C₁ C₃⁻¹ C₂⁻¹ * Fintype.card C₂.carrier := by
  simpa only [Nat.card_eq_fintype_card] using structureConstant_mul_card C₁ C₂ C₃

private lemma structureConstant_one_right' (C₁ C₂ : ConjClasses G) :
    TauCeti.structureConstant C₁ C₂ 1 = if C₁ = C₂⁻¹ then Fintype.card C₁.carrier else 0 := by
  simpa only [Nat.card_eq_fintype_card] using structureConstant_one_right C₁ C₂

private lemma sum_structureConstant_mul_card' (C₁ C₂ : ConjClasses G) :
    (∑ C₃ : ConjClasses G, TauCeti.structureConstant C₁ C₂ C₃ * Fintype.card C₃.carrier) =
      Fintype.card C₁.carrier * Fintype.card C₂.carrier := by
  simpa only [Nat.card_eq_fintype_card] using sum_structureConstant_mul_card C₁ C₂

private lemma structureConstant_eq_zero_of_disjoint {C₁ C₂ C₃ : ConjClasses G}
    (hd : Disjoint C₃.carrier (C₁.carrier * C₂.carrier)) :
    TauCeti.structureConstant C₁ C₂ C₃ = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := carrier_nonempty C₃
  exact Set.disjoint_left.mp hd hx (structureConstant_pos_iff_subset.mp (Nat.pos_of_ne_zero hne) hx)

private lemma structureConstant_eq_zero_of_mul_eq_union {D₁ D₂ C : ConjClasses G}
    (h : D₁.carrier * D₂.carrier = D₁.carrier ∪ D₂.carrier) (hC1 : C ≠ D₁) (hC2 : C ≠ D₂) :
    TauCeti.structureConstant D₁ D₂ C = 0 := by
  refine structureConstant_eq_zero_of_disjoint ?_
  rw [h, Set.disjoint_union_right]
  exact ⟨Set.disjoint_left.mpr fun x hxC hx1 ↦ hC1
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hxC).symm.trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hx1)),
    Set.disjoint_left.mpr fun x hxC hx2 ↦ hC2
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hxC).symm.trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hx2))⟩

private lemma classSum_comm (C₁ C₂ : ConjClasses G) :
    TauCeti.classSum ℚ C₁ * TauCeti.classSum ℚ C₂ =
      TauCeti.classSum ℚ C₂ * TauCeti.classSum ℚ C₁ :=
  Subalgebra.mem_center_iff.mp (TauCeti.classSum_mem_center ℚ C₂) (TauCeti.classSum ℚ C₁)

private lemma classSum_one : TauCeti.classSum ℚ (1 : ConjClasses G) = 1 := by
  rw [ConjClasses.one_eq_mk_one, TauCeti.classSum_mk_one]

private lemma classSum_mul_eq_two_of_vanishing {C₁ C₂ D₁ D₂ : ConjClasses G} (hne : D₁ ≠ D₂)
    (h0 : ∀ C : ConjClasses G, C ≠ D₁ → C ≠ D₂ → TauCeti.structureConstant C₁ C₂ C = 0) :
    TauCeti.classSum ℚ C₁ * TauCeti.classSum ℚ C₂ =
      (TauCeti.structureConstant C₁ C₂ D₁ : ℚ) • TauCeti.classSum ℚ D₁ +
        (TauCeti.structureConstant C₁ C₂ D₂ : ℚ) • TauCeti.classSum ℚ D₂ := by
  rw [TauCeti.classSum_mul,
    ← Finset.sum_sdiff (Finset.subset_univ ({D₁, D₂} : Finset (ConjClasses G)))]
  have hsdiff : ∑ C ∈ Finset.univ \ {D₁, D₂},
      (TauCeti.structureConstant C₁ C₂ C : ℚ) • TauCeti.classSum ℚ C = 0 := by
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hC
    rw [h0 C hC.2.1 hC.2.2, Nat.cast_zero, zero_smul]
  rw [hsdiff, zero_add, Finset.sum_pair hne]

/-! ### 3. Step 2, Step 4, and Step 5 class-sum algebra -/

private lemma classSum_sq_decomp {D₁ D₂ : ConjClasses G}
    (h1 : D₁ ≠ 1) (h2 : D₂ ≠ 1) (hne : D₁ ≠ D₂) (hinv1 : D₁⁻¹ = D₁) (hinv2 : D₂⁻¹ = D₂) :
    TauCeti.classSum ℚ D₁ * TauCeti.classSum ℚ D₁ =
      (Fintype.card D₁.carrier : ℚ) • (1 : MonoidAlgebra ℚ G) +
        (TauCeti.structureConstant D₁ D₁ D₁ : ℚ) • TauCeti.classSum ℚ D₁ +
        ((TauCeti.structureConstant D₁ D₂ D₁ : ℚ) * Fintype.card D₁.carrier /
          Fintype.card D₂.carrier) • TauCeti.classSum ℚ D₂ +
        ∑ C ∈ Finset.univ \ ({1, D₁, D₂} : Finset (ConjClasses G)),
          (TauCeti.structureConstant D₁ D₁ C : ℚ) • TauCeti.classSum ℚ C := by
  let S₀ : Finset (ConjClasses G) := {1, D₁, D₂}
  rw [TauCeti.classSum_mul, ← Finset.sum_sdiff (Finset.subset_univ S₀)]
  have hmem_not : (1 : ConjClasses G) ∉ ({D₁, D₂} : Finset (ConjClasses G)) := by
    simp [h1.symm, h2.symm]
  have hS₀ : ∑ C ∈ S₀, (TauCeti.structureConstant D₁ D₁ C : ℚ) • TauCeti.classSum ℚ C =
      (TauCeti.structureConstant D₁ D₁ 1 : ℚ) • TauCeti.classSum ℚ 1 +
        (TauCeti.structureConstant D₁ D₁ D₁ : ℚ) • TauCeti.classSum ℚ D₁ +
        (TauCeti.structureConstant D₁ D₁ D₂ : ℚ) • TauCeti.classSum ℚ D₂ := by
    rw [Finset.sum_insert hmem_not, Finset.sum_pair hne, add_assoc]
  rw [hS₀, classSum_one]
  have hc1 : TauCeti.structureConstant D₁ D₁ 1 = Fintype.card D₁.carrier := by
    rw [structureConstant_one_right', ite_eq_left hinv1.symm]
  have hc2 : (TauCeti.structureConstant D₁ D₁ D₂ : ℚ) =
      (TauCeti.structureConstant D₁ D₂ D₁ : ℚ) * Fintype.card D₁.carrier /
        Fintype.card D₂.carrier := by
    have hii := lemma_2_3_ii D₁ D₁ D₂
    rw [classSumPairing_classSum_mul, classSumPairing_classSum_mul, hinv2, hinv1] at hii
    have hc2_ne_C : (Nat.card D₂.carrier : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos D₂).ne'
    have hmul_C : (TauCeti.structureConstant D₁ D₁ D₂ : ℂ) * (Nat.card D₂.carrier : ℂ) =
        (TauCeti.structureConstant D₁ D₂ D₁ : ℂ) * (Nat.card D₁.carrier : ℂ) := by
      rw [hii]
      calc (Nat.card D₁.carrier : ℂ) * (Nat.card D₂.carrier : ℂ)⁻¹ *
              (TauCeti.structureConstant D₁ D₂ D₁ : ℂ) * (Nat.card D₂.carrier : ℂ)
          = (TauCeti.structureConstant D₁ D₂ D₁ : ℂ) * (Nat.card D₁.carrier : ℂ) *
              ((Nat.card D₂.carrier : ℂ)⁻¹ * (Nat.card D₂.carrier : ℂ)) := by ring
        _ = (TauCeti.structureConstant D₁ D₂ D₁ : ℂ) * (Nat.card D₁.carrier : ℂ) := by
            rw [inv_mul_cancel₀ hc2_ne_C, mul_one]
    have hnat : TauCeti.structureConstant D₁ D₁ D₂ * Fintype.card D₂.carrier =
        TauCeti.structureConstant D₁ D₂ D₁ * Fintype.card D₁.carrier := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact_mod_cast hmul_C
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (card_carrier_pos' D₂).ne')
      (by exact_mod_cast hnat)
  rw [hc1, hc2, add_comm (∑ C ∈ Finset.univ \ S₀, _) _, add_assoc, add_assoc]

private lemma step4_relation {D₁ D₂ : ConjClasses G}
    (h : D₁.carrier * D₂.carrier = D₁.carrier ∪ D₂.carrier)
    (h1 : D₁ ≠ 1) (h2 : D₂ ≠ 1) (hne : D₁ ≠ D₂) (hinv1 : D₁⁻¹ = D₁) (hinv2 : D₂⁻¹ = D₂) :
    let S₀ : Finset (ConjClasses G) := {1, D₁, D₂}
    let M₁ : MonoidAlgebra ℚ G :=
      ∑ C ∈ Finset.univ \ S₀, (TauCeti.structureConstant D₁ D₁ C : ℚ) • TauCeti.classSum ℚ C
    let M₂ : MonoidAlgebra ℚ G :=
      ∑ C ∈ Finset.univ \ S₀, (TauCeti.structureConstant D₂ D₂ C : ℚ) • TauCeti.classSum ℚ C
    let n₁ : ℚ := TauCeti.structureConstant D₁ D₂ D₁
    let q₁ : ℚ := Fintype.card D₁.carrier
    let q₂ : ℚ := Fintype.card D₂.carrier
    ∃ δ₁ : ℚ,
      n₁ • M₁ = (n₁ * q₁ / q₂) • M₂ + M₁ * TauCeti.classSum ℚ D₂ +
        δ₁ • TauCeti.classSum ℚ D₂ := by
  intro S₀ M₁ M₂ n₁ q₁ q₂
  let K₁ := TauCeti.classSum ℚ D₁
  let K₂ := TauCeti.classSum ℚ D₂
  let n₂ : ℚ := TauCeti.structureConstant D₁ D₂ D₂
  let s₁ : ℚ := TauCeti.structureConstant D₁ D₁ D₁
  let s₂ : ℚ := TauCeti.structureConstant D₂ D₂ D₂
  have hK12 : K₁ * K₂ = n₁ • K₁ + n₂ • K₂ :=
    classSum_mul_eq_two_of_vanishing hne fun C ↦ structureConstant_eq_zero_of_mul_eq_union h
  have hsq1 : K₁ * K₁ = q₁ • (1 : MonoidAlgebra ℚ G) + s₁ • K₁ + (n₁ * q₁ / q₂) • K₂ + M₁ :=
    classSum_sq_decomp h1 h2 hne hinv1 hinv2
  have hSet_eq : ({1, D₂, D₁} : Finset (ConjClasses G)) = S₀ := by ext C; simp [S₀, or_comm]
  have hsq2 : K₂ * K₂ = q₂ • (1 : MonoidAlgebra ℚ G) + (n₂ * q₂ / q₁) • K₁ + s₂ • K₂ + M₂ := by
    have hraw := classSum_sq_decomp h2 h1 hne.symm hinv2 hinv1
    rw [TauCeti.structureConstant_comm D₂ D₁ D₂, hSet_eq] at hraw
    exact hraw.trans (by abel)
  have hq₁_ne : q₁ ≠ 0 := Nat.cast_ne_zero.mpr (card_carrier_pos' D₁).ne'
  have hq₂_ne : q₂ ≠ 0 := Nat.cast_ne_zero.mpr (card_carrier_pos' D₂).ne'
  have hc_cancel1 : (n₁ * q₁ / q₂) * q₂ = n₁ * q₁ := div_mul_cancel₀ _ hq₂_ne
  have hc_cancel2 : (n₁ * q₁ / q₂) * (n₂ * q₂ / q₁) = n₁ * n₂ := by field_simp [hq₁_ne, hq₂_ne]
  have hassoc : (K₁ * K₁) * K₂ = K₁ * (K₁ * K₂) := mul_assoc K₁ K₁ K₂
  rw [hsq1, hK12] at hassoc
  have hlhs : (q₁ • (1 : MonoidAlgebra ℚ G) + s₁ • K₁ + (n₁ * q₁ / q₂) • K₂ + M₁) * K₂ =
      (n₁ * q₁) • (1 : MonoidAlgebra ℚ G) + (s₁ * n₁ + n₁ * n₂) • K₁ +
        (q₁ + s₁ * n₂ + (n₁ * q₁ / q₂) * s₂) • K₂ + (n₁ * q₁ / q₂) • M₂ + M₁ * K₂ := by
    simp only [add_mul, one_mul, Algebra.smul_mul_assoc, hK12, hsq2, smul_add, smul_smul,
      hc_cancel1, hc_cancel2, add_smul]
    abel
  have hrhs : K₁ * (n₁ • K₁ + n₂ • K₂) =
      (n₁ * q₁) • (1 : MonoidAlgebra ℚ G) + (s₁ * n₁ + n₁ * n₂) • K₁ +
        (n₁ * (n₁ * q₁ / q₂) + n₂ * n₂) • K₂ + n₁ • M₁ := by
    simp only [mul_add, Algebra.mul_smul_comm, hsq1, hK12, smul_add, smul_smul]
    rw [mul_comm n₁ s₁, mul_comm n₂ n₁]
    simp only [add_smul]; abel
  rw [hlhs, hrhs] at hassoc
  refine ⟨q₁ + s₁ * n₂ + (n₁ * q₁ / q₂) * s₂ - (n₁ * (n₁ * q₁ / q₂) + n₂ * n₂), ?_⟩
  rw [sub_smul]
  have hsub := congrArg (fun z : MonoidAlgebra ℚ G ↦
    z - ((n₁ * q₁) • (1 : MonoidAlgebra ℚ G) + (s₁ * n₁ + n₁ * n₂) • K₁ +
      (n₁ * (n₁ * q₁ / q₂) + n₂ * n₂) • K₂)) hassoc.symm
  calc n₁ • M₁
      = (n₁ * q₁) • (1 : MonoidAlgebra ℚ G) + (s₁ * n₁ + n₁ * n₂) • K₁ +
          (n₁ * (n₁ * q₁ / q₂) + n₂ * n₂) • K₂ + n₁ • M₁ -
          ((n₁ * q₁) • (1 : MonoidAlgebra ℚ G) + (s₁ * n₁ + n₁ * n₂) • K₁ +
            (n₁ * (n₁ * q₁ / q₂) + n₂ * n₂) • K₂) := by abel
    _ = _ := by rw [hsub]; abel

private lemma mul_classSum_eq_smul_of_outside {S₀ : Finset (ConjClasses G)}
    {f : ConjClasses G → ℕ} {A B : ConjClasses G}
    (h : A.carrier * B.carrier = A.carrier ∪ B.carrier)
    (hinvA : A⁻¹ = A) (hinvB : B⁻¹ = B) (hS₀ : ∀ C ∈ Finset.univ \ S₀, C ≠ 1 ∧ C ≠ A ∧ C ≠ B)
    (h_out : ∀ g : G, ConjClasses.mk g ≠ A → ConjClasses.mk g ≠ B →
      ((∑ C ∈ Finset.univ \ S₀, (f C : ℚ) • TauCeti.classSum ℚ C) *
        TauCeti.classSum ℚ B).coeff g = 0) :
    ∃ m : ℚ,
      (∑ C ∈ Finset.univ \ S₀, (f C : ℚ) • TauCeti.classSum ℚ C) * TauCeti.classSum ℚ B =
        m • TauCeti.classSum ℚ B := by
  let M : MonoidAlgebra ℚ G := ∑ C ∈ Finset.univ \ S₀, (f C : ℚ) • TauCeti.classSum ℚ C
  have hatA : ∀ g : G, ConjClasses.mk g = A → (M * TauCeti.classSum ℚ B).coeff g = 0 := by
    intro g hg
    rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    rw [Algebra.smul_mul_assoc, coeff_smul_apply', TauCeti.coeff_classSum_mul, hg]
    obtain ⟨_, hCA, hCB⟩ := hS₀ C hC
    have hCiA : C⁻¹ ≠ A := fun heq ↦ hCA (by rw [← inv_inv C, heq, hinvA])
    have hCiB : C⁻¹ ≠ B := fun heq ↦ hCB (by rw [← inv_inv C, heq, hinvB])
    have hmul0 : TauCeti.structureConstant C B A * Fintype.card A.carrier = 0 := by
      rw [TauCeti.structureConstant_comm C B A, structureConstant_mul_card' B C A, hinvA,
        TauCeti.structureConstant_comm B A C⁻¹,
        structureConstant_eq_zero_of_mul_eq_union h hCiA hCiB, zero_mul]
    rw [(Nat.mul_eq_zero.mp hmul0).resolve_right (card_carrier_pos' A).ne', Nat.cast_zero, mul_zero]
  obtain ⟨g₀, hg₀⟩ := carrier_nonempty B
  have hmk₀ : ConjClasses.mk g₀ = B := ConjClasses.mem_carrier_iff_mk_eq.mp hg₀
  refine ⟨(M * TauCeti.classSum ℚ B).coeff g₀, ?_⟩
  ext g
  rw [coeff_smul_apply', TauCeti.classSum_coeff]
  by_cases hgB : ConjClasses.mk g = B
  · rw [ite_eq_left hgB, mul_one]
    simp only [M, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Algebra.smul_mul_assoc, coeff_smul_apply', TauCeti.coeff_classSum_mul, hgB, hmk₀]
  · rw [ite_eq_right hgB, mul_zero]
    by_cases hgA : ConjClasses.mk g = A
    · exact hatA g hgA
    · exact h_out g hgA hgB

private lemma absorbs_closure_of_smul_eq {S₀ M_classes : Finset (ConjClasses G)}
    {f : ConjClasses G → ℕ} {D : ConjClasses G} {m : ℚ}
    (hMK : (∑ C ∈ Finset.univ \ S₀, (f C : ℚ) • TauCeti.classSum ℚ C) * TauCeti.classSum ℚ D =
      m • TauCeti.classSum ℚ D)
    (hM_sub : ∀ C ∈ M_classes, C ∈ Finset.univ \ S₀ ∧ 0 < f C)
    (hM_inv : ∀ x ∈ (⋃ C ∈ M_classes, C.carrier), x⁻¹ ∈ (⋃ C ∈ M_classes, C.carrier)) :
    ∀ k ∈ Subgroup.closure (⋃ C ∈ M_classes, C.carrier), ∀ a ∈ D.carrier, a * k ∈ D.carrier := by
  let M_set : Set G := ⋃ C ∈ M_classes, C.carrier
  have hmul : ∀ x ∈ M_set, ∀ a ∈ D.carrier, a * x ∈ D.carrier := by
    intro x hx a ha
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hCs, hCpos⟩ := hM_sub C hC
    have hax_prod : a * x ∈ C.carrier * D.carrier := by
      rw [carrier_mul_comm]; exact Set.mul_mem_mul ha hxC
    have hsc_pos : 0 < TauCeti.structureConstant C D (ConjClasses.mk (a * x)) :=
      mem_carrier_mul_iff_structureConstant_pos.mp hax_prod
    have hpos : 0 < ((∑ B ∈ Finset.univ \ S₀, (f B : ℚ) • TauCeti.classSum ℚ B) *
        TauCeti.classSum ℚ D).coeff (a * x) := by
      rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_pos' (fun B _ ↦ ?_) ⟨C, hCs, ?_⟩
      · rw [Algebra.smul_mul_assoc, coeff_smul_apply', TauCeti.coeff_classSum_mul]; positivity
      · rw [Algebra.smul_mul_assoc, coeff_smul_apply', TauCeti.coeff_classSum_mul]
        exact mul_pos (Nat.cast_pos.mpr hCpos) (Nat.cast_pos.mpr hsc_pos)
    rw [hMK, coeff_smul_apply', TauCeti.classSum_coeff] at hpos
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    by_contra hne_ax
    rw [ite_eq_right hne_ax, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  suffices hind : ∀ k ∈ Subgroup.closure M_set,
      (∀ a ∈ D.carrier, a * k ∈ D.carrier) ∧ (∀ a ∈ D.carrier, a * k⁻¹ ∈ D.carrier) from
    fun k hk ↦ (hind k hk).1
  intro k hk
  induction hk using Subgroup.closure_induction with
  | mem x hx => exact ⟨hmul x hx, hmul x⁻¹ (hM_inv x hx)⟩
  | one => simp
  | mul x y _ _ ihx ihy =>
    exact ⟨fun a ha ↦ by rw [← mul_assoc]; exact ihy.1 (a * x) (ihx.1 a ha),
      fun a ha ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ihx.2 (a * y⁻¹) (ihy.2 a ha)⟩
  | inv x _ ihx => exact ⟨ihx.2, fun a ha ↦ by simpa using ihx.1 a ha⟩

end StructureConstantHelpers

/-! ### 4. Reality of $D_1, D_2$ and Step 5 subgroup construction on `[Finite G]` -/

section FiniteClassSumSteps

variable {G : Type*} [Group G] [Finite G]

private lemma inv_eq_right_of_mul_eq_union {D₁ D₂ : ConjClasses G}
    (h : D₁.carrier * D₂.carrier = D₁.carrier ∪ D₂.carrier)
    (h1 : D₁ ≠ 1) (h2 : D₂ ≠ 1) (hne : D₁ ≠ D₂) :
    D₂⁻¹ = D₂ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let n₁ := TauCeti.structureConstant D₁ D₂ D₁
  let n₂ := TauCeti.structureConstant D₁ D₂ D₂
  have hn₁_pos : 0 < n₁ := structureConstant_pos_iff_subset.mpr (h ▸ Set.subset_union_left)
  have hn₂_pos : 0 < n₂ := structureConstant_pos_iff_subset.mpr (h ▸ Set.subset_union_right)
  have hprod : TauCeti.classSum ℚ D₁ * TauCeti.classSum ℚ D₂ =
      (n₁ : ℚ) • TauCeti.classSum ℚ D₁ + (n₂ : ℚ) • TauCeti.classSum ℚ D₂ :=
    classSum_mul_eq_two_of_vanishing hne fun C ↦ structureConstant_eq_zero_of_mul_eq_union h
  have hcard_prod : n₁ * Fintype.card D₁.carrier + n₂ * Fintype.card D₂.carrier =
      Fintype.card D₁.carrier * Fintype.card D₂.carrier := by
    have hsum := sum_structureConstant_mul_card' D₁ D₂
    rw [← Finset.sum_sdiff (Finset.subset_univ ({D₁, D₂} : Finset (ConjClasses G)))] at hsum
    have hs0 : ∑ C ∈ Finset.univ \ {D₁, D₂},
        TauCeti.structureConstant D₁ D₂ C * Fintype.card C.carrier = 0 := by
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hC
      rw [structureConstant_eq_zero_of_mul_eq_union h hC.2.1 hC.2.2, zero_mul]
    rw [hs0, zero_add, Finset.sum_pair hne] at hsum; exact hsum
  have hc_inv_1 : TauCeti.structureConstant D₁ D₂⁻¹ D₁ = n₁ := by
    refine Nat.mul_right_cancel (card_carrier_pos' D₁) ?_
    calc TauCeti.structureConstant D₁ D₂⁻¹ D₁ * Fintype.card D₁.carrier
        = TauCeti.structureConstant D₁ D₁⁻¹ D₂ * Fintype.card D₂⁻¹.carrier := by
          simpa [inv_inv] using structureConstant_mul_card' D₁ D₂⁻¹ D₁
      _ = TauCeti.structureConstant D₁ D₁⁻¹ D₂⁻¹ * Fintype.card D₂.carrier := by
          rw [← structureConstant_self_inv_inv D₁ D₂, card_carrier_inv']
      _ = n₁ * Fintype.card D₁.carrier := (structureConstant_mul_card' D₁ D₂ D₁).symm
  have hc_inv_2 : TauCeti.structureConstant D₁ D₂⁻¹ D₂⁻¹ = n₂ := by
    refine Nat.mul_right_cancel (card_carrier_pos' D₂⁻¹) ?_
    calc TauCeti.structureConstant D₁ D₂⁻¹ D₂⁻¹ * Fintype.card D₂⁻¹.carrier
        = TauCeti.structureConstant D₂ D₂⁻¹ D₁⁻¹ * Fintype.card D₁.carrier := by
          have hm := structureConstant_mul_card' D₂⁻¹ D₁ D₂⁻¹
          rwa [← TauCeti.structureConstant_comm D₁ D₂⁻¹ D₂⁻¹, inv_inv,
            TauCeti.structureConstant_comm D₂⁻¹ D₂ D₁⁻¹] at hm
      _ = TauCeti.structureConstant D₂ D₁ D₂ * Fintype.card D₂.carrier :=
          (structureConstant_mul_card' D₂ D₁ D₂).symm
      _ = n₂ * Fintype.card D₂⁻¹.carrier := by
          rw [TauCeti.structureConstant_comm D₂ D₁ D₂, card_carrier_inv']
  have hne_inv : D₁ ≠ D₂⁻¹ := ne_inv_of_mul_eq_union h h1 h2
  have hvan_inv : ∀ C : ConjClasses G, C ≠ D₁ → C ≠ D₂⁻¹ →
      TauCeti.structureConstant D₁ D₂⁻¹ C = 0 := by
    have hsum := sum_structureConstant_mul_card' D₁ D₂⁻¹
    rw [← Finset.sum_sdiff (Finset.subset_univ ({D₁, D₂⁻¹} : Finset (ConjClasses G))),
      Finset.sum_pair hne_inv, hc_inv_1, hc_inv_2, card_carrier_inv', hcard_prod] at hsum
    have hs0 : ∑ C ∈ Finset.univ \ {D₁, D₂⁻¹},
        TauCeti.structureConstant D₁ D₂⁻¹ C * Fintype.card C.carrier = 0 := by omega
    intro C hC1 hC2
    have hmul0 := (Finset.sum_eq_zero_iff.mp hs0) C (by simp [hC1, hC2])
    exact (Nat.mul_eq_zero.mp hmul0).resolve_right (card_carrier_pos' C).ne'
  have hprod_inv : TauCeti.classSum ℚ D₁ * TauCeti.classSum ℚ D₂⁻¹ =
      (n₁ : ℚ) • TauCeti.classSum ℚ D₁ + (n₂ : ℚ) • TauCeti.classSum ℚ D₂⁻¹ := by
    rw [classSum_mul_eq_two_of_vanishing hne_inv hvan_inv, hc_inv_1, hc_inv_2]
  have hassoc : (TauCeti.classSum ℚ D₁ * TauCeti.classSum ℚ D₂) * TauCeti.classSum ℚ D₂⁻¹ =
      (TauCeti.classSum ℚ D₁ * TauCeti.classSum ℚ D₂⁻¹) * TauCeti.classSum ℚ D₂ := by
    rw [mul_assoc, classSum_comm D₂ D₂⁻¹, ← mul_assoc]
  rw [hprod, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hprod_inv,
    add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hprod,
    classSum_comm D₂⁻¹ D₂] at hassoc
  obtain ⟨g, hg⟩ := carrier_nonempty D₂
  have hmk : ConjClasses.mk g = D₂ := ConjClasses.mem_carrier_iff_mk_eq.mp hg
  have hcoeff := congrArg (fun x : MonoidAlgebra ℚ G ↦ x.coeff g) hassoc
  simp only [coeff_add_apply, coeff_smul_apply', TauCeti.classSum_coeff, hmk, ite_true,
    ite_eq_right hne.symm, mul_one, mul_zero, zero_add] at hcoeff
  have hsub : (n₁ : ℚ) * ((n₂ : ℚ) * (if D₂ = D₂⁻¹ then (1 : ℚ) else 0)) =
      (n₁ : ℚ) * (n₂ : ℚ) := by linarith
  have hn_ne : (n₁ : ℚ) * (n₂ : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn₁_pos.ne') (Nat.cast_ne_zero.mpr hn₂_pos.ne')
  by_contra hnot
  have hne' : D₂ ≠ D₂⁻¹ := fun heq ↦ hnot heq.symm
  rw [ite_eq_right hne', mul_zero, mul_zero] at hsub
  exact hn_ne hsub.symm

private lemma real_of_mul_eq_union {D₁ D₂ : ConjClasses G}
    (h : D₁.carrier * D₂.carrier = D₁.carrier ∪ D₂.carrier)
    (h1 : D₁ ≠ 1) (h2 : D₂ ≠ 1) (hne : D₁ ≠ D₂) :
    D₁⁻¹ = D₁ ∧ D₂⁻¹ = D₂ := by
  have hsymm : D₂.carrier * D₁.carrier = D₂.carrier ∪ D₁.carrier := by
    rw [carrier_mul_comm, Set.union_comm, h]
  exact ⟨inv_eq_right_of_mul_eq_union hsymm h2 h1 hne.symm,
    inv_eq_right_of_mul_eq_union h h1 h2 hne⟩

omit [Finite G] in
private lemma step5_absorbs [Fintype G] [DecidableEq G] {D₁ D₂ : ConjClasses G}
    (h : D₁.carrier * D₂.carrier = D₁.carrier ∪ D₂.carrier)
    (h1 : D₁ ≠ 1) (h2 : D₂ ≠ 1) (hne : D₁ ≠ D₂) (hinv1 : D₁⁻¹ = D₁) (hinv2 : D₂⁻¹ = D₂)
    (hM_nonempty : ∃ C₀ : ConjClasses G,
      C₀ ∉ ({1, D₁, D₂} : Finset (ConjClasses G)) ∧ 0 < TauCeti.structureConstant D₁ D₁ C₀) :
    ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≤ Subgroup.closure D₁.carrier ∧
      (∀ k ∈ K, ∀ a ∈ D₁.carrier, a * k ∈ D₁.carrier) ∧
      (∀ k ∈ K, ∀ b ∈ D₂.carrier, b * k ∈ D₂.carrier) ∧
      D₁.carrier * D₁.carrier ⊆ (1 : Set G) ∪ D₁.carrier ∪ D₂.carrier ∪ (K : Set G) := by
  let S₀ : Finset (ConjClasses G) := {1, D₁, D₂}
  let M₁ : MonoidAlgebra ℚ G :=
    ∑ C ∈ Finset.univ \ S₀, (TauCeti.structureConstant D₁ D₁ C : ℚ) • TauCeti.classSum ℚ C
  let M₂ : MonoidAlgebra ℚ G :=
    ∑ C ∈ Finset.univ \ S₀, (TauCeti.structureConstant D₂ D₂ C : ℚ) • TauCeti.classSum ℚ C
  let K₁ := TauCeti.classSum ℚ D₁
  let K₂ := TauCeti.classSum ℚ D₂
  let n₁ : ℚ := TauCeti.structureConstant D₁ D₂ D₁
  let n₂ : ℚ := TauCeti.structureConstant D₁ D₂ D₂
  let q₁ : ℚ := Fintype.card D₁.carrier
  let q₂ : ℚ := Fintype.card D₂.carrier
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.mpr
    (structureConstant_pos_iff_subset.mpr (h ▸ Set.subset_union_left))
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mpr
    (structureConstant_pos_iff_subset.mpr (h ▸ Set.subset_union_right))
  have hq₁_pos : 0 < q₁ := Nat.cast_pos.mpr (card_carrier_pos' D₁)
  have hq₂_pos : 0 < q₂ := Nat.cast_pos.mpr (card_carrier_pos' D₂)
  obtain ⟨δ₁, hrel1⟩ := step4_relation h h1 h2 hne hinv1 hinv2
  change n₁ • M₁ = (n₁ * q₁ / q₂) • M₂ + M₁ * K₂ + δ₁ • K₂ at hrel1
  have hsymm : D₂.carrier * D₁.carrier = D₂.carrier ∪ D₁.carrier := by
    rw [carrier_mul_comm, Set.union_comm, h]
  have hS₀_symm : ({1, D₂, D₁} : Finset (ConjClasses G)) = S₀ := by ext C; simp [S₀, or_comm]
  obtain ⟨δ₂, hrel2_raw⟩ := step4_relation hsymm h2 h1 hne.symm hinv2 hinv1
  have hrel2 : n₂ • M₂ = (n₂ * q₂ / q₁) • M₁ + M₂ * K₁ + δ₂ • K₁ := by
    simpa [TauCeti.structureConstant_comm D₂ D₁ D₂, hS₀_symm, M₁, M₂, K₁, n₂, q₁, q₂] using
      hrel2_raw
  have hcomb : (n₂ * q₂ / q₁) • (M₁ * K₂) + n₁ • (M₂ * K₁) =
      (-(n₁ * δ₂)) • K₁ + (-((n₂ * q₂ / q₁) * δ₁)) • K₂ := by
    have hc1 := congrArg (fun z : MonoidAlgebra ℚ G ↦ n₁ • z) hrel2
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      show n₁ * (n₂ * q₂ / q₁) = (n₂ * q₂ / q₁) * n₁ from mul_comm _ _,
      mul_smul (n₂ * q₂ / q₁) n₁ M₁, hrel1, smul_add, smul_add, smul_smul, smul_smul] at hc1
    have hq_cancel : (n₂ * q₂ / q₁) * (n₁ * q₁ / q₂) = n₁ * n₂ := by
      field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [hq_cancel] at hc1
    have hsub := congrArg (fun z : MonoidAlgebra ℚ G ↦
      z - ((n₁ * n₂) • M₂ + (n₁ * δ₂) • K₁ + ((n₂ * q₂ / q₁) * δ₁) • K₂)) hc1.symm
    rw [neg_smul, neg_smul]
    calc (n₂ * q₂ / q₁) • (M₁ * K₂) + n₁ • (M₂ * K₁)
        = (n₁ * n₂) • M₂ + (n₂ * q₂ / q₁) • (M₁ * K₂) + ((n₂ * q₂ / q₁) * δ₁) • K₂ +
            n₁ • (M₂ * K₁) + (n₁ * δ₂) • K₁ -
            ((n₁ * n₂) • M₂ + (n₁ * δ₂) • K₁ + ((n₂ * q₂ / q₁) * δ₁) • K₂) := by abel
      _ = _ := by rw [hsub]; abel
  have hMK_nonneg : ∀ (f : ConjClasses G → ℕ) (D : ConjClasses G) (g : G),
      0 ≤ ((∑ C ∈ Finset.univ \ S₀, (f C : ℚ) • TauCeti.classSum ℚ C) *
        TauCeti.classSum ℚ D).coeff g := by
    intro f D g
    rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun C _ ↦ ?_
    rw [Algebra.smul_mul_assoc, coeff_smul_apply', TauCeti.coeff_classSum_mul]; positivity
  have hcoeff_outside : ∀ g : G, ConjClasses.mk g ≠ D₁ → ConjClasses.mk g ≠ D₂ →
      (M₁ * K₂).coeff g = 0 ∧ (M₂ * K₁).coeff g = 0 := by
    intro g hg1 hg2
    have hc := congrArg (fun z : MonoidAlgebra ℚ G ↦ z.coeff g) hcomb
    rw [coeff_add_apply, coeff_add_apply, coeff_smul_apply', coeff_smul_apply',
      coeff_smul_apply', coeff_smul_apply'] at hc
    have hk1 : K₁.coeff g = 0 := by simp [K₁, TauCeti.classSum_coeff, hg1]
    have hk2 : K₂.coeff g = 0 := by simp [K₂, TauCeti.classSum_coeff, hg2]
    rw [hk1, hk2, mul_zero, mul_zero, add_zero] at hc
    have hw1 : 0 < n₂ * q₂ / q₁ := div_pos (mul_pos hn₂_pos hq₂_pos) hq₁_pos
    have hnn1 : 0 ≤ (M₁ * K₂).coeff g := hMK_nonneg _ D₂ g
    have hnn2 : 0 ≤ (M₂ * K₁).coeff g := hMK_nonneg _ D₁ g
    constructor <;> nlinarith
  have hS₀_mem : ∀ C ∈ Finset.univ \ S₀, C ≠ 1 ∧ C ≠ D₁ ∧ C ≠ D₂ := by
    intro C hC; simpa [S₀] using (Finset.mem_sdiff.mp hC).2
  have hS₀_mem' : ∀ C ∈ Finset.univ \ S₀, C ≠ 1 ∧ C ≠ D₂ ∧ C ≠ D₁ := fun C hC ↦
    ⟨(hS₀_mem C hC).1, (hS₀_mem C hC).2.2, (hS₀_mem C hC).2.1⟩
  obtain ⟨m₂, hM1K2⟩ := mul_classSum_eq_smul_of_outside h hinv1 hinv2 hS₀_mem
    (fun g hg1 hg2 ↦ (hcoeff_outside g hg1 hg2).1)
  obtain ⟨m₁, hM2K1⟩ := mul_classSum_eq_smul_of_outside hsymm hinv2 hinv1 hS₀_mem'
    (fun g hg2 hg1 ↦ (hcoeff_outside g hg1 hg2).2)
  have hM_prop : n₁ • M₁ = (n₁ * q₁ / q₂) • M₂ := by
    change M₁ * K₂ = m₂ • K₂ at hM1K2
    rw [hM1K2] at hrel1
    obtain ⟨g₂, hg₂⟩ := carrier_nonempty D₂
    have hmk₂ : ConjClasses.mk g₂ = D₂ := ConjClasses.mem_carrier_iff_mk_eq.mp hg₂
    have hg₂_not : D₂ ∉ Finset.univ \ S₀ := by simp [S₀]
    have hM_at_g2 : ∀ f : ConjClasses G → ℕ,
        (∑ C ∈ Finset.univ \ S₀, (f C : ℚ) • TauCeti.classSum ℚ C).coeff g₂ = 0 := fun f ↦ by
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      rw [coeff_smul_apply', TauCeti.classSum_coeff, hmk₂,
        ite_eq_right (fun heq : D₂ = C ↦ hg₂_not (heq ▸ hC)), mul_zero]
    have hc2 := congrArg (fun z : MonoidAlgebra ℚ G ↦ z.coeff g₂) hrel1
    rw [coeff_smul_apply', coeff_add_apply, coeff_add_apply, coeff_smul_apply',
      coeff_smul_apply', coeff_smul_apply', hM_at_g2, hM_at_g2] at hc2
    have hk2 : K₂.coeff g₂ = 1 := by simp [K₂, TauCeti.classSum_coeff, hmk₂]
    rw [hk2] at hc2
    have hmδ : m₂ + δ₁ = 0 := by linarith
    calc n₁ • M₁ = (n₁ * q₁ / q₂) • M₂ + (m₂ + δ₁) • K₂ := by rw [hrel1, add_smul]; abel
      _ = (n₁ * q₁ / q₂) • M₂ := by rw [hmδ, zero_smul, add_zero]
  have hpos_iff : ∀ C ∈ Finset.univ \ S₀,
      0 < TauCeti.structureConstant D₁ D₁ C ↔ 0 < TauCeti.structureConstant D₂ D₂ C := by
    intro C hC
    obtain ⟨c, rfl⟩ := C.exists_rep
    have hc := congrArg (fun z : MonoidAlgebra ℚ G ↦ z.coeff c) hM_prop
    rw [coeff_smul_apply', coeff_smul_apply'] at hc
    simp only [M₁, M₂, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      coeff_smul_apply', TauCeti.classSum_coeff] at hc
    rw [Finset.sum_eq_single (ConjClasses.mk c), Finset.sum_eq_single (ConjClasses.mk c)] at hc
    · simp only [ite_true, mul_one] at hc
      have hw : 0 < n₁ * q₁ / q₂ := div_pos (mul_pos hn₁_pos hq₁_pos) hq₂_pos
      refine ⟨fun hp1 ↦ (Nat.cast_pos (α := ℚ)).mp ?_, fun hp2 ↦ (Nat.cast_pos (α := ℚ)).mp ?_⟩
      · have hp1' : 0 < (TauCeti.structureConstant D₁ D₁ (ConjClasses.mk c) : ℚ) :=
          Nat.cast_pos.mpr hp1
        nlinarith
      · have hp2' : 0 < (TauCeti.structureConstant D₂ D₂ (ConjClasses.mk c) : ℚ) :=
          Nat.cast_pos.mpr hp2
        nlinarith
    · intro B _ hB; rw [ite_eq_right hB.symm, mul_zero]
    · exact fun hnot ↦ absurd hC hnot
    · intro B _ hB; rw [ite_eq_right hB.symm, mul_zero]
    · exact fun hnot ↦ absurd hC hnot
  let M_classes : Finset (ConjClasses G) :=
    (Finset.univ \ S₀).filter (fun C ↦ 0 < TauCeti.structureConstant D₁ D₁ C)
  let M_set : Set G := ⋃ C ∈ M_classes, C.carrier
  let K : Subgroup G := Subgroup.closure M_set
  obtain ⟨C₀, hC₀_not, hC₀_pos⟩ := hM_nonempty
  have hC₀_mem : C₀ ∈ M_classes :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ C₀, hC₀_not⟩, hC₀_pos⟩
  have hK_ne_bot : K ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := carrier_nonempty C₀
    have hx₀_ne : x₀ ≠ 1 := by
      rintro rfl; exact hC₀_not (by simp [(one_mem_carrier_iff.mp hx₀).symm])
    intro hbot
    exact hx₀_ne <| Subgroup.mem_bot.mp <|
      hbot ▸ Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨C₀, hC₀_mem, hx₀⟩)
  have hK_le : K ≤ Subgroup.closure D₁.carrier := by
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Set.mem_mul.mp (structureConstant_pos_iff_subset.mp (Finset.mem_filter.mp hC).2 hxC)
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ha) (Subgroup.subset_closure hb)
  have hM_inv : ∀ m ∈ M_set, m⁻¹ ∈ M_set := by
    intro m hm
    obtain ⟨C, hC, hmC⟩ := Set.mem_iUnion₂.mp hm
    obtain ⟨hCs, hCpos⟩ := Finset.mem_filter.mp hC
    obtain ⟨hC1, hCD1, hCD2⟩ := hS₀_mem C hCs
    have hCi_not : C⁻¹ ∉ S₀ := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h1' | hmem'
      · exact hC1 (by rw [← inv_inv C, h1', ConjClasses.inv_one])
      · rcases Finset.mem_insert.mp hmem' with hD1 | hD2
        · exact hCD1 (by rw [← inv_inv C, hD1, hinv1])
        · exact hCD2 (by rw [← inv_inv C, Finset.mem_singleton.mp hD2, hinv2])
    have hCi_pos : 0 < TauCeti.structureConstant D₁ D₁ C⁻¹ := by
      have hsc := structureConstant_inv D₁ D₁ C
      rw [hinv1] at hsc; rwa [hsc]
    refine Set.mem_iUnion₂.mpr ⟨C⁻¹, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCi_not⟩, hCi_pos⟩, ?_⟩
    rwa [ConjClasses.mem_carrier_inv_iff, inv_inv]
  have hD1_K := absorbs_closure_of_smul_eq hM2K1
    (fun C hC ↦ ⟨(Finset.mem_filter.mp hC).1,
      (hpos_iff C (Finset.mem_filter.mp hC).1).mp (Finset.mem_filter.mp hC).2⟩) hM_inv
  have hD2_K := absorbs_closure_of_smul_eq hM1K2
    (fun C hC ↦ Finset.mem_filter.mp hC) hM_inv
  refine ⟨K, normal_closure_biUnion M_classes, hK_ne_bot, hK_le, hD1_K, hD2_K, ?_⟩
  intro z hz
  have hsc_pos : 0 < TauCeti.structureConstant D₁ D₁ (ConjClasses.mk z) :=
    mem_carrier_mul_iff_structureConstant_pos.mp hz
  by_cases hzS₀ : ConjClasses.mk z ∈ S₀
  · rcases Finset.mem_insert.mp hzS₀ with hz1 | hz'
    · exact Or.inl (Or.inl (Or.inl (by
        rw [← carrier_one]; exact ConjClasses.mem_carrier_iff_mk_eq.mpr hz1)))
    · rcases Finset.mem_insert.mp hz' with hzD₁ | hzD₂
      · exact Or.inl (Or.inl (Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr hzD₁)))
      · exact Or.inl (Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr
          (Finset.mem_singleton.mp hzD₂)))
  · exact Or.inr (Subgroup.subset_closure (Set.mem_iUnion₂.mpr
      ⟨ConjClasses.mk z, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzS₀⟩, hsc_pos⟩, ConjClasses.mem_carrier_mk⟩))

end FiniteClassSumSteps

/-! ### 5. Step 3 ($M_1 = \emptyset$) and p-nilpotency extension helpers -/

section GroupTheoryHelpers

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

private lemma lift_isPrimePowerElement_of_absorbs {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} [K.Normal] {D : ConjClasses G} {p : ℕ}
    (habs : ∀ k ∈ K, ∀ a ∈ D.carrier, a * k ∈ D.carrier)
    (hbar : ∀ x ∈ (D.map (QuotientGroup.mk' K)).carrier, Group.IsPrimePowerElement p x) :
    ∀ a ∈ D.carrier, Group.IsPrimePowerElement p a := by
  let q := QuotientGroup.mk' K
  have hcar : (D.map q).carrier = q '' D.carrier :=
    carrier_map_surjective (QuotientGroup.mk'_surjective K) D
  intro a ha
  obtain ⟨y, hy_p, hy_eq⟩ :=
    Group.exists_isPrimePowerElement_mk'_eq (hbar (q a) (hcar ▸ Set.mem_image_of_mem q ha))
  have hy_D : y ∈ D.carrier := by
    simpa using habs (a⁻¹ * y) (QuotientGroup.eq.mp hy_eq.symm) a ha
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
    ((ConjClasses.mem_carrier_iff_mk_eq.mp hy_D).trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp ha).symm)
  exact Group.isPrimePowerElement_conj hy_p g

private lemma step3_elementary_abelian {G : Type u} [Group G] [Finite G]
    {D₁ D₂ : ConjClasses G} (h1 : D₁ ≠ 1) (h2 : D₂ ≠ 1)
    (hclosure_eq : Subgroup.closure D₁.carrier = Subgroup.closure D₂.carrier)
    (hN_sub : (Subgroup.closure D₁.carrier : Set G) ⊆ (1 : Set G) ∪ D₁.carrier ∪ D₂.carrier) :
    let N := Subgroup.closure D₁.carrier
    Group.IsSolvable N ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p N := by
  intro N
  have hN_norm : N.Normal := normal_closure_carrier D₁
  obtain ⟨d₁, hd₁⟩ := carrier_nonempty D₁
  obtain ⟨d₂, hd₂⟩ := carrier_nonempty D₂
  have hd₁_ne : d₁ ≠ 1 := by rintro rfl; exact h1 (one_mem_carrier_iff.mp hd₁)
  have hd₂_ne : d₂ ≠ 1 := by rintro rfl; exact h2 (one_mem_carrier_iff.mp hd₂)
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦
    hd₁_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure hd₁))
  have hN_min : PaperLib.Subgroup.IsMinimalNormal N := by
    refine ⟨hN_norm, hN_ne_bot, fun K hK_norm hKN ↦ ?_⟩
    by_cases hKbot : K = ⊥
    · exact Or.inl hKbot
    · right
      have hex : ∃ k ∈ K, k ≠ 1 := by
        by_contra hall; push Not at hall
        exact hKbot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
      obtain ⟨k, hkK, hk_ne⟩ := hex
      rcases hN_sub (hKN hkK) with (hk1 | hkD₁) | hkD₂
      · exact absurd hk1 hk_ne
      · refine le_antisymm hKN ?_
        change Subgroup.closure D₁.carrier ≤ K
        rw [Subgroup.closure_le]
        intro a ha
        obtain ⟨g, rfl⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
          ((ConjClasses.mem_carrier_iff_mk_eq.mp hkD₁).trans
            (ConjClasses.mem_carrier_iff_mk_eq.mp ha).symm)
        exact hK_norm.conj_mem k hkK g
      · refine le_antisymm hKN ?_
        change Subgroup.closure D₁.carrier ≤ K
        rw [hclosure_eq, Subgroup.closure_le]
        intro b hb
        obtain ⟨g, rfl⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
          ((ConjClasses.mem_carrier_iff_mk_eq.mp hkD₂).trans
            (ConjClasses.mem_carrier_iff_mk_eq.mp hb).symm)
        exact hK_norm.conj_mem k hkK g
  let p₁ := (orderOf d₁).minFac
  let p₂ := (orderOf d₂).minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (mt orderOf_eq_one_iff.mp hd₁_ne)
  have hp₂ : p₂.Prime := Nat.minFac_prime (mt orderOf_eq_one_iff.mp hd₂_ne)
  have hprime_N : ∀ r : ℕ, r.Prime → r ∣ Nat.card N → r = p₁ ∨ r = p₂ := by
    intro r hr hrdvd
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := N) r hrdvd
    have hz_val_ord : orderOf (z : G) = r := (Subgroup.orderOf_coe z).trans hz
    have hz_ne : (z : G) ≠ 1 := fun h1 ↦ hr.ne_one (hz_val_ord.symm.trans (h1 ▸ orderOf_one))
    rcases hN_sub z.2 with (hz1 | hzD₁) | hzD₂
    · exact absurd hz1 hz_ne
    · left
      obtain ⟨g, hg⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
        ((ConjClasses.mem_carrier_iff_mk_eq.mp hd₁).trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp hzD₁).symm)
      have hd₁_r : orderOf d₁ = r := by
        have hord : orderOf (z : G) = orderOf d₁ := by
          rw [← hg]; simpa [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq d₁
        exact hord.symm.trans hz_val_ord
      simpa [p₁, hd₁_r] using hr.minFac_eq.symm
    · right
      obtain ⟨g, hg⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp
        ((ConjClasses.mem_carrier_iff_mk_eq.mp hd₂).trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp hzD₂).symm)
      have hd₂_r : orderOf d₂ = r := by
        have hord : orderOf (z : G) = orderOf d₂ := by
          rw [← hg]; simpa [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq d₂
        exact hord.symm.trans hz_val_ord
      simpa [p₂, hd₂_r] using hr.minFac_eq.symm
  have hdvd_pq : Nat.card N ∣
      p₁ ^ ((Nat.card N).factorization p₁) * p₂ ^ ((Nat.card N).factorization p₂) := by
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne'
      (mul_ne_zero (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero))]
    intro r
    by_cases hr : r.Prime
    · by_cases hrdvd : r ∣ Nat.card N
      · rcases hprime_N r hr hrdvd with rfl | rfl
        · rw [Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hp₁.factorization_self, mul_one]; omega
        · rw [Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero),
            Finsupp.add_apply, Nat.factorization_pow p₂, Finsupp.smul_apply, smul_eq_mul,
            hp₂.factorization_self, mul_one]; omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hrdvd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have hN_solv : Group.IsSolvable N :=
    TauCeti.isSolvable_of_card_dvd_prime_pow_mul_prime_pow hp₁ hp₂ hdvd_pq
  have htop_ne : (⊤ : Subgroup N) ≠ ⊥ := by
    intro htb
    apply hN_ne_bot
    rw [eq_bot_iff]; intro x hx
    have hm : (⟨x, hx⟩ : N) ∈ (⊥ : Subgroup N) := by rw [← htb]; trivial
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hm))
  have hcomm_lt_top : ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ < ⊤ :=
    Group.IsSolvable.commutator_lt_of_ne_bot htop_ne
  have hcomm_map : ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆.map N.subtype = ⁅N, N⁆ := by
    rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  have hcomm_lt : ⁅N, N⁆ < N := by
    rw [← hcomm_map]
    refine lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ hcomm_lt_top.ne ?_
    rw [eq_top_iff]; intro x _
    have hx : (x : G) ∈ ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆.map N.subtype := by
      rw [heq]; exact x.2
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    exact N.subtype_injective hyx ▸ hy
  have hcomm_bot : ⁅N, N⁆ = ⊥ :=
    (hN_min.eq_bot_or_eq_self inferInstance hcomm_lt.le).resolve_right hcomm_lt.ne
  have hN_comm : IsMulCommutative N := Subgroup.commutator_self_eq_bot_iff.mp hcomm_bot
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime (N.one_lt_card_iff_ne_bot.mpr hN_ne_bot).ne'
  have : Fact p.Prime := ⟨hp⟩
  let fpow : N →* N :=
    { toFun := fun x ↦ x ^ p
      map_one' := one_pow p
      map_mul' := fun a b ↦ Commute.mul_pow ((commute_iff_eq a b).mpr (mul_comm' a b)) p }
  let E : Subgroup N := fpow.ker
  have hE_char : E.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun ϕ x hx ↦ by
    change (ϕ x) ^ p = 1; rw [← map_pow]
    exact (congrArg ϕ (MonoidHom.mem_ker.mp hx)).trans (map_one ϕ)
  have hE_norm : (E.map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hE_ne : E.map N.subtype ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd _)
    have hxE : x ∈ E := by change x ^ p = 1; rw [← hx, pow_orderOf_eq_one]
    intro hbot
    have hx1 : x = 1 :=
      Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem N.subtype hxE))
    exact hp.ne_one (hx.symm.trans (hx1 ▸ orderOf_one))
  have hE_eq : E.map N.subtype = N :=
    (hN_min.eq_bot_or_eq_self hE_norm (Subgroup.map_subtype_le E)).resolve_left hE_ne
  have hNP : IsPGroup p N := by
    intro x
    have hx_mem : (x : G) ∈ E.map N.subtype := by rw [hE_eq]; exact x.2
    obtain ⟨y, hyE, hyx⟩ := Subgroup.mem_map.mp hx_mem
    have hyp : y ^ p = 1 := MonoidHom.mem_ker.mp hyE
    exact ⟨1, N.subtype_injective hyx ▸ by simpa [pow_one] using hyp⟩
  exact ⟨hN_solv, p, hp, hNP⟩

/-! ### 6. Induction proof of Theorem A -/

private theorem theorem_A_given_coset_conj
    (hSolv : ∀ {H : Type u} [Group H] [Finite H] (N : Subgroup H) [N.Normal] (x : H),
      (∀ n ∈ N, IsConj x (x * n)) → Group.IsSolvable N)
    (hPNilp : ∀ {H : Type u} [Group H] [Finite H] (N : Subgroup H) [N.Normal] (x : H) (p : ℕ),
      Group.IsPrimePowerElement p x → (∀ n ∈ N, IsConj x (x * n)) → Group.IsPNilpotent p N)
    {G : Type u} [Group G] [Finite G] (A B : ConjClasses G)
    (h : A.carrier * B.carrier = A.carrier ∪ B.carrier) :
    Subgroup.closure A.carrier = Subgroup.closure B.carrier ∧
      Group.IsSolvable (Subgroup.closure A.carrier) ∧
      ∃ p : ℕ, p.Prime ∧
        (∀ a ∈ A.carrier, Group.IsPrimePowerElement p a) ∧
        (∀ b ∈ B.carrier, Group.IsPrimePowerElement p b) ∧
        Group.IsPNilpotent p (Subgroup.closure A.carrier) := by
  suffices hmain : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H], Nat.card H = n →
      ∀ (D₁ D₂ : ConjClasses H), D₁.carrier * D₂.carrier = D₁.carrier ∪ D₂.carrier →
        Subgroup.closure D₁.carrier = Subgroup.closure D₂.carrier ∧
          Group.IsSolvable (Subgroup.closure D₁.carrier) ∧
          ∃ p : ℕ, p.Prime ∧
            (∀ a ∈ D₁.carrier, Group.IsPrimePowerElement p a) ∧
            (∀ b ∈ D₂.carrier, Group.IsPrimePowerElement p b) ∧
            Group.IsPNilpotent p (Subgroup.closure D₁.carrier) from
    hmain (Nat.card G) rfl A B h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ hn D₁ D₂ hD
    have hclosure_eq : Subgroup.closure D₁.carrier = Subgroup.closure D₂.carrier :=
      closure_eq_closure_of_mul_eq_union D₁ D₂ hD
    have htriv : D₁ = 1 ∧ D₂ = 1 →
        Subgroup.closure D₁.carrier = Subgroup.closure D₂.carrier ∧
          Group.IsSolvable (Subgroup.closure D₁.carrier) ∧
          ∃ p : ℕ, p.Prime ∧
            (∀ a ∈ D₁.carrier, Group.IsPrimePowerElement p a) ∧
            (∀ b ∈ D₂.carrier, Group.IsPrimePowerElement p b) ∧
            Group.IsPNilpotent p (Subgroup.closure D₁.carrier) := by
      rintro ⟨rfl, rfl⟩
      have hbot : Subgroup.closure (1 : ConjClasses H).carrier = ⊥ := by
        rw [carrier_one]; exact Subgroup.closure_singleton_one
      refine ⟨rfl, ?_, 2, Nat.prime_two, ?_, ?_, ?_⟩
      · rw [hbot]; infer_instance
      · intro a ha; rw [carrier_one] at ha
        have ha1 : a = 1 := ha; rw [ha1]; exact Group.isPrimePowerElement_one Nat.prime_two
      · intro b hb; rw [carrier_one] at hb
        have hb1 : b = 1 := hb; rw [hb1]; exact Group.isPrimePowerElement_one Nat.prime_two
      · rw [hbot]
        exact isPNilpotent_of_isPGroup (fun x ↦ ⟨0, Subsingleton.elim _ _⟩)
    by_cases h1 : D₁ = 1
    · subst h1; exact htriv ⟨rfl, eq_one_of_one_mul_eq_union hD⟩
    by_cases h2 : D₂ = 1
    · subst h2
      have hsymm : (1 : ConjClasses H).carrier * D₁.carrier =
          (1 : ConjClasses H).carrier ∪ D₁.carrier := by
        rw [carrier_mul_comm, Set.union_comm, hD]
      exact htriv ⟨eq_one_of_one_mul_eq_union hsymm, rfl⟩
    by_cases hne : D₁ = D₂
    · subst hne; rw [Set.union_self] at hD; exact absurd (eq_one_of_self_mul_eq_self hD) h1
    classical
    let _ : Fintype H := Fintype.ofFinite H
    obtain ⟨hinv1, hinv2⟩ := real_of_mul_eq_union hD h1 h2 hne
    have hAinv_set : (D₁.carrier)⁻¹ = D₁.carrier := by rw [← carrier_inv, hinv1]
    by_cases hM : ∃ C₀ : ConjClasses H,
        C₀ ∉ ({1, D₁, D₂} : Finset (ConjClasses H)) ∧ 0 < TauCeti.structureConstant D₁ D₁ C₀
    · obtain ⟨K, hK_norm, hK_ne_bot, hK_le, hD₁_K, hD₂_K, hD₁_sq⟩ :=
        step5_absorbs hD h1 h2 hne hinv1 hinv2 hM
      let q := QuotientGroup.mk' K
      let Abar : ConjClasses (H ⧸ K) := D₁.map q
      let Bbar : ConjClasses (H ⧸ K) := D₂.map q
      have hAbar_car : Abar.carrier = q '' D₁.carrier :=
        carrier_map_surjective (QuotientGroup.mk'_surjective K) D₁
      have hBbar_car : Bbar.carrier = q '' D₂.carrier :=
        carrier_map_surjective (QuotientGroup.mk'_surjective K) D₂
      have hABbar : Abar.carrier * Bbar.carrier = Abar.carrier ∪ Bbar.carrier := by
        rw [hAbar_car, hBbar_car, ← Set.image_mul, hD, Set.image_union]
      have hcard_lt : Nat.card (H ⧸ K) < n := by
        rw [← hn, ← K.index_mul_card, K.index_eq_card]
        exact lt_mul_of_one_lt_right Nat.card_pos (K.one_lt_card_iff_ne_bot.mpr hK_ne_bot)
      obtain ⟨-, -, p, hp, hAbar_p, hBbar_p, -⟩ :=
        ih (Nat.card (H ⧸ K)) hcard_lt rfl Abar Bbar hABbar
      have hD₁_p := lift_isPrimePowerElement_of_absorbs hD₁_K hAbar_p
      have hD₂_p := lift_isPrimePowerElement_of_absorbs hD₂_K hBbar_p
      have hAbar_inv : (Abar.carrier)⁻¹ = Abar.carrier := by
        rw [hAbar_car, ← Set.image_inv, hAinv_set]
      have hAbar_sq : Abar.carrier * Abar.carrier ⊆
          (1 : Set (H ⧸ K)) ∪ Abar.carrier ∪ Bbar.carrier := by
        rw [hAbar_car, hBbar_car, ← Set.image_mul]
        rintro _ ⟨z, hz, rfl⟩
        rcases hD₁_sq hz with ((hz1 | hzD₁) | hzD₂) | hzK
        · have hz_eq : z = 1 := hz1; rw [hz_eq, map_one]; exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Set.mem_image_of_mem q hzD₁))
        · exact Or.inr (Set.mem_image_of_mem q hzD₂)
        · exact Or.inl (Or.inl ((QuotientGroup.eq_one_iff z).mpr hzK))
      have hNbar_sub : (Subgroup.closure Abar.carrier : Set (H ⧸ K)) ⊆
          (1 : Set (H ⧸ K)) ∪ Abar.carrier ∪ Bbar.carrier :=
        closure_subset_one_union_of_sq_subset hABbar hAbar_inv hAbar_sq
      have hNbar_p : IsPGroup p (Subgroup.closure Abar.carrier) := by
        intro x
        have hx_p : Group.IsPrimePowerElement p (x : H ⧸ K) := by
          rcases hNbar_sub x.2 with (hx1 | hxA) | hxB
          · have h1eq : (x : H ⧸ K) = 1 := hx1; rw [h1eq]
            exact Group.isPrimePowerElement_one hp
          · exact hAbar_p x.1 hxA
          · exact hBbar_p x.1 hxB
        obtain ⟨k, hk⟩ := (Group.isPrimePowerElement_subtype_iff.mp hx_p).2
        exact ⟨k, by rw [← hk, pow_orderOf_eq_one]⟩
      let N := Subgroup.closure D₁.carrier
      let K' : Subgroup N := K.subgroupOf N
      have hK'_norm : K'.Normal := Subgroup.normal_subgroupOf
      let f : N →* H ⧸ K := q.comp N.subtype
      have hf_ker : f.ker = K' := by ext x; exact QuotientGroup.eq_one_iff (x : H)
      have hf_range : f.range = Subgroup.closure Abar.carrier := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.map_closure, hAbar_car]
      let eQ : (N ⧸ K') ≃* Subgroup.closure Abar.carrier :=
        ((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
          (QuotientGroup.quotientKerEquivRange f)).trans (MulEquiv.subgroupCongr hf_range)
      have hNK'_p : IsPGroup p (N ⧸ K') := hNbar_p.of_equiv eQ.symm
      obtain ⟨d₁, hd₁⟩ := carrier_nonempty D₁
      have hd₁_conj : ∀ k ∈ K, IsConj d₁ (d₁ * k) := fun k hk ↦
        ConjClasses.mk_eq_mk_iff_isConj.mp ((ConjClasses.mem_carrier_iff_mk_eq.mp hd₁).trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp (hD₁_K k hk d₁ hd₁)).symm)
      let eK : K' ≃* K := Subgroup.subgroupOfEquivOfLe hK_le
      have hK'_solv : Group.IsSolvable K' := eK.isSolvable_congr.mpr (hSolv K d₁ hd₁_conj)
      have hK'_pnilp : Group.IsPNilpotent p K' :=
        eK.isPNilpotent_congr.mpr (hPNilp K d₁ p (hD₁_p d₁ hd₁) hd₁_conj)
      have : Fact p.Prime := ⟨hp⟩
      have hNK'_nilp : Group.IsNilpotent (N ⧸ K') := hNK'_p.isNilpotent
      exact ⟨hclosure_eq, (Group.isSolvable_iff_subgroup_quotient K').mpr ⟨hK'_solv, inferInstance⟩,
        p, hp, hD₁_p, hD₂_p, isPNilpotent_of_normal_of_quotient_isPGroup hp hK'_pnilp hNK'_p⟩
    · push Not at hM
      have hD₁_sq : D₁.carrier * D₁.carrier ⊆ (1 : Set H) ∪ D₁.carrier ∪ D₂.carrier := by
        intro z hz
        have hsc_pos : 0 < TauCeti.structureConstant D₁ D₁ (ConjClasses.mk z) :=
          mem_carrier_mul_iff_structureConstant_pos.mp hz
        by_cases hzS₀ : ConjClasses.mk z ∈ ({1, D₁, D₂} : Finset (ConjClasses H))
        · rcases Finset.mem_insert.mp hzS₀ with hz1 | hz'
          · exact Or.inl (Or.inl (by
              rw [← carrier_one]; exact ConjClasses.mem_carrier_iff_mk_eq.mpr hz1))
          · rcases Finset.mem_insert.mp hz' with hzD₁ | hzD₂
            · exact Or.inl (Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr hzD₁))
            · exact Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr
                (Finset.mem_singleton.mp hzD₂))
        · exact absurd hsc_pos (not_lt.mpr (hM (ConjClasses.mk z) hzS₀))
      have hN_sub : (Subgroup.closure D₁.carrier : Set H) ⊆
          (1 : Set H) ∪ D₁.carrier ∪ D₂.carrier :=
        closure_subset_one_union_of_sq_subset hD hAinv_set hD₁_sq
      obtain ⟨hN_solv, p, hp, hNP⟩ := step3_elementary_abelian h1 h2 hclosure_eq hN_sub
      refine ⟨hclosure_eq, hN_solv, p, hp, ?_, ?_, isPNilpotent_of_isPGroup hNP⟩
      · exact fun a ha ↦ isPrimePowerElement_of_isPGroup_mem hp hNP (Subgroup.subset_closure ha)
      · exact fun b hb ↦ isPrimePowerElement_of_isPGroup_mem hp hNP
          (hclosure_eq.symm ▸ Subgroup.subset_closure hb)

/-- If $A$ and $B$ are conjugacy classes of a finite group $G$ satisfying $A B = A \cup B$, then
$\langle A \rangle = \langle B \rangle$ is solvable, and there exists a prime $p$ such that all
elements of $A$ and $B$ are $p$-elements and $\langle A \rangle$ is $p$-nilpotent. -/
theorem theorem_A {G : Type u} [Group G] [Finite G] (A B : ConjClasses G)
    (h : A.carrier * B.carrier = A.carrier ∪ B.carrier) :
    Subgroup.closure A.carrier = Subgroup.closure B.carrier ∧
      Group.IsSolvable (Subgroup.closure A.carrier) ∧
      ∃ p : ℕ, p.Prime ∧
        (∀ a ∈ A.carrier, Group.IsPrimePowerElement p a) ∧
        (∀ b ∈ B.carrier, Group.IsPrimePowerElement p b) ∧
        Group.IsPNilpotent p (Subgroup.closure A.carrier) :=
  theorem_A_given_coset_conj
    (fun {H} [Group H] [Finite H] N [N.Normal] x hconj ↦
      theorem_2_1_a N x ((N.forall_mem_smul_isConj_iff_forall_mem_isConj_mul x).mpr hconj))
    (fun {H} [Group H] [Finite H] N [N.Normal] x _ hx hconj ↦
      theorem_2_1_b N x hx ((N.forall_mem_smul_isConj_iff_forall_mem_isConj_mul x).mpr hconj))
    A B h

end GroupTheoryHelpers

/-! ### 7. Concrete non-vacuity witness on `DihedralGroup 5` -/

/-- First size-$2$ rotation conjugacy class $\{r_1, r_4\}$ in `DihedralGroup 5`. -/
def dihedralFiveClassA : ConjClasses (DihedralGroup 5) :=
  ConjClasses.mk (DihedralGroup.r 1)

/-- Second size-$2$ rotation conjugacy class $\{r_2, r_3\}$ in `DihedralGroup 5`. -/
def dihedralFiveClassB : ConjClasses (DihedralGroup 5) :=
  ConjClasses.mk (DihedralGroup.r 2)

/-- Explicit unfolding of `dihedralFiveClassA`. -/
theorem dihedralFiveClassA_def :
    dihedralFiveClassA = ConjClasses.mk (DihedralGroup.r 1) := by rfl

/-- Explicit unfolding of `dihedralFiveClassB`. -/
theorem dihedralFiveClassB_def :
    dihedralFiveClassB = ConjClasses.mk (DihedralGroup.r 2) := by rfl

private lemma isConj_r_iff_dihedralFive (i : ZMod 5) (y : DihedralGroup 5) :
    IsConj (DihedralGroup.r i) y ↔ y = DihedralGroup.r i ∨ y = DihedralGroup.r (-i) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with k | k
    · left; simp only [DihedralGroup.r_mul_r, DihedralGroup.inv_r, DihedralGroup.r.injEq]; ring
    · right
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
        DihedralGroup.r.injEq]
      ring
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨DihedralGroup.sr 0, by simp⟩

private lemma carrier_dihedralFiveClassA :
    dihedralFiveClassA.carrier = {DihedralGroup.r 1, DihedralGroup.r 4} := by
  ext y
  rw [dihedralFiveClassA_def, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_r_iff_dihedralFive]
  have hneg : -(1 : ZMod 5) = 4 := by decide
  rw [hneg]; rfl

private lemma carrier_dihedralFiveClassB :
    dihedralFiveClassB.carrier = {DihedralGroup.r 2, DihedralGroup.r 3} := by
  ext y
  rw [dihedralFiveClassB_def, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_r_iff_dihedralFive]
  have hneg : -(2 : ZMod 5) = 3 := by decide
  rw [hneg]; rfl

/-- The dihedral group `DihedralGroup 5` has order $10$. -/
theorem dihedralFive_card : Nat.card (DihedralGroup 5) = 10 := by
  rw [DihedralGroup.nat_card]

/-- The dihedral group `DihedralGroup 5` is non-abelian. -/
theorem dihedralFive_not_isMulCommutative : ¬ IsMulCommutative (DihedralGroup 5) := by
  intro h
  have hcomm : DihedralGroup.r (1 : ZMod 5) * DihedralGroup.sr 0 =
      DihedralGroup.sr 0 * DihedralGroup.r 1 := mul_comm' _ _
  revert hcomm; decide

/-- The conjugacy class `dihedralFiveClassA` in `DihedralGroup 5` has cardinality $2$. -/
theorem dihedralFiveClassA_card : Nat.card dihedralFiveClassA.carrier = 2 := by
  rw [Nat.card_coe_set_eq, carrier_dihedralFiveClassA]; exact Set.ncard_pair (by decide)

/-- The conjugacy class `dihedralFiveClassB` in `DihedralGroup 5` has cardinality $2$. -/
theorem dihedralFiveClassB_card : Nat.card dihedralFiveClassB.carrier = 2 := by
  rw [Nat.card_coe_set_eq, carrier_dihedralFiveClassB]; exact Set.ncard_pair (by decide)

/-- The two size-$2$ rotation classes in `DihedralGroup 5` are nontrivial and distinct, and their
setwise product equals their union: $A B = A \cup B$. -/
theorem dihedralFive_mul_eq_union :
    dihedralFiveClassA ≠ dihedralFiveClassB ∧
      dihedralFiveClassA ≠ 1 ∧
      dihedralFiveClassB ≠ 1 ∧
      dihedralFiveClassA.carrier * dihedralFiveClassB.carrier =
        dihedralFiveClassA.carrier ∪ dihedralFiveClassB.carrier := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hmem : DihedralGroup.r 1 ∈ dihedralFiveClassB.carrier := by
      rw [← heq, dihedralFiveClassA_def]; exact ConjClasses.mem_carrier_mk
    rw [carrier_dihedralFiveClassB] at hmem; revert hmem; decide
  · intro heq
    have hmem : (1 : DihedralGroup 5) ∈ dihedralFiveClassA.carrier := one_mem_carrier_iff.mpr heq
    rw [carrier_dihedralFiveClassA] at hmem; revert hmem; decide
  · intro heq
    have hmem : (1 : DihedralGroup 5) ∈ dihedralFiveClassB.carrier := one_mem_carrier_iff.mpr heq
    rw [carrier_dihedralFiveClassB] at hmem; revert hmem; decide
  · rw [carrier_dihedralFiveClassA, carrier_dihedralFiveClassB]
    ext y; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · right; right; decide
      · left; right; decide
      · left; left; decide
      · right; left; decide
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨DihedralGroup.r 4, Or.inr rfl, DihedralGroup.r 2, Or.inl rfl, by decide⟩
      · exact ⟨DihedralGroup.r 1, Or.inl rfl, DihedralGroup.r 3, Or.inr rfl, by decide⟩
      · exact ⟨DihedralGroup.r 4, Or.inr rfl, DihedralGroup.r 3, Or.inr rfl, by decide⟩
      · exact ⟨DihedralGroup.r 1, Or.inl rfl, DihedralGroup.r 2, Or.inl rfl, by decide⟩

/-- Explicit verification of the solvability, $5$-element, and $5$-nilpotency conclusions on the
non-abelian order-$10$ group `DihedralGroup 5`. -/
theorem dihedralFive_witness :
    Subgroup.closure dihedralFiveClassA.carrier =
      Subgroup.closure dihedralFiveClassB.carrier ∧
      Group.IsSolvable (Subgroup.closure dihedralFiveClassA.carrier) ∧
      Nat.Prime 5 ∧
      (∀ a ∈ dihedralFiveClassA.carrier, Group.IsPrimePowerElement 5 a) ∧
      (∀ b ∈ dihedralFiveClassB.carrier, Group.IsPrimePowerElement 5 b) ∧
      Group.IsPNilpotent 5 (Subgroup.closure dihedralFiveClassA.carrier) := by
  have hmul := dihedralFive_mul_eq_union.2.2.2
  have hcl_eq := closure_eq_closure_of_mul_eq_union dihedralFiveClassA dihedralFiveClassB hmul
  have hp5 : Nat.Prime 5 := by decide
  have hord_r : ∀ i : ZMod 5, i ≠ 0 → orderOf (DihedralGroup.r i) = 5 := by
    intro i hi
    refine @orderOf_eq_prime _ _ _ 5 ⟨hp5⟩ ?_ ?_
    · rw [DihedralGroup.r_pow]
      have h5 : (5 : ZMod 5) = 0 := by decide
      simp [h5]
    · intro h1; rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at h1; exact hi h1
  have hA_p : ∀ a ∈ dihedralFiveClassA.carrier, Group.IsPrimePowerElement 5 a := by
    rw [carrier_dihedralFiveClassA]
    rintro a (rfl | rfl)
    · exact ⟨hp5, 1, by rw [pow_one, hord_r 1 (by decide)]⟩
    · exact ⟨hp5, 1, by rw [pow_one, hord_r 4 (by decide)]⟩
  have hB_p : ∀ b ∈ dihedralFiveClassB.carrier, Group.IsPrimePowerElement 5 b := by
    rw [carrier_dihedralFiveClassB]
    rintro b (rfl | rfl)
    · exact ⟨hp5, 1, by rw [pow_one, hord_r 2 (by decide)]⟩
    · exact ⟨hp5, 1, by rw [pow_one, hord_r 3 (by decide)]⟩
  have hAinv : (dihedralFiveClassA.carrier)⁻¹ = dihedralFiveClassA.carrier := by
    rw [carrier_dihedralFiveClassA]
    ext y
    simp only [Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases y with k | k <;> fin_cases k <;> decide
  have hA2 : dihedralFiveClassA.carrier * dihedralFiveClassA.carrier ⊆
      (1 : Set (DihedralGroup 5)) ∪ dihedralFiveClassA.carrier ∪ dihedralFiveClassB.carrier := by
    rw [carrier_dihedralFiveClassA, carrier_dihedralFiveClassB]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · right; left; decide
    · left; left; exact Set.mem_singleton_iff.mpr (by decide)
    · left; left; exact Set.mem_singleton_iff.mpr (by decide)
    · right; right; decide
  have hsub := closure_subset_one_union_of_sq_subset hmul hAinv hA2
  have hP5 : IsPGroup 5 (Subgroup.closure dihedralFiveClassA.carrier) := by
    intro x
    have hxp : Group.IsPrimePowerElement 5 (x : DihedralGroup 5) := by
      rcases hsub x.2 with (hx1 | hxA) | hxB
      · have h1 : (x : DihedralGroup 5) = 1 := hx1; rw [h1]
        exact Group.isPrimePowerElement_one hp5
      · exact hA_p x.1 hxA
      · exact hB_p x.1 hxB
    obtain ⟨k, hk⟩ := (Group.isPrimePowerElement_subtype_iff.mp hxp).2
    exact ⟨k, by rw [← hk, pow_orderOf_eq_one]⟩
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hnilp : Group.IsNilpotent (Subgroup.closure dihedralFiveClassA.carrier) := hP5.isNilpotent
  exact ⟨hcl_eq, inferInstance, hp5, hA_p, hB_p, isPNilpotent_of_isPGroup hP5⟩

end Papers.arxiv_2410_02393
