module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehran Motiee, "A proof for a part of
   noncrossed product theorem", arXiv:2408.12711, https://arxiv.org/abs/2408.12711. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Henselian.Valuation
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.Algebra.CrossedProduct.BrauerClass

import PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex
import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.Algebra.Algebra.Subalgebra.MaximalCommutative
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.Centralizer.Simple
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CrossedProduct.Splitting.Class
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Valued Division Algebras, Crossed Products, and Root Uniqueness in Principal Units

This module formalizes the algebraic and valuation-theoretic preliminaries from Mehran Motiee,
*A proof for a part of noncrossed product theorem* (`arXiv:2408.12711`), proved in Lean with
standard axioms:

1. **Maximal subfields, Skolem--Noether for commutative subfields, and crossed products**:
   field structures `commSubalgebraField` and `subalgebraField` on commutative subalgebras of
   division algebras; `IsMaximalSubfield` and its characterizations via finite-dimensional
   maximality, self-centralizing subalgebras, and `Module.finrank` attaining `TauCeti.Algebra.deg`;
   Skolem--Noether inner conjugation `exists_unit_conj_of_algEquiv_subalgebra` for automorphisms of
   commutative subalgebras of central division algebras; and `IsGCrossedProduct` /
   `IsCrossedProduct` together with isomorphism invariance, order comparison, and equivalence with
   `TauCeti.CrossedProduct`.
2. **Valued division algebras**:
   additive valuations `v : AddValuation D (WithTop Γ)` on division rings, unit valuation
   homomorphisms `unitAddVal` and `unitVal`, the value group `valueGroup`, the local valuation
   subring `valuationSubringDiv` with maximal two-sided ideal `maximalTwoSidedIdeal` and residue
   division ring `ResidueDivisionRing`, the central restriction `restrictAddVal` and canonical
   residue-field embedding `residueFieldToCenter` into the center of the residue division ring, and
   the normal principal unit subgroup `oneAddMaximalSubgroup` (`1 + 𝔪_D`).
3. **Henselian valued fields and `n`-divisibility of `1 + 𝔪_F`**:
   `IsHenselianValuedField` defined by unique valuation extension to algebraic field extensions,
   equivalence with `HenselianLocalRing`, inheritance along algebraic extensions, simple-root
   Hensel lifting over the residue field, and surjectivity of `x ↦ x ^ n` on principal units when
   the residue characteristic does not divide `n`.
4. **Unique `n`-th roots in `1 + 𝔪_D`**:
   existence and uniqueness of `n`-th roots in the noncommutative principal unit group
   `oneAddMaximalSubgroup v` over a Henselian center when the residue characteristic does not
   divide `n`, specialized to the index `n = TauCeti.Algebra.index F D` of a central division
   algebra.

## Main declarations

* `Papers.arxiv_2408_12711.commSubalgebraField`, `Papers.arxiv_2408_12711.subalgebraField`:
  field structures on commutative subalgebras of division algebras preserving the underlying ring
  and `F`-algebra structures definitionally.
* `Papers.arxiv_2408_12711.IsMaximalSubfield`,
  `Papers.arxiv_2408_12711.isMaximalSubfield_iff_of_finiteDimensional`,
  `Papers.arxiv_2408_12711.isMaximalSubfield_iff_centralizer_eq`,
  `Papers.arxiv_2408_12711.isMaximalSubfield_iff_finrank_eq_deg`: maximal subfields and their
  centralizer and degree characterizations.
* `Papers.arxiv_2408_12711.exists_unit_conj_of_algEquiv_subalgebra`: Skolem--Noether conjugation
  for `F`-algebra automorphisms of commutative subalgebras of central division algebras.
* `Papers.arxiv_2408_12711.IsGCrossedProduct`, `Papers.arxiv_2408_12711.IsCrossedProduct`,
  `Papers.arxiv_2408_12711.isCrossedProduct_iff_exists_isGCrossedProduct`,
  `Papers.arxiv_2408_12711.card_eq_deg_of_isGCrossedProduct`,
  `Papers.arxiv_2408_12711.isCrossedProduct_iff_exists_tauCeti_crossedProduct`: crossed products
  and `G`-crossed products, invariance under algebra and ring-center equivalences, and equivalence
  with `TauCeti.CrossedProduct`.
* `Papers.arxiv_2408_12711.unitAddVal`, `Papers.arxiv_2408_12711.unitVal`,
  `Papers.arxiv_2408_12711.valueGroup`, `Papers.arxiv_2408_12711.valuationSubringDiv`,
  `Papers.arxiv_2408_12711.maximalTwoSidedIdeal`, `Papers.arxiv_2408_12711.ResidueDivisionRing`,
  `Papers.arxiv_2408_12711.residueQuotHom`, `Papers.arxiv_2408_12711.restrictAddVal`,
  `Papers.arxiv_2408_12711.centerValuationSubring`,
  `Papers.arxiv_2408_12711.residueFieldToCenter`,
  `Papers.arxiv_2408_12711.oneAddMaximalSubgroup`: valuation structures on division algebras.
* `Papers.arxiv_2408_12711.IsHenselianValuedField`,
  `Papers.arxiv_2408_12711.isHenselianValuedField_iff_henselianLocalRing`,
  `Papers.arxiv_2408_12711.IsHenselianValuedField.comap_algebraic`,
  `Papers.arxiv_2408_12711.IsHenselianValuedField.existsUnique_isRoot_and_residue_eq`,
  `Papers.arxiv_2408_12711.oneAddMaximalSubgroup_pow_surjective`: Henselian valued fields, Hensel
  simple-root lifting, and `n`-divisibility of `1 + 𝔪_F`.
* `Papers.arxiv_2408_12711.existsUnique_pow_eq_mem_oneAddMaximalSubgroup`,
  `Papers.arxiv_2408_12711.lemma2_unique_nth_root`: unique `n`-th roots in `1 + 𝔪_D`.

## Source correspondence

* `main.tex`:
  - Lines 68--70 (crossed products and `G`-crossed products):
    `IsMaximalSubfield`, `IsCrossedProduct`, `IsGCrossedProduct`,
    `isCrossedProduct_iff_exists_tauCeti_crossedProduct`.
  - Lines 105 and 241--242 (Skolem--Noether theorem and centralizer of a maximal subfield):
    `isMaximalSubfield_iff_centralizer_eq`, `exists_unit_conj_of_algEquiv_subalgebra`.
  - Lines 110--126 (valuations on division algebras, value group, valuation ring, maximal ideal,
    residue division ring, central residue embedding, principal units):
    `unitAddVal`, `unitVal`, `valueGroup`, `valuationSubringDiv`, `maximalTwoSidedIdeal`,
    `ResidueDivisionRing`, `residueQuotHom`, `restrictAddVal`, `centerValuationSubring`,
    `residueFieldToCenter`, `oneAddMaximalSubgroup`.
  - Lines 127--142 (Henselian valued fields, simple-root Hensel lifting, `(1 + 𝔪_F)^n = 1 + 𝔪_F`):
    `IsHenselianValuedField`, `isHenselianValuedField_iff_henselianLocalRing`,
    `IsHenselianValuedField.comap_algebraic`,
    `IsHenselianValuedField.existsUnique_isRoot_and_residue_eq`,
    `oneAddMaximalSubgroup_pow_surjective`.
  - Lines 145--175: `existsUnique_pow_eq_mem_oneAddMaximalSubgroup`,
    `lemma2_unique_nth_root`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12711

open Module Polynomial IsLocalRing
open scoped TensorProduct IsMulCommutative

universe u v w

/-! ### 1. Maximal subfields, Skolem--Noether for subfields, and `G`-crossed products -/

section MaximalSubfieldsAndCrossedProducts

/-- A commutative `F`-subalgebra `K` of a division algebra `D` in which every nonzero element is a
unit satisfies `IsField K`. -/
theorem isField_commSubalgebra {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    {K : Subalgebra F D} (hcomm : IsMulCommutative K) (hunit : ∀ x : K, x ≠ 0 → IsUnit x) :
    IsField K := by
  let _ : IsMulCommutative K := hcomm
  exact ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ isUnit_iff_exists_inv.mp (hunit x hx)⟩

/-- A commutative `F`-subalgebra `K` of a division algebra `D` in which every nonzero element is a
unit inherits a `Field` structure whose underlying `Ring` and `Algebra F K` coincide definitionally
with those of `K : Subalgebra F D`. -/
@[instance_reducible]
noncomputable def commSubalgebraField {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    {K : Subalgebra F D} (hcomm : IsMulCommutative K) (hunit : ∀ x : K, x ≠ 0 → IsUnit x) :
    Field K where
  __ := K.toRing
  __ := (isField_commSubalgebra hcomm hunit).toSemifield
  qsmul := _
  qsmul_def _ _ := rfl

/-- Every commutative `F`-subalgebra `K` of a finite-dimensional division `F`-algebra `D` is a
field, with underlying `Ring` and `Algebra F K` agreeing definitionally with `Subalgebra`'s. -/
@[instance_reducible]
noncomputable def subalgebraField (F : Type*) [Field F] {D : Type*} [DivisionRing D]
    [Algebra F D] [FiniteDimensional F D] (K : Subalgebra F D) [hcomm : IsMulCommutative K] :
    Field K :=
  have _ : FiniteDimensional F K :=
    FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
  commSubalgebraField hcomm fun _ hx ↦ FiniteDimensional.isUnit F hx

/-- A subalgebra `K` of a division `F`-algebra `D` is a maximal subfield over `F` if `K` is
commutative, every nonzero element of `K` is invertible in `K`, and no strictly larger commutative
`F`-subalgebra of `D` contains `K`. -/
def IsMaximalSubfield (F : Type*) [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
    (K : Subalgebra F D) : Prop :=
  IsMulCommutative K ∧ (∀ x : K, x ≠ 0 → IsUnit x) ∧
    ∀ L : Subalgebra F D, IsMulCommutative L → K ≤ L → L = K

/-- Definitional unfolding of `IsMaximalSubfield`. -/
theorem isMaximalSubfield_def (F : Type*) [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
    (K : Subalgebra F D) :
    IsMaximalSubfield F K =
      (IsMulCommutative K ∧ (∀ x : K, x ≠ 0 → IsUnit x) ∧
        ∀ L : Subalgebra F D, IsMulCommutative L → K ≤ L → L = K) :=
  rfl

/-- Characterization of `IsMaximalSubfield` by commutativity, invertibility of nonzero elements,
and maximality among commutative `F`-subalgebras. -/
@[simp, grind =]
theorem isMaximalSubfield_iff {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    {K : Subalgebra F D} :
    IsMaximalSubfield F K ↔
      IsMulCommutative K ∧ (∀ x : K, x ≠ 0 → IsUnit x) ∧
        ∀ L : Subalgebra F D, IsMulCommutative L → K ≤ L → L = K :=
  Iff.rfl

/-- Over a finite-dimensional division `F`-algebra `D`, invertibility in `K` is automatic, so
`IsMaximalSubfield F K` reduces to commutativity and maximality among commutative subalgebras. -/
theorem isMaximalSubfield_iff_of_finiteDimensional {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [FiniteDimensional F D] {K : Subalgebra F D} :
    IsMaximalSubfield F K ↔
      IsMulCommutative K ∧ ∀ L : Subalgebra F D, IsMulCommutative L → K ≤ L → L = K := by
  refine ⟨fun ⟨hcomm, _, hmax⟩ ↦ ⟨hcomm, hmax⟩, fun ⟨hcomm, hmax⟩ ↦ ⟨hcomm, ?_, hmax⟩⟩
  have _ : FiniteDimensional F K :=
    FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
  exact fun _ hx ↦ FiniteDimensional.isUnit F hx

/-- In a finite-dimensional division `F`-algebra `D`, a subalgebra `K` is a maximal subfield if and
only if it equals its own centralizer `C_D(K)`. -/
theorem isMaximalSubfield_iff_centralizer_eq {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [FiniteDimensional F D] {K : Subalgebra F D} :
    IsMaximalSubfield F K ↔ Subalgebra.centralizer F (K : Set D) = K := by
  rw [isMaximalSubfield_iff_of_finiteDimensional]
  constructor
  · rintro ⟨hcomm, hmax⟩
    let _ := hcomm
    refine le_antisymm (fun x hx ↦ ?_)
      (fun y hy ↦ (Subalgebra.mem_centralizer_iff F).mpr fun z hz ↦ setLike_mul_comm hz hy)
    have hpair := K.pairwise_commute_insert_of_mem_centralizer hx
    let L := Algebra.adjoin F (insert x (K : Set D))
    have hLcomm : IsMulCommutative L := Algebra.isMulCommutative_adjoin F hpair
    have hKL : K ≤ L := fun y hy ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem x hy)
    have hxL : x ∈ L := Algebra.subset_adjoin (Set.mem_insert x (K : Set D))
    rwa [hmax L hLcomm hKL] at hxL
  · intro hcent
    have hcomm : IsMulCommutative K :=
      ⟨⟨fun a b ↦ Subtype.ext <| by
        have ha : (a : D) ∈ Subalgebra.centralizer F (K : Set D) := hcent.symm ▸ a.2
        exact ((Subalgebra.mem_centralizer_iff F).mp ha b b.2).symm⟩⟩
    refine ⟨hcomm, fun L hLcomm hKL ↦ le_antisymm ?_ hKL⟩
    let _ := hLcomm
    intro x hxL
    rw [← hcent, Subalgebra.mem_centralizer_iff]
    intro y hyK
    exact setLike_mul_comm (hKL hyK) hxL

/-- In a finite-dimensional central division `F`-algebra `D`, a subalgebra `K` is a maximal
subfield if and only if `K` is commutative and `[K : F] = deg F D`. -/
theorem isMaximalSubfield_iff_finrank_eq_deg {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D] {K : Subalgebra F D} :
    IsMaximalSubfield F K ↔ IsMulCommutative K ∧ finrank F K = TauCeti.Algebra.deg F D := by
  constructor
  · intro hmax
    have hcomm : IsMulCommutative K := hmax.1
    have hunit : ∀ x : K, x ≠ 0 → IsUnit x := hmax.2.1
    let _ := hcomm
    have hKfield : IsField K := isField_commSubalgebra hcomm hunit
    have hcent : Subalgebra.centralizer F (K : Set D) = K :=
      isMaximalSubfield_iff_centralizer_eq.mp hmax
    have hdim := TauCeti.finrank_mul_finrank_centralizer_of_isField K hKfield
    rw [hcent] at hdim
    have hsq : finrank F K ^ 2 = TauCeti.Algebra.deg F D ^ 2 := by
      rw [sq, hdim, TauCeti.Algebra.deg_sq]
    exact ⟨hcomm, Nat.pow_left_injective two_ne_zero hsq⟩
  · rintro ⟨hcomm, hdeg⟩
    let _ := hcomm
    rw [isMaximalSubfield_iff_of_finiteDimensional]
    refine ⟨hcomm, fun L hLcomm hKL ↦ ?_⟩
    let _ := hLcomm
    let _ : Field L := subalgebraField F L
    have hLle : finrank F L ≤ finrank F K := by
      rw [hdeg]
      exact TauCeti.Algebra.finrank_le_deg (L := L) L.val
    exact (Subalgebra.eq_of_le_of_finrank_le hKL hLle).symm

/-- **Skolem--Noether conjugation for commutative subalgebras**: every `F`-algebra automorphism `σ`
of a commutative `F`-subalgebra `K` of a finite-dimensional central division `F`-algebra `D` is
induced by conjugation by a unit `u : Dˣ`. -/
theorem exists_unit_conj_of_algEquiv_subalgebra {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (K : Subalgebra F D) [hcomm : IsMulCommutative K]
    (σ : K ≃ₐ[F] K) :
    ∃ u : Dˣ, ∀ x : K, (σ x : D) = (u : D) * (x : D) * (↑u⁻¹ : D) := by
  let _ : Field K := subalgebraField F K
  have _ : FiniteDimensional F K :=
    FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
  have _ : IsSimpleRing K := inferInstance
  have _ : IsSimpleRing (K ⊗[F] Dᵐᵒᵖ) := IsSimpleRing.tensorProduct_of_isCentral_right F K Dᵐᵒᵖ
  have _ : FiniteDimensional F Dᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv F)
  let f : K →ₐ[F] D := K.val
  let g : K →ₐ[F] D := K.val.comp σ.toAlgHom
  have hrank : finrank F (TauCeti.Bimodule f) = finrank F (TauCeti.Bimodule g) :=
    ((TauCeti.Bimodule.of f).symm.trans (TauCeti.Bimodule.of g)).finrank_eq
  obtain ⟨φ⟩ :=
    IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := K ⊗[F] Dᵐᵒᵖ) F hrank
  let ψ : TauCeti.Bimodule f →ₗ[K ⊗[F] Dᵐᵒᵖ] TauCeti.Bimodule g := φ.toLinearMap
  have hψsurj : Function.Surjective ψ := φ.surjective
  obtain ⟨v, huv⟩ := TauCeti.Bimodule.exists_symm_apply_one_mul_eq_one ψ (hψsurj _)
  have _ : IsArtinianRing D := IsArtinianRing.of_finite F D
  let u : D := (TauCeti.Bimodule.of g).symm (ψ (TauCeti.Bimodule.of f 1))
  have hUval : ((Units.mkOfMulEqOne u v huv : Dˣ) : D) = u := Units.val_mkOfMulEqOne huv
  have hUinv : (↑(Units.mkOfMulEqOne u v huv)⁻¹ : D) = v :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hUval]; exact huv)
  have hb : ∀ b : K, u * f b = g b * u :=
    TauCeti.Bimodule.symm_apply_one_mul_eq_mul_symm_apply_one ψ
  refine ⟨Units.mkOfMulEqOne u v huv, fun x ↦ ?_⟩
  change g x = _
  rw [hUval, hUinv]
  change g x = (u * f x) * v
  rw [hb x, mul_assoc, huv, mul_one]

/-- A division `F`-algebra `D` is a `G`-crossed product if `D` contains a maximal subfield `K` over
`F` that is Galois over `F` with Galois group `K ≃ₐ[F] K` isomorphic to `G`. -/
def IsGCrossedProduct (F D G : Type*) [Field F] [DivisionRing D] [Algebra F D] [Group G] : Prop :=
  ∃ (K : Subalgebra F D) (hmax : IsMaximalSubfield F K),
    let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
    IsGalois F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G)

/-- Definitional unfolding of `IsGCrossedProduct`. -/
theorem isGCrossedProduct_def (F D G : Type*) [Field F] [DivisionRing D] [Algebra F D]
    [Group G] :
    IsGCrossedProduct F D G =
      ∃ (K : Subalgebra F D) (hmax : IsMaximalSubfield F K),
        let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
        IsGalois F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G) :=
  rfl

/-- Characterization of `IsGCrossedProduct`. -/
@[simp, grind =]
theorem isGCrossedProduct_iff {F D G : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [Group G] :
    IsGCrossedProduct F D G ↔
      ∃ (K : Subalgebra F D) (hmax : IsMaximalSubfield F K),
        let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
        IsGalois F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G) :=
  Iff.rfl

/-- A division `F`-algebra `D` is a crossed product if `D` contains a maximal subfield `K` over `F`
that is Galois over `F`. -/
def IsCrossedProduct (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] : Prop :=
  ∃ (K : Subalgebra F D) (hmax : IsMaximalSubfield F K),
    let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
    IsGalois F K

/-- Definitional unfolding of `IsCrossedProduct`. -/
theorem isCrossedProduct_def (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] :
    IsCrossedProduct F D =
      ∃ (K : Subalgebra F D) (hmax : IsMaximalSubfield F K),
        let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
        IsGalois F K :=
  rfl

/-- Characterization of `IsCrossedProduct`. -/
@[simp, grind =]
theorem isCrossedProduct_iff {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] :
    IsCrossedProduct F D ↔
      ∃ (K : Subalgebra F D) (hmax : IsMaximalSubfield F K),
        let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
        IsGalois F K :=
  Iff.rfl

/-- Every `G`-crossed product is a crossed product. -/
theorem IsGCrossedProduct.isCrossedProduct {F D G : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Group G] (h : IsGCrossedProduct F D G) : IsCrossedProduct F D := by
  obtain ⟨K, hmax, hgal, -⟩ := h
  exact ⟨K, hmax, hgal⟩

/-- A division algebra `D : Type u` over `F : Type u` is a crossed product if and only if it is a
`G`-crossed product for some group `G : Type u`. -/
theorem isCrossedProduct_iff_exists_isGCrossedProduct {F D : Type u} [Field F]
    [DivisionRing D] [Algebra F D] :
    IsCrossedProduct F D ↔ ∃ (G : Type u) (_ : Group G), IsGCrossedProduct F D G := by
  constructor
  · rintro ⟨K, hmax, hgal⟩
    exact ⟨K ≃ₐ[F] K, inferInstance, K, hmax, hgal, ⟨MulEquiv.refl _⟩⟩
  · rintro ⟨G, _, hG⟩
    exact hG.isCrossedProduct

/-- Transport of `IsGCrossedProduct` along a group isomorphism `G₁ ≃* G₂`. -/
theorem IsGCrossedProduct.of_mulEquiv {F D G₁ G₂ : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (h : IsGCrossedProduct F D G₁) :
    IsGCrossedProduct F D G₂ := by
  obtain ⟨K, hmax, hgal, ⟨eK⟩⟩ := h
  exact ⟨K, hmax, hgal, ⟨eK.trans e⟩⟩

/-- Transport of `IsMaximalSubfield` along a ring isomorphism `e : D₁ ≃+* D₂` compatible with a
field isomorphism `eF : F₁ ≃+* F₂`. -/
theorem IsMaximalSubfield.of_ringEquiv {F₁ D₁ F₂ D₂ : Type*} [Field F₁] [DivisionRing D₁]
    [Algebra F₁ D₁] [Field F₂] [DivisionRing D₂] [Algebra F₂ D₂]
    (eF : F₁ ≃+* F₂) (e : D₁ ≃+* D₂)
    (hcompat : ∀ c : F₁, e (algebraMap F₁ D₁ c) = algebraMap F₂ D₂ (eF c))
    {K : Subalgebra F₁ D₁} (hmax : IsMaximalSubfield F₁ K) :
    IsMaximalSubfield F₂
      { K.toSubring.map e.toRingHom with
        algebraMap_mem' := fun c₂ ↦ by
          refine ⟨algebraMap F₁ D₁ (eF.symm c₂), K.algebraMap_mem _, ?_⟩
          change e (algebraMap F₁ D₁ (eF.symm c₂)) = algebraMap F₂ D₂ c₂
          rw [hcompat, RingEquiv.apply_symm_apply] } := by
  let K₂ : Subalgebra F₂ D₂ :=
    { K.toSubring.map e.toRingHom with
      algebraMap_mem' := fun c₂ ↦ by
        refine ⟨algebraMap F₁ D₁ (eF.symm c₂), K.algebraMap_mem _, ?_⟩
        change e (algebraMap F₁ D₁ (eF.symm c₂)) = algebraMap F₂ D₂ c₂
        rw [hcompat, RingEquiv.apply_symm_apply] }
  let eK : K ≃+* K₂ :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦
        ⟨e.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          change e x = y.1 at hxy
          rwa [← hxy, RingEquiv.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }
  obtain ⟨hcomm, hunit, hmaxK⟩ := hmax
  let _ := hcomm
  have hcomm₂ : IsMulCommutative K₂ :=
    ⟨⟨fun a b ↦ by
      rw [← eK.apply_symm_apply a, ← eK.apply_symm_apply b, ← map_mul, mul_comm, map_mul]⟩⟩
  have hunit₂ : ∀ y : K₂, y ≠ 0 → IsUnit y := fun y hy ↦ by
    have hx0 : eK.symm y ≠ 0 := fun h0 ↦ hy (by rw [← eK.apply_symm_apply y, h0, map_zero])
    have hu : IsUnit (eK (eK.symm y)) := (hunit _ hx0).map eK
    rwa [eK.apply_symm_apply] at hu
  refine ⟨hcomm₂, hunit₂, fun L₂ hL₂ hK₂L₂ ↦ ?_⟩
  let L₁ : Subalgebra F₁ D₁ :=
    { L₂.toSubring.comap e.toRingHom with
      algebraMap_mem' := fun c₁ ↦ by
        change e (algebraMap F₁ D₁ c₁) ∈ L₂
        rw [hcompat]
        exact L₂.algebraMap_mem (eF c₁) }
  let _ := hL₂
  have hL₁comm : IsMulCommutative L₁ :=
    ⟨⟨fun a b ↦ Subtype.ext <| e.injective <| by
      change e (a.1 * b.1) = e (b.1 * a.1)
      rw [map_mul, map_mul]
      have ha₂ : e a.1 ∈ L₂ := a.2
      have hb₂ : e b.1 ∈ L₂ := b.2
      exact setLike_mul_comm ha₂ hb₂⟩⟩
  have hKL₁ : K ≤ L₁ := fun x hx ↦ hK₂L₂ ⟨x, hx, rfl⟩
  have hL₁eq : L₁ = K := hmaxK L₁ hL₁comm hKL₁
  refine le_antisymm (fun y hy ↦ ?_) hK₂L₂
  have hy' : e.symm y ∈ L₁ := by
    change e (e.symm y) ∈ L₂
    rw [RingEquiv.apply_symm_apply]
    exact hy
  rw [hL₁eq] at hy'
  exact ⟨e.symm y, hy', e.apply_symm_apply y⟩

/-- Transport of `IsGCrossedProduct` along a ring isomorphism `e : D₁ ≃+* D₂` compatible with a
base-field isomorphism `eF : F₁ ≃+* F₂`. -/
theorem IsGCrossedProduct.of_ringEquiv {F₁ D₁ F₂ D₂ G : Type*} [Field F₁] [DivisionRing D₁]
    [Algebra F₁ D₁] [Field F₂] [DivisionRing D₂] [Algebra F₂ D₂] [Group G]
    (eF : F₁ ≃+* F₂) (e : D₁ ≃+* D₂)
    (hcompat : ∀ c : F₁, e (algebraMap F₁ D₁ c) = algebraMap F₂ D₂ (eF c))
    (h : IsGCrossedProduct F₁ D₁ G) : IsGCrossedProduct F₂ D₂ G := by
  obtain ⟨K, hmax, hgal, ⟨eG⟩⟩ := h
  let hmax₂ := hmax.of_ringEquiv eF e hcompat
  let K₂ : Subalgebra F₂ D₂ :=
    { K.toSubring.map e.toRingHom with
      algebraMap_mem' := fun c₂ ↦ by
        refine ⟨algebraMap F₁ D₁ (eF.symm c₂), K.algebraMap_mem _, ?_⟩
        change e (algebraMap F₁ D₁ (eF.symm c₂)) = algebraMap F₂ D₂ c₂
        rw [hcompat, RingEquiv.apply_symm_apply] }
  let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
  let _ : Field K₂ := commSubalgebraField hmax₂.1 hmax₂.2.1
  have _ : IsGalois F₁ K := hgal
  let eK : K ≃+* K₂ :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦
        ⟨e.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          change e x = y.1 at hxy
          rwa [← hxy, RingEquiv.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }
  have hcomp : (algebraMap F₂ K₂).comp (eF : F₁ →+* F₂) =
      (eK : K →+* K₂).comp (algebraMap F₁ K) :=
    RingHom.ext fun c ↦ Subtype.ext (hcompat c).symm
  have hcomp_symm : ∀ c : F₂, eK.symm (algebraMap F₂ K₂ c) = algebraMap F₁ K (eF.symm c) :=
    fun c ↦ eK.injective <| Subtype.ext <| by
      change e (e.symm (algebraMap F₂ D₂ c)) = e (algebraMap F₁ D₁ (eF.symm c))
      rw [RingEquiv.apply_symm_apply, hcompat, RingEquiv.apply_symm_apply]
  have hgal₂ : IsGalois F₂ K₂ := IsGalois.of_equiv_equiv (F := F₁) (E := K) hcomp
  let autEquiv : (K₂ ≃ₐ[F₂] K₂) ≃* (K ≃ₐ[F₁] K) :=
    { toFun := fun τ ↦
        { eK.trans (τ.toRingEquiv.trans eK.symm) with
          commutes' := fun c₁ ↦ by
            change eK.symm (τ (eK (algebraMap F₁ K c₁))) = algebraMap F₁ K c₁
            have hc : eK (algebraMap F₁ K c₁) = algebraMap F₂ K₂ (eF c₁) :=
              Subtype.ext (hcompat c₁)
            rw [hc, τ.commutes, hcomp_symm, RingEquiv.symm_apply_apply] }
      invFun := fun σ ↦
        { eK.symm.trans (σ.toRingEquiv.trans eK) with
          commutes' := fun c₂ ↦ by
            change eK (σ (eK.symm (algebraMap F₂ K₂ c₂))) = algebraMap F₂ K₂ c₂
            rw [hcomp_symm, σ.commutes]
            exact Subtype.ext ((hcompat (eF.symm c₂)).trans (congrArg _ (eF.apply_symm_apply c₂))) }
      left_inv := fun τ ↦ AlgEquiv.ext fun y ↦ by simp
      right_inv := fun σ ↦ AlgEquiv.ext fun x ↦ by simp
      map_mul' := fun τ₁ τ₂ ↦ AlgEquiv.ext fun x ↦ by simp [AlgEquiv.mul_apply] }
  exact ⟨K₂, hmax₂, hgal₂, ⟨autEquiv.trans eG⟩⟩

/-- Transport of `IsCrossedProduct` along a ring isomorphism `e : D₁ ≃+* D₂` compatible with a
base-field isomorphism `eF : F₁ ≃+* F₂`. -/
theorem IsCrossedProduct.of_ringEquiv {F₁ D₁ F₂ D₂ : Type*} [Field F₁] [DivisionRing D₁]
    [Algebra F₁ D₁] [Field F₂] [DivisionRing D₂] [Algebra F₂ D₂]
    (eF : F₁ ≃+* F₂) (e : D₁ ≃+* D₂)
    (hcompat : ∀ c : F₁, e (algebraMap F₁ D₁ c) = algebraMap F₂ D₂ (eF c))
    (h : IsCrossedProduct F₁ D₁) : IsCrossedProduct F₂ D₂ := by
  obtain ⟨K, hmax, hgal⟩ := h
  have hG : IsGCrossedProduct F₁ D₁ (K ≃ₐ[F₁] K) := ⟨K, hmax, hgal, ⟨MulEquiv.refl _⟩⟩
  exact (hG.of_ringEquiv eF e hcompat).isCrossedProduct

/-- Transport of `IsGCrossedProduct` along an `F`-algebra isomorphism `D₁ ≃ₐ[F] D₂`. -/
theorem IsGCrossedProduct.of_algEquiv {F D₁ D₂ G : Type*} [Field F] [DivisionRing D₁]
    [Algebra F D₁] [DivisionRing D₂] [Algebra F D₂] [Group G]
    (e : D₁ ≃ₐ[F] D₂) (h : IsGCrossedProduct F D₁ G) : IsGCrossedProduct F D₂ G :=
  h.of_ringEquiv (RingEquiv.refl F) e.toRingEquiv e.commutes

/-- Transport of `IsCrossedProduct` along an `F`-algebra isomorphism `D₁ ≃ₐ[F] D₂`. -/
theorem IsCrossedProduct.of_algEquiv {F D₁ D₂ : Type*} [Field F] [DivisionRing D₁]
    [Algebra F D₁] [DivisionRing D₂] [Algebra F D₂]
    (e : D₁ ≃ₐ[F] D₂) (h : IsCrossedProduct F D₁) : IsCrossedProduct F D₂ :=
  h.of_ringEquiv (RingEquiv.refl F) e.toRingEquiv e.commutes

/-- If a finite-dimensional central division `F`-algebra `D` is a `G`-crossed product, then `G` is
finite and `Nat.card G = deg F D`. -/
theorem card_eq_deg_of_isGCrossedProduct {F D G : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D] [Group G]
    (h : IsGCrossedProduct F D G) : Finite G ∧ Nat.card G = TauCeti.Algebra.deg F D := by
  obtain ⟨K, hmax, hgal, ⟨eG⟩⟩ := h
  obtain ⟨_, hdeg⟩ := isMaximalSubfield_iff_finrank_eq_deg.mp hmax
  let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
  have _ : IsGalois F K := hgal
  have _ : FiniteDimensional F K :=
    FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
  have hcard : Nat.card (K ≃ₐ[F] K) = TauCeti.Algebra.deg F D := by
    rw [IsGalois.card_aut_eq_finrank]
    exact hdeg
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero <| by
      rw [← Nat.card_congr eG.toEquiv, hcard]
      exact (TauCeti.Algebra.deg_pos F D).ne'
  exact ⟨hfin, (Nat.card_congr eG.toEquiv).symm.trans hcard⟩

/-- Bridge to `TauCeti.CrossedProduct`: a finite-dimensional central division `F`-algebra `D` (in
the same universe as `F`) is a crossed product in the maximal-subfield sense if and only if `D` is
`F`-algebra isomorphic to `TauCeti.CrossedProduct c` for some finite Galois extension `L / F` and
`2`-cocycle `c : TauCeti.TwoCocycle F L`. -/
theorem isCrossedProduct_iff_exists_tauCeti_crossedProduct {F D : Type u} [Field F]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D] :
    IsCrossedProduct F D ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L)
        (_ : IsGalois F L) (c : TauCeti.TwoCocycle F L),
        Nonempty (D ≃ₐ[F] TauCeti.CrossedProduct c) := by
  constructor
  · rintro ⟨K, hmax, hgal⟩
    obtain ⟨_, hdeg⟩ := isMaximalSubfield_iff_finrank_eq_deg.mp hmax
    let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
    have _ : IsGalois F K := hgal
    have _ : FiniteDimensional F K :=
      FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
    have hsplit : TauCeti.Algebra.IsSplittingField F D K :=
      TauCeti.Algebra.isSplittingField_of_finrank_eq_deg (L := K) K.val hdeg
    obtain ⟨c, hc⟩ := TauCeti.BrauerGroup.exists_crossedProductClass_eq_of_isSplittingField hsplit
    have hidx : PaperLib.BrauerGroup.index (TauCeti.BrauerGroup.crossedProductClass c) =
        finrank F K := by
      rw [hc, PaperLib.BrauerGroup.index_mk, TauCeti.Algebra.index_eq_deg_of_divisionRing, hdeg]
    have hc_unit : ∀ z : TauCeti.CrossedProduct c, z ≠ 0 → IsUnit z :=
      (PaperLib.CrossedProduct.forall_isUnit_of_ne_zero_iff_index_eq_finrank c).mpr hidx
    let _ : DivisionRing (TauCeti.CrossedProduct c) :=
      { (inferInstance : Ring (TauCeti.CrossedProduct c)) with
        inv := fun z ↦
          let _ := Classical.decEq (TauCeti.CrossedProduct c)
          if hz : z = 0 then 0 else ↑(hc_unit z hz).unit⁻¹
        mul_inv_cancel := fun z hz ↦ by
          change z * dite _ (h := _) _ _ = 1
          rw [dite_eq_right hz]
          exact IsUnit.mul_val_inv (hc_unit z hz)
        inv_zero := dite_eq_left rfl
        nnqsmul := _
        nnqsmul_def := fun _ _ ↦ rfl
        qsmul := _
        qsmul_def := fun _ _ ↦ rfl }
    rw [TauCeti.BrauerGroup.crossedProductClass_def] at hc
    obtain ⟨e⟩ := TauCeti.BrauerGroup.nonempty_algEquiv_of_mk_eq_mk hc.symm
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, c, ⟨e⟩⟩
  · rintro ⟨L, hLf, hLalg, hLfin, hLgal, c, ⟨e⟩⟩
    let _ := hLf; let _ := hLalg; let _ := hLfin; let _ := hLgal
    let fL : L →ₐ[F] D := e.symm.toAlgHom.comp (TauCeti.CrossedProduct.inc c)
    have hfL_inj : Function.Injective fL := fL.toRingHom.injective
    let K : Subalgebra F D := fL.range
    let eLK : L ≃ₐ[F] K := AlgEquiv.ofInjective fL hfL_inj
    have hcomm : IsMulCommutative K :=
      ⟨⟨fun a b ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := a.2
        obtain ⟨y, hy⟩ := b.2
        change (a : D) * (b : D) = (b : D) * (a : D)
        rw [← hx, ← hy, ← map_mul, mul_comm, map_mul]⟩⟩
    have hdegD : TauCeti.Algebra.deg F D = finrank F L := by
      have hsq : finrank F D = finrank F L ^ 2 := by
        rw [e.toLinearEquiv.finrank_eq, TauCeti.CrossedProduct.finrank_eq_finrank_sq]
      exact TauCeti.Algebra.deg_eq_of_finrank_eq_sq hsq
    have hfinK : finrank F K = TauCeti.Algebra.deg F D := by
      rw [hdegD]
      exact eLK.symm.toLinearEquiv.finrank_eq
    have hmax : IsMaximalSubfield F K :=
      isMaximalSubfield_iff_finrank_eq_deg.mpr ⟨hcomm, hfinK⟩
    let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
    exact ⟨K, hmax, eLK.transfer_galois.mp hLgal⟩

end MaximalSubfieldsAndCrossedProducts

/-! ### 2. Valued division algebras -/

section ValuedDivisionAlgebra

variable {D : Type u} [DivisionRing D]
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Every nonzero element of a division ring has finite additive valuation. -/
theorem addVal_ne_top_of_ne_zero (v : AddValuation D (WithTop Γ)) {x : D} (hx : x ≠ 0) :
    v x ≠ ⊤ :=
  v.ne_top_iff.mpr hx

/-- Additive valuation of an inverse in a division ring: `v x⁻¹ = -v x` (and for `x ≠ 0` both sides
lie in `Γ`). -/
theorem addVal_inv (v : AddValuation D (WithTop Γ)) {x : D} (_hx : x ≠ 0) :
    v x⁻¹ = -v x :=
  v.map_inv

/-- Additive extraction of `v u` in `Γ` for a unit `u : Dˣ`. -/
def unitVal (v : AddValuation D (WithTop Γ)) (u : Dˣ) : Γ :=
  (v (u : D)).untop (addVal_ne_top_of_ne_zero v u.ne_zero)

/-- Coercing `unitVal v u` back to `WithTop Γ` recovers `v (u : D)`. -/
@[simp, grind =]
theorem coe_unitVal (v : AddValuation D (WithTop Γ)) (u : Dˣ) :
    ((unitVal v u : Γ) : WithTop Γ) = v (u : D) :=
  WithTop.coe_untop _ _

/-- `unitVal v` maps `1 : Dˣ` to `0 : Γ`. -/
@[simp, grind =]
theorem unitVal_one (v : AddValuation D (WithTop Γ)) :
    unitVal v 1 = 0 := by
  apply WithTop.coe_injective
  rw [coe_unitVal, Units.val_one, AddValuation.map_one, WithTop.coe_zero]

/-- `unitVal v` converts unit multiplication into addition in `Γ`. -/
@[simp, grind =]
theorem unitVal_mul (v : AddValuation D (WithTop Γ)) (u w : Dˣ) :
    unitVal v (u * w) = unitVal v u + unitVal v w := by
  apply WithTop.coe_injective
  rw [coe_unitVal, Units.val_mul, AddValuation.map_mul, WithTop.coe_add, coe_unitVal, coe_unitVal]

/-- `unitVal v` converts unit inversion into negation in `Γ`. -/
@[simp, grind =]
theorem unitVal_inv (v : AddValuation D (WithTop Γ)) (u : Dˣ) :
    unitVal v u⁻¹ = -unitVal v u := by
  apply add_left_cancel (a := unitVal v u)
  rw [← unitVal_mul, mul_inv_cancel, unitVal_one, add_neg_cancel]

/-- The group homomorphism `Dˣ →* Multiplicative Γ` induced by an additive valuation `v` on `D`. -/
def unitAddVal (v : AddValuation D (WithTop Γ)) : Dˣ →* Multiplicative Γ where
  toFun u := Multiplicative.ofAdd (unitVal v u)
  map_one' := by rw [unitVal_one, ofAdd_zero]
  map_mul' u w := by rw [unitVal_mul, ofAdd_add]

/-- Definitional evaluation of `unitAddVal`. -/
@[simp, grind =]
theorem unitAddVal_apply (v : AddValuation D (WithTop Γ)) (u : Dˣ) :
    unitAddVal v u = Multiplicative.ofAdd (unitVal v u) :=
  rfl

/-- The value group `Γ_D = v(D^*)` of a valued division ring `(D, v)` as an `AddSubgroup Γ`. -/
def valueGroup (v : AddValuation D (WithTop Γ)) : AddSubgroup Γ where
  carrier := Set.range (unitVal v)
  zero_mem' := ⟨1, unitVal_one v⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
    exact ⟨u * w, unitVal_mul v u w⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u⁻¹, unitVal_inv v u⟩

/-- Membership in `valueGroup v` in terms of `unitVal v`. -/
@[simp, grind =]
theorem mem_valueGroup_iff (v : AddValuation D (WithTop Γ)) {γ : Γ} :
    γ ∈ valueGroup v ↔ ∃ u : Dˣ, unitVal v u = γ :=
  Iff.rfl

/-- Membership in `valueGroup v` in terms of nonzero elements of `D`. -/
theorem mem_valueGroup_iff_exists_ne_zero (v : AddValuation D (WithTop Γ)) {γ : Γ} :
    γ ∈ valueGroup v ↔ ∃ x : D, x ≠ 0 ∧ v x = (γ : WithTop Γ) := by
  rw [mem_valueGroup_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(u : D), u.ne_zero, (coe_unitVal v u).symm⟩
  · rintro ⟨x, hx, hvx⟩
    refine ⟨Units.mk0 x hx, WithTop.coe_injective ?_⟩
    rw [coe_unitVal, Units.val_mk0, hvx]

/-- Strict positivity of sums in `WithTop Γ` when one summand is nonnegative and the other is
strictly positive. -/
private theorem withTop_add_pos_of_nonneg_of_pos {a b : WithTop Γ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < a + b := by
  cases a with
  | top => simp
  | coe α =>
    cases b with
    | top => simp
    | coe β =>
      rw [WithTop.coe_nonneg] at ha
      rw [WithTop.coe_pos] at hb
      rw [← WithTop.coe_add, WithTop.coe_pos]
      exact add_pos_of_nonneg_of_pos ha hb

/-- Strict positivity of sums in `WithTop Γ` when the first summand is strictly positive and the
second is nonnegative. -/
private theorem withTop_add_pos_of_pos_of_nonneg {a b : WithTop Γ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a + b := by
  rw [add_comm]
  exact withTop_add_pos_of_nonneg_of_pos hb ha

/-- Strict monotonicity of adding a finite element on the left in `WithTop Γ`: if `a ≠ ⊤` and
`b < c`, then `a + b < a + c`. -/
private theorem withTop_add_lt_add_left_of_ne_top {a b c : WithTop Γ} (ha : a ≠ ⊤) (hbc : b < c) :
    a + b < a + c := by
  lift a to Γ using ha
  have hb_ne : b ≠ ⊤ := hbc.ne_top
  lift b to Γ using hb_ne
  cases c with
  | top => simp
  | coe γ =>
    rw [WithTop.coe_lt_coe] at hbc
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
    exact add_lt_add_right hbc a

/-- The valuation ring `𝒪_D = {x ∈ D | 0 ≤ v x}` of a valued division algebra `(D, v)`. -/
def valuationSubringDiv (v : AddValuation D (WithTop Γ)) : Subring D where
  carrier := {x : D | 0 ≤ v x}
  one_mem' := by simp
  mul_mem' {x y} hx hy := add_nonneg hx hy |>.trans_eq (v.map_mul x y).symm
  zero_mem' := by simp
  add_mem' {x y} hx hy := v.map_le_add hx hy
  neg_mem' {x} hx := by simpa only [Set.mem_ofPred_eq, AddValuation.map_neg] using hx

/-- Membership in `valuationSubringDiv v`: `x ∈ 𝒪_D ↔ 0 ≤ v x`. -/
@[simp, grind =]
theorem mem_valuationSubringDiv_iff (v : AddValuation D (WithTop Γ)) {x : D} :
    x ∈ valuationSubringDiv v ↔ 0 ≤ v x :=
  Iff.rfl

/-- An element of `valuationSubringDiv v` is a unit if and only if its valuation is `0`. -/
theorem valuationSubringDiv_isUnit_iff (v : AddValuation D (WithTop Γ))
    (x : valuationSubringDiv v) :
    IsUnit x ↔ v (x : D) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : v ((u : valuationSubringDiv v) : D) +
        v ((↑u⁻¹ : valuationSubringDiv v) : D) = 0 := by
      rw [← v.map_mul, ← Subring.coe_mul, u.mul_inv, OneMemClass.coe_one, v.map_one]
    exact le_antisymm
      (by
        have h0 : 0 ≤ v ((↑u⁻¹ : valuationSubringDiv v) : D) := (↑u⁻¹ : valuationSubringDiv v).2
        have hle := add_le_add_right h0 (v ((u : valuationSubringDiv v) : D))
        rwa [add_zero, hmul] at hle)
      (u : valuationSubringDiv v).2
  · intro hv0
    have hx0 : (x : D) ≠ 0 := by
      rintro h0
      rw [h0, v.map_zero] at hv0
      exact WithTop.top_ne_zero hv0
    have hinv_val : v (x : D)⁻¹ = 0 := by rw [v.map_inv, hv0, neg_zero]
    have hinv_mem : (x : D)⁻¹ ∈ valuationSubringDiv v := hinv_val.ge
    refine ⟨⟨x, ⟨(x : D)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx0),
      Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

/-- An element of `valuationSubringDiv v` is a nonunit if and only if its valuation is strictly
positive. -/
@[grind =]
theorem valuationSubringDiv_mem_nonunits_iff (v : AddValuation D (WithTop Γ))
    (x : valuationSubringDiv v) :
    x ∈ nonunits (valuationSubringDiv v) ↔ 0 < v (x : D) := by
  rw [mem_nonunits_iff, valuationSubringDiv_isUnit_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne x.2 (Ne.symm hne), fun hlt ↦ hlt.ne'⟩

/-- The valuation ring `valuationSubringDiv v` of a valued division algebra is a local ring. -/
instance instIsLocalRingValuationSubringDiv (v : AddValuation D (WithTop Γ)) :
    IsLocalRing (valuationSubringDiv v) :=
  IsLocalRing.of_nonunits_add fun a b ha hb ↦ by
    rw [valuationSubringDiv_mem_nonunits_iff] at ha hb ⊢
    exact v.map_lt_add ha hb

/-- The maximal two-sided ideal `𝔪_D = {x ∈ 𝒪_D | 0 < v x}` of `valuationSubringDiv v`, whose
carrier equals `nonunits (valuationSubringDiv v)`. -/
def maximalTwoSidedIdeal (v : AddValuation D (WithTop Γ)) :
    TwoSidedIdeal (valuationSubringDiv v) :=
  TwoSidedIdeal.mk' {x : valuationSubringDiv v | 0 < v (x : D)}
    (by simp)
    (fun {x y} hx hy ↦ v.map_lt_add hx hy)
    (fun {x} hx ↦ by simpa only [Set.mem_ofPred_eq, Subring.coe_neg, AddValuation.map_neg] using hx)
    (fun {x y} hy ↦ by
      change 0 < v ((x : D) * (y : D))
      rw [v.map_mul]
      exact withTop_add_pos_of_nonneg_of_pos x.2 hy)
    (fun {x y} hx ↦ by
      change 0 < v ((x : D) * (y : D))
      rw [v.map_mul]
      exact withTop_add_pos_of_pos_of_nonneg hx y.2)

/-- Membership in `maximalTwoSidedIdeal v`: `x ∈ 𝔪_D ↔ 0 < v x`. -/
@[simp, grind =]
theorem mem_maximalTwoSidedIdeal_iff (v : AddValuation D (WithTop Γ))
    (x : valuationSubringDiv v) :
    x ∈ maximalTwoSidedIdeal v ↔ 0 < v (x : D) := by
  simp [maximalTwoSidedIdeal]

/-- The carrier of `maximalTwoSidedIdeal v` equals `nonunits (valuationSubringDiv v)`. -/
theorem coe_maximalTwoSidedIdeal_eq_nonunits (v : AddValuation D (WithTop Γ)) :
    (maximalTwoSidedIdeal v : Set (valuationSubringDiv v)) = nonunits (valuationSubringDiv v) := by
  ext x
  rw [SetLike.mem_coe, mem_maximalTwoSidedIdeal_iff, valuationSubringDiv_mem_nonunits_iff]

/-- Every proper left ideal of `valuationSubringDiv v` is contained in
`(maximalTwoSidedIdeal v).asIdeal`, so `(maximalTwoSidedIdeal v).asIdeal` is the unique maximal
left ideal of `valuationSubringDiv v`. -/
theorem le_maximalTwoSidedIdeal_asIdeal_of_ne_top (v : AddValuation D (WithTop Γ))
    {I : Ideal (valuationSubringDiv v)} (hI : I ≠ ⊤) :
    I ≤ (maximalTwoSidedIdeal v).asIdeal := by
  intro x hxI
  rw [TwoSidedIdeal.mem_asIdeal, mem_maximalTwoSidedIdeal_iff,
    ← valuationSubringDiv_mem_nonunits_iff]
  exact fun hunit ↦ hI (I.eq_top_of_isUnit_mem hxI hunit)

/-- The residue division ring `D̅ = 𝒪_D / 𝔪_D` of a valued division algebra `(D, v)`. -/
def ResidueDivisionRing (v : AddValuation D (WithTop Γ)) : Type u :=
  (maximalTwoSidedIdeal v).ringCon.Quotient

/-- Ring structure on `ResidueDivisionRing v`. -/
instance instRingResidueDivisionRing (v : AddValuation D (WithTop Γ)) :
    Ring (ResidueDivisionRing v) :=
  inferInstanceAs (Ring (maximalTwoSidedIdeal v).ringCon.Quotient)

/-- The canonical surjective ring homomorphism `𝒪_D →+* D̅`. -/
def residueQuotHom (v : AddValuation D (WithTop Γ)) :
    valuationSubringDiv v →+* ResidueDivisionRing v :=
  (maximalTwoSidedIdeal v).ringCon.mk'

/-- `residueQuotHom v` is surjective. -/
theorem residueQuotHom_surjective (v : AddValuation D (WithTop Γ)) :
    Function.Surjective (residueQuotHom v) :=
  RingCon.mk'_surjective _

/-- An element of `𝒪_D` maps to `0` in `ResidueDivisionRing v` if and only if `0 < v x`. -/
@[simp, grind =]
theorem residueQuotHom_eq_zero_iff (v : AddValuation D (WithTop Γ))
    (x : valuationSubringDiv v) :
    residueQuotHom v x = 0 ↔ 0 < v (x : D) := by
  have hker := TwoSidedIdeal.ker_ringCon_mk' (maximalTwoSidedIdeal v)
  have hx : x ∈ TwoSidedIdeal.ker (residueQuotHom v) ↔ x ∈ maximalTwoSidedIdeal v := by
    change x ∈ TwoSidedIdeal.ker (maximalTwoSidedIdeal v).ringCon.mk' ↔ _
    rw [hker]
  rwa [TwoSidedIdeal.mem_ker, mem_maximalTwoSidedIdeal_iff] at hx

/-- The kernel of `residueQuotHom v` as a `TwoSidedIdeal` is `maximalTwoSidedIdeal v`. -/
@[simp]
theorem ker_residueQuotHom (v : AddValuation D (WithTop Γ)) :
    TwoSidedIdeal.ker (residueQuotHom v) = maximalTwoSidedIdeal v :=
  TwoSidedIdeal.ker_ringCon_mk' (maximalTwoSidedIdeal v)

/-- The residue ring `ResidueDivisionRing v = 𝒪_D / 𝔪_D` is a division ring. -/
noncomputable instance instDivisionRingResidueDivisionRing (v : AddValuation D (WithTop Γ)) :
    DivisionRing (ResidueDivisionRing v) := by
  have hnt : Nontrivial (ResidueDivisionRing v) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have h10 : residueQuotHom v 1 = 0 := by simpa using h01.symm
    have hlt := (residueQuotHom_eq_zero_iff v 1).mp h10
    simp at hlt
  have hex_inv : ∀ z : ResidueDivisionRing v, z ≠ 0 → ∃ w : ResidueDivisionRing v, z * w = 1 := by
    intro z hz
    obtain ⟨x, rfl⟩ := residueQuotHom_surjective v z
    have hnot : ¬ 0 < v (x : D) := fun hpos ↦ hz ((residueQuotHom_eq_zero_iff v x).mpr hpos)
    have hv0 : v (x : D) = 0 := le_antisymm (not_lt.mp hnot) x.2
    obtain ⟨u, hu⟩ := (valuationSubringDiv_isUnit_iff v x).mpr hv0
    refine ⟨residueQuotHom v ↑u⁻¹, ?_⟩
    rw [← hu, ← map_mul, u.mul_inv, map_one]
  classical
  exact
    { instRingResidueDivisionRing v, hnt with
      inv := fun z ↦ if hz : z = 0 then 0 else Classical.choose (hex_inv z hz)
      mul_inv_cancel := fun z hz ↦ by
        change z * dite _ (h := _) _ _ = 1
        rw [dite_eq_right hz]
        exact Classical.choose_spec (hex_inv z hz)
      inv_zero := dite_eq_left rfl
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }

/-- Restriction of a division-algebra valuation `v` on `D` to a central/base field `F` along
`algebraMap F D`. -/
def restrictAddVal (F : Type*) [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) : AddValuation F (WithTop Γ) :=
  v.comap (algebraMap F D)

/-- Evaluation of `restrictAddVal F v`. -/
@[simp, grind =]
theorem restrictAddVal_apply (F : Type*) [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) (x : F) :
    restrictAddVal F v x = v (algebraMap F D x) :=
  rfl

/-- The `ValuationSubring F` induced by the restriction of `v` to `F`. -/
def centerValuationSubring (F : Type*) [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) : ValuationSubring F :=
  (restrictAddVal F v).toValuation.valuationSubring

/-- Membership in `centerValuationSubring F v`: `x ∈ 𝒪_F ↔ 0 ≤ v (algebraMap F D x)`. -/
@[simp, grind =]
theorem mem_centerValuationSubring_iff {F : Type*} [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) {x : F} :
    x ∈ centerValuationSubring F v ↔ 0 ≤ v (algebraMap F D x) :=
  Iff.rfl

/-- Membership in `maximalIdeal (centerValuationSubring F v)`:
`x ∈ 𝔪_F ↔ 0 < v (algebraMap F D x)`. -/
@[grind =]
theorem mem_maximalIdeal_centerValuationSubring_iff {F : Type*} [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) {x : centerValuationSubring F v} :
    x ∈ maximalIdeal (centerValuationSubring F v) ↔ 0 < v (algebraMap F D (x : F)) :=
  (restrictAddVal F v).toValuation.mem_maximalIdeal_iff

/-- Inclusion of `centerValuationSubring F v` into `valuationSubringDiv v`. -/
def centerToValuationSubringHom (F : Type*) [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) :
    centerValuationSubring F v →+* valuationSubringDiv v where
  toFun x := ⟨algebraMap F D x.1, x.2⟩
  map_one' := Subtype.ext (map_one (algebraMap F D))
  map_mul' x y := Subtype.ext (map_mul (algebraMap F D) x.1 y.1)
  map_zero' := Subtype.ext (map_zero (algebraMap F D))
  map_add' x y := Subtype.ext (map_add (algebraMap F D) x.1 y.1)

/-- Canonical injective ring homomorphism `F̅ ↪ Z(D̅)` from the residue field of
`centerValuationSubring F v` into the center of `ResidueDivisionRing v`. -/
noncomputable def residueFieldToCenter (F : Type*) [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) :
    ResidueField (centerValuationSubring F v) →+* Subring.center (ResidueDivisionRing v) :=
  let ψ : centerValuationSubring F v →+* ResidueDivisionRing v :=
    (residueQuotHom v).comp (centerToValuationSubringHom F v)
  let φ : centerValuationSubring F v →+* Subring.center (ResidueDivisionRing v) :=
    ψ.codRestrict (Subring.center (ResidueDivisionRing v)) fun x ↦ by
      rw [Subring.mem_center_iff]
      intro z
      obtain ⟨y, rfl⟩ := residueQuotHom_surjective v z
      change residueQuotHom v y * residueQuotHom v (centerToValuationSubringHom F v x) =
        residueQuotHom v (centerToValuationSubringHom F v x) * residueQuotHom v y
      rw [← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext (Algebra.commutes x.1 y.1).symm
  Ideal.Quotient.lift (maximalIdeal (centerValuationSubring F v)) φ fun x hx ↦ by
    apply Subtype.ext
    change residueQuotHom v (centerToValuationSubringHom F v x) = 0
    rw [residueQuotHom_eq_zero_iff]
    exact (mem_maximalIdeal_centerValuationSubring_iff v).mp hx

/-- Evaluation of `residueFieldToCenter F v` on `residue _ x`. -/
@[simp, grind =]
theorem residueFieldToCenter_residue_coe {F : Type*} [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) (x : centerValuationSubring F v) :
    ((residueFieldToCenter F v (residue (centerValuationSubring F v) x) :
      Subring.center (ResidueDivisionRing v)) : ResidueDivisionRing v) =
        residueQuotHom v (centerToValuationSubringHom F v x) :=
  rfl

/-- `residueFieldToCenter F v` is injective (since its domain is a field and `Z(D̅)` is nontrivial).
-/
theorem residueFieldToCenter_injective (F : Type*) [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) :
    Function.Injective (residueFieldToCenter F v) :=
  (residueFieldToCenter F v).injective

/-- Induced `F̅`-algebra structure on `ResidueDivisionRing v` via `residueFieldToCenter F v`. -/
@[instance_reducible]
noncomputable def residueDivisionRingAlgebra (F : Type*) [Field F] [Algebra F D]
    (v : AddValuation D (WithTop Γ)) :
    Algebra (ResidueField (centerValuationSubring F v)) (ResidueDivisionRing v) :=
  ((Subring.center (ResidueDivisionRing v)).subtype.comp (residueFieldToCenter F v)).toAlgebra'
    fun c z ↦ by
      have hc := (residueFieldToCenter F v c).2
      exact (Subring.mem_center_iff.mp hc z).symm

/-- The principal unit group `1 + 𝔪_D = {u ∈ Dˣ | 0 < v (u - 1)}` of a valued division algebra. -/
def oneAddMaximalSubgroup (v : AddValuation D (WithTop Γ)) : Subgroup Dˣ where
  carrier := {u : Dˣ | 0 < v ((u : D) - 1)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change 0 < v ((a : D) * (b : D) - 1)
    have hva : v (a : D) = 0 := by
      have hsum : (a : D) = ((a : D) - 1) + 1 := (sub_add_cancel (a : D) 1).symm
      rw [hsum, v.map_add_eq_of_lt_right (by simpa using ha), v.map_one]
    have hdecomp : (a : D) * (b : D) - 1 = (a : D) * ((b : D) - 1) + ((a : D) - 1) := by
      rw [mul_sub, mul_one, sub_add_sub_cancel]
    rw [hdecomp]
    refine v.map_lt_add ?_ ha
    rw [v.map_mul, hva, zero_add]
    exact hb
  inv_mem' {a} ha := by
    change 0 < v ((↑a⁻¹ : D) - 1)
    have hva : v (a : D) = 0 := by
      have hsum : (a : D) = ((a : D) - 1) + 1 := (sub_add_cancel (a : D) 1).symm
      rw [hsum, v.map_add_eq_of_lt_right (by simpa using ha), v.map_one]
    have hva_inv : v (↑a⁻¹ : D) = 0 := by
      have h0 : v (↑a⁻¹ : D) + v (a : D) = 0 := by
        rw [← v.map_mul, a.inv_mul, v.map_one]
      rwa [hva, add_zero] at h0
    have hdecomp : (↑a⁻¹ : D) - 1 = -(↑a⁻¹ : D) * ((a : D) - 1) := by
      rw [neg_mul, mul_sub, a.inv_mul, mul_one, neg_sub]
    rw [hdecomp, neg_mul, v.map_neg, v.map_mul, hva_inv, zero_add]
    exact ha

/-- Membership in `oneAddMaximalSubgroup v`: `u ∈ 1 + 𝔪_D ↔ 0 < v (u - 1)`. -/
@[simp, grind =]
theorem mem_oneAddMaximalSubgroup_iff (v : AddValuation D (WithTop Γ)) {u : Dˣ} :
    u ∈ oneAddMaximalSubgroup v ↔ 0 < v ((u : D) - 1) :=
  Iff.rfl

/-- Decomposition characterization of `1 + 𝔪_D`: `u ∈ oneAddMaximalSubgroup v` if and only if
`(u : D) = 1 + m` for some `m : D` with `0 < v m`. -/
theorem mem_oneAddMaximalSubgroup_iff_exists (v : AddValuation D (WithTop Γ)) {u : Dˣ} :
    u ∈ oneAddMaximalSubgroup v ↔ ∃ m : D, 0 < v m ∧ (u : D) = 1 + m := by
  rw [mem_oneAddMaximalSubgroup_iff]
  constructor
  · intro hu
    exact ⟨(u : D) - 1, hu, (add_sub_cancel 1 (u : D)).symm⟩
  · rintro ⟨m, hm, hum⟩
    rwa [hum, add_sub_cancel_left]

/-- Every element `1 + m` with `0 < v m` in `D` is nonzero and hence defines a unit in
`oneAddMaximalSubgroup v`. -/
theorem one_add_ne_zero_of_pos_val (v : AddValuation D (WithTop Γ)) {m : D} (hm : 0 < v m) :
    1 + m ≠ 0 := by
  intro h0
  have hv : v (1 + m) = 0 := by
    rw [v.map_add_eq_of_lt_left (by simpa using hm), v.map_one]
  rw [h0, v.map_zero] at hv
  exact WithTop.top_ne_zero hv

/-- Every principal unit `u ∈ 1 + 𝔪_D` has unit valuation `unitVal v u = 0`. -/
theorem unitVal_eq_zero_of_mem_oneAddMaximalSubgroup (v : AddValuation D (WithTop Γ)) {u : Dˣ}
    (hu : u ∈ oneAddMaximalSubgroup v) : unitVal v u = 0 := by
  apply WithTop.coe_injective
  rw [coe_unitVal, WithTop.coe_zero]
  obtain ⟨m, hm, hum⟩ := (mem_oneAddMaximalSubgroup_iff_exists v).mp hu
  rw [hum, v.map_add_eq_of_lt_left (by simpa using hm), v.map_one]

/-- The principal unit group `1 + 𝔪_D` is a normal subgroup of `Dˣ` (since `Γ` is commutative). -/
instance instNormalOneAddMaximalSubgroup (v : AddValuation D (WithTop Γ)) :
    (oneAddMaximalSubgroup v).Normal := by
  refine ⟨fun x hx u ↦ ?_⟩
  rw [mem_oneAddMaximalSubgroup_iff] at hx ⊢
  have hconj : ((u * x * u⁻¹ : Dˣ) : D) - 1 = (u : D) * ((x : D) - 1) * (↑u⁻¹ : D) := by
    change (u : D) * (x : D) * (↑u⁻¹ : D) - 1 = (u : D) * ((x : D) - 1) * (↑u⁻¹ : D)
    rw [mul_sub, mul_one, sub_mul, u.mul_inv]
  rw [hconj, v.map_mul, v.map_mul, ← coe_unitVal, ← coe_unitVal, unitVal_inv]
  by_cases htop : v ((x : D) - 1) = ⊤
  · simp [htop]
  · lift v ((x : D) - 1) to Γ using htop with γ
    rw [WithTop.coe_pos] at hx
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_pos]
    have hcancel : unitVal v u + γ + -unitVal v u = γ := by abel
    rwa [hcancel]

end ValuedDivisionAlgebra

/-! ### 3. Henselian valued fields and `n`-divisibility of `1 + 𝔪_F` -/

section HenselianValuedFields

variable {F : Type u} [Field F]
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- A valued field `(F, v)` is Henselian if `v.toValuation.valuationSubring` extends uniquely to
every algebraic field extension `L / F` in the same universe as `F`. -/
def IsHenselianValuedField (v : AddValuation F (WithTop Γ)) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L],
    ∃! OL : ValuationSubring L, OL.comap (algebraMap F L) = v.toValuation.valuationSubring

/-- Definitional unfolding of `IsHenselianValuedField`. -/
theorem isHenselianValuedField_def (v : AddValuation F (WithTop Γ)) :
    IsHenselianValuedField v =
      (∀ (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L],
        ∃! OL : ValuationSubring L, OL.comap (algebraMap F L) = v.toValuation.valuationSubring) :=
  rfl

/-- Characterization of `IsHenselianValuedField`. -/
@[simp, grind =]
theorem isHenselianValuedField_iff (v : AddValuation F (WithTop Γ)) :
    IsHenselianValuedField v ↔
      ∀ (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L],
        ∃! OL : ValuationSubring L, OL.comap (algebraMap F L) = v.toValuation.valuationSubring :=
  Iff.rfl

/-- `IsHenselianValuedField v` is equivalent to `HenselianLocalRing v.toValuation.valuationSubring`.
-/
theorem isHenselianValuedField_iff_henselianLocalRing (v : AddValuation F (WithTop Γ)) :
    IsHenselianValuedField v ↔ HenselianLocalRing v.toValuation.valuationSubring := by
  constructor
  · intro hv
    rw [v.toValuation.valuationSubring.henselianLocalRing_iff_forall_algebraic_comap_eq]
    intro L _ _ _ O₁ O₂ hO₁ hO₂
    exact (hv L).unique hO₁ hO₂
  · intro hhens L _ _ _
    exact v.toValuation.valuationSubring.existsUnique_comap_eq

/-- Every algebraic extension `(L, w)` (in particular every finite extension) of a Henselian valued
field `(F, v)` whose valuation restricts to `v` (up to valuation equivalence, in particular when
`w.comap (algebraMap F L) = v`) is itself Henselian. -/
theorem IsHenselianValuedField.of_comap_valuationSubring_eq {v : AddValuation F (WithTop Γ)}
    (hv : IsHenselianValuedField v) {L : Type w} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    {Γ' : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
    (w : AddValuation L (WithTop Γ'))
    (hcomap : w.toValuation.valuationSubring.comap (algebraMap F L) =
      v.toValuation.valuationSubring) :
    IsHenselianValuedField w := by
  have _ : HenselianLocalRing v.toValuation.valuationSubring :=
    (isHenselianValuedField_iff_henselianLocalRing v).mp hv
  have _ : HenselianLocalRing w.toValuation.valuationSubring :=
    v.toValuation.valuationSubring.henselianLocalRing_of_comap_eq hcomap
  exact (isHenselianValuedField_iff_henselianLocalRing w).mpr inferInstance

/-- If `(F, v)` is Henselian and `w` is a valuation on an algebraic extension `L / F` satisfying
`w.comap (algebraMap F L) = v`, then `(L, w)` is Henselian. -/
theorem IsHenselianValuedField.comap_algebraic {v : AddValuation F (WithTop Γ)}
    (hv : IsHenselianValuedField v) {L : Type w} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (w : AddValuation L (WithTop Γ)) (hw : w.comap (algebraMap F L) = v) :
    IsHenselianValuedField w := by
  refine hv.of_comap_valuationSubring_eq w ?_
  ext x
  change 0 ≤ w (algebraMap F L x) ↔ 0 ≤ v x
  rw [← hw]; rfl

/-- **Simple-root Hensel lifting for arbitrary polynomials `f ∈ 𝒪_F[X]`** (matching Engler--Prestel
Theorem 4.1.3, without requiring `f` to be monic): if `c ∈ F̅` satisfies `f̅(c) = 0` and
`f̅'(c) ≠ 0`, then there is a unique `a ∈ 𝒪_F` with `f(a) = 0` and `a̅ = c`. -/
theorem IsHenselianValuedField.existsUnique_isRoot_and_residue_eq {v : AddValuation F (WithTop Γ)}
    (hv : IsHenselianValuedField v) (f : v.toValuation.valuationSubring[X])
    (c : ResidueField v.toValuation.valuationSubring)
    (hfc : (f.map (residue v.toValuation.valuationSubring)).eval c = 0)
    (hf'c : (f.derivative.map (residue v.toValuation.valuationSubring)).eval c ≠ 0) :
    ∃! a : v.toValuation.valuationSubring,
      f.IsRoot a ∧ residue v.toValuation.valuationSubring a = c := by
  let O := v.toValuation.valuationSubring
  have _ : HenselianLocalRing O := (isHenselianValuedField_iff_henselianLocalRing v).mp hv
  obtain ⟨a₀, rfl⟩ := residue_surjective c
  have hfa₀_mem : f.eval a₀ ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, ← eval_map_apply]
    exact hfc
  have hf'a₀_unit : IsUnit (f.derivative.eval a₀) := by
    rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply]
    exact hf'c
  have hv_fa₀ : v.toValuation (f.eval a₀ : O) < 1 :=
    v.toValuation.mem_maximalIdeal_iff.mp hfa₀_mem
  have hv_f'a₀ : v.toValuation (f.derivative.eval a₀ : O) = 1 :=
    (Valuation.mem_unitGroup_iff F v.toValuation
      (Units.map O.subtype.toMonoidHom hf'a₀_unit.unit)).mp
      (O.unitGroupMulEquiv.symm hf'a₀_unit.unit).2
  have hlt : v.toValuation (f.eval a₀ : O) < v.toValuation (f.derivative.eval a₀ : O) ^ 2 := by
    rw [hv_f'a₀, one_pow]
    exact hv_fa₀
  obtain ⟨a, ⟨ha_root, ha_ball⟩, huniq⟩ :=
    v.toValuation.existsUnique_isRoot_valuation_sub_lt f a₀ hlt
  have hres_iff : ∀ b : O,
      residue O b = residue O a₀ ↔
        v.toValuation ((b : F) - (a₀ : F)) < v.toValuation (f.derivative.eval a₀ : O) := by
    intro b
    rw [hv_f'a₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      v.toValuation.mem_maximalIdeal_iff]
    rfl
  refine ⟨a, ⟨ha_root, (hres_iff a).mpr ha_ball⟩, fun b ⟨hb_root, hb_res⟩ ↦
    huniq b ⟨hb_root, (hres_iff b).mp hb_res⟩⟩

/-- **`n`-divisibility of `1 + 𝔪_F` over a Henselian valued field**: if `¬ (char(F̅) ∣ n)`, then
`(1 + 𝔪_F)^n = 1 + 𝔪_F`, i.e. every `a ∈ oneAddMaximalSubgroup v` has an `n`-th root in
`oneAddMaximalSubgroup v`. -/
theorem oneAddMaximalSubgroup_pow_surjective (v : AddValuation F (WithTop Γ))
    (hv : IsHenselianValuedField v) {n : ℕ}
    (hn : ¬ (ringChar (ResidueField v.toValuation.valuationSubring) ∣ n))
    {a : Fˣ} (ha : a ∈ oneAddMaximalSubgroup v) :
    ∃ b : Fˣ, b ∈ oneAddMaximalSubgroup v ∧ b ^ n = a := by
  let O := v.toValuation.valuationSubring
  let κ := ResidueField O
  have hn0 : (n : κ) ≠ 0 := by
    intro h0
    exact hn ((ringChar.spec κ n).mp h0)
  have ha_val : v (a : F) = 0 := by
    rw [← coe_unitVal v a, unitVal_eq_zero_of_mem_oneAddMaximalSubgroup v ha, WithTop.coe_zero]
  let aO : O := ⟨(a : F), ha_val.ge⟩
  have haO_res : residue O aO = 1 := by
    rw [← sub_eq_zero, ← (residue O).map_one, ← map_sub, residue_eq_zero_iff,
      v.toValuation.mem_maximalIdeal_iff]
    exact ha
  let f : O[X] := X ^ n - C aO
  have hf_res : (f.map (residue O)).eval 1 = 0 := by
    simp [f, haO_res]
  have hf'_res : (f.derivative.map (residue O)).eval 1 ≠ 0 := by
    have hder : f.derivative = C (n : O) * X ^ (n - 1) := by
      simp [f, derivative_X_pow]
    rw [hder]
    simpa using hn0
  obtain ⟨bO, ⟨hb_root, hb_res⟩, -⟩ :=
    hv.existsUnique_isRoot_and_residue_eq f 1 hf_res hf'_res
  have hb_sub_mem : bO - 1 ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, map_sub, map_one, hb_res, sub_self]
  have hb_pos : 0 < v ((bO : F) - 1) := v.toValuation.mem_maximalIdeal_iff.mp hb_sub_mem
  have hb_ne_zero : (bO : F) ≠ 0 := by
    have heq : (bO : F) = 1 + ((bO : F) - 1) := by ring
    rw [heq]
    exact one_add_ne_zero_of_pos_val v hb_pos
  let b : Fˣ := Units.mk0 (bO : F) hb_ne_zero
  refine ⟨b, hb_pos, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  have hpow : bO ^ n = aO := by
    have h0 : bO ^ n - aO = 0 := by simpa [f, IsRoot.def] using hb_root
    exact sub_eq_zero.mp h0
  exact congrArg Subtype.val hpow

end HenselianValuedFields

/-! ### 4. Unique `n`-th roots in `1 + 𝔪_D` (Lemma 2) -/

section UniqueNthRoots

private theorem ringChar_residueField_eq_of_comap_eq {F K : Type*} [Field F] [Field K]
    [Algebra F K] {OF : ValuationSubring F} {OK : ValuationSubring K}
    (hcomap : OK.comap (algebraMap F K) = OF) :
    ringChar (ResidueField OK) = ringChar (ResidueField OF) := by
  let ι : OF →+* OK :=
    { toFun := fun x ↦ ⟨algebraMap F K x.1, ValuationSubring.mem_comap.mp (hcomap.symm ▸ x.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
  have hloc : IsLocalHom ι :=
    ⟨fun x hx ↦ by
      rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢
      intro hx_max
      apply hx
      rw [← ValuationSubring.coe_mem_nonunits_iff] at hx_max ⊢
      change algebraMap F K x.1 ∈ OK.nonunits
      have hx_non : x.1 ∈ (OK.comap (algebraMap F K)).nonunits := hcomap ▸ hx_max
      rw [ValuationSubring.mem_nonunits_iff_or] at hx_non ⊢
      rcases hx_non with hx0 | hxinv
      · exact Or.inl (by rw [hx0, map_zero])
      · refine Or.inr fun hmem ↦ hxinv ?_
        rw [ValuationSubring.mem_comap, map_inv₀]
        exact hmem⟩
  let φ : ResidueField OF →+* ResidueField OK := IsLocalRing.ResidueField.map ι
  exact ringChar.eq_iff.mpr ((RingHom.charP_iff_charP φ (ringChar (ResidueField OF))).mp
    (ringChar.of_eq rfl))

private theorem val_pow_sub_add_pow_gt {D : Type*} [DivisionRing D]
    {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation D (WithTop Γ)) {t h : D}
    (ht0 : t ≠ 0) (ht_pos : 0 < v t) (hh_pos : 0 < v h) :
    ∀ k : ℕ, v t < v (h ^ (k + 2) - (t + h) ^ (k + 2)) := by
  have hvt_ne_top : v t ≠ ⊤ := addVal_ne_top_of_ne_zero v ht0
  have hv_th_pos : 0 ≤ v (t + h) := v.map_le_add ht_pos.le hh_pos.le
  have hv_pow_pos : ∀ m : ℕ, 1 ≤ m → 0 < v (h ^ m) := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨r, rfl⟩
    clear hm
    induction r with
    | zero => simpa using hh_pos
    | succ r ihr =>
      rw [pow_succ, v.map_mul]
      exact withTop_add_pos_of_nonneg_of_pos ihr.le hh_pos
  have hv_t_mul_pow : ∀ m : ℕ, 1 ≤ m → v t < v (t * h ^ m) := by
    intro m hm
    rw [v.map_mul]
    simpa only [add_zero] using withTop_add_lt_add_left_of_ne_top hvt_ne_top (hv_pow_pos m hm)
  intro k
  induction k with
  | zero =>
    have hexp : h ^ 2 - (t + h) ^ 2 = -(t * t + (t * h + h * t)) := by
      simp only [sq, add_mul, mul_add]
      abel
    rw [hexp, v.map_neg]
    refine v.map_lt_add ?_ (v.map_lt_add ?_ ?_)
    · rw [v.map_mul]
      simpa only [add_zero] using withTop_add_lt_add_left_of_ne_top hvt_ne_top ht_pos
    · simpa using hv_t_mul_pow 1 le_rfl
    · rw [v.map_mul, add_comm]
      simpa only [add_zero] using withTop_add_lt_add_left_of_ne_top hvt_ne_top hh_pos
  | succ k ih =>
    have hrec : h ^ (k + 3) - (t + h) ^ (k + 3) =
        (t + h) * (h ^ (k + 2) - (t + h) ^ (k + 2)) - t * h ^ (k + 2) := by
      have h1 : (t + h) ^ (k + 3) = (t + h) * (t + h) ^ (k + 2) := pow_succ' (t + h) (k + 2)
      have h2 : h ^ (k + 3) = h * h ^ (k + 2) := pow_succ' h (k + 2)
      rw [h1, h2, mul_sub, add_mul, add_mul]
      abel
    rw [hrec, sub_eq_add_neg]
    refine v.map_lt_add ?_ ?_
    · rw [v.map_mul]
      by_cases hth_top : v (t + h) = ⊤
      · rw [hth_top, WithTop.top_add]
        exact lt_top_iff_ne_top.mpr hvt_ne_top
      · calc v t
            = 0 + v t := (zero_add _).symm
          _ ≤ v (t + h) + v t := add_le_add_left hv_th_pos _
          _ < v (t + h) + v (h ^ (k + 2) - (t + h) ^ (k + 2)) :=
              withTop_add_lt_add_left_of_ne_top hth_top ih
    · rw [v.map_neg]
      exact hv_t_mul_pow (k + 2) (by omega)

/-- **Unique `n`-th roots in `1 + 𝔪_D`** over a finite-dimensional division `F`-algebra `D` whose
valuation restricts to a Henselian valuation on `F` with residue characteristic not dividing `n`:
for every `a ∈ oneAddMaximalSubgroup v`, there exists a unique `b ∈ oneAddMaximalSubgroup v` such
that `b ^ n = a`. -/
theorem existsUnique_pow_eq_mem_oneAddMaximalSubgroup
    {F : Type u} [Field F] {D : Type w} [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation D (WithTop Γ))
    (hhens : IsHenselianValuedField (restrictAddVal F v))
    {n : ℕ} (hn : ¬ (ringChar (ResidueField (centerValuationSubring F v)) ∣ n))
    {a : Dˣ} (ha : a ∈ oneAddMaximalSubgroup v) :
    ∃! b : Dˣ, b ∈ oneAddMaximalSubgroup v ∧ b ^ n = a := by
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    exact hn (dvd_zero _)
  -- Step 1: Existence in `K = F(a) ⊆ D`.
  let K : Subalgebra F D := Algebra.adjoin F {(a : D)}
  have hKcomm : IsMulCommutative K :=
    Algebra.isMulCommutative_adjoin F (Set.pairwise_singleton _ _)
  let _ := hKcomm
  let _ : Field K := subalgebraField F K
  have _ : FiniteDimensional F K :=
    FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
  have _ : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let vK : AddValuation K (WithTop Γ) := v.comap K.val.toRingHom
  have hvK_comap : vK.comap (algebraMap F K) = restrictAddVal F v := by
    ext c
    rfl
  have hK_hens : IsHenselianValuedField vK :=
    hhens.comap_algebraic vK hvK_comap
  have hOK_comap :
      vK.toValuation.valuationSubring.comap (algebraMap F K) = centerValuationSubring F v := by
    ext c
    rfl
  have hcharK : ringChar (ResidueField vK.toValuation.valuationSubring) =
      ringChar (ResidueField (centerValuationSubring F v)) :=
    ringChar_residueField_eq_of_comap_eq hOK_comap
  have hnK : ¬ (ringChar (ResidueField vK.toValuation.valuationSubring) ∣ n) :=
    hcharK ▸ hn
  let a_memK : (a : D) ∈ K := Algebra.subset_adjoin (Set.mem_singleton (a : D))
  have haK_ne_zero : (⟨(a : D), a_memK⟩ : K) ≠ 0 :=
    fun h0 ↦ a.ne_zero (congrArg Subtype.val h0)
  let aK : Kˣ := Units.mk0 ⟨(a : D), a_memK⟩ haK_ne_zero
  have haK_mem : aK ∈ oneAddMaximalSubgroup vK := by
    change 0 < v (((aK : K) : D) - 1)
    exact ha
  obtain ⟨bK, hbK_mem, hbK_pow⟩ := oneAddMaximalSubgroup_pow_surjective vK hK_hens hnK haK_mem
  let b : Dˣ := Units.map K.val.toMonoidHom bK
  have hb_mem : b ∈ oneAddMaximalSubgroup v := by
    change 0 < v (((bK : K) : D) - 1)
    exact hbK_mem
  have hb_pow : b ^ n = a := by
    apply Units.ext
    have h1 := congrArg (fun u : Kˣ ↦ ((u : K) : D)) hbK_pow
    simpa [b, aK] using h1
  refine ⟨b, ⟨hb_mem, hb_pow⟩, ?_⟩
  -- Step 2: Uniqueness in noncommutative `1 + 𝔪_D`.
  rintro b' ⟨hb'_mem, hb'_pow⟩
  by_contra hne
  obtain ⟨g, hg_pos, hg_eq⟩ := (mem_oneAddMaximalSubgroup_iff_exists v).mp hb'_mem
  obtain ⟨h, hh_pos, hh_eq⟩ := (mem_oneAddMaximalSubgroup_iff_exists v).mp hb_mem
  have hgh_ne : g ≠ h := by
    intro hgh
    apply hne
    apply Units.ext
    rw [hg_eq, hh_eq, hgh]
  let t : D := g - h
  have ht0 : t ≠ 0 := sub_ne_zero.mpr hgh_ne
  have hvt_ne_top : v t ≠ ⊤ := addVal_ne_top_of_ne_zero v ht0
  have ht_pos : 0 < v t := by
    change 0 < v (g - h)
    rw [sub_eq_add_neg]
    exact v.map_lt_add hg_pos (by rwa [v.map_neg])
  have hg_th : g = t + h := (sub_add_cancel g h).symm
  have hpow_eq : (1 + g) ^ n = (1 + h) ^ n := by
    have h1 : ((b' ^ n : Dˣ) : D) = (1 + g) ^ n := by rw [Units.val_pow_eq_pow_val, hg_eq]
    have h2 : ((b ^ n : Dˣ) : D) = (1 + h) ^ n := by rw [Units.val_pow_eq_pow_val, hh_eq]
    rw [← h1, ← h2, hb'_pow, hb_pow]
  have hexpand : ∀ x : D, (1 + x) ^ n =
      1 + n • x + ∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • x ^ j := fun x ↦ by
    rw [add_comm 1 x, (Commute.one_right x).add_pow,
      ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ n + 1),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, pow_zero, one_pow, mul_one, Nat.cast_one,
      Nat.choose_one_right, pow_one]
    have hcomm_nat : ∀ (m : ℕ) (y : D), y * (m : D) = m • y := fun m y ↦ by
      rw [nsmul_eq_mul, (Nat.commute_cast y m).eq]
    rw [hcomm_nat n x]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hcomm_nat (n.choose j) (x ^ j)
  have hnt_eq : n • t = ∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • (h ^ j - (t + h) ^ j) := by
    have heq := hpow_eq
    rw [hexpand g, hexpand h, hg_th] at heq
    have hcancel : n • (t + h) + ∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • (t + h) ^ j =
        (∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • h ^ j) + n • h := by
      have h1 : n • (t + h) + ∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • (t + h) ^ j =
          n • h + ∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • h ^ j := by
        simpa [add_assoc] using heq
      rwa [add_comm (n • h)] at h1
    have hsub : n • (t + h) - n • h =
        ∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • h ^ j -
          ∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • (t + h) ^ j :=
      sub_eq_sub_iff_add_eq_add.mpr hcancel
    rw [nsmul_add, add_sub_cancel_right, ← Finset.sum_sub_distrib] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nsmul_sub]
  have hrhs_gt : v t < v (∑ j ∈ Finset.Ico 2 (n + 1), n.choose j • (h ^ j - (t + h) ^ j)) := by
    refine v.map_lt_sum hvt_ne_top fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hterm_gt : v t < v (h ^ (k + 2) - (t + h) ^ (k + 2)) :=
      val_pow_sub_add_pow_gt v ht0 ht_pos hh_pos k
    rw [nsmul_eq_mul, v.map_mul]
    have hn_nonneg : 0 ≤ v (n.choose (k + 2) : D) := by
      change (n.choose (k + 2) : D) ∈ valuationSubringDiv v
      exact natCast_mem (valuationSubringDiv v) _
    by_cases hc_top : v (n.choose (k + 2) : D) = ⊤
    · rw [hc_top, WithTop.top_add]
      exact lt_top_iff_ne_top.mpr hvt_ne_top
    · calc v t
          = 0 + v t := (zero_add _).symm
        _ ≤ v (n.choose (k + 2) : D) + v t := add_le_add_left hn_nonneg _
        _ < v (n.choose (k + 2) : D) + v (h ^ (k + 2) - (t + h) ^ (k + 2)) :=
            withTop_add_lt_add_left_of_ne_top hc_top hterm_gt
  have hvn_zero : v (n : D) = 0 := by
    let OF := centerValuationSubring F v
    have hn_res_ne : residue OF (n : OF) ≠ 0 := by
      rw [map_natCast]
      intro h0
      exact hn ((ringChar.spec (ResidueField OF) n).mp h0)
    have hn_not_max : (n : OF) ∉ maximalIdeal OF := by
      rwa [← residue_eq_zero_iff]
    have hnot_pos : ¬ 0 < v (algebraMap F D ((n : OF) : F)) := by
      rwa [← mem_maximalIdeal_centerValuationSubring_iff]
    have hge : 0 ≤ v (algebraMap F D ((n : OF) : F)) := (n : OF).2
    have hvF : v (algebraMap F D ((n : OF) : F)) = 0 :=
      le_antisymm (not_lt.mp hnot_pos) hge
    simpa using hvF
  have hlhs_eq : v (n • t) = v t := by
    rw [nsmul_eq_mul, v.map_mul, hvn_zero, zero_add]
  rw [← hnt_eq, hlhs_eq] at hrhs_gt
  exact lt_irrefl _ hrhs_gt

/-- **Root uniqueness in `1 + 𝔪_D` for central division algebras of index `n`**: if `D` is a
central `F`-division algebra of index `n = TauCeti.Algebra.index F D`, `v` is a valuation on `D`
whose restriction to `F` is Henselian, and `¬ (char(F̅) ∣ n)`, then every element of
`1 + 𝔪_D` (`oneAddMaximalSubgroup v`) has a unique `n`-th root in `1 + 𝔪_D`. -/
theorem lemma2_unique_nth_root
    {F : Type u} [Field F] {D : Type w} [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D]
    {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation D (WithTop Γ))
    (hhens : IsHenselianValuedField (restrictAddVal F v))
    {n : ℕ} (hindex : TauCeti.Algebra.index F D = n)
    (hn : ¬ (ringChar (ResidueField (centerValuationSubring F v)) ∣ n))
    (a : Dˣ) (ha : a ∈ oneAddMaximalSubgroup v) :
    ∃! b : Dˣ, b ∈ oneAddMaximalSubgroup v ∧ b ^ n = a := by
  subst hindex
  exact existsUnique_pow_eq_mem_oneAddMaximalSubgroup v hhens hn ha

end UniqueNthRoots

end Papers.arxiv_2408_12711
