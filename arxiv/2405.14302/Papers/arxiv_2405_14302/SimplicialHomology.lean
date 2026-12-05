module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kerber and Florian Russold,
   "Graphcode: Learning from multiparameter persistent homology using graph neural networks",
   arXiv:2405.14302v1, https://arxiv.org/abs/2405.14302v1. Original paper copyright (c) 2024
   Michael Kerber and Florian Russold, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Simplicial Cycles, Boundaries, Homology, and Consistent Bases over $\mathbb{Z}_2$

Concrete unoriented simplicial `ZMod 2`-cycles, boundaries, homology quotients, subcomplex
inclusion maps, compatibility with `PreAbstractSimplicialComplex.zmodTwoHomologyFunctor`,
boundary-consistent cycle bases, and single-inclusion diagonalization under standard Lean axioms.

## Main declarations

* `zmodTwoCycleSubmodule`, `zmodTwoBoundarySubmodule`, `card_support_zmodTwoBoundaryCell`,
  `zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule`, `ZModTwoHomology`, `zmodTwoHomologyClass`,
  `zmodTwoHomologyClass_eq_iff`, `subsingleton_zmodTwoHomology_iff`,
  `finiteDimensional_zmodTwoHomology_of_finite`.
* `zmodTwoChainMap_injective`, `zmodTwoChainMap_mem_zmodTwoCycleSubmodule_iff`, `zmodTwoCycleMap`,
  `zmodTwoCycleMap_injective`, `zmodTwoHomologyMap`, `zmodTwoHomologyEquivFunctorObj`,
  `zmodTwoHomologyMap_equivFunctorObj`.
* `IsConsistentCycleBasis`, `exists_isConsistentCycleBasis`, `consistentHomologyBasis`,
  `zmodTwoHomologyMap_consistentHomologyBasis_repr`, `exists_diagonal_consistentCycleBasis_of_le`.

## Source correspondence

* `arXiv:2405.14302v1`: Section 2 (`\label{sec:persistent_homology}`, lines 225–235, 272–305) and
  Appendix A (`\label{app:basic_topology}`, lines 675–730).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14302

open PreAbstractSimplicialComplex CategoryTheory

universe u

section Homology

variable {V : Type u}

/-- Submodule `Z_p(K)` of degree-`p` `ZMod 2`-cycles in `K`: all `0`-chains when `p = 0`, and
`LinearMap.ker (K.zmodTwoBoundary q)` when `p = q + 1`. -/
noncomputable def zmodTwoCycleSubmodule (K : PreAbstractSimplicialComplex V) :
    ∀ p : ℕ, Submodule (ZMod 2) (K.ZModTwoChain p)
  | 0 => ⊤
  | q + 1 => LinearMap.ker (K.zmodTwoBoundary q)

lemma zmodTwoCycleSubmodule_def (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    zmodTwoCycleSubmodule K p =
      match p with | 0 => ⊤ | q + 1 => LinearMap.ker (K.zmodTwoBoundary q) := by
  cases p <;> rfl

@[simp, grind =] lemma zmodTwoCycleSubmodule_zero (K : PreAbstractSimplicialComplex V) :
    zmodTwoCycleSubmodule K 0 = ⊤ := rfl
@[simp, grind =] lemma zmodTwoCycleSubmodule_succ (K : PreAbstractSimplicialComplex V) (q : ℕ) :
    zmodTwoCycleSubmodule K (q + 1) = LinearMap.ker (K.zmodTwoBoundary q) := rfl

lemma mem_zmodTwoCycleSubmodule_succ {K : PreAbstractSimplicialComplex V} {q : ℕ}
    {c : K.ZModTwoChain (q + 1)} :
    c ∈ zmodTwoCycleSubmodule K (q + 1) ↔ K.zmodTwoBoundary q c = 0 := Iff.rfl

/-- Submodule `B_p(K)` of degree-`p` `ZMod 2`-boundaries in `K`, defined as the range of
`K.zmodTwoBoundary p`. -/
noncomputable def zmodTwoBoundarySubmodule (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    Submodule (ZMod 2) (K.ZModTwoChain p) :=
  LinearMap.range (K.zmodTwoBoundary p)

lemma zmodTwoBoundarySubmodule_def (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    zmodTwoBoundarySubmodule K p = LinearMap.range (K.zmodTwoBoundary p) := rfl

@[simp, grind =] lemma mem_zmodTwoBoundarySubmodule_iff {K : PreAbstractSimplicialComplex V}
    {p : ℕ} {c : K.ZModTwoChain p} :
    c ∈ zmodTwoBoundarySubmodule K p ↔
      ∃ d : K.ZModTwoChain (p + 1), K.zmodTwoBoundary p d = c := Iff.rfl

/-- Every degree-`p` `ZMod 2`-boundary is a `ZMod 2`-cycle: `B_p(K) ≤ Z_p(K)`. -/
theorem zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule (K : PreAbstractSimplicialComplex V)
    (p : ℕ) : zmodTwoBoundarySubmodule K p ≤ zmodTwoCycleSubmodule K p := by
  cases p with
  | zero => exact le_top
  | succ q =>
    rw [zmodTwoBoundarySubmodule_def, zmodTwoCycleSubmodule_succ, LinearMap.range_le_ker_iff]
    exact K.zmodTwoBoundary_comp_zmodTwoBoundary q

/-- Every `(q + 1)`-simplex `σ` has exactly `q + 2` codimension-one facets, so the support of
`K.zmodTwoBoundaryCell σ` has cardinality `q + 2`. -/
theorem card_support_zmodTwoBoundaryCell {K : PreAbstractSimplicialComplex V} {q : ℕ}
    (σ : K.Simplex (q + 1)) : (K.zmodTwoBoundaryCell σ).support.card = q + 2 := by
  classical
  have hsupp : (K.zmodTwoBoundaryCell σ).support =
      σ.1.attach.image (fun v ↦ Simplex.eraseVertex σ v.2) := by
    ext τ
    simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · have hsub : τ.1 ⊆ σ.1 := by
        by_contra hn; exact hne (K.zmodTwoBoundaryCell_apply_of_not_subset hn)
      have hcard : (σ.1 \ τ.1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, σ.2.2, τ.2.2]; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      rcases Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v) with ⟨hvσ, hvτ⟩
      refine ⟨v, hvσ, Subtype.ext (Finset.ext fun x ↦ ?_)⟩
      simp only [Simplex.coe_eraseVertex, Finset.mem_erase]
      refine ⟨fun ⟨hne', hxσ⟩ ↦ ?_, fun hxτ ↦ ⟨fun hxv ↦ hvτ (hxv ▸ hxτ), hsub hxτ⟩⟩
      by_contra hxτ
      exact hne' (Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩))
    · rintro ⟨v, hv, rfl⟩
      rw [K.zmodTwoBoundaryCell_apply_of_subset (Finset.erase_subset v σ.1)]; decide
  have hinj : Set.InjOn (fun v : σ.1 ↦ Simplex.eraseVertex σ v.2) (σ.1.attach : Set σ.1) := by
    rintro ⟨u, _⟩ _ ⟨w, _⟩ _ heq
    have hsub : σ.1.erase u = σ.1.erase w := congrArg Subtype.val heq
    have hunot : u ∉ σ.1.erase w := hsub ▸ Finset.notMem_erase u σ.1
    rw [Finset.mem_erase] at hunot; exact Subtype.ext (by tauto)
  rw [hsupp, Finset.card_image_of_injOn hinj, Finset.card_attach, σ.2.2]

/-- Concrete degree-`p` unoriented simplicial homology module `H_p(K; ZMod 2) = Z_p(K) ⧸ B_p(K)`
of `K` over `ZMod 2`. -/
abbrev ZModTwoHomology (K : PreAbstractSimplicialComplex V) (p : ℕ) : Type u :=
  ↥(zmodTwoCycleSubmodule K p) ⧸
    (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype

/-- Homology class `[α]_K : ZModTwoHomology K p` of a `p`-cycle `α ∈ Z_p(K)`. -/
noncomputable def zmodTwoHomologyClass (K : PreAbstractSimplicialComplex V) {p : ℕ}
    (α : zmodTwoCycleSubmodule K p) : ZModTwoHomology K p :=
  Submodule.Quotient.mk α

lemma zmodTwoHomologyClass_def (K : PreAbstractSimplicialComplex V) {p : ℕ}
    (α : zmodTwoCycleSubmodule K p) : zmodTwoHomologyClass K α = Submodule.Quotient.mk α := rfl
@[simp, grind =] lemma zmodTwoHomologyClass_zero (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    zmodTwoHomologyClass K (0 : zmodTwoCycleSubmodule K p) = 0 := rfl
@[simp, grind =] lemma zmodTwoHomologyClass_add (K : PreAbstractSimplicialComplex V) {p : ℕ}
    (α β : zmodTwoCycleSubmodule K p) :
    zmodTwoHomologyClass K (α + β) = zmodTwoHomologyClass K α + zmodTwoHomologyClass K β := rfl
@[simp, grind =] lemma zmodTwoHomologyClass_smul (K : PreAbstractSimplicialComplex V) {p : ℕ}
    (a : ZMod 2) (α : zmodTwoCycleSubmodule K p) :
    zmodTwoHomologyClass K (a • α) = a • zmodTwoHomologyClass K α := rfl

/-- The homology class projection `zmodTwoHomologyClass K` is surjective. -/
theorem zmodTwoHomologyClass_surjective (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    Function.Surjective (zmodTwoHomologyClass K (p := p)) := Submodule.mkQ_surjective _

/-- A `p`-cycle `α` represents `0` in `ZModTwoHomology K p` iff its chain is a `p`-boundary. -/
@[simp, grind =] theorem zmodTwoHomologyClass_eq_zero_iff (K : PreAbstractSimplicialComplex V)
    {p : ℕ} (α : zmodTwoCycleSubmodule K p) :
    zmodTwoHomologyClass K α = 0 ↔ (α : K.ZModTwoChain p) ∈ zmodTwoBoundarySubmodule K p :=
  Submodule.Quotient.mk_eq_zero _

/-- Two `p`-cycles `α, α'` represent the same homology class `[α]_K = [α']_K` iff
`α + α' ∈ B_p(K)` over `ZMod 2`. -/
theorem zmodTwoHomologyClass_eq_iff (K : PreAbstractSimplicialComplex V) {p : ℕ}
    (α α' : zmodTwoCycleSubmodule K p) :
    zmodTwoHomologyClass K α = zmodTwoHomologyClass K α' ↔
      (α : K.ZModTwoChain p) + (α' : K.ZModTwoChain p) ∈ zmodTwoBoundarySubmodule K p := by
  rw [zmodTwoHomologyClass_def, zmodTwoHomologyClass_def, Submodule.Quotient.eq]
  change (α : K.ZModTwoChain p) - (α' : K.ZModTwoChain p) ∈ zmodTwoBoundarySubmodule K p ↔ _
  have hneg : -(α' : K.ZModTwoChain p) = (α' : K.ZModTwoChain p) := by ext σ; simp [CharTwo.neg_eq]
  rw [sub_eq_add_neg, hneg]

/-- `ZModTwoHomology K p` is trivial (`Subsingleton`) iff `B_p(K) = Z_p(K)`. -/
theorem subsingleton_zmodTwoHomology_iff (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    Subsingleton (ZModTwoHomology K p) ↔
      zmodTwoBoundarySubmodule K p = zmodTwoCycleSubmodule K p := by
  refine ⟨fun _ ↦ le_antisymm (zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule K p) fun c hc ↦
    (zmodTwoHomologyClass_eq_zero_iff K ⟨c, hc⟩).mp (Subsingleton.elim _ _),
    fun hEq ↦ ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨α, rfl⟩ := zmodTwoHomologyClass_surjective K p x
  obtain ⟨β, rfl⟩ := zmodTwoHomologyClass_surjective K p y
  rw [(zmodTwoHomologyClass_eq_zero_iff K α).mpr (hEq.symm ▸ α.2),
    (zmodTwoHomologyClass_eq_zero_iff K β).mpr (hEq.symm ▸ β.2)]

/-- Finite-face complexes have finite-dimensional cycle spaces `zmodTwoCycleSubmodule K p`. -/
theorem finiteDimensional_zmodTwoCycleSubmodule_of_finite {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (p : ℕ) : FiniteDimensional (ZMod 2) (zmodTwoCycleSubmodule K p) := by
  have : Finite (K.Simplex p) := PreAbstractSimplicialComplex.finite_simplex_of_finite hK p
  infer_instance

/-- Finite-face complexes have finite-dimensional homology `ZModTwoHomology K p`. -/
theorem finiteDimensional_zmodTwoHomology_of_finite {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (p : ℕ) : FiniteDimensional (ZMod 2) (ZModTwoHomology K p) := by
  have := finiteDimensional_zmodTwoCycleSubmodule_of_finite hK p; infer_instance

end Homology

section SubcomplexInclusions

variable {V : Type u}

/-- For any subcomplex inclusion `h : L ≤ K`, the induced chain map `zmodTwoChainMap h p` is
injective. -/
theorem zmodTwoChainMap_injective {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (p : ℕ) :
    Function.Injective (zmodTwoChainMap h p) :=
  fun _ _ hEq ↦ Finsupp.mapDomain_injective (Simplex.mapOfLE_injective h) hEq

/-- `zmodTwoChainMap h p` maps degree-`p` cycles of `L` into degree-`p` cycles of `K`. -/
theorem zmodTwoChainMap_mem_zmodTwoCycleSubmodule {L K : PreAbstractSimplicialComplex V}
    (h : L ≤ K) {p : ℕ} {c : L.ZModTwoChain p} (hc : c ∈ zmodTwoCycleSubmodule L p) :
    zmodTwoChainMap h p c ∈ zmodTwoCycleSubmodule K p := by
  cases p with
  | zero => exact Submodule.mem_top
  | succ q =>
    rw [mem_zmodTwoCycleSubmodule_succ] at hc ⊢
    simpa [LinearMap.comp_apply, hc] using
      LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap h q) c

/-- A chain `c : L.ZModTwoChain p` is a cycle of `L` iff `zmodTwoChainMap h p c` is a cycle of `K`.
-/
@[simp, grind =] theorem zmodTwoChainMap_mem_zmodTwoCycleSubmodule_iff
    {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {p : ℕ} {c : L.ZModTwoChain p} :
    zmodTwoChainMap h p c ∈ zmodTwoCycleSubmodule K p ↔ c ∈ zmodTwoCycleSubmodule L p := by
  refine ⟨fun hc ↦ ?_, zmodTwoChainMap_mem_zmodTwoCycleSubmodule h⟩
  cases p with
  | zero => exact Submodule.mem_top
  | succ q =>
    rw [mem_zmodTwoCycleSubmodule_succ] at hc ⊢; apply zmodTwoChainMap_injective h q
    simpa [LinearMap.comp_apply, hc] using
      (LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap h q) c).symm

/-- `zmodTwoChainMap h p` maps degree-`p` boundaries of `L` into degree-`p` boundaries of `K`. -/
theorem zmodTwoChainMap_mem_zmodTwoBoundarySubmodule {L K : PreAbstractSimplicialComplex V}
    (h : L ≤ K) {p : ℕ} {c : L.ZModTwoChain p} (hc : c ∈ zmodTwoBoundarySubmodule L p) :
    zmodTwoChainMap h p c ∈ zmodTwoBoundarySubmodule K p := by
  rcases mem_zmodTwoBoundarySubmodule_iff.mp hc with ⟨d, rfl⟩
  exact mem_zmodTwoBoundarySubmodule_iff.mpr ⟨zmodTwoChainMap h (p + 1) d, by
    simpa [LinearMap.comp_apply] using
      LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap h p) d⟩

/-- Induced `ZMod 2`-linear map on `p`-cycles `Z_p(L) →ₗ[ZMod 2] Z_p(K)` for `h : L ≤ K`. -/
noncomputable def zmodTwoCycleMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (p : ℕ) :
    zmodTwoCycleSubmodule L p →ₗ[ZMod 2] zmodTwoCycleSubmodule K p :=
  ((zmodTwoChainMap h p).comp (zmodTwoCycleSubmodule L p).subtype).codRestrict
    (zmodTwoCycleSubmodule K p) fun α ↦ zmodTwoChainMap_mem_zmodTwoCycleSubmodule h α.2

lemma zmodTwoCycleMap_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (p : ℕ) :
    zmodTwoCycleMap h p =
      ((zmodTwoChainMap h p).comp (zmodTwoCycleSubmodule L p).subtype).codRestrict
        (zmodTwoCycleSubmodule K p) fun α ↦ zmodTwoChainMap_mem_zmodTwoCycleSubmodule h α.2 := rfl

@[simp, grind =] lemma coe_zmodTwoCycleMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (p : ℕ) (α : zmodTwoCycleSubmodule L p) :
    ((zmodTwoCycleMap h p α : zmodTwoCycleSubmodule K p) : K.ZModTwoChain p) =
      zmodTwoChainMap h p α := rfl

/-- `zmodTwoCycleMap h p` is injective for every subcomplex inclusion `h : L ≤ K`. -/
theorem zmodTwoCycleMap_injective {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (p : ℕ) :
    Function.Injective (zmodTwoCycleMap h p) :=
  fun _ _ hEq ↦ Subtype.ext (zmodTwoChainMap_injective h p (congrArg Subtype.val hEq))

@[simp] lemma zmodTwoCycleMap_id (L : PreAbstractSimplicialComplex V) (p : ℕ) :
    zmodTwoCycleMap (le_refl L) p = LinearMap.id := by ext α σ; simp [zmodTwoChainMap_id]
@[simp] lemma zmodTwoCycleMap_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (p : ℕ) :
    (zmodTwoCycleMap h₂₃ p).comp (zmodTwoCycleMap h₁₂ p) = zmodTwoCycleMap (h₁₂.trans h₂₃) p := by
  ext α σ; exact congrArg (fun f : L₃.ZModTwoChain p ↦ f σ)
    (LinearMap.congr_fun (zmodTwoChainMap_comp h₁₂ h₂₃ p) α)

/-- Induced `ZMod 2`-linear map on homology `ZModTwoHomology L p →ₗ[ZMod 2] ZModTwoHomology K p`. -/
noncomputable def zmodTwoHomologyMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (p : ℕ) :
    ZModTwoHomology L p →ₗ[ZMod 2] ZModTwoHomology K p :=
  Submodule.mapQ _ _ (zmodTwoCycleMap h p) fun _ hα ↦
    zmodTwoChainMap_mem_zmodTwoBoundarySubmodule h hα

lemma zmodTwoHomologyMap_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (p : ℕ) :
    zmodTwoHomologyMap h p =
      Submodule.mapQ _ _ (zmodTwoCycleMap h p) fun _ hα ↦
        zmodTwoChainMap_mem_zmodTwoBoundarySubmodule h hα := rfl

@[simp, grind =] lemma zmodTwoHomologyMap_class {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (p : ℕ) (α : zmodTwoCycleSubmodule L p) :
    zmodTwoHomologyMap h p (zmodTwoHomologyClass L α) =
      zmodTwoHomologyClass K (zmodTwoCycleMap h p α) := rfl

@[simp] lemma zmodTwoHomologyMap_id (L : PreAbstractSimplicialComplex V) (p : ℕ) :
    zmodTwoHomologyMap (le_refl L) p = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨α, rfl⟩ := zmodTwoHomologyClass_surjective L p x; simp

@[simp] lemma zmodTwoHomologyMap_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (p : ℕ) :
    (zmodTwoHomologyMap h₂₃ p).comp (zmodTwoHomologyMap h₁₂ p) =
      zmodTwoHomologyMap (h₁₂.trans h₂₃) p := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨α, rfl⟩ := zmodTwoHomologyClass_surjective L₁ p x
  simp [← LinearMap.comp_apply (zmodTwoCycleMap h₂₃ p) (zmodTwoCycleMap h₁₂ p)]

lemma ker_sc_g_eq_zmodTwoCycleSubmodule (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    LinearMap.ker (K.zmodTwoChainComplex.sc p).g.hom = zmodTwoCycleSubmodule K p := by
  cases p with
  | zero =>
    have hg0 : (K.zmodTwoChainComplex.sc 0).g = 0 :=
      K.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
    ext x
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ congrArg (fun f : (K.zmodTwoChainComplex.sc 0).X₂ ⟶ _ ↦ f.hom x) hg0⟩
  | succ q =>
    have hEq : ∀ j, j = q → LinearMap.ker (K.zmodTwoChainComplex.d (q + 1) j).hom =
        zmodTwoCycleSubmodule K (q + 1) := by
      rintro _ rfl; ext x
      simp only [LinearMap.mem_ker, zmodTwoChainComplex_d, zmodTwoCycleSubmodule_succ]; rfl
    exact hEq _ ((ComplexShape.down ℕ).next_eq' (by simp))

lemma range_sc_f_eq_zmodTwoBoundarySubmodule (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    LinearMap.range (K.zmodTwoChainComplex.sc p).f.hom = zmodTwoBoundarySubmodule K p := by
  have hEq : ∀ i, i = p + 1 →
      LinearMap.range (K.zmodTwoChainComplex.d i p).hom = zmodTwoBoundarySubmodule K p := by
    rintro _ rfl; ext x; simp only [LinearMap.mem_range, zmodTwoChainComplex_d]; rfl
  exact hEq _ ((ComplexShape.down ℕ).prev_eq' (by simp))

/-- Canonical `ZMod 2`-linear equivalence between concrete simplicial homology `ZModTwoHomology K p`
and the categorical homology object `(zmodTwoHomologyFunctor V p).obj K`. -/
noncomputable def zmodTwoHomologyEquivFunctorObj (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    ZModTwoHomology K p ≃ₗ[ZMod 2] (zmodTwoHomologyFunctor V p).obj K :=
  let S := K.zmodTwoChainComplex.sc p
  let eK : LinearMap.ker S.g.hom ≃ₗ[ZMod 2] zmodTwoCycleSubmodule K p :=
    LinearEquiv.ofEq _ _ (ker_sc_g_eq_zmodTwoCycleSubmodule K p)
  let eQ : S.moduleCatLeftHomologyData.H ≃ₗ[ZMod 2] ZModTwoHomology K p :=
    Submodule.Quotient.equiv (LinearMap.range S.moduleCatToCycles)
      ((zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype) eK (by
        ext ⟨y, hy⟩
        simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
          Submodule.coe_subtype]
        refine ⟨fun ⟨_, ⟨w, rfl⟩, hxy⟩ ↦ ?_, fun hyB ↦ ?_⟩
        · rw [← range_sc_f_eq_zmodTwoBoundarySubmodule K p]; exact ⟨w, congrArg Subtype.val hxy⟩
        · rw [← range_sc_f_eq_zmodTwoBoundarySubmodule K p] at hyB
          rcases hyB with ⟨w, rfl⟩; exact ⟨S.moduleCatToCycles w, ⟨w, rfl⟩, rfl⟩)
  (S.moduleCatHomologyIso.toLinearEquiv.trans eQ).symm

private lemma zmodTwoHomologyEquivFunctorObj_class (K : PreAbstractSimplicialComplex V) {p : ℕ}
    (α : zmodTwoCycleSubmodule K p) :
    zmodTwoHomologyEquivFunctorObj K p (zmodTwoHomologyClass K α) =
      (K.zmodTwoChainComplex.homologyπ p).hom
        ((K.zmodTwoChainComplex.sc p).moduleCatCyclesIso.inv
          (⟨α.1, (ker_sc_g_eq_zmodTwoCycleSubmodule K p).symm ▸ α.2⟩ :
            (K.zmodTwoChainComplex.sc p).moduleCatLeftHomologyData.K)) :=
  ((K.zmodTwoChainComplex.sc p).moduleCatCyclesIso_inv_π_apply
    ⟨α.1, (ker_sc_g_eq_zmodTwoCycleSubmodule K p).symm ▸ α.2⟩).symm

/-- Naturality of `zmodTwoHomologyEquivFunctorObj`: under `h : L ≤ K`, the categorical homology
map `(zmodTwoHomologyFunctor V p).map (homOfLE h)` corresponds to `zmodTwoHomologyMap h p`. -/
theorem zmodTwoHomologyMap_equivFunctorObj {L K : PreAbstractSimplicialComplex V}
    (h : L ≤ K) (p : ℕ) (x : ZModTwoHomology L p) :
    ((zmodTwoHomologyFunctor V p).map (homOfLE h)).hom
        (zmodTwoHomologyEquivFunctorObj L p x) =
      zmodTwoHomologyEquivFunctorObj K p (zmodTwoHomologyMap h p x) := by
  obtain ⟨α, rfl⟩ := zmodTwoHomologyClass_surjective L p x
  rw [zmodTwoHomologyMap_class, zmodTwoHomologyEquivFunctorObj_class,
    zmodTwoHomologyEquivFunctorObj_class, zmodTwoHomologyFunctor_map]
  let φ := zmodTwoChainComplexMap h
  let SL := L.zmodTwoChainComplex.sc p; let SK := K.zmodTwoChainComplex.sc p
  let yL : SL.moduleCatLeftHomologyData.K :=
    ⟨α.1, (ker_sc_g_eq_zmodTwoCycleSubmodule L p).symm ▸ α.2⟩
  let yK : SK.moduleCatLeftHomologyData.K :=
    ⟨(zmodTwoCycleMap h p α).1,
      (ker_sc_g_eq_zmodTwoCycleSubmodule K p).symm ▸ (zmodTwoCycleMap h p α).2⟩
  have hnat := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality φ p))
    (SL.moduleCatCyclesIso.inv yL)
  change ((L.zmodTwoChainComplex.homologyπ p ≫ HomologicalComplex.homologyMap φ p).hom)
      (SL.moduleCatCyclesIso.inv yL) =
    (K.zmodTwoChainComplex.homologyπ p).hom (SK.moduleCatCyclesIso.inv yK)
  rw [hnat]
  change (K.zmodTwoChainComplex.homologyπ p).hom
      ((HomologicalComplex.cyclesMap φ p).hom (SL.moduleCatCyclesIso.inv yL)) =
    (K.zmodTwoChainComplex.homologyπ p).hom (SK.moduleCatCyclesIso.inv yK)
  congr 1; apply (ModuleCat.mono_iff_injective (K.zmodTwoChainComplex.iCycles p)).mp inferInstance
  have hcyc := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i φ p)) (SL.moduleCatCyclesIso.inv yL)
  have hiL := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom SL.moduleCatCyclesIso_inv_iCycles) yL
  have hiK := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom SK.moduleCatCyclesIso_inv_iCycles) yK
  change ((HomologicalComplex.cyclesMap φ p ≫ K.zmodTwoChainComplex.iCycles p).hom)
      (SL.moduleCatCyclesIso.inv yL) = ((SK.moduleCatCyclesIso.inv ≫ SK.iCycles).hom) yK
  rw [hcyc, hiK]
  change (φ.f p).hom (((SL.moduleCatCyclesIso.inv ≫ SL.iCycles).hom) yL) =
    SK.moduleCatLeftHomologyData.i.hom yK
  rw [hiL]; rfl

end SubcomplexInclusions

section ConsistentBases

variable {V : Type u}

/-- A basis `b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)` of `Z_p(K)` is
(boundary-)consistent with respect to `S : Set ι` if the subset `{b i | i ∈ S}` spans the
boundary submodule `B_p(K)` inside `Z_p(K)`. -/
def IsConsistentCycleBasis (K : PreAbstractSimplicialComplex V) (p : ℕ) {ι : Type*}
    (b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)) (S : Set ι) : Prop :=
  Submodule.span (ZMod 2) ((fun i : S ↦ b i) '' Set.univ) =
    (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype

lemma isConsistentCycleBasis_def (K : PreAbstractSimplicialComplex V) (p : ℕ) {ι : Type*}
    (b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)) (S : Set ι) :
    IsConsistentCycleBasis K p b S ↔
      Submodule.span (ZMod 2) ((fun i : S ↦ b i) '' Set.univ) =
        (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype := Iff.rfl

/-- Characterization of `IsConsistentCycleBasis` via ambient chain-space spans. -/
theorem isConsistentCycleBasis_iff_span_chain (K : PreAbstractSimplicialComplex V) (p : ℕ)
    {ι : Type*} (b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)) (S : Set ι) :
    IsConsistentCycleBasis K p b S ↔
      Submodule.span (ZMod 2) (Set.range fun i : S ↦ (b i : K.ZModTwoChain p)) =
        zmodTwoBoundarySubmodule K p := by
  rw [isConsistentCycleBasis_def]
  have hinj := (zmodTwoCycleSubmodule K p).injective_subtype
  rw [← (Submodule.map_injective_of_injective hinj).eq_iff, Submodule.map_span,
    Submodule.map_comap_eq_of_le]
  · simp only [Set.image_univ, ← Set.range_comp, Submodule.coe_subtype, Function.comp_def]
  · rw [Submodule.range_subtype]; exact zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule K p

/-- Every precomplex `K` and degree `p` admits a boundary-consistent cycle basis `(b, S)`. -/
theorem exists_isConsistentCycleBasis (K : PreAbstractSimplicialComplex V) (p : ℕ) :
    ∃ (ι : Type u) (b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)) (S : Set ι),
      IsConsistentCycleBasis K p b S := by
  classical
  let P := (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype
  let bP := Module.Basis.ofVectorSpace (ZMod 2) P
  let bQ := Module.Basis.ofVectorSpace (ZMod 2) (↥(zmodTwoCycleSubmodule K p) ⧸ P)
  let b := Module.Basis.sumQuot bP bQ
  refine ⟨_, b, Set.range Sum.inl, (isConsistentCycleBasis_def K p b _).mpr (le_antisymm ?_ ?_)⟩
  · rw [Submodule.span_le]; rintro _ ⟨⟨_, j, rfl⟩, -, rfl⟩
    change b (Sum.inl j) ∈ P; rw [Module.Basis.sumQuot_inl]; exact (bP j).2
  · intro x hx
    have hmap : x ∈ (Submodule.span (ZMod 2) (Set.range bP)).map P.subtype :=
      ⟨⟨x, hx⟩, bP.span_eq.symm ▸ Submodule.mem_top, rfl⟩
    rw [Submodule.map_span] at hmap
    refine (Submodule.span_mono ?_) hmap
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨Sum.inl j, j, rfl⟩, Set.mem_univ _, Module.Basis.sumQuot_inl bP bQ j⟩

lemma mem_span_basis_subset_iff {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {ι : Type*} (b : Module.Basis ι (ZMod 2) W) (S : Set ι) (x : W) :
    x ∈ Submodule.span (ZMod 2) ((fun i : S ↦ b i) '' Set.univ) ↔
      ∀ j : ι, j ∉ S → b.repr x j = 0 := by
  classical
  let proj : W →ₗ[ZMod 2] ({j : ι // j ∉ S} →₀ ZMod 2) :=
    (Finsupp.lsubtypeDomain Sᶜ).comp b.repr.toLinearMap
  have hker : ∀ y, (∀ j, j ∉ S → b.repr y j = 0) ↔ y ∈ LinearMap.ker proj := fun y ↦ by
    simp only [LinearMap.mem_ker, proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.lsubtypeDomain_apply, Finsupp.ext_iff, Finsupp.subtypeDomain_apply,
      Finsupp.zero_apply, Subtype.forall, Set.mem_compl_iff]
  refine ⟨fun hx ↦ ?_, fun hzero ↦ ?_⟩
  · rw [hker]
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ LinearMap.ker proj) ?_ (map_zero proj)
      (fun _ _ _ _ hy hz ↦ Submodule.add_mem _ hy hz)
      (fun a _ _ hy ↦ Submodule.smul_mem _ a hy) hx
    rintro _ ⟨⟨i, hiS⟩, -, rfl⟩; rw [← hker]; intro j hjS
    simp [b.repr_self, show i ≠ j from fun hEq ↦ hjS (hEq ▸ hiS)]
  · rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkS : k ∈ S := by
      by_contra hkNotS; exact (Finsupp.mem_support_iff.mp hk) (hzero k hkNotS)
    exact Submodule.smul_mem _ (b.repr x k) (Submodule.subset_span ⟨⟨k, hkS⟩, Set.mem_univ _, rfl⟩)

lemma consistentHomologyBasis_linearIndependent {K : PreAbstractSimplicialComplex V} {p : ℕ}
    {ι : Type*} {b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)} {S : Set ι}
    (hb : IsConsistentCycleBasis K p b S) :
    LinearIndependent (ZMod 2) (fun i : {i : ι // i ∉ S} ↦ zmodTwoHomologyClass K (b i.1)) := by
  classical
  let P := (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype
  rw [linearIndependent_iff]; intro l hl
  have hmk : P.mkQ (∑ i ∈ l.support, l i • b i.1) = 0 := by
    rw [map_sum]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, zmodTwoHomologyClass_def, map_smul]
      using hl
  have hmem : (∑ i ∈ l.support, l i • b i.1) ∈
      Submodule.span (ZMod 2) ((fun s : S ↦ b s) '' Set.univ) :=
    (isConsistentCycleBasis_def K p b S).mp hb ▸ (Submodule.Quotient.mk_eq_zero P).mp hmk
  ext j
  have h0 := (mem_span_basis_subset_iff b S _).mp hmem j.1 j.2
  rw [map_sum, Finsupp.finsetSum_apply] at h0
  have hsum : (∑ i ∈ l.support, (b.repr (l i • b i.1)) j.1) = l j := by
    simp only [map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul]
    by_cases hj : j ∈ l.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [show i.1 ≠ j.1 from fun hEq ↦ hij (Subtype.ext hEq)]
      · exact fun h ↦ (h hj).elim
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hj]
      intro i hi; simp [show i.1 ≠ j.1 from fun hEq ↦ hj (Subtype.ext hEq ▸ hi)]
  rw [Finsupp.zero_apply, ← hsum]; exact h0

lemma consistentHomologyBasis_top_le_span {K : PreAbstractSimplicialComplex V} {p : ℕ}
    {ι : Type*} {b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)} {S : Set ι}
    (hb : IsConsistentCycleBasis K p b S) :
    ⊤ ≤ Submodule.span (ZMod 2)
      (Set.range fun i : {i : ι // i ∉ S} ↦ zmodTwoHomologyClass K (b i.1)) := by
  classical
  let P := (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype
  rintro x -; obtain ⟨α, rfl⟩ := zmodTwoHomologyClass_surjective K p x
  have hα : α = ∑ k ∈ (b.repr α).support, b.repr α k • b k := by
    have hlc := (b.linearCombination_repr α).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hlc
  rw [hα, zmodTwoHomologyClass_def, ← P.mkQ_apply, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_; rw [map_smul]
  by_cases hk : k ∈ S
  · have hbP : b k ∈ (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype :=
      (isConsistentCycleBasis_def K p b S).mp hb ▸ Submodule.subset_span ⟨⟨k, hk⟩, trivial, rfl⟩
    rw [P.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hbP, smul_zero]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)

/-- A boundary-consistent cycle basis `(b, S)` of `Z_p(K)` induces a basis of `ZModTwoHomology K p`
indexed by `{i : ι // i ∉ S}` sending `i` to `[b i]_K`. -/
noncomputable def consistentHomologyBasis {K : PreAbstractSimplicialComplex V} {p : ℕ}
    {ι : Type*} {b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)} {S : Set ι}
    (hb : IsConsistentCycleBasis K p b S) :
    Module.Basis {i : ι // i ∉ S} (ZMod 2) (ZModTwoHomology K p) :=
  Module.Basis.mk (consistentHomologyBasis_linearIndependent hb)
    (consistentHomologyBasis_top_le_span hb)

/-- Evaluation of `consistentHomologyBasis hb` at an index `i ∉ S`. -/
@[simp] theorem consistentHomologyBasis_apply {K : PreAbstractSimplicialComplex V} {p : ℕ}
    {ι : Type*} {b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)} {S : Set ι}
    (hb : IsConsistentCycleBasis K p b S) (i : {i : ι // i ∉ S}) :
    consistentHomologyBasis hb i = zmodTwoHomologyClass K (b i.1) :=
  Module.Basis.mk_apply _ _ i

/-- Coordinate of a homology class `[α]` in `consistentHomologyBasis hb` equals `b.repr α j.1`. -/
@[simp] theorem consistentHomologyBasis_repr_class {K : PreAbstractSimplicialComplex V} {p : ℕ}
    {ι : Type*} {b : Module.Basis ι (ZMod 2) (zmodTwoCycleSubmodule K p)} {S : Set ι}
    (hb : IsConsistentCycleBasis K p b S) (α : zmodTwoCycleSubmodule K p)
    (j : {j : ι // j ∉ S}) :
    (consistentHomologyBasis hb).repr (zmodTwoHomologyClass K α) j = b.repr α j.1 := by
  classical
  let P := (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype
  have hlin : ((consistentHomologyBasis hb).coord j).comp P.mkQ = b.coord j.1 := by
    refine b.ext fun k ↦ ?_
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply, Submodule.mkQ_apply,
      ← zmodTwoHomologyClass_def]
    by_cases hk : k ∈ S
    · have hbP : (b k : K.ZModTwoChain p) ∈ zmodTwoBoundarySubmodule K p := by
        change b k ∈ (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype
        exact (isConsistentCycleBasis_def K p b S).mp hb ▸
          Submodule.subset_span ⟨⟨k, hk⟩, trivial, rfl⟩
      simp [(zmodTwoHomologyClass_eq_zero_iff K (b k)).mpr hbP, b.repr_self,
        show k ≠ j.1 from fun hEq ↦ j.2 (hEq ▸ hk)]
    · rw [← consistentHomologyBasis_apply hb ⟨k, hk⟩, (consistentHomologyBasis hb).repr_self,
        b.repr_self]
      exact (Finsupp.single_apply_left Subtype.val_injective ⟨k, hk⟩ j 1).symm
  exact LinearMap.congr_fun hlin α

/-- Matrix entry formula for `zmodTwoHomologyMap h p` in boundary-consistent bases `(bL, SL)` of
`L` and `(bK, SK)` of `K`: the coordinate of `i_*([bL i]_L)` along `[bK j]_K` (`j ∉ SK`) equals
the cycle coordinate `bK.repr (zmodTwoCycleMap h p (bL i)) j` (discarding boundary coordinates). -/
theorem zmodTwoHomologyMap_consistentHomologyBasis_repr {L K : PreAbstractSimplicialComplex V}
    (h : L ≤ K) (p : ℕ) {ιL ιK : Type*}
    {bL : Module.Basis ιL (ZMod 2) (zmodTwoCycleSubmodule L p)} {SL : Set ιL}
    {bK : Module.Basis ιK (ZMod 2) (zmodTwoCycleSubmodule K p)} {SK : Set ιK}
    (hbL : IsConsistentCycleBasis L p bL SL) (hbK : IsConsistentCycleBasis K p bK SK)
    (i : {i : ιL // i ∉ SL}) (j : {j : ιK // j ∉ SK}) :
    (consistentHomologyBasis hbK).repr
        (zmodTwoHomologyMap h p (consistentHomologyBasis hbL i)) j =
      bK.repr (zmodTwoCycleMap h p (bL i.1)) j.1 := by
  rw [consistentHomologyBasis_apply, zmodTwoHomologyMap_class, consistentHomologyBasis_repr_class]

lemma exists_compl_in_submodule {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {P T : Submodule (ZMod 2) W} (hPT : P ≤ T) :
    ∃ Q : Submodule (ZMod 2) W, Q ≤ T ∧ P ⊔ Q = T ∧ Disjoint P Q := by
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl (P.comap T.subtype)
  refine ⟨Q'.map T.subtype, Submodule.map_subtype_le T Q', le_antisymm
    (sup_le hPT (Submodule.map_subtype_le T Q')) fun x hx ↦ ?_, ?_⟩
  · rcases Submodule.mem_sup.mp (hQ'.codisjoint.eq_top.symm ▸ Submodule.mem_top :
        (⟨x, hx⟩ : T) ∈ P.comap T.subtype ⊔ Q') with ⟨u, hu, v, hv, huv⟩
    have hxEq : x = u.1 + v.1 := congrArg Subtype.val huv.symm
    rw [hxEq]; exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
  · rw [Submodule.disjoint_def]; rintro x hxP ⟨y, hyQ', rfl⟩
    rw [Submodule.disjoint_def.mp hQ'.disjoint y hxP hyQ', map_zero]

/-- Direct-sum basis of `W` assembled from bases `v k` of an independent spanning finite family of
submodules `A k`. -/
noncomputable def sigmaBasisOfSubmodules {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → Submodule (ZMod 2) W)
    (hInd : ∀ c : κ → W, (∀ k, c k ∈ A k) → ∑ k, c k = 0 → ∀ k, c k = 0)
    (hSpan : ⨆ k, A k = ⊤) {α : κ → Type*} (v : ∀ k, Module.Basis (α k) (ZMod 2) (A k)) :
    Module.Basis (Σ k, α k) (ZMod 2) W :=
  Module.Basis.mk (v := fun a : Σ k, α k ↦ (v a.1 a.2 : W))
    (by
      classical
      rw [linearIndependent_iff]; intro l hl
      let u : ∀ k, A k := fun k ↦
        ∑ a ∈ l.support, if h : a.1 = k then l a • (h ▸ v a.1 a.2) else 0
      have hcoe : ∀ (k : κ) (a : Σ k', α k'),
          (A k).subtype (if h : a.1 = k then l a • (h ▸ v a.1 a.2) else 0) =
            if a.1 = k then l a • (v a.1 a.2 : W) else 0 := by
        rintro k ⟨ka, ia⟩; by_cases hka : ka = k <;> [subst hka; skip] <;> simp [*]
      have hsum : ∑ k, (u k : W) = 0 := by
        change ∑ k, (A k).subtype (u k) = 0
        simp only [u, map_sum, hcoe]; rw [Finset.sum_comm]
        simpa [Finset.sum_ite_eq, Finsupp.linearCombination_apply, Finsupp.sum] using hl
      have hu0 : ∀ k, u k = 0 := fun k ↦
        Subtype.ext (hInd (fun k ↦ (u k : W)) (fun k ↦ (u k).2) hsum k)
      ext ⟨k, i⟩
      have hcoord := congrArg ((v k).coord i) (hu0 k)
      rw [map_zero, map_sum] at hcoord
      have hterm : ∀ a : Σ k', α k',
          (v k).coord i (if h : a.1 = k then l a • (h ▸ v a.1 a.2) else 0) =
            if a = ⟨k, i⟩ then l ⟨k, i⟩ else 0 := by
        rintro ⟨ka, ia⟩; by_cases hka : ka = k
        · subst hka
          simp only [dite_true, map_smul, Module.Basis.coord_apply, (v ka).repr_self,
            smul_eq_mul, Sigma.mk.injEq, heq_eq_eq, true_and, Finsupp.single_apply]
          split_ifs with hia <;> simp [hia]
        · simp [hka]
      simp only [hterm, Finset.sum_ite_eq'] at hcoord
      by_cases himem : (⟨k, i⟩ : Σ k', α k') ∈ l.support
      · simpa [himem] using hcoord
      · exact Finsupp.notMem_support_iff.mp himem)
    (by
      rw [← hSpan]; refine iSup_le fun k x hx ↦ ?_
      have hmap : x ∈ (Submodule.span (ZMod 2) (Set.range (v k))).map (A k).subtype :=
        ⟨⟨x, hx⟩, (v k).span_eq.symm ▸ Submodule.mem_top, rfl⟩
      rw [Submodule.map_span] at hmap; refine (Submodule.span_mono ?_) hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨⟨k, i⟩, rfl⟩)

@[simp] lemma sigmaBasisOfSubmodules_apply {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → Submodule (ZMod 2) W)
    (hInd : ∀ c : κ → W, (∀ k, c k ∈ A k) → ∑ k, c k = 0 → ∀ k, c k = 0)
    (hSpan : ⨆ k, A k = ⊤) {α : κ → Type*} (v : ∀ k, Module.Basis (α k) (ZMod 2) (A k))
    (a : Σ k, α k) :
    sigmaBasisOfSubmodules A hInd hSpan v a = (v a.1 a.2 : W) :=
  Module.Basis.mk_apply _ _ a

lemma span_sigmaBasisOfSubmodules_pred {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → Submodule (ZMod 2) W)
    (hInd : ∀ c : κ → W, (∀ k, c k ∈ A k) → ∑ k, c k = 0 → ∀ k, c k = 0)
    (hSpan : ⨆ k, A k = ⊤) {α : κ → Type*} (v : ∀ k, Module.Basis (α k) (ZMod 2) (A k))
    (P : κ → Prop) :
    Submodule.span (ZMod 2) ((fun x : {a : Σ k, α k // P a.1} ↦
      sigmaBasisOfSubmodules A hInd hSpan v x.1) '' Set.univ) = ⨆ x : {k : κ // P k}, A x.1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun ⟨k, hk⟩ x hx ↦ ?_)
  · rintro _ ⟨⟨⟨k, i⟩, hk⟩, -, rfl⟩
    change sigmaBasisOfSubmodules A hInd hSpan v ⟨k, i⟩ ∈ _
    rw [sigmaBasisOfSubmodules_apply]
    exact le_iSup (fun x : {k : κ // P k} ↦ A x.1) ⟨k, hk⟩ (v k i).2
  · have hmap : x ∈ (Submodule.span (ZMod 2) (Set.range (v k))).map (A k).subtype :=
      ⟨⟨x, hx⟩, (v k).span_eq.symm ▸ Submodule.mem_top, rfl⟩
    rw [Submodule.map_span] at hmap; refine (Submodule.span_mono ?_) hmap
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨⟨k, i⟩, hk⟩, Set.mem_univ _, sigmaBasisOfSubmodules_apply A hInd hSpan v ⟨k, i⟩⟩

/-- For any subcomplex inclusion `h : L ≤ K` and degree `p`, there exist boundary-consistent cycle
bases `(bL, SL)` of `Z_p(L)` and `(bK, SK)` of `Z_p(K)` along an index embedding `emb : ιL ↪ ιK`
extending `bL` to `bK` such that the induced homology map `zmodTwoHomologyMap h p` is diagonal:
each homology basis vector `[bL i]_L` (`i ∉ SL`) maps to `[bK (emb i)]_K` if `emb i ∉ SK` and to
`0` if `emb i ∈ SK`. -/
theorem exists_diagonal_consistentCycleBasis_of_le {L K : PreAbstractSimplicialComplex V}
    (h : L ≤ K) (p : ℕ) :
    ∃ (ιL ιK : Type u) (emb : ιL ↪ ιK)
      (bL : Module.Basis ιL (ZMod 2) (zmodTwoCycleSubmodule L p))
      (bK : Module.Basis ιK (ZMod 2) (zmodTwoCycleSubmodule K p))
      (SL : Set ιL) (SK : Set ιK)
      (hbL : IsConsistentCycleBasis L p bL SL) (hbK : IsConsistentCycleBasis K p bK SK),
      (∀ i : ιL, zmodTwoCycleMap h p (bL i) = bK (emb i)) ∧ SL ⊆ emb ⁻¹' SK ∧
      (∀ (i : {i : ιL // i ∉ SL}) (hiK : emb i.1 ∉ SK),
        zmodTwoHomologyMap h p (consistentHomologyBasis hbL i) =
          consistentHomologyBasis hbK ⟨emb i.1, hiK⟩) ∧
      (∀ (i : {i : ιL // i ∉ SL}), emb i.1 ∈ SK →
        zmodTwoHomologyMap h p (consistentHomologyBasis hbL i) = 0) := by
  classical
  let ZL := zmodTwoCycleSubmodule L p; let ZK := zmodTwoCycleSubmodule K p
  let f := zmodTwoCycleMap h p; have hf_inj : Function.Injective f := zmodTwoCycleMap_injective h p
  let BL : Submodule (ZMod 2) ZL := (zmodTwoBoundarySubmodule L p).comap ZL.subtype
  let BK : Submodule (ZMod 2) ZK := (zmodTwoBoundarySubmodule K p).comap ZK.subtype
  let W₀ : Submodule (ZMod 2) ZK := BL.map f
  have hW₀_le : W₀ ≤ BK ⊓ LinearMap.range f := by
    rintro _ ⟨α, hα, rfl⟩; exact ⟨zmodTwoChainMap_mem_zmodTwoBoundarySubmodule h hα, α, rfl⟩
  obtain ⟨W₁, hW₁_le, hW₀₁, hD₀₁⟩ := exists_compl_in_submodule hW₀_le
  obtain ⟨W₂, hW₂_le, hW₀₁₂, hD₀₁₂⟩ :=
    exists_compl_in_submodule (inf_le_right : BK ⊓ LinearMap.range f ≤ LinearMap.range f)
  obtain ⟨W₃, hW₃_le, hW₀₁₃, hD₀₁₃⟩ :=
    exists_compl_in_submodule (inf_le_left : BK ⊓ LinearMap.range f ≤ BK)
  obtain ⟨W₄, _, hW₄_top, hD₄⟩ := exists_compl_in_submodule (le_top : BK ⊔ LinearMap.range f ≤ ⊤)
  let A : Fin 5 → Submodule (ZMod 2) ZK := fun k ↦
    if k = 0 then W₀ else if k = 1 then W₁ else if k = 2 then W₂ else if k = 3 then W₃ else W₄
  have hIndK : ∀ c : Fin 5 → ZK, (∀ k, c k ∈ A k) → ∑ k, c k = 0 → ∀ k, c k = 0 := by
    intro c hc hsum; rw [Fin.sum_univ_five] at hsum
    have hc0 : c 0 ∈ W₀ := hc 0; have hc1 : c 1 ∈ W₁ := hc 1; have hc2 : c 2 ∈ W₂ := hc 2
    have hc3 : c 3 ∈ W₃ := hc 3; have hc4 : c 4 ∈ W₄ := hc 4
    have h0123 : c 0 + c 1 + c 2 + c 3 ∈ BK ⊔ LinearMap.range f :=
      add_mem (add_mem (add_mem (le_sup_of_le_left (hW₀_le.trans inf_le_left) hc0)
        (le_sup_of_le_left (hW₁_le.trans inf_le_left) hc1)) (le_sup_of_le_right hW₂_le hc2))
        (le_sup_of_le_left hW₃_le hc3)
    have hEq4 : c 4 = -(c 0 + c 1 + c 2 + c 3) :=
      eq_neg_iff_add_eq_zero.mpr (add_comm _ (c 4) ▸ hsum)
    have hz4 : c 4 = 0 := Submodule.disjoint_def.mp hD₄.symm _ hc4 (hEq4 ▸ neg_mem h0123)
    rw [hz4, add_zero] at hsum
    have h013 : c 0 + c 1 + c 3 ∈ BK :=
      add_mem (add_mem ((hW₀_le.trans inf_le_left) hc0) ((hW₁_le.trans inf_le_left) hc1))
        (hW₃_le hc3)
    have hEq2 : c 2 = -(c 0 + c 1 + c 3) :=
      eq_neg_iff_add_eq_zero.mpr (by abel_nf at hsum ⊢; exact hsum)
    have hz2 : c 2 = 0 := Submodule.disjoint_def.mp hD₀₁₂ _ ⟨hEq2 ▸ neg_mem h013, hW₂_le hc2⟩ hc2
    rw [hz2, add_zero] at hsum
    have hEq3 : c 3 = -(c 0 + c 1) := eq_neg_iff_add_eq_zero.mpr (add_comm _ (c 3) ▸ hsum)
    have hz3 : c 3 = 0 := Submodule.disjoint_def.mp hD₀₁₃.symm _ hc3
      (hEq3 ▸ neg_mem (add_mem (hW₀_le hc0) (hW₁_le hc1)))
    rw [hz3, add_zero] at hsum
    have hEq1 : c 1 = -c 0 := eq_neg_iff_add_eq_zero.mpr (add_comm _ (c 1) ▸ hsum)
    have hz1 : c 1 = 0 := Submodule.disjoint_def.mp hD₀₁.symm _ hc1 (hEq1 ▸ neg_mem hc0)
    rw [hz1, add_zero] at hsum; intro k; fin_cases k <;> assumption
  have hSpanK : ⨆ k, A k = ⊤ := by
    rw [eq_top_iff, ← hW₄_top]; have hle : ∀ k : Fin 5, A k ≤ ⨆ j, A j := le_iSup A
    have h01_le : BK ⊓ LinearMap.range f ≤ ⨆ j, A j := hW₀₁ ▸ sup_le (hle 0) (hle 1)
    exact sup_le (sup_le (hW₀₁₃ ▸ sup_le h01_le (hle 3)) (hW₀₁₂ ▸ sup_le h01_le (hle 2))) (hle 4)
  let embFin : Fin 3 → Fin 5 := fun k ↦ ⟨k.1, by omega⟩
  let AL : Fin 3 → Submodule (ZMod 2) ZL := fun k ↦ (A (embFin k)).comap f
  have hAL_map : ∀ k : Fin 3, (AL k).map f = A (embFin k) := fun k ↦ by
    refine Submodule.map_comap_eq_self ?_
    fin_cases k <;> [exact hW₀_le.trans inf_le_right; exact hW₁_le.trans inf_le_right; exact hW₂_le]
  have hIndL : ∀ c : Fin 3 → ZL, (∀ k, c k ∈ AL k) → ∑ k, c k = 0 → ∀ k, c k = 0 := by
    intro c hc hsum
    let cK : Fin 5 → ZK := fun k ↦ if hk : k.1 < 3 then f (c ⟨k.1, hk⟩) else 0
    have hcK_mem : ∀ k, cK k ∈ A k := fun k ↦ by
      fin_cases k <;>
        [exact hc 0; exact hc 1; exact hc 2; exact Submodule.zero_mem _; exact Submodule.zero_mem _]
    have hcK_sum : ∑ k, cK k = 0 := by
      rw [Fin.sum_univ_five]
      have hfsum : f (c 0 + c 1 + c 2) = 0 := by rw [← Fin.sum_univ_three, hsum, map_zero]
      simpa [cK, map_add, add_assoc] using hfsum
    have hcK0 := hIndK cK hcK_mem hcK_sum
    intro k; apply hf_inj; rw [map_zero]
    fin_cases k <;> [exact hcK0 0; exact hcK0 1; exact hcK0 2]
  have hSpanL : ⨆ k, AL k = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hfz : f z ∈ (W₀ ⊔ W₁) ⊔ W₂ := by rw [hW₀₁, hW₀₁₂]; exact ⟨z, rfl⟩
    rcases Submodule.mem_sup.mp hfz with ⟨u₀₁, hu₀₁, u₂, hu₂, hEq₂⟩
    rcases Submodule.mem_sup.mp hu₀₁ with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
    rcases (show W₀ = (AL 0).map f from (hAL_map 0).symm) ▸ hu₀ with ⟨z₀, hz₀, rfl⟩
    rcases (show W₁ = (AL 1).map f from (hAL_map 1).symm) ▸ hu₁ with ⟨z₁, hz₁, rfl⟩
    rcases (show W₂ = (AL 2).map f from (hAL_map 2).symm) ▸ hu₂ with ⟨z₂, hz₂, rfl⟩
    rw [show z = z₀ + z₁ + z₂ from hf_inj (by simpa [map_add, add_assoc] using hEq₂.symm)]
    exact add_mem (add_mem (le_iSup AL 0 hz₀) (le_iSup AL 1 hz₁)) (le_iSup AL 2 hz₂)
  let bK_part := fun k : Fin 5 ↦ Module.Basis.ofVectorSpace (ZMod 2) (A k)
  let eL_part : ∀ k : Fin 3, AL k ≃ₗ[ZMod 2] A (embFin k) := fun k ↦
    LinearEquiv.ofBijective ((f.comp (AL k).subtype).codRestrict _ fun x ↦ x.2)
      ⟨fun _ _ hxy ↦ Subtype.ext (hf_inj (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ by rcases hAL_map k ▸ hy with ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩⟩
  let bL_part := fun k : Fin 3 ↦ (bK_part (embFin k)).map (eL_part k).symm
  let bL := sigmaBasisOfSubmodules AL hIndL hSpanL bL_part
  let bK := sigmaBasisOfSubmodules A hIndK hSpanK bK_part
  let ιL := Σ k : Fin 3, Module.Basis.ofVectorSpaceIndex (ZMod 2) (A (embFin k))
  let ιK := Σ k : Fin 5, Module.Basis.ofVectorSpaceIndex (ZMod 2) (A k)
  let emb : ιL ↪ ιK := ⟨fun a ↦ ⟨embFin a.1, a.2⟩, fun ⟨ka, ia⟩ ⟨kb, ib⟩ hEq ↦ by
    have hk : ka = kb := Fin.ext (congrArg (fun z : ιK ↦ z.1.val) hEq)
    subst hk; exact Sigma.ext rfl (Sigma.mk.inj hEq).2⟩
  let SL : Set ιL := {a | a.1 = 0}; let SK : Set ιK := {a | a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3}
  have hbL : IsConsistentCycleBasis L p bL SL := by
    rw [isConsistentCycleBasis_def]
    refine (span_sigmaBasisOfSubmodules_pred AL hIndL hSpanL bL_part (· = 0)).trans
      (le_antisymm (iSup_le fun ⟨k, hk⟩ z hz ↦ ?_) fun z hz ↦
        le_iSup (fun x : {k : Fin 3 // k = 0} ↦ AL x.1) ⟨0, rfl⟩ ⟨z, hz, rfl⟩)
    subst hk; rcases (hz : f z ∈ BL.map f) with ⟨w, hw, hfw⟩; exact hf_inj hfw ▸ hw
  have hbK : IsConsistentCycleBasis K p bK SK := by
    rw [isConsistentCycleBasis_def]
    let PK : Fin 5 → Prop := fun k ↦ k = 0 ∨ k = 1 ∨ k = 3
    refine (span_sigmaBasisOfSubmodules_pred A hIndK hSpanK bK_part PK).trans
      (le_antisymm (iSup_le fun ⟨k, hk⟩ ↦ ?_) ?_)
    · rcases hk with rfl | rfl | rfl <;>
        [exact hW₀_le.trans inf_le_left; exact hW₁_le.trans inf_le_left; exact hW₃_le]
    · change BK ≤ ⨆ x : {k : Fin 5 // PK k}, A x.1
      rw [← hW₀₁₃, ← hW₀₁]
      exact sup_le (sup_le
        (le_iSup (fun x : {k : Fin 5 // PK k} ↦ A x.1) ⟨0, Or.inl rfl⟩)
        (le_iSup (fun x : {k : Fin 5 // PK k} ↦ A x.1) ⟨1, Or.inr (Or.inl rfl)⟩))
        (le_iSup (fun x : {k : Fin 5 // PK k} ↦ A x.1) ⟨3, Or.inr (Or.inr rfl)⟩)
  have hext : ∀ i, f (bL i) = bK (emb i) := by
    rintro ⟨k, i⟩; simp only [bL, bK, emb, sigmaBasisOfSubmodules_apply]
    exact congrArg Subtype.val ((eL_part k).apply_symm_apply (bK_part (embFin k) i))
  refine ⟨ιL, ιK, emb, bL, bK, SL, SK, hbL, hbK, hext, ?_, fun i hiK ↦ ?_, fun i hiK ↦ ?_⟩
  · rintro ⟨k, _⟩ (hk : k = 0); subst hk; exact Or.inl rfl
  · rw [consistentHomologyBasis_apply, zmodTwoHomologyMap_class, hext,
      consistentHomologyBasis_apply]
  · rw [consistentHomologyBasis_apply, zmodTwoHomologyMap_class, hext,
      zmodTwoHomologyClass_eq_zero_iff]
    change bK (emb i.1) ∈ (zmodTwoBoundarySubmodule K p).comap (zmodTwoCycleSubmodule K p).subtype
    rw [← (isConsistentCycleBasis_def K p bK SK).mp hbK]
    exact Submodule.subset_span ⟨⟨emb i.1, hiK⟩, Set.mem_univ _, rfl⟩

end ConsistentBases

end Papers.arxiv_2405_14302

end
