module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Mercuri, "Formalising the local
   compactness of the adele ring", arXiv:2405.19270 (v1), https://arxiv.org/abs/2405.19270, DOI:
   https://doi.org/10.46298/afm.14840. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.Topology.Algebra.UniformField
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Induced Absolute Values and Local Compactness of the Infinite Adele Ring

This module formalizes Sections 3, 5.1, and 6.1–6.2 of Salvatore Mercuri, *Formalising the local
compactness of the adele ring* (`arXiv:2405.19270v1`).

Given a field homomorphism `σ : K →+* L` and a real-valued absolute value `vL` on `L`, pulling
back `vL` along `σ` yields the `σ`-induced absolute value `inducedAbsVal σ vL` on `K`. Equipping
`WithAbs v` with the norm `x ↦ v x.ofAbs` identifies the uniform structure of `WithAbs v` with the
pullback along any norm-preserving ring homomorphism `f : WithAbs v →+* L`, preserving
`CompletableTopField` and extending `f` isometrically to `v.Completion →+* L`. When `L` is
complete and locally compact, `v.Completion` is locally compact; specializing to `v.embedding` at
each infinite place `v` of a number field `K` yields local compactness of `v.Completion` and of
`NumberField.InfiniteAdeleRing K`. Finally, alternative multi-instance encodings (`normedFieldCons`,
`CompletionCons`, `WithAbsReal`, `CompletionClass`) and the subfield completion
`InfinitePlaceCompletionSubfield v` are constructed and compared with `v.Completion`.

## Main declarations

* `Papers.arxiv_2405_19270.inducedAbsVal` and
  `Papers.arxiv_2405_19270.inducedAbsVal_apply`: the `σ`-induced absolute value `x ↦ vL (σ x)`.
* `Papers.arxiv_2405_19270.withAbs_isUniformInducing_of_comp`,
  `Papers.arxiv_2405_19270.inducedAbsVal_isUniformInducing`,
  `Papers.arxiv_2405_19270.inducedAbsVal_uniformSpace_eq_comap`,
  `Papers.arxiv_2405_19270.isUniformInducing_completableTopField`,
  `Papers.arxiv_2405_19270.withAbs_completableTopField_of_comp`, and
  `Papers.arxiv_2405_19270.inducedAbsVal_completableTopField`: pullback uniformity and
  completability under uniform-inducing field homomorphisms and induced absolute values.
* `Papers.arxiv_2405_19270.extensionEmbeddingOfComp`,
  `Papers.arxiv_2405_19270.extensionEmbeddingOfComp_coe`,
  `Papers.arxiv_2405_19270.extensionEmbeddingOfComp_dist_eq`,
  `Papers.arxiv_2405_19270.isometry_extensionEmbeddingOfComp`,
  `Papers.arxiv_2405_19270.isClosedEmbedding_extensionEmbeddingOfComp`, and
  `Papers.arxiv_2405_19270.locallyCompactSpace_of_comp`: isometric extension to `v.Completion`
  and transfer of local compactness from complete locally compact targets.
* `Papers.arxiv_2405_19270.inducedAbsVal_locallyCompactSpace`: local compactness of
  `(inducedAbsVal σ vL).Completion`.
* `Papers.arxiv_2405_19270.infinitePlaceCompletion_locallyCompactSpace`: local compactness of the
  completion `v.Completion` at an infinite place `v`.
* `Papers.arxiv_2405_19270.infiniteAdeleRing_locallyCompactSpace`: local compactness of
  `NumberField.InfiniteAdeleRing K` for a number field `K`.
* `Papers.arxiv_2405_19270.normedFieldCons`, `Papers.arxiv_2405_19270.CompletionCons`,
  `Papers.arxiv_2405_19270.WithAbsReal`, and `Papers.arxiv_2405_19270.CompletionClass`:
  dependent-constructor and data-carrying-class alternatives to `WithAbs`.
* `Papers.arxiv_2405_19270.infinitePlaceSubfield`,
  `Papers.arxiv_2405_19270.toInfinitePlaceSubfield`,
  `Papers.arxiv_2405_19270.InfinitePlaceCompletionSubfield`,
  `Papers.arxiv_2405_19270.norm_coe_toInfinitePlaceSubfield`,
  `Papers.arxiv_2405_19270.infinitePlaceCompletionSubfieldRingEquiv`,
  `Papers.arxiv_2405_19270.infinitePlaceCompletionSubfieldRingEquiv_coe`,
  `Papers.arxiv_2405_19270.infinitePlaceCompletionSubfieldIsometryEquiv`,
  `Papers.arxiv_2405_19270.infinitePlaceCompletionSubfieldUniformEquiv`,
  `Papers.arxiv_2405_19270.infinitePlaceCompletionSubfieldUniformEquiv_coe`, and
  `Papers.arxiv_2405_19270.infinitePlaceCompletionSubfieldUniformEquiv_apply`: subfield completion
  at an infinite place and its isometric, ring, and uniform equivalences with `v.Completion`.
* `Papers.arxiv_2405_19270.ratAbsVal` and
  `Papers.arxiv_2405_19270.rat_withAbsReal_witness`: canonical Archimedean `WithAbsReal ℚ`
  instance and non-degeneracy witness.

## Source correspondence

* `sections/absuniformspace.tex` (Section 3):
  * Definition 3.1: `inducedAbsVal`, `inducedAbsVal_apply`.
  * Section 3.2: `withAbs_isUniformInducing_of_comp`, `inducedAbsVal_isUniformInducing`,
    `inducedAbsVal_uniformSpace_eq_comap`.
  * Section 3.3: `isUniformInducing_completableTopField`, `withAbs_completableTopField_of_comp`,
    `inducedAbsVal_completableTopField`.
* `sections/locallycompact.tex` (Section 5.1):
  * Section 5.1: `extensionEmbeddingOfComp`, `extensionEmbeddingOfComp_coe`,
    `extensionEmbeddingOfComp_dist_eq`, `isometry_extensionEmbeddingOfComp`,
    `isClosedEmbedding_extensionEmbeddingOfComp`, `locallyCompactSpace_of_comp`.
  * Theorem 5.1: `inducedAbsVal_locallyCompactSpace`.
  * Corollary 5.2: `infinitePlaceCompletion_locallyCompactSpace`.
  * Theorem 5.3: `infiniteAdeleRing_locallyCompactSpace`.
* `sections/discussion.tex` (Sections 6.1–6.2) and
  `sections/preliminaries.tex` (Theorem 2.11):
  * Section 6.1: `normedFieldCons`, `CompletionCons`, `WithAbsReal`, `CompletionClass`.
  * Section 6.2 & Theorem 2.11: `infinitePlaceSubfield`,
    `toInfinitePlaceSubfield`, `InfinitePlaceCompletionSubfield`,
    `norm_coe_toInfinitePlaceSubfield`,
    `infinitePlaceCompletionSubfieldRingEquiv`,
    `infinitePlaceCompletionSubfieldRingEquiv_coe`,
    `infinitePlaceCompletionSubfieldIsometryEquiv`,
    `infinitePlaceCompletionSubfieldUniformEquiv`,
    `infinitePlaceCompletionSubfieldUniformEquiv_coe`,
    `infinitePlaceCompletionSubfieldUniformEquiv_apply`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19270

section InducedAbsoluteValue

/-- The absolute value on a field `K` induced by a field homomorphism `σ : K →+* L` and a
real-valued absolute value `vL` on a field `L`, defined by `x ↦ vL (σ x)`. -/
def inducedAbsVal {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    (vL : AbsoluteValue L ℝ) : AbsoluteValue K ℝ :=
  vL.comp σ.injective

/-- Evaluating the `σ`-induced absolute value at `x : K` yields `vL (σ x)`. -/
@[simp]
theorem inducedAbsVal_apply {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    (vL : AbsoluteValue L ℝ) (x : K) :
    inducedAbsVal σ vL x = vL (σ x) :=
  rfl

/-- A ring homomorphism `f : WithAbs v →+* L` into a normed field `L` satisfying
`‖f x‖ = v x.ofAbs` for all `x` is uniform inducing. -/
theorem withAbs_isUniformInducing_of_comp {K L : Type*} [Field K] [NormedField L]
    (v : AbsoluteValue K ℝ) {f : WithAbs v →+* L} (h : ∀ x, ‖f x‖ = v x.ofAbs) :
    IsUniformInducing f :=
  (AddMonoidHomClass.isometry_of_norm f fun x =>
    (h x).trans (WithAbs.norm_eq_apply_ofAbs v x).symm).isUniformInducing

/-- For any field homomorphism `σ : K →+* L` and absolute value `vL : AbsoluteValue L ℝ`, the
canonical homomorphism `WithAbs.map (inducedAbsVal σ vL) vL σ` is uniform inducing, so the uniform
structure of `WithAbs (inducedAbsVal σ vL)` is the pullback of that of `WithAbs vL` along `σ`. -/
theorem inducedAbsVal_isUniformInducing {K L : Type*} [Field K] [Field L]
    (vL : AbsoluteValue L ℝ) (σ : K →+* L) :
    IsUniformInducing (WithAbs.map (inducedAbsVal σ vL) vL σ) :=
  withAbs_isUniformInducing_of_comp (inducedAbsVal σ vL) fun x => by
    simp [WithAbs.norm_toAbs_eq]

/-- The uniform structure on `WithAbs (inducedAbsVal σ vL)` equals the pullback (`comap`) of the
uniform structure on `WithAbs vL` along `WithAbs.map (inducedAbsVal σ vL) vL σ`. -/
theorem inducedAbsVal_uniformSpace_eq_comap {K L : Type*} [Field K] [Field L]
    (vL : AbsoluteValue L ℝ) (σ : K →+* L) :
    UniformSpace.comap (WithAbs.map (inducedAbsVal σ vL) vL σ)
      (inferInstance : UniformSpace (WithAbs vL)) =
      (inferInstance : UniformSpace (WithAbs (inducedAbsVal σ vL))) :=
  (inducedAbsVal_isUniformInducing vL σ).comap_uniformSpace

/-- Pulling back a uniform structure from a completable topological field `L` along a uniform
inducing field homomorphism `f : K →+* L` yields a completable topological field. -/
theorem isUniformInducing_completableTopField {K L : Type*} [Field L] [UniformSpace L]
    [CompletableTopField L] [Field K] [UniformSpace K] {f : K →+* L}
    (hf : IsUniformInducing f) :
    CompletableTopField K := by
  have : T0Space K := (Topology.IsEmbedding.mk hf.isInducing f.injective).t0Space
  refine CompletableTopField.mk fun F hF_cau hF_inf => ?_
  rw [← hf.cauchy_map_iff] at hF_cau ⊢
  have hcomm : (f ∘ fun x : K => x⁻¹) = (fun y : L => y⁻¹) ∘ f := by
    ext x
    simp only [Function.comp_apply, map_inv₀]
  rw [Filter.map_comm hcomm]
  apply CompletableTopField.nice _ hF_cau
  rw [← Filter.push_pull', ← map_zero f, ← hf.isInducing.nhds_eq_comap, hF_inf, Filter.map_bot]

/-- If `f : WithAbs v →+* L` into a normed field `L` satisfies `‖f x‖ = v x.ofAbs`,
then `WithAbs v` is a completable topological field. -/
theorem withAbs_completableTopField_of_comp {K L : Type*} [Field K] [NormedField L]
    (v : AbsoluteValue K ℝ) {f : WithAbs v →+* L}
    (h : ∀ x, ‖f x‖ = v x.ofAbs) :
    CompletableTopField (WithAbs v) :=
  isUniformInducing_completableTopField (withAbs_isUniformInducing_of_comp v h)

/-- For any field homomorphism `σ : K →+* L` and absolute value `vL : AbsoluteValue L ℝ`,
`WithAbs (inducedAbsVal σ vL)` is a completable topological field. -/
theorem inducedAbsVal_completableTopField {K L : Type*} [Field K] [Field L]
    (vL : AbsoluteValue L ℝ) (σ : K →+* L) :
    CompletableTopField (WithAbs (inducedAbsVal σ vL)) :=
  isUniformInducing_completableTopField (inducedAbsVal_isUniformInducing vL σ)

end InducedAbsoluteValue

section LocalCompactness

/-- Extension of a norm-preserving ring homomorphism `f : WithAbs v →+* L` into a complete
normed field `L` to a ring homomorphism `v.Completion →+* L`. -/
noncomputable def extensionEmbeddingOfComp {K L : Type*} [Field K] [NormedField L]
    [CompleteSpace L] {v : AbsoluteValue K ℝ} {f : WithAbs v →+* L}
    (h : ∀ x, ‖f x‖ = v x.ofAbs) :
    v.Completion →+* L :=
  (UniformSpace.Completion.extensionHom f
    (withAbs_isUniformInducing_of_comp v h).uniformContinuous.continuous).comp
    AbsoluteValue.Completion.toCompletion

/-- On elements coerced from `WithAbs v`, `extensionEmbeddingOfComp h` agrees with `f`. -/
@[simp]
theorem extensionEmbeddingOfComp_coe {K L : Type*} [Field K] [NormedField L]
    [CompleteSpace L] {v : AbsoluteValue K ℝ} {f : WithAbs v →+* L}
    (h : ∀ x, ‖f x‖ = v x.ofAbs) (x : WithAbs v) :
    extensionEmbeddingOfComp h x = f x := by
  simp [extensionEmbeddingOfComp, UniformSpace.Completion.extensionHom_coe]

/-- The extended homomorphism `extensionEmbeddingOfComp h` preserves distances. -/
theorem extensionEmbeddingOfComp_dist_eq {K L : Type*} [Field K] [NormedField L]
    [CompleteSpace L] {v : AbsoluteValue K ℝ} {f : WithAbs v →+* L}
    (h : ∀ x, ‖f x‖ = v x.ofAbs) (x y : v.Completion) :
    dist (extensionEmbeddingOfComp h x) (extensionEmbeddingOfComp h y) = dist x y := by
  have hcont : Continuous (extensionEmbeddingOfComp h) :=
    UniformSpace.Completion.continuous_extension.comp
      (AbsoluteValue.Completion.continuous_toCompletion v)
  induction x using AbsoluteValue.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a =>
    induction y using AbsoluteValue.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih b =>
      calc
        dist (extensionEmbeddingOfComp h a) (extensionEmbeddingOfComp h b)
          = dist (f a) (f b) := by
            rw [extensionEmbeddingOfComp_coe, extensionEmbeddingOfComp_coe]
        _ = ‖f a - f b‖ := dist_eq_norm (f a) (f b)
        _ = ‖f (a - b)‖ := by rw [map_sub]
        _ = v (a - b).ofAbs := h (a - b)
        _ = ‖a - b‖ := (WithAbs.norm_eq_apply_ofAbs v (a - b)).symm
        _ = dist a b := (dist_eq_norm a b).symm
        _ = dist (a : UniformSpace.Completion (WithAbs v))
            (b : UniformSpace.Completion (WithAbs v)) :=
          (UniformSpace.Completion.dist_eq a b).symm
        _ = dist (a : v.Completion) (b : v.Completion) := by
          rw [← AbsoluteValue.Completion.toCompletion_coe a,
            ← AbsoluteValue.Completion.toCompletion_coe b]
          exact (AbsoluteValue.Completion.isometry_toCompletion v).dist_eq a b

/-- The extended homomorphism `extensionEmbeddingOfComp h` is an isometry. -/
theorem isometry_extensionEmbeddingOfComp {K L : Type*} [Field K] [NormedField L]
    [CompleteSpace L] {v : AbsoluteValue K ℝ} {f : WithAbs v →+* L}
    (h : ∀ x, ‖f x‖ = v x.ofAbs) :
    Isometry (extensionEmbeddingOfComp h) :=
  Isometry.of_dist_eq (extensionEmbeddingOfComp_dist_eq h)

/-- The extended homomorphism `extensionEmbeddingOfComp h` is a closed embedding. -/
theorem isClosedEmbedding_extensionEmbeddingOfComp {K L : Type*} [Field K] [NormedField L]
    [CompleteSpace L] {v : AbsoluteValue K ℝ} {f : WithAbs v →+* L}
    (h : ∀ x, ‖f x‖ = v x.ofAbs) :
    Topology.IsClosedEmbedding (extensionEmbeddingOfComp h) :=
  (isometry_extensionEmbeddingOfComp h).isClosedEmbedding

/-- If `WithAbs v` admits a norm-preserving ring homomorphism into a complete locally compact
normed field `L`, then `v.Completion` is locally compact. -/
theorem locallyCompactSpace_of_comp {K L : Type*} [Field K] [NormedField L]
    [CompleteSpace L] [LocallyCompactSpace L] {v : AbsoluteValue K ℝ}
    {f : WithAbs v →+* L} (h : ∀ x, ‖f x‖ = v x.ofAbs) :
    LocallyCompactSpace v.Completion :=
  (isClosedEmbedding_extensionEmbeddingOfComp h).locallyCompactSpace

/-- If `WithAbs vL` is complete and locally compact, then for any field homomorphism `σ : K →+* L`,
the completion of `K` with respect to the `σ`-induced absolute value is locally compact. -/
theorem inducedAbsVal_locallyCompactSpace {K L : Type*} [Field K] [Field L]
    (vL : AbsoluteValue L ℝ) (σ : K →+* L)
    [CompleteSpace (WithAbs vL)] [LocallyCompactSpace (WithAbs vL)] :
    LocallyCompactSpace (inducedAbsVal σ vL).Completion :=
  locallyCompactSpace_of_comp (f := WithAbs.map (inducedAbsVal σ vL) vL σ) fun x => by
    simp [WithAbs.norm_toAbs_eq]

/-- The completion `v.Completion` of a field `K` at an infinite place `v` is locally compact. -/
theorem infinitePlaceCompletion_locallyCompactSpace {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    LocallyCompactSpace v.Completion :=
  locallyCompactSpace_of_comp
    (f := v.embedding.comp (WithAbs.equiv v.1).toRingHom)
    fun x => v.norm_embedding_eq x.ofAbs

/-- The infinite adele ring `NumberField.InfiniteAdeleRing K` of a number field `K` is locally
compact. -/
theorem infiniteAdeleRing_locallyCompactSpace (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (NumberField.InfiniteAdeleRing K) :=
  @Pi.locallyCompactSpace_of_finite (NumberField.InfinitePlace K)
    (fun v => v.Completion) _ infinitePlaceCompletion_locallyCompactSpace
    (inferInstanceAs (Finite (NumberField.InfinitePlace K)))

end LocalCompactness

section DiscussionAlternatives

/-- Dependent constructor equipping a field `K` with a `NormedField` structure determined by a
real-valued absolute value `v : AbsoluteValue K ℝ`. -/
@[instance_reducible]
noncomputable def normedFieldCons {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : NormedField K where
  toField := inferInstanceAs (Field K)
  __ := v.toNormedRing
  norm_mul := v.map_mul

/-- Uniform completion of a field `K` equipped with the uniform structure induced by
`normedFieldCons v`. -/
abbrev CompletionCons {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :=
  @UniformSpace.Completion K (normedFieldCons v).toUniformSpace

@[instance_reducible, no_expose]
private noncomputable def completionFieldOfNormedField {K : Type*} (nf : NormedField K) :
    Field (@UniformSpace.Completion K nf.toUniformSpace) :=
  let _ := nf
  UniformSpace.Completion.instField

/-- Field structure on `CompletionCons v` induced by `normedFieldCons v`. -/
@[no_expose]
noncomputable scoped instance instFieldCompletionCons {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) :
    Field (CompletionCons v) :=
  completionFieldOfNormedField (normedFieldCons v)

/-- Data-carrying type class equipping a semiring `R` with a real-valued absolute value. -/
class WithAbsReal (R : Type*) [Semiring R] where
  /-- The real-valued absolute value carried by `R`. -/
  val : AbsoluteValue R ℝ

/-- `NormedField` instance on a field `K` carrying a `WithAbsReal K` instance. -/
@[instance_reducible]
noncomputable scoped instance (priority := 10) instNormedFieldOfWithAbsReal (K : Type*) [Field K]
    [WithAbsReal K] : NormedField K :=
  normedFieldCons WithAbsReal.val

/-- Uniform completion of a field `K` using the `WithAbsReal` data-carrying type class. -/
abbrev CompletionClass {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :=
  @UniformSpace.Completion K (@instNormedFieldOfWithAbsReal K _ ⟨v⟩).toUniformSpace

/-- Field structure on `CompletionClass v` induced by `WithAbsReal.mk v`. -/
@[no_expose]
noncomputable scoped instance instFieldCompletionClass {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) :
    Field (CompletionClass v) :=
  completionFieldOfNormedField (@instNormedFieldOfWithAbsReal K _ ⟨v⟩)

end DiscussionAlternatives

section SubfieldCompletion

/-- The subfield of `ℂ` given by the range of the embedding associated to an infinite place
`v`. -/
noncomputable def infinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) : Subfield ℂ :=
  v.embedding.fieldRange

/-- Membership in `infinitePlaceSubfield v` is characterized by lying in the image of
`v.embedding`. -/
@[simp]
theorem mem_infinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) {z : ℂ} :
    z ∈ infinitePlaceSubfield v ↔ ∃ x : K, v.embedding x = z :=
  Iff.rfl

/-- The canonical ring homomorphism from `K` onto `infinitePlaceSubfield v`. -/
noncomputable def toInfinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) : K →+* infinitePlaceSubfield v :=
  v.embedding.rangeRestrictField

/-- Coercing `toInfinitePlaceSubfield v x` back to `ℂ` yields `v.embedding x`. -/
@[simp]
theorem coe_toInfinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (x : K) :
    (toInfinitePlaceSubfield v x : ℂ) = v.embedding x :=
  rfl

/-- Completion of a field `K` at an infinite place `v` constructed as the uniform completion
of `infinitePlaceSubfield v`. -/
abbrev InfinitePlaceCompletionSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :=
  UniformSpace.Completion (infinitePlaceSubfield v)

/-- The canonical norm on `InfinitePlaceCompletionSubfield v` assigns to an embedded element
`x : K` the place absolute value `v x = ‖v.embedding x‖`. -/
theorem norm_coe_toInfinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (x : K) :
    ‖((toInfinitePlaceSubfield v x : infinitePlaceSubfield v) :
        InfinitePlaceCompletionSubfield v)‖ = v x := by
  rw [UniformSpace.Completion.norm_coe]
  change ‖v.embedding x‖ = v x
  exact v.norm_embedding_eq x

private noncomputable def withAbsEquivInfinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    WithAbs v.1 ≃+* infinitePlaceSubfield v :=
  (WithAbs.equiv v.1).trans v.embedding.rangeRestrictFieldEquiv

private theorem isometry_withAbsEquivInfinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    Isometry (withAbsEquivInfinitePlaceSubfield v) :=
  AddMonoidHomClass.isometry_of_norm (withAbsEquivInfinitePlaceSubfield v) fun x => by
    change ‖v.embedding x.ofAbs‖ = v.1 x.ofAbs
    exact v.norm_embedding_eq x.ofAbs

private noncomputable def isometryEquivInfinitePlaceSubfield {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    WithAbs v.1 ≃ᵢ infinitePlaceSubfield v where
  toEquiv := (withAbsEquivInfinitePlaceSubfield v).toEquiv
  isometry_toFun := isometry_withAbsEquivInfinitePlaceSubfield v

/-- Ring isomorphism between the subfield completion `InfinitePlaceCompletionSubfield v` and the
infinite-place completion `v.Completion`. -/
@[no_expose]
noncomputable def infinitePlaceCompletionSubfieldRingEquiv {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    InfinitePlaceCompletionSubfield v ≃+* v.Completion :=
  (UniformSpace.Completion.mapRingEquiv
    (withAbsEquivInfinitePlaceSubfield v).symm
    (isometryEquivInfinitePlaceSubfield v).symm.continuous
    (isometryEquivInfinitePlaceSubfield v).continuous).trans
    (AbsoluteValue.Completion.equiv v.1).symm

/-- Isometric equivalence between `InfinitePlaceCompletionSubfield v` and `v.Completion`
underlying `infinitePlaceCompletionSubfieldRingEquiv v`. -/
@[no_expose]
noncomputable def infinitePlaceCompletionSubfieldIsometryEquiv {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    InfinitePlaceCompletionSubfield v ≃ᵢ v.Completion where
  toEquiv := (infinitePlaceCompletionSubfieldRingEquiv v).toEquiv
  isometry_toFun := by
    have hmap : ((infinitePlaceCompletionSubfieldRingEquiv v :
        InfinitePlaceCompletionSubfield v ≃+* v.Completion) :
        InfinitePlaceCompletionSubfield v → v.Completion) =
        AbsoluteValue.Completion.ofCompletion ∘
          UniformSpace.Completion.map (withAbsEquivInfinitePlaceSubfield v).symm := by
      funext w
      change (AbsoluteValue.Completion.equiv v.1).symm
          (UniformSpace.Completion.map (withAbsEquivInfinitePlaceSubfield v).symm w) =
        AbsoluteValue.Completion.ofCompletion
          (UniformSpace.Completion.map (withAbsEquivInfinitePlaceSubfield v).symm w)
      rw [AbsoluteValue.Completion.equiv_symm_apply]
    change Isometry ((infinitePlaceCompletionSubfieldRingEquiv v :
      InfinitePlaceCompletionSubfield v ≃+* v.Completion) :
      InfinitePlaceCompletionSubfield v → v.Completion)
    rw [hmap]
    exact (AbsoluteValue.Completion.isometry_ofCompletion v.1).comp
      (isometryEquivInfinitePlaceSubfield v).symm.isometry.completion_map

/-- `infinitePlaceCompletionSubfieldIsometryEquiv v` agrees pointwise with
`infinitePlaceCompletionSubfieldRingEquiv v`. -/
@[simp]
theorem infinitePlaceCompletionSubfieldIsometryEquiv_apply {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (z : InfinitePlaceCompletionSubfield v) :
    infinitePlaceCompletionSubfieldIsometryEquiv v z =
      infinitePlaceCompletionSubfieldRingEquiv v z := by
  rfl

/-- On embedded elements of `K`, `infinitePlaceCompletionSubfieldRingEquiv v` agrees with the
canonical coercion `K → v.Completion`. -/
@[simp]
theorem infinitePlaceCompletionSubfieldRingEquiv_coe {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (x : K) :
    infinitePlaceCompletionSubfieldRingEquiv v
      ((toInfinitePlaceSubfield v x : infinitePlaceSubfield v) :
        InfinitePlaceCompletionSubfield v) =
      (x : v.Completion) := by
  have hsymm : (withAbsEquivInfinitePlaceSubfield v).symm (toInfinitePlaceSubfield v x) =
      WithAbs.toAbs v.1 x := by
    apply (withAbsEquivInfinitePlaceSubfield v).injective
    rw [RingEquiv.apply_symm_apply]
    ext
    rfl
  calc
    infinitePlaceCompletionSubfieldRingEquiv v
        ((toInfinitePlaceSubfield v x : infinitePlaceSubfield v) :
          InfinitePlaceCompletionSubfield v)
      = (AbsoluteValue.Completion.equiv v.1).symm
          (UniformSpace.Completion.map (withAbsEquivInfinitePlaceSubfield v).symm
            ((toInfinitePlaceSubfield v x : infinitePlaceSubfield v) :
              InfinitePlaceCompletionSubfield v)) := rfl
    _ = (AbsoluteValue.Completion.equiv v.1).symm
          ((WithAbs.toAbs v.1 x : WithAbs v.1) : UniformSpace.Completion (WithAbs v.1)) := by
        have huc : UniformContinuous (withAbsEquivInfinitePlaceSubfield v).symm :=
          (isometryEquivInfinitePlaceSubfield v).symm.isometry.uniformContinuous
        exact congrArg (AbsoluteValue.Completion.equiv v.1).symm <|
          (UniformSpace.Completion.map_coe huc (toInfinitePlaceSubfield v x)).trans
            (congrArg ((↑) : WithAbs v.1 → UniformSpace.Completion (WithAbs v.1)) hsymm)
    _ = ((WithAbs.toAbs v.1 x : WithAbs v.1) : v.1.Completion) := by
        rw [AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.ofCompletion_coe]
    _ = (x : v.Completion) := rfl

@[no_expose]
private noncomputable def infinitePlaceAbstractCompletion {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    AbstractCompletion (infinitePlaceSubfield v) where
  space := v.Completion
  coe y := ((withAbsEquivInfinitePlaceSubfield v).symm y : v.Completion)
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := by
    have h1 : IsUniformInducing (withAbsEquivInfinitePlaceSubfield v).symm :=
      (isometryEquivInfinitePlaceSubfield v).symm.isometry.isUniformInducing
    have hcoe : ((↑) : WithAbs v.1 → v.Completion) =
        AbsoluteValue.Completion.ofCompletion ∘
          (UniformSpace.Completion.coe' :
            WithAbs v.1 → UniformSpace.Completion (WithAbs v.1)) := by
      funext x
      simp
    have h2 : IsUniformInducing ((↑) : WithAbs v.1 → v.Completion) := by
      rw [hcoe]
      exact (AbsoluteValue.Completion.isometry_ofCompletion v.1).isUniformInducing.comp
        (UniformSpace.Completion.isUniformInducing_coe _)
    exact h2.comp h1
  dense := by
    have hsurj : Function.Surjective (withAbsEquivInfinitePlaceSubfield v).symm :=
      (withAbsEquivInfinitePlaceSubfield v).symm.surjective
    exact (AbsoluteValue.Completion.denseRange_coe v.1).comp
      hsurj.denseRange (AbsoluteValue.Completion.continuous_coe v.1)

/-- Uniform isomorphism between `InfinitePlaceCompletionSubfield v` and `v.Completion`,
constructed via `AbstractCompletion.compareEquiv`. -/
@[no_expose]
noncomputable def infinitePlaceCompletionSubfieldUniformEquiv {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) :
    InfinitePlaceCompletionSubfield v ≃ᵤ v.Completion :=
  AbstractCompletion.compareEquiv UniformSpace.Completion.cPkg
    (infinitePlaceAbstractCompletion v)

/-- On embedded elements of `K`, `infinitePlaceCompletionSubfieldUniformEquiv v` agrees with the
canonical coercion `K → v.Completion`. -/
@[simp]
theorem infinitePlaceCompletionSubfieldUniformEquiv_coe {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (x : K) :
    infinitePlaceCompletionSubfieldUniformEquiv v
      ((toInfinitePlaceSubfield v x : infinitePlaceSubfield v) :
        InfinitePlaceCompletionSubfield v) =
      (x : v.Completion) := by
  have hcoe : ((toInfinitePlaceSubfield v x : infinitePlaceSubfield v) :
      InfinitePlaceCompletionSubfield v) =
      UniformSpace.Completion.cPkg.coe (toInfinitePlaceSubfield v x) :=
    rfl
  rw [infinitePlaceCompletionSubfieldUniformEquiv, hcoe]
  change UniformSpace.Completion.cPkg.compare (infinitePlaceAbstractCompletion v)
    (UniformSpace.Completion.cPkg.coe (toInfinitePlaceSubfield v x)) = (x : v.Completion)
  rw [UniformSpace.Completion.cPkg.compare_coe (infinitePlaceAbstractCompletion v)]
  change ((withAbsEquivInfinitePlaceSubfield v).symm (toInfinitePlaceSubfield v x) :
    v.Completion) = (x : v.Completion)
  have hsymm : (withAbsEquivInfinitePlaceSubfield v).symm (toInfinitePlaceSubfield v x) =
      WithAbs.toAbs v.1 x := by
    apply (withAbsEquivInfinitePlaceSubfield v).injective
    rw [RingEquiv.apply_symm_apply]
    ext
    rfl
  exact congrArg ((↑) : WithAbs v.1 → v.Completion) hsymm

/-- The uniform equivalence `infinitePlaceCompletionSubfieldUniformEquiv v` and the ring
equivalence `infinitePlaceCompletionSubfieldRingEquiv v` have the same underlying function. -/
theorem infinitePlaceCompletionSubfieldUniformEquiv_apply {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (z : InfinitePlaceCompletionSubfield v) :
    infinitePlaceCompletionSubfieldUniformEquiv v z =
      infinitePlaceCompletionSubfieldRingEquiv v z := by
  have hcont1 : Continuous (infinitePlaceCompletionSubfieldUniformEquiv v) :=
    (infinitePlaceCompletionSubfieldUniformEquiv v).uniformContinuous.continuous
  have hcont2 : Continuous (infinitePlaceCompletionSubfieldRingEquiv v) :=
    (infinitePlaceCompletionSubfieldIsometryEquiv v).continuous
  refine congr_fun (UniformSpace.Completion.ext hcont1 hcont2 fun y => ?_) z
  obtain ⟨x, hx⟩ := y.2
  have hy : y = toInfinitePlaceSubfield v x := Subtype.ext hx.symm
  rw [hy, infinitePlaceCompletionSubfieldUniformEquiv_coe,
    infinitePlaceCompletionSubfieldRingEquiv_coe]

end SubfieldCompletion

section Witnesses

/-- Standard real-valued Archimedean absolute value on `ℚ` induced by `ℚ →+* ℝ`. -/
noncomputable def ratAbsVal : AbsoluteValue ℚ ℝ :=
  inducedAbsVal (Rat.castHom ℝ) AbsoluteValue.abs

/-- Evaluating `ratAbsVal` at `q : ℚ` yields `|(q : ℝ)|`. -/
@[simp]
theorem ratAbsVal_apply (q : ℚ) : ratAbsVal q = |(q : ℝ)| :=
  rfl

/-- `WithAbsReal` instance on `ℚ` equipped with `ratAbsVal`. -/
noncomputable scoped instance instWithAbsRealRat : WithAbsReal ℚ where
  val := ratAbsVal

/-- The `WithAbsReal ℚ` instance is nontrivial, sending `-2` to `2`. -/
theorem rat_withAbsReal_witness :
    (inferInstance : WithAbsReal ℚ).val (-2 : ℚ) = 2 := by
  simp [WithAbsReal.val]

private noncomputable def gaussianRatToComplex : FractionRing GaussianInt →+* ℂ :=
  IsFractionRing.lift GaussianInt.toComplex_injective

private theorem gaussianRatToComplex_algebraMap (z : GaussianInt) :
    gaussianRatToComplex (algebraMap GaussianInt (FractionRing GaussianInt) z) = z :=
  IsFractionRing.lift_algebraMap GaussianInt.toComplex_injective z

private noncomputable def gaussianRatPlace :
    NumberField.InfinitePlace (FractionRing GaussianInt) :=
  NumberField.InfinitePlace.mk gaussianRatToComplex

private theorem gaussianRatPlace_isComplex : gaussianRatPlace.IsComplex := by
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
  change ¬ NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk gaussianRatToComplex)
  rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff]
  intro hconj
  have h1 := DFunLike.congr_fun hconj
    (algebraMap GaussianInt (FractionRing GaussianInt) Zsqrtd.sqrtd)
  simp only [NumberField.ComplexEmbedding.conjugate_coe_eq,
    gaussianRatToComplex_algebraMap, GaussianInt.toComplex_def, Zsqrtd.re_sqrtd,
    Int.cast_zero, Zsqrtd.im_sqrtd, Int.cast_one, one_mul, zero_add] at h1
  apply_fun Complex.im at h1
  simp only [Complex.conj_im, Complex.I_im] at h1
  norm_num at h1

private noncomputable def complexAbsVal : AbsoluteValue ℂ ℝ :=
  NumberField.place (RingHom.id ℂ)

private noncomputable scoped instance instWithAbsRealGaussianRat :
    WithAbsReal (FractionRing GaussianInt) where
  val := gaussianRatPlace.val

private theorem gaussianRat_withAbsReal_witness :
    gaussianRatPlace.IsComplex ∧
      (inferInstance : WithAbsReal (FractionRing GaussianInt)).val
        (algebraMap GaussianInt (FractionRing GaussianInt) ⟨3, 4⟩) = 5 := by
  refine ⟨gaussianRatPlace_isComplex, ?_⟩
  change ‖gaussianRatToComplex
    (algebraMap GaussianInt (FractionRing GaussianInt) ⟨3, 4⟩)‖ = 5
  rw [gaussianRatToComplex_algebraMap, GaussianInt.toComplex_def']
  have hsq : Complex.normSq (((3 : ℤ) : ℂ) + ((4 : ℤ) : ℂ) * Complex.I) = 25 := by
    simp [Complex.normSq]
    norm_num
  rw [Complex.norm_def, hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private noncomputable def withAbsComplexIsometryEquiv :
    WithAbs complexAbsVal ≃ᵢ ℂ where
  toEquiv := (WithAbs.equiv complexAbsVal).toEquiv
  isometry_toFun := AddMonoidHomClass.isometry_of_norm
    (WithAbs.equiv complexAbsVal).toRingHom fun x =>
      (WithAbs.norm_eq_apply_ofAbs complexAbsVal x).symm

private theorem gaussianRat_inducedAbsVal_locallyCompactSpace :
    LocallyCompactSpace (inducedAbsVal gaussianRatToComplex complexAbsVal).Completion :=
  let _ : CompleteSpace (WithAbs complexAbsVal) :=
    withAbsComplexIsometryEquiv.completeSpace_iff.mpr inferInstance
  let _ : LocallyCompactSpace (WithAbs complexAbsVal) :=
    withAbsComplexIsometryEquiv.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  inducedAbsVal_locallyCompactSpace complexAbsVal gaussianRatToComplex

private theorem gaussianInt_intCast (n : ℤ) : (⟨n, 0⟩ : GaussianInt) = n := by
  ext <;> simp

private theorem gaussianRat_numberField :
    NumberField (FractionRing GaussianInt) := by
  have hchar : CharZero (FractionRing GaussianInt) :=
    RingHom.charZero gaussianRatToComplex
  let ι : GaussianInt →+* FractionRing GaussianInt :=
    algebraMap GaussianInt (FractionRing GaussianInt)
  let i : FractionRing GaussianInt := ι Zsqrtd.sqrtd
  have hspan : Submodule.span ℚ ({1, i} : Set (FractionRing GaussianInt)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨num, den, hden0, rfl⟩ := IsFractionRing.div_surjective GaussianInt x
    have hden_ne_zero : den ≠ 0 := nonZeroDivisors.ne_zero hden0
    let conjDen : GaussianInt := ⟨den.re, -den.im⟩
    let prod : GaussianInt := num * conjDen
    have hden_ne : den.re ≠ 0 ∨ den.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hden_ne_zero (Zsqrtd.ext h.1 h.2)
    let normQ : ℚ := (den.re : ℚ) ^ 2 + (den.im : ℚ) ^ 2
    have hden_conj :
        ι den * ι conjDen = algebraMap ℚ (FractionRing GaussianInt) normQ := by
      rw [← map_mul]
      have hmul : den * conjDen = ⟨den.re * den.re + den.im * den.im, 0⟩ := by
        ext <;> simp [conjDen]
        ring
      rw [hmul, gaussianInt_intCast, map_intCast]
      simp only [normQ, map_add, map_pow, map_intCast]
      push_cast
      ring
    have hnum_conj : ι prod = (prod.re : ℚ) • (1 : FractionRing GaussianInt) +
        (prod.im : ℚ) • i := by
      have hdecomp : prod = ⟨prod.re, 0⟩ + ⟨0, prod.im⟩ := by
        ext <;> simp
      have h1 : ι ⟨prod.re, 0⟩ = (prod.re : ℚ) • (1 : FractionRing GaussianInt) := by
        rw [gaussianInt_intCast, map_intCast, Algebra.smul_def, mul_one, map_intCast]
      have h2 : ι ⟨0, prod.im⟩ = (prod.im : ℚ) • i := by
        have hmul : (⟨0, prod.im⟩ : GaussianInt) = ⟨prod.im, 0⟩ * Zsqrtd.sqrtd := by
          ext <;> simp
        rw [hmul, map_mul, gaussianInt_intCast, map_intCast, Algebra.smul_def, map_intCast]
      conv_lhs => rw [hdecomp, map_add, h1, h2]
    have hx_eq : ι num / ι den =
        ((prod.re : ℚ) / normQ) • (1 : FractionRing GaussianInt) +
        ((prod.im : ℚ) / normQ) • i := by
      have hι_conj : ι conjDen ≠ 0 := by
        intro hzero
        have h' := (map_eq_zero_iff ι (IsFractionRing.injective GaussianInt _)).mp hzero
        have hre : conjDen.re = 0 := congrArg Zsqrtd.re h'
        have him : conjDen.im = 0 := congrArg Zsqrtd.im h'
        rcases hden_ne with h1 | h2
        · exact h1 hre
        · exact h2 (neg_eq_zero.mp him)
      calc
        ι num / ι den = (ι num * ι conjDen) / (ι den * ι conjDen) :=
          (mul_div_mul_right _ _ hι_conj).symm
        _ = ι prod / algebraMap ℚ (FractionRing GaussianInt) normQ := by
          rw [← map_mul, hden_conj]
        _ = ((prod.re : ℚ) • (1 : FractionRing GaussianInt) + (prod.im : ℚ) • i) /
            algebraMap ℚ (FractionRing GaussianInt) normQ := by
          rw [hnum_conj]
        _ = ((prod.re : ℚ) / normQ) • (1 : FractionRing GaussianInt) +
            ((prod.im : ℚ) / normQ) • i := by
          simp only [Algebra.smul_def, map_div₀, mul_one]
          ring
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hfin : FiniteDimensional ℚ (FractionRing GaussianInt) :=
    (Module.Finite.iff_fg.mpr ⟨{1, i}, by simpa using hspan⟩).equiv Submodule.topEquiv
  exact ⟨⟩

private theorem gaussianRat_infiniteAdeleRing_locallyCompactSpace :
    LocallyCompactSpace (NumberField.InfiniteAdeleRing (FractionRing GaussianInt)) :=
  let _ := gaussianRat_numberField
  infiniteAdeleRing_locallyCompactSpace (FractionRing GaussianInt)

example :
    (inferInstance : WithAbsReal ℚ).val (-2 : ℚ) = 2 ∧
      gaussianRatPlace.IsComplex ∧
      (inferInstance : WithAbsReal (FractionRing GaussianInt)).val
        (algebraMap GaussianInt (FractionRing GaussianInt) ⟨3, 4⟩) = 5 ∧
      LocallyCompactSpace (inducedAbsVal gaussianRatToComplex complexAbsVal).Completion ∧
      LocallyCompactSpace (NumberField.InfiniteAdeleRing (FractionRing GaussianInt)) :=
  ⟨rat_withAbsReal_witness, gaussianRat_withAbsReal_witness.1,
    gaussianRat_withAbsReal_witness.2,
    gaussianRat_inducedAbsVal_locallyCompactSpace,
    gaussianRat_infiniteAdeleRing_locallyCompactSpace⟩

example :
    Nonempty (Field (CompletionCons ratAbsVal)) ∧
      Nonempty (Field (CompletionClass ratAbsVal)) ∧
      Nonempty (Field (CompletionCons gaussianRatPlace.val)) ∧
      Nonempty (Field (CompletionClass gaussianRatPlace.val)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

example (x : FractionRing GaussianInt) :
    infinitePlaceCompletionSubfieldUniformEquiv gaussianRatPlace
      ((toInfinitePlaceSubfield gaussianRatPlace x : infinitePlaceSubfield gaussianRatPlace) :
        InfinitePlaceCompletionSubfield gaussianRatPlace) =
      infinitePlaceCompletionSubfieldRingEquiv gaussianRatPlace
        ((toInfinitePlaceSubfield gaussianRatPlace x : infinitePlaceSubfield gaussianRatPlace) :
          InfinitePlaceCompletionSubfield gaussianRatPlace) :=
  infinitePlaceCompletionSubfieldUniformEquiv_apply gaussianRatPlace _

end Witnesses

end Papers.arxiv_2405_19270
