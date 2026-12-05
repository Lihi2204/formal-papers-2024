module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2402_08274.Preliminaries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Binary Totally Isotropic Subspaces and Covering Collection

This module formalizes the subspace dimension bound and covering-collection construction from
Section 3 of Dror Chawin and Ishay Haviv, *Nearly Orthogonal Sets over
Finite Fields* (`arXiv:2402.08274v1`), establishing Lemma 3.1.
All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08274.appendOneVec`,
  `Papers.arxiv_2402_08274.IsTotallyIsotropicSubmodule`,
  `Papers.arxiv_2402_08274.dotRestrictLinearMap`,
  `Papers.arxiv_2402_08274.orthogonalComplementSubmodule`,
  `Papers.arxiv_2402_08274.projFirstLinearMap`,
  `Papers.arxiv_2402_08274.submoduleToFinset`: lifting a binary vector `v : Fin t → ZMod 2` to
  `(v, 1) : Fin (t + 1) → ZMod 2`, totally isotropic subspaces, orthogonal complements, projection
  onto the first `t` coordinates, and finset conversion of binary subspaces.
- `Papers.arxiv_2402_08274.finrank_add_finrank_orthogonalComplementSubmodule`,
  `Papers.arxiv_2402_08274.finrank_le_div_two_of_isTotallyIsotropicSubmodule`,
  `Papers.arxiv_2402_08274.finrank_span_le_of_forall_dotProduct_ne_zero_zmod_two`,
  `Papers.arxiv_2402_08274.card_span_le_of_forall_dotProduct_ne_zero_zmod_two`: dimension and
  cardinality bounds (`finrank ≤ (t + 1) / 2` and `card ≤ 2 ^ ((t + 1) / 2)`) for subspaces
  spanned by pairwise non-orthogonal subsets of `Fin t → ZMod 2`.
- `Papers.arxiv_2402_08274.exists_subspace_collection_zmod_two`,
  `Papers.arxiv_2402_08274.exists_subspace_collection_zmod_two_rpow`: Lemma 3.1, constructing a
  collection `C` of at most `2 ^ (t ^ 2)` subsets of `Fin t → ZMod 2`, each of cardinality at most
  `2 ^ ((t + 1) / 2)`, covering every pairwise non-orthogonal subset `A ⊆ Fin t → ZMod 2`.

## Source correspondence

Corresponds to `nearly.tex` (`arXiv:2402.08274v1`), Section 3, Lemma 3.1:
`appendOneVec`, `IsTotallyIsotropicSubmodule`, `dotRestrictLinearMap`,
`orthogonalComplementSubmodule`, `finrank_add_finrank_orthogonalComplementSubmodule`,
`finrank_le_div_two_of_isTotallyIsotropicSubmodule`, `projFirstLinearMap`,
`finrank_span_le_of_forall_dotProduct_ne_zero_zmod_two`, `submoduleToFinset`,
`exists_subspace_collection_zmod_two`, and `exists_subspace_collection_zmod_two_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### 1. Totally Isotropic Lifts and Lemma 3.1 -/

section LemmaCollectionCF2

/-- Appends a `1` entry at the end of a binary vector `v : Fin t → ZMod 2`, producing
`(v, 1) : Fin (t + 1) → ZMod 2`. -/
def appendOneVec {t : ℕ} (v : Fin t → ZMod 2) : Fin (t + 1) → ZMod 2 :=
  Fin.snoc v 1

/-- Definitional unfolding of `appendOneVec`. -/
lemma appendOneVec_def {t : ℕ} (v : Fin t → ZMod 2) :
    appendOneVec v = Fin.snoc v 1 := by
  rfl

/-- Evaluation of `appendOneVec v` at `Fin.castSucc i`. -/
@[simp, grind =]
lemma appendOneVec_castSucc {t : ℕ} (v : Fin t → ZMod 2) (i : Fin t) :
    appendOneVec v (Fin.castSucc i) = v i := by
  simp [appendOneVec]

/-- Evaluation of `appendOneVec v` at `Fin.last t`. -/
@[simp, grind =]
lemma appendOneVec_last {t : ℕ} (v : Fin t → ZMod 2) :
    appendOneVec v (Fin.last t) = 1 := by
  simp [appendOneVec]

/-- The dot product of two lifted vectors `appendOneVec v₁` and `appendOneVec v₂` equals
`v₁ ⬝ᵥ v₂ + 1`. -/
@[simp, grind =]
theorem dotProduct_appendOneVec {t : ℕ} (v₁ v₂ : Fin t → ZMod 2) :
    appendOneVec v₁ ⬝ᵥ appendOneVec v₂ = v₁ ⬝ᵥ v₂ + 1 := by
  simp [dotProduct, Fin.sum_univ_castSucc, appendOneVec]

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

/-- Over `ZMod 2`, if `v₁ ⬝ᵥ v₂ ≠ 0`, then `appendOneVec v₁` and `appendOneVec v₂` are
orthogonal. -/
theorem dotProduct_appendOneVec_eq_zero_of_ne_zero {t : ℕ} {v₁ v₂ : Fin t → ZMod 2}
    (h : v₁ ⬝ᵥ v₂ ≠ 0) :
    appendOneVec v₁ ⬝ᵥ appendOneVec v₂ = 0 := by
  rw [dotProduct_appendOneVec, zmod_two_eq_one_of_ne_zero h]
  decide

/-- A submodule `W : Submodule F (Fin n → F)` is totally isotropic with respect to the standard
dot product when `u ⬝ᵥ w = 0` for all `u ∈ W` and `w ∈ W`. -/
def IsTotallyIsotropicSubmodule {n : ℕ} {F : Type*} [Semiring F]
    (W : Submodule F (Fin n → F)) : Prop :=
  ∀ u ∈ W, ∀ w ∈ W, u ⬝ᵥ w = 0

/-- Definitional unfolding of `IsTotallyIsotropicSubmodule`. -/
lemma isTotallyIsotropicSubmodule_def {n : ℕ} {F : Type*} [Semiring F]
    (W : Submodule F (Fin n → F)) :
    IsTotallyIsotropicSubmodule W = (∀ u ∈ W, ∀ w ∈ W, u ⬝ᵥ w = 0) := by
  rfl

/-- Characterization of `IsTotallyIsotropicSubmodule`. -/
@[simp, grind =]
lemma isTotallyIsotropicSubmodule_iff {n : ℕ} {F : Type*} [Semiring F]
    (W : Submodule F (Fin n → F)) :
    IsTotallyIsotropicSubmodule W ↔ ∀ u ∈ W, ∀ w ∈ W, u ⬝ᵥ w = 0 := by
  rfl

/-- If every pair of vectors in `S : Set (Fin n → F)` is orthogonal (including self-pairs), then
`Submodule.span F S` is totally isotropic. -/
theorem isTotallyIsotropicSubmodule_span_of_forall {n : ℕ} {F : Type*} [CommSemiring F]
    {S : Set (Fin n → F)} (h : ∀ u ∈ S, ∀ w ∈ S, u ⬝ᵥ w = 0) :
    IsTotallyIsotropicSubmodule (Submodule.span F S) := by
  intro u hu w hw
  induction hu using Submodule.span_induction with
  | mem x hx =>
    induction hw using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact dotProduct_zero x
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [dotProduct_add, ih₁, ih₂, add_zero]
    | smul c y _ ih => rw [dotProduct_smul, ih, smul_zero]
  | zero => exact zero_dotProduct w
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_dotProduct, ih₁, ih₂, add_zero]
  | smul c x _ ih => rw [smul_dotProduct, ih, smul_zero]

/-- For any `A : Finset (Fin t → ZMod 2)` with `∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0`, the lifted set
`A' = appendOneVec '' A` spans a totally isotropic submodule of `Fin (t + 1) → ZMod 2`. -/
theorem isTotallyIsotropicSubmodule_span_appendOneVec {t : ℕ} {A : Finset (Fin t → ZMod 2)}
    (hA : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) :
    IsTotallyIsotropicSubmodule
      (Submodule.span (ZMod 2) (appendOneVec '' (A : Set (Fin t → ZMod 2)))) := by
  refine isTotallyIsotropicSubmodule_span_of_forall ?_
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
  exact dotProduct_appendOneVec_eq_zero_of_ne_zero (hA v₁ hv₁ v₂ hv₂)

/-- The linear map `(Fin n → F) →ₗ[F] (W →ₗ[F] F)` sending `x : Fin n → F` to the linear
functional `w : W ↦ x ⬝ᵥ w.1`. -/
def dotRestrictLinearMap {n : ℕ} {F : Type*} [CommSemiring F]
    (W : Submodule F (Fin n → F)) :
    (Fin n → F) →ₗ[F] (W →ₗ[F] F) where
  toFun x :=
    { toFun := fun w ↦ x ⬝ᵥ w.1
      map_add' := fun w₁ w₂ ↦ by simp [dotProduct_add]
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }
  map_add' x₁ x₂ := by
    ext w
    simp [add_dotProduct]
  map_smul' c x := by
    ext w
    simp [smul_dotProduct]

/-- Evaluation of `dotRestrictLinearMap W`. -/
@[simp, grind =]
lemma dotRestrictLinearMap_apply {n : ℕ} {F : Type*} [CommSemiring F]
    (W : Submodule F (Fin n → F)) (x : Fin n → F) (w : W) :
    dotRestrictLinearMap W x w = x ⬝ᵥ w.1 := by
  rfl

/-- The orthogonal complement `W^⊥` of a submodule `W : Submodule F (Fin n → F)` with respect to
the standard dot product `⬝ᵥ`, defined as the kernel of `dotRestrictLinearMap W`. -/
def orthogonalComplementSubmodule {n : ℕ} {F : Type*} [CommSemiring F]
    (W : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  LinearMap.ker (dotRestrictLinearMap W)

/-- Definitional unfolding of `orthogonalComplementSubmodule`. -/
lemma orthogonalComplementSubmodule_def {n : ℕ} {F : Type*} [CommSemiring F]
    (W : Submodule F (Fin n → F)) :
    orthogonalComplementSubmodule W = LinearMap.ker (dotRestrictLinearMap W) := by
  rfl

/-- Membership characterization for `orthogonalComplementSubmodule`. -/
@[simp, grind =]
lemma mem_orthogonalComplementSubmodule_iff {n : ℕ} {F : Type*} [CommSemiring F]
    {W : Submodule F (Fin n → F)} {x : Fin n → F} :
    x ∈ orthogonalComplementSubmodule W ↔ ∀ w ∈ W, x ⬝ᵥ w = 0 := by
  rw [orthogonalComplementSubmodule_def, LinearMap.mem_ker, LinearMap.ext_iff]
  exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h ⟨w, hw⟩ ↦ h w hw⟩

/-- A submodule `W` is totally isotropic if and only if `W ≤ orthogonalComplementSubmodule W`. -/
theorem le_orthogonalComplementSubmodule_of_isTotallyIsotropicSubmodule {n : ℕ} {F : Type*}
    [CommSemiring F] {W : Submodule F (Fin n → F)} (hW : IsTotallyIsotropicSubmodule W) :
    W ≤ orthogonalComplementSubmodule W := by
  intro u hu
  rw [mem_orthogonalComplementSubmodule_iff]
  exact fun w hw ↦ hW u hu w hw

/-- Surjectivity of `dotRestrictLinearMap W` over a field `F`. -/
theorem dotRestrictLinearMap_surjective {n : ℕ} {F : Type*} [Field F]
    (W : Submodule F (Fin n → F)) :
    Function.Surjective (dotRestrictLinearMap W) := by
  intro g
  obtain ⟨p, hp⟩ :=
    W.subtype.exists_leftInverse_of_injective (by rw [Submodule.ker_subtype])
  let f : (Fin n → F) →ₗ[F] F := g.comp p
  let x : Fin n → F := fun i ↦ f (Pi.single i 1)
  refine ⟨x, ?_⟩
  ext w
  rw [dotRestrictLinearMap_apply]
  have hw_eq : (w : Fin n → F) = ∑ i : Fin n, (w : Fin n → F) i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hfx : f w.1 = x ⬝ᵥ w.1 := by
    conv_lhs => rw [hw_eq]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, x]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hpw : p w.1 = w := LinearMap.congr_fun hp w
  calc x ⬝ᵥ w.1 = f w.1 := hfx.symm
    _ = g (p w.1) := rfl
    _ = g w := by rw [hpw]

/-- Dimension identity `dim(W) + dim(W^⊥) = n` for any submodule `W : Submodule F (Fin n → F)`
over a field `F`. -/
theorem finrank_add_finrank_orthogonalComplementSubmodule {n : ℕ} {F : Type*} [Field F]
    (W : Submodule F (Fin n → F)) :
    Module.finrank F W + Module.finrank F (orthogonalComplementSubmodule W) = n := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotRestrictLinearMap W)
  have hrange : LinearMap.range (dotRestrictLinearMap W) = ⊤ :=
    LinearMap.range_eq_top.mpr (dotRestrictLinearMap_surjective W)
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrk
  exact hrk

/-- Any totally isotropic submodule `W : Submodule F (Fin n → F)` over a field `F` satisfies
`2 * Module.finrank F W ≤ n`. -/
theorem two_mul_finrank_le_of_isTotallyIsotropicSubmodule {n : ℕ} {F : Type*} [Field F]
    {W : Submodule F (Fin n → F)} (hW : IsTotallyIsotropicSubmodule W) :
    2 * Module.finrank F W ≤ n := by
  have hle : Module.finrank F W ≤ Module.finrank F (orthogonalComplementSubmodule W) :=
    Submodule.finrank_mono (le_orthogonalComplementSubmodule_of_isTotallyIsotropicSubmodule hW)
  have hsum := finrank_add_finrank_orthogonalComplementSubmodule W
  omega

/-- Any totally isotropic submodule `W : Submodule F (Fin n → F)` over a field `F` has dimension
`Module.finrank F W ≤ n / 2`. -/
theorem finrank_le_div_two_of_isTotallyIsotropicSubmodule {n : ℕ} {F : Type*} [Field F]
    {W : Submodule F (Fin n → F)} (hW : IsTotallyIsotropicSubmodule W) :
    Module.finrank F W ≤ n / 2 := by
  have h := two_mul_finrank_le_of_isTotallyIsotropicSubmodule hW
  omega

/-- For any `A : Finset (Fin t → ZMod 2)` with `∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0`, the submodule
of `Fin (t + 1) → ZMod 2` spanned by `appendOneVec '' A` has dimension at most `(t + 1) / 2`. -/
theorem finrank_span_appendOneVec_le {t : ℕ} {A : Finset (Fin t → ZMod 2)}
    (hA : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (appendOneVec '' (A : Set (Fin t → ZMod 2)))) ≤ (t + 1) / 2 :=
  finrank_le_div_two_of_isTotallyIsotropicSubmodule
    (isTotallyIsotropicSubmodule_span_appendOneVec hA)

/-- The linear projection `(Fin (t + 1) → F) →ₗ[F] (Fin t → F)` onto the first `t` coordinates
(omitting the last coordinate). -/
def projFirstLinearMap (t : ℕ) {F : Type*} [Semiring F] :
    (Fin (t + 1) → F) →ₗ[F] (Fin t → F) where
  toFun u i := u (Fin.castSucc i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `projFirstLinearMap`. -/
lemma projFirstLinearMap_def (t : ℕ) {F : Type*} [Semiring F] (u : Fin (t + 1) → F) :
    projFirstLinearMap t u = fun i ↦ u (Fin.castSucc i) := by
  rfl

/-- Evaluation of `projFirstLinearMap t u` at `i : Fin t`. -/
@[simp, grind =]
lemma projFirstLinearMap_apply (t : ℕ) {F : Type*} [Semiring F] (u : Fin (t + 1) → F)
    (i : Fin t) :
    projFirstLinearMap t u i = u (Fin.castSucc i) := by
  rfl

/-- Projecting `appendOneVec v` onto the first `t` coordinates recovers `v`. -/
@[simp, grind =]
lemma projFirstLinearMap_appendOneVec {t : ℕ} (v : Fin t → ZMod 2) :
    projFirstLinearMap t (appendOneVec v) = v := by
  ext i
  simp

/-- The projection onto the first `t` coordinates of the subspace spanned by `appendOneVec '' A`
equals `Submodule.span (ZMod 2) A`. -/
theorem map_projFirstLinearMap_span_appendOneVec {t : ℕ} (A : Finset (Fin t → ZMod 2)) :
    (Submodule.span (ZMod 2) (appendOneVec '' (A : Set (Fin t → ZMod 2)))).map
      (projFirstLinearMap t) =
      Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2)) := by
  rw [Submodule.map_span, ← Set.image_comp]
  have hcomp :
      (projFirstLinearMap t ∘ appendOneVec : (Fin t → ZMod 2) → (Fin t → ZMod 2)) = id := by
    funext v
    exact projFirstLinearMap_appendOneVec v
  rw [hcomp, Set.image_id]

/-- For any `A : Finset (Fin t → ZMod 2)` with `∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0`, the subspace
`Submodule.span (ZMod 2) A` has dimension at most `(t + 1) / 2`. -/
theorem finrank_span_le_of_forall_dotProduct_ne_zero_zmod_two {t : ℕ}
    {A : Finset (Fin t → ZMod 2)} (hA : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2))) ≤
      (t + 1) / 2 := by
  rw [← map_projFirstLinearMap_span_appendOneVec A]
  exact (Submodule.finrank_map_le (projFirstLinearMap t) _).trans
    (finrank_span_appendOneVec_le hA)

/-- The underlying `Finset (Fin t → ZMod 2)` of a submodule
`U : Submodule (ZMod 2) (Fin t → ZMod 2)`. -/
noncomputable def submoduleToFinset {t : ℕ}
    (U : Submodule (ZMod 2) (Fin t → ZMod 2)) : Finset (Fin t → ZMod 2) := by
  classical
  exact (U : Set (Fin t → ZMod 2)).toFinset

/-- Membership characterization for `submoduleToFinset`. -/
@[simp, grind =]
lemma mem_submoduleToFinset_iff {t : ℕ}
    {U : Submodule (ZMod 2) (Fin t → ZMod 2)} {v : Fin t → ZMod 2} :
    v ∈ submoduleToFinset U ↔ v ∈ U := by
  classical
  simp [submoduleToFinset]

/-- Any submodule `U : Submodule (ZMod 2) (Fin t → ZMod 2)` has cardinality
`(submoduleToFinset U).card = 2 ^ Module.finrank (ZMod 2) U`. -/
theorem card_submoduleToFinset_zmod_two {t : ℕ}
    (U : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    (submoduleToFinset U).card = 2 ^ Module.finrank (ZMod 2) U := by
  classical
  dsimp only [submoduleToFinset]
  rw [Set.toFinset_card]
  let b := Module.Free.chooseBasis (ZMod 2) U
  change Fintype.card U = 2 ^ Module.finrank (ZMod 2) U
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
    Module.finrank_eq_card_chooseBasisIndex]

/-- For any `A : Finset (Fin t → ZMod 2)` with `∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0`, the subspace
`Submodule.span (ZMod 2) A` has cardinality at most `2 ^ ((t + 1) / 2)`. -/
theorem card_span_le_of_forall_dotProduct_ne_zero_zmod_two {t : ℕ}
    {A : Finset (Fin t → ZMod 2)} (hA : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) :
    (submoduleToFinset (Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2)))).card ≤
      2 ^ ((t + 1) / 2) := by
  rw [card_submoduleToFinset_zmod_two]
  exact Nat.pow_le_pow_right (by decide)
    (finrank_span_le_of_forall_dotProduct_ne_zero_zmod_two hA)

/-- Any finite subset `A : Finset (Fin t → ZMod 2)` of pairwise non-orthogonal,
non-self-orthogonal vectors satisfies `A.card ≤ 2 ^ ((t + 1) / 2)`. -/
theorem card_le_of_forall_dotProduct_ne_zero_zmod_two {t : ℕ}
    {A : Finset (Fin t → ZMod 2)} (hA : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) :
    A.card ≤ 2 ^ ((t + 1) / 2) := by
  have hsub : A ⊆ submoduleToFinset (Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2))) := by
    intro v hv
    rw [mem_submoduleToFinset_iff]
    exact Submodule.subset_span hv
  exact (Finset.card_le_card hsub).trans (card_span_le_of_forall_dotProduct_ne_zero_zmod_two hA)

private lemma exists_tuple_span_eq_of_finrank_le {t r : ℕ}
    (U : Submodule (ZMod 2) (Fin t → ZMod 2)) (hU : Module.finrank (ZMod 2) U ≤ r) :
    ∃ f : Fin r → Fin t → ZMod 2,
      Submodule.span (ZMod 2) (Set.range f) = U := by
  classical
  let b := Module.Free.chooseBasis (ZMod 2) U
  let I := Module.Free.ChooseBasisIndex (ZMod 2) U
  have hcardI : Fintype.card I = Module.finrank (ZMod 2) U :=
    (Module.finrank_eq_card_chooseBasisIndex (ZMod 2) U).symm
  have hcard_le : Fintype.card I ≤ r := hcardI.trans_le hU
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let f : Fin r → Fin t → ZMod 2 := fun j ↦
    if hj : j.1 < Fintype.card I then (b (e.symm ⟨j.1, hj⟩)).1 else 0
  refine ⟨f, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only [f]
    split_ifs with hj
    · exact (b (e.symm ⟨j.1, hj⟩)).2
    · exact U.zero_mem
  · intro u hu
    have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span (ZMod 2) (Set.range b) := by
      rw [b.span_eq]
      trivial
    have hmap := Submodule.mem_map_of_mem hmem (f := U.subtype)
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨i, rfl⟩
    have hi_lt : (e i).1 < r := (e i).isLt.trans_le hcard_le
    refine ⟨⟨(e i).1, hi_lt⟩, ?_⟩
    dsimp only [f, Function.comp_apply]
    split_ifs with hj
    · simp
    · exact False.elim (hj (e i).isLt)

/-- Subspace covering collection over `ZMod 2`: for every `t : ℕ`, there exists a collection
`C : Finset (Finset (Fin t → ZMod 2))` of subsets of `Fin t → ZMod 2` such that
`C.card ≤ 2 ^ (t ^ 2)`, every `c ∈ C` satisfies `c.card ≤ 2 ^ ((t + 1) / 2)`, and every pairwise
non-orthogonal subset `A : Finset (Fin t → ZMod 2)` is contained in some `c ∈ C`. -/
theorem exists_subspace_collection_zmod_two (t : ℕ) :
    ∃ C : Finset (Finset (Fin t → ZMod 2)),
      C.card ≤ 2 ^ (t ^ 2) ∧
      (∀ c ∈ C, c.card ≤ 2 ^ ((t + 1) / 2)) ∧
      (∀ A : Finset (Fin t → ZMod 2),
        (∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) →
        ∃ c ∈ C, A ⊆ c) := by
  classical
  let r := (t + 1) / 2
  let Tuple := Fin r → Fin t → ZMod 2
  let spanFinset : Tuple → Finset (Fin t → ZMod 2) :=
    fun f ↦ submoduleToFinset (Submodule.span (ZMod 2) (Set.range f))
  let C : Finset (Finset (Fin t → ZMod 2)) := Finset.univ.image spanFinset
  refine ⟨C, ?_, ?_, ?_⟩
  · have hcard_tuple : Fintype.card Tuple = 2 ^ (t * r) := by
      simp only [Tuple, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    have htr : t * r ≤ t ^ 2 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · have hr : r ≤ t := by omega
        calc t * r ≤ t * t := Nat.mul_le_mul_left t hr
          _ = t ^ 2 := (sq t).symm
    calc C.card ≤ (Finset.univ : Finset Tuple).card := Finset.card_image_le
      _ = 2 ^ (t * r) := by rw [Finset.card_univ, hcard_tuple]
      _ ≤ 2 ^ (t ^ 2) := Nat.pow_le_pow_right (by decide) htr
  · intro c hc
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hc
    dsimp only [spanFinset]
    rw [card_submoduleToFinset_zmod_two]
    refine Nat.pow_le_pow_right (by decide) ?_
    exact (finrank_span_le_card (Set.range f)).trans
      (by rw [Set.toFinset_card]; exact (Fintype.card_range_le f).trans (by simp [r]))
  · intro A hA
    let U := Submodule.span (ZMod 2) (A : Set (Fin t → ZMod 2))
    have hU : Module.finrank (ZMod 2) U ≤ r :=
      finrank_span_le_of_forall_dotProduct_ne_zero_zmod_two hA
    obtain ⟨f, hf⟩ := exists_tuple_span_eq_of_finrank_le U hU
    refine ⟨spanFinset f, Finset.mem_image_of_mem _ (Finset.mem_univ f), ?_⟩
    intro v hv
    dsimp only [spanFinset]
    rw [hf, mem_submoduleToFinset_iff]
    exact Submodule.subset_span hv

/-- Real-exponent variant of the subspace covering collection over `ZMod 2`, expressing the member
size bound as `(c.card : ℝ) ≤ (2 : ℝ) ^ (((t : ℝ) + 1) / 2)`. -/
theorem exists_subspace_collection_zmod_two_rpow (t : ℕ) :
    ∃ C : Finset (Finset (Fin t → ZMod 2)),
      C.card ≤ 2 ^ (t ^ 2) ∧
      (∀ c ∈ C, (c.card : ℝ) ≤ (2 : ℝ) ^ (((t : ℝ) + 1) / 2)) ∧
      (∀ A : Finset (Fin t → ZMod 2),
        (∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ⬝ᵥ v₂ ≠ 0) →
        ∃ c ∈ C, A ⊆ c) := by
  obtain ⟨C, hCcard, hcmem, hcov⟩ := exists_subspace_collection_zmod_two t
  refine ⟨C, hCcard, fun c hc ↦ ?_, hcov⟩
  have hle : (c.card : ℝ) ≤ ((2 ^ ((t + 1) / 2) : ℕ) : ℝ) := by
    exact_mod_cast hcmem c hc
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hle
  refine hle.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hdiv : 2 * ((t + 1) / 2) ≤ t + 1 := Nat.mul_div_le (t + 1) 2
  have hdivR : (2 : ℝ) * (((t + 1) / 2 : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by
    exact_mod_cast hdiv
  linarith

end LemmaCollectionCF2

end Papers.arxiv_2402_08274
