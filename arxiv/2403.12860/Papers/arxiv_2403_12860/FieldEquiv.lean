module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.GeneralPosition

import PaperLib.LinearAlgebra.Projectivization.Subspace

/-!
# Base-Ring Equivalence Transfer for Affine and Projective Spaces

Transfers `AffineSpaceOn` and `ProjectiveSpaceOn` structures (along with orthogovality,
hyperplane-orthogovality, askewness, and half-dimension-orthogovality) across base-ring
isomorphisms `σ : K₁ ≃+* K₂` and across finite fields of equal cardinality, formalized under
standard Lean axioms for Mark Saaltink, *Mutually orthogoval projective and affine spaces*
(`arXiv:2403.12860v1`).

## Main declarations

- `Papers.«arxiv-2403.12860».AffineSpaceOn.equivRingEquiv`
- `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.equivRingEquiv`
- `Papers.«arxiv-2403.12860».ringEquivOfFiniteFieldCardEq`

## Source correspondence

- `higher-dimensions.tex`: Section 1 canonical identification of
  $\mathbb{F}_q$ up to field isomorphism in $\mathrm{AG}(d, \mathbb{F}_q)$ and
  $\mathrm{PG}(d, \mathbb{F}_q)$.

-/

public section

namespace Papers.arxiv_2403_12860

open scoped Affine LinearAlgebra.Projectivization

section RingEquivTransfer

local instance instRingHomInvPairRingEquiv {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (σ : K₁ ≃+* K₂) : RingHomInvPair σ.toRingHom σ.symm.toRingHom where
  comp_eq := RingHom.ext fun x ↦ σ.symm_apply_apply x
  comp_eq₂ := RingHom.ext fun x ↦ σ.apply_symm_apply x

local instance instRingHomInvPairRingEquivSymm {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (σ : K₁ ≃+* K₂) : RingHomInvPair σ.symm.toRingHom σ.toRingHom where
  comp_eq := RingHom.ext fun x ↦ σ.apply_symm_apply x
  comp_eq₂ := RingHom.ext fun x ↦ σ.symm_apply_apply x

local instance instRingHomSurjectiveRingEquiv {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (σ : K₁ ≃+* K₂) : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩

private def piSemilinearEquiv {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (d : ℕ) (σ : K₁ ≃+* K₂) : (Fin d → K₁) ≃ₛₗ[σ.toRingHom] (Fin d → K₂) where
  toFun v i := σ (v i)
  invFun w i := σ.symm (w i)
  left_inv v := funext fun i ↦ σ.symm_apply_apply (v i)
  right_inv w := funext fun i ↦ σ.apply_symm_apply (w i)
  map_add' u v := funext fun i ↦ σ.map_add (u i) (v i)
  map_smul' c v := funext fun i ↦ σ.map_mul c (v i)

private lemma symm_piSemilinearEquiv {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (d : ℕ) (σ : K₁ ≃+* K₂) :
    (piSemilinearEquiv d σ).symm = piSemilinearEquiv d σ.symm := rfl

private lemma finrank_map_piSemilinearEquiv {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    {d : ℕ} (σ : K₁ ≃+* K₂) (V : Submodule K₁ (Fin d → K₁)) :
    Module.finrank K₂ (V.map (piSemilinearEquiv d σ).toLinearMap) = Module.finrank K₁ V := by
  classical
  let b := Module.Basis.ofVectorSpace K₁ V
  let eSub := (piSemilinearEquiv d σ).submoduleMap V
  let repr₂ : (V.map (piSemilinearEquiv d σ).toLinearMap) ≃ₗ[K₂]
      (Module.Basis.ofVectorSpaceIndex K₁ V →₀ K₂) :=
    { toFun := fun w ↦ (b.repr (eSub.symm w)).mapRange σ σ.map_zero
      invFun := fun f ↦ eSub (b.repr.symm (f.mapRange σ.symm σ.symm.map_zero))
      left_inv := fun w ↦ by
        dsimp only
        have h : ((b.repr (eSub.symm w)).mapRange σ σ.map_zero).mapRange
            σ.symm σ.symm.map_zero = b.repr (eSub.symm w) := by
          ext i; simp
        rw [h, b.repr.symm_apply_apply, eSub.apply_symm_apply]
      right_inv := fun f ↦ by
        dsimp only
        rw [eSub.symm_apply_apply, b.repr.apply_symm_apply]
        ext i; simp
      map_add' := fun w₁ w₂ ↦ by
        ext i
        rw [Finsupp.mapRange_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.mapRange_apply,
          Finsupp.mapRange_apply, map_add, map_add, Finsupp.coe_add, Pi.add_apply, map_add]
      map_smul' := fun c w ↦ by
        ext i
        have hsm : eSub.symm (c • w) = (σ.symm c) • eSub.symm w := eSub.symm.map_smulₛₗ c w
        rw [Finsupp.mapRange_apply, RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, Finsupp.mapRange_apply, hsm, LinearEquiv.map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, σ.apply_symm_apply] }
  let b₂ : Module.Basis (Module.Basis.ofVectorSpaceIndex K₁ V) K₂
      (V.map (piSemilinearEquiv d σ).toLinearMap) := Module.Basis.ofRepr repr₂
  have _ : Fintype (Module.Basis.ofVectorSpaceIndex K₁ V) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis b₂, Module.finrank_eq_card_basis b]

private lemma image_stdAffineFlatsOfDim_sub {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] (d j : ℕ) (σ : K₁ ≃+* K₂) :
    (Set.image (piSemilinearEquiv d σ)) '' stdAffineFlatsOfDim K₁ d j ⊆
      stdAffineFlatsOfDim K₂ d j := by
  rintro _ ⟨_, ⟨W, ⟨p₀, hp₀⟩, hdim, rfl⟩, rfl⟩
  let φ := piSemilinearEquiv d σ
  let V₂ := W.direction.map φ.toLinearMap
  let W₂ : AffineSubspace K₂ (Fin d → K₂) := AffineSubspace.mk' (φ p₀) V₂
  refine ⟨W₂, ⟨φ p₀, AffineSubspace.self_mem_mk' _ _⟩, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk', finrank_map_piSemilinearEquiv σ W.direction, hdim]
  · ext y; simp only [W₂, V₂, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_map, Set.mem_image]
    constructor
    · rintro ⟨u, hu, huy⟩
      refine ⟨p₀ + u, ?_, ?_⟩
      · simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hu hp₀
      · have huy' : φ u = y - φ p₀ := huy
        rw [map_add, huy', add_sub_cancel]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - p₀, AffineSubspace.vsub_mem_direction hx hp₀, map_sub φ x p₀⟩

private lemma image_stdAffineFlatsOfDim_piSemilinearEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] (d j : ℕ) (σ : K₁ ≃+* K₂) :
    (Set.image (piSemilinearEquiv d σ)) '' stdAffineFlatsOfDim K₁ d j =
      stdAffineFlatsOfDim K₂ d j := by
  refine Set.Subset.antisymm (image_stdAffineFlatsOfDim_sub d j σ) (fun s hs ↦ ?_)
  have himg : (piSemilinearEquiv d σ.symm) '' s ∈ stdAffineFlatsOfDim K₁ d j :=
    image_stdAffineFlatsOfDim_sub d j σ.symm ⟨s, hs, rfl⟩
  refine ⟨(piSemilinearEquiv d σ.symm) '' s, himg, ?_⟩
  have hcomp : ∀ z : Fin d → K₂, piSemilinearEquiv d σ (piSemilinearEquiv d σ.symm z) = z :=
    fun z ↦ funext fun i ↦ σ.apply_symm_apply (z i)
  rw [Set.image_image]
  ext y; simp only [Set.mem_image, hcomp, exists_eq_right]

private lemma image_stdProjectiveFlatsOfRank_sub {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] (d r : ℕ) (σ : K₁ ≃+* K₂) :
    (Set.image (Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ))) ''
      stdProjectiveFlatsOfRank K₁ d r ⊆ stdProjectiveFlatsOfRank K₂ d r := by
  rintro _ ⟨_, ⟨W, hdim, rfl⟩, rfl⟩
  let φ := piSemilinearEquiv (d + 1) σ
  refine ⟨Projectivization.Subspace.map φ.toLinearMap φ.injective W, ?_, ?_⟩
  · rw [Projectivization.Subspace.submodule_map, finrank_map_piSemilinearEquiv σ W.submodule, hdim]
  · rw [Projectivization.Subspace.coe_map]
    ext p
    simp only [Set.mem_image, SetLike.mem_coe, ← Projectivization.semilinearMapEquiv_apply]
    exact Iff.rfl

private lemma image_stdProjectiveFlatsOfRank_semilinear {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] (d r : ℕ) (σ : K₁ ≃+* K₂) :
    (Set.image (Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ))) ''
      stdProjectiveFlatsOfRank K₁ d r = stdProjectiveFlatsOfRank K₂ d r := by
  refine Set.Subset.antisymm (image_stdProjectiveFlatsOfRank_sub d r σ) (fun s hs ↦ ?_)
  let ψ := Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ.symm)
  have himg : ψ '' s ∈ stdProjectiveFlatsOfRank K₁ d r :=
    image_stdProjectiveFlatsOfRank_sub d r σ.symm ⟨s, hs, rfl⟩
  refine ⟨ψ '' s, himg, ?_⟩
  have hcomp : ∀ q : ℙ K₂ (Fin (d + 1) → K₂),
      Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ) (ψ q) = q := fun q ↦ by
    change Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ)
      (Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ).symm q) = q
    rw [← Projectivization.semilinearMapEquiv_symm]
    exact (Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ)).apply_symm_apply q
  rw [Set.image_image]
  ext p; simp only [Set.mem_image, hcomp, exists_eq_right]

/-- Equivalence `AffineSpaceOn K₁ d X ≃ AffineSpaceOn K₂ d X` induced by a ring equivalence
`σ : K₁ ≃+* K₂`, preserving every flat family `.subspaces j` identically on `X`. -/
def AffineSpaceOn.equivRingEquiv {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    {d : ℕ} {X : Type*} (σ : K₁ ≃+* K₂) : AffineSpaceOn K₁ d X ≃ AffineSpaceOn K₂ d X where
  toFun S := ⟨S.val, by
    obtain ⟨e, he⟩ := S.property
    refine ⟨(piSemilinearEquiv d σ.symm).toEquiv.trans e, fun j ↦ ?_⟩
    rw [he j, ← image_stdAffineFlatsOfDim_piSemilinearEquiv d j σ.symm, Set.image_image]
    refine Set.image_congr fun s _ ↦ ?_
    rw [Set.image_image]; rfl⟩
  invFun S := ⟨S.val, by
    obtain ⟨e, he⟩ := S.property
    refine ⟨(piSemilinearEquiv d σ).toEquiv.trans e, fun j ↦ ?_⟩
    rw [he j, ← image_stdAffineFlatsOfDim_piSemilinearEquiv d j σ, Set.image_image]
    refine Set.image_congr fun s _ ↦ ?_
    rw [Set.image_image]; rfl⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp] lemma AffineSpaceOn.subspaces_equivRingEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d j : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) (S : AffineSpaceOn K₁ d X) :
    (AffineSpaceOn.equivRingEquiv σ S).subspaces j = S.subspaces j := by rfl

@[simp] lemma AffineSpaceOn.lines_equivRingEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) (S : AffineSpaceOn K₁ d X) :
    (AffineSpaceOn.equivRingEquiv σ S).lines = S.lines := by rfl

@[simp] lemma AffineSpaceOn.hyperplanes_equivRingEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) (S : AffineSpaceOn K₁ d X) :
    (AffineSpaceOn.equivRingEquiv σ S).hyperplanes = S.hyperplanes := by rfl

@[simp] lemma AffineSpaceOn.isKOrthogoval_equivRingEquiv_iff {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d k : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) {S₁ S₂ : AffineSpaceOn K₁ d X} :
    (AffineSpaceOn.equivRingEquiv σ S₁).IsKOrthogoval k (AffineSpaceOn.equivRingEquiv σ S₂) ↔
      S₁.IsKOrthogoval k S₂ := by
  simp only [AffineSpaceOn.isKOrthogoval_iff, AffineSpaceOn.lines_equivRingEquiv]

@[simp] lemma AffineSpaceOn.isOrthogoval_equivRingEquiv_iff {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) {S₁ S₂ : AffineSpaceOn K₁ d X} :
    (AffineSpaceOn.equivRingEquiv σ S₁).IsOrthogoval (AffineSpaceOn.equivRingEquiv σ S₂) ↔
      S₁.IsOrthogoval S₂ := by
  simp only [AffineSpaceOn.isOrthogoval_iff_isKOrthogoval_two,
    AffineSpaceOn.isKOrthogoval_equivRingEquiv_iff]

@[simp] lemma AffineSpaceOn.isAskew_equivRingEquiv_iff {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) {S₁ S₂ : AffineSpaceOn K₁ d X} :
    (AffineSpaceOn.equivRingEquiv σ S₁).IsAskew (AffineSpaceOn.equivRingEquiv σ S₂) ↔
      S₁.IsAskew S₂ := by
  simp only [AffineSpaceOn.isAskew_iff, AffineSpaceOn.inGeneralLinearPosition_iff,
    AffineSpaceOn.lines_equivRingEquiv, AffineSpaceOn.subspaces_equivRingEquiv]

/-- Equivalence `ProjectiveSpaceOn K₁ d X ≃ ProjectiveSpaceOn K₂ d X` induced by a ring
equivalence `σ : K₁ ≃+* K₂`, preserving every flat family `.flatsOfRank r` identically on `X`. -/
def ProjectiveSpaceOn.equivRingEquiv {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    {d : ℕ} {X : Type*} (σ : K₁ ≃+* K₂) : ProjectiveSpaceOn K₁ d X ≃ ProjectiveSpaceOn K₂ d X where
  toFun S := ⟨S.val, by
    obtain ⟨e, he⟩ := S.property
    refine ⟨(Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ.symm)).trans e,
      fun r ↦ ?_⟩
    rw [he r, ← image_stdProjectiveFlatsOfRank_semilinear d r σ.symm, Set.image_image]
    refine Set.image_congr fun s _ ↦ ?_
    rw [Set.image_image]; rfl⟩
  invFun S := ⟨S.val, by
    obtain ⟨e, he⟩ := S.property
    refine ⟨(Projectivization.semilinearMapEquiv (piSemilinearEquiv (d + 1) σ)).trans e,
      fun r ↦ ?_⟩
    rw [he r, ← image_stdProjectiveFlatsOfRank_semilinear d r σ, Set.image_image]
    refine Set.image_congr fun s _ ↦ ?_
    rw [Set.image_image]; rfl⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp] lemma ProjectiveSpaceOn.flatsOfRank_equivRingEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d r : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) (S : ProjectiveSpaceOn K₁ d X) :
    (ProjectiveSpaceOn.equivRingEquiv σ S).flatsOfRank r = S.flatsOfRank r := by rfl

@[simp] lemma ProjectiveSpaceOn.subspaces_equivRingEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d j : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) (S : ProjectiveSpaceOn K₁ d X) :
    (ProjectiveSpaceOn.equivRingEquiv σ S).subspaces j = S.subspaces j := by rfl

@[simp] lemma ProjectiveSpaceOn.lines_equivRingEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) (S : ProjectiveSpaceOn K₁ d X) :
    (ProjectiveSpaceOn.equivRingEquiv σ S).lines = S.lines := by rfl

@[simp] lemma ProjectiveSpaceOn.hyperplanes_equivRingEquiv {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) (S : ProjectiveSpaceOn K₁ d X) :
    (ProjectiveSpaceOn.equivRingEquiv σ S).hyperplanes = S.hyperplanes := by rfl

@[simp] lemma ProjectiveSpaceOn.isKOrthogoval_equivRingEquiv_iff {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d k : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) {S₁ S₂ : ProjectiveSpaceOn K₁ d X} :
    (ProjectiveSpaceOn.equivRingEquiv σ S₁).IsKOrthogoval k
      (ProjectiveSpaceOn.equivRingEquiv σ S₂) ↔ S₁.IsKOrthogoval k S₂ := by
  simp only [ProjectiveSpaceOn.isKOrthogoval_iff, ProjectiveSpaceOn.lines_equivRingEquiv]

@[simp] lemma ProjectiveSpaceOn.isOrthogoval_equivRingEquiv_iff {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) {S₁ S₂ : ProjectiveSpaceOn K₁ d X} :
    (ProjectiveSpaceOn.equivRingEquiv σ S₁).IsOrthogoval
      (ProjectiveSpaceOn.equivRingEquiv σ S₂) ↔ S₁.IsOrthogoval S₂ := by
  simp only [ProjectiveSpaceOn.isOrthogoval_iff_isKOrthogoval_two,
    ProjectiveSpaceOn.isKOrthogoval_equivRingEquiv_iff]

@[simp] lemma ProjectiveSpaceOn.isAskew_equivRingEquiv_iff {K₁ K₂ : Type*}
    [DivisionRing K₁] [DivisionRing K₂] {d : ℕ} {X : Type*}
    (σ : K₁ ≃+* K₂) {S₁ S₂ : ProjectiveSpaceOn K₁ d X} :
    (ProjectiveSpaceOn.equivRingEquiv σ S₁).IsAskew
      (ProjectiveSpaceOn.equivRingEquiv σ S₂) ↔ S₁.IsAskew S₂ := by
  simp only [ProjectiveSpaceOn.isAskew_iff, ProjectiveSpaceOn.inGeneralLinearPosition_iff,
    ProjectiveSpaceOn.lines_equivRingEquiv, ProjectiveSpaceOn.flatsOfRank_equivRingEquiv]

/-- Any two finite fields of equal `Nat.card` are ring-isomorphic. -/
noncomputable def ringEquivOfFiniteFieldCardEq {K₁ K₂ : Type*} [Field K₁] [Finite K₁]
    [Field K₂] [Finite K₂] (hcard : Nat.card K₁ = Nat.card K₂) : K₁ ≃+* K₂ :=
  let _ : Fintype K₁ := Fintype.ofFinite K₁
  let _ : Fintype K₂ := Fintype.ofFinite K₂
  FiniteField.ringEquivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard)

end RingEquivTransfer

end Papers.arxiv_2403_12860

end
