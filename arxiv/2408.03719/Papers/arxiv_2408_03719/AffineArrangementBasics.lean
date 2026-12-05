module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Baoren Peng, Suijie Wang,
   Jinxing Yang, "Two Bijections on NBC Subsets", arXiv:2408.03719,
   https://arxiv.org/abs/2408.03719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03719.LinearArrangementNBC

/-!
# Affine Hyperplane Arrangements, Coning, and Affine NBC Subsets

Formalizes the foundational affine-arrangement definitions and coning correspondences from
Sections 1 and 3.3 of Fu–Peng–Wang–Yang (`arXiv:2408.03719`):
- Affine hyperplanes `affHyperplane`, open halfspaces `affHalfspacePos`/`affHalfspaceNeg`,
  intersections `affInter`, contractions `affContractComplement`, and contracted regions
  `AffContractRegion`.
- Coning `coneIdx`, `coneFun`, `embedOne`, and `posCone`, with ordered prefix lemmas on
  `WithTop ι`.
- Affine circuits `IsAffineCircuit`, affine broken circuits `IsAffineBrokenCircuit`, and affine
  NBC subsets `IsAffineNBC` / `affineNBCSubsets`, with their coning characterizations in `cA`.
- Bijections `affContractRegionEquivPosCone` and `affineRegionEquivConeRegion` identifying regions
  of `A` (and `A_T / B`) with positive-side regions of `cA` meeting `K_1 : x_{n+1} = 1`.
-/

public section

namespace Papers.arxiv_2408_03719

open Set HyperplaneArrangement

/-! ### 1. Affine Hyperplanes, Halfspaces, Intersections, and Contracted Regions -/

section AffineArrDefs
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The affine hyperplane `{x : V | (g e).1 x = (g e).2}` associated with index `e`. -/
def affHyperplane (g : ι → Module.Dual ℝ V × ℝ) (e : ι) : Set V := {x | (g e).1 x = (g e).2}
lemma affHyperplane_def (g : ι → Module.Dual ℝ V × ℝ) (e : ι) :
    affHyperplane g e = {x | (g e).1 x = (g e).2} := by rfl
@[simp] theorem mem_affHyperplane_iff {g : ι → Module.Dual ℝ V × ℝ} {e : ι} {x : V} :
    x ∈ affHyperplane g e ↔ (g e).1 x = (g e).2 := by rfl

/-- The open positive halfspace `{x : V | (g e).2 < (g e).1 x}` associated with index `e`. -/
def affHalfspacePos (g : ι → Module.Dual ℝ V × ℝ) (e : ι) : Set V := {x | (g e).2 < (g e).1 x}
lemma affHalfspacePos_def (g : ι → Module.Dual ℝ V × ℝ) (e : ι) :
    affHalfspacePos g e = {x | (g e).2 < (g e).1 x} := by rfl
@[simp] theorem mem_affHalfspacePos_iff {g : ι → Module.Dual ℝ V × ℝ} {e : ι} {x : V} :
    x ∈ affHalfspacePos g e ↔ (g e).2 < (g e).1 x := by rfl

/-- The open negative halfspace `{x : V | (g e).1 x < (g e).2}` associated with index `e`. -/
def affHalfspaceNeg (g : ι → Module.Dual ℝ V × ℝ) (e : ι) : Set V := {x | (g e).1 x < (g e).2}
lemma affHalfspaceNeg_def (g : ι → Module.Dual ℝ V × ℝ) (e : ι) :
    affHalfspaceNeg g e = {x | (g e).1 x < (g e).2} := by rfl
@[simp] theorem mem_affHalfspaceNeg_iff {g : ι → Module.Dual ℝ V × ℝ} {e : ι} {x : V} :
    x ∈ affHalfspaceNeg g e ↔ (g e).1 x < (g e).2 := by rfl

/-- Intersection `{x : V | ∀ e ∈ B, (g e).1 x = (g e).2}` of hyperplanes indexed by `B`. -/
def affInter (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) : Set V :=
  {x | ∀ e ∈ B, (g e).1 x = (g e).2}
lemma affInter_def (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) :
    affInter g B = {x | ∀ e ∈ B, (g e).1 x = (g e).2} := by rfl
@[simp] theorem mem_affInter_iff {g : ι → Module.Dual ℝ V × ℝ} {B : Set ι} {x : V} :
    x ∈ affInter g B ↔ ∀ e ∈ B, (g e).1 x = (g e).2 := by rfl
@[simp] theorem affInter_empty (g : ι → Module.Dual ℝ V × ℝ) : affInter g ∅ = Set.univ := by
  ext x; simp
theorem affInter_insert (g : ι → Module.Dual ℝ V × ℝ) (e : ι) (B : Set ι) :
    affInter g (insert e B) = affHyperplane g e ∩ affInter g B := by ext x; simp
theorem affInter_anti {g : ι → Module.Dual ℝ V × ℝ} {B₁ B₂ : Set ι} (h : B₁ ⊆ B₂) :
    affInter g B₂ ⊆ affInter g B₁ := fun _ hx e he ↦ hx e (h he)

/-- The affine subspace `⋂ e ∈ B, H_e` packaged as an `AffineSubspace ℝ V`. -/
def affSubspace (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) : AffineSubspace ℝ V where
  carrier := affInter g B
  smul_vsub_vadd_mem' c _ _ _ hp₁ hp₂ hp₃ e he := by
    simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul]
    rw [hp₁ e he, hp₂ e he, hp₃ e he, sub_self, mul_zero, zero_add]
lemma affSubspace_def (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) :
    (affSubspace g B : Set V) = affInter g B := by rfl
@[simp] theorem coe_affSubspace (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) :
    (affSubspace g B : Set V) = affInter g B := by rfl
theorem mem_affSubspace_iff {g : ι → Module.Dual ℝ V × ℝ} {B : Set ι} {x : V} :
    x ∈ affSubspace g B ↔ x ∈ affInter g B := by rfl
theorem convex_affInter (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) : Convex ℝ (affInter g B) :=
  coe_affSubspace g B ▸ (affSubspace g B).convex

theorem affSubspace_direction_of_nonempty {g : ι → Module.Dual ℝ V × ℝ} {B : Set ι}
    (hne : (affInter g B).Nonempty) :
    (affSubspace g B).direction = subspaceOf (fun e ↦ (g e).1) B := by
  obtain ⟨x₀, hx₀⟩ := hne; ext v
  rw [← (affSubspace g B).vadd_mem_iff_mem_direction v (mem_affSubspace_iff.mpr hx₀),
    mem_affSubspace_iff, mem_affInter_iff, mem_subspaceOf_iff, vadd_eq_add]
  exact ⟨fun h e he ↦ by have := h e he; rw [map_add, hx₀ e he, add_eq_right] at this; exact this,
    fun h e he ↦ by rw [map_add, h e he, zero_add, hx₀ e he]⟩

theorem vectorSpan_affInter_of_nonempty {g : ι → Module.Dual ℝ V × ℝ} {B : Set ι}
    (hne : (affInter g B).Nonempty) :
    vectorSpan ℝ (affInter g B) = subspaceOf (fun e ↦ (g e).1) B := by
  rw [← coe_affSubspace, ← AffineSubspace.direction_eq_vectorSpan,
    affSubspace_direction_of_nonempty hne]
end AffineArrDefs

section AffineArrRegions
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The finite affine hyperplane arrangement in `V` induced by `(g, s)`. -/
noncomputable def affineArrFinset (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) : Finset (AffineHyperplane ℝ V) := by
  classical exact s.attach.image fun e ↦ AffineHyperplane.mkOfDual (hg e.1 e.2) (g e.1).2
lemma affineArrFinset_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) [DecidableEq (AffineHyperplane ℝ V)] :
    affineArrFinset g s hg =
      s.attach.image fun e ↦ AffineHyperplane.mkOfDual (hg e.1 e.2) (g e.1).2 := by
  classical ext H; simp [affineArrFinset]
theorem mem_affineArrFinset_iff {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {hg : ∀ e ∈ s, (g e).1 ≠ 0} {H : AffineHyperplane ℝ V} :
    H ∈ affineArrFinset g s hg ↔
      ∃ (e : ι) (he : e ∈ s), AffineHyperplane.mkOfDual (hg e he) (g e).2 = H := by
  classical simp [affineArrFinset]
theorem mem_setAffineComplement_affineArrFinset_iff {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {hg : ∀ e ∈ s, (g e).1 ≠ 0} {x : V} :
    x ∈ setAffineComplement (affineArrFinset g s hg) ↔ ∀ e ∈ s, (g e).1 x ≠ (g e).2 := by
  rw [mem_setAffineComplement_iff]; refine ⟨fun h e he h0 ↦ h _
    (mem_affineArrFinset_iff.mpr ⟨e, he, rfl⟩)
    ((AffineHyperplane.mem_mkOfDual_iff (hg e he) (g e).2).mpr h0), fun h H hH hxH ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_affineArrFinset_iff.mp hH
  exact h e he ((AffineHyperplane.mem_mkOfDual_iff (hg e he) (g e).2).mp hxH)

/-- Complement inside `affInter g B` of the non-containing hyperplanes `H_e` (`e ∈ s ∩ T`). -/
def affContractComplement (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (T B : Set ι) : Set V :=
  {x ∈ affInter g B | ∀ e ∈ s, e ∈ T → ¬ affInter g B ⊆ affHyperplane g e →
    x ∉ affHyperplane g e}
lemma affContractComplement_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (T B : Set ι) :
    affContractComplement g s T B = {x ∈ affInter g B |
      ∀ e ∈ s, e ∈ T → ¬ affInter g B ⊆ affHyperplane g e → x ∉ affHyperplane g e} := by rfl
@[simp] theorem mem_affContractComplement_iff {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {x : V} :
    x ∈ affContractComplement g s T B ↔ x ∈ affInter g B ∧
      ∀ e ∈ s, e ∈ T → ¬ affInter g B ⊆ affHyperplane g e → x ∉ affHyperplane g e := by rfl
@[simp] theorem affContractComplement_empty (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (B : Set ι) : affContractComplement g s ∅ B = affInter g B := by ext x; simp
theorem affContractComplement_mono {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T₁ T₂ B : Set ι} (hT : T₁ ⊆ T₂) :
    affContractComplement g s T₂ B ⊆ affContractComplement g s T₁ B :=
  fun _ hx ↦ ⟨hx.1, fun e hes heT₁ ↦ hx.2 e hes (hT heT₁)⟩
theorem affContractComplement_zero (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    affContractComplement g s (s : Set ι) ∅ = setAffineComplement (affineArrFinset g s hg) := by
  ext x; simp only [mem_affContractComplement_iff, affInter_empty, mem_univ, true_and,
    mem_setAffineComplement_affineArrFinset_iff, mem_affHyperplane_iff]
  refine ⟨fun h e hes ↦ h e hes hes fun hsub ↦ hg e hes ?_, fun h e hes _ _ ↦ h e hes⟩
  ext v; have hv := mem_affHyperplane_iff.mp (hsub (mem_univ v))
  have h0 := mem_affHyperplane_iff.mp (hsub (mem_univ (0 : V)))
  rw [map_zero] at h0; simp [hv, ← h0]

/-- Predicate that `Δ ⊆ V` is a connected component of `affContractComplement g s T B`. -/
def IsAffContractRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (T B : Set ι)
    (Δ : Set V) : Prop :=
  ∃ x ∈ affContractComplement g s T B, Δ = connectedComponentIn (affContractComplement g s T B) x
lemma isAffContractRegion_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (T B : Set ι)
    (Δ : Set V) : IsAffContractRegion g s T B Δ ↔ ∃ x ∈ affContractComplement g s T B,
      Δ = connectedComponentIn (affContractComplement g s T B) x := by rfl

/-- Bundled region of the contracted affine arrangement `A_T / B` in `V`. -/
@[ext]
structure AffContractRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (T B : Set ι) where
  /-- Underlying point set of the contracted region. -/
  carrier : Set V
  /-- Proof that `carrier` is a connected component of `affContractComplement g s T B`. -/
  isAffContractRegion' : IsAffContractRegion g s T B carrier

namespace AffContractRegion
variable {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T B : Set ι}
  (R : AffContractRegion g s T B)
instance instSetLike : SetLike (AffContractRegion g s T B) V where
  coe R := R.carrier
  coe_injective _ _ h := AffContractRegion.ext h
@[simp] theorem coe_mk (Δ : Set V) (hΔ : IsAffContractRegion g s T B Δ) :
    ((⟨Δ, hΔ⟩ : AffContractRegion g s T B) : Set V) = Δ := by rfl
theorem isAffContractRegion : IsAffContractRegion g s T B (R : Set V) := R.isAffContractRegion'
theorem nonempty : (R : Set V).Nonempty :=
  let ⟨x, hx, h⟩ := R.isAffContractRegion; ⟨x, h.symm ▸ mem_connectedComponentIn hx⟩
theorem subset_affContractComplement : (R : Set V) ⊆ affContractComplement g s T B :=
  let ⟨x, _, h⟩ := R.isAffContractRegion; h.symm ▸ connectedComponentIn_subset _ x
theorem subset_affInter : (R : Set V) ⊆ affInter g B :=
  fun _ hx ↦ (R.subset_affContractComplement hx).1
theorem isConnected : IsConnected (R : Set V) :=
  let ⟨_, hx, h⟩ := R.isAffContractRegion; h.symm ▸ isConnected_connectedComponentIn_iff.mpr hx
end AffContractRegion

/-- The contracted affine region containing `x ∈ affContractComplement g s T B`. -/
noncomputable def affContractRegionOfPoint {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {x : V} (hx : x ∈ affContractComplement g s T B) :
    AffContractRegion g s T B :=
  ⟨connectedComponentIn (affContractComplement g s T B) x,
    (isAffContractRegion_def g s T B _).mpr ⟨x, hx, rfl⟩⟩
lemma affContractRegionOfPoint_def {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {x : V} (hx : x ∈ affContractComplement g s T B) :
    affContractRegionOfPoint hx = ⟨connectedComponentIn (affContractComplement g s T B) x,
      (isAffContractRegion_def g s T B _).mpr ⟨x, hx, rfl⟩⟩ := by rfl
@[simp] theorem coe_affContractRegionOfPoint {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {x : V} (hx : x ∈ affContractComplement g s T B) :
    (affContractRegionOfPoint hx : Set V) =
      connectedComponentIn (affContractComplement g s T B) x := by rfl
theorem mem_affContractRegionOfPoint_self {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {x : V} (hx : x ∈ affContractComplement g s T B) :
    x ∈ affContractRegionOfPoint hx := mem_connectedComponentIn hx
theorem eq_affContractRegionOfPoint_of_mem {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {R : AffContractRegion g s T B} {x : V} (hx : x ∈ R) :
    R = affContractRegionOfPoint (R.subset_affContractComplement hx) :=
  let ⟨_, _, h⟩ := R.isAffContractRegion
  SetLike.coe_injective (h.trans (connectedComponentIn_eq (h ▸ hx)))
theorem AffContractRegion.disjoint_of_ne {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {R₁ R₂ : AffContractRegion g s T B} (hne : R₁ ≠ R₂) :
    Disjoint (R₁ : Set V) (R₂ : Set V) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne
    ((eq_affContractRegionOfPoint_of_mem hx₁).trans (eq_affContractRegionOfPoint_of_mem hx₂).symm)

theorem isAffContractRegion_zero_iff (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) (Δ : Set V) :
    IsAffContractRegion g s (s : Set ι) ∅ Δ ↔ IsRegion (affineArrFinset g s hg) Δ := by
  rw [isAffContractRegion_def, isRegion_iff, affContractComplement_zero g s hg]

/-- Identification between `AffContractRegion g s s ∅` and `Region (affineArrFinset g s hg)`. -/
def affContractRegionZeroEquivRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    AffContractRegion g s (s : Set ι) ∅ ≃ Region (affineArrFinset g s hg) where
  toFun R := ⟨R.1, (isAffContractRegion_zero_iff g s hg R.1).mp R.2⟩
  invFun R := ⟨R.1, (isAffContractRegion_zero_iff g s hg R.1).mpr R.2⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := SetLike.coe_injective rfl
@[simp] theorem coe_affContractRegionZeroEquivRegion (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0) (R : AffContractRegion g s (s : Set ι) ∅) :
    (affContractRegionZeroEquivRegion g s hg R : Set V) = (R : Set V) := by rfl
@[simp] theorem coe_affContractRegionZeroEquivRegion_symm (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0) (R : Region (affineArrFinset g s hg)) :
    ((affContractRegionZeroEquivRegion g s hg).symm R : Set V) = (R : Set V) := by rfl

theorem isAffContractRegion_empty_iff (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    {B : Set ι} (hne : (affInter g B).Nonempty) (Δ : Set V) :
    IsAffContractRegion g s ∅ B Δ ↔ Δ = affInter g B := by
  rw [isAffContractRegion_def, affContractComplement_empty]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h.trans ((convex_affInter g B).isPreconnected.connectedComponentIn hx),
    fun h ↦ let ⟨x, hx⟩ := hne
      ⟨x, hx, h.trans ((convex_affInter g B).isPreconnected.connectedComponentIn hx).symm⟩⟩
theorem affContractRegion_empty_eq (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) {B : Set ι}
    (R : AffContractRegion g s ∅ B) : (R : Set V) = affInter g B :=
  (isAffContractRegion_empty_iff g s ⟨R.nonempty.some, R.subset_affInter R.nonempty.some_mem⟩
    R.1).mp R.2

/-- When `(affInter g B).Nonempty`, `AffContractRegion g s ∅ B` has unique region `affInter g B`.
-/
noncomputable def affContractRegionEmptyEquiv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    {B : Set ι} (hne : (affInter g B).Nonempty) : AffContractRegion g s ∅ B ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨affInter g B, (isAffContractRegion_empty_iff g s hne _).mpr rfl⟩
  left_inv R := SetLike.coe_injective (affContractRegion_empty_eq g s R).symm
  right_inv _ := rfl
@[simp] theorem coe_affContractRegionEmptyEquiv_symm (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) {B : Set ι} (hne : (affInter g B).Nonempty) (u : Unit) :
    ((affContractRegionEmptyEquiv g s hne).symm u : Set V) = affInter g B := by rfl
end AffineArrRegions

/-! ### 2. Coning Index, Linear Functionals, `embedOne`, and `posCone` -/

section ConingIndex
variable {ι : Type*}

/-- Index set `c s = insert ⊤ ((↑) '' s)` on `WithTop ι` for the coning `cA`. -/
noncomputable def coneIdx (s : Finset ι) : Finset (WithTop ι) := by
  classical exact insert ⊤ (s.image (↑))
lemma coneIdx_def (s : Finset ι) [DecidableEq ι] :
    coneIdx s = insert ⊤ (s.image ((↑) : ι → WithTop ι)) := by
  classical ext x; simp [coneIdx]
@[simp] theorem mem_coneIdx_iff {s : Finset ι} {x : WithTop ι} :
    x ∈ coneIdx s ↔ x = ⊤ ∨ ∃ e ∈ s, (e : WithTop ι) = x := by classical simp [coneIdx]
theorem top_mem_coneIdx (s : Finset ι) : (⊤ : WithTop ι) ∈ coneIdx s :=
  mem_coneIdx_iff.mpr (Or.inl rfl)
theorem coe_mem_coneIdx_iff {s : Finset ι} {e : ι} :
    (e : WithTop ι) ∈ coneIdx s ↔ e ∈ s := by simp [WithTop.coe_ne_top]
@[simp] theorem card_coneIdx (s : Finset ι) : (coneIdx s).card = s.card + 1 := by
  classical rw [coneIdx_def, Finset.card_insert_of_notMem (by simp [WithTop.coe_ne_top]),
    Finset.card_image_of_injective s WithTop.coe_injective]

variable [LinearOrder ι]

private def coneOrderEmb (s : Finset ι) : Fin (s.card + 1) ↪o WithTop ι where
  toFun i := if h : i.1 < s.card then (s.orderEmbOfFin rfl ⟨i.1, h⟩ : WithTop ι) else ⊤
  inj' i j hij := by
    dsimp only at hij; split_ifs at hij with hi hj
    · exact Fin.ext (Fin.mk.inj ((s.orderEmbOfFin rfl).injective (WithTop.coe_inj.mp hij)))
    · exact (WithTop.coe_ne_top hij).elim
    · exact (WithTop.coe_ne_top hij.symm).elim
    · exact Fin.ext (by omega)
  map_rel_iff' {i j} := by
    change (if h : i.1 < s.card then (s.orderEmbOfFin rfl ⟨i.1, h⟩ : WithTop ι) else ⊤) ≤
      (if h : j.1 < s.card then (s.orderEmbOfFin rfl ⟨j.1, h⟩ : WithTop ι) else ⊤) ↔ i ≤ j
    split_ifs with hi hj
    · exact WithTop.coe_le_coe.trans ((s.orderEmbOfFin rfl).le_iff_le.trans Fin.mk_le_mk)
    · exact ⟨fun _ ↦ Nat.le_of_lt (by omega), fun _ ↦ le_top⟩
    · exact ⟨fun h ↦ (WithTop.coe_ne_top (top_le_iff.mp h)).elim, fun h ↦ by
        have : i.1 ≤ j.1 := h; omega⟩
    · exact ⟨fun _ ↦ Fin.mk_le_mk.mpr (by omega), fun _ ↦ le_rfl⟩

private lemma coneOrderEmb_apply_eq (s : Finset ι) (i : Fin (s.card + 1)) :
    (coneIdx s).orderEmbOfFin (card_coneIdx s) i = coneOrderEmb s i :=
  congrArg (fun f : Fin (s.card + 1) ↪o WithTop ι ↦ f i) <|
    (Finset.orderEmbOfFin_unique' (card_coneIdx s) (f := coneOrderEmb s) fun j ↦ by
      change (if h : j.1 < s.card then (s.orderEmbOfFin rfl ⟨j.1, h⟩ : WithTop ι) else ⊤) ∈
        coneIdx s
      split_ifs with hj
      exacts [coe_mem_coneIdx_iff.mpr (Finset.orderEmbOfFin_mem s rfl _), top_mem_coneIdx s]).symm

theorem orderElem_coneIdx_of_lt {s : Finset ι} {k : ℕ} (hk : k < s.card) :
    orderElem (coneIdx s) (k := k) (by rw [card_coneIdx]; exact Nat.lt_succ_of_lt hk) =
      ((orderElem s hk : ι) : WithTop ι) := by
  rw [orderElem_def (coneIdx s), orderElem_def s hk]
  change (coneIdx s).orderEmbOfFin (card_coneIdx s) ⟨k, Nat.lt_succ_of_lt hk⟩ = _
  rw [coneOrderEmb_apply_eq]; change (if h : k < s.card then _ else ⊤) = _; simp [hk]

theorem orderElem_coneIdx_card (s : Finset ι) :
    orderElem (coneIdx s) (k := s.card) (by rw [card_coneIdx]; exact Nat.lt_succ_self s.card) =
      ⊤ := by
  rw [orderElem_def (coneIdx s)]
  change (coneIdx s).orderEmbOfFin (card_coneIdx s) ⟨s.card, Nat.lt_succ_self s.card⟩ = ⊤
  rw [coneOrderEmb_apply_eq]; change (if h : s.card < s.card then _ else ⊤) = ⊤; simp

theorem orderPrefix_coneIdx_of_le {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) :
    orderPrefix (coneIdx s) k = ((↑) : ι → WithTop ι) '' orderPrefix s k := by
  ext x; simp only [orderPrefix_def, mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨i, hik, rfl⟩; have hi : i.1 < s.card := lt_of_lt_of_le hik hk
    refine ⟨s.orderEmbOfFin rfl ⟨i.1, hi⟩, ⟨⟨i.1, hi⟩, hik, rfl⟩, ?_⟩
    change _ = (coneIdx s).orderEmbOfFin (card_coneIdx s) (Fin.cast (card_coneIdx s) i)
    rw [coneOrderEmb_apply_eq]; change _ = if h : i.1 < s.card then _ else ⊤; simp [hi]
  · rintro ⟨_, ⟨i, hik, rfl⟩, rfl⟩
    refine ⟨⟨i.1, by rw [card_coneIdx]; exact Nat.lt_succ_of_lt i.2⟩, hik, ?_⟩
    change (coneIdx s).orderEmbOfFin (card_coneIdx s) ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = _
    rw [coneOrderEmb_apply_eq]; change (if h : i.1 < s.card then _ else ⊤) = _; simp [i.2]

theorem sdiff_orderPrefix_coneIdx_of_le {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) :
    (coneIdx s : Set (WithTop ι)) \ orderPrefix (coneIdx s) k =
      insert ⊤ (((↑) : ι → WithTop ι) '' ((s : Set ι) \ orderPrefix s k)) := by
  rw [orderPrefix_coneIdx_of_le hk]; ext x
  simp only [mem_sdiff, Finset.mem_coe, mem_coneIdx_iff, mem_insert_iff, mem_image]
  exact ⟨fun ⟨hx, hn⟩ ↦ hx.elim Or.inl fun ⟨e, hs, h⟩ ↦ Or.inr ⟨e, ⟨hs, fun h' ↦ hn ⟨e, h', h⟩⟩, h⟩,
    fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, fun ⟨_, _, h'⟩ ↦ WithTop.coe_ne_top (h ▸ h')⟩)
      fun ⟨e, ⟨hs, he⟩, h⟩ ↦ ⟨Or.inr ⟨e, hs, h⟩, fun ⟨_, he', h'⟩ ↦
        he ((WithTop.coe_inj.mp (h.trans h'.symm)) ▸ he')⟩⟩
end ConingIndex

section EmbedOne
/-- Affine embedding `x ↦ (x, 1)` identifying `V` with `K_1 : x_{n+1} = 1` in `V × ℝ`. -/
def embedOne (V : Type*) [AddCommGroup V] [Module ℝ V] : V →ᵃ[ℝ] V × ℝ where
  toFun x := (x, 1)
  linear := LinearMap.inl ℝ V ℝ
  map_vadd' p v := by ext <;> simp
lemma embedOne_def {V : Type*} [AddCommGroup V] [Module ℝ V] (x : V) :
    embedOne V x = (x, 1) := by rfl
@[simp] theorem embedOne_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (x : V) :
    embedOne V x = (x, 1) := by rfl
theorem embedOne_injective {V : Type*} [AddCommGroup V] [Module ℝ V] :
    Function.Injective (embedOne V) := fun _ _ h ↦ congrArg Prod.fst h
theorem continuous_embedOne {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] :
    Continuous (embedOne V) := continuous_id.prodMk continuous_const
end EmbedOne

section ConingFunAndPosCone
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear functional family `cA` on `V × ℝ`: `(e : ι) ↦ coneForm (g e)` and `⊤ ↦ snd`. -/
def coneFun (g : ι → Module.Dual ℝ V × ℝ) : WithTop ι → Module.Dual ℝ (V × ℝ)
  | ⊤ => LinearMap.snd ℝ V ℝ
  | (e : ι) => coneForm (g e)
lemma coneFun_def (g : ι → Module.Dual ℝ V × ℝ) (x : WithTop ι) :
    coneFun g x = match x with | ⊤ => LinearMap.snd ℝ V ℝ | (e : ι) => coneForm (g e) := by
  cases x <;> rfl
@[simp] theorem coneFun_coe (g : ι → Module.Dual ℝ V × ℝ) (e : ι) :
    coneFun g (e : WithTop ι) = coneForm (g e) := by rfl
@[simp] theorem coneFun_top (g : ι → Module.Dual ℝ V × ℝ) :
    coneFun g ⊤ = LinearMap.snd ℝ V ℝ := by rfl
theorem coneFun_ne_zero (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) : ∀ x ∈ coneIdx s, coneFun g x ≠ 0 := by
  intro x hx; rcases mem_coneIdx_iff.mp hx with rfl | ⟨e, hes, rfl⟩
  · intro h0; have := DFunLike.congr_fun h0 (0, 1); simp at this
  · exact coneForm_ne_zero (hg e hes)

/-- The positive cone `{p : V × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Δ}` generated by `Δ ⊆ V`. -/
def posCone (Δ : Set V) : Set (V × ℝ) := {p : V × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Δ}
lemma posCone_def (Δ : Set V) :
    posCone Δ = {p : V × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Δ} := by rfl
@[simp] theorem mem_posCone_iff {Δ : Set V} {p : V × ℝ} :
    p ∈ posCone Δ ↔ 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Δ := by rfl
theorem embedOne_mem_posCone_iff {Δ : Set V} {x : V} :
    embedOne V x ∈ posCone Δ ↔ x ∈ Δ := by simp
@[simp] theorem embedOne_preimage_posCone (Δ : Set V) : embedOne V ⁻¹' posCone Δ = Δ := by
  ext x; simp
theorem posCone_mono {Δ₁ Δ₂ : Set V} (h : Δ₁ ⊆ Δ₂) : posCone Δ₁ ⊆ posCone Δ₂ :=
  fun _ hp ↦ ⟨hp.1, h hp.2⟩
theorem posCone_injective : Function.Injective (posCone (V := V)) := fun Δ₁ Δ₂ h ↦ by
  rw [← embedOne_preimage_posCone Δ₁, ← embedOne_preimage_posCone Δ₂, h]
theorem posCone_inter (Δ₁ Δ₂ : Set V) : posCone (Δ₁ ∩ Δ₂) = posCone Δ₁ ∩ posCone Δ₂ := by
  ext p; simp only [mem_posCone_iff, mem_inter_iff]; tauto
theorem posCone_nonempty_iff {Δ : Set V} : (posCone Δ).Nonempty ↔ Δ.Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.2⁻¹ • p.1, hp.2⟩, fun ⟨x, hx⟩ ↦ ⟨embedOne V x, by simp [hx]⟩⟩

theorem convex_posCone {Δ : Set V} (hΔ : Convex ℝ Δ) : Convex ℝ (posCone Δ) := by
  rintro ⟨x₁, z₁⟩ ⟨hz₁, hx₁⟩ ⟨x₂, z₂⟩ ⟨hz₂, hx₂⟩ a b ha hb hab
  have hden : 0 < a * z₁ + b * z₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hz₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁) (mul_nonneg hb hz₂.le)
  refine ⟨hden, ?_⟩
  have hcomb : (a * z₁ + b * z₂)⁻¹ • (a • x₁ + b • x₂) =
      (a * z₁ / (a * z₁ + b * z₂)) • (z₁⁻¹ • x₁) +
        (b * z₂ / (a * z₁ + b * z₂)) • (z₂⁻¹ • x₂) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      show (a * z₁ + b * z₂)⁻¹ * a = (a * z₁ / (a * z₁ + b * z₂)) * z₁⁻¹ by
        field_simp [hz₁.ne', hden.ne'],
      show (a * z₁ + b * z₂)⁻¹ * b = (b * z₂ / (a * z₁ + b * z₂)) * z₂⁻¹ by
        field_simp [hz₂.ne', hden.ne']]
  change (a * z₁ + b * z₂)⁻¹ • (a • x₁ + b • x₂) ∈ Δ; rw [hcomb]
  exact hΔ hx₁ hx₂ (div_nonneg (mul_nonneg ha hz₁.le) hden.le)
    (div_nonneg (mul_nonneg hb hz₂.le) hden.le) (by field_simp [hden.ne'])

theorem posCone_subset_linHalfspacePos_top (Δ : Set V) (g : ι → Module.Dual ℝ V × ℝ) :
    posCone Δ ⊆ linHalfspacePos (coneFun g) ⊤ := fun _ hp ↦ mem_linHalfspacePos_iff.mpr hp.1

theorem posCone_affHyperplane (g : ι → Module.Dual ℝ V × ℝ) (e : ι) :
    posCone (affHyperplane g e) =
      linHyperplane (coneFun g) (e : WithTop ι) ∩ linHalfspacePos (coneFun g) ⊤ := by
  ext ⟨v, z⟩; simp only [mem_posCone_iff, mem_affHyperplane_iff, mem_inter_iff,
    mem_linHyperplane_iff, mem_linHalfspacePos_iff, coneFun_coe, coneFun_top,
    LinearMap.snd_apply, coneForm_apply, map_smul, smul_eq_mul]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨by rw [inv_mul_eq_iff_eq_mul₀ hz.ne'] at h; linarith, hz⟩,
    fun ⟨h, hz⟩ ↦ ⟨hz, by rw [inv_mul_eq_iff_eq_mul₀ hz.ne']; linarith⟩⟩

theorem posCone_subset_linHalfspacePos_iff {Δ : Set V} {g : ι → Module.Dual ℝ V × ℝ} {e : ι} :
    posCone Δ ⊆ linHalfspacePos (coneFun g) (e : WithTop ι) ↔ Δ ⊆ affHalfspacePos g e :=
  ⟨fun h x hx ↦ by simpa [coneForm_apply] using
      mem_linHalfspacePos_iff.mp (h (embedOne_mem_posCone_iff.mpr hx)),
    fun h ⟨_, z⟩ ⟨hz, hv⟩ ↦ by
      have hlt := mem_affHalfspacePos_iff.mp (h hv)
      rw [map_smul, smul_eq_mul, lt_inv_mul_iff₀ hz] at hlt
      rw [mem_linHalfspacePos_iff, coneFun_coe, coneForm_apply]; linarith⟩

theorem posCone_subset_linHalfspaceNeg_iff {Δ : Set V} {g : ι → Module.Dual ℝ V × ℝ} {e : ι} :
    posCone Δ ⊆ linHalfspaceNeg (coneFun g) (e : WithTop ι) ↔ Δ ⊆ affHalfspaceNeg g e :=
  ⟨fun h x hx ↦ by simpa [coneForm_apply] using
      mem_linHalfspaceNeg_iff.mp (h (embedOne_mem_posCone_iff.mpr hx)),
    fun h ⟨_, z⟩ ⟨hz, hv⟩ ↦ by
      have hlt := mem_affHalfspaceNeg_iff.mp (h hv)
      rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ hz] at hlt
      rw [mem_linHalfspaceNeg_iff, coneFun_coe, coneForm_apply]; linarith⟩

theorem posCone_affInter (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) :
    posCone (affInter g B) =
      (subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B) : Set (V × ℝ)) ∩
        linHalfspacePos (coneFun g) ⊤ := by
  ext ⟨v, z⟩; simp only [mem_posCone_iff, mem_affInter_iff, mem_inter_iff, SetLike.mem_coe,
    mem_subspaceOf_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    coneFun_coe, coneForm_apply, mem_linHalfspacePos_iff, coneFun_top, LinearMap.snd_apply,
    map_smul, smul_eq_mul]
  exact ⟨fun ⟨hz, hv⟩ ↦ ⟨fun e he ↦ by
      have h := hv e he; rw [inv_mul_eq_iff_eq_mul₀ hz.ne'] at h; linarith, hz⟩,
    fun ⟨hv, hz⟩ ↦ ⟨hz, fun e he ↦ by
      have := hv e he; rw [inv_mul_eq_iff_eq_mul₀ hz.ne']; linarith⟩⟩

theorem resFunctional_coneFun_top_ne_zero_iff (g : ι → Module.Dual ℝ V × ℝ) (B : Set ι) :
    resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B) ⊤ ≠ 0 ↔ (affInter g B).Nonempty := by
  constructor
  · intro hne; by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
    apply hne; ext ⟨⟨v, z⟩, hv⟩; rw [resFunctional_apply, coneFun_top, LinearMap.snd_apply]
    by_contra hz
    have hmem : z⁻¹ • v ∈ affInter g B := fun e heB ↦ by
      have hpe := mem_subspaceOf_iff.mp hv (e : WithTop ι) (mem_image_of_mem _ heB)
      rw [coneFun_coe, coneForm_apply, sub_eq_zero] at hpe
      rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hz]; linarith
    exact (h0 ▸ hmem : z⁻¹ • v ∈ (∅ : Set V))
  · rintro ⟨x, hx⟩ h0
    have hx_sub : (x, (1 : ℝ)) ∈ subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B) := by
      rw [mem_subspaceOf_iff]; rintro _ ⟨e, heB, rfl⟩; simp [coneForm_apply, hx e heB]
    have hval := DFunLike.congr_fun h0 ⟨(x, 1), hx_sub⟩; simp at hval

theorem resFunctional_coneFun_coe_eq_zero_iff (g : ι → Module.Dual ℝ V × ℝ) {B : Set ι}
    (hne : (affInter g B).Nonempty) (e : ι) :
    resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B) (e : WithTop ι) = 0 ↔
      affInter g B ⊆ affHyperplane g e := by
  constructor
  · intro h0 x hx
    have hx_sub : (x, (1 : ℝ)) ∈ subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B) := by
      rw [mem_subspaceOf_iff]; rintro _ ⟨i, hiB, rfl⟩; simp [coneForm_apply, hx i hiB]
    simpa [coneForm_apply, sub_eq_zero] using DFunLike.congr_fun h0 ⟨(x, 1), hx_sub⟩
  · intro hsub; obtain ⟨x₀, hx₀⟩ := hne; ext ⟨⟨v, z⟩, hv⟩
    rw [resFunctional_apply, coneFun_coe, coneForm_apply, LinearMap.zero_apply]
    have hx₁ : x₀ + (v - z • x₀) ∈ affInter g B := fun i hiB ↦ by
      have hi := mem_subspaceOf_iff.mp hv (i : WithTop ι) (mem_image_of_mem _ hiB)
      rw [coneFun_coe, coneForm_apply, sub_eq_zero] at hi
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hx₀ i hiB, hi]; ring
    have hx₀_e := mem_affHyperplane_iff.mp (hsub hx₀)
    have hx₁_e := mem_affHyperplane_iff.mp (hsub hx₁)
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hx₀_e] at hx₁_e; linarith
end ConingFunAndPosCone

section PosConeComplement
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem posCone_affContractComplement (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (T B : Set ι) :
    posCone (affContractComplement g s T B) =
      Subtype.val '' setAffineComplement (contractArrFinset (coneFun g) (coneIdx s)
        (insert ⊤ (((↑) : ι → WithTop ι) '' T)) (((↑) : ι → WithTop ι) '' B)) ∩
        linHalfspacePos (coneFun g) ⊤ := by
  ext ⟨v, z⟩
  simp only [mem_posCone_iff, mem_affContractComplement_iff, mem_inter_iff, mem_image,
    Subtype.exists, mem_linHalfspacePos_iff, coneFun_top, LinearMap.snd_apply]
  constructor
  · rintro ⟨hz, hv_int, hv_comp⟩
    refine ⟨⟨(v, z), ((posCone_affInter g B).subset ⟨hz, hv_int⟩).1, ?_, rfl⟩, hz⟩
    rw [mem_setAffineComplement_contractArrFinset_iff]; intro u hu_s hu_T hne_u hu0
    rcases mem_coneIdx_iff.mp hu_s with rfl | ⟨e, hes, rfl⟩
    · simp only [coneFun_top, LinearMap.snd_apply] at hu0; exact hz.ne' hu0
    · rcases hu_T with htop | ⟨e', he'T, hEq⟩
      · exact WithTop.coe_ne_top htop
      · refine hv_comp e hes ((WithTop.coe_inj.mp hEq) ▸ he'T)
          ((resFunctional_coneFun_coe_eq_zero_iff g ⟨z⁻¹ • v, hv_int⟩ e).not.mp hne_u) ?_
        rw [mem_affHyperplane_iff, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hz.ne']
        rw [coneFun_coe, coneForm_apply, sub_eq_zero] at hu0; linarith
  · rintro ⟨⟨⟨v', z'⟩, hp_sub, hp_comp, hEq⟩, hz⟩
    have hv_eq : v' = v := congrArg Prod.fst hEq
    have hz_eq : z' = z := congrArg Prod.snd hEq; subst v' z'
    have h_int : (v, z) ∈ posCone (affInter g B) :=
      (posCone_affInter g B).symm ▸ ⟨hp_sub, mem_linHalfspacePos_iff.mpr hz⟩
    have hv_int : z⁻¹ • v ∈ affInter g B := (mem_posCone_iff.mp h_int).2
    refine ⟨hz, hv_int, fun e hes heT hnot_sub he_mem ↦ ?_⟩
    apply (mem_setAffineComplement_contractArrFinset_iff.mp hp_comp) (e : WithTop ι)
      (coe_mem_coneIdx_iff.mpr hes) (Or.inr ⟨e, heT, rfl⟩)
      ((resFunctional_coneFun_coe_eq_zero_iff g ⟨z⁻¹ • v, hv_int⟩ e).not.mpr hnot_sub)
    rw [coneFun_coe, coneForm_apply, sub_eq_zero]
    rw [mem_affHyperplane_iff, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hz.ne'] at he_mem
    linarith
end PosConeComplement

/-! ### 3. Affine Circuits, Broken Circuits, and Affine NBC Subsets -/

section AffineCircuits
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- Affine circuit predicate: `B ⊆ s` is a minimal nonempty subset with `⋂ B ≠ ∅` and
`dim(⋂ B) + |B| = dim V + 1`. -/
def IsAffineCircuit (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (B : Set ι) : Prop :=
  B ⊆ (s : Set ι) ∧ B.Nonempty ∧ (affInter g B).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (affInter g B)) + B.ncard = Module.finrank ℝ V + 1 ∧
    ∀ B' ⊂ B, B'.Nonempty → ¬ ((affInter g B').Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ (affInter g B')) + B'.ncard = Module.finrank ℝ V + 1)
lemma isAffineCircuit_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (B : Set ι) :
    IsAffineCircuit g s B ↔ B ⊆ (s : Set ι) ∧ B.Nonempty ∧ (affInter g B).Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ (affInter g B)) + B.ncard = Module.finrank ℝ V + 1 ∧
      ∀ B' ⊂ B, B'.Nonempty → ¬ ((affInter g B').Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (affInter g B')) + B'.ncard = Module.finrank ℝ V + 1) := by
  rfl

section OrderedAffineNBC
variable [LinearOrder ι]

/-- Affine broken circuit obtained by deleting the greatest element of an affine circuit. -/
def IsAffineBrokenCircuit (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (B : Set ι) : Prop :=
  ∃ C e, IsAffineCircuit g s C ∧ IsGreatest C e ∧ B = C \ {e}
lemma isAffineBrokenCircuit_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (B : Set ι) :
    IsAffineBrokenCircuit g s B ↔
      ∃ C e, IsAffineCircuit g s C ∧ IsGreatest C e ∧ B = C \ {e} := by rfl

/-- Affine NBC subset: `I ⊆ s` with `⋂ I ≠ ∅` containing no affine broken circuit. -/
def IsAffineNBC (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (I : Set ι) : Prop :=
  I ⊆ (s : Set ι) ∧ (affInter g I).Nonempty ∧
    ∀ ⦃B : Set ι⦄, IsAffineBrokenCircuit g s B → ¬ B ⊆ I
lemma isAffineNBC_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (I : Set ι) :
    IsAffineNBC g s I ↔ I ⊆ (s : Set ι) ∧ (affInter g I).Nonempty ∧
      ∀ ⦃B : Set ι⦄, IsAffineBrokenCircuit g s B → ¬ B ⊆ I := by rfl
theorem IsAffineNBC.subset_ground {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {I : Set ι}
    (hI : IsAffineNBC g s I) : I ⊆ (s : Set ι) := hI.1
theorem IsAffineNBC.nonempty_affInter {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {I : Set ι}
    (hI : IsAffineNBC g s I) : (affInter g I).Nonempty := hI.2.1
theorem IsAffineNBC.subset {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {I J : Set ι}
    (hJ : IsAffineNBC g s J) (hIJ : I ⊆ J) : IsAffineNBC g s I :=
  ⟨hIJ.trans hJ.1, hJ.2.1.mono (affInter_anti hIJ), fun _ hB hBI ↦ hJ.2.2 hB (hBI.trans hIJ)⟩

/-- The collection `NBC(A)` of all affine NBC subsets of `(g, s)`. -/
def affineNBCSubsets (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) : Set (Set ι) :=
  {I | IsAffineNBC g s I}
lemma affineNBCSubsets_def (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) :
    affineNBCSubsets g s = {I | IsAffineNBC g s I} := by rfl
@[simp] theorem mem_affineNBCSubsets_iff {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {I : Set ι} : I ∈ affineNBCSubsets g s ↔ IsAffineNBC g s I := by rfl
end OrderedAffineNBC

section FiniteDimCircuits
variable [FiniteDimensional ℝ V]

theorem finrank_subspaceOf_coneFun_eq {g : ι → Module.Dual ℝ V × ℝ} {B : Set ι}
    (hne : (affInter g B).Nonempty) :
    Module.finrank ℝ ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)) =
      Module.finrank ℝ (vectorSpan ℝ (affInter g B)) + 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let φ := resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B) ⊤
  have hx₀_W : (x₀, (1 : ℝ)) ∈ subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B) := by
    rw [mem_subspaceOf_iff]; rintro _ ⟨e, heB, rfl⟩; simp [coneForm_apply, hx₀ e heB]
  have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun r _ ↦ ⟨r • ⟨(x₀, 1), hx₀_W⟩, by
    rw [map_smul, resFunctional_apply, coneFun_top, LinearMap.snd_apply, smul_eq_mul, mul_one]⟩
  let eKer : ↥(LinearMap.ker φ) ≃ₗ[ℝ] ↥(subspaceOf (fun e ↦ (g e).1) B) :=
    { toFun := fun w ↦ ⟨w.1.1.1, mem_subspaceOf_iff.mpr fun e heB ↦ by
        have hw0 : w.1.1.2 = 0 := by
          have := LinearMap.mem_ker.mp w.2
          rwa [resFunctional_apply, coneFun_top, LinearMap.snd_apply] at this
        have hwW := mem_subspaceOf_iff.mp w.1.2 (e : WithTop ι) (mem_image_of_mem _ heB)
        rw [coneFun_coe, coneForm_apply, hw0, mul_zero, sub_zero] at hwW; exact hwW⟩
      invFun := fun v ↦ ⟨⟨(v.1, 0), mem_subspaceOf_iff.mpr fun _ ⟨e, heB, hEq⟩ ↦
        hEq ▸ by simp [coneForm_apply, mem_subspaceOf_iff.mp v.2 e heB]⟩,
        LinearMap.mem_ker.mpr (by rw [resFunctional_apply, coneFun_top, LinearMap.snd_apply])⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ Subtype.ext <| Subtype.ext <| Prod.ext rfl (by
        have := LinearMap.mem_ker.mp w.2
        rw [resFunctional_apply, coneFun_top, LinearMap.snd_apply] at this; exact this.symm)
      right_inv := fun _ ↦ rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, eKer.finrank_eq, add_comm] at hrk
  rw [vectorSpan_affInter_of_nonempty ⟨x₀, hx₀⟩]; exact hrk.symm

theorem isAffineCircuit_iff_cone_isLinearCircuit (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (B : Set ι) :
    IsAffineCircuit g s B ↔ (affInter g B).Nonempty ∧
      IsLinearCircuit (coneFun g) (coneIdx s) (((↑) : ι → WithTop ι) '' B) := by
  have hdim_V : Module.finrank ℝ (V × ℝ) = Module.finrank ℝ V + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  constructor
  · rintro ⟨hBs, hBne, hne, hdim, hmin⟩; refine ⟨hne, ?_⟩; rw [isLinearCircuit_def]
    refine ⟨fun _ ⟨e, heB, hEq⟩ ↦ hEq ▸ coe_mem_coneIdx_iff.mpr (hBs heB),
      hBne.image _, ?_, fun C' hC' hC'ne hC'dim ↦ ?_⟩
    · rw [finrank_subspaceOf_coneFun_eq hne,
        Set.ncard_image_of_injective B WithTop.coe_injective, hdim_V]; omega
    · let B' : Set ι := ((↑) : ι → WithTop ι) ⁻¹' C'
      have hC'_eq : ((↑) : ι → WithTop ι) '' B' = C' := by
        ext u; exact ⟨fun ⟨e, he, hEq⟩ ↦ hEq ▸ he, fun hu ↦
          let ⟨e, _, hEq⟩ := hC'.subset hu
          ⟨e, by simp only [B', mem_preimage, hEq]; exact hu, hEq⟩⟩
      have hB'ssub : B' ⊂ B := by
        rw [← hC'_eq] at hC'
        refine ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun hEq ↦ hC'.ne (hEq ▸ rfl)⟩
        obtain ⟨e', he'B, he'⟩ := hC'.subset (mem_image_of_mem _ he)
        exact (WithTop.coe_inj.mp he') ▸ he'B
      have hB'ne : B'.Nonempty := let ⟨_, hu⟩ := hC'ne; let ⟨e, he, _⟩ := hC'_eq ▸ hu; ⟨e, he⟩
      have hne' : (affInter g B').Nonempty := hne.mono (affInter_anti hB'ssub.subset)
      rw [← hC'_eq, finrank_subspaceOf_coneFun_eq hne',
        Set.ncard_image_of_injective B' WithTop.coe_injective, hdim_V] at hC'dim
      exact hmin B' hB'ssub hB'ne ⟨hne', by omega⟩
  · rintro ⟨hne, hlin⟩; rw [isLinearCircuit_def] at hlin
    obtain ⟨hcs, hcne, hcdim, hcmin⟩ := hlin
    have hdim : Module.finrank ℝ (vectorSpan ℝ (affInter g B)) + B.ncard =
        Module.finrank ℝ V + 1 := by
      rw [finrank_subspaceOf_coneFun_eq hne,
        Set.ncard_image_of_injective B WithTop.coe_injective, hdim_V] at hcdim; omega
    refine ⟨fun _ heB ↦ coe_mem_coneIdx_iff.mp (hcs (mem_image_of_mem _ heB)),
      let ⟨_, e, he, _⟩ := hcne; ⟨e, he⟩, hne, hdim, fun B' hB' hB'ne ⟨hne', hdim'⟩ ↦ ?_⟩
    refine hcmin _ (ssubset_iff_subset_ne.mpr ⟨Set.image_mono hB'.subset, fun hEq ↦
      hB'.ne (Set.image_injective.mpr WithTop.coe_injective hEq)⟩) (hB'ne.image _) ?_
    rw [finrank_subspaceOf_coneFun_eq hne',
      Set.ncard_image_of_injective B' WithTop.coe_injective, hdim_V]; omega

theorem isAffineCircuit_iff_cone_isCircuit (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (B : Set ι) :
    IsAffineCircuit g s B ↔ (affInter g B).Nonempty ∧
      (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι))).IsCircuit
        (((↑) : ι → WithTop ι) '' B) := by
  rw [isAffineCircuit_iff_cone_isLinearCircuit, isLinearCircuit_iff_isCircuit]

omit [FiniteDimensional ℝ V] in
private lemma coneFun_mem_span_of_isCircuit {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {C : Set (WithTop ι)}
    (hC : (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι))).IsCircuit C)
    {e : WithTop ι} (he : e ∈ C) :
    coneFun g e ∈ Submodule.span ℝ (coneFun g '' (C \ {e})) := by
  by_contra hnot
  have hind := ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mp (hC.sdiff_singleton_indep he)).2
  have hli := (linearIndepOn_insert (s := C \ {e}) (a := e) fun h ↦ h.2 rfl).mpr ⟨hind, hnot⟩
  rw [insert_sdiff_singleton, insert_eq_of_mem he] at hli
  exact hC.not_indep ⟨hC.subset_ground, hli⟩

variable [LinearOrder ι]

theorem isAffineNBC_empty (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) : IsAffineNBC g s ∅ := by
  refine ⟨empty_subset _, ⟨0, by simp⟩, fun B hB hBsub ↦ ?_⟩
  obtain ⟨C, e, hC, he, rfl⟩ := hB
  have hC_eq : C = {e} := Subset.antisymm
    (Set.sdiff_eq_empty.mp (subset_empty_iff.mp hBsub)) (singleton_subset_iff.mpr he.1)
  have hdim_C : Module.finrank ℝ (vectorSpan ℝ (affInter g C)) = Module.finrank ℝ V := by
    have := hC.2.2.2.1; rw [hC_eq, Set.ncard_singleton] at this; rw [hC_eq]; omega
  have hsub_eq : subspaceOf (fun i ↦ (g i).1) {e} = LinearMap.ker (g e).1 := by ext x; simp
  rw [vectorSpan_affInter_of_nonempty hC.2.2.1, hC_eq, hsub_eq] at hdim_C
  obtain ⟨v, hv⟩ : ∃ v : V, (g e).1 v ≠ 0 := by
    by_contra h; push Not at h; exact hg e (hC.1 he.1) (LinearMap.ext h)
  have hrange : LinearMap.range (g e).1 = ⊤ :=
    eq_top_iff.mpr fun r _ ↦ ⟨(r / (g e).1 v) • v, by simp [hv]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (g e).1
  rw [hrange, finrank_top, Module.finrank_self, hdim_C] at hrk; omega

private lemma isAffineNBC_of_cone_isNBCMax_image {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {I : Set ι}
    (hNBC_I : IsNBCMax (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι)))
      (((↑) : ι → WithTop ι) '' I)) : IsAffineNBC g s I := by
  let M_cone := Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι))
  have hground : M_cone.E = (coneIdx s : Set (WithTop ι)) := Matroid.vectorMatroid_ground _ _ _
  have hI_sub : ((↑) : ι → WithTop ι) '' I ⊆ (coneIdx s : Set (WithTop ι)) :=
    hground ▸ hNBC_I.subset_ground
  have hIs : I ⊆ (s : Set ι) := fun _ heI ↦ coe_mem_coneIdx_iff.mp (hI_sub (mem_image_of_mem _ heI))
  have hne : (affInter g I).Nonempty := by
    rw [← resFunctional_coneFun_top_ne_zero_iff]; intro h0
    rw [resFunctional_eq_zero_iff_mem_span] at h0
    have hdep : M_cone.Dep (insert ⊤ (((↑) : ι → WithTop ι) '' I)) :=
      ⟨fun hind' ↦ ((linearIndepOn_insert (by simp [WithTop.coe_ne_top])).mp
        ((Matroid.vectorMatroid_indep_iff_linearIndepOn).mp hind').2).2 h0,
        hground ▸ insert_subset_iff.mpr ⟨top_mem_coneIdx s, hI_sub⟩⟩
    obtain ⟨C', hC'sub, hC'⟩ := hdep.exists_isCircuit_subset
    have htopC' : ⊤ ∈ C' := by_contra fun hnot ↦
      hC'.not_indep (hNBC_I.indep.subset fun u hu ↦ (hC'sub hu).resolve_left fun h ↦ hnot (h ▸ hu))
    rw [isNBCMax_def] at hNBC_I
    exact hNBC_I.2 ((isBrokenCircuitMax_def _ _).mpr ⟨C', ⊤, hC', ⟨htopC', fun _ _ ↦ le_top⟩, rfl⟩)
      fun u ⟨huC', hu_ne⟩ ↦ (hC'sub huC').resolve_left hu_ne
  refine ⟨hIs, hne, fun B hB hBI ↦ ?_⟩; obtain ⟨C, e, hC, he, rfl⟩ := hB
  have hmax' : IsGreatest (((↑) : ι → WithTop ι) '' C) (e : WithTop ι) :=
    ⟨mem_image_of_mem _ he.1, fun _ ⟨x, hxC, hEq⟩ ↦ hEq ▸ WithTop.coe_le_coe.mpr (he.2 hxC)⟩
  rw [isNBCMax_def] at hNBC_I
  exact hNBC_I.2 ((isBrokenCircuitMax_def _ _).mpr
    ⟨((↑) : ι → WithTop ι) '' C, e, (isAffineCircuit_iff_cone_isCircuit g s C).mp hC |>.2,
      hmax', by rw [Set.image_sdiff WithTop.coe_injective, Set.image_singleton]⟩)
    (Set.image_mono hBI)

theorem isAffineNBC_iff_cone_insert_top_isNBCMax (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (I : Set ι) :
    IsAffineNBC g s I ↔
      IsNBCMax (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι)))
        (insert ⊤ (((↑) : ι → WithTop ι) '' I)) := by
  constructor
  · rintro ⟨hIs, ⟨x₀, hx₀⟩, hno⟩; rw [isNBCMax_def, Matroid.vectorMatroid_ground]
    refine ⟨insert_subset (top_mem_coneIdx s) (fun _ ⟨e, heI, hEq⟩ ↦
      hEq ▸ coe_mem_coneIdx_iff.mpr (hIs heI)), fun B' hB' hB'sub ↦ ?_⟩
    rw [isBrokenCircuitMax_def] at hB'; obtain ⟨C', e', hC', he', rfl⟩ := hB'
    have hvanish : ∀ φ ∈ Submodule.span ℝ (coneFun g '' (((↑) : ι → WithTop ι) '' I)),
        φ (x₀, 1) = 0 := fun φ hφ ↦ by
      induction hφ using Submodule.span_induction with
      | mem _ hm => obtain ⟨_, ⟨i, hiI, rfl⟩, rfl⟩ := hm; simp [coneForm_apply, hx₀ i hiI]
      | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul _ _ _ h => simp [h]
    by_cases htop : ⊤ ∈ C'
    · have he'_eq : e' = ⊤ := he'.unique ⟨htop, fun _ _ ↦ le_top⟩; subst he'_eq
      have heval0 := hvanish (coneFun g ⊤)
        (Submodule.span_mono (Set.image_mono fun u hu ↦ (hB'sub hu).resolve_left hu.2)
          (coneFun_mem_span_of_isCircuit hC' htop))
      simp at heval0
    · let C₀ : Set ι := ((↑) : ι → WithTop ι) ⁻¹' C'
      have hC'_sub : C' ⊆ ((↑) : ι → WithTop ι) '' (s : Set ι) := fun u hu ↦ by
        rcases mem_coneIdx_iff.mp (hC'.subset_ground hu) with rfl | ⟨e, hes, rfl⟩
        exacts [(htop hu).elim, mem_image_of_mem _ hes]
      have hC'_eq : ((↑) : ι → WithTop ι) '' C₀ = C' :=
        Set.image_preimage_eq_iff.mpr (hC'_sub.trans (Set.image_subset_range _ _))
      obtain ⟨e₀, he₀C₀, he₀_eq⟩ : ∃ e₀ ∈ C₀, (e₀ : WithTop ι) = e' :=
        let ⟨e₀, _, hEq⟩ := hC'_sub he'.1
        ⟨e₀, by simp only [C₀, mem_preimage, hEq]; exact he'.1, hEq⟩
      subst he₀_eq
      have hB'_eq : C' \ {(e₀ : WithTop ι)} = ((↑) : ι → WithTop ι) '' (C₀ \ {e₀}) := by
        rw [Set.image_sdiff WithTop.coe_injective, Set.image_singleton, hC'_eq]
      have hdiff_sub : C₀ \ {e₀} ⊆ I := fun e he ↦ by
        rcases hB'sub (hB'_eq ▸ mem_image_of_mem _ he) with h1 | ⟨e', he'I, he'eq⟩
        exacts [(WithTop.coe_ne_top h1).elim, (WithTop.coe_inj.mp he'eq) ▸ he'I]
      have heval0 := hvanish (coneFun g (e₀ : WithTop ι))
        (Submodule.span_mono (Set.image_mono (hB'_eq ▸ Set.image_mono hdiff_sub))
          (coneFun_mem_span_of_isCircuit hC' he'.1))
      have hx₀_C₀ : x₀ ∈ affInter g C₀ := fun e heC₀ ↦ by
        by_cases hee : e = e₀
        · subst hee; simpa [coneForm_apply, sub_eq_zero] using heval0
        · exact hx₀ e (hdiff_sub ⟨heC₀, hee⟩)
      exact hno ⟨C₀, e₀, (isAffineCircuit_iff_cone_isCircuit g s C₀).mpr
          ⟨⟨x₀, hx₀_C₀⟩, hC'_eq ▸ hC'⟩,
        ⟨he₀C₀, fun e heC₀ ↦ WithTop.coe_le_coe.mp (he'.2 (hC'_eq ▸ mem_image_of_mem _ heC₀))⟩,
        rfl⟩ hdiff_sub
  · exact fun h ↦ isAffineNBC_of_cone_isNBCMax_image (h.subset (subset_insert _ _))

theorem isAffineNBC_iff_cone_isNBCMax (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι) (I : Set ι) :
    IsAffineNBC g s I ↔
      IsNBCMax (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι)))
        (((↑) : ι → WithTop ι) '' I) :=
  ⟨fun h ↦ ((isAffineNBC_iff_cone_insert_top_isNBCMax g s I).mp h).subset (subset_insert _ _),
    isAffineNBC_of_cone_isNBCMax_image⟩

theorem isAffineNBC_of_cone_isNBCMax {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {cB : Set (WithTop ι)}
    (hcB : IsNBCMax (Matroid.vectorMatroid ℝ (coneFun g) (coneIdx s : Set (WithTop ι))) cB) :
    IsAffineNBC g s (((↑) : ι → WithTop ι) ⁻¹' cB) :=
  (isAffineNBC_iff_cone_isNBCMax g s _).mpr (hcB.subset (Set.image_preimage_subset _ _))
end FiniteDimCircuits
end AffineCircuits

/-! ### 4. Region Coning Equivalences and Finiteness -/

section RegionConing
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma smul_mem_contractRegion_of_pos {f : ι → Module.Dual ℝ V} {s : Finset ι}
    {T B : Set ι} (R : Region (contractArrFinset f s T B)) {w : ↥(subspaceOf f B)}
    (hw : w ∈ R) {c : ℝ} (hc : 0 < c) : c • w ∈ R := by
  let γ : ℝ → ↥(subspaceOf f B) := fun t ↦ ((1 - t) + t * c) • w
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).smul
      continuous_const
  have hsub : γ '' Icc (0 : ℝ) 1 ⊆ setAffineComplement (contractArrFinset f s T B) := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [mem_setAffineComplement_contractArrFinset_iff]; intro e hes heT hne h0
    have hcoeff : 0 < (1 - t) + t * c := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      exacts [by linarith, add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht1) (mul_pos ht0' hc)]
    change f e (((1 - t) + t * c) • w.1) = 0 at h0
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h0
    exact (mem_setAffineComplement_contractArrFinset_iff.mp (R.subset_setAffineComplement hw))
      e hes heT hne (h0.resolve_left hcoeff.ne')
  rw [eq_regionOfPoint_of_mem hw, ← SetLike.mem_coe, coe_regionOfPoint]
  exact ((isConnected_Icc zero_le_one).image γ hcont.continuousOn).isPreconnected
    |>.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩ hsub
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩

omit [FiniteDimensional ℝ V] in
private lemma exists_conePoint_of_mem_complement {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {x₀ : V} (hx₀ : x₀ ∈ affContractComplement g s T B) :
    ∃ w₀ : ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)),
      w₀ ∈ setAffineComplement (contractArrFinset (coneFun g) (coneIdx s)
        (insert ⊤ (((↑) : ι → WithTop ι) '' T)) (((↑) : ι → WithTop ι) '' B)) ∧
      w₀.1 = embedOne V x₀ := by
  have h := embedOne_mem_posCone_iff.mpr hx₀; rw [posCone_affContractComplement] at h; exact h.1

private lemma isAffContractRegion_preimage_cone {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι}
    (R : Region (contractArrFinset (coneFun g) (coneIdx s)
      (insert ⊤ (((↑) : ι → WithTop ι) '' T)) (((↑) : ι → WithTop ι) '' B)))
    (hpos : Subtype.val '' (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) ⊆
      linHalfspacePos (coneFun g) ⊤) :
    IsAffContractRegion g s T B
      (embedOne V ⁻¹' (Subtype.val ''
        (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))))) ∧
    posCone (embedOne V ⁻¹' (Subtype.val ''
        (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))))) =
      Subtype.val '' (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) := by
  let W_sub := subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)
  let A_c := contractArrFinset (coneFun g) (coneIdx s)
    (insert ⊤ (((↑) : ι → WithTop ι) '' T)) (((↑) : ι → WithTop ι) '' B)
  let Δ := embedOne V ⁻¹' (Subtype.val '' (R : Set ↥W_sub))
  have hposCone : posCone Δ = Subtype.val '' (R : Set ↥W_sub) := by
    ext ⟨v, z⟩; simp only [mem_posCone_iff, mem_preimage, embedOne_apply, mem_image,
      SetLike.mem_coe, Subtype.exists, Δ]
    refine ⟨fun ⟨hz, w, hwW, hwR, hEq⟩ ↦ ⟨z • w, W_sub.smul_mem z hwW,
        smul_mem_contractRegion_of_pos R hwR hz, by
          calc z • w = z • (z⁻¹ • v, 1) := congrArg (z • ·) hEq
            _ = (v, z) := by ext <;> simp [smul_smul, hz.ne']⟩,
      fun ⟨⟨v', z'⟩, hwW, hwR, hEq⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hz : 0 < z' := mem_linHalfspacePos_iff.mp (hpos ⟨⟨(v', z'), hwW⟩, hwR, rfl⟩)
    exact ⟨hz, z'⁻¹ • (v', z'), W_sub.smul_mem z'⁻¹ hwW,
      smul_mem_contractRegion_of_pos R hwR (inv_pos.mpr hz), by ext <;> simp [hz.ne']⟩
  have hΔ_sub : Δ ⊆ affContractComplement g s T B := fun x hx ↦
    embedOne_mem_posCone_iff.mp <| (posCone_affContractComplement g s T B).symm ▸
      ⟨Set.image_mono R.subset_setAffineComplement (hposCone ▸ embedOne_mem_posCone_iff.mpr hx),
        mem_linHalfspacePos_iff.mpr (by simp)⟩
  obtain ⟨w₀, hw₀R⟩ := R.nonempty
  obtain ⟨x₀, hx₀Δ⟩ : Δ.Nonempty :=
    posCone_nonempty_iff.mp (hposCone.symm ▸ ⟨w₀.1, w₀, hw₀R, rfl⟩)
  have hΔ_conv : Convex ℝ Δ := (R.convex.linear_image W_sub.subtype).affine_preimage (embedOne V)
  let C := connectedComponentIn (affContractComplement g s T B) x₀
  have hC_comp : ∀ x ∈ C, ∃ w ∈ setAffineComplement A_c, w.1 = embedOne V x :=
    fun _ hxC ↦ exists_conePoint_of_mem_complement (connectedComponentIn_subset _ x₀ hxC)
  have hC_sub_W : embedOne V '' C ⊆ (W_sub : Set (V × ℝ)) := by
    rintro _ ⟨x, hxC, rfl⟩; obtain ⟨w, _, h⟩ := hC_comp x hxC; exact h ▸ w.2
  have hpre_conn : IsPreconnected (Subtype.val ⁻¹' (embedOne V '' C)) :=
    (Topology.IsInducing.subtypeVal (Y := V × ℝ) (t := (W_sub : Set (V × ℝ))))
      |>.isPreconnected_image.mp <| by
        rw [Set.image_preimage_eq_iff.mpr (Subtype.range_coe (α := V × ℝ) ▸ hC_sub_W)]
        exact isPreconnected_connectedComponentIn.image (embedOne V)
          continuous_embedOne.continuousOn
  have hpre_sub : Subtype.val ⁻¹' (embedOne V '' C) ⊆ setAffineComplement A_c :=
    fun _ ⟨x, hxC, hwx⟩ ↦ by
      obtain ⟨w', hw', h⟩ := hC_comp x hxC; exact Subtype.ext (h.trans hwx) ▸ hw'
  have ⟨u₀, hu₀R, hu₀_eq⟩ := hx₀Δ
  have hC_sub_Δ : C ⊆ Δ := fun x hxC ↦ ⟨⟨embedOne V x, hC_sub_W ⟨x, hxC, rfl⟩⟩, by
    have h1 := hpre_conn.subset_connectedComponentIn
      ⟨x₀, mem_connectedComponentIn (hΔ_sub hx₀Δ), hu₀_eq.symm⟩ hpre_sub
      (show (⟨embedOne V x, hC_sub_W ⟨x, hxC, rfl⟩⟩ : ↥W_sub) ∈
        Subtype.val ⁻¹' (embedOne V '' C) from ⟨x, hxC, rfl⟩)
    rwa [← coe_regionOfPoint (R.subset_setAffineComplement hu₀R),
      ← eq_regionOfPoint_of_mem hu₀R] at h1, rfl⟩
  exact ⟨⟨x₀, hΔ_sub hx₀Δ,
    Subset.antisymm (hΔ_conv.isPreconnected.subset_connectedComponentIn hx₀Δ hΔ_sub) hC_sub_Δ⟩,
    hposCone⟩

private lemma coneRegionOfPoint_subset_pos {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι}
    {T B : Set ι} {x₀ : V} (hx₀ : x₀ ∈ affContractComplement g s T B)
    {w₀ : ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))}
    (hw₀ : w₀ ∈ setAffineComplement (contractArrFinset (coneFun g) (coneIdx s)
      (insert ⊤ (((↑) : ι → WithTop ι) '' T)) (((↑) : ι → WithTop ι) '' B)))
    (hw₀_eq : w₀.1 = embedOne V x₀) :
    Subtype.val '' (regionOfPoint hw₀ :
      Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) ⊆
      linHalfspacePos (coneFun g) ⊤ := by
  have hne_top : resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B) ⊤ ≠ 0 :=
    (resFunctional_coneFun_top_ne_zero_iff g B).mpr ⟨x₀, hx₀.1⟩
  have hdisj := (convex_subset_pos_or_neg_of_ne_zero (regionOfPoint hw₀).convex
    (resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B) ⊤) fun y hy ↦ by
    rw [resFunctional_apply]
    exact (mem_setAffineComplement_contractArrFinset_iff.mp
      ((regionOfPoint hw₀).subset_setAffineComplement hy))
      ⊤ (top_mem_coneIdx s) (Or.inl rfl) hne_top).resolve_right fun hn ↦ by
    have h0 := hn (mem_regionOfPoint_self hw₀)
    change resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' B) ⊤ w₀ < 0 at h0
    rw [resFunctional_apply, coneFun_top, LinearMap.snd_apply, hw₀_eq, embedOne_apply] at h0
    linarith
  exact fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ mem_linHalfspacePos_iff.mpr
    ((resFunctional_apply _ _ _ y).symm ▸ hdisj hy)

/-- Canonical bijection between regions of `A_T / B` and positive-`z` regions of the
corresponding contracted cone arrangement `cA_T / cB`. -/
noncomputable def affContractRegionEquivPosCone (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (T B : Set ι) :
    AffContractRegion g s T B ≃
      {R : Region (contractArrFinset (coneFun g) (coneIdx s)
        (insert ⊤ (((↑) : ι → WithTop ι) '' T)) (((↑) : ι → WithTop ι) '' B)) //
        Subtype.val '' (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) ⊆
          linHalfspacePos (coneFun g) ⊤} where
  toFun Δ :=
    let hx₀ := Δ.subset_affContractComplement Δ.nonempty.some_mem
    let h := exists_conePoint_of_mem_complement hx₀
    ⟨regionOfPoint h.choose_spec.1,
      coneRegionOfPoint_subset_pos hx₀ h.choose_spec.1 h.choose_spec.2⟩
  invFun R :=
    ⟨embedOne V ⁻¹' (Subtype.val ''
        (R.1 : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)))),
      (isAffContractRegion_preimage_cone R.1 R.2).1⟩
  left_inv Δ := by
    let hx₀Δ := Δ.nonempty.some_mem
    let h := exists_conePoint_of_mem_complement (Δ.subset_affContractComplement hx₀Δ)
    let R₀ := regionOfPoint h.choose_spec.1
    let Δ'' : AffContractRegion g s T B :=
      ⟨embedOne V ⁻¹' (Subtype.val ''
          (R₀ : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)))),
        (isAffContractRegion_preimage_cone R₀
          (coneRegionOfPoint_subset_pos (Δ.subset_affContractComplement hx₀Δ)
            h.choose_spec.1 h.choose_spec.2)).1⟩
    have hx₀_mem : Δ.nonempty.some ∈ Δ'' :=
      ⟨h.choose, mem_regionOfPoint_self _, h.choose_spec.2⟩
    exact (eq_affContractRegionOfPoint_of_mem hx₀_mem).trans
      (eq_affContractRegionOfPoint_of_mem hx₀Δ).symm
  right_inv R := Subtype.ext <| by
    let Δ' : AffContractRegion g s T B :=
      ⟨embedOne V ⁻¹' (Subtype.val ''
          (R.1 : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)))),
        (isAffContractRegion_preimage_cone R.1 R.2).1⟩
    let hx₀ := Δ'.subset_affContractComplement Δ'.nonempty.some_mem
    let h := exists_conePoint_of_mem_complement hx₀
    obtain ⟨w₁, hw₁R, hw₁_eq⟩ := Δ'.nonempty.some_mem
    have hw_in : h.choose ∈ R.1 :=
      (show h.choose = w₁ from Subtype.ext (h.choose_spec.2.trans hw₁_eq.symm)) ▸ hw₁R
    exact SetLike.coe_injective (by
      simpa only [coe_regionOfPoint] using
        congrArg SetLike.coe (eq_regionOfPoint_of_mem hw_in).symm)

@[simp] theorem coe_affContractRegionEquivPosCone_symm (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (T B : Set ι)
    (R : {R : Region (contractArrFinset (coneFun g) (coneIdx s)
      (insert ⊤ (((↑) : ι → WithTop ι) '' T)) (((↑) : ι → WithTop ι) '' B)) //
      Subtype.val '' (R : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) ⊆
        linHalfspacePos (coneFun g) ⊤}) :
    ((affContractRegionEquivPosCone g s T B).symm R : Set V) =
      embedOne V ⁻¹' (Subtype.val ''
        (R.1 : Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)))) := by rfl

@[simp] theorem coe_affContractRegionEquivPosCone (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (T B : Set ι) (Δ : AffContractRegion g s T B) :
    Subtype.val '' ((affContractRegionEquivPosCone g s T B Δ).1 :
      Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B))) = posCone (Δ : Set V) := by
  have h1 : ((affContractRegionEquivPosCone g s T B).symm
      (affContractRegionEquivPosCone g s T B Δ) : Set V) = (Δ : Set V) :=
    congrArg SetLike.coe ((affContractRegionEquivPosCone g s T B).left_inv Δ)
  have h2 := (isAffContractRegion_preimage_cone
    (affContractRegionEquivPosCone g s T B Δ).1
    (affContractRegionEquivPosCone g s T B Δ).2).2
  rw [← coe_affContractRegionEquivPosCone_symm, h1] at h2; exact h2.symm

theorem AffContractRegion.convex {g : ι → Module.Dual ℝ V × ℝ} {s : Finset ι} {T B : Set ι}
    (R : AffContractRegion g s T B) : Convex ℝ (R : Set V) := by
  have h := ((affContractRegionEquivPosCone g s T B R).1.convex.linear_image
    (subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)).subtype).affine_preimage (embedOne V)
  have h_eq : embedOne V ⁻¹' (⇑(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)).subtype ''
      ((affContractRegionEquivPosCone g s T B R).1 :
        Set ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' B)))) = (R : Set V) := by
    change embedOne V ⁻¹' (Subtype.val '' _) = (R : Set V)
    rw [← coe_affContractRegionEquivPosCone_symm,
      Equiv.symm_apply_apply (affContractRegionEquivPosCone g s T B) R]
  rwa [h_eq] at h

noncomputable instance instFintypeAffContractRegion (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (T B : Set ι) : Fintype (AffContractRegion g s T B) := by
  classical exact Fintype.ofEquiv _ (affContractRegionEquivPosCone g s T B).symm

private noncomputable def coneTopEquiv (g : ι → Module.Dual ℝ V × ℝ) :
    ↥(subspaceOf (coneFun g) (((↑) : ι → WithTop ι) '' ∅)) ≃ᵃ[ℝ] (V × ℝ) :=
  ((LinearEquiv.ofEq _ _ (by simp [subspaceOf_empty])).trans Submodule.topEquiv).toAffineEquiv

omit [FiniteDimensional ℝ V] in
private lemma mapAffine_coneTop_eq (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    mapAffine (coneTopEquiv g) (contractArrFinset (coneFun g) (coneIdx s)
      (insert ⊤ (((↑) : ι → WithTop ι) '' (s : Set ι))) (((↑) : ι → WithTop ι) '' ∅)) =
      linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg) := by
  classical ext H
  simp only [mem_mapAffine_iff_exists, mem_contractArrFinset_iff, mem_linearArrFinset_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, _, hne, rfl⟩, rfl⟩; refine ⟨u, hu, ?_⟩; ext p
    rw [AffineHyperplane.mem_mkOfDual_iff, AffineHyperplane.mem_map_iff,
      AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply]; rfl
  · rintro ⟨u, hu, rfl⟩
    have hne : resFunctional (coneFun g) (((↑) : ι → WithTop ι) '' ∅) u ≠ 0 :=
      fun h0 ↦ coneFun_ne_zero g s hg u hu <| LinearMap.ext fun p ↦
        (resFunctional_apply (coneFun g) (((↑) : ι → WithTop ι) '' ∅) u
          ⟨p, by simp [subspaceOf_empty]⟩).symm.trans
          (DFunLike.congr_fun h0 ⟨p, by simp [subspaceOf_empty]⟩)
    have hu_in : u ∈ insert ⊤ (((↑) : ι → WithTop ι) '' (s : Set ι)) := by
      rcases mem_coneIdx_iff.mp hu with rfl | ⟨e, hes, rfl⟩
      exacts [Or.inl rfl, Or.inr (mem_image_of_mem _ hes)]
    refine ⟨AffineHyperplane.mkOfDual hne 0, ⟨u, hu, hu_in, hne, rfl⟩, ?_⟩; ext p
    rw [AffineHyperplane.mem_map_iff, AffineHyperplane.mem_mkOfDual_iff,
      AffineHyperplane.mem_mkOfDual_iff, resFunctional_apply]; rfl

theorem mem_linHalfspacePos_top_iff_inter_range_embedOne {g : ι → Module.Dual ℝ V × ℝ}
    {s : Finset ι} {hg : ∀ e ∈ s, (g e).1 ≠ 0}
    (R : Region (linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg))) :
    (R : Set (V × ℝ)) ⊆ linHalfspacePos (coneFun g) ⊤ ↔
      ((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty := by
  constructor
  · intro hpos; obtain ⟨⟨v, z⟩, hvR⟩ := R.nonempty
    have hz : 0 < z := mem_linHalfspacePos_iff.mp (hpos hvR)
    have hpt : embedOne V (z⁻¹ • v) = z⁻¹ • (v, z) := by ext <;> simp [hz.ne']
    have hcomp : ∀ u ∈ coneIdx s, coneFun g u (embedOne V (z⁻¹ • v)) ≠ 0 := fun u hu h0 ↦ by
      rw [hpt, map_smul, smul_eq_mul, mul_eq_zero] at h0
      exact (mem_setAffineComplement_linearArrFinset_iff.mp
        (R.subset_setAffineComplement hvR)) u hu (h0.resolve_left (inv_ne_zero hz.ne'))
    have hsgn : ∀ u ∈ coneIdx s,
        coneFun g u (v, z) < 0 ↔ coneFun g u (embedOne V (z⁻¹ • v)) < 0 := fun u _ ↦ by
      rw [hpt, map_smul, smul_eq_mul, mul_neg_iff]
      exact ⟨fun h ↦ Or.inl ⟨inv_pos.mpr hz, h⟩,
        fun h ↦ h.elim And.right fun ⟨hn, _⟩ ↦ absurd (inv_pos.mpr hz) hn.not_gt⟩
    exact ⟨embedOne V (z⁻¹ • v), mem_region_of_same_signs R hvR hcomp hsgn, mem_range_self _⟩
  · rintro ⟨_, hpR, ⟨x, rfl⟩⟩
    exact (region_subset_pos_or_neg_of_mem R (top_mem_coneIdx s)).resolve_right fun hneg ↦ by
      have h := mem_linHalfspaceNeg_iff.mp (hneg hpR); simp at h; linarith

private noncomputable def coneZeroRegionEquiv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    Region (contractArrFinset (coneFun g) (coneIdx s)
      (insert ⊤ (((↑) : ι → WithTop ι) '' (s : Set ι))) (((↑) : ι → WithTop ι) '' ∅)) ≃
      Region (linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg)) :=
  (regionEquivMapAffine (coneTopEquiv g) _).trans
    { toFun := fun R ↦ ⟨R.1, (mapAffine_coneTop_eq g s hg) ▸ R.2⟩
      invFun := fun R ↦ ⟨R.1, (mapAffine_coneTop_eq g s hg).symm ▸ R.2⟩
      left_inv := fun _ ↦ SetLike.coe_injective rfl
      right_inv := fun _ ↦ SetLike.coe_injective rfl }

private lemma coe_coneZeroRegionEquiv (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0)
    (R : Region (contractArrFinset (coneFun g) (coneIdx s)
      (insert ⊤ (((↑) : ι → WithTop ι) '' (s : Set ι))) (((↑) : ι → WithTop ι) '' ∅))) :
    (coneZeroRegionEquiv g s hg R : Set (V × ℝ)) = Subtype.val '' (SetLike.coe R) := by
  change (regionEquivMapAffine (coneTopEquiv g) _ R : Set (V × ℝ)) = _
  rw [coe_regionEquivMapAffine]; ext p
  exact ⟨fun ⟨q, hq, hp⟩ ↦ ⟨q, hq, hp⟩, fun ⟨q, hq, hp⟩ ↦ ⟨q, hq, hp⟩⟩

/-- Bijection `R(A) ≃ {Δ ∈ R(cA) | (Δ ∩ K₁).Nonempty}` (`\mathcal{R}(A)`) of Section 3.3. -/
noncomputable def affineRegionEquivConeRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) :
    Region (affineArrFinset g s hg) ≃
      {R : Region (linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg)) //
        ((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty} :=
  (affContractRegionZeroEquivRegion g s hg).symm.trans
    ((affContractRegionEquivPosCone g s (s : Set ι) ∅).trans
      (Equiv.subtypeEquiv (coneZeroRegionEquiv g s hg) fun R ↦ by
        rw [← coe_coneZeroRegionEquiv g s hg R,
          mem_linHalfspacePos_top_iff_inter_range_embedOne (hg := hg)]))

@[simp] theorem coe_affineRegionEquivConeRegion (g : ι → Module.Dual ℝ V × ℝ) (s : Finset ι)
    (hg : ∀ e ∈ s, (g e).1 ≠ 0) (R : Region (affineArrFinset g s hg)) :
    ((affineRegionEquivConeRegion g s hg R).1 : Set (V × ℝ)) = posCone (R : Set V) := by
  change (coneZeroRegionEquiv g s hg _ : Set (V × ℝ)) = _
  rw [coe_coneZeroRegionEquiv, coe_affContractRegionEquivPosCone,
    coe_affContractRegionZeroEquivRegion_symm]

@[simp] theorem coe_affineRegionEquivConeRegion_symm (g : ι → Module.Dual ℝ V × ℝ)
    (s : Finset ι) (hg : ∀ e ∈ s, (g e).1 ≠ 0)
    (R : {R : Region (linearArrFinset (coneFun g) (coneIdx s) (coneFun_ne_zero g s hg)) //
      ((R : Set (V × ℝ)) ∩ Set.range (embedOne V)).Nonempty}) :
    ((affineRegionEquivConeRegion g s hg).symm R : Set V) =
      embedOne V ⁻¹' (R.1 : Set (V × ℝ)) := by
  change embedOne V ⁻¹' (Subtype.val ''
    (SetLike.coe ((coneZeroRegionEquiv g s hg).symm R.1))) = _
  rw [← coe_coneZeroRegionEquiv g s hg ((coneZeroRegionEquiv g s hg).symm R.1),
    Equiv.apply_symm_apply]
end RegionConing

end Papers.arxiv_2408_03719
