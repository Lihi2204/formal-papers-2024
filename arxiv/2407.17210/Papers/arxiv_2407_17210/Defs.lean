module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Atoms
public import Mathlib.Order.Closure
public import Mathlib.Order.Sublattice

/-!
# Point-Generated Convex Hull Lattices: Core Definitions and API

Foundational definitions and algebraic/geometric API for Sections 1–5 of Carles Cardó,
*Convex hull lattices point generated* (`arXiv:2407.17210v1`).

## Main declarations

* `ConvexLattice E`: the complete lattice $\mathscr{K}(E)$ of convex subsets of a real module `E`.
* `chLattice X`: the point-generated convex hull sublattice $\mathscr{K}^d(X)$ of
  `ConvexLattice E` containing `⊥` ($\emptyset$) and all singletons `{x}` for `x ∈ X`.
* `InGeneralPosition`, `InConvexPosition`, `IsMaxCollinear`, `openHalfPlane`, `oppOpenHalfPlane`,
  `thetaRegion`: planar/affine geometric notions from Section 1.
* `IsConfigOfDim`, `rch`, `IsRelConvex`, `rchOperator`, `RchLattice`, `rchFinSublattice`,
  `ConfigHom`, `WeakConfigHom`, `ConfigIso`, `ConfigEquiv`, `ConfigAut`, `IsSubconfig`,
  `IsClosedSubconfig`, `relExtremePoints`, `subconfigCount`: configuration morphisms, equivalence,
  subconfigurations, and invariants from Section 2.
* `configCompletion`, `IsCompleteConfig`, `IsFinitelyCompletable`, `IsLatticeExtension`:
  completion, completeness, and lattice extensions from Section 3.
* `IsStrictCollinearChain`, `IsLinearConfig`, `IsTriangularConfig`, `IsDiamondConfigWithCenter`,
  `IsDiamondConfig`, `IsSubdiamondConfig`, `IsSporadicConfig`, `IsV5Config`, `IsBPosition`,
  `IsRConfig`, `IsRPrimeConfig`, `infLinearConfig`: planar configuration families from Section 4.
* `IsCrossSetup`, `crossConfig`, `IsSkewLinesSum`, `IsTriangularLineSum`, `IsBoundedPolytopeAtMost`,
  `chLatticePolytopes`: higher-dimensional constructions from Section 5.

## Source correspondence

* Section 1: `ConvexLattice`, `chLattice`,
  `chLattice_eq_sInf_of_nontrivial`, `IsMaxCollinear`, `InGeneralPosition`, `InConvexPosition`,
  `InConvexPosition.inGeneralPosition`, `openHalfPlane`, `oppOpenHalfPlane`, `thetaRegion`.
* Section 2: `IsConfigOfDim`, `rch`, `IsRelConvex`, `ConfigHom`, `ConfigIso`, `ConfigEquiv`,
  `ConfigAut`, `IsSubconfig`, `IsClosedSubconfig`, `relExtremePoints`, `subconfigCount`.
* Section 3: `configCompletion`, `IsCompleteConfig`, `IsFinitelyCompletable`, `rchOperator`,
  `RchLattice`, `rchFinSublattice`, `IsLatticeExtension`.
* Section 4: `IsLinearConfig`, `IsTriangularConfig`,
  `IsDiamondConfig`, `IsSubdiamondConfig`, `IsSporadicConfig`,
  `IsV5Config`, `IsBPosition`, `IsRConfig`, `IsRPrimeConfig`,
  `infLinearConfig`.
* Section 5: `IsCrossSetup`, `crossConfig`, `IsSkewLinesSum`, `IsTriangularLineSum`,
  `chLatticePolytopes`.

## Formalization Notes

See `README.md#formalization-notes` for statement notes on Section 2 (`IsSubconfig` vs
`IsClosedSubconfig` and Example 2.2), Section 3 (Proposition 3.5 on infinite complete
configurations and Proposition 3.6(iii) on face lattices), and Section 5 (Lemma 5.1 when
$c \notin \mathrm{ch}(X)$).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Ambient Euclidean spaces -/

/-- Ambient Euclidean space $\mathbb{R}^d$. -/
abbrev EuclideanSpaceDim (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev EuclideanPlane : Type :=
  EuclideanSpaceDim 2

/-- Construct a point `(x, y)` in `EuclideanPlane`. -/
def planePt (x y : ℝ) : EuclideanPlane :=
  !₂[x, y]

lemma planePt_def (x y : ℝ) : planePt x y = !₂[x, y] := by
  simp [planePt]

@[simp]
lemma planePt_apply_zero (x y : ℝ) : planePt x y 0 = x := by
  simp [planePt]

@[simp]
lemma planePt_apply_one (x y : ℝ) : planePt x y 1 = y := by
  simp [planePt]

lemma planePt_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planePt x₁ y₁ = planePt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun v : EuclideanPlane ↦ v 0) h,
      by simpa using congr_arg (fun v : EuclideanPlane ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### Section 1: Convex hull lattices and affine preliminaries -/

@[expose] section ConvexLatticeStruct

/-- The complete lattice $\mathscr{K}(E)$ of convex subsets of a real vector space `E`. -/
@[ext]
structure ConvexLattice (E : Type*) [AddCommGroup E] [Module ℝ E] : Type _ where
  /-- Underlying convex set in `E`. -/
  carrier : Set E
  /-- Convexity witness. -/
  convex' : Convex ℝ carrier

end ConvexLatticeStruct

section Section1

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

instance instSetLikeConvexLattice : SetLike (ConvexLattice E) E where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

instance instPartialOrderConvexLattice : PartialOrder (ConvexLattice E) :=
  PartialOrder.ofSetLike (ConvexLattice E)

/-- Construct an element of `ConvexLattice E` from a convex subset of `E`. -/
def mkConvex (s : Set E) (hs : Convex ℝ s) : ConvexLattice E :=
  ⟨s, hs⟩

@[simp]
lemma coe_mkConvex (s : Set E) (hs : Convex ℝ s) :
    ((mkConvex s hs : ConvexLattice E) : Set E) = s := by
  simp [mkConvex]; rfl

lemma convex_coe (A : ConvexLattice E) : Convex ℝ (A : Set E) :=
  A.convex'

@[simp]
lemma mkConvex_coe (A : ConvexLattice E) : mkConvex (A : Set E) (convex_coe A) = A := by
  apply SetLike.coe_injective
  simp [coe_mkConvex]

instance instBotConvexLattice : Bot (ConvexLattice E) where
  bot := ⟨∅, convex_empty⟩

instance instTopConvexLattice : Top (ConvexLattice E) where
  top := ⟨univ, convex_univ⟩

instance instMinConvexLattice : Min (ConvexLattice E) where
  min A B := ⟨(A : Set E) ∩ (B : Set E), A.2.inter B.2⟩

instance instMaxConvexLattice : Max (ConvexLattice E) where
  max A B := ⟨convexHull ℝ ((A : Set E) ∪ (B : Set E)), convex_convexHull ℝ _⟩

instance instInfSetConvexLattice : InfSet (ConvexLattice E) where
  sInf S := ⟨⋂ A ∈ S, (A : Set E), convex_iInter fun A ↦ convex_iInter fun _ ↦ A.2⟩

instance instSupSetConvexLattice : SupSet (ConvexLattice E) where
  sSup S := ⟨convexHull ℝ (⋃ A ∈ S, (A : Set E)), convex_convexHull ℝ _⟩

instance instCompleteLatticeConvexLattice : CompleteLattice (ConvexLattice E) where
  bot := ⊥
  bot_le _ _ h := False.elim h
  top := ⊤
  le_top _ _ _ := mem_univ _
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hAB hAC _ hx := ⟨hAB hx, hAC hx⟩
  sup := (· ⊔ ·)
  le_sup_left _ B := (subset_union_left (t := (B : Set E))).trans (subset_convexHull ℝ _)
  le_sup_right A _ := (subset_union_right (s := (A : Set E))).trans (subset_convexHull ℝ _)
  sup_le _ _ C hAC hBC := convexHull_min (union_subset hAC hBC) C.2
  __ := completeLatticeOfInf (ConvexLattice E)
    fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

lemma coe_le_coe {A B : ConvexLattice E} : (A : Set E) ⊆ (B : Set E) ↔ A ≤ B :=
  Iff.rfl

@[simp]
lemma coe_bot_convex : ((⊥ : ConvexLattice E) : Set E) = ∅ :=
  rfl

@[simp]
lemma coe_top_convex : ((⊤ : ConvexLattice E) : Set E) = univ :=
  rfl

@[simp]
lemma coe_inf_convex (A B : ConvexLattice E) :
    ((A ⊓ B : ConvexLattice E) : Set E) = (A : Set E) ∩ (B : Set E) :=
  rfl

@[simp]
lemma coe_sup_convex (A B : ConvexLattice E) :
    ((A ⊔ B : ConvexLattice E) : Set E) = convexHull ℝ ((A : Set E) ∪ (B : Set E)) :=
  rfl

@[simp]
lemma coe_sInf_convex (S : Set (ConvexLattice E)) :
    ((sInf S : ConvexLattice E) : Set E) = ⋂ A ∈ S, (A : Set E) :=
  rfl

/-- The singleton `{x}` as an element of `ConvexLattice E`. -/
def singletonConvex (x : E) : ConvexLattice E :=
  mkConvex {x} (convex_singleton x)

@[simp]
lemma coe_singletonConvex (x : E) :
    ((singletonConvex x : ConvexLattice E) : Set E) = {x} := by
  simp [singletonConvex]

lemma singletonConvex_injective : Function.Injective (singletonConvex (E := E)) := by
  intro x y h
  have hset : ({x} : Set E) = {y} := by simpa using congr_arg SetLike.coe h
  exact singleton_eq_singleton_iff.mp hset

@[simp]
lemma singletonConvex_inj {x y : E} : singletonConvex x = singletonConvex y ↔ x = y :=
  singletonConvex_injective.eq_iff

@[simp]
lemma singletonConvex_ne_bot (x : E) : singletonConvex x ≠ (⊥ : ConvexLattice E) := by
  intro h
  have hset : ({x} : Set E) = ∅ := by simpa using congr_arg SetLike.coe h
  exact singleton_ne_empty x hset

@[simp]
lemma singletonConvex_le_iff {x : E} {A : ConvexLattice E} :
    singletonConvex x ≤ A ↔ x ∈ (A : Set E) := by
  rw [← coe_le_coe, coe_singletonConvex, singleton_subset_iff]

lemma singletonConvex_inf_eq_bot {x y : E} (hxy : x ≠ y) :
    singletonConvex x ⊓ singletonConvex y = (⊥ : ConvexLattice E) := by
  apply SetLike.coe_injective
  ext z
  simp only [coe_inf_convex, coe_singletonConvex, coe_bot_convex, mem_inter_iff,
    mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro rfl rfl
  exact hxy rfl

lemma coe_finset_sup {ι : Type*} (S : Finset ι) (f : ι → ConvexLattice E) :
    ((S.sup f : ConvexLattice E) : Set E) = convexHull ℝ (⋃ i ∈ S, (f i : Set E)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, coe_sup_convex, ih]
    apply Subset.antisymm
    · refine convexHull_min (union_subset ?_ ?_) (convex_convexHull ℝ _)
      · exact (subset_biUnion_of_mem (u := fun i ↦ (f i : Set E))
          (Finset.mem_insert_self a s)).trans (subset_convexHull ℝ _)
      · exact convexHull_mono (biUnion_subset_biUnion_left fun _ hi ↦ Finset.mem_insert_of_mem hi)
    · refine convexHull_mono (iUnion₂_subset fun i hi ↦ ?_)
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact subset_union_left
      · exact (subset_biUnion_of_mem (u := fun j ↦ (f j : Set E)) hi').trans
          ((subset_convexHull ℝ (⋃ j ∈ s, (f j : Set E))).trans subset_union_right)

/-- The point-generated convex hull lattice $\mathscr{K}(X)$: the least sublattice of
`ConvexLattice E` containing `⊥` ($\emptyset$) and every singleton `{x}` for `x ∈ X`.
When `|X| ≥ 2` (`X.Nontrivial`), `⊥` is automatically generated as `{x} ⊓ {y}`
(see `chLattice_eq_sInf_of_nontrivial`), while including `⊥` ensures that $\emptyset$ serves as the
bottom element `0` for empty and one-point configurations ($L_1$, $\mathcal{L}_a = \{\emptyset,
\{a\}\}$). -/
def chLattice (X : Set E) : Sublattice (ConvexLattice E) :=
  sInf {L : Sublattice (ConvexLattice E) | ⊥ ∈ L ∧ ∀ x ∈ X, singletonConvex x ∈ L}

lemma chLattice_def (X : Set E) :
    chLattice X =
      sInf {L : Sublattice (ConvexLattice E) | ⊥ ∈ L ∧ ∀ x ∈ X, singletonConvex x ∈ L} := by
  rw [chLattice]

/-- Point-generated convex hull lattice $\mathscr{K}^d(X)$ for $X \subseteq \mathbb{R}^d$. -/
abbrev chLatticeDim (d : ℕ) (X : Set (EuclideanSpaceDim d)) :
    Sublattice (ConvexLattice (EuclideanSpaceDim d)) :=
  chLattice X

@[simp]
lemma bot_mem_chLattice (X : Set E) : (⊥ : ConvexLattice E) ∈ chLattice X := by
  rw [chLattice, Sublattice.mem_sInf]
  exact fun _ hL ↦ hL.1

lemma singleton_mem_chLattice {X : Set E} {x : E} (hx : x ∈ X) :
    singletonConvex x ∈ chLattice X := by
  rw [chLattice, Sublattice.mem_sInf]
  exact fun _ hL ↦ hL.2 x hx

lemma sup_mem_chLattice {X : Set E} {A B : ConvexLattice E}
    (hA : A ∈ chLattice X) (hB : B ∈ chLattice X) : A ⊔ B ∈ chLattice X :=
  (chLattice X).sup_mem hA hB

lemma inf_mem_chLattice {X : Set E} {A B : ConvexLattice E}
    (hA : A ∈ chLattice X) (hB : B ∈ chLattice X) : A ⊓ B ∈ chLattice X :=
  (chLattice X).inf_mem hA hB

lemma finset_sup_mem_chLattice {ι : Type*} {X : Set E} (S : Finset ι) (f : ι → ConvexLattice E)
    (hf : ∀ i ∈ S, f i ∈ chLattice X) : S.sup f ∈ chLattice X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact sup_mem_chLattice (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma mkConvex_convexHull_finset_mem_chLattice {X : Set E} {S : Finset E}
    (hS : (S : Set E) ⊆ X) :
    mkConvex (convexHull ℝ (S : Set E)) (convex_convexHull ℝ _) ∈ chLattice X := by
  have hsup : S.sup singletonConvex ∈ chLattice X :=
    finset_sup_mem_chLattice S singletonConvex fun x hx ↦ singleton_mem_chLattice (hS hx)
  have heq :
      S.sup singletonConvex = mkConvex (convexHull ℝ (S : Set E)) (convex_convexHull ℝ _) := by
    apply SetLike.coe_injective
    rw [coe_finset_sup, coe_mkConvex]
    congr 1
    ext z
    simp
  rwa [← heq]

/-- Bottom element of `chLattice X`, corresponding to the empty convex set `∅`. -/
instance instOrderBotChLattice (X : Set E) : OrderBot (chLattice X) where
  bot := ⟨⊥, bot_mem_chLattice X⟩
  bot_le A := bot_le (a := (A : ConvexLattice E))

@[simp]
lemma coe_bot_chLattice (X : Set E) :
    ((⊥ : chLattice X) : ConvexLattice E) = ⊥ :=
  rfl

/-- Structural induction principle for `chLattice X`. -/
theorem chLattice_induction {X : Set E} {P : ConvexLattice E → Prop}
    (hbot : P ⊥)
    (hpt : ∀ x ∈ X, P (singletonConvex x))
    (hsup : ∀ A B, A ∈ chLattice X → B ∈ chLattice X → P A → P B → P (A ⊔ B))
    (hinf : ∀ A B, A ∈ chLattice X → B ∈ chLattice X → P A → P B → P (A ⊓ B))
    {A : ConvexLattice E} (hA : A ∈ chLattice X) : P A := by
  let L : Sublattice (ConvexLattice E) :=
    { carrier := {B | B ∈ chLattice X ∧ P B}
      supClosed' := fun B₁ hB₁ B₂ hB₂ ↦
        ⟨sup_mem_chLattice hB₁.1 hB₂.1, hsup B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2⟩
      infClosed' := fun B₁ hB₁ B₂ hB₂ ↦
        ⟨inf_mem_chLattice hB₁.1 hB₂.1, hinf B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2⟩ }
  have hle : chLattice X ≤ L :=
    sInf_le ⟨⟨bot_mem_chLattice X, hbot⟩,
      fun _ hx ↦ ⟨singleton_mem_chLattice hx, hpt _ hx⟩⟩
  exact (hle hA).2

/-- Monotonicity of `chLattice`: `X ⊆ Y` implies `chLattice X ≤ chLattice Y`. -/
theorem chLattice_mono {X Y : Set E} (hXY : X ⊆ Y) : chLattice X ≤ chLattice Y :=
  sInf_le ⟨bot_mem_chLattice Y, fun _ hx ↦ singleton_mem_chLattice (hXY hx)⟩

/-- For any set `X` with at least two distinct points, `chLattice X` coincides with the plain
`(⊔, ⊓)`-sublattice generated by `{singletonConvex x | x ∈ X}` since `{x} ⊓ {y} = ⊥`. -/
theorem chLattice_eq_sInf_of_nontrivial {X : Set E} (hX : X.Nontrivial) :
    chLattice X = sInf {L : Sublattice (ConvexLattice E) | ∀ x ∈ X, singletonConvex x ∈ L} := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hX
  apply le_antisymm
  · refine le_sInf fun L hL ↦ sInf_le ⟨?_, hL⟩
    rw [← singletonConvex_inf_eq_bot hxy]
    exact L.inf_mem (hL x hx) (hL y hy)
  · exact le_sInf fun L hL ↦ sInf_le hL.2

private def affineEquivImageConvex {E' F' : Type*} [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup F'] [Module ℝ F'] (f : E' ≃ᵃ[ℝ] F') (A : ConvexLattice E') :
    ConvexLattice F' :=
  mkConvex (f '' (A : Set E'))
    (by simpa [AffineEquiv.coe_toAffineMap] using (convex_coe A).affine_image f.toAffineMap)

private lemma coe_affineEquivImageConvex {E' F' : Type*} [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup F'] [Module ℝ F'] (f : E' ≃ᵃ[ℝ] F') (A : ConvexLattice E') :
    (affineEquivImageConvex f A : Set F') = f '' (A : Set E') :=
  coe_mkConvex _ _

private lemma chLattice_image_affineEquiv {E' F' : Type*} [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup F'] [Module ℝ F'] {Y : Set E'} (f : E' ≃ᵃ[ℝ] F')
    {A : ConvexLattice E'} (hA : A ∈ chLattice Y) :
    affineEquivImageConvex f A ∈ chLattice (f '' Y) := by
  refine chLattice_induction
    (P := fun B ↦ affineEquivImageConvex f B ∈ chLattice (f '' Y)) ?_ ?_ ?_ ?_ hA
  · have h : affineEquivImageConvex f ⊥ = ⊥ := by
      apply SetLike.coe_injective
      rw [coe_affineEquivImageConvex]
      simp
    rw [h]
    exact bot_mem_chLattice _
  · intro z hz
    have h : affineEquivImageConvex f (singletonConvex z) = singletonConvex (f z) := by
      apply SetLike.coe_injective
      rw [coe_affineEquivImageConvex]
      simp
    rw [h]
    exact singleton_mem_chLattice ⟨z, hz, rfl⟩
  · intro B₁ B₂ _ _ ih₁ ih₂
    have h : affineEquivImageConvex f (B₁ ⊔ B₂) =
        affineEquivImageConvex f B₁ ⊔ affineEquivImageConvex f B₂ := by
      apply SetLike.coe_injective
      rw [coe_affineEquivImageConvex, coe_sup_convex, coe_sup_convex,
        coe_affineEquivImageConvex, coe_affineEquivImageConvex]
      rw [← image_union, ← AffineEquiv.coe_toAffineMap, ← AffineMap.image_convexHull]
    rw [h]
    exact sup_mem_chLattice ih₁ ih₂
  · intro B₁ B₂ _ _ ih₁ ih₂
    have h : affineEquivImageConvex f (B₁ ⊓ B₂) =
        affineEquivImageConvex f B₁ ⊓ affineEquivImageConvex f B₂ := by
      apply SetLike.coe_injective
      rw [coe_affineEquivImageConvex, coe_inf_convex, coe_inf_convex,
        coe_affineEquivImageConvex, coe_affineEquivImageConvex]
      exact image_inter f.injective
    rw [h]
    exact inf_mem_chLattice ih₁ ih₂

/-- An affine equivalence `e : E ≃ᵃ[ℝ] F` induces an order/lattice isomorphism
`chLattice X ≃o chLattice (e '' X)`. -/
def chLatticeOrderIsoOfAffineEquiv (e : E ≃ᵃ[ℝ] F) (X : Set E) :
    chLattice X ≃o chLattice (e '' X) := by
  let eLat : chLattice X ≃ chLattice (e '' X) :=
    { toFun := fun A ↦ ⟨affineEquivImageConvex e A.1, chLattice_image_affineEquiv e A.2⟩
      invFun := fun B ↦ ⟨affineEquivImageConvex e.symm B.1, by
        have hmem := chLattice_image_affineEquiv e.symm B.2
        have himg : (e.symm : F → E) '' ((e : E → F) '' X) = X := by
          ext z
          exact ⟨fun ⟨w, ⟨x, hx, hwx⟩, hwz⟩ ↦ by
            rw [← hwz, ← hwx, e.symm_apply_apply]; exact hx,
            fun hz ↦ ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩⟩
        rwa [himg] at hmem⟩
      left_inv := fun A ↦ by
        apply Subtype.ext
        apply SetLike.coe_injective
        dsimp only
        rw [coe_affineEquivImageConvex, coe_affineEquivImageConvex]
        ext z
        exact ⟨fun ⟨w, ⟨x, hx, hwx⟩, hwz⟩ ↦ by
          rw [← hwz, ← hwx, e.symm_apply_apply]; exact hx,
          fun hz ↦ ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩⟩
      right_inv := fun B ↦ by
        apply Subtype.ext
        apply SetLike.coe_injective
        dsimp only
        rw [coe_affineEquivImageConvex, coe_affineEquivImageConvex]
        ext z
        exact ⟨fun ⟨w, ⟨y, hy, hwy⟩, hwz⟩ ↦ by
          rw [← hwz, ← hwy, e.apply_symm_apply]; exact hy,
          fun hz ↦ ⟨e.symm z, ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩⟩ }
  exact
    { toEquiv := eLat
      map_rel_iff' := fun {A₁ A₂} ↦ by
        dsimp only [eLat]
        change (affineEquivImageConvex e A₁.1 : Set F) ⊆
          (affineEquivImageConvex e A₂.1 : Set F) ↔
          (A₁.1 : Set E) ⊆ (A₂.1 : Set E)
        rw [coe_affineEquivImageConvex, coe_affineEquivImageConvex]
        exact image_subset_image_iff e.injective }

/-- A subset `S ⊆ X` is maximal collinear in `X` if `|S| ≥ 3`, `S` is collinear, and adding any
point `x ∈ X \ S` breaks collinearity. -/
def IsMaxCollinear (S X : Set E) : Prop :=
  S ⊆ X ∧ 3 ≤ S.encard ∧ Collinear ℝ S ∧ ∀ x ∈ X \ S, ¬ Collinear ℝ (insert x S)

lemma isMaxCollinear_iff {S X : Set E} :
    IsMaxCollinear S X ↔
      S ⊆ X ∧ 3 ≤ S.encard ∧ Collinear ℝ S ∧ ∀ x ∈ X \ S, ¬ Collinear ℝ (insert x S) :=
  Iff.rfl

/-- A set of points `X` is in general position if it contains no three distinct collinear points. -/
def InGeneralPosition (X : Set E) : Prop :=
  ∀ S ⊆ X, S.encard = 3 → ¬ Collinear ℝ S

lemma inGeneralPosition_def {X : Set E} :
    InGeneralPosition X ↔ ∀ S ⊆ X, S.encard = 3 → ¬ Collinear ℝ S :=
  Iff.rfl

lemma inGeneralPosition_iff_forall_triple {X : Set E} :
    InGeneralPosition X ↔
      ∀ ⦃a b c : E⦄, a ∈ X → b ∈ X → c ∈ X → a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({a, b, c} : Set E) := by
  constructor
  · intro h a b c ha hb hc hab hbc hac
    apply h {a, b, c}
    · intro z hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · have hb_not : b ∉ ({c} : Set E) := by simp [hbc]
      have ha_not : a ∉ ({b, c} : Set E) := by simp [hab, hac]
      rw [encard_insert_of_notMem ha_not, encard_insert_of_notMem hb_not, encard_singleton]
      norm_num
  · intro h S hSX hcard
    have hcard' : S.encard = 2 + 1 := by rw [hcard]; norm_num
    obtain ⟨a, T, haT, rfl, hT2⟩ := encard_eq_add_one_iff.mp hcard'
    have hT2' : T.encard = 1 + 1 := by rw [hT2]; norm_num
    obtain ⟨b, U, hbU, rfl, hU1⟩ := encard_eq_add_one_iff.mp hT2'
    obtain ⟨c, rfl⟩ := encard_eq_one.mp hU1
    have hab : a ≠ b := fun hab ↦ haT (by simp [hab])
    have hac : a ≠ c := fun hac ↦ haT (by simp [hac])
    have hbc : b ≠ c := by simpa using hbU
    exact h (hSX (by simp)) (hSX (by simp)) (hSX (by simp)) hab hbc hac

/-- A set of points `X` is in convex position if no point `x ∈ X` belongs to the convex hull of
`X \ {x}`. -/
def InConvexPosition (X : Set E) : Prop :=
  ∀ x ∈ X, x ∉ convexHull ℝ (X \ {x})

lemma inConvexPosition_iff {X : Set E} :
    InConvexPosition X ↔ ∀ x ∈ X, x ∉ convexHull ℝ (X \ {x}) :=
  Iff.rfl

/-- Every set of points in convex position is in general position. -/
theorem InConvexPosition.inGeneralPosition {X : Set E} (hX : InConvexPosition X) :
    InGeneralPosition X := by
  rw [inGeneralPosition_iff_forall_triple]
  intro a b c ha hb hc hab hbc hac hcol
  have hwbtw : Wbtw ℝ a b c ∨ Wbtw ℝ b c a ∨ Wbtw ℝ c a b :=
    Collinear.wbtw_or_wbtw_or_wbtw hcol
  rcases hwbtw with h1 | h2 | h3
  · apply hX b hb
    have hmem : b ∈ segment ℝ a c := h1.mem_segment
    rw [← convexHull_pair] at hmem
    refine convexHull_mono ?_ hmem
    rintro z (rfl | rfl)
    · exact ⟨ha, hab⟩
    · exact ⟨hc, hbc.symm⟩
  · apply hX c hc
    have hmem : c ∈ segment ℝ b a := h2.mem_segment
    rw [← convexHull_pair] at hmem
    refine convexHull_mono ?_ hmem
    rintro z (rfl | rfl)
    · exact ⟨hb, hbc⟩
    · exact ⟨ha, hac⟩
  · apply hX a ha
    have hmem : a ∈ segment ℝ c b := h3.mem_segment
    rw [← convexHull_pair] at hmem
    refine convexHull_mono ?_ hmem
    rintro z (rfl | rfl)
    · exact ⟨hc, hac.symm⟩
    · exact ⟨hb, hab.symm⟩

/-- Open half-space $H^+(ab, c)$: points strictly on the same side of `affineSpan ℝ {a, b}` as
`c`. -/
def openHalfPlane (a b c : E) : Set E :=
  {x : E | (affineSpan ℝ ({a, b} : Set E)).SSameSide c x}

lemma openHalfPlane_def (a b c : E) :
    openHalfPlane a b c = {x : E | (affineSpan ℝ ({a, b} : Set E)).SSameSide c x} := by
  rw [openHalfPlane]

@[simp]
lemma mem_openHalfPlane_iff {a b c x : E} :
    x ∈ openHalfPlane a b c ↔ (affineSpan ℝ ({a, b} : Set E)).SSameSide c x :=
  Iff.rfl

/-- Opposite open half-space $H^-(ab, c)$: points strictly on the opposite side of
`affineSpan ℝ {a, b}` from `c`. -/
def oppOpenHalfPlane (a b c : E) : Set E :=
  {x : E | (affineSpan ℝ ({a, b} : Set E)).SOppSide c x}

lemma oppOpenHalfPlane_def (a b c : E) :
    oppOpenHalfPlane a b c = {x : E | (affineSpan ℝ ({a, b} : Set E)).SOppSide c x} := by
  rw [oppOpenHalfPlane]

@[simp]
lemma mem_oppOpenHalfPlane_iff {a b c x : E} :
    x ∈ oppOpenHalfPlane a b c ↔ (affineSpan ℝ ({a, b} : Set E)).SOppSide c x :=
  Iff.rfl

/-- The region $\Theta(a, b, c) = H^+(ab, c) \cap H^+(ac, b) \cap H^-(bc, a)$. -/
def thetaRegion (a b c : E) : Set E :=
  openHalfPlane a b c ∩ openHalfPlane a c b ∩ oppOpenHalfPlane b c a

lemma thetaRegion_def (a b c : E) :
    thetaRegion a b c = openHalfPlane a b c ∩ openHalfPlane a c b ∩ oppOpenHalfPlane b c a := by
  rw [thetaRegion]

@[simp]
lemma mem_thetaRegion_iff {a b c x : E} :
    x ∈ thetaRegion a b c ↔
      x ∈ openHalfPlane a b c ∧ x ∈ openHalfPlane a c b ∧ x ∈ oppOpenHalfPlane b c a := by
  simp [thetaRegion, and_assoc]

/-! ### Section 2: Configurations, morphisms, equivalence, and invariants -/

/-- A subset `X ⊆ ℝ^d` is a configuration of dimension `d` if its affine span is all of `ℝ^d`. -/
def IsConfigOfDim (d : ℕ) (X : Set (EuclideanSpaceDim d)) : Prop :=
  affineSpan ℝ X = ⊤

lemma isConfigOfDim_iff {d : ℕ} {X : Set (EuclideanSpaceDim d)} :
    IsConfigOfDim d X ↔ affineSpan ℝ X = ⊤ :=
  Iff.rfl

/-- Convex hull of `A` relative to `X`: $\mathrm{Rch}_X(A) = \mathrm{ch}(A) \cap X$. -/
def rch (X A : Set E) : Set E :=
  convexHull ℝ A ∩ X

@[simp]
lemma mem_rch_iff {X A : Set E} {x : E} :
    x ∈ rch X A ↔ x ∈ convexHull ℝ A ∧ x ∈ X :=
  Iff.rfl

lemma rch_def (X A : Set E) : rch X A = convexHull ℝ A ∩ X := by
  rw [rch]

/-- A subset `A` is relatively convex in `X` if `A ⊆ X` and `rch X A = A`. -/
def IsRelConvex (X A : Set E) : Prop :=
  rch X A = A

@[simp]
lemma isRelConvex_iff {X A : Set E} : IsRelConvex X A ↔ rch X A = A :=
  Iff.rfl

lemma IsRelConvex.subset {X A : Set E} (h : IsRelConvex X A) : A ⊆ X := by
  rw [← h]
  exact inter_subset_right

/-- The relative convex hull closure operator $\mathrm{Rch}_X$ on `Set X`. -/
def rchOperator (X : Set E) : ClosureOperator (Set X) :=
  ClosureOperator.ofPred
    (fun A : Set X ↦ {x : X | (x : E) ∈ convexHull ℝ (Subtype.val '' A)})
    (fun B : Set X ↦ {x : X | (x : E) ∈ convexHull ℝ (Subtype.val '' B)} = B)
    (fun _ x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
    (fun A ↦ by
      ext x
      constructor
      · intro hx
        have hsub : Subtype.val '' {y : X | (y : E) ∈ convexHull ℝ (Subtype.val '' A)} ⊆
            convexHull ℝ (Subtype.val '' A) := by
          rintro _ ⟨y, hy, rfl⟩
          exact hy
        exact convexHull_min hsub (convex_convexHull ℝ _) hx
      · intro hx
        exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
    (fun _ _ hAB hB ↦ by
      rw [← hB]
      intro x hx
      exact convexHull_mono (image_mono hAB) hx)

@[simp]
lemma mem_rchOperator_iff {X : Set E} {A : Set X} {x : X} :
    x ∈ rchOperator X A ↔ (x : E) ∈ convexHull ℝ (Subtype.val '' A) :=
  Iff.rfl

lemma image_val_rchOperator (X : Set E) (A : Set X) :
    Subtype.val '' (rchOperator X A : Set X) = rch X (Subtype.val '' A) := by
  ext z
  simp only [mem_image, mem_rchOperator_iff, mem_rch_iff]
  constructor
  · rintro ⟨⟨z, hzX⟩, hz, rfl⟩
    exact ⟨hz, hzX⟩
  · rintro ⟨hz, hzX⟩
    exact ⟨⟨z, hzX⟩, hz, rfl⟩

@[expose] section RchLatticeStruct

/-- The complete lattice $\mathscr{R}(X)$ of relatively convex subsets of `X`. -/
@[ext]
structure RchLattice (X : Set E) : Type _ where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Relative convexity witness. -/
  isClosed' : (rchOperator X).IsClosed carrier

end RchLatticeStruct

instance instSetLikeRchLattice (X : Set E) : SetLike (RchLattice X) X where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

instance instPartialOrderRchLattice (X : Set E) : PartialOrder (RchLattice X) :=
  PartialOrder.ofSetLike (RchLattice X)

/-- Construct an element of `RchLattice X` from `rchOperator X A`. -/
def mkRchClosed {X : Set E} (A : Set X) : RchLattice X :=
  ⟨rchOperator X A, (rchOperator X).isClosed_closure A⟩

@[simp]
lemma coe_mkRchClosed {X : Set E} (A : Set X) :
    ((mkRchClosed A : RchLattice X) : Set X) = rchOperator X A := by
  simp [mkRchClosed]; rfl

instance instBotRchLattice (X : Set E) : Bot (RchLattice X) where
  bot := ⟨∅, (rchOperator X).isClosed_iff.mpr (by
    ext x
    change (x : E) ∈ convexHull ℝ (Subtype.val '' (∅ : Set X)) ↔ False
    simp)⟩

instance instTopRchLattice (X : Set E) : Top (RchLattice X) where
  top := ⟨univ, (rchOperator X).isClosed_top⟩

instance instMinRchLattice (X : Set E) : Min (RchLattice X) where
  min A B := ⟨(A : Set X) ∩ (B : Set X), by
    rw [(rchOperator X).isClosed_iff]
    apply Subset.antisymm _ ((rchOperator X).le_closure _)
    exact subset_inter
      (((rchOperator X).monotone inter_subset_left).trans A.isClosed'.closure_eq.le)
      (((rchOperator X).monotone inter_subset_right).trans B.isClosed'.closure_eq.le)⟩

instance instMaxRchLattice (X : Set E) : Max (RchLattice X) where
  max A B := mkRchClosed ((A : Set X) ∪ (B : Set X))

instance instInfSetRchLattice (X : Set E) : InfSet (RchLattice X) where
  sInf S := ⟨⋂ A ∈ S, (A : Set X), by
    rw [(rchOperator X).isClosed_iff]
    apply Subset.antisymm _ ((rchOperator X).le_closure _)
    intro x hx
    simp only [mem_iInter]
    intro A hA
    exact A.isClosed'.closure_eq.le ((rchOperator X).monotone (biInter_subset_of_mem hA) hx)⟩

instance instSupSetRchLattice (X : Set E) : SupSet (RchLattice X) where
  sSup S := mkRchClosed (⋃ A ∈ S, (A : Set X))

instance instCompleteLatticeRchLattice (X : Set E) : CompleteLattice (RchLattice X) where
  bot := ⊥
  bot_le _ _ h := False.elim h
  top := ⊤
  le_top _ _ _ := mem_univ _
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hAB hAC _ hx := ⟨hAB hx, hAC hx⟩
  sup := (· ⊔ ·)
  le_sup_left A B := by
    change (A : Set X) ⊆ (mkRchClosed ((A : Set X) ∪ (B : Set X)) : Set X)
    rw [coe_mkRchClosed]
    exact subset_union_left.trans ((rchOperator X).le_closure _)
  le_sup_right A B := by
    change (B : Set X) ⊆ (mkRchClosed ((A : Set X) ∪ (B : Set X)) : Set X)
    rw [coe_mkRchClosed]
    exact subset_union_right.trans ((rchOperator X).le_closure _)
  sup_le A B C hAC hBC := by
    change (mkRchClosed ((A : Set X) ∪ (B : Set X)) : Set X) ⊆ (C : Set X)
    rw [coe_mkRchClosed]
    exact C.2.closure_le_iff.mpr (union_subset hAC hBC)
  __ := completeLatticeOfInf (RchLattice X)
    fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

@[simp]
lemma coe_bot_rch (X : Set E) : ((⊥ : RchLattice X) : Set X) = ∅ :=
  rfl

@[simp]
lemma coe_top_rch (X : Set E) : ((⊤ : RchLattice X) : Set X) = univ :=
  rfl

@[simp]
lemma coe_inf_rch {X : Set E} (A B : RchLattice X) :
    ((A ⊓ B : RchLattice X) : Set X) = (A : Set X) ∩ (B : Set X) :=
  rfl

@[simp]
lemma coe_sup_rch {X : Set E} (A B : RchLattice X) :
    ((A ⊔ B : RchLattice X) : Set X) = rchOperator X ((A : Set X) ∪ (B : Set X)) := by
  change (mkRchClosed ((A : Set X) ∪ (B : Set X)) : Set X) = _
  exact coe_mkRchClosed _

/-- Singleton relative closure in `RchLattice X` (which equals `{x}` as a subset of `X`). -/
def singletonRch {X : Set E} (x : X) : RchLattice X :=
  ⟨{x}, (rchOperator X).isClosed_iff.mpr (by
    ext y
    change (y : E) ∈ convexHull ℝ (Subtype.val '' ({x} : Set X)) ↔ y = x
    simp [Subtype.ext_iff])⟩

@[simp]
lemma coe_singletonRch {X : Set E} (x : X) :
    ((singletonRch x : RchLattice X) : Set X) = {x} := by
  simp [singletonRch]; rfl

/-- Sublattice $\mathscr{R}_{\mathrm{fin}}(X) \subseteq \mathscr{R}(X)$ generated by `⊥` and point
singletons of `X` (i.e., finitely generated relatively convex subsets of `X`). -/
def rchFinSublattice (X : Set E) : Sublattice (RchLattice X) :=
  sInf {L : Sublattice (RchLattice X) | ⊥ ∈ L ∧ ∀ x : X, singletonRch x ∈ L}

lemma rchFinSublattice_def (X : Set E) :
    rchFinSublattice X =
      sInf {L : Sublattice (RchLattice X) | ⊥ ∈ L ∧ ∀ x : X, singletonRch x ∈ L} := by
  rw [rchFinSublattice]

@[expose] section ConfigHomStructs

/-- A morphism of configurations `f : X → Y`, commuting with relative convex hulls:
$f(\mathrm{Rch}_X(A)) = \mathrm{Rch}_Y(f(A))$ for every subset $A \subseteq X$. -/
@[ext]
structure ConfigHom (X : Set E) (Y : Set F) where
  /-- Underlying map of points. -/
  toFun : X → Y
  /-- Commutation with relative convex hulls on all subsets `A ⊆ X`. -/
  map_rchOperator' : ∀ A : Set X, toFun '' rchOperator X A = rchOperator Y (toFun '' A)

/-- Weak convexity-preserving map of configurations satisfying the inclusion
$f(\mathrm{Rch}_X(A)) \subseteq \mathrm{Rch}_Y(f(A))$ for every $A \subseteq X$. -/
@[ext]
structure WeakConfigHom (X : Set E) (Y : Set F) where
  /-- Underlying map of points. -/
  toFun : X → Y
  /-- Forward inclusion of relative convex hulls on all subsets `A ⊆ X`. -/
  image_rchOperator_subset' : ∀ A : Set X, toFun '' rchOperator X A ⊆ rchOperator Y (toFun '' A)

/-- An isomorphism of configurations `X ≃ Y`, i.e., a bijective configuration morphism. -/
structure ConfigIso (X : Set E) (Y : Set F) extends X ≃ Y where
  /-- Commutation with relative convex hulls on all subsets `A ⊆ X`. -/
  map_rchOperator' : ∀ A : Set X, toEquiv '' rchOperator X A = rchOperator Y (toEquiv '' A)

end ConfigHomStructs

instance instFunLikeConfigHom (X : Set E) (Y : Set F) : FunLike (ConfigHom X Y) X Y where
  coe := ConfigHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
lemma ConfigHom.map_rchOperator {X : Set E} {Y : Set F} (f : ConfigHom X Y) (A : Set X) :
    f '' rchOperator X A = rchOperator Y (f '' A) :=
  f.map_rchOperator' A

instance instFunLikeWeakConfigHom (X : Set E) (Y : Set F) :
    FunLike (WeakConfigHom X Y) X Y where
  coe := WeakConfigHom.toFun
  coe_injective f g h := by cases f; cases g; congr

instance instEquivLikeConfigIso (X : Set E) (Y : Set F) : EquivLike (ConfigIso X Y) X Y where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    congr
    exact Equiv.coe_fn_injective h

@[ext]
lemma ConfigIso.ext {X : Set E} {Y : Set F} {f g : ConfigIso X Y} (h : ∀ x, f x = g x) :
    f = g :=
  DFunLike.coe_injective (funext h)

@[simp]
lemma ConfigIso.map_rchOperator {X : Set E} {Y : Set F} (f : ConfigIso X Y) (A : Set X) :
    f '' rchOperator X A = rchOperator Y (f '' A) :=
  f.map_rchOperator' A

/-- Forgetful conversion from `ConfigIso X Y` to `ConfigHom X Y`. -/
def ConfigIso.toConfigHom {X : Set E} {Y : Set F} (f : ConfigIso X Y) : ConfigHom X Y where
  toFun := f
  map_rchOperator' := f.map_rchOperator'

/-- Identity configuration isomorphism. -/
def ConfigIso.refl (X : Set E) : ConfigIso X X where
  toEquiv := Equiv.refl X
  map_rchOperator' A := by simp

/-- Inverse of a configuration isomorphism. -/
def ConfigIso.symm {X : Set E} {Y : Set F} (f : ConfigIso X Y) : ConfigIso Y X where
  toEquiv := f.toEquiv.symm
  map_rchOperator' B := by
    have h := f.map_rchOperator (f.toEquiv.symm '' B)
    have himg : (f : X → Y) '' (f.toEquiv.symm '' B) = B := f.toEquiv.image_symm_image B
    rw [himg] at h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ (f : X → Y) '' rchOperator X (f.toEquiv.symm '' B) := by rwa [h]
      obtain ⟨x', hx', rfl⟩ := hy'
      have hxx : f.toEquiv.symm (f x') = x' := f.toEquiv.symm_apply_apply x'
      rwa [hxx]
    · intro hx
      refine ⟨f x, ?_, f.toEquiv.symm_apply_apply x⟩
      rw [← h]
      exact ⟨x, hx, rfl⟩

/-- Composition of configuration isomorphisms. -/
def ConfigIso.trans {X : Set E} {Y : Set F} {Z : Set G}
    (f : ConfigIso X Y) (g : ConfigIso Y Z) : ConfigIso X Z where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_rchOperator' A := by
    change (g ∘ f) '' rchOperator X A = rchOperator Z ((g ∘ f) '' A)
    rw [image_comp, f.map_rchOperator, g.map_rchOperator, image_comp]

/-- Equivalence of configurations ($X \equiv Y$): existence of a `ConfigIso X Y`. -/
def ConfigEquiv (X : Set E) (Y : Set F) : Prop :=
  Nonempty (ConfigIso X Y)

lemma configEquiv_def {X : Set E} {Y : Set F} :
    ConfigEquiv X Y ↔ Nonempty (ConfigIso X Y) :=
  Iff.rfl

@[refl]
lemma ConfigEquiv.refl (X : Set E) : ConfigEquiv X X :=
  ⟨ConfigIso.refl X⟩

@[symm]
lemma ConfigEquiv.symm {X : Set E} {Y : Set F} (h : ConfigEquiv X Y) : ConfigEquiv Y X :=
  h.map ConfigIso.symm

@[trans]
lemma ConfigEquiv.trans {X : Set E} {Y : Set F} {Z : Set G}
    (hXY : ConfigEquiv X Y) (hYZ : ConfigEquiv Y Z) : ConfigEquiv X Z :=
  ⟨hXY.some.trans hYZ.some⟩

/-- Automorphism group $\mathrm{Aut}(X)$ of a configuration `X`. -/
abbrev ConfigAut (X : Set E) : Type _ :=
  ConfigIso X X

instance instGroupConfigAut (X : Set E) : Group (ConfigIso X X) where
  mul f g := g.trans f
  one := ConfigIso.refl X
  inv := ConfigIso.symm
  mul_assoc _ _ _ := by ext _; rfl
  one_mul _ := by ext _; rfl
  mul_one _ := by ext _; rfl
  inv_mul_cancel f := by
    ext x
    exact congr_arg Subtype.val (f.toEquiv.symm_apply_apply x)

lemma ConfigIso.coe_toEquiv {X : Set E} {Y : Set F} (f : ConfigIso X Y) :
    (f.toEquiv : X → Y) = f :=
  rfl

lemma ConfigIso.mk_apply {X : Set E} {Y : Set F} (e : X ≃ Y)
    (h : ∀ A : Set X, e '' rchOperator X A = rchOperator Y (e '' A)) (x : X) :
    (ConfigIso.mk e h) x = e x :=
  rfl

@[simp]
lemma ConfigIso.refl_apply {X : Set E} (x : X) : ConfigIso.refl X x = x := by
  change (ConfigIso.refl X).toEquiv x = x; rw [ConfigIso.refl]; rfl

lemma ConfigIso.symm_apply {X : Set E} {Y : Set F} (f : ConfigIso X Y) (y : Y) :
    f.symm y = f.toEquiv.symm y := by
  change f.symm.toEquiv y = f.toEquiv.symm y; rw [ConfigIso.symm]

@[simp]
lemma ConfigIso.symm_apply_apply {X : Set E} {Y : Set F} (f : ConfigIso X Y) (x : X) :
    f.symm (f x) = x := by
  rw [ConfigIso.symm_apply, ← ConfigIso.coe_toEquiv, Equiv.symm_apply_apply]

@[simp]
lemma ConfigIso.apply_symm_apply {X : Set E} {Y : Set F} (f : ConfigIso X Y) (y : Y) :
    f (f.symm y) = y := by
  rw [ConfigIso.symm_apply, ← ConfigIso.coe_toEquiv, Equiv.apply_symm_apply]

@[simp]
lemma ConfigIso.trans_apply {X : Set E} {Y : Set F} {Z : Set G}
    (f : ConfigIso X Y) (g : ConfigIso Y Z) (x : X) :
    (f.trans g) x = g (f x) := by
  change (f.trans g).toEquiv x = g (f x); rw [ConfigIso.trans]; rfl

@[simp]
lemma configAut_one_apply {X : Set E} (x : X) : (1 : ConfigAut X) x = x := by
  change ConfigIso.refl X x = x; exact ConfigIso.refl_apply x

@[simp]
lemma configAut_mul_apply {X : Set E} (f g : ConfigAut X) (x : X) :
    (f * g) x = f (g x) := by
  change (g.trans f) x = f (g x); exact ConfigIso.trans_apply g f x

@[simp]
lemma configAut_inv_apply {X : Set E} (f : ConfigAut X) (x : X) :
    (f⁻¹ : ConfigAut X) x = f.symm x := by
  change f.symm x = f.symm x; rfl

/-- `X` is a subconfiguration of `Y` if `X` is equivalent as a configuration to some subset
`S ⊆ Y` (equipped with the subspace relative convex hull $\mathrm{Rch}_S(A) = \mathrm{ch}(A) \cap
S$). -/
def IsSubconfig (X : Set E) (Y : Set F) : Prop :=
  ∃ S ⊆ Y, ConfigEquiv X S

lemma isSubconfig_iff {X : Set E} {Y : Set F} :
    IsSubconfig X Y ↔ ∃ S ⊆ Y, ConfigEquiv X S :=
  Iff.rfl

/-- Closed subconfiguration relation: existence of an injective configuration morphism
`f : ConfigHom X Y` (forcing the image of `f` to be relatively convex in `Y`). -/
def IsClosedSubconfig (X : Set E) (Y : Set F) : Prop :=
  ∃ f : ConfigHom X Y, Function.Injective f

lemma isClosedSubconfig_iff {X : Set E} {Y : Set F} :
    IsClosedSubconfig X Y ↔ ∃ f : ConfigHom X Y, Function.Injective f :=
  Iff.rfl

/-- Relative extreme points $\mathrm{Rext}(X) = \{x \in X \mid X \setminus \{x\} \text{ is
relatively convex in } X\}$. -/
def relExtremePoints (X : Set E) : Set E :=
  {x ∈ X | IsRelConvex X (X \ {x})}

lemma relExtremePoints_def (X : Set E) :
    relExtremePoints X = {x ∈ X | IsRelConvex X (X \ {x})} := by
  rw [relExtremePoints]

@[simp]
lemma mem_relExtremePoints_iff {X : Set E} {x : E} :
    x ∈ relExtremePoints X ↔ x ∈ X ∧ IsRelConvex X (X \ {x}) :=
  Iff.rfl

/-- Number of subconfigurations `#_Z(X)` of `X` equivalent to `Z`. -/
noncomputable def subconfigCount (Z : Set E) (X : Set F) : ℕ :=
  {S : Set F | S ⊆ X ∧ ConfigEquiv S Z}.ncard

lemma subconfigCount_def (Z : Set E) (X : Set F) :
    subconfigCount Z X = {S : Set F | S ⊆ X ∧ ConfigEquiv S Z}.ncard := by
  rw [subconfigCount]

/-! ### Section 3: Completion, completeness, and lattice extensions -/

/-- Completion $\overline{X} = \{x \in E \mid \{x\} \in \mathscr{K}(X)\}$ of a configuration `X`. -/
def configCompletion (X : Set E) : Set E :=
  {x : E | singletonConvex x ∈ chLattice X}

lemma configCompletion_def (X : Set E) :
    configCompletion X = {x : E | singletonConvex x ∈ chLattice X} := by
  rw [configCompletion]

@[simp]
lemma mem_configCompletion_iff {X : Set E} {x : E} :
    x ∈ configCompletion X ↔ singletonConvex x ∈ chLattice X :=
  Iff.rfl

lemma subset_configCompletion (X : Set E) : X ⊆ configCompletion X :=
  fun _ hx ↦ singleton_mem_chLattice hx

lemma configCompletion_mono {X Y : Set E} (hXY : X ⊆ Y) :
    configCompletion X ⊆ configCompletion Y :=
  fun _ hx ↦ chLattice_mono hXY hx

/-- A lattice homomorphism `F_hom : chLattice X → chLattice Y` is a lattice extension of a
configuration morphism `f : ConfigHom X Y` if `F_hom({x}) = {f(x)}` for every `x ∈ X`. -/
def IsLatticeExtension {X : Set E} {Y : Set F} (f : ConfigHom X Y)
    (F_hom : LatticeHom (chLattice X) (chLattice Y)) : Prop :=
  ∀ x : X, (F_hom ⟨singletonConvex x.1, singleton_mem_chLattice x.2⟩ : ConvexLattice F) =
    singletonConvex (f x).1

lemma isLatticeExtension_iff {X : Set E} {Y : Set F} (f : ConfigHom X Y)
    (F_hom : LatticeHom (chLattice X) (chLattice Y)) :
    IsLatticeExtension f F_hom ↔
      ∀ x : X, (F_hom ⟨singletonConvex x.1, singleton_mem_chLattice x.2⟩ : ConvexLattice F) =
        singletonConvex (f x).1 :=
  Iff.rfl

end Section1

section Completeness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A configuration `X` is complete if $\overline{X} = X$. -/
def IsCompleteConfig (X : Set E) : Prop :=
  configCompletion X = X

@[simp]
lemma isCompleteConfig_iff {X : Set E} : IsCompleteConfig X ↔ configCompletion X = X :=
  Iff.rfl

/-- A configuration `X` is finitely completable if its completion $\overline{X}$ is finite. -/
def IsFinitelyCompletable (X : Set E) : Prop :=
  (configCompletion X).Finite

@[simp]
lemma isFinitelyCompletable_iff {X : Set E} :
    IsFinitelyCompletable X ↔ (configCompletion X).Finite :=
  Iff.rfl

/-- For every `X`, `chLattice (configCompletion X) = chLattice X`. -/
@[simp]
theorem chLattice_configCompletion (X : Set E) :
    chLattice (configCompletion X) = chLattice X := by
  apply le_antisymm
  · exact sInf_le ⟨bot_mem_chLattice X, fun _ hx ↦ hx⟩
  · exact chLattice_mono (subset_configCompletion X)

/-- The completion $\overline{X}$ of any configuration `X` is complete. -/
theorem isCompleteConfig_configCompletion (X : Set E) :
    IsCompleteConfig (configCompletion X) := by
  ext x
  simp

end Completeness

/-! ### Section 4: Planar configuration families -/

section Section4

/-- A finite sequence `a : Fin n → E` forms a strict collinear chain $a_1{-}\cdots{-}a_n$ if it
lies along an affine line `p₀ + ℝ • v` (`v ≠ 0`) with strictly increasing real parameters. -/
def IsStrictCollinearChain {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (a : Fin n → E) : Prop :=
  ∃ (p₀ v : E) (t : Fin n → ℝ), v ≠ 0 ∧ StrictMono t ∧ ∀ i, a i = p₀ + t i • v

lemma isStrictCollinearChain_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (a : Fin n → E) :
    IsStrictCollinearChain a ↔
      ∃ (p₀ v : E) (t : Fin n → ℝ), v ≠ 0 ∧ StrictMono t ∧ ∀ i, a i = p₀ + t i • v :=
  Iff.rfl

lemma IsStrictCollinearChain.injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {n : ℕ} {a : Fin n → E} (h : IsStrictCollinearChain a) :
    Function.Injective a := by
  obtain ⟨p₀, v, t, hv, ht, ha⟩ := h
  intro i j hij
  rw [ha i, ha j, add_right_inj] at hij
  have hsub : (t i - t j) • v = 0 := by rw [sub_smul, hij, sub_self]
  rcases smul_eq_zero.mp hsub with hti | hv0
  · exact ht.injective (sub_eq_zero.mp hti)
  · exact absurd hv0 hv

lemma IsStrictCollinearChain.collinear_range {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {a : Fin n → E} (h : IsStrictCollinearChain a) : Collinear ℝ (range a) := by
  obtain ⟨p₀, v, t, _, _, ha⟩ := h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  exact ⟨p₀, v, fun x ⟨i, hi⟩ ↦ ⟨t i, by simpa [vadd_eq_add, add_comm] using hi.symm.trans (ha i)⟩⟩

/-- Linear configuration $L_n$: a set of `n > 0` collinear points in the plane. -/
def IsLinearConfig (n : ℕ) (X : Set EuclideanPlane) : Prop :=
  0 < n ∧ X.Finite ∧ X.ncard = n ∧ Collinear ℝ X

lemma isLinearConfig_iff {n : ℕ} {X : Set EuclideanPlane} :
    IsLinearConfig n X ↔ 0 < n ∧ X.Finite ∧ X.ncard = n ∧ Collinear ℝ X :=
  Iff.rfl

/-- Triangular configuration $T_n$: `n > 1` collinear points $a_1{-}\cdots{-}a_n$ together with one
non-collinear star point `s`. -/
def IsTriangularConfig (n : ℕ) (X : Set EuclideanPlane) : Prop :=
  1 < n ∧ ∃ (a : Fin n → EuclideanPlane) (s : EuclideanPlane),
    IsStrictCollinearChain a ∧ ¬ Collinear ℝ (insert s (range a)) ∧ X = insert s (range a)

lemma isTriangularConfig_iff {n : ℕ} {X : Set EuclideanPlane} :
    IsTriangularConfig n X ↔
      1 < n ∧ ∃ (a : Fin n → EuclideanPlane) (s : EuclideanPlane),
        IsStrictCollinearChain a ∧ ¬ Collinear ℝ (insert s (range a)) ∧ X = insert s (range a) :=
  Iff.rfl

/-- Diamond configuration $D_{p,q}$ with explicit center `c`: `p + q + 1` collinear axis points
$z_0{-}\cdots{-}z_{p+q}$ with $(p, q) \notin \{(0,0), (1,0), (0,1)\}$ and center `c = z p`, plus
two star points `s, s'` non-collinear with the axis such that $ss' \cap z_0 z_{p+q} = \{c\}$. -/
def IsDiamondConfigWithCenter (p q : ℕ) (X : Set EuclideanPlane) (c : EuclideanPlane) : Prop :=
  (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) ∧
    ∃ (z : Fin (p + q + 1) → EuclideanPlane) (s s' : EuclideanPlane),
      IsStrictCollinearChain z ∧
      c = z ⟨p, by omega⟩ ∧
      ¬ Collinear ℝ (insert s (range z)) ∧
      ¬ Collinear ℝ (insert s' (range z)) ∧
      segment ℝ s s' ∩ segment ℝ (z ⟨0, by omega⟩) (z ⟨p + q, by omega⟩) = {c} ∧
      X = insert s (insert s' (range z))

lemma isDiamondConfigWithCenter_iff {p q : ℕ} {X : Set EuclideanPlane} {c : EuclideanPlane} :
    IsDiamondConfigWithCenter p q X c ↔
      (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) ∧
        ∃ (z : Fin (p + q + 1) → EuclideanPlane) (s s' : EuclideanPlane),
          IsStrictCollinearChain z ∧
          c = z ⟨p, by omega⟩ ∧
          ¬ Collinear ℝ (insert s (range z)) ∧
          ¬ Collinear ℝ (insert s' (range z)) ∧
          segment ℝ s s' ∩ segment ℝ (z ⟨0, by omega⟩) (z ⟨p + q, by omega⟩) = {c} ∧
          X = insert s (insert s' (range z)) :=
  Iff.rfl

/-- Diamond configuration $D_{p,q}$ in the plane. -/
def IsDiamondConfig (p q : ℕ) (X : Set EuclideanPlane) : Prop :=
  ∃ c : EuclideanPlane, IsDiamondConfigWithCenter p q X c

lemma isDiamondConfig_iff {p q : ℕ} {X : Set EuclideanPlane} :
    IsDiamondConfig p q X ↔ ∃ c : EuclideanPlane, IsDiamondConfigWithCenter p q X c :=
  Iff.rfl

/-- Subdiamond configuration $I_{p,q} = D_{p,q} \setminus \{c\}$, where `c` is the center of
$D_{p,q}$. -/
def IsSubdiamondConfig (p q : ℕ) (X : Set EuclideanPlane) : Prop :=
  ∃ (D : Set EuclideanPlane) (c : EuclideanPlane),
    IsDiamondConfigWithCenter p q D c ∧ X = D \ {c}

lemma isSubdiamondConfig_iff {p q : ℕ} {X : Set EuclideanPlane} :
    IsSubdiamondConfig p q X ↔
      ∃ (D : Set EuclideanPlane) (c : EuclideanPlane),
        IsDiamondConfigWithCenter p q D c ∧ X = D \ {c} :=
  Iff.rfl

/-- Sporadic six-point planar configuration $S_6 = \{a, b, c, a', b', c'\}$ with collinear triples
$a{-}a'{-}c'$, $b{-}b'{-}a'$, $c{-}c'{-}b'$ and no other collinear subsets of size at least 3. -/
def IsSporadicConfig (X : Set EuclideanPlane) : Prop :=
  ∃ a b c a' b' c' : EuclideanPlane,
    [a, b, c, a', b', c'].Nodup ∧
    X = {a, b, c, a', b', c'} ∧
    Sbtw ℝ a a' c' ∧ Sbtw ℝ b b' a' ∧ Sbtw ℝ c c' b' ∧
    ∀ S ⊆ X, 3 ≤ S.encard → Collinear ℝ S →
      S = {a, a', c'} ∨ S = {b, b', a'} ∨ S = {c, c', b'}

lemma isSporadicConfig_iff {X : Set EuclideanPlane} :
    IsSporadicConfig X ↔
      ∃ a b c a' b' c' : EuclideanPlane,
        [a, b, c, a', b', c'].Nodup ∧
        X = {a, b, c, a', b', c'} ∧
        Sbtw ℝ a a' c' ∧ Sbtw ℝ b b' a' ∧ Sbtw ℝ c c' b' ∧
        ∀ S ⊆ X, 3 ≤ S.encard → Collinear ℝ S →
          S = {a, a', c'} ∨ S = {b, b', a'} ∨ S = {c, c', b'} :=
  Iff.rfl

/-- Five-point $V_5$ planar configuration `{a, b, c, d, e}` with $a{-}b{-}c$, $a{-}d{-}e$, and
`{a, b, c, d, e}` non-collinear. -/
def IsV5Config (X : Set EuclideanPlane) : Prop :=
  ∃ a b c d e : EuclideanPlane,
    X = {a, b, c, d, e} ∧ Sbtw ℝ a b c ∧ Sbtw ℝ a d e ∧
      ¬ Collinear ℝ ({a, b, c, d, e} : Set EuclideanPlane)

lemma isV5Config_iff {X : Set EuclideanPlane} :
    IsV5Config X ↔
      ∃ a b c d e : EuclideanPlane,
        X = {a, b, c, d, e} ∧ Sbtw ℝ a b c ∧ Sbtw ℝ a d e ∧
          ¬ Collinear ℝ ({a, b, c, d, e} : Set EuclideanPlane) :=
  Iff.rfl

/-- A planar configuration `X` is in B position if it contains five points `a, b, c, d, e`
such that $a{-}b{-}c$, $e \in H^+(ac, d)$, and `d, e, b` are not collinear. -/
def IsBPosition (X : Set EuclideanPlane) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, ∃ e ∈ X,
    d ≠ e ∧ Sbtw ℝ a b c ∧ e ∈ openHalfPlane a c d ∧
      ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane)

lemma isBPosition_iff {X : Set EuclideanPlane} :
    IsBPosition X ↔
      ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, ∃ e ∈ X,
        d ≠ e ∧ Sbtw ℝ a b c ∧ e ∈ openHalfPlane a c d ∧
          ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane) :=
  Iff.rfl

/-- Five-point planar configuration $R$: triangle $\triangle acd$ with $a{-}b{-}c$ on edge `ac` and
`e` strictly inside $\triangle acd$ with `d, e, b` non-collinear. -/
def IsRConfig (X : Set EuclideanPlane) : Prop :=
  ∃ a b c d e : EuclideanPlane,
    X = {a, b, c, d, e} ∧ Sbtw ℝ a b c ∧ ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane) ∧
      e ∈ interior (convexHull ℝ ({a, c, d} : Set EuclideanPlane)) ∧
      ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane)

lemma isRConfig_iff {X : Set EuclideanPlane} :
    IsRConfig X ↔
      ∃ a b c d e : EuclideanPlane,
        X = {a, b, c, d, e} ∧ Sbtw ℝ a b c ∧ ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane) ∧
          e ∈ interior (convexHull ℝ ({a, c, d} : Set EuclideanPlane)) ∧
          ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane) :=
  Iff.rfl

/-- Five-point planar configuration $R'$: four points `{a, c, d, e}` in convex position with
`d, e` on the same open side of `ac` and $a{-}b{-}c$ on edge `ac` with `d, e, b` non-collinear. -/
def IsRPrimeConfig (X : Set EuclideanPlane) : Prop :=
  ∃ a b c d e : EuclideanPlane,
    X = {a, b, c, d, e} ∧ d ≠ e ∧ Sbtw ℝ a b c ∧ e ∈ openHalfPlane a c d ∧
      InConvexPosition ({a, c, d, e} : Set EuclideanPlane) ∧
      ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane)

lemma isRPrimeConfig_iff {X : Set EuclideanPlane} :
    IsRPrimeConfig X ↔
      ∃ a b c d e : EuclideanPlane,
        X = {a, b, c, d, e} ∧ d ≠ e ∧ Sbtw ℝ a b c ∧ e ∈ openHalfPlane a c d ∧
          InConvexPosition ({a, c, d, e} : Set EuclideanPlane) ∧
          ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane) :=
  Iff.rfl

/-- Infinite linear configuration $L_\infty = \{(n, 0) \in \mathbb{R}^2 \mid n \in \mathbb{N}\}$. -/
def infLinearConfig : Set EuclideanPlane :=
  range fun n : ℕ ↦ planePt (n : ℝ) 0

lemma infLinearConfig_def :
    infLinearConfig = range fun n : ℕ ↦ planePt (n : ℝ) 0 := by
  rw [infLinearConfig]

@[simp]
lemma mem_infLinearConfig_iff {p : EuclideanPlane} :
    p ∈ infLinearConfig ↔ ∃ n : ℕ, p = planePt (n : ℝ) 0 :=
  mem_range.trans ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

end Section4

/-! ### Section 5: Cross-operator and polytope-generated ch-lattices -/

section Section5

@[expose] section CrossSetupStruct

/-- Geometric setup for the cross-operator $X * c$ in $\mathbb{R}^{d+1}$: $\pi$ is an affine
hyperplane of dimension `d`, $X \subseteq \pi$, and `a, b` lie on strictly opposite sides of $\pi$
with $ab \cap \pi = \{c\}$. -/
structure IsCrossSetup (d : ℕ) (π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1)))
    (X : Set (EuclideanSpaceDim (d + 1))) (a b c : EuclideanSpaceDim (d + 1)) : Prop where
  /-- The hyperplane $\pi$ is nonempty. -/
  nonempty_plane : (π : Set (EuclideanSpaceDim (d + 1))).Nonempty
  /-- The hyperplane $\pi$ has dimension `d`. -/
  finrank_plane : Module.finrank ℝ π.direction = d
  /-- The base configuration lies inside $\pi$. -/
  subset_plane : X ⊆ (π : Set (EuclideanSpaceDim (d + 1)))
  /-- The apex points `a, b` lie on strictly opposite sides of $\pi$. -/
  opp_side : π.SOppSide a b
  /-- Segment `ab` meets $\pi$ at `{c}`. -/
  inter_eq : segment ℝ a b ∩ (π : Set (EuclideanSpaceDim (d + 1))) = {c}

end CrossSetupStruct

/-- Cross-operator configuration $X * c = X \cup \{a, b\}$. -/
def crossConfig {E : Type*} (X : Set E) (a b : E) : Set E :=
  X ∪ {a, b}

lemma crossConfig_def {E : Type*} (X : Set E) (a b : E) :
    crossConfig X a b = X ∪ {a, b} := by
  rw [crossConfig]

@[simp]
lemma mem_crossConfig_iff {E : Type*} {X : Set E} {a b x : E} :
    x ∈ crossConfig X a b ↔ x ∈ X ∨ x = a ∨ x = b := by
  simp only [crossConfig, mem_union]
  tauto

/-- Spatial configuration $L_p + L_q \subseteq \mathbb{R}^3$: union of a collinear configuration of
size `p > 0` on line $\ell_1$ and a collinear configuration of size `q > 0` on a disjoint,
non-parallel (skew) line $\ell_2$. -/
def IsSkewLinesSum (p q : ℕ) (X : Set (EuclideanSpaceDim 3)) : Prop :=
  0 < p ∧ 0 < q ∧
    ∃ (ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpaceDim 3)) (A B : Set (EuclideanSpaceDim 3)),
      Module.finrank ℝ ℓ₁.direction = 1 ∧
      Module.finrank ℝ ℓ₂.direction = 1 ∧
      ((ℓ₁ : Set (EuclideanSpaceDim 3)) ∩ (ℓ₂ : Set (EuclideanSpaceDim 3))) = ∅ ∧
      ℓ₁.direction ≠ ℓ₂.direction ∧
      A ⊆ (ℓ₁ : Set (EuclideanSpaceDim 3)) ∧ A.Finite ∧ A.ncard = p ∧
      B ⊆ (ℓ₂ : Set (EuclideanSpaceDim 3)) ∧ B.Finite ∧ B.ncard = q ∧
      X = A ∪ B

lemma isSkewLinesSum_iff {p q : ℕ} {X : Set (EuclideanSpaceDim 3)} :
    IsSkewLinesSum p q X ↔
      0 < p ∧ 0 < q ∧
        ∃ (ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpaceDim 3)) (A B : Set (EuclideanSpaceDim 3)),
          Module.finrank ℝ ℓ₁.direction = 1 ∧
          Module.finrank ℝ ℓ₂.direction = 1 ∧
          ((ℓ₁ : Set (EuclideanSpaceDim 3)) ∩ (ℓ₂ : Set (EuclideanSpaceDim 3))) = ∅ ∧
          ℓ₁.direction ≠ ℓ₂.direction ∧
          A ⊆ (ℓ₁ : Set (EuclideanSpaceDim 3)) ∧ A.Finite ∧ A.ncard = p ∧
          B ⊆ (ℓ₂ : Set (EuclideanSpaceDim 3)) ∧ B.Finite ∧ B.ncard = q ∧
          X = A ∪ B :=
  Iff.rfl

/-- Spatial configuration $T_p + L_q \subseteq \mathbb{R}^3$: union of a triangular configuration
$T_p$ (`p > 1`) in a plane $\pi \subseteq \mathbb{R}^3$ and a collinear configuration $L_q$
(`q > 0`) on a line $\ell$ lying strictly in one open half-space of $\pi$ and not parallel to the
axis of $T_p$. -/
def IsTriangularLineSum (p q : ℕ) (X : Set (EuclideanSpaceDim 3)) : Prop :=
  1 < p ∧ 0 < q ∧
    ∃ (π ℓ : AffineSubspace ℝ (EuclideanSpaceDim 3))
      (a : Fin p → EuclideanSpaceDim 3) (s r₀ : EuclideanSpaceDim 3)
      (B : Set (EuclideanSpaceDim 3)),
      Module.finrank ℝ π.direction = 2 ∧
      Module.finrank ℝ ℓ.direction = 1 ∧
      IsStrictCollinearChain a ∧
      ¬ Collinear ℝ (insert s (range a)) ∧
      insert s (range a) ⊆ (π : Set (EuclideanSpaceDim 3)) ∧
      (∀ z ∈ (ℓ : Set (EuclideanSpaceDim 3)), π.SSameSide r₀ z) ∧
      ℓ.direction ≠ vectorSpan ℝ (range a) ∧
      B ⊆ (ℓ : Set (EuclideanSpaceDim 3)) ∧ B.Finite ∧ B.ncard = q ∧
      X = insert s (range a) ∪ B

lemma isTriangularLineSum_iff {p q : ℕ} {X : Set (EuclideanSpaceDim 3)} :
    IsTriangularLineSum p q X ↔
      1 < p ∧ 0 < q ∧
        ∃ (π ℓ : AffineSubspace ℝ (EuclideanSpaceDim 3))
          (a : Fin p → EuclideanSpaceDim 3) (s r₀ : EuclideanSpaceDim 3)
          (B : Set (EuclideanSpaceDim 3)),
          Module.finrank ℝ π.direction = 2 ∧
          Module.finrank ℝ ℓ.direction = 1 ∧
          IsStrictCollinearChain a ∧
          ¬ Collinear ℝ (insert s (range a)) ∧
          insert s (range a) ⊆ (π : Set (EuclideanSpaceDim 3)) ∧
          (∀ z ∈ (ℓ : Set (EuclideanSpaceDim 3)), π.SSameSide r₀ z) ∧
          ℓ.direction ≠ vectorSpan ℝ (range a) ∧
          B ⊆ (ℓ : Set (EuclideanSpaceDim 3)) ∧ B.Finite ∧ B.ncard = q ∧
          X = insert s (range a) ∪ B :=
  Iff.rfl

/-- A convex set `P` in `E` is a bounded convex polytope of affine dimension at most `k` if it is
the convex hull of a finite set `S` whose vector span has dimension at most `k`. -/
def IsBoundedPolytopeAtMost {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ)
    (P : ConvexLattice E) : Prop :=
  ∃ S : Finset E, (P : Set E) = convexHull ℝ (S : Set E) ∧
    Module.finrank ℝ (vectorSpan ℝ (S : Set E)) ≤ k

lemma isBoundedPolytopeAtMost_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {P : ConvexLattice E} :
    IsBoundedPolytopeAtMost k P ↔
      ∃ S : Finset E, (P : Set E) = convexHull ℝ (S : Set E) ∧
        Module.finrank ℝ (vectorSpan ℝ (S : Set E)) ≤ k :=
  Iff.rfl

/-- Polytope-generated convex hull lattice $\mathscr{K}_k(S)$: the least `⊥`-sublattice of
`ConvexLattice E` containing a family `S` of convex sets (specifically bounded polytopes of
dimension at most `k`). -/
def chLatticePolytopes {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set (ConvexLattice E)) : Sublattice (ConvexLattice E) :=
  sInf {L : Sublattice (ConvexLattice E) | ⊥ ∈ L ∧ S ⊆ L}

lemma chLatticePolytopes_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set (ConvexLattice E)) :
    chLatticePolytopes S = sInf {L : Sublattice (ConvexLattice E) | ⊥ ∈ L ∧ S ⊆ L} := by
  rw [chLatticePolytopes]

@[simp]
lemma chLatticePolytopes_singletons {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) :
    chLatticePolytopes (singletonConvex '' X) = chLattice X := by
  simp only [chLatticePolytopes, chLattice]
  congr 1
  ext L
  simp [subset_def]

end Section5

end Papers.arxiv_2407_17210
