module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Fraiman, Leonardo Moreno, Thomas
   Ransford, "A Cramér–Wold theorem for mixtures", arXiv:2410.22038 (arXiv:2410.22038v2),
   https://arxiv.org/abs/2410.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Operations

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Abstract Cramér–Wold Theorem for Mixtures and Identifiability

Given a family `calP` of Borel probability measures on `EuclideanSpace ℝ (Fin d)` and a family
`calH` of vector subspaces, a Cramér–Wold system for `calP` is a family `calH` such that equality of
orthogonal subspace projections `projMeasure P H = projMeasure Q H` for all `H ∈ calH` forces
`P = Q` on `calP`. This module formalizes under standard Lean axioms the general framework of
subspace projections, Cramér–Wold systems, linear independence and identifiability of families of
measures, finite convex mixtures, and the abstract Cramér–Wold theorem lifting projection uniqueness
from `calP` to `m`-fold mixtures of `calP`.

## Main declarations

* `Papers.«arxiv-2410.22038».projMeasure`: pushforward of a Borel measure on
  `EuclideanSpace ℝ (Fin d)` onto a subspace `H` via `H.orthogonalProjectionOnto`.
* `Papers.«arxiv-2410.22038».lineSubspace`, `Papers.«arxiv-2410.22038».lineIsometryEquiv`,
  `Papers.«arxiv-2410.22038».lineCoordEquiv`,
  `Papers.«arxiv-2410.22038».projMeasure_lineSubspace_eq_iff_map_inner_eq`: one-dimensional spanned
  subspaces `ℝ ∙ x` and coordinate bridges between `projMeasure P (lineSubspace x)` and the
  one-dimensional inner-product pushforward `P.map (fun y ↦ ⟪y, x⟫)`.
* `Papers.«arxiv-2410.22038».IsCramerWoldSystem`,
  `Papers.«arxiv-2410.22038».isCramerWoldSystem_allLines`: Cramér–Wold systems of subspaces and the
  classical Cramér–Wold theorem for the family of all lines in `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2410.22038».IsMeasureLinearDependent`,
  `Papers.«arxiv-2410.22038».IsMeasureLinearIndependent`,
  `Papers.«arxiv-2410.22038».isMeasureLinearIndependent_iff_linearIndependent_toSignedMeasure`:
  linear dependence and linear independence of families of measures on a measurable space and their
  equivalence with `LinearIndependent ℝ` in `SignedMeasure α` for finite measures.
* `Papers.«arxiv-2410.22038».IsMixtureOfCard`, `Papers.«arxiv-2410.22038».IsMixture`,
  `Papers.«arxiv-2410.22038».IsIdentifiable`,
  `Papers.«arxiv-2410.22038».isIdentifiable_iff_isMeasureLinearIndependent`: finite convex mixtures
  of measures, identifiability of mixture families, and the equivalence between identifiability and
  linear independence for families of probability measures.
* `Papers.«arxiv-2410.22038».IsIndexedPartition`,
  `Papers.«arxiv-2410.22038».cramerWold_mixture`: indexed set partitions (allowing empty cells) and
  the abstract Cramér–Wold theorem for `m`-component mixtures.

## Source correspondence

Corresponds to `arXiv_R1.tex`:
* Section 2.1 (lines 138–160): `projMeasure`, `projMeasure_apply`, `lineSubspace`,
  `IsCramerWoldSystem`, `isCramerWoldSystem_allLines`.
* Section 2.2 (lines 195–260), Theorem 2.1 (`\label{T:mixture}`): `IsMeasureLinearDependent`,
  `IsMeasureLinearIndependent`, `IsMixtureOfCard`, `IsMixture`, `IsIndexedPartition`,
  `cramerWold_mixture`.
* Section 3.1 (lines 274–282): `IsIdentifiable`, `isIdentifiable_iff_isMeasureLinearIndependent`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function RealInnerProductSpace

namespace Papers.arxiv_2410_22038

/-! ### Subspace projections, lines, and Cramér–Wold systems -/

/-- Orthogonal projection pushforward $P_H = (\pi_H)_* P$ of a Borel measure `P` on
`EuclideanSpace ℝ (Fin d)` onto a vector subspace `H`. -/
noncomputable def projMeasure {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Measure H :=
  P.map H.orthogonalProjectionOnto

/-- Unfolding of `projMeasure` as the pushforward along `H.orthogonalProjectionOnto`. -/
theorem projMeasure_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    projMeasure P H = P.map H.orthogonalProjectionOnto := by
  rfl

/-- Evaluation of `projMeasure P H` on a measurable subset `B` of `H` as the preimage measure
`P (H.orthogonalProjectionOnto ⁻¹' B)`. -/
@[simp, grind =]
theorem projMeasure_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {B : Set H} (hB : MeasurableSet B) :
    projMeasure P H B = P (H.orthogonalProjectionOnto ⁻¹' B) :=
  Measure.map_apply H.orthogonalProjectionOnto.continuous.measurable hB

/-- Real-valued measure evaluation of `projMeasure P H` on a measurable subset `B` of `H`. -/
@[simp, grind =]
theorem projMeasure_real_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {B : Set H} (hB : MeasurableSet B) :
    (projMeasure P H).real B = P.real (H.orthogonalProjectionOnto ⁻¹' B) := by
  rw [Measure.real_def, Measure.real_def, projMeasure_apply P H hB]

/-- Orthogonal projection of a finite Borel measure onto a subspace is finite. -/
instance isFiniteMeasure_projMeasure {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsFiniteMeasure (projMeasure P H) := by
  rw [projMeasure_def]
  infer_instance

/-- Orthogonal projection of a Borel probability measure onto a subspace is a probability
measure. -/
instance isProbabilityMeasure_projMeasure {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsProbabilityMeasure (projMeasure P H) := by
  rw [projMeasure_def]
  infer_instance

/-- The subspace projection of the zero measure is zero. -/
@[simp, grind =]
theorem projMeasure_zero {d : ℕ} (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    projMeasure (0 : Measure (EuclideanSpace ℝ (Fin d))) H = 0 :=
  Measure.map_zero _

/-- Subspace projection is additive in the measure. -/
@[simp, grind =]
theorem projMeasure_add {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    projMeasure (P + Q) H = projMeasure P H + projMeasure Q H :=
  Measure.map_add P Q H.orthogonalProjectionOnto.continuous.measurable

/-- Subspace projection commutes with scalar multiplication of measures by `ℝ≥0∞`. -/
@[simp, grind =]
theorem projMeasure_smul {d : ℕ} (c : ℝ≥0∞) (P : Measure (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    projMeasure (c • P) H = c • projMeasure P H := by
  ext B hB
  simp [projMeasure_apply _ H hB]

/-- Subspace projection commutes with finite sums of measures. -/
@[simp, grind =]
theorem projMeasure_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Measure (EuclideanSpace ℝ (Fin d)))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    projMeasure (∑ i ∈ s, P i) H = ∑ i ∈ s, projMeasure (P i) H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, projMeasure_add, ih, Finset.sum_insert ha]

/-- Pushing `projMeasure P ⊤` back into the ambient space via `Subtype.val` recovers `P`. -/
@[simp]
theorem map_subtypeL_projMeasure_top {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    (projMeasure P ⊤).map (Subtype.val : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) → _) = P := by
  rw [projMeasure_def, Measure.map_map measurable_subtype_coe
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).orthogonalProjectionOnto.continuous.measurable]
  have hcomp : ((Subtype.val : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) → _) ∘
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).orthogonalProjectionOnto) = id := by
    funext x
    exact DFunLike.congr_fun (Submodule.starProjection_top (E := EuclideanSpace ℝ (Fin d))) x
  rw [hcomp, Measure.map_id]

/-- Projection onto the full ambient submodule `⊤` is given by `orthogonalProjectionOnto` onto
`⊤`. -/
theorem projMeasure_top {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    projMeasure P ⊤ =
      P.map (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))).orthogonalProjectionOnto := by
  rfl

/-- Two measures have the same projection onto `⊤` if and only if they are equal. -/
@[simp, grind =]
theorem projMeasure_top_eq_iff {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    projMeasure P ⊤ = projMeasure Q ⊤ ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← map_subtypeL_projMeasure_top P, ← map_subtypeL_projMeasure_top Q, h]

/-- Projection of any probability measure onto the zero subspace `⊥` is `Measure.dirac 0`. -/
@[simp]
theorem projMeasure_bot_eq_dirac {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] :
    projMeasure P ⊥ = Measure.dirac 0 := by
  rw [projMeasure_def, Submodule.orthogonalProjectionOnto_bot]
  change P.map (fun _ ↦ (0 : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))))) = Measure.dirac 0
  simp

/-- Any two Borel probability measures have the same projection onto the trivial subspace `⊥`. -/
theorem projMeasure_bot {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    projMeasure P ⊥ = projMeasure Q ⊥ := by
  rw [projMeasure_bot_eq_dirac P, projMeasure_bot_eq_dirac Q]

/-- The subspace spanned by a vector `x` in `EuclideanSpace ℝ (Fin d)` (a line through the origin
when `x ≠ 0`, and `⊥` when `x = 0`). -/
noncomputable def lineSubspace {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ℝ ∙ x

/-- Unfolding of `lineSubspace x` as `ℝ ∙ x`. -/
theorem lineSubspace_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lineSubspace x = (ℝ ∙ x) := by
  rfl

/-- Membership in `lineSubspace x` is scalar-multiple membership `∃ t : ℝ, t • x = y`. -/
@[simp, grind =]
theorem mem_lineSubspace_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ lineSubspace x ↔ ∃ t : ℝ, t • x = y :=
  Submodule.mem_span_singleton

/-- The subspace spanned by `0` is `⊥`. -/
@[simp, grind =]
theorem lineSubspace_zero (d : ℕ) :
    lineSubspace (0 : EuclideanSpace ℝ (Fin d)) = ⊥ :=
  Submodule.span_zero_singleton ℝ

/-- Scaling a spanning vector by a nonzero real scalar leaves `lineSubspace` unchanged. -/
theorem lineSubspace_smul_of_ne_zero {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    lineSubspace (c • x) = lineSubspace x :=
  Submodule.span_singleton_smul_eq hc.isUnit x

/-- Negating a spanning vector leaves `lineSubspace` unchanged. -/
@[simp, grind =]
theorem lineSubspace_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lineSubspace (-x) = lineSubspace x := by
  simpa using lineSubspace_smul_of_ne_zero (c := (-1 : ℝ)) (by norm_num) x

/-- Linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] lineSubspace u` sending `t : ℝ` to `t • u` for a unit
vector `u` (`‖u‖ = 1`). -/
noncomputable def lineIsometryEquiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    ℝ ≃ₗᵢ[ℝ] lineSubspace u :=
  { ({ toFun := fun t ↦ ⟨t • u, mem_lineSubspace_iff.mpr ⟨t, rfl⟩⟩
       invFun := fun z ↦ ⟪(z : EuclideanSpace ℝ (Fin d)), u⟫
       left_inv := fun t ↦ by
         simp [real_inner_smul_left, hu]
       right_inv := fun z ↦ by
         rcases mem_lineSubspace_iff.mp z.2 with ⟨t, ht⟩
         exact Subtype.ext (by simp [← ht, real_inner_smul_left, hu])
       map_add' := fun s t ↦ Subtype.ext (add_smul s t u)
       map_smul' := fun c t ↦ Subtype.ext (mul_smul c t u) } : ℝ ≃ₗ[ℝ] lineSubspace u) with
    norm_map' := fun t ↦ by
      change ‖t • u‖ = ‖t‖
      rw [norm_smul, hu, mul_one] }

/-- Ambient vector value of `lineIsometryEquiv u hu t`. -/
@[simp, grind =]
theorem coe_lineIsometryEquiv_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    (t : ℝ) :
    ((lineIsometryEquiv u hu t : lineSubspace u) : EuclideanSpace ℝ (Fin d)) = t • u := by
  rfl

/-- Inverse coordinate evaluation of `lineIsometryEquiv u hu`. -/
@[simp, grind =]
theorem lineIsometryEquiv_symm_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    (z : lineSubspace u) :
    (lineIsometryEquiv u hu).symm z = ⟪(z : EuclideanSpace ℝ (Fin d)), u⟫ := by
  rfl

/-- For a unit vector `u` (`‖u‖ = 1`), `projMeasure P (lineSubspace u)` is the pushforward of the
one-dimensional inner-product marginal `P.map (fun y ↦ ⟪y, u⟫)` along `lineIsometryEquiv u hu`. -/
theorem projMeasure_lineSubspace_unit {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    projMeasure P (lineSubspace u) =
      (P.map (fun y ↦ ⟪y, u⟫)).map (lineIsometryEquiv u hu) := by
  have hinner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫) :=
    (continuous_id.inner continuous_const).measurable
  rw [projMeasure_def,
    Measure.map_map (lineIsometryEquiv u hu).continuous.measurable hinner]
  congr 1
  funext y
  apply Subtype.ext
  have hproj := Submodule.starProjection_unit_singleton (𝕜 := ℝ) hu y
  rw [real_inner_comm] at hproj
  exact (Submodule.coe_orthogonalProjectionOnto_apply (lineSubspace u) y).trans hproj

/-- Continuous linear coordinate equivalence `ℝ ≃L[ℝ] lineSubspace x` sending `t` to
`(t / ‖x‖ ^ 2) • x` and having inverse `z ↦ ⟪z, x⟫` for any nonzero `x ≠ 0`. -/
noncomputable def lineCoordEquiv {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) :
    ℝ ≃L[ℝ] lineSubspace x :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t ↦ ⟨(t / ‖x‖ ^ 2) • x, mem_lineSubspace_iff.mpr ⟨t / ‖x‖ ^ 2, rfl⟩⟩
      map_add' := fun s t ↦ Subtype.ext (by
        change ((s + t) / ‖x‖ ^ 2) • x = (s / ‖x‖ ^ 2) • x + (t / ‖x‖ ^ 2) • x
        rw [add_div, add_smul])
      map_smul' := fun c t ↦ Subtype.ext (by
        change ((c * t) / ‖x‖ ^ 2) • x = c • ((t / ‖x‖ ^ 2) • x)
        rw [mul_div_assoc, mul_smul])
      invFun := fun z ↦ ⟪(z : EuclideanSpace ℝ (Fin d)), x⟫
      left_inv := fun t ↦ by
        have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
        simp [real_inner_smul_left, div_mul_cancel₀ _ hnorm]
      right_inv := fun z ↦ by
        have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
        rcases mem_lineSubspace_iff.mp z.2 with ⟨t, ht⟩
        exact Subtype.ext (by
          simp [← ht, real_inner_smul_left, mul_div_cancel_right₀ _ hnorm]) }

/-- Ambient vector value of `lineCoordEquiv x hx t`. -/
@[simp, grind =]
theorem coe_lineCoordEquiv_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) (t : ℝ) :
    ((lineCoordEquiv x hx t : lineSubspace x) : EuclideanSpace ℝ (Fin d)) =
      (t / ‖x‖ ^ 2) • x := by
  rfl

/-- Inverse coordinate evaluation of `lineCoordEquiv x hx`. -/
@[simp, grind =]
theorem lineCoordEquiv_symm_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0)
    (z : lineSubspace x) :
    (lineCoordEquiv x hx).symm z = ⟪(z : EuclideanSpace ℝ (Fin d)), x⟫ := by
  rfl

/-- For any nonzero vector `x ≠ 0`, `projMeasure P (lineSubspace x)` is the pushforward of
`P.map (fun y ↦ ⟪y, x⟫)` along `lineCoordEquiv x hx`. -/
theorem projMeasure_lineSubspace_of_ne_zero {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    projMeasure P (lineSubspace x) =
      (P.map (fun y ↦ ⟪y, x⟫)).map (lineCoordEquiv x hx) := by
  have hinner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, x⟫) :=
    (continuous_id.inner continuous_const).measurable
  rw [projMeasure_def,
    Measure.map_map (lineCoordEquiv x hx).continuous.measurable hinner]
  congr 1
  funext y
  apply Subtype.ext
  have hproj := Submodule.starProjection_singleton ℝ (v := x) y
  rw [real_inner_comm] at hproj
  exact (Submodule.coe_orthogonalProjectionOnto_apply (lineSubspace x) y).trans hproj

/-- For a nonzero direction `x ≠ 0` and arbitrary Borel measures `P, Q`, equality of orthogonal
projections onto `lineSubspace x` is equivalent to equality of inner-product marginals along `x`. -/
theorem projMeasure_lineSubspace_eq_iff_map_inner_eq_of_ne_zero {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x) ↔
      P.map (fun y ↦ ⟪y, x⟫) = Q.map (fun y ↦ ⟪y, x⟫) := by
  let e : ℝ ≃ᵐ lineSubspace x := (lineCoordEquiv x hx).toHomeomorph.toMeasurableEquiv
  have hP : projMeasure P (lineSubspace x) = (P.map (fun y ↦ ⟪y, x⟫)).map e :=
    projMeasure_lineSubspace_of_ne_zero P hx
  have hQ : projMeasure Q (lineSubspace x) = (Q.map (fun y ↦ ⟪y, x⟫)).map e :=
    projMeasure_lineSubspace_of_ne_zero Q hx
  rw [hP, hQ]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsymm := congrArg (fun μ : Measure (lineSubspace x) ↦ μ.map e.symm) h
  simpa [Measure.map_map e.symm.measurable e.measurable] using hsymm

/-- For Borel probability measures `P, Q` and any vector `x` (including `x = 0`), equality of
orthogonal projections onto `lineSubspace x` is equivalent to equality of inner-product marginals
`P.map (fun y ↦ ⟪y, x⟫) = Q.map (fun y ↦ ⟪y, x⟫)`. -/
theorem projMeasure_lineSubspace_eq_iff_map_inner_eq {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : EuclideanSpace ℝ (Fin d)) :
    projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x) ↔
      P.map (fun y ↦ ⟪y, x⟫) = Q.map (fun y ↦ ⟪y, x⟫) := by
  by_cases hx : x = 0
  · subst hx
    have hbot : projMeasure P (lineSubspace 0) = projMeasure Q (lineSubspace 0) := by
      rw [lineSubspace_zero, projMeasure_bot P Q]
    have hmap : P.map (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, (0 : EuclideanSpace ℝ (Fin d))⟫) =
        Q.map (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, (0 : EuclideanSpace ℝ (Fin d))⟫) := by
      simp
    exact ⟨fun _ ↦ hmap, fun _ ↦ hbot⟩
  · exact projMeasure_lineSubspace_eq_iff_map_inner_eq_of_ne_zero P Q hx

/-- A family `calH` of vector subspaces of `EuclideanSpace ℝ (Fin d)` is a **Cramér–Wold system**
for a family `calP` of Borel measures if every pair `P, Q ∈ calP` having identical projections
`projMeasure P H = projMeasure Q H` for all `H ∈ calH` satisfies `P = Q`. -/
def IsCramerWoldSystem {d : ℕ} (calP : Set (Measure (EuclideanSpace ℝ (Fin d))))
    (calH : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ ⦃P Q : Measure (EuclideanSpace ℝ (Fin d))⦄,
    P ∈ calP → Q ∈ calP → (∀ H ∈ calH, projMeasure P H = projMeasure Q H) → P = Q

/-- Explicit unfolding of `IsCramerWoldSystem`. -/
theorem isCramerWoldSystem_def {d : ℕ} (calP : Set (Measure (EuclideanSpace ℝ (Fin d))))
    (calH : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d)))) :
    IsCramerWoldSystem calP calH =
      ∀ ⦃P Q : Measure (EuclideanSpace ℝ (Fin d))⦄,
        P ∈ calP → Q ∈ calP → (∀ H ∈ calH, projMeasure P H = projMeasure Q H) → P = Q := by
  rfl

/-- Logical characterization of `IsCramerWoldSystem`. -/
@[simp, grind =]
theorem isCramerWoldSystem_iff {d : ℕ} {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {calH : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d)))} :
    IsCramerWoldSystem calP calH ↔
      ∀ ⦃P Q : Measure (EuclideanSpace ℝ (Fin d))⦄,
        P ∈ calP → Q ∈ calP → (∀ H ∈ calH, projMeasure P H = projMeasure Q H) → P = Q := by
  rfl

/-- `IsCramerWoldSystem` is antitone in the measure family `calP` and monotone in the subspace
family `calH`. -/
theorem IsCramerWoldSystem.mono {d : ℕ}
    {calP₁ calP₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {calH₁ calH₂ : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : IsCramerWoldSystem calP₁ calH₁) (hP : calP₂ ⊆ calP₁) (hH : calH₁ ⊆ calH₂) :
    IsCramerWoldSystem calP₂ calH₂ :=
  fun _ _ hp hq hproj ↦ h (hP hp) (hP hq) fun H hmem ↦ hproj H (hH hmem)

/-- Whenever `calP` contains at least two distinct measures, the empty subspace collection `∅` is
not a Cramér–Wold system for `calP`. -/
theorem not_isCramerWoldSystem_empty {d : ℕ}
    {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ calP) (hQ : Q ∈ calP) (hne : P ≠ Q) :
    ¬ IsCramerWoldSystem calP ∅ :=
  fun hcw ↦ hne (hcw hP hQ fun _ hH ↦ False.elim hH)

/-- **Classical Cramér–Wold theorem**: the family of all one-dimensional spanned subspaces
`Set.range lineSubspace` is a Cramér–Wold system for the family of all Borel probability measures on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isCramerWoldSystem_allLines (d : ℕ) :
    IsCramerWoldSystem {P : Measure (EuclideanSpace ℝ (Fin d)) | IsProbabilityMeasure P}
      (Set.range lineSubspace) := by
  intro P Q hP hQ hproj
  have : IsProbabilityMeasure P := hP
  have : IsProbabilityMeasure Q := hQ
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  have hmap : P.map (fun y ↦ ⟪y, x⟫) = Q.map (fun y ↦ ⟪y, x⟫) := by
    rw [← projMeasure_lineSubspace_eq_iff_map_inner_eq P Q x]
    exact hproj (lineSubspace x) ⟨x, rfl⟩
  have hint : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      ∫ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) ∂(μ.map (fun y ↦ ⟪y, x⟫)) =
        MeasureTheory.charFun μ x := by
    intro μ
    have hinner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, x⟫) :=
      (continuous_id.inner continuous_const).measurable
    rw [MeasureTheory.charFun_apply]
    exact integral_map hinner.aemeasurable (by fun_prop)
  rw [← hint P, ← hint Q, hmap]

/-! ### Linear dependence, linear independence, and signed-measure bridge -/

/-- A family `calP` of measures on a measurable space `α` is **linearly dependent** if there exist
`n ≥ 1` distinct measures `P : Fin n → Measure α` in `calP` and nonzero real scalars
`lam : Fin n → ℝ` such that `∑ j, lam j * (P j).real B = 0` for every measurable set `B`. -/
def IsMeasureLinearDependent {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) : Prop :=
  ∃ n ≥ 1, ∃ (P : Fin n → Measure α) (lam : Fin n → ℝ),
    Function.Injective P ∧ (∀ j, P j ∈ calP) ∧ (∀ j, lam j ≠ 0) ∧
      ∀ B : Set α, MeasurableSet B → ∑ j, lam j * (P j).real B = 0

/-- Explicit unfolding of `IsMeasureLinearDependent`. -/
theorem isMeasureLinearDependent_def {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) :
    IsMeasureLinearDependent calP =
      (∃ n ≥ 1, ∃ (P : Fin n → Measure α) (lam : Fin n → ℝ),
        Function.Injective P ∧ (∀ j, P j ∈ calP) ∧ (∀ j, lam j ≠ 0) ∧
          ∀ B : Set α, MeasurableSet B → ∑ j, lam j * (P j).real B = 0) := by
  rfl

/-- Logical characterization of `IsMeasureLinearDependent`. -/
@[grind =]
theorem isMeasureLinearDependent_iff {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)} :
    IsMeasureLinearDependent calP ↔
      ∃ n ≥ 1, ∃ (P : Fin n → Measure α) (lam : Fin n → ℝ),
        Function.Injective P ∧ (∀ j, P j ∈ calP) ∧ (∀ j, lam j ≠ 0) ∧
          ∀ B : Set α, MeasurableSet B → ∑ j, lam j * (P j).real B = 0 := by
  rfl

/-- Linear dependence of measure families is monotone under set inclusion. -/
theorem IsMeasureLinearDependent.mono {α : Type*} [MeasurableSpace α]
    {calP₁ calP₂ : Set (Measure α)} (hsub : calP₁ ⊆ calP₂) (h : IsMeasureLinearDependent calP₁) :
    IsMeasureLinearDependent calP₂ := by
  rcases h with ⟨n, hn, P, lam, hinj, hP, hlam, hsum⟩
  exact ⟨n, hn, P, lam, hinj, fun j ↦ hsub (hP j), hlam, hsum⟩

/-- A family `calP` of measures on a measurable space `α` is **linearly independent** if it is not
linearly dependent. -/
def IsMeasureLinearIndependent {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) : Prop :=
  ¬ IsMeasureLinearDependent calP

/-- Explicit unfolding of `IsMeasureLinearIndependent`. -/
theorem isMeasureLinearIndependent_def {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) :
    IsMeasureLinearIndependent calP = ¬ IsMeasureLinearDependent calP := by
  rfl

/-- Logical characterization of `IsMeasureLinearIndependent`. -/
@[grind =]
theorem isMeasureLinearIndependent_iff {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)} :
    IsMeasureLinearIndependent calP ↔ ¬ IsMeasureLinearDependent calP := by
  rfl

/-- Linear independence of measure families is hereditary under subsets. -/
theorem IsMeasureLinearIndependent.mono {α : Type*} [MeasurableSpace α]
    {calP₁ calP₂ : Set (Measure α)} (hsub : calP₁ ⊆ calP₂) (h : IsMeasureLinearIndependent calP₂) :
    IsMeasureLinearIndependent calP₁ :=
  fun hdep ↦ h (hdep.mono hsub)

/-- The empty family of measures is linearly independent. -/
@[simp]
theorem isMeasureLinearIndependent_empty {α : Type*} [MeasurableSpace α] :
    IsMeasureLinearIndependent (∅ : Set (Measure α)) := by
  rintro ⟨n, hn, P, _, _, hP, _, _⟩
  exact hP ⟨0, by omega⟩

/-- Any singleton family `{P}` consisting of a probability measure is linearly independent. -/
theorem isMeasureLinearIndependent_singleton {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] :
    IsMeasureLinearIndependent {P} := by
  rintro ⟨n, hn, Q, lam, hinj, hQ, hlam, hsum⟩
  have hQ_eq : ∀ j, Q j = P := fun j ↦ Set.mem_singleton_iff.mp (hQ j)
  have hsub : Subsingleton (Fin n) :=
    ⟨fun i j ↦ hinj ((hQ_eq i).trans (hQ_eq j).symm)⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have huniv : Finset.univ = ({j₀} : Finset (Fin n)) := by
    ext j
    simp [Subsingleton.elim j j₀]
  have h0 := hsum Set.univ MeasurableSet.univ
  rw [huniv, Finset.sum_singleton, hQ_eq j₀, probReal_univ, mul_one] at h0
  exact hlam j₀ h0

private theorem isMeasureLinearDependent_image_map {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {calP : Set (Measure α)} (e : α ≃ᵐ β)
    (h : IsMeasureLinearDependent calP) :
    IsMeasureLinearDependent ((fun μ : Measure α ↦ μ.map e) '' calP) := by
  rcases h with ⟨n, hn, P, lam, hinj, hP, hlam, hsum⟩
  refine ⟨n, hn, fun j ↦ (P j).map e, lam, ?_, fun j ↦ ⟨P j, hP j, rfl⟩, hlam, ?_⟩
  · intro i j hij
    apply hinj
    have hsymm := congrArg (fun ν : Measure β ↦ ν.map e.symm) hij
    simpa [Measure.map_map e.symm.measurable e.measurable] using hsymm
  · intro B hB
    have hreal : ∀ j, ((P j).map e).real B = (P j).real (e ⁻¹' B) := by
      intro j
      simp [Measure.real, Measure.map_apply e.measurable hB]
    simp_rw [hreal]
    exact hsum (e ⁻¹' B) (e.measurable hB)

/-- Pushing a family of measures forward along a measurable equivalence `e : α ≃ᵐ β` preserves and
reflects `IsMeasureLinearIndependent`. -/
theorem IsMeasureLinearIndependent.image_map_of_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {calP : Set (Measure α)} (e : α ≃ᵐ β) :
    IsMeasureLinearIndependent ((fun μ : Measure α ↦ μ.map e) '' calP) ↔
      IsMeasureLinearIndependent calP := by
  simp only [isMeasureLinearIndependent_iff, not_iff_not]
  refine ⟨fun h ↦ ?_, isMeasureLinearDependent_image_map e⟩
  have h' := isMeasureLinearDependent_image_map e.symm h
  have himg :
      (fun ν : Measure β ↦ ν.map e.symm) '' ((fun μ : Measure α ↦ μ.map e) '' calP) = calP := by
    ext μ
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine ⟨?_, fun hμ ↦ ⟨μ, hμ, by simp [Measure.map_map e.symm.measurable e.measurable]⟩⟩
    rintro ⟨ν, hν, rfl⟩
    simpa [Measure.map_map e.symm.measurable e.measurable] using hν
  rwa [himg] at h'

/-- For any nonzero vector `x ≠ 0`, linear independence of the subspace projections onto
`lineSubspace x` is equivalent to linear independence of the one-dimensional inner-product
marginals `P.map (fun y ↦ ⟪y, x⟫)` on `ℝ`. -/
theorem isMeasureLinearIndependent_projMeasure_lineSubspace_iff {d : ℕ}
    {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    IsMeasureLinearIndependent {projMeasure P (lineSubspace x) | P ∈ calP} ↔
      IsMeasureLinearIndependent {P.map (fun y ↦ ⟪y, x⟫) | P ∈ calP} := by
  let e : ℝ ≃ᵐ lineSubspace x := (lineCoordEquiv x hx).toHomeomorph.toMeasurableEquiv
  have hproj_e : ∀ P : Measure (EuclideanSpace ℝ (Fin d)),
      projMeasure P (lineSubspace x) = (P.map (fun y ↦ ⟪y, x⟫)).map e :=
    fun P ↦ projMeasure_lineSubspace_of_ne_zero P hx
  have hset :
      {projMeasure P (lineSubspace x) | P ∈ calP} =
        (fun μ : Measure ℝ ↦ μ.map e) '' {P.map (fun y ↦ ⟪y, x⟫) | P ∈ calP} := by
    ext ν
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.map (fun y ↦ ⟪y, x⟫), ⟨P, hP, rfl⟩, (hproj_e P).symm⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨P, hP, hproj_e P⟩
  rw [hset]
  exact IsMeasureLinearIndependent.image_map_of_measurableEquiv e

/-- Helper evaluating `(∑ j : Fin m, Finsupp.single (Q j) (w j)).sum (fun R c ↦ c * g R)`. -/
private theorem finsupp_sum_finset_single_mul {α : Type*} {m : ℕ}
    (Q : Fin m → α) (w : Fin m → ℝ) (g : α → ℝ) :
    (∑ j : Fin m, Finsupp.single (Q j) (w j)).sum (fun R c ↦ c * g R) =
      ∑ j : Fin m, w j * g (Q j) := by
  classical
  have hgen : ∀ s : Finset (Fin m),
      (∑ j ∈ s, Finsupp.single (Q j) (w j)).sum (fun R c ↦ c * g R) =
        ∑ j ∈ s, w j * g (Q j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (h := fun R c ↦ c * g R) (fun R ↦ zero_mul (g R))
          (fun R c₁ c₂ ↦ add_mul c₁ c₂ (g R)),
        Finsupp.sum_single_index (zero_mul (g (Q a))), ih, Finset.sum_insert ha]
  exact hgen Finset.univ

private theorem finsupp_finset_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → (α →₀ ℝ))
    (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private theorem support_finset_sum_single_subset {α : Type*} [DecidableEq α] {m : ℕ}
    (Q : Fin m → α) (w : Fin m → ℝ) :
    (∑ j : Fin m, Finsupp.single (Q j) (w j)).support ⊆ Finset.univ.image Q := by
  have hgen : ∀ s : Finset (Fin m),
      (∑ j ∈ s, Finsupp.single (Q j) (w j)).support ⊆ s.image Q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.image_insert]
      exact Finsupp.support_add.trans
        (Finset.union_subset_union Finsupp.support_single_subset ih)
  exact hgen Finset.univ

/-- Helper converting a nonzero `Finsupp` relation `∑ Q ∈ δ.support, δ Q * Q.real B = 0` supported
in `calP` into `IsMeasureLinearDependent calP`. -/
private theorem isMeasureLinearDependent_of_finsupp {α : Type*} [MeasurableSpace α]
    {calP : Set (Measure α)} (δ : Measure α →₀ ℝ) (hδ_ne : δ ≠ 0)
    (hsupp : (↑δ.support : Set (Measure α)) ⊆ calP)
    (hsum : ∀ B : Set α, MeasurableSet B → δ.sum (fun Q c ↦ c * Q.real B) = 0) :
    IsMeasureLinearDependent calP := by
  classical
  have hne : δ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hδ_ne
  let n : ℕ := δ.support.card
  have hn : 1 ≤ n := Finset.card_pos.mpr hne
  have hcard : Fintype.card δ.support = n := Fintype.card_coe δ.support
  let e : Fin n ≃ δ.support := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨n, hn, fun j ↦ (e j).1, fun j ↦ δ (e j).1, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro j
    exact hsupp (e j).2
  · intro j
    exact Finsupp.mem_support_iff.mp (e j).2
  · intro B hB
    have h0 := hsum B hB
    rw [Finsupp.sum, ← Finset.sum_attach δ.support] at h0
    have heq : (∑ j : Fin n, δ (e j).1 * (e j).1.real B) =
        ∑ x ∈ δ.support.attach, δ x.1 * x.1.real B := by
      simpa using Equiv.sum_comp e (fun x : δ.support ↦ δ x.1 * x.1.real B)
    exact heq.trans h0

private theorem signedMeasure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → SignedMeasure α) (B : Set α) :
    (∑ i ∈ s, f i) B = ∑ i ∈ s, f i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, _root_.add_apply, ih, Finset.sum_insert ha]

/-- **Signed-measure characterization of `IsMeasureLinearIndependent`**: for any family `calP` of
finite measures on `α`, `IsMeasureLinearIndependent calP` holds if and only if the family of signed
measures `P ↦ P.toSignedMeasure` indexed by `calP` is `ℝ`-linearly independent in
`SignedMeasure α`. -/
theorem isMeasureLinearIndependent_iff_linearIndependent_toSignedMeasure
    {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)}
    (hFin : ∀ P ∈ calP, IsFiniteMeasure P) :
    IsMeasureLinearIndependent calP ↔
      LinearIndependent ℝ (fun P : calP ↦ @Measure.toSignedMeasure α _ P.1 (hFin P.1 P.2)) := by
  classical
  let v : calP → SignedMeasure α := fun P ↦ @Measure.toSignedMeasure α _ P.1 (hFin P.1 P.2)
  rw [isMeasureLinearIndependent_iff, linearIndependent_iff]
  refine ⟨fun hind c hc ↦ ?_, fun hlin ⟨n, hn, P, lam, hinj, hP, hlam, hsum⟩ ↦ ?_⟩
  · by_contra hc_ne
    apply hind
    have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
    let n : ℕ := c.support.card
    have hn : 1 ≤ n := Finset.card_pos.mpr hne
    have hcard : Fintype.card c.support = n := Fintype.card_coe c.support
    let e : Fin n ≃ c.support := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨n, hn, fun j ↦ (e j).1.1, fun j ↦ c (e j).1, ?_, fun j ↦ (e j).1.2, ?_, ?_⟩
    · intro i j hij
      exact e.injective (Subtype.ext (Subtype.ext hij))
    · intro j
      exact Finsupp.mem_support_iff.mp (e j).2
    · intro B hB
      have hB0 : (Finsupp.linearCombination ℝ v c) B = 0 := by rw [hc]; simp
      rw [Finsupp.linearCombination_apply, Finsupp.sum,
        signedMeasure_finset_sum_apply c.support (fun q : calP ↦ c q • v q) B] at hB0
      have hterm : ∀ q : calP, (c q • v q) B = c q * q.1.real B := by
        intro q
        have : IsFiniteMeasure q.1 := hFin q.1 q.2
        rw [_root_.smul_apply, smul_eq_mul]
        congr 1
        exact Measure.toSignedMeasure_apply_measurable hB
      simp_rw [hterm] at hB0
      rw [← Finset.sum_attach c.support] at hB0
      have heq : (∑ j : Fin n, c (e j).1 * (e j).1.1.real B) =
          ∑ x ∈ c.support.attach, c x.1 * x.1.1.real B := by
        simpa using Equiv.sum_comp e (fun x : c.support ↦ c x.1 * x.1.1.real B)
      exact heq.trans hB0
  · let q : Fin n → calP := fun j ↦ ⟨P j, hP j⟩
    have hq_inj : Function.Injective q := fun i j hij ↦ hinj (congrArg Subtype.val hij)
    let c : calP →₀ ℝ := ∑ j : Fin n, Finsupp.single (q j) (lam j)
    have hlin_sum : ∀ s : Finset (Fin n),
        Finsupp.linearCombination ℝ v (∑ j ∈ s, Finsupp.single (q j) (lam j)) =
          ∑ j ∈ s, lam j • v (q j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_add, Finsupp.linearCombination_single, ih,
          Finset.sum_insert ha]
    have hc : Finsupp.linearCombination ℝ v c = 0 := by
      rw [hlin_sum Finset.univ]
      ext B hB
      rw [_root_.zero_apply, signedMeasure_finset_sum_apply Finset.univ _ B]
      have hterm : ∀ j : Fin n, (lam j • v (q j)) B = lam j * (P j).real B := by
        intro j
        have : IsFiniteMeasure (P j) := hFin (P j) (hP j)
        change (lam j • (P j).toSignedMeasure) B = lam j * (P j).real B
        rw [_root_.smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hB]
      simp_rw [hterm]
      exact hsum B hB
    have hc0 : c = 0 := hlin c hc
    let j₀ : Fin n := ⟨0, by omega⟩
    have hj₀ : c (q j₀) = 0 := by rw [hc0]; rfl
    change (∑ j : Fin n, Finsupp.single (q j) (lam j)) (q j₀) = 0 at hj₀
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single j₀] at hj₀
    · rw [Finsupp.single_eq_same] at hj₀
      exact hlam j₀ hj₀
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (hq_inj.ne hj.symm)
    · simp

/-! ### Finite convex mixtures and identifiability -/

/-- A measure `P` is an `m`-component convex mixture from `calP` if
`P = ∑ j, ENNReal.ofReal (w j) • Q j` for `m` measures `Q : Fin m → Measure α` in `calP` and
nonnegative real weights `w : Fin m → ℝ` summing to `1`. -/
def IsMixtureOfCard {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) (m : ℕ)
    (P : Measure α) : Prop :=
  ∃ (Q : Fin m → Measure α) (w : Fin m → ℝ),
    (∀ j, Q j ∈ calP) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      P = ∑ j, ENNReal.ofReal (w j) • Q j

/-- Explicit unfolding of `IsMixtureOfCard`. -/
theorem isMixtureOfCard_def {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) (m : ℕ)
    (P : Measure α) :
    IsMixtureOfCard calP m P =
      (∃ (Q : Fin m → Measure α) (w : Fin m → ℝ),
        (∀ j, Q j ∈ calP) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
          P = ∑ j, ENNReal.ofReal (w j) • Q j) := by
  rfl

/-- Logical characterization of `IsMixtureOfCard`. -/
@[simp, grind =]
theorem isMixtureOfCard_iff {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)} {m : ℕ}
    {P : Measure α} :
    IsMixtureOfCard calP m P ↔
      ∃ (Q : Fin m → Measure α) (w : Fin m → ℝ),
        (∀ j, Q j ∈ calP) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
          P = ∑ j, ENNReal.ofReal (w j) • Q j := by
  rfl

/-- A measure `P` is a finite convex mixture from `calP` if it is an `n`-component mixture from
`calP` for some `n ≥ 1`. -/
def IsMixture {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) (P : Measure α) : Prop :=
  ∃ n ≥ 1, IsMixtureOfCard calP n P

/-- Explicit unfolding of `IsMixture`. -/
theorem isMixture_def {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) (P : Measure α) :
    IsMixture calP P = (∃ n ≥ 1, IsMixtureOfCard calP n P) := by
  rfl

/-- Logical characterization of `IsMixture`. -/
@[simp, grind =]
theorem isMixture_iff {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)} {P : Measure α} :
    IsMixture calP P ↔ ∃ n ≥ 1, IsMixtureOfCard calP n P := by
  rfl

/-- Any `m`-component convex mixture has `1 ≤ m` (since weights on `Fin 0` sum to `0 ≠ 1`). -/
theorem IsMixtureOfCard.one_le {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)} {m : ℕ}
    {P : Measure α} (h : IsMixtureOfCard calP m P) : 1 ≤ m := by
  rcases h with ⟨_, w, _, _, hsum, _⟩
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  simp at hsum

/-- Every `m`-component mixture from `calP` is a finite mixture from `calP`. -/
theorem IsMixtureOfCard.isMixture {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)} {m : ℕ}
    {P : Measure α} (h : IsMixtureOfCard calP m P) : IsMixture calP P :=
  ⟨m, h.one_le, h⟩

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, _root_.add_apply, ih, Finset.sum_insert ha]

/-- Real-valued measure of any set `B` under a finite `ℝ≥0∞.ofReal`-weighted sum of finite
measures. -/
theorem measureReal_sum_ofReal_smul {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (Q : ι → Measure α) (w : ι → ℝ) (hFin : ∀ i ∈ s, IsFiniteMeasure (Q i))
    (hw : ∀ i ∈ s, 0 ≤ w i) (B : Set α) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Q i).real B = ∑ i ∈ s, w i * (Q i).real B := by
  rw [Measure.real_def, measure_finset_sum_apply]
  have hne_top : ∀ i ∈ s, (ENNReal.ofReal (w i) • Q i) B ≠ ⊤ := by
    intro i hi
    have : IsFiniteMeasure (Q i) := hFin i hi
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q i) B)
  rw [ENNReal.toReal_sum hne_top]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i hi),
    Measure.real_def]

/-- A convex mixture of probability measures is a probability measure. -/
theorem IsMixtureOfCard.isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {calP : Set (Measure α)} (hProb : ∀ Q ∈ calP, IsProbabilityMeasure Q) {m : ℕ} {P : Measure α}
    (h : IsMixtureOfCard calP m P) : IsProbabilityMeasure P := by
  rcases h with ⟨Q, w, hQ, hw_nonneg, hw_sum, rfl⟩
  refine ⟨?_⟩
  rw [measure_finset_sum_apply]
  have hterm : ∀ j : Fin m, (ENNReal.ofReal (w j) • Q j) Set.univ = ENNReal.ofReal (w j) := by
    intro j
    have : IsProbabilityMeasure (Q j) := hProb (Q j) (hQ j)
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw_nonneg j), hw_sum, ENNReal.ofReal_one]

/-- Every finite mixture of probability measures is a probability measure. -/
theorem IsMixture.isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {calP : Set (Measure α)} (hProb : ∀ Q ∈ calP, IsProbabilityMeasure Q) {P : Measure α}
    (h : IsMixture calP P) : IsProbabilityMeasure P := by
  rcases h with ⟨_, _, hP⟩
  exact hP.isProbabilityMeasure hProb

/-- Every element `Q ∈ calP` is itself an `m`-component mixture from `calP` for any `1 ≤ m`. -/
theorem isMixtureOfCard_of_mem {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)}
    {Q : Measure α} (hQ : Q ∈ calP) {m : ℕ} (hm : 1 ≤ m) :
    IsMixtureOfCard calP m Q := by
  let j₀ : Fin m := ⟨0, hm⟩
  refine ⟨fun _ ↦ Q, fun j ↦ if j = j₀ then 1 else 0, fun _ ↦ hQ, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> norm_num
  · simp
  · classical
    have hsingle : ∀ j : Fin m,
        ENNReal.ofReal (if j = j₀ then (1 : ℝ) else 0) • Q = if j = j₀ then Q else 0 := by
      intro j
      split_ifs <;> simp
    simp_rw [hsingle]
    simp

/-- Every element `Q ∈ calP` is a finite mixture from `calP`. -/
theorem isMixture_of_mem {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)}
    {Q : Measure α} (hQ : Q ∈ calP) : IsMixture calP Q :=
  ⟨1, le_rfl, isMixtureOfCard_of_mem hQ le_rfl⟩

/-- `IsMixtureOfCard` is monotone in the underlying measure family `calP`. -/
theorem IsMixtureOfCard.mono_set {α : Type*} [MeasurableSpace α] {calP₁ calP₂ : Set (Measure α)}
    (hsub : calP₁ ⊆ calP₂) {m : ℕ} {P : Measure α} (h : IsMixtureOfCard calP₁ m P) :
    IsMixtureOfCard calP₂ m P := by
  rcases h with ⟨Q, w, hQ, hw_nonneg, hw_sum, hP⟩
  exact ⟨Q, w, fun j ↦ hsub (hQ j), hw_nonneg, hw_sum, hP⟩

/-- Orthogonal projection onto a subspace `H` maps an `m`-component mixture from `calP` to an
`m`-component mixture from `{projMeasure Q H | Q ∈ calP}`. -/
theorem IsMixtureOfCard.projMeasure {d m : ℕ}
    {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsMixtureOfCard calP m P) (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsMixtureOfCard {Papers.arxiv_2410_22038.projMeasure Q H | Q ∈ calP} m
      (Papers.arxiv_2410_22038.projMeasure P H) := by
  rcases h with ⟨Q, w, hQ, hw_nonneg, hw_sum, rfl⟩
  refine ⟨fun j ↦ Papers.arxiv_2410_22038.projMeasure (Q j) H, w,
    fun j ↦ ⟨Q j, hQ j, rfl⟩, hw_nonneg, hw_sum, ?_⟩
  simp [projMeasure_sum, projMeasure_smul]

/-- A family `calP` of measures on `α` is **identifiable** if distinct finitely supported convex
combinations of elements of `calP` always define distinct mixture measures. -/
def IsIdentifiable {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) : Prop :=
  ∀ ⦃w₁ w₂ : Measure α →₀ ℝ⦄,
    (↑w₁.support : Set (Measure α)) ⊆ calP →
    (↑w₂.support : Set (Measure α)) ⊆ calP →
    (∀ Q, 0 ≤ w₁ Q) → (∀ Q, 0 ≤ w₂ Q) →
    w₁.sum (fun _ c ↦ c) = 1 → w₂.sum (fun _ c ↦ c) = 1 →
    (∑ Q ∈ w₁.support, ENNReal.ofReal (w₁ Q) • Q) =
      (∑ Q ∈ w₂.support, ENNReal.ofReal (w₂ Q) • Q) →
    w₁ = w₂

/-- Explicit unfolding of `IsIdentifiable`. -/
theorem isIdentifiable_def {α : Type*} [MeasurableSpace α] (calP : Set (Measure α)) :
    IsIdentifiable calP =
      ∀ ⦃w₁ w₂ : Measure α →₀ ℝ⦄,
        (↑w₁.support : Set (Measure α)) ⊆ calP →
        (↑w₂.support : Set (Measure α)) ⊆ calP →
        (∀ Q, 0 ≤ w₁ Q) → (∀ Q, 0 ≤ w₂ Q) →
        w₁.sum (fun _ c ↦ c) = 1 → w₂.sum (fun _ c ↦ c) = 1 →
        (∑ Q ∈ w₁.support, ENNReal.ofReal (w₁ Q) • Q) =
          (∑ Q ∈ w₂.support, ENNReal.ofReal (w₂ Q) • Q) →
        w₁ = w₂ := by
  rfl

/-- Logical characterization of `IsIdentifiable`. -/
@[simp, grind =]
theorem isIdentifiable_iff {α : Type*} [MeasurableSpace α] {calP : Set (Measure α)} :
    IsIdentifiable calP ↔
      ∀ ⦃w₁ w₂ : Measure α →₀ ℝ⦄,
        (↑w₁.support : Set (Measure α)) ⊆ calP →
        (↑w₂.support : Set (Measure α)) ⊆ calP →
        (∀ Q, 0 ≤ w₁ Q) → (∀ Q, 0 ≤ w₂ Q) →
        w₁.sum (fun _ c ↦ c) = 1 → w₂.sum (fun _ c ↦ c) = 1 →
        (∑ Q ∈ w₁.support, ENNReal.ofReal (w₁ Q) • Q) =
          (∑ Q ∈ w₂.support, ENNReal.ofReal (w₂ Q) • Q) →
        w₁ = w₂ := by
  rfl

/-- Identifiability of measure families is hereditary under subsets. -/
theorem IsIdentifiable.mono {α : Type*} [MeasurableSpace α] {calP₁ calP₂ : Set (Measure α)}
    (hsub : calP₁ ⊆ calP₂) (h : IsIdentifiable calP₂) : IsIdentifiable calP₁ :=
  fun _ _ hw₁ hw₂ hn₁ hn₂ hs₁ hs₂ heq ↦
    h (hw₁.trans hsub) (hw₂.trans hsub) hn₁ hn₂ hs₁ hs₂ heq

/-- **Equivalence of identifiability and linear independence** (Titterington–Smith–Makov): a family
`calP` of probability measures is identifiable if and only if it is linearly independent. -/
theorem isIdentifiable_iff_isMeasureLinearIndependent {α : Type*} [MeasurableSpace α]
    {calP : Set (Measure α)} (hProb : ∀ P ∈ calP, IsProbabilityMeasure P) :
    IsIdentifiable calP ↔ IsMeasureLinearIndependent calP := by
  classical
  have hFin : ∀ P ∈ calP, IsFiniteMeasure P := fun P hP ↦ by
    have : IsProbabilityMeasure P := hProb P hP
    infer_instance
  refine ⟨fun hIdent hDep ↦ ?_, fun hIndep w₁ w₂ hw₁ hw₂ hn₁ hn₂ _ _ heq ↦ ?_⟩
  · rcases hDep with ⟨n, hn, P, lam, hinj, hP, hlam, hsum⟩
    have hsum_univ : ∑ j : Fin n, lam j = 0 := by
      have h0 := hsum Set.univ MeasurableSet.univ
      have huniv : ∀ j, (P j).real Set.univ = 1 := fun j ↦ by
        have : IsProbabilityMeasure (P j) := hProb (P j) (hP j)
        exact probReal_univ
      simpa [huniv] using h0
    let a : Fin n → ℝ := fun j ↦ max (lam j) 0
    let b : Fin n → ℝ := fun j ↦ max (-lam j) 0
    have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ le_max_right _ _
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ le_max_right _ _
    have hab_sub : ∀ j, a j - b j = lam j := by
      intro j
      simp only [a, b]
      rcases le_total 0 (lam j) with hle | hle
      · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle), sub_zero]
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
    have hS_eq : ∑ j, a j = ∑ j, b j := by
      have : ∑ j, (a j - b j) = 0 := by simpa [hab_sub] using hsum_univ
      rwa [Finset.sum_sub_distrib, sub_eq_zero] at this
    let j₀ : Fin n := ⟨0, by omega⟩
    have hS_pos : 0 < ∑ j, a j := by
      have hab_pos : 0 < a j₀ + b j₀ := by
        rcases lt_or_gt_of_ne (hlam j₀) with hlt | hgt
        · have hb₀ : 0 < b j₀ := lt_max_of_lt_left (neg_pos.mpr hlt)
          linarith [ha_nonneg j₀]
        · have ha₀ : 0 < a j₀ := lt_max_of_lt_left hgt
          linarith [hb_nonneg j₀]
      have hle_sum : a j₀ + b j₀ ≤ ∑ j, a j + ∑ j, b j :=
        add_le_add (Finset.single_le_sum (fun j _ ↦ ha_nonneg j) (Finset.mem_univ j₀))
          (Finset.single_le_sum (fun j _ ↦ hb_nonneg j) (Finset.mem_univ j₀))
      linarith
    let S : ℝ := ∑ j, a j
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    let u : Fin n → ℝ := fun j ↦ a j / S
    let v : Fin n → ℝ := fun j ↦ b j / S
    let w₁ : Measure α →₀ ℝ := ∑ j : Fin n, Finsupp.single (P j) (u j)
    let w₂ : Measure α →₀ ℝ := ∑ j : Fin n, Finsupp.single (P j) (v j)
    have hw₁_supp : (↑w₁.support : Set (Measure α)) ⊆ calP := by
      intro Q hQ
      rcases Finset.mem_image.mp (support_finset_sum_single_subset P u hQ) with ⟨j, _, rfl⟩
      exact hP j
    have hw₂_supp : (↑w₂.support : Set (Measure α)) ⊆ calP := by
      intro Q hQ
      rcases Finset.mem_image.mp (support_finset_sum_single_subset P v hQ) with ⟨j, _, rfl⟩
      exact hP j
    have hw₁_nonneg : ∀ Q, 0 ≤ w₁ Q := by
      intro Q
      change 0 ≤ (∑ j : Fin n, Finsupp.single (P j) (u j)) Q
      rw [finsupp_finset_sum_apply]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hPQ : P j = Q
      · subst hPQ
        simpa using div_nonneg (ha_nonneg j) hS_pos.le
      · simp [Finsupp.single_eq_of_ne (Ne.symm hPQ)]
    have hw₂_nonneg : ∀ Q, 0 ≤ w₂ Q := by
      intro Q
      change 0 ≤ (∑ j : Fin n, Finsupp.single (P j) (v j)) Q
      rw [finsupp_finset_sum_apply]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hPQ : P j = Q
      · subst hPQ
        simpa using div_nonneg (hb_nonneg j) hS_pos.le
      · simp [Finsupp.single_eq_of_ne (Ne.symm hPQ)]
    have hw₁_sum : w₁.sum (fun _ c ↦ c) = 1 := by
      have h1 := finsupp_sum_finset_single_mul P u (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h1
      rw [h1]
      change ∑ j : Fin n, a j / S = 1
      rw [← Finset.sum_div]
      exact div_self hS_ne
    have hw₂_sum : w₂.sum (fun _ c ↦ c) = 1 := by
      have h2 := finsupp_sum_finset_single_mul P v (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h2
      rw [h2]
      change ∑ j : Fin n, b j / S = 1
      rw [← Finset.sum_div, ← hS_eq]
      exact div_self hS_ne
    have hmix_eq :
        (∑ Q ∈ w₁.support, ENNReal.ofReal (w₁ Q) • Q) =
          (∑ Q ∈ w₂.support, ENNReal.ofReal (w₂ Q) • Q) := by
      let μ₁ : Measure α := ∑ Q ∈ w₁.support, ENNReal.ofReal (w₁ Q) • Q
      let μ₂ : Measure α := ∑ Q ∈ w₂.support, ENNReal.ofReal (w₂ Q) • Q
      have hμ₁_fin : IsFiniteMeasure μ₁ := by
        refine ⟨?_⟩
        rw [measure_finset_sum_apply]
        refine ENNReal.sum_lt_top.mpr fun Q hQ ↦ ?_
        have : IsProbabilityMeasure Q := hProb Q (hw₁_supp hQ)
        rw [_root_.smul_apply, smul_eq_mul]
        exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q Set.univ)).lt_top
      have hμ₂_fin : IsFiniteMeasure μ₂ := by
        refine ⟨?_⟩
        rw [measure_finset_sum_apply]
        refine ENNReal.sum_lt_top.mpr fun Q hQ ↦ ?_
        have : IsProbabilityMeasure Q := hProb Q (hw₂_supp hQ)
        rw [_root_.smul_apply, smul_eq_mul]
        exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q Set.univ)).lt_top
      ext B hB
      have hreal_eq : μ₁.real B = μ₂.real B := by
        have h1 : μ₁.real B = ∑ j : Fin n, u j * (P j).real B := by
          dsimp only [μ₁]
          rw [measureReal_sum_ofReal_smul w₁.support (fun Q ↦ Q) w₁
            (fun Q hQ ↦ hFin Q (hw₁_supp hQ)) (fun Q _ ↦ hw₁_nonneg Q) B]
          exact finsupp_sum_finset_single_mul P u (fun Q ↦ Q.real B)
        have h2 : μ₂.real B = ∑ j : Fin n, v j * (P j).real B := by
          dsimp only [μ₂]
          rw [measureReal_sum_ofReal_smul w₂.support (fun Q ↦ Q) w₂
            (fun Q hQ ↦ hFin Q (hw₂_supp hQ)) (fun Q _ ↦ hw₂_nonneg Q) B]
          exact finsupp_sum_finset_single_mul P v (fun Q ↦ Q.real B)
        rw [h1, h2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
        have hdiff : ∀ j : Fin n,
            u j * (P j).real B - v j * (P j).real B = S⁻¹ * (lam j * (P j).real B) := by
          intro j
          simp only [u, v, div_eq_mul_inv, ← hab_sub j]
          ring
        simp_rw [hdiff, ← Finset.mul_sum, hsum B hB, mul_zero]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ B),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₂ B)]
      exact congrArg ENNReal.ofReal hreal_eq
    have hw_eq : w₁ = w₂ :=
      hIdent hw₁_supp hw₂_supp hw₁_nonneg hw₂_nonneg hw₁_sum hw₂_sum hmix_eq
    have hj₀ : w₁ (P j₀) = w₂ (P j₀) := congrArg (fun f : Measure α →₀ ℝ ↦ f (P j₀)) hw_eq
    have hw₁_j₀ : w₁ (P j₀) = u j₀ := by
      change (∑ j : Fin n, Finsupp.single (P j) (u j)) (P j₀) = u j₀
      rw [finsupp_finset_sum_apply, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        exact Finsupp.single_eq_of_ne (hinj.ne hj.symm)
      · simp
    have hw₂_j₀ : w₂ (P j₀) = v j₀ := by
      change (∑ j : Fin n, Finsupp.single (P j) (v j)) (P j₀) = v j₀
      rw [finsupp_finset_sum_apply, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        exact Finsupp.single_eq_of_ne (hinj.ne hj.symm)
      · simp
    rw [hw₁_j₀, hw₂_j₀] at hj₀
    have hab₀ : a j₀ = b j₀ := (div_left_inj₀ hS_ne).mp hj₀
    exact hlam j₀ (by rw [← hab_sub j₀, hab₀, sub_self])
  · by_contra hne
    apply hIndep
    refine isMeasureLinearDependent_of_finsupp (w₁ - w₂) (sub_ne_zero.mpr hne) ?_ ?_
    · intro Q hQ
      rcases Finset.mem_union.mp (Finsupp.support_sub hQ) with hQ₁ | hQ₂
      · exact hw₁ hQ₁
      · exact hw₂ hQ₂
    · intro B _
      have h1 : w₁.sum (fun Q c ↦ c * Q.real B) =
          (∑ Q ∈ w₁.support, ENNReal.ofReal (w₁ Q) • Q).real B :=
        (measureReal_sum_ofReal_smul w₁.support id w₁
          (fun Q hQ ↦ hFin Q (hw₁ hQ)) (fun Q _ ↦ hn₁ Q) B).symm
      have h2 : w₂.sum (fun Q c ↦ c * Q.real B) =
          (∑ Q ∈ w₂.support, ENNReal.ofReal (w₂ Q) • Q).real B :=
        (measureReal_sum_ofReal_smul w₂.support id w₂
          (fun Q hQ ↦ hFin Q (hw₂ hQ)) (fun Q _ ↦ hn₂ Q) B).symm
      rw [Finsupp.sum_sub_index (fun Q c₁ c₂ ↦ sub_mul c₁ c₂ (Q.real B)), h1, h2, heq, sub_self]

/-! ### Indexed partitions and the abstract Cramér–Wold theorem for mixtures -/

/-- An indexed `k`-partition of a set `S` is a family `C : Fin k → Set α` of pairwise disjoint
subsets (possibly empty) whose union equals `S`. -/
def IsIndexedPartition {α : Type*} (S : Set α) {k : ℕ} (C : Fin k → Set α) : Prop :=
  Pairwise (Disjoint on C) ∧ (⋃ i, C i) = S

/-- Explicit unfolding of `IsIndexedPartition`. -/
theorem isIndexedPartition_def {α : Type*} (S : Set α) {k : ℕ} (C : Fin k → Set α) :
    IsIndexedPartition S C = (Pairwise (Disjoint on C) ∧ (⋃ i, C i) = S) := by
  rfl

/-- Logical characterization of `IsIndexedPartition`. -/
@[simp, grind =]
theorem isIndexedPartition_iff {α : Type*} {S : Set α} {k : ℕ} {C : Fin k → Set α} :
    IsIndexedPartition S C ↔ Pairwise (Disjoint on C) ∧ (⋃ i, C i) = S := by
  rfl

/-- Any cover of `S` by `r` sets (`(⋃ j, cover j) = S`) with `r ≤ n` refines via disjointification
to an `n`-cell `IsIndexedPartition S C` in which every cell `C i` either lies inside some `cover j`
or is empty. -/
theorem exists_isIndexedPartition_of_iUnion_eq {α : Type*} {S : Set α} {r n : ℕ}
    (cover : Fin r → Set α) (hcover : (⋃ j, cover j) = S) (hr : r ≤ n) :
    ∃ C : Fin n → Set α,
      IsIndexedPartition S C ∧ ∀ i, (∃ j, C i ⊆ cover j) ∨ C i = ∅ := by
  classical
  let C : Fin n → Set α := fun i ↦
    if hi : i.1 < r then
      cover ⟨i.1, hi⟩ \ ⋃ (j : Fin r) (_ : j.1 < i.1), cover j
    else ∅
  have hC_lt : ∀ {i : Fin n} (hi : i.1 < r),
      C i = cover ⟨i.1, hi⟩ \ ⋃ (j : Fin r) (_ : j.1 < i.1), cover j :=
    fun hi ↦ dite_eq_left hi
  have hC_ge : ∀ {i : Fin n}, ¬ i.1 < r → C i = ∅ :=
    fun hi ↦ dite_eq_right hi
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro i₁ i₂ hne
    have hdisj_lt : ∀ {a b : Fin n}, a.1 < b.1 → Disjoint (C a) (C b) := by
      intro a b hlt
      by_cases hb : b.1 < r
      · have ha : a.1 < r := lt_trans hlt hb
        rw [hC_lt ha, hC_lt hb]
        refine Set.disjoint_left.mpr fun x hxa hxb ↦ hxb.2 ?_
        exact Set.mem_iUnion₂.mpr ⟨⟨a.1, ha⟩, hlt, hxa.1⟩
      · rw [hC_ge hb]
        exact disjoint_bot_right
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  · refine Set.Subset.antisymm ?_ ?_
    · refine Set.iUnion_subset fun i ↦ ?_
      by_cases hi : i.1 < r
      · rw [hC_lt hi]
        exact Set.sdiff_subset.trans (hcover ▸ Set.subset_iUnion cover ⟨i.1, hi⟩)
      · rw [hC_ge hi]
        exact Set.empty_subset _
    · intro x hx
      rw [← hcover, Set.mem_iUnion] at hx
      have hex : ∃ k : ℕ, ∃ hk : k < r, x ∈ cover ⟨k, hk⟩ := by
        rcases hx with ⟨j, hj⟩
        exact ⟨j.1, j.2, hj⟩
      let k₀ : ℕ := Nat.find hex
      obtain ⟨hk₀, hxk₀⟩ := Nat.find_spec hex
      let i₀ : Fin n := ⟨k₀, lt_of_lt_of_le hk₀ hr⟩
      refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
      rw [hC_lt hk₀]
      refine ⟨hxk₀, ?_⟩
      rw [Set.mem_iUnion₂]
      rintro ⟨j, hj_lt, hxj⟩
      exact Nat.find_min hex hj_lt ⟨j.2, hxj⟩
  · intro i
    by_cases hi : i.1 < r
    · left
      refine ⟨⟨i.1, hi⟩, ?_⟩
      rw [hC_lt hi]
      exact Set.sdiff_subset
    · right
      exact hC_ge hi

/-- **Abstract Cramér–Wold theorem for mixtures**: let `calP` be a family of Borel probability
measures on `EuclideanSpace ℝ (Fin d)`, let `calH` be a family of vector subspaces, and let
`1 ≤ m`. Suppose that:
1. for each `H ∈ calH`, the projected family `{projMeasure P H | P ∈ calP}` is linearly
   independent; and
2. every indexed `(2 * m - 1)`-partition of `calH` contains at least one Cramér–Wold system for
   `calP`.

Then any two `m`-component mixtures `P, Q` from `calP` whose projections coincide on every
`H ∈ calH` are equal (`P = Q`). -/
theorem cramerWold_mixture {d m : ℕ}
    {calP : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hProb : ∀ P ∈ calP, IsProbabilityMeasure P)
    {calH : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d)))}
    (hm : 1 ≤ m)
    (h1 : ∀ H ∈ calH, IsMeasureLinearIndependent {projMeasure P H | P ∈ calP})
    (h2 : ∀ C : Fin (2 * m - 1) → Set (Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      IsIndexedPartition calH C → ∃ i, IsCramerWoldSystem calP (C i))
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsMixtureOfCard calP m P) (hQ : IsMixtureOfCard calP m Q)
    (hproj : ∀ H ∈ calH, projMeasure P H = projMeasure Q H) :
    P = Q := by
  classical
  by_contra hPQ
  have hP_prob : IsProbabilityMeasure P := hP.isProbabilityMeasure hProb
  have hQ_prob : IsProbabilityMeasure Q := hQ.isProbabilityMeasure hProb
  have hFin : ∀ R ∈ calP, IsFiniteMeasure R := fun R hR ↦ by
    have : IsProbabilityMeasure R := hProb R hR
    infer_instance
  rcases hP with ⟨P_comp, wP, hP_mem, hwP_nn, _, hP_eq⟩
  rcases hQ with ⟨Q_comp, wQ, hQ_mem, hwQ_nn, _, hQ_eq⟩
  let fP : Measure (EuclideanSpace ℝ (Fin d)) →₀ ℝ :=
    ∑ j : Fin m, Finsupp.single (P_comp j) (wP j)
  let fQ : Measure (EuclideanSpace ℝ (Fin d)) →₀ ℝ :=
    ∑ j : Fin m, Finsupp.single (Q_comp j) (wQ j)
  let δ : Measure (EuclideanSpace ℝ (Fin d)) →₀ ℝ := fP - fQ
  have hfP_supp : fP.support ⊆ Finset.univ.image P_comp :=
    support_finset_sum_single_subset P_comp wP
  have hfQ_supp : fQ.support ⊆ Finset.univ.image Q_comp :=
    support_finset_sum_single_subset Q_comp wQ
  have hδ_mem : (↑δ.support : Set (Measure (EuclideanSpace ℝ (Fin d)))) ⊆ calP := by
    intro R hR
    rcases Finset.mem_union.mp (Finsupp.support_sub hR) with hRP | hRQ
    · rcases Finset.mem_image.mp (hfP_supp hRP) with ⟨j, _, rfl⟩
      exact hP_mem j
    · rcases Finset.mem_image.mp (hfQ_supp hRQ) with ⟨j, _, rfl⟩
      exact hQ_mem j
  have hδ_eval : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
      δ.sum (fun R c ↦ c * R.real A) = P.real A - Q.real A := by
    intro A
    rw [Finsupp.sum_sub_index (fun R c₁ c₂ ↦ sub_mul c₁ c₂ (R.real A)),
      finsupp_sum_finset_single_mul P_comp wP (fun R ↦ R.real A),
      finsupp_sum_finset_single_mul Q_comp wQ (fun R ↦ R.real A),
      hP_eq, hQ_eq,
      measureReal_sum_ofReal_smul Finset.univ P_comp wP (fun j _ ↦ hFin _ (hP_mem j))
        (fun j _ ↦ hwP_nn j) A,
      measureReal_sum_ofReal_smul Finset.univ Q_comp wQ (fun j _ ↦ hFin _ (hQ_mem j))
        (fun j _ ↦ hwQ_nn j) A]
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hPQ
    ext A hA
    have hreal : P.real A = Q.real A := by
      have hsub := hδ_eval A
      rw [h0, Finsupp.sum_zero_index, eq_comm, sub_eq_zero] at hsub
      exact hsub
    rw [← ENNReal.ofReal_toReal (measure_ne_top P A),
      ← ENNReal.ofReal_toReal (measure_ne_top Q A)]
    exact congrArg ENNReal.ofReal hreal
  let k : ℕ := δ.support.card
  have hk_card : Fintype.card δ.support = k := Fintype.card_coe δ.support
  have hk_le : k ≤ 2 * m := by
    calc
      δ.support.card ≤ (fP.support ∪ fQ.support).card := Finset.card_le_card Finsupp.support_sub
      _ ≤ fP.support.card + fQ.support.card := Finset.card_union_le _ _
      _ ≤ (Finset.univ.image P_comp).card + (Finset.univ.image Q_comp).card :=
        add_le_add (Finset.card_le_card hfP_supp) (Finset.card_le_card hfQ_supp)
      _ ≤ m + m := by
        have h1' : (Finset.univ.image P_comp).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_image_le
        have h2' : (Finset.univ.image Q_comp).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_image_le
        simpa using add_le_add h1' h2'
      _ = 2 * m := (two_mul m).symm
  have hk_ge_two : 2 ≤ k := by
    have hk_pos : 1 ≤ k := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hδ_ne)
    by_contra hlt2
    have hk1 : δ.support.card = 1 := by omega
    rcases Finset.card_eq_one.mp hk1 with ⟨R₀, hR₀_eq⟩
    have hR₀_mem : R₀ ∈ δ.support := by simp [hR₀_eq]
    have : IsProbabilityMeasure R₀ := hProb R₀ (hδ_mem hR₀_mem)
    have huniv := hδ_eval Set.univ
    rw [probReal_univ, probReal_univ, sub_self, Finsupp.sum, hR₀_eq, Finset.sum_singleton,
      probReal_univ, mul_one] at huniv
    exact (Finsupp.mem_support_iff.mp hR₀_mem) huniv
  let e : Fin k ≃ δ.support := (Fintype.equivFinOfCardEq hk_card).symm
  let R : Fin k → Measure (EuclideanSpace ℝ (Fin d)) := fun j ↦ (e j).1
  let lam : Fin k → ℝ := fun j ↦ δ (e j).1
  have hR_inj : Function.Injective R := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hR_mem : ∀ j, R j ∈ calP := fun j ↦ hδ_mem (e j).2
  have hlam_ne : ∀ j, lam j ≠ 0 := fun j ↦ Finsupp.mem_support_iff.mp (e j).2
  have hR_eval : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
      ∑ j : Fin k, lam j * (R j).real A = P.real A - Q.real A := by
    intro A
    have heq : (∑ j : Fin k, lam j * (R j).real A) =
        ∑ x ∈ δ.support.attach, δ x.1 * x.1.real A := by
      simpa [lam, R] using Equiv.sum_comp e (fun x : δ.support ↦ δ x.1 * x.1.real A)
    have hatt : (∑ x ∈ δ.support.attach, δ x.1 * x.1.real A) =
        δ.sum (fun R c ↦ c * R.real A) := by
      rw [Finsupp.sum]
      exact Finset.sum_attach δ.support (fun x ↦ δ x * x.real A)
    rw [heq, hatt, hδ_eval A]
  let j₀ : Fin k := ⟨0, by omega⟩
  let idx : Fin (k - 1) → Fin k := fun s ↦ ⟨s.1 + 1, by omega⟩
  let calH_sub : Fin (k - 1) → Set (Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
    fun s ↦ {H ∈ calH | projMeasure (R j₀) H = projMeasure (R (idx s)) H}
  have hnot_cw : ∀ s : Fin (k - 1), ¬ IsCramerWoldSystem calP (calH_sub s) := by
    intro s hcw
    have hne_idx : j₀ ≠ idx s := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [j₀, idx] at this
      omega
    exact hne_idx (hR_inj (hcw (hR_mem j₀) (hR_mem (idx s)) fun H hH ↦ hH.2))
  have hnot_cover : (⋃ s : Fin (k - 1), calH_sub s) ≠ calH := by
    intro hcov
    obtain ⟨C, hC_part, hC_sub⟩ :=
      exists_isIndexedPartition_of_iUnion_eq calH_sub hcov (n := 2 * m - 1) (by omega)
    obtain ⟨i, hCi_cw⟩ := h2 C hC_part
    rcases hC_sub i with ⟨s, hsub⟩ | hempty
    · exact hnot_cw s (hCi_cw.mono Subset.rfl hsub)
    · rw [hempty] at hCi_cw
      let s₀ : Fin (k - 1) := ⟨0, by omega⟩
      have hne₀ : R j₀ ≠ R (idx s₀) := fun h ↦ by
        have := congrArg Fin.val (hR_inj h)
        dsimp [j₀, idx, s₀] at this
        omega
      exact not_isCramerWoldSystem_empty (hR_mem j₀) (hR_mem (idx s₀)) hne₀ hCi_cw
  have hsub_calH : (⋃ s : Fin (k - 1), calH_sub s) ⊆ calH :=
    Set.iUnion_subset fun _ _ hH ↦ hH.1
  have hex_H₀ : ∃ H₀ ∈ calH, H₀ ∉ ⋃ s : Fin (k - 1), calH_sub s := by
    by_contra hall
    push Not at hall
    exact hnot_cover (Set.Subset.antisymm hsub_calH hall)
  rcases hex_H₀ with ⟨H₀, hH₀, hH₀_not⟩
  have hproj_ne : ∀ j : Fin k, j ≠ j₀ →
      projMeasure (R j₀) H₀ ≠ projMeasure (R j) H₀ := by
    intro j hj hproj_eq
    have hj_pos : 1 ≤ j.1 := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hpos
      · exact False.elim (hj (Fin.ext hj0))
      · exact hpos
    let s : Fin (k - 1) := ⟨j.1 - 1, by omega⟩
    have hidx_s : idx s = j := Fin.ext (by dsimp [idx, s]; omega)
    apply hH₀_not
    refine Set.mem_iUnion.mpr ⟨s, hH₀, ?_⟩
    simpa [hidx_s] using hproj_eq
  let γ : Measure H₀ →₀ ℝ := ∑ j : Fin k, Finsupp.single (projMeasure (R j) H₀) (lam j)
  have hγ_at_j₀ : γ (projMeasure (R j₀) H₀) = lam j₀ := by
    change (∑ j : Fin k, Finsupp.single (projMeasure (R j) H₀) (lam j))
      (projMeasure (R j₀) H₀) = lam j₀
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (hproj_ne j hj)
    · simp
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, Finsupp.zero_apply] at hγ_at_j₀
    exact hlam_ne j₀ hγ_at_j₀.symm
  have hγ_supp : (↑γ.support : Set (Measure H₀)) ⊆ {projMeasure S H₀ | S ∈ calP} := by
    intro μ hμ
    rcases Finset.mem_image.mp (support_finset_sum_single_subset _ _ hμ) with ⟨j, _, rfl⟩
    exact ⟨R j, hR_mem j, rfl⟩
  have hγ_eval : ∀ B : Set H₀, MeasurableSet B → γ.sum (fun μ c ↦ c * μ.real B) = 0 := by
    intro B hB
    rw [finsupp_sum_finset_single_mul (fun j ↦ projMeasure (R j) H₀) lam (fun μ ↦ μ.real B)]
    simp_rw [projMeasure_real_apply _ H₀ hB]
    rw [hR_eval (H₀.orthogonalProjectionOnto ⁻¹' B),
      ← projMeasure_real_apply P H₀ hB, ← projMeasure_real_apply Q H₀ hB,
      hproj H₀ hH₀, sub_self]
  exact h1 H₀ hH₀ (isMeasureLinearDependent_of_finsupp γ hγ_ne hγ_supp hγ_eval)

end Papers.arxiv_2410_22038
