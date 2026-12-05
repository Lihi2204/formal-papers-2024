module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.Tomography.Basic
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.AffineSpace.Pointwise
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Intrinsic Section Centroids, Grünbaum's Set, and Loewner's Functional

This module defines intrinsic $k$-dimensional section centroids, establishes their subspace
pushforward, polar-coordinate, translation/isometry equivariance, and interior-barycenter
properties, and defines affine hyperplanes, Grünbaum's set $\mathcal{G}(K)$, Grünbaum's problem,
and Loewner's section-count functional $\mu(K)$ and minimum $\mu(n)$ under standard Lean axioms.

## Main declarations

- **Intrinsic section centroids**: `Papers.arxiv_2404_15188.sectionCentroid`,
  `Papers.arxiv_2404_15188.sectionCentroid_def`,
  `Papers.arxiv_2404_15188.sectionCentroid_empty`,
  `Papers.arxiv_2404_15188.finrank_orthogonal_unitSphere`,
  `Papers.arxiv_2404_15188.sectionCentroid_eq_barycenter`,
  `Papers.arxiv_2404_15188.map_add_const_volume_affineSubspace`,
  `Papers.arxiv_2404_15188.map_restrict_add_const_volume_affineSubspace`,
  `Papers.arxiv_2404_15188.euclideanHausdorffMeasure_inter_affineSubspace`,
  `Papers.arxiv_2404_15188.euclideanHausdorffMeasure_real_inter_affineSubspace`,
  `Papers.arxiv_2404_15188.map_restrict_volume_submodule`,
  `Papers.arxiv_2404_15188.euclideanHausdorffMeasure_real_inter_submodule`,
  `Papers.arxiv_2404_15188.euclideanHausdorffMeasure_real_inter_submodule_pos`,
  `Papers.arxiv_2404_15188.sectionCentroid_inter_submodule`,
  `Papers.arxiv_2404_15188.sectionCentroid_inner_inter_submodule`,
  `Papers.arxiv_2404_15188.hyperplaneSection_centroid_inner_eq_polar`,
  `Papers.arxiv_2404_15188.barycenter_inner_eq_polar`,
  `Papers.arxiv_2404_15188.sectionCentroid_vadd`,
  `Papers.arxiv_2404_15188.sectionCentroid_image_linearIsometryEquiv`,
  `Papers.arxiv_2404_15188.sectionCentroid_neg`,
  `Papers.arxiv_2404_15188.sectionCentroid_eq_zero_of_neg_eq`,
  `Papers.arxiv_2404_15188.sectionCentroid_eq_of_centralSymm`,
  `Papers.arxiv_2404_15188.barycenter_mem_interior`,
  `Papers.arxiv_2404_15188.zero_mem_interior_neg_vadd`,
  `Papers.arxiv_2404_15188.inter_vadd_submodule_eq`,
  `Papers.arxiv_2404_15188.sectionCentroid_inter_vadd_submodule`.
- **Affine hyperplanes, Grünbaum's problem, and Loewner's functional**:
  `Papers.arxiv_2404_15188.IsAffineHyperplane`,
  `Papers.arxiv_2404_15188.isAffineHyperplane_def`,
  `Papers.arxiv_2404_15188.isAffineHyperplane_iff`,
  `Papers.arxiv_2404_15188.IsAffineHyperplane.vadd`,
  `Papers.arxiv_2404_15188.orthogonal_unitSphere_eq_iff`,
  `Papers.arxiv_2404_15188.isAffineHyperplane_orthogonal`,
  `Papers.arxiv_2404_15188.IsAffineHyperplane.exists_unitNormal`,
  `Papers.arxiv_2404_15188.grunbaumSet`,
  `Papers.arxiv_2404_15188.loewnerHyperplanes`,
  `Papers.arxiv_2404_15188.loewnerSectionCount`,
  `Papers.arxiv_2404_15188.loewnerSectionCount_eq_one_of_unique_antipodal`,
  `Papers.arxiv_2404_15188.loewnerMin`,
  `Papers.arxiv_2404_15188.GrunbaumProblem`,
  `Papers.arxiv_2404_15188.grunbaumProblem_iff_barycenter_mem_grunbaumSet`,
  `Papers.arxiv_2404_15188.grunbaumProblem_iff_succ_le_loewnerMin`.

## Source correspondence

- Section 1 (`main.tex` lines 69–105): centroid definition, $\mathcal{G}(K)$ (`grunbaumSet`),
  Problem 1 (`GrunbaumProblem`), and Problem 2 (`loewnerSectionCount`, `loewnerMin`).
- Section 4 (`main.tex` lines 304–305, 315): polar integral formulas for hyperplane section
  centroids and body centroids (`hyperplaneSection_centroid_inner_eq_polar`,
  `barycenter_inner_eq_polar`), and antipodal-pair uniqueness
  (`loewnerSectionCount_eq_one_of_unique_antipodal`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_15188

open MeasureTheory Metric Set Filter Module PaperLib
open scoped Pointwise RealInnerProductSpace Topology ENNReal

/-! ### 1. Intrinsic $k$-dimensional section centroids and polar moment identities -/

section SectionCentroid

/-- The intrinsic $k$-dimensional centroid of a subset $S \subseteq E$ with respect to normalized
$k$-dimensional Euclidean Hausdorff measure $\mu_{\mathrm{HE}}[k]$. -/
noncomputable def sectionCentroid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) (S : Set E) : E :=
  (μHE[k].real S)⁻¹ • ∫ x in S, x ∂μHE[k]

/-- Definitional unfolding of `sectionCentroid`. -/
theorem sectionCentroid_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) (S : Set E) :
    sectionCentroid k S = (μHE[k].real S)⁻¹ • ∫ x in S, x ∂μHE[k] := by rfl

/-- The intrinsic $k$-dimensional centroid of the empty set is `0`. -/
@[simp, grind =]
theorem sectionCentroid_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) :
    sectionCentroid k (∅ : Set E) = 0 := by simp [sectionCentroid_def]

/-- The orthogonal complement of a unit vector in a finite-dimensional real inner product space
has dimension $\dim_{\mathbb{R}} E - 1$. -/
theorem finrank_orthogonal_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ : sphere (0 : E) 1) :
    Module.finrank ℝ (ℝ ∙ (ξ : E))ᗮ = Module.finrank ℝ E - 1 := by
  have hξ : (ξ : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere ξ; simp [h0] at h1
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ξ : E))
  rw [finrank_span_singleton hξ] at h; omega

private lemma isometry_subspace_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) (p : E) :
    Isometry (fun v : W ↦ (v : E) + p) :=
  (isometry_add_right p).comp isometry_subtype_coe

private lemma range_affineSubspace_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : AffineSubspace ℝ E} {p : E} (hp : p ∈ H) :
    Set.range (fun v : H.direction ↦ (v : E) + p) = (H : Set E) := by
  ext x; simp only [Set.mem_range, SetLike.mem_coe]
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ AffineSubspace.vadd_mem_of_mem_direction v.2 hp,
    fun hx ↦ ⟨⟨x - p, by simpa [vsub_eq_sub] using H.vsub_mem_direction hx hp⟩, sub_add_cancel x p⟩⟩

/-- Intersecting $K$ with the translated linear subspace $p +_v W$ equals translating the central
section $((-p) +_v K) \cap W$ by $p$. -/
theorem inter_vadd_submodule_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (W : Submodule ℝ E) (p : E) :
    K ∩ ((p +ᵥ W.toAffineSubspace : AffineSubspace ℝ E) : Set E) =
      p +ᵥ (((-p) +ᵥ K) ∩ (W : Set E)) := by
  ext x
  change (x ∈ K ∧ x ∈ ((p +ᵥ W.toAffineSubspace : AffineSubspace ℝ E) : Set E)) ↔ _
  rw [AffineSubspace.coe_pointwise_vadd, Set.mem_vadd_set, Set.mem_vadd_set]
  refine ⟨fun ⟨hxK, w, hwW, hwx⟩ ↦ ⟨w, ⟨?_, hwW⟩, hwx⟩,
    fun ⟨w, ⟨hwK₀, hwW⟩, hwx⟩ ↦ ⟨?_, w, hwW, hwx⟩⟩
  · rw [Set.mem_vadd_set_iff_neg_vadd_mem]; simpa [vadd_eq_add, ← hwx, add_comm] using hxK
  · rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hwK₀; simpa [vadd_eq_add, ← hwx] using hwK₀

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When $k = \dim_{\mathbb{R}} E$, `sectionCentroid` coincides with `Convex.barycenter`. -/
theorem sectionCentroid_eq_barycenter (S : Set E) :
    sectionCentroid (Module.finrank ℝ E) S = Convex.barycenter S := by
  rw [sectionCentroid_def, Convex.barycenter_def,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- Subspace pushforward formula: for an affine subspace $H \subseteq E$ of dimension $k$ and a
base point $p \in H$, pushing Lebesgue volume on $H.\mathrm{direction}$ forward along
$v \mapsto v + p$ yields $\mu_{\mathrm{HE}}[k]$ restricted to $H$. -/
theorem map_add_const_volume_affineSubspace {H : AffineSubspace ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ H.direction = k) {p : E} (hp : p ∈ H) :
    (volume : Measure H.direction).map (fun v : H.direction ↦ (v : E) + p) =
      (μHE[k] : Measure E).restrict (H : Set E) := by
  subst hk; rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := H.direction),
    (isometry_subspace_add_const H.direction p).map_euclideanHausdorffMeasure,
    range_affineSubspace_add_const hp]

/-- Restricted subspace pushforward formula on $K \cap H$ for an affine subspace $H \subseteq E$ of
dimension $k$ and $p \in H$. -/
theorem map_restrict_add_const_volume_affineSubspace {H : AffineSubspace ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ H.direction = k) {p : E} (hp : p ∈ H) (K : Set E) :
    ((volume : Measure H.direction).restrict ((fun v : H.direction ↦ (v : E) + p) ⁻¹' K)).map
        (fun v : H.direction ↦ (v : E) + p) =
      (μHE[k] : Measure E).restrict (K ∩ (H : Set E)) := by
  subst hk; set φ : H.direction → E := fun v ↦ (v : E) + p
  have hφ : Measurable φ := (isometry_subspace_add_const H.direction p).continuous.measurable
  ext s hs; rw [Measure.map_apply hφ hs, Measure.restrict_apply (hφ hs), ← Set.preimage_inter,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := H.direction),
    (isometry_subspace_add_const H.direction p).euclideanHausdorffMeasure_preimage,
    range_affineSubspace_add_const hp, Measure.restrict_apply hs, Set.inter_assoc]

/-- The $k$-dimensional Euclidean Hausdorff measure of $K \cap H$ equals the Lebesgue volume of the
pullback in $H.\mathrm{direction}$. -/
theorem euclideanHausdorffMeasure_inter_affineSubspace {H : AffineSubspace ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ H.direction = k) {p : E} (hp : p ∈ H) (K : Set E) :
    μHE[k] (K ∩ (H : Set E)) = volume ((fun v : H.direction ↦ (v : E) + p) ⁻¹' K) := by
  subst hk; rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := H.direction),
    (isometry_subspace_add_const H.direction p).euclideanHausdorffMeasure_preimage,
    range_affineSubspace_add_const hp]

/-- Real-valued $k$-dimensional measure formula for $K \cap H$. -/
theorem euclideanHausdorffMeasure_real_inter_affineSubspace {H : AffineSubspace ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ H.direction = k) {p : E} (hp : p ∈ H) (K : Set E) :
    μHE[k].real (K ∩ (H : Set E)) = volume.real ((fun v : H.direction ↦ (v : E) + p) ⁻¹' K) := by
  simp only [Measure.real, euclideanHausdorffMeasure_inter_affineSubspace hk hp K]

/-- Restricted subspace pushforward formula for a $k$-dimensional linear subspace
$W \subseteq E$. -/
theorem map_restrict_volume_submodule {W : Submodule ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ W = k) (K : Set E) :
    ((volume : Measure W).restrict ((Subtype.val : W → E) ⁻¹' K)).map (Subtype.val : W → E) =
      (μHE[k] : Measure E).restrict (K ∩ (W : Set E)) := by
  subst hk; ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.restrict_apply (measurable_subtype_coe hs), ← Set.preimage_inter,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := W),
    show (Subtype.val : W → E) = W.subtypeₗᵢ from rfl,
    W.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_preimage,
    show Set.range (W.subtypeₗᵢ : W → E) = (W : Set E) from Subtype.range_coe,
    Measure.restrict_apply hs, Set.inter_assoc]

/-- For a $k$-dimensional linear subspace $W \subseteq E$, the real-valued $\mu_{\mathrm{HE}}[k]$
measure of $K \cap W$ equals the intrinsic Lebesgue volume of $W$'s preimage of $K$. -/
theorem euclideanHausdorffMeasure_real_inter_submodule {W : Submodule ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ W = k) (K : Set E) :
    μHE[k].real (K ∩ (W : Set E)) = volume.real ((Subtype.val : W → E) ⁻¹' K) := by
  subst hk; rw [Measure.real, Measure.real,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := W),
    show (Subtype.val : W → E) = W.subtypeₗᵢ from rfl,
    W.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_preimage,
    show Set.range (W.subtypeₗᵢ : W → E) = (W : Set E) from Subtype.range_coe]

/-- Positivity of the $k$-dimensional Euclidean Hausdorff measure of a central linear section
$K \cap W$ when $K$ is compact convex with $0 \in \mathrm{int}(K)$. -/
theorem euclideanHausdorffMeasure_real_inter_submodule_pos {W : Submodule ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ W = k) {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (h0_int : (0 : E) ∈ interior K) :
    0 < μHE[k].real (K ∩ (W : Set E)) := by
  rw [euclideanHausdorffMeasure_real_inter_submodule hk K]
  have hScpt : IsCompact ((Subtype.val : W → E) ⁻¹' K) :=
    isometry_subtype_coe.isClosedEmbedding.isCompact_preimage hK_cpt
  exact ENNReal.toReal_pos ((Convex.addHaar_pos_iff_interior_nonempty (μ := volume)
    (hK_conv.linear_preimage W.subtype)).mpr
      ⟨0, preimage_interior_subset_interior_preimage continuous_subtype_val h0_int⟩).ne'
    hScpt.measure_lt_top.ne

/-- For a $k$-dimensional linear subspace $W \subseteq E$, `sectionCentroid k (K ∩ W)` equals the
ambient image of the intrinsic `Convex.barycenter` of $K \cap W$ inside $W$. -/
theorem sectionCentroid_inter_submodule {W : Submodule ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ W = k) (K : Set E) :
    sectionCentroid k (K ∩ (W : Set E)) =
      ((Convex.barycenter ((Subtype.val : W → E) ⁻¹' K) : W) : E) := by
  rw [sectionCentroid_def, Convex.barycenter_def,
    euclideanHausdorffMeasure_real_inter_submodule hk K, Submodule.coe_smul]
  congr 1
  rw [← map_restrict_volume_submodule hk K,
    isometry_subtype_coe.isClosedEmbedding.measurableEmbedding.integral_map]
  set S : Set W := (Subtype.val : W → E) ⁻¹' K
  by_cases hi : IntegrableOn (fun v : W ↦ v) S
  · exact W.subtypeL.integral_comp_comm hi
  · have hiE : ¬ IntegrableOn (fun v : W ↦ (v : E)) S := fun hE ↦ hi (by
      simpa [IntegrableOn] using (W.orthogonalProjectionOnto : E →L[ℝ] W).integrable_comp hE)
    rw [integral_undef hiE, integral_undef hi, Submodule.coe_zero]

/-- First-moment inner-product identity for the $k$-dimensional centroid of $K \cap W$ when $K$ is
bounded. -/
theorem sectionCentroid_inner_inter_submodule {W : Submodule ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ W = k) {K : Set E} (hK : Bornology.IsBounded K) (u : E) :
    μHE[k].real (K ∩ (W : Set E)) * ⟪sectionCentroid k (K ∩ (W : Set E)), u⟫ =
      ∫ v in (Subtype.val : W → E) ⁻¹' K, ⟪(v : E), u⟫ := by
  set S : Set W := (Subtype.val : W → E) ⁻¹' K
  obtain ⟨R, hR⟩ := (isometry_subtype_coe.antilipschitzWith.isBounded_preimage hK).subset_closedBall
    (0 : W)
  have hcb : IsCompact (closedBall (0 : W) R) := isCompact_closedBall 0 R
  have hS_fin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hR) hcb.measure_lt_top
  have hid_int : IntegrableOn (fun v : W ↦ v) S :=
    (continuousOn_id.integrableOn_compact hcb).mono_set hR
  rw [euclideanHausdorffMeasure_real_inter_submodule hk K,
    sectionCentroid_inter_submodule hk K, Convex.barycenter_def, Submodule.coe_smul,
    real_inner_smul_left]
  let L : W →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E u).comp W.subtypeL
  have hL : ∀ v : W, L v = ⟪(v : E), u⟫ := fun v ↦ by
    simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simp_rw [← hL]; rw [← (L.integral_comp_comm hid_int).symm]
  change volume.real S * ((volume.real S)⁻¹ * L (∫ v in S, v)) = L (∫ v in S, v)
  by_cases hvol : volume.real S = 0
  · have hS0 : volume S = 0 :=
      (ENNReal.toReal_eq_zero_iff (volume S)).mp hvol |>.resolve_right hS_fin.ne
    rw [hvol, zero_mul, Measure.restrict_eq_zero.mpr hS0, integral_zero_measure, map_zero]
  · rw [← mul_assoc, mul_inv_cancel₀ hvol, one_mul]

/-- Polar integral formula for any continuous linear functional over a compact star-shaped set at
the origin in a nontrivial finite-dimensional real inner product space. -/
private lemma setIntegral_clm_starConvex_eq_polar {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {L : Set F} (hL : IsCompact L) (hstar : StarConvex ℝ (0 : F) L)
    (ℓ : F →L[ℝ] ℝ) :
    ∫ x in L, ℓ x = ((Module.finrank ℝ F : ℝ) + 1)⁻¹ *
      ∫ u : sphere (0 : F) 1, ℓ (u : F) * Convex.radialFun L (u : F) ^ (Module.finrank ℝ F + 1)
        ∂(volume : Measure F).toSphere := by
  set d := Module.finrank ℝ F
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel Module.finrank_pos
  have hint : Integrable (L.indicator ℓ) (volume : Measure F) :=
    (ℓ.continuous.continuousOn.integrableOn_compact hL).integrable_indicator hL.measurableSet
  rw [← integral_indicator hL.measurableSet,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  have hray : ∀ u : sphere (0 : F) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • L.indicator ℓ (r • (u : F))) =
        ((d : ℝ) + 1)⁻¹ * (ℓ (u : F) * Convex.radialFun L (u : F) ^ (d + 1)) := fun u ↦ by
    have hu_ne : (u : F) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
    by_cases h0 : (0 : F) ∈ L
    · have hfun : ∀ r ∈ Ioi (0 : ℝ), r ^ (d - 1) • L.indicator ℓ (r • (u : F)) =
          (Iic (Convex.radialFun L (u : F))).indicator (fun r : ℝ ↦ ℓ (u : F) * r ^ d) r :=
        fun r hr ↦ by
          have hiff := Convex.smul_mem_iff_le_radialFun hL hstar h0 hu_ne (le_of_lt hr)
          rw [smul_eq_mul]; by_cases hm : r • (u : F) ∈ L
          · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm : r ∈ Iic _), map_smul,
              smul_eq_mul, ← mul_assoc, ← pow_succ, hd_sub, mul_comm]
          · rw [indicator_of_notMem hm,
              indicator_of_notMem (fun h : r ∈ Iic _ ↦ hm (hiff.mpr h)), mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
        Ioi_inter_Iic, ← intervalIntegral.integral_of_le (Convex.radialFun_nonneg L _),
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
      ring
    · have hEmpty : L = ∅ := Set.ext fun y ↦ ⟨fun hy ↦ (h0 (hstar.mem ⟨y, hy⟩)).elim, False.elim⟩
      subst hEmpty; simp [zero_pow (Nat.succ_ne_zero d)]
  rw [integral_congr_ae (ae_of_all _ hray), integral_const_mul]

/-- Polar integral identity for hyperplane section centroids of compact star-shaped sets at the
origin (`2 ≤ finrank ℝ E`). -/
theorem hyperplaneSection_centroid_inner_eq_polar (h2 : 2 ≤ Module.finrank ℝ E) {K : Set E}
    (hK : IsCompact K) (hstar : StarConvex ℝ (0 : E) K) (ξ : sphere (0 : E) 1) (u : E) :
    μHE[Module.finrank ℝ E - 1].real (Convex.hyperplaneSection (ξ : E) K) *
        ⟪sectionCentroid (Module.finrank ℝ E - 1) (Convex.hyperplaneSection (ξ : E) K), u⟫ =
      (Module.finrank ℝ E : ℝ)⁻¹ * ∫ v : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1,
        ⟪(v.1 : E), u⟫ * Convex.radialFun K (v.1 : E) ^ (Module.finrank ℝ E)
          ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := by
  set W : Submodule ℝ E := (ℝ ∙ (ξ : E))ᗮ
  have hdim : Module.finrank ℝ W = Module.finrank ℝ E - 1 := finrank_orthogonal_unitSphere ξ
  have : Nontrivial W :=
    Module.nontrivial_of_finrank_pos (hdim ▸ Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le one_lt_two h2))
  set S : Set W := (Subtype.val : W → E) ⁻¹' K
  have hS_cpt : IsCompact S := isometry_subtype_coe.isClosedEmbedding.isCompact_preimage hK
  have hS_star : StarConvex ℝ (0 : W) S := fun x hx a b ha hb hab ↦ by
    simpa [S] using hstar hx ha hb hab
  let ℓ : W →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E u).comp W.subtypeL
  have hℓ : ∀ w : W, ℓ w = ⟪(w : E), u⟫ := fun w ↦ by
    simp [ℓ, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [Convex.hyperplaneSection_def, sectionCentroid_inner_inter_submodule hdim hK.isBounded u]
  simp_rw [← hℓ]; rw [setIntegral_clm_starConvex_eq_polar hS_cpt hS_star ℓ]
  have hd1 : Module.finrank ℝ W + 1 = Module.finrank ℝ E :=
    hdim ▸ Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) h2)
  have hd1R : (Module.finrank ℝ W : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd1
  rw [hd1, hd1R]
  exact congrArg (((Module.finrank ℝ E : ℝ)⁻¹) * ·) (integral_congr_ae (ae_of_all _ fun v ↦ by
    dsimp only; rw [show Convex.radialFun S (v : W) = Convex.radialFun K (v.1 : E) by
      simp [Convex.radialFun_def, S]]))

/-- Polar integral identity for the barycenter of a compact star-shaped set at the origin in a
nontrivial finite-dimensional real inner product space. -/
theorem barycenter_inner_eq_polar [Nontrivial E] {K : Set E} (hK : IsCompact K)
    (hstar : StarConvex ℝ (0 : E) K) (u : E) :
    volume.real K * ⟪Convex.barycenter K, u⟫ =
      ((Module.finrank ℝ E : ℝ) + 1)⁻¹ * ∫ x : sphere (0 : E) 1,
        ⟪(x : E), u⟫ * Convex.radialFun K (x : E) ^ (Module.finrank ℝ E + 1)
          ∂(volume : Measure E).toSphere := by
  let ℓ : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E u
  have hℓ : ∀ x : E, ℓ x = ⟪x, u⟫ := fun x ↦ by
    simp [ℓ, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hsub : (∫ x in K, ⟪x, u⟫) = volume.real K * ⟪Convex.barycenter K, u⟫ := by
    have hcomm : ℓ (∫ x in K, x) = ∫ x in K, ℓ x :=
      (ℓ.integral_comp_comm (continuousOn_id.integrableOn_compact hK)).symm
    simp_rw [← hℓ]; rw [← hcomm, Convex.barycenter_def, map_smul, smul_eq_mul]
    by_cases hvol : volume.real K = 0
    · have hK0 : volume K = 0 :=
        (ENNReal.toReal_eq_zero_iff (volume K)).mp hvol |>.resolve_right hK.measure_lt_top.ne
      rw [hvol, zero_mul, Measure.restrict_eq_zero.mpr hK0, integral_zero_measure, map_zero]
    · rw [← mul_assoc, mul_inv_cancel₀ hvol, one_mul]
  rw [← hsub]; simp_rw [← hℓ]; exact setIntegral_clm_starConvex_eq_polar hK hstar ℓ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma map_restrict_isometryEquiv_euclideanHausdorffMeasure (k : ℕ) (e : E ≃ᵢ E)
    (S : Set E) :
    ((μHE[k] : Measure E).restrict S).map e = (μHE[k] : Measure E).restrict (e '' S) := by
  ext t ht
  rw [Measure.map_apply e.continuous.measurable ht,
    Measure.restrict_apply (e.continuous.measurable ht), Measure.restrict_apply ht,
    show e ⁻¹' t ∩ S = e ⁻¹' (t ∩ e '' S) by ext; simp [e.injective.eq_iff],
    e.isometry.euclideanHausdorffMeasure_preimage, e.surjective.range_eq, inter_univ]

private lemma integrableOn_id_of_isClosed_isBounded {k : ℕ} {S : Set E}
    (hSc : IsClosed S) (hSb : Bornology.IsBounded S) (hfin : μHE[k] S ≠ ⊤) :
    IntegrableOn (fun x : E ↦ x) S μHE[k] := by
  obtain ⟨R, hR⟩ := hSb.subset_closedBall (0 : E)
  refine Integrable.mono' (integrableOn_const (C := R) hfin) continuous_id.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hSc.measurableSet] with x hx
  exact mem_closedBall_zero_iff.mp (hR hx)

/-- Translation equivariance of `sectionCentroid` for closed bounded sets of positive finite
$k$-dimensional Euclidean Hausdorff measure. -/
theorem sectionCentroid_vadd {k : ℕ} {S : Set E} (hSc : IsClosed S)
    (hSb : Bornology.IsBounded S) (hpos : 0 < μHE[k].real S) (a : E) :
    sectionCentroid k (a +ᵥ S) = a + sectionCentroid k S := by
  have hfin : μHE[k] S ≠ ⊤ := fun ht ↦ by simp [Measure.real, ht] at hpos
  let e : E ≃ᵢ E := IsometryEquiv.vaddConst a
  have he : (e : E → E) = fun x : E ↦ a + x := funext fun x ↦ by
    change x +ᵥ a = a + x; rw [vadd_eq_add, add_comm]
  have himg : a +ᵥ S = e '' S := by
    ext y; simp only [Set.mem_image, he]; exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, id⟩
  have hvadd_eq : μHE[k].real (a +ᵥ S) = μHE[k].real S := by
    rw [himg, Measure.real, Measure.real, e.isometry.euclideanHausdorffMeasure_image]
  have he_emb : MeasurableEmbedding (e : E → E) := e.toHomeomorph.measurableEmbedding
  have hint_map : ∫ x in a +ᵥ S, x ∂μHE[k] = ∫ x in S, (a + x) ∂μHE[k] := by
    rw [himg, ← map_restrict_isometryEquiv_euclideanHausdorffMeasure k e S, he_emb.integral_map]
    simp_rw [congrFun he]
  rw [sectionCentroid_def, sectionCentroid_def, hvadd_eq, hint_map,
    integral_add (integrableOn_const hfin) (integrableOn_id_of_isClosed_isBounded hSc hSb hfin),
    setIntegral_const, smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Equivariance of `sectionCentroid` under any linear isometric equivalence $\varphi$. -/
theorem sectionCentroid_image_linearIsometryEquiv (k : ℕ) (φ : E ≃ₗᵢ[ℝ] E) (S : Set E) :
    sectionCentroid k (φ '' S) = φ (sectionCentroid k S) := by
  have hvol : μHE[k].real (φ '' S) = μHE[k].real S := by
    rw [Measure.real, Measure.real, φ.isometry.euclideanHausdorffMeasure_image]
  have hmap := map_restrict_isometryEquiv_euclideanHausdorffMeasure k φ.toIsometryEquiv S
  change ((μHE[k] : Measure E).restrict S).map φ = (μHE[k] : Measure E).restrict (φ '' S) at hmap
  have hφ_emb : MeasurableEmbedding (φ : E → E) := φ.toHomeomorph.measurableEmbedding
  rw [sectionCentroid_def, sectionCentroid_def, hvol, ← hmap, hφ_emb.integral_map, map_smul]
  congr 1
  by_cases hi : IntegrableOn (fun x : E ↦ x) S μHE[k]
  · exact φ.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi
  · have hφi : ¬ IntegrableOn (fun x : E ↦ φ x) S μHE[k] := fun h ↦
      hi (by simpa [IntegrableOn] using
        φ.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h)
    rw [integral_undef hφi, integral_undef hi, map_zero]

/-- Reflection equivariance: `sectionCentroid k (-S) = -sectionCentroid k S`. -/
@[simp, grind =]
theorem sectionCentroid_neg (k : ℕ) (S : Set E) :
    sectionCentroid k (-S) = -sectionCentroid k S := by
  have himg : (LinearIsometryEquiv.neg ℝ (E := E) : E → E) '' S = -S := by ext x; simp
  simpa [himg] using sectionCentroid_image_linearIsometryEquiv k (LinearIsometryEquiv.neg ℝ) S

/-- Any origin-symmetric set (`-S = S`) has `sectionCentroid k S = 0`. -/
theorem sectionCentroid_eq_zero_of_neg_eq (k : ℕ) {S : Set E} (hsym : -S = S) :
    sectionCentroid k S = 0 := by
  have h : -sectionCentroid k S = sectionCentroid k S := by rw [← sectionCentroid_neg, hsym]
  exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _ :
    (2 : ℝ) • sectionCentroid k S = 0)).resolve_left (by norm_num)

/-- If $S$ is closed, bounded, has positive $k$-dimensional measure, and is centrally symmetric
about $p \in E$, then `sectionCentroid k S = p`. -/
theorem sectionCentroid_eq_of_centralSymm {k : ℕ} {S : Set E} (hSc : IsClosed S)
    (hSb : Bornology.IsBounded S) (hpos : 0 < μHE[k].real S) {p : E}
    (hsym : ∀ x, p + x ∈ S ↔ p - x ∈ S) :
    sectionCentroid k S = p := by
  have hneg : -((-p) +ᵥ S) = (-p) +ᵥ S := by
    ext x; rw [Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [vadd_eq_add, neg_neg]
    rw [show p + -x = p - x from (sub_eq_add_neg p x).symm]; exact (hsym x).symm
  have h0 : sectionCentroid k ((-p) +ᵥ S) = 0 := sectionCentroid_eq_zero_of_neg_eq k hneg
  rw [sectionCentroid_vadd hSc hSb hpos (-p)] at h0
  exact eq_of_sub_eq_zero (by rwa [sub_eq_neg_add] : sectionCentroid k S - p = 0)

/-- For every compact convex set $K \subseteq E$ with nonempty interior, its barycenter
`Convex.barycenter K` lies strictly inside `interior K`. -/
theorem barycenter_mem_interior {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) :
    Convex.barycenter K ∈ interior K := by
  by_contra hnot
  obtain ⟨f, hf_ne, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hK_conv hnot hK_int
  have hfin : volume K < ⊤ := hK_cpt.measure_lt_top
  have hpos : 0 < volume.real K := ENNReal.toReal_pos
    ((Convex.addHaar_pos_iff_interior_nonempty (μ := volume) hK_conv).mpr hK_int).ne' hfin.ne
  have hf_bary : f (Convex.barycenter K) = (volume.real K)⁻¹ * ∫ x in K, f x := by
    rw [Convex.barycenter_def, map_smul, smul_eq_mul]; congr 1
    exact (f.integral_comp_comm (continuousOn_id.integrableOn_compact hK_cpt)).symm
  obtain ⟨u, hfu_ne⟩ : ∃ u : E, f u ≠ 0 := by
    by_contra! hall; exact hf_ne (ContinuousLinearMap.ext hall)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ hfu_ne (by simp [h0])
  obtain ⟨x₀, hx₀⟩ := hK_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let sgn : ℝ := if 0 < f u then -1 else 1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_neg : sgn * f u < 0 := by
    dsimp [sgn]; split_ifs with hfu; · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hfu) hfu_ne]
  let z : E := x₀ + (sgn * (r / (2 * ‖u‖))) • u
  have hz_int : z ∈ interior K := hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      hsgn_abs, one_mul, abs_of_pos (by positivity)]
    field_simp [hu_pos.ne']; linarith
  have hfz_lt : f z < f (Convex.barycenter K) := by
    have hx₀_le := hmax x₀ (interior_subset hx₀)
    have hstep : f z = f x₀ + (r / (2 * ‖u‖)) * (sgn * f u) := by
      simp only [z, map_add, map_smul, smul_eq_mul]; ring
    nlinarith [div_pos hr (mul_pos zero_lt_two hu_pos)]
  let δ : ℝ := (f (Convex.barycenter K) - f z) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hfz_lt)
  let U : Set E := interior K ∩ {x : E | f (Convex.barycenter K) - f x > δ}
  have hU_open : IsOpen U :=
    isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.sub f.continuous))
  have hU_sub : U ⊆ K := fun _ hx ↦ interior_subset hx.1
  have hU_pos : 0 < volume.real U :=
    ENNReal.toReal_pos (hU_open.measure_pos volume ⟨z, hz_int, by dsimp [U, δ]; linarith⟩).ne'
      (lt_of_le_of_lt (measure_mono hU_sub) hfin).ne
  have hg_int : IntegrableOn (fun x : E ↦ f (Convex.barycenter K) - f x) K :=
    (integrableOn_const hfin.ne).sub (f.continuous.continuousOn.integrableOn_compact hK_cpt)
  have hlow1 : δ * volume.real U ≤ ∫ x in U, (f (Convex.barycenter K) - f x) := by
    simpa [smul_eq_mul, mul_comm] using setIntegral_mono_on
      (integrableOn_const (lt_of_le_of_lt (measure_mono hU_sub) hfin).ne)
      (hg_int.mono_set hU_sub) hU_open.measurableSet fun _ hx ↦ le_of_lt hx.2
  have hlow2 : (∫ x in U, (f (Convex.barycenter K) - f x)) ≤
      ∫ x in K, (f (Convex.barycenter K) - f x) :=
    setIntegral_mono_set hg_int ((ae_restrict_iff' hK_cpt.measurableSet).mpr
      (ae_of_all _ fun x hx ↦ sub_nonneg.mpr (hmax x hx))) (ae_of_all _ hU_sub)
  have hzero : (∫ x in K, (f (Convex.barycenter K) - f x)) = 0 := by
    rw [integral_sub (integrableOn_const hfin.ne)
      (f.continuous.continuousOn.integrableOn_compact hK_cpt),
      setIntegral_const, smul_eq_mul, hf_bary, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
      sub_self]
  linarith [mul_pos hδ hU_pos]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Translating a set $K$ by $-p$ sends an interior point $p \in \mathrm{int}(K)$ to
$0 \in \mathrm{int}((-p) +_v K)$. -/
theorem zero_mem_interior_neg_vadd {K : Set E} {p : E} (hp : p ∈ interior K) :
    (0 : E) ∈ interior ((-p) +ᵥ K) := by
  have himg : (-p) +ᵥ K = (Homeomorph.addLeft (-p)) '' K := by
    ext x; change x ∈ (-p) +ᵥ K ↔ ∃ y ∈ K, -p + y = x; simp [Set.mem_vadd_set, vadd_eq_add]
  rw [himg, ← (Homeomorph.addLeft (-p)).image_interior]
  exact ⟨p, hp, neg_add_cancel p⟩

/-- Translation reduction for section centroids: if the central section $((-p) +_v K) \cap W$ has
$k$-dimensional centroid $0$, then the shifted section $K \cap (p +_v W)$ has centroid $p$. -/
theorem sectionCentroid_inter_vadd_submodule {W : Submodule ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ W = k) {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    {p : E} (hp : p ∈ interior K) (hc0 : sectionCentroid k (((-p) +ᵥ K) ∩ (W : Set E)) = 0) :
    sectionCentroid k (K ∩ ((p +ᵥ W.toAffineSubspace : AffineSubspace ℝ E) : Set E)) = p := by
  let K₀ : Set E := (-p) +ᵥ K
  have hK₀_cpt : IsCompact K₀ := hK_cpt.vadd (-p)
  have hpos : 0 < μHE[k].real (K₀ ∩ (W : Set E)) :=
    euclideanHausdorffMeasure_real_inter_submodule_pos hk hK₀_cpt (hK_conv.translate (-p))
      (zero_mem_interior_neg_vadd hp)
  rw [inter_vadd_submodule_eq K W p,
    sectionCentroid_vadd (hK₀_cpt.isClosed.inter W.isClosed_of_finiteDimensional)
      (hK₀_cpt.isBounded.subset inter_subset_left) hpos p, hc0, add_zero]

end SectionCentroid

/-! ### 2. Affine hyperplanes, Grünbaum's set, and Loewner's section-count functional -/

section GrunbaumLoewnerDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine subspace $H \subseteq E$ is an *affine hyperplane* if $H$ is nonempty and its
direction has dimension $\dim_{\mathbb{R}} E - 1$ (with $1 \le \dim_{\mathbb{R}} E$). -/
def IsAffineHyperplane (H : AffineSubspace ℝ E) : Prop :=
  (H : Set E).Nonempty ∧ 1 ≤ Module.finrank ℝ E ∧
    Module.finrank ℝ H.direction = Module.finrank ℝ E - 1

/-- Definitional unfolding of `IsAffineHyperplane`. -/
theorem isAffineHyperplane_def (H : AffineSubspace ℝ E) :
    IsAffineHyperplane H ↔ (H : Set E).Nonempty ∧ 1 ≤ Module.finrank ℝ E ∧
      Module.finrank ℝ H.direction = Module.finrank ℝ E - 1 := by exact Iff.rfl

/-- Membership-style characterization of `IsAffineHyperplane`. -/
@[simp, grind =]
theorem isAffineHyperplane_iff {H : AffineSubspace ℝ E} :
    IsAffineHyperplane H ↔ (H : Set E).Nonempty ∧ 1 ≤ Module.finrank ℝ E ∧
      Module.finrank ℝ H.direction = Module.finrank ℝ E - 1 := by exact Iff.rfl

/-- Translating an affine hyperplane by any vector $v \in E$ preserves `IsAffineHyperplane`. -/
theorem IsAffineHyperplane.vadd {H : AffineSubspace ℝ E} (hH : IsAffineHyperplane H) (v : E) :
    IsAffineHyperplane (v +ᵥ H) :=
  ⟨by rw [AffineSubspace.coe_pointwise_vadd]; exact hH.1.vadd_set, hH.2.1,
    by rw [AffineSubspace.pointwise_vadd_direction]; exact hH.2.2⟩

/-- Two unit normals $\xi, \eta \in S^{n-1}$ define the same central hyperplane
$(\mathbb{R} \cdot \xi)^\perp = (\mathbb{R} \cdot \eta)^\perp$ if and only if $\eta = \xi$ or
$\eta = -\xi$. -/
theorem orthogonal_unitSphere_eq_iff (ξ η : sphere (0 : E) 1) :
    ((ℝ ∙ (ξ : E))ᗮ : AffineSubspace ℝ E) = ((ℝ ∙ (η : E))ᗮ : AffineSubspace ℝ E) ↔
      η = ξ ∨ η = -ξ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hspan : (ℝ ∙ (ξ : E)) = (ℝ ∙ (η : E)) := by
      simpa [Submodule.orthogonal_orthogonal] using
        congrArg Submodule.orthogonal (Submodule.toAffineSubspace_injective h)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_span_singleton_self (η : E))
    have hnorm : |c| = 1 := by
      simpa [norm_smul, norm_eq_of_mem_sphere] using (congrArg norm hc : ‖c • (ξ : E)‖ = ‖(η : E)‖)
    rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hc.symm))
    · exact Or.inr (Subtype.ext (by simpa using hc.symm))
  · rintro (rfl | rfl); · rfl
    · congr 1; ext x; simp [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_right]

section FiniteDimensionalHyperplane

variable [FiniteDimensional ℝ E]

/-- For every unit vector $\xi \in S^{n-1}$ in a nontrivial space $E$, the orthogonal complement
$(\mathbb{R} \cdot \xi)^\perp$ viewed as an affine subspace through $0$ is an affine hyperplane. -/
theorem isAffineHyperplane_orthogonal [Nontrivial E] (ξ : sphere (0 : E) 1) :
    IsAffineHyperplane ((ℝ ∙ (ξ : E))ᗮ : AffineSubspace ℝ E) :=
  ⟨⟨0, Submodule.zero_mem _⟩, Module.finrank_pos, by
    rw [Submodule.toAffineSubspace_direction]; exact finrank_orthogonal_unitSphere ξ⟩

/-- Every affine hyperplane through $p \in E$ equals $p +_v (\mathbb{R} \cdot \xi)^\perp$ for some
unit normal $\xi \in S^{n-1}$. -/
theorem IsAffineHyperplane.exists_unitNormal {H : AffineSubspace ℝ E}
    (hH : IsAffineHyperplane H) {p : E} (hp : p ∈ H) :
    ∃ ξ : sphere (0 : E) 1, H = p +ᵥ ((ℝ ∙ (ξ : E))ᗮ : AffineSubspace ℝ E) := by
  have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
  have horth_dim : Module.finrank ℝ H.directionᗮ = 1 := by have := hH.2.1; have := hH.2.2; omega
  have horth_ne : (H.directionᗮ : Submodule ℝ E) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at horth_dim; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let ξ : sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']⟩
  have hspan_eq : (ℝ ∙ (ξ : E)) = H.directionᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (H.directionᗮ.smul_mem _ hw_mem)
    · rw [finrank_span_singleton (fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere ξ), horth_dim]
  refine ⟨ξ, AffineSubspace.ext_of_direction_eq ?_ ⟨p, hp, ?_⟩⟩
  · rw [AffineSubspace.pointwise_vadd_direction, Submodule.toAffineSubspace_direction,
      hspan_eq, Submodule.orthogonal_orthogonal]
  · rw [AffineSubspace.coe_pointwise_vadd]; exact ⟨0, Submodule.zero_mem _, add_zero p⟩

end FiniteDimensionalHyperplane

variable [MeasurableSpace E] [BorelSpace E]

/-- **Grünbaum's set** $\mathcal{G}(K)$: the subset of $\mathrm{int}(K)$ consisting of points $p$
that are the $(n-1)$-dimensional centroid of at least $n + 1$ distinct affine hyperplane sections
of $K$ through $p$. -/
def grunbaumSet (K : Set E) : Set E :=
  {p ∈ interior K | ((Module.finrank ℝ E + 1 : ℕ) : ℕ∞) ≤
    {H : AffineSubspace ℝ E | IsAffineHyperplane H ∧ p ∈ H ∧
      sectionCentroid (Module.finrank ℝ E - 1) (K ∩ (H : Set E)) = p}.encard}

/-- Definitional unfolding of `grunbaumSet`. -/
theorem grunbaumSet_def (K : Set E) :
    grunbaumSet K = {p ∈ interior K | ((Module.finrank ℝ E + 1 : ℕ) : ℕ∞) ≤
      {H : AffineSubspace ℝ E | IsAffineHyperplane H ∧ p ∈ H ∧
        sectionCentroid (Module.finrank ℝ E - 1) (K ∩ (H : Set E)) = p}.encard} := by rfl

/-- Membership criterion for `grunbaumSet`. -/
@[simp, grind =]
theorem mem_grunbaumSet {K : Set E} {p : E} :
    p ∈ grunbaumSet K ↔ p ∈ interior K ∧ ((Module.finrank ℝ E + 1 : ℕ) : ℕ∞) ≤
      {H : AffineSubspace ℝ E | IsAffineHyperplane H ∧ p ∈ H ∧
        sectionCentroid (Module.finrank ℝ E - 1) (K ∩ (H : Set E)) = p}.encard := by
  exact Iff.rfl

section LoewnerCount

variable [FiniteDimensional ℝ E]

/-- The set of affine hyperplanes $H \subseteq E$ passing through the barycenter $c(K)$ of $K$
whose section $K \cap H$ has $(n-1)$-dimensional centroid equal to $c(K)$. -/
def loewnerHyperplanes (K : Set E) : Set (AffineSubspace ℝ E) :=
  {H : AffineSubspace ℝ E | IsAffineHyperplane H ∧ Convex.barycenter K ∈ H ∧
    sectionCentroid (Module.finrank ℝ E - 1) (K ∩ (H : Set E)) = Convex.barycenter K}

/-- Definitional unfolding of `loewnerHyperplanes`. -/
theorem loewnerHyperplanes_def (K : Set E) :
    loewnerHyperplanes K = {H : AffineSubspace ℝ E | IsAffineHyperplane H ∧
      Convex.barycenter K ∈ H ∧
      sectionCentroid (Module.finrank ℝ E - 1) (K ∩ (H : Set E)) = Convex.barycenter K} := by rfl

/-- Membership criterion for `loewnerHyperplanes`. -/
@[simp, grind =]
theorem mem_loewnerHyperplanes {K : Set E} {H : AffineSubspace ℝ E} :
    H ∈ loewnerHyperplanes K ↔ IsAffineHyperplane H ∧ Convex.barycenter K ∈ H ∧
      sectionCentroid (Module.finrank ℝ E - 1) (K ∩ (H : Set E)) = Convex.barycenter K := by
  exact Iff.rfl

/-- **Loewner's section-count functional** $\mu(K) \in \mathbb{N}_\infty$: the extended cardinality
of `loewnerHyperplanes K`. -/
noncomputable def loewnerSectionCount (K : Set E) : ℕ∞ := (loewnerHyperplanes K).encard

/-- Definitional unfolding of `loewnerSectionCount`. -/
theorem loewnerSectionCount_def (K : Set E) :
    loewnerSectionCount K = (loewnerHyperplanes K).encard := by rfl

/-- For an origin-barycenter set (`Convex.barycenter K = 0`) in a nontrivial space $E$, if the only
unit directions $\xi \in S^{n-1}$ with `sectionCentroid (n - 1) (hyperplaneSection ξ K) = 0` are a
single antipodal pair $\pm \xi_0$, then `loewnerHyperplanes K = {(ℝ ∙ ξ₀)ᗮ}` and hence
`loewnerSectionCount K = 1`. -/
theorem loewnerSectionCount_eq_one_of_unique_antipodal [Nontrivial E]
    {K : Set E} (hbary : Convex.barycenter K = 0) (ξ₀ : sphere (0 : E) 1)
    (hzero : sectionCentroid (Module.finrank ℝ E - 1) (Convex.hyperplaneSection (ξ₀ : E) K) = 0)
    (huniq : ∀ ξ : sphere (0 : E) 1,
      sectionCentroid (Module.finrank ℝ E - 1) (Convex.hyperplaneSection (ξ : E) K) = 0 →
        ξ = ξ₀ ∨ ξ = -ξ₀) :
    loewnerSectionCount K = 1 := by
  rw [loewnerSectionCount_def, Set.encard_eq_one]
  refine ⟨((ℝ ∙ (ξ₀ : E))ᗮ : AffineSubspace ℝ E), Set.ext fun H ↦ ?_⟩
  rw [mem_loewnerHyperplanes, Set.mem_singleton_iff, hbary]
  refine ⟨fun ⟨hH, h0H, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨isAffineHyperplane_orthogonal ξ₀,
    Submodule.zero_mem _, by simpa [Convex.hyperplaneSection_def] using hzero⟩⟩
  obtain ⟨ξ, rfl⟩ := hH.exists_unitNormal h0H; rw [zero_vadd] at hc ⊢
  exact (orthogonal_unitSphere_eq_iff ξ₀ ξ).mpr
    (huniq ξ (by simpa [Convex.hyperplaneSection_def] using hc)) |>.symm

end LoewnerCount

/-- **Loewner's minimum** $\mu(n) = \inf_K \mu(K) \in \mathbb{N}_\infty$ over all convex bodies
$K \subset \mathbb{R}^n$ with nonempty interior. -/
noncomputable def loewnerMin (n : ℕ) : ℕ∞ :=
  ⨅ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (_ : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty),
    loewnerSectionCount (K : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `loewnerMin`. -/
theorem loewnerMin_def (n : ℕ) :
    loewnerMin n = ⨅ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (_ : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty),
      loewnerSectionCount (K : Set (EuclideanSpace ℝ (Fin n))) := by rfl

/-- **Grünbaum's problem** in dimension $n$: is the centroid $c(K)$ of every convex body
$K \subset \mathbb{R}^n$ with nonempty interior the centroid of at least $n + 1$ distinct
$(n-1)$-dimensional sections of $K$ through $c(K)$? -/
def GrunbaumProblem (n : ℕ) : Prop :=
  ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
    (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      ((n + 1 : ℕ) : ℕ∞) ≤ loewnerSectionCount (K : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `GrunbaumProblem`. -/
theorem grunbaumProblem_def (n : ℕ) :
    GrunbaumProblem n ↔
      ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
          ((n + 1 : ℕ) : ℕ∞) ≤ loewnerSectionCount (K : Set (EuclideanSpace ℝ (Fin n))) := by
  exact Iff.rfl

/-- `GrunbaumProblem n` holds if and only if the barycenter $c(K)$ of every convex body
$K \subset \mathbb{R}^n$ with nonempty interior belongs to Grünbaum's set $\mathcal{G}(K)$. -/
theorem grunbaumProblem_iff_barycenter_mem_grunbaumSet (n : ℕ) :
    GrunbaumProblem n ↔
      ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
          Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))) ∈
            grunbaumSet (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [grunbaumProblem_def]
  refine forall₂_congr fun K hK_int ↦ ?_
  rw [mem_grunbaumSet, loewnerSectionCount_def, loewnerHyperplanes_def, finrank_euclideanSpace_fin]
  exact ⟨fun h ↦ ⟨barycenter_mem_interior K.isCompact K.convex hK_int, h⟩, fun h ↦ h.2⟩

/-- `GrunbaumProblem n` holds if and only if `((n + 1 : ℕ) : ℕ∞) ≤ loewnerMin n`. -/
theorem grunbaumProblem_iff_succ_le_loewnerMin (n : ℕ) :
    GrunbaumProblem n ↔ ((n + 1 : ℕ) : ℕ∞) ≤ loewnerMin n := by
  rw [grunbaumProblem_def, loewnerMin_def, le_iInf₂_iff]

end GrunbaumLoewnerDefs

end Papers.arxiv_2404_15188
