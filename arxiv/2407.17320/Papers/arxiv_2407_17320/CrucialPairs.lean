module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.SupportDuality
public import PaperLib.Geometry.Convex.PseudoCone.SphericalMap

/-!
# Smoothness, Strict Convexity Inside `int C`, and Crucial Pairs of Pseudo-Cones

Formalizes the boundary smoothness, strict convexity, crucial pairs (`[Sch24, Def. 4, Lemma 6]`),
and crucial dual map `crucialDualMap` ($f_K$) from the first half of Section 3 (`\label{sec3}`,
lines 215–220) of Rolf Schneider, *"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`).

## Main declarations

- `IsSmoothInside`, `isSmoothInside_def`, `isSmoothInside_iff`,
  `isSmoothInside_iff_disjoint_singularBoundary`,
  `IsSmoothInside.innerFrontier_subset_smooth_frontier`, `IsSmoothInside.eq_sphericalImageMap`.
- `IsStrictlyConvexInside`, `isStrictlyConvexInside_def`, `isStrictlyConvexInside_iff`,
  `isStrictlyConvexInside_iff_inter_eq_singleton`.
- `IsCrucialPair`, `isCrucialPair_def`, `isCrucialPair_iff`, `isCrucialPair_iff_mem_copolar`,
  `IsCrucialPair.ne_zero`, `IsCrucialPair.isPseudoOuterNormal`, `crucialDualMap`,
  `crucialDualMap_def`, `eq_crucialDualMap_of_isCrucialPair`.
- `isCrucialPair_crucialDualMap`, `exists_isCrucialPair_of_mem_innerFrontier`,
  `isCrucialPair_copolar_of_isCrucialPair`, `IsCrucialPair.xStar_mem_interior_polarCone`,
  `crucialDualMap_mem_innerFrontier_copolar`, `crucialDualMap_copolar_comp`,
  `eq_of_isCrucialPair_copolar_crucialDualMap`,
  `existsUnique_isPseudoOuterNormal_copolar_crucialDualMap`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- `\label{sec3}` (lines 215–220): `IsSmoothInside`, `IsStrictlyConvexInside`, `IsCrucialPair`,
  `isCrucialPair_copolar_of_isCrucialPair`, `IsCrucialPair.xStar_mem_interior_polarCone`,
  `crucialDualMap`, `crucialDualMap_mem_innerFrontier_copolar`, `crucialDualMap_copolar_comp`.

## Formalization Notes

At line 216, assuming `K` is smooth and strictly convex inside `interior C` does **not** imply
`copolar K` is strictly convex inside `interior (polarCone C)`, nor that `crucialDualMap K` maps
surjectively onto `innerFrontier (polarCone C) (copolar K)` (see `GaugeWitnesses.lean` and
`README.md#formalization-notes`). Left-involutivity
`crucialDualMap (copolar K) (crucialDualMap K x) = x` and
smoothness of `copolar K` along the image `crucialDualMap K '' innerFrontier C K` nevertheless
hold unconditionally (`crucialDualMap_copolar_comp`,
`existsUnique_isPseudoOuterNormal_copolar_crucialDualMap`).
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Smoothness, strict convexity inside `int C`, and crucial pairs -/

section CrucialPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A $C$-pseudo-cone `K` is **smooth inside `interior C`** if every point of `innerFrontier C K`
admits a unique outer unit normal. -/
@[expose] def IsSmoothInside (C : ProperCone ℝ E) (K : Set E) : Prop :=
  ∀ x ∈ innerFrontier C K, ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K x u.1

/-- Definitional unfolding of `IsSmoothInside`. -/
theorem isSmoothInside_def (C : ProperCone ℝ E) (K : Set E) :
    IsSmoothInside C K =
      ∀ x ∈ innerFrontier C K, ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K x u.1 := rfl

/-- Characterization of `IsSmoothInside C K`. -/
@[simp, grind =] theorem isSmoothInside_iff {C : ProperCone ℝ E} {K : Set E} :
    IsSmoothInside C K ↔
      ∀ x ∈ innerFrontier C K, ∃! u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K x u.1 :=
  Iff.rfl

/-- `IsSmoothInside C K` holds iff `innerFrontier C K` is disjoint from `singularBoundary K`. -/
theorem isSmoothInside_iff_disjoint_singularBoundary {C : ProperCone ℝ E} {K : Set E} :
    IsSmoothInside C K ↔ Disjoint (innerFrontier C K) (singularBoundary K) := by
  rw [Set.disjoint_left, isSmoothInside_iff]
  exact ⟨fun h x hx hsing ↦ hsing.2 (h x hx), fun h x hx ↦ by
    by_contra hnot; exact h hx ⟨hx.1, hnot⟩⟩

/-- When `IsSmoothInside C K` holds, `innerFrontier C K ⊆ frontier K \ singularBoundary K`. -/
theorem IsSmoothInside.innerFrontier_subset_smooth_frontier {C : ProperCone ℝ E} {K : Set E}
    (hSm : IsSmoothInside C K) : innerFrontier C K ⊆ frontier K \ singularBoundary K :=
  fun _ hx ↦ ⟨hx.1, fun hsing ↦
    Set.disjoint_left.mp (isSmoothInside_iff_disjoint_singularBoundary.mp hSm) hx hsing⟩

/-- Under `IsSmoothInside C K`, every outer unit normal at `x ∈ innerFrontier C K` equals
`sphericalImageMap K x`. -/
theorem IsSmoothInside.eq_sphericalImageMap [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hSm : IsSmoothInside C K) {x : E} (hx : x ∈ innerFrontier C K) {u : Metric.sphere (0 : E) 1}
    (hu : IsPseudoOuterNormal K x u.1) : u = sphericalImageMap K x :=
  eq_sphericalImageMap_of_isPseudoOuterNormal (hSm.innerFrontier_subset_smooth_frontier hx) hu

/-- A $C$-pseudo-cone `K` is **strictly convex inside `interior C`** if every
`x ∈ innerFrontier C K` has a supporting hyperplane meeting `K` solely at `{x}`. -/
@[expose] def IsStrictlyConvexInside (C : ProperCone ℝ E) (K : Set E) : Prop :=
  ∀ x ∈ innerFrontier C K,
    ∃ u : Metric.sphere (0 : E) 1,
      IsPseudoOuterNormal K x u.1 ∧ ∀ z ∈ K, ⟪z, u.1⟫ = ⟪x, u.1⟫ → z = x

/-- Definitional unfolding of `IsStrictlyConvexInside`. -/
theorem isStrictlyConvexInside_def (C : ProperCone ℝ E) (K : Set E) :
    IsStrictlyConvexInside C K =
      ∀ x ∈ innerFrontier C K, ∃ u : Metric.sphere (0 : E) 1,
        IsPseudoOuterNormal K x u.1 ∧ ∀ z ∈ K, ⟪z, u.1⟫ = ⟪x, u.1⟫ → z = x := rfl

/-- Characterization of `IsStrictlyConvexInside C K`. -/
@[simp, grind =] theorem isStrictlyConvexInside_iff {C : ProperCone ℝ E} {K : Set E} :
    IsStrictlyConvexInside C K ↔
      ∀ x ∈ innerFrontier C K, ∃ u : Metric.sphere (0 : E) 1,
        IsPseudoOuterNormal K x u.1 ∧ ∀ z ∈ K, ⟪z, u.1⟫ = ⟪x, u.1⟫ → z = x := Iff.rfl

/-- `(x, xStar)` is a **crucial pair** of `K` if `x ∈ frontier K`, `⟪x, xStar⟫ = -1`, and
`xStar` is an outer normal vector of `K` at `x`. -/
@[expose] def IsCrucialPair (K : Set E) (x xStar : E) : Prop :=
  x ∈ frontier K ∧ ⟪x, xStar⟫ = -1 ∧ ∀ z ∈ K, ⟪z - x, xStar⟫ ≤ 0

/-- Definitional unfolding of `IsCrucialPair`. -/
theorem isCrucialPair_def (K : Set E) (x xStar : E) :
    IsCrucialPair K x xStar =
      (x ∈ frontier K ∧ ⟪x, xStar⟫ = -1 ∧ ∀ z ∈ K, ⟪z - x, xStar⟫ ≤ 0) := rfl

/-- Characterization of `IsCrucialPair`. -/
@[simp, grind =] theorem isCrucialPair_iff {K : Set E} {x xStar : E} :
    IsCrucialPair K x xStar ↔ x ∈ frontier K ∧ ⟪x, xStar⟫ = -1 ∧ ∀ z ∈ K, ⟪z - x, xStar⟫ ≤ 0 :=
  Iff.rfl

/-- For `x ∈ frontier K`, `(x, xStar)` is a crucial pair iff `xStar ∈ copolar K` and
`⟪x, xStar⟫ = -1`. -/
theorem isCrucialPair_iff_mem_copolar {K : Set E} {x xStar : E} (hx : x ∈ frontier K) :
    IsCrucialPair K x xStar ↔ xStar ∈ copolar K ∧ ⟪x, xStar⟫ = -1 := by
  rw [isCrucialPair_iff, mem_copolar]
  refine ⟨fun ⟨_, hinner, hle⟩ ↦ ⟨fun z hz ↦ ?_, hinner⟩, fun ⟨hcop, hinner⟩ ↦ ⟨hx, hinner, ?_⟩⟩
  · have h1 := hle z hz; rw [inner_sub_left, real_inner_comm xStar z] at h1; linarith
  · intro z hz; rw [inner_sub_left, real_inner_comm xStar z, hinner]; linarith [hcop z hz]

/-- Under `IsCrucialPair K x xStar`, both `x` and `xStar` are nonzero. -/
theorem IsCrucialPair.ne_zero {K : Set E} {x xStar : E} (h : IsCrucialPair K x xStar) :
    x ≠ 0 ∧ xStar ≠ 0 :=
  ⟨fun hx ↦ by have h1 := h.2.1; simp [hx] at h1,
   fun hx ↦ by have h1 := h.2.1; simp [hx] at h1⟩

/-- The unit normalization `‖xStar‖⁻¹ • xStar` of a crucial-pair partner `xStar` is an outer unit
normal of `K` at `x`. -/
theorem IsCrucialPair.isPseudoOuterNormal {K : Set E} {x xStar : E}
    (h : IsCrucialPair K x xStar) : IsPseudoOuterNormal K x (‖xStar‖⁻¹ • xStar) := by
  have hxStar_ne : xStar ≠ 0 := h.ne_zero.2
  refine ⟨h.1, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg xStar)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxStar_ne)]
  · rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg xStar)) (h.2.2 z hz)

/-- The **crucial dual map** $f_K(x) = (-\langle x, \nu_K(x) \rangle)^{-1} \nu_K(x)$ associated
to `sphericalImageMap K x`. -/
@[expose] noncomputable def crucialDualMap [Nontrivial E] (K : Set E) (x : E) : E :=
  (-⟪x, (sphericalImageMap K x).1⟫)⁻¹ • (sphericalImageMap K x).1

/-- Definitional unfolding of `crucialDualMap`. -/
theorem crucialDualMap_def [Nontrivial E] (K : Set E) (x : E) :
    crucialDualMap K x = (-⟪x, (sphericalImageMap K x).1⟫)⁻¹ • (sphericalImageMap K x).1 := rfl

/-- Under `IsSmoothInside C K`, every crucial pair partner of `x ∈ innerFrontier C K` equals
`crucialDualMap K x`. -/
theorem eq_crucialDualMap_of_isCrucialPair [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hSm : IsSmoothInside C K) {x xStar : E} (hx : x ∈ innerFrontier C K)
    (h : IsCrucialPair K x xStar) : xStar = crucialDualMap K x := by
  have hxStar_ne : xStar ≠ 0 := h.ne_zero.2
  let u : Metric.sphere (0 : E) 1 :=
    ⟨‖xStar‖⁻¹ • xStar, mem_sphere_zero_iff_norm.mpr h.isPseudoOuterNormal.norm_eq_one⟩
  have hu_eq : u = sphericalImageMap K x := hSm.eq_sphericalImageMap hx h.isPseudoOuterNormal
  have hunit : (sphericalImageMap K x).1 = ‖xStar‖⁻¹ • xStar := by rw [← hu_eq]
  rw [crucialDualMap_def, hunit, real_inner_smul_right, h.2.1, mul_neg_one, neg_neg, inv_inv,
    smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxStar_ne), one_smul]

end CrucialPairs

section CrucialPairsFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Characterization of `IsStrictlyConvexInside C K` via
`pseudoSupportHyperplane K u.1 ∩ K = {x}`. -/
theorem isStrictlyConvexInside_iff_inter_eq_singleton
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    IsStrictlyConvexInside C K ↔
      ∀ x ∈ innerFrontier C K, ∃ u : Metric.sphere (0 : E) 1,
        IsPseudoOuterNormal K x u.1 ∧ pseudoSupportHyperplane K u.1 ∩ K = {x} := by
  refine forall₂_congr fun x _ ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  have hxK : x ∈ K := hu.mem hK.isClosed
  have hsup : ⟪x, u.1⟫ = pseudoSupportFun K u.1 := hu.eq_pseudoSupportFun hK
  constructor
  · intro h; ext z; simp only [Set.mem_inter_iff, mem_pseudoSupportHyperplane,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hzu, hzK⟩ ↦ h z hzK (hzu.trans hsup.symm),
      by rintro rfl; exact ⟨hsup, hxK⟩⟩
  · intro h z hzK hzu
    have hz_mem : z ∈ pseudoSupportHyperplane K u.1 ∩ K :=
      ⟨mem_pseudoSupportHyperplane.mpr (hzu.trans hsup), hzK⟩
    rwa [h, Set.mem_singleton_iff] at hz_mem

/-- Every point `x ∈ innerFrontier C K` belongs to a crucial pair `(x, crucialDualMap K x)` of
`K`. -/
theorem isCrucialPair_crucialDualMap [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K) {x : E}
    (hx : x ∈ innerFrontier C K) : IsCrucialPair K x (crucialDualMap K x) := by
  obtain ⟨u₀, hu₀⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed (hK.interior_nonempty hint)
    hx.1
  have hu_nor : IsPseudoOuterNormal K x (sphericalImageMap K x).1 :=
    isPseudoOuterNormal_sphericalImageMap
      ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀.norm_eq_one⟩, hu₀⟩
  have hu_ne : (sphericalImageMap K x).1 ≠ 0 := fun h0 ↦ by
    have h1 := hu_nor.norm_eq_one; simp [h0] at h1
  have hx_int : x ∈ interior (polarCone (polarCone C) : Set E) := by
    rw [polarCone_polarCone]; exact hx.2
  have hneg : ⟪x, (sphericalImageMap K x).1⟫ < 0 :=
    (interior_polarCone_iff (polarCone C) x).mp hx_int _ (hu_nor.mem_polarCone hK) hu_ne
  refine ⟨hx.1, ?_, fun z hz ↦ ?_⟩
  · rw [crucialDualMap_def, real_inner_smul_right]
    field_simp [(neg_pos.mpr hneg).ne', hneg.ne]
  · rw [crucialDualMap_def, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (neg_pos.mpr hneg).le)
      (hu_nor.inner_sub_le hz)

/-- Every point `x ∈ innerFrontier C K` belongs to at least one crucial pair of `K`. -/
theorem exists_isCrucialPair_of_mem_innerFrontier {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K) {x : E}
    (hx : x ∈ innerFrontier C K) : ∃ xStar : E, IsCrucialPair K x xStar := by
  have : Nontrivial E := let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩
  exact ⟨crucialDualMap K x, isCrucialPair_crucialDualMap hint hK hx⟩

/-- **Crucial-pair symmetry under copolarity**: for salient `C` and a $C$-pseudo-cone `K`, if
`(x, xStar)` is a crucial pair of `K`, then `(xStar, x)` is a crucial pair of `copolar K`. -/
theorem isCrucialPair_copolar_of_isCrucialPair {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E} (hK : IsCPseudoCone C K)
    {x xStar : E} (h : IsCrucialPair K x xStar) : IsCrucialPair (copolar K) xStar x := by
  have hxK : x ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure h.1
  have hcop : xStar ∈ copolar K := (isCrucialPair_iff_mem_copolar h.1).mp h |>.1
  have hinner : ⟪xStar, x⟫ = -1 := by rw [real_inner_comm]; exact h.2.1
  have hx_ne : x ≠ 0 := h.ne_zero.1
  have hxStar_fr : xStar ∈ frontier (copolar K) := by
    refine ⟨(isClosed_copolar K).closure_eq.symm ▸ hcop, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    set t : ℝ := δ / (2 * ‖x‖)
    have ht_pos : 0 < t := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hx_ne))
    have hmem : xStar + t • x ∈ copolar K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hx_ne)]
      exact half_lt_self hδ
    have hle := mem_copolar.mp hmem x hxK
    rw [inner_add_left, real_inner_smul_left, hinner, real_inner_self_eq_norm_sq] at hle
    have hpos_sq : 0 < t * ‖x‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
    linarith
  refine (isCrucialPair_iff_mem_copolar hxStar_fr).mpr ⟨?_, hinner⟩
  rw [copolar_copolar hsal hK]; exact hxK

/-- When `K` is smooth and strictly convex inside `interior C`, for any crucial pair `(x, xStar)`
of `K` with `x ∈ innerFrontier C K`, we have `xStar ∈ interior (polarCone C)`. -/
theorem IsCrucialPair.xStar_mem_interior_polarCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (hSm : IsSmoothInside C K) (hSc : IsStrictlyConvexInside C K)
    {x xStar : E} (hx : x ∈ innerFrontier C K) (h : IsCrucialPair K x xStar) :
    xStar ∈ interior (polarCone C : Set E) := by
  have : Nontrivial E := let ⟨y, hy⟩ := hK.nonempty; ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩
  have hxStar_P : xStar ∈ polarCone C := by
    have h1 := smul_smul (‖xStar‖) (‖xStar‖⁻¹) xStar
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h.ne_zero.2), one_smul] at h1
    exact h1 ▸ (polarCone C).smul_mem (h.isPseudoOuterNormal.mem_polarCone hK) (norm_nonneg xStar)
  rw [interior_polarCone_iff]
  intro y hy hy_ne
  refine lt_of_le_of_ne (mem_polarCone.mp hxStar_P y hy) fun heq ↦ ?_
  obtain ⟨u, hu_nor, hu_strict⟩ := hSc x hx
  let u_xStar : Metric.sphere (0 : E) 1 :=
    ⟨‖xStar‖⁻¹ • xStar, mem_sphere_zero_iff_norm.mpr h.isPseudoOuterNormal.norm_eq_one⟩
  have hu_eq : u = u_xStar :=
    (hSm.eq_sphericalImageMap hx hu_nor).trans
      (hSm.eq_sphericalImageMap hx h.isPseudoOuterNormal).symm
  have hxK : x ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure h.1
  have hxy_eq : ⟪x + y, u.1⟫ = ⟪x, u.1⟫ := by
    rw [hu_eq]; change ⟪x + y, ‖xStar‖⁻¹ • xStar⟫ = ⟪x, ‖xStar‖⁻¹ • xStar⟫
    rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm xStar y, heq]
    ring
  exact hy_ne (add_eq_left.mp (hu_strict (x + y) (hK.add_mem_of_mem_cone hxK hy) hxy_eq))

/-- When `K` is smooth and strictly convex inside `interior C`, `crucialDualMap K` maps
`innerFrontier C K` into `innerFrontier (polarCone C) (copolar K)`. -/
theorem crucialDualMap_mem_innerFrontier_copolar [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) (hSc : IsStrictlyConvexInside C K) {x : E}
    (hx : x ∈ innerFrontier C K) :
    crucialDualMap K x ∈ innerFrontier (polarCone C) (copolar K) :=
  have hc := isCrucialPair_crucialDualMap hint hK hx
  ⟨(isCrucialPair_copolar_of_isCrucialPair hsal hK hc).1,
    hc.xStar_mem_interior_polarCone hK hSm hSc hx⟩

/-- Every crucial pair partner of `crucialDualMap K x` in `copolar K` equals `x` when `K` is
smooth and strictly convex inside `interior C`. -/
theorem eq_of_isCrucialPair_copolar_crucialDualMap [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) (hSc : IsStrictlyConvexInside C K) {x y : E}
    (hx : x ∈ innerFrontier C K)
    (hy : IsCrucialPair (copolar K) (crucialDualMap K x) y) : y = x := by
  have hc := isCrucialPair_crucialDualMap hint hK hx
  have hKstar := isCPseudoCone_copolar hsal hK
  have hsal_star : ((polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient :=
    salient_polarCone_of_interior_nonempty hint
  have hy_back := isCrucialPair_copolar_of_isCrucialPair hsal_star hKstar hy
  rw [copolar_copolar hsal hK] at hy_back
  obtain ⟨u, hu_nor, hu_strict⟩ := hSc x hx
  let u_xStar : Metric.sphere (0 : E) 1 :=
    ⟨‖crucialDualMap K x‖⁻¹ • crucialDualMap K x,
      mem_sphere_zero_iff_norm.mpr hc.isPseudoOuterNormal.norm_eq_one⟩
  have hu_eq : u = u_xStar :=
    (hSm.eq_sphericalImageMap hx hu_nor).trans
      (hSm.eq_sphericalImageMap hx hc.isPseudoOuterNormal).symm
  have hyK : y ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hy_back.1
  have hyx : ⟪y, u.1⟫ = ⟪x, u.1⟫ := by
    rw [hu_eq]
    change ⟪y, ‖crucialDualMap K x‖⁻¹ • crucialDualMap K x⟫ =
      ⟪x, ‖crucialDualMap K x‖⁻¹ • crucialDualMap K x⟫
    rw [real_inner_smul_right, real_inner_smul_right, hy_back.2.1, hc.2.1]
  exact hu_strict y hyK hyx

/-- Left-involutivity of the crucial dual map: when `K` is smooth and strictly convex inside
`interior C`, `crucialDualMap (copolar K) (crucialDualMap K x) = x` for every
`x ∈ innerFrontier C K`. -/
theorem crucialDualMap_copolar_comp [Nontrivial E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) (hSc : IsStrictlyConvexInside C K) {x : E}
    (hx : x ∈ innerFrontier C K) :
    crucialDualMap (copolar K) (crucialDualMap K x) = x := by
  have hKstar := isCPseudoCone_copolar hsal hK
  have hhint_star : (interior (polarCone C : Set E)).Nonempty :=
    interior_polarCone_nonempty_of_salient hsal
  have hxStar_in := crucialDualMap_mem_innerFrontier_copolar hsal hint hK hSm hSc hx
  exact eq_of_isCrucialPair_copolar_crucialDualMap hsal hint hK hSm hSc hx
    (isCrucialPair_crucialDualMap hhint_star hKstar hxStar_in)

/-- Even without global strict convexity of `copolar K`, at every image point
`crucialDualMap K x` (`x ∈ innerFrontier C K`), `copolar K` has a unique outer unit normal,
namely `‖x‖⁻¹ • x`. -/
theorem existsUnique_isPseudoOuterNormal_copolar_crucialDualMap [Nontrivial E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (hSm : IsSmoothInside C K) (hSc : IsStrictlyConvexInside C K) {x : E}
    (hx : x ∈ innerFrontier C K) :
    ∃! u : Metric.sphere (0 : E) 1,
      IsPseudoOuterNormal (copolar K) (crucialDualMap K x) u.1 := by
  have hc := isCrucialPair_crucialDualMap hint hK hx
  have hc_star := isCrucialPair_copolar_of_isCrucialPair hsal hK hc
  have hx_ne : x ≠ 0 := hc.ne_zero.1
  let u₀ : Metric.sphere (0 : E) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr hc_star.isPseudoOuterNormal.norm_eq_one⟩
  refine ⟨u₀, hc_star.isPseudoOuterNormal, fun u hu ↦ ?_⟩
  have hKstar := isCPseudoCone_copolar hsal hK
  have hxStar_in := crucialDualMap_mem_innerFrontier_copolar hsal hint hK hSm hSc hx
  have hxStar_int :
      crucialDualMap K x ∈ interior (polarCone (polarCone (polarCone C)) : Set E) := by
    rw [polarCone_polarCone]; exact hxStar_in.2
  have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := hu.norm_eq_one; simp [h0] at h1
  have hneg : ⟪crucialDualMap K x, u.1⟫ < 0 :=
    (interior_polarCone_iff (polarCone (polarCone C)) (crucialDualMap K x)).mp hxStar_int u.1
      (hu.mem_polarCone hKstar) hu_ne
  let y : E := (-⟪crucialDualMap K x, u.1⟫)⁻¹ • u.1
  have hy_cp : IsCrucialPair (copolar K) (crucialDualMap K x) y := by
    refine ⟨hxStar_in.1, ?_, fun z hz ↦ ?_⟩
    · rw [real_inner_smul_right]; field_simp [(neg_pos.mpr hneg).ne', hneg.ne]
    · rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (neg_pos.mpr hneg).le)
        (hu.inner_sub_le hz)
  have hy_eq : y = x := eq_of_isCrucialPair_copolar_crucialDualMap hsal hint hK hSm hSc hx hy_cp
  have hnorm_y : ‖y‖ = (-⟪crucialDualMap K x, u.1⟫)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (neg_pos.mpr hneg).le),
      hu.norm_eq_one, mul_one]
  ext1
  change u.1 = ‖x‖⁻¹ • x
  rw [← hy_eq, hnorm_y, show y = (-⟪crucialDualMap K x, u.1⟫)⁻¹ • u.1 from rfl, smul_smul,
    inv_inv, mul_inv_cancel₀ (neg_pos.mpr hneg).ne', one_smul]

end CrucialPairsFiniteDim

end Papers.arxiv_2407_17320
