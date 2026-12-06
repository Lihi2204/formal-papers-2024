module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose,
   "Uniformization of intrinsic Gromov hyperbolic spaces", arXiv:2411.00906,
   https://arxiv.org/abs/2411.00906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Topology.MetricSpace.Length
public import TauCeti.Topology.MetricSpace.Arclength.Basic
public import PaperLib.Analysis.Quasiconformal.CurveFamily
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Geometry.Metric.MorseStability

import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Short Arcs, Tripod Lemma, and Roads in Intrinsic Gromov Hyperbolic Spaces

Curve-theoretic and coarse-geometric foundations of Allu and Jose, *Uniformization of intrinsic
Gromov hyperbolic spaces* (`arXiv:2411.00906v1`), formalized under standard Lean axioms:
arcs, arclength, Hausdorff-measure path-to-arc reduction, and arc-infimum characterizations of
intrinsic spaces; $h$-short arcs, unit-speed arclength parameterization, rough geodesics, and
bi-Lipschitz quasi-isometries; $h$-short triangles, Väisälä's tripod lemma, and Gromov-product
distance estimates; and $(\mu, h)$-roads to the Gromov boundary, rough rays, and concatenated
unit-speed rough quasi-geodesics.

## Main declarations

- `IsArc`, `arcLength`, `exists_isArc_eVariationOn_le`, `exists_isArc_arcLength_le`,
  `edist_eq_iInf_isArc`, `dist_eq_sInf_arcLength_isArc`.
- `IsShortArc`, `exists_isShortArc`, `exists_isShortArc_le_two_mul_dist`, `arcLengthParam`,
  `exists_affineSubcurve_of_arcLengthParam`, `IsRoughGeodesicArc`, `IsBiLipschitzQuasiIsometry`.
- `ShortTriangle`, `subdivLeftParam`, `subdivRightParam`, `subdivLeftPt`, `subdivRightPt`,
  `tripod_lemma`, `dist_sub_dist_ge_of_shortArc_subdiv`,
  `abs_dist_subdivLeftPt_sub_gromovProduct_le`.
- `IsRoad`, `IsRoadToBoundary`, `exists_isRoadToBoundary`, `exists_rough_isometry_ray_of_isRoad`,
  `exists_rough_quasiGeodesic_of_isRoad_pos`, `roadQuasiGeodesicConst`,
  `exists_rough_quasiGeodesic_of_isRoad`.

## Source correspondence

Citing `main.tex` (`arXiv:2411.00906v1`):
- §2.2 (lines 172–191) and Lemma 3.2 proof (lines 496–499): `IsArc`, `arcLength`,
  `exists_isArc_eVariationOn_le`, `exists_isArc_arcLength_le`, `edist_eq_iInf_isArc`,
  `dist_eq_sInf_arcLength_isArc`, `IsShortArc`, `exists_isShortArc`,
  `exists_isShortArc_le_two_mul_dist`, `arcLengthParam`,
  `IsShortArc.abs_sub_sub_le_dist_arcLengthParam`, `IsShortArc.dist_arcLengthParam_le_abs_sub`,
  `IsShortArc.isQuasiGeodesic_arcLengthParam`, `IsRoughGeodesicArc`,
  `IsShortArc.isRoughGeodesicArc`, `exists_isQuasiGeodesic_not_continuousOn_real`,
  `IsBiLipschitzQuasiIsometry`.
- §2.5, Definition 2.3 & Lemma 2.4 (lines 232–243):
  `ShortTriangle`, `exists_shortTriangle`, `subdivLeftParam`, `subdivRightParam`, `subdivLeftPt`,
  `subdivRightPt`, `tripod_dist_le_of_dist_eq`, `tripod_dist_le_of_arcLength_eq`, `tripod_lemma`,
  `tripod_dist_subdivLeftPt_le`.
- §2.5, Definition 2.6, Theorem 2.7, & rough-ray remark (lines 266–280): `IsRoad`,
  `IsRoad.isGromovSeq`, `IsRoadToBoundary`, `exists_isRoadToBoundary`,
  `exists_rough_isometry_ray_of_isRoad`.
- §2.5, Lemma 2.9 (lines 299–302): `dist_sub_dist_ge_of_shortArc_subdiv_sharp`,
  `dist_sub_dist_ge_of_shortArc_subdiv_param`, `dist_sub_dist_ge_of_shortArc_subdiv`.
- §3, Lemma 3.1 (lines 305–356) & eq. (3.5) (lines 467–495):
  `exists_rough_quasiGeodesic_of_isRoad_pos`, `roadQuasiGeodesicConst`,
  `exists_rough_quasiGeodesic_of_isRoad`, `IsRoadToBoundary.exists_rough_quasiGeodesic`,
  `curveELIntegral_affineSubcurve_of_hasUnitSpeedOn`, `abs_dist_subdivLeftPt_sub_gromovProduct_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2411_00906

/-! ### 1. Arcs, Arclength, Path-to-Arc Extraction, and Intrinsic Spaces -/

section ArcsAndLength

/-- Parameterized arc on $[0, 1]$ from $x$ to $y$: injective on $[0, 1]$ when $x \ne y$ and constant
equal to $x$ on $[0, 1]$ when $x = y$. -/
@[expose] def IsArc {X : Type*} [TopologicalSpace X] (α : ℝ → X) (x y : X) : Prop :=
  TauCeti.IsCurveJoining α x y ∧
    ((x ≠ y ∧ InjOn α (Icc 0 1)) ∨ (x = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, α t = x))

/-- Definitional equation for `IsArc`. -/
theorem isArc_def {X : Type*} [TopologicalSpace X] (α : ℝ → X) (x y : X) :
    IsArc α x y = (TauCeti.IsCurveJoining α x y ∧
      ((x ≠ y ∧ InjOn α (Icc 0 1)) ∨ (x = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, α t = x))) := rfl

/-- Logical characterization of `IsArc`. -/
@[simp, grind =] theorem isArc_iff {X : Type*} [TopologicalSpace X] {α : ℝ → X} {x y : X} :
    IsArc α x y ↔ TauCeti.IsCurveJoining α x y ∧
      ((x ≠ y ∧ InjOn α (Icc 0 1)) ∨ (x = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, α t = x)) := Iff.rfl

section TopologicalArc
variable {X : Type*} [TopologicalSpace X] {α β : ℝ → X} {x y : X}

/-- Underlying `TauCeti.IsCurveJoining` of an arc. -/
theorem IsArc.toIsCurveJoining (h : IsArc α x y) : TauCeti.IsCurveJoining α x y := h.1
/-- Continuity of an arc on $[0, 1]$. -/
theorem IsArc.continuousOn (h : IsArc α x y) : ContinuousOn α (Icc 0 1) := h.1.continuousOn
/-- Starting point $\alpha(0) = x$ of an arc. -/
theorem IsArc.source (h : IsArc α x y) : α 0 = x := h.1.source
/-- Ending point $\alpha(1) = y$ of an arc. -/
theorem IsArc.target (h : IsArc α x y) : α 1 = y := h.1.target
/-- An arc between distinct endpoints $x \ne y$ is injective on $[0, 1]$. -/
theorem IsArc.injOn_of_ne (h : IsArc α x y) (hne : x ≠ y) : InjOn α (Icc 0 1) :=
  h.2.elim And.right fun ⟨heq, _⟩ ↦ absurd heq hne
/-- An arc from $x$ to itself is constant equal to $x$ on $[0, 1]$. -/
theorem IsArc.apply_eq_of_eq (h : IsArc α x y) (heq : x = y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    α t = x :=
  h.2.elim (fun ⟨hne, _⟩ ↦ absurd heq hne) fun ⟨_, hconst⟩ ↦ hconst t ht

/-- Being an arc on $[0, 1]$ depends only on the values of the curve on $[0, 1]$. -/
theorem IsArc.congr (h : IsArc α x y) (heq : EqOn α β (Icc 0 1)) : IsArc β x y := by
  refine ⟨⟨h.continuousOn.congr heq.symm, (heq ⟨le_rfl, zero_le_one⟩).symm.trans h.source,
    (heq ⟨zero_le_one, le_rfl⟩).symm.trans h.target⟩, ?_⟩
  rcases h.2 with ⟨hne, hinj⟩ | ⟨rfl, hconst⟩
  · exact Or.inl ⟨hne, fun s hs t ht hst ↦ hinj hs ht ((heq hs).trans (hst.trans (heq ht).symm))⟩
  · exact Or.inr ⟨rfl, fun t ht ↦ (heq ht).symm.trans (hconst t ht)⟩

/-- The constant curve at $x$ is an arc from $x$ to $x$. -/
theorem IsArc.const (x : X) : IsArc (fun _ ↦ x) x x :=
  ⟨⟨continuousOn_const, rfl, rfl⟩, Or.inr ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- Reversing orientation via `Metric.affineSubcurve α 1 0` yields an arc from $y$ to $x$. -/
theorem IsArc.symm (h : IsArc α x y) : IsArc (Metric.affineSubcurve α 1 0) y x := by
  have hmaps : MapsTo (AffineMap.lineMap (k := ℝ) 1 0) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).mapsTo_lineMap ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨h.continuousOn.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hmaps,
    by simp [h.target], by simp [h.source]⟩, ?_⟩
  rcases h.2 with ⟨hne, hinj⟩ | ⟨rfl, hconst⟩
  · refine Or.inl ⟨hne.symm, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_⟩
    simp only [Metric.affineSubcurve_one_zero] at heq
    linarith [hinj ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
      ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ heq]
  · exact Or.inr ⟨rfl, fun t ht ↦ hconst _ (hmaps ht)⟩

/-- Every oriented affine subcurve ($0 \le s \le t \le 1$) of an arc is an arc. -/
theorem IsArc.affineSubcurve (h : IsArc α x y) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    IsArc (Metric.affineSubcurve α s t) (α s) (α t) := by
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.trans ht1⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hst, ht1⟩
  have hmaps : MapsTo (AffineMap.lineMap (k := ℝ) s t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).mapsTo_lineMap hs ht
  refine ⟨⟨h.continuousOn.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hmaps,
    by simp, by simp⟩, ?_⟩
  rcases h.2 with ⟨_, hinj⟩ | ⟨_, hconst⟩
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · exact Or.inr ⟨rfl, fun r _ ↦ by simp⟩
    · refine Or.inl ⟨fun heq ↦ hlt.ne (hinj hs ht heq), fun r₁ hr₁ r₂ hr₂ heq ↦ ?_⟩
      have hlin := hinj (hmaps hr₁) (hmaps hr₂) heq
      simp only [AffineMap.lineMap_apply_ring'] at hlin
      have hmul : (r₁ - r₂) * (t - s) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hlt.ne'))
  · exact Or.inr ⟨(hconst s hs).trans (hconst t ht).symm,
      fun r hr ↦ (hconst _ (hmaps hr)).trans (hconst s hs).symm⟩

/-- Every affine subcurve $\alpha_{[u, v]}$ ($u, v \in [0, 1]$) of an arc is an arc. -/
theorem IsArc.affineSubcurve_of_mem (h : IsArc α x y) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    IsArc (Metric.affineSubcurve α u v) (α u) (α v) := by
  rcases le_total u v with huv | hvu
  · exact h.affineSubcurve hu.1 huv hv.2
  · have hrev := (h.affineSubcurve hv.1 hvu hu.2).symm
    rwa [Metric.affineSubcurve_affineSubcurve, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero] at hrev

/-- In a Hausdorff space, the trace $\alpha([0, 1])$ of an arc with $x \ne y$ is homeomorphic to
$[0, 1]$. -/
theorem IsArc.nonempty_homeomorph_Icc_of_ne [T2Space X] (h : IsArc α x y) (hne : x ≠ y) :
    Nonempty (Icc (0 : ℝ) 1 ≃ₜ (α '' Icc 0 1)) := by
  let p : Path x y :=
    ⟨⟨(Icc (0 : ℝ) 1).domRestrict α, h.continuousOn.domRestrict⟩, h.source, h.target⟩
  have hp_inj : Function.Injective p := fun s t hst ↦ Subtype.ext (h.injOn_of_ne hne s.2 t.2 hst)
  have hrange : range p = α '' Icc 0 1 := by
    ext z; exact ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩
  exact ⟨(p.rangeHomeomorph hp_inj).trans (Homeomorph.setCongr hrange)⟩
end TopologicalArc

/-- Real-valued arclength $l(\gamma) := \mathrm{toReal}(\mathrm{eVariationOn}\,\gamma\,[0, 1])$. -/
@[expose] noncomputable def arcLength {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) : ℝ :=
  (eVariationOn γ (Icc 0 1)).toReal
/-- Definitional equation for `arcLength`. -/
theorem arcLength_def {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) :
    arcLength γ = (eVariationOn γ (Icc 0 1)).toReal := rfl

section PseudoEMetricLength
variable {X : Type*} [PseudoEMetricSpace X] {γ γ₁ γ₂ : ℝ → X}
/-- Arclength is always nonnegative. -/
theorem arcLength_nonneg (γ : ℝ → X) : 0 ≤ arcLength γ := ENNReal.toReal_nonneg
/-- Arclength depends only on the values of $\gamma$ on $[0, 1]$. -/
theorem arcLength_congr (heq : EqOn γ₁ γ₂ (Icc 0 1)) : arcLength γ₁ = arcLength γ₂ := by
  rw [arcLength_def, arcLength_def, eVariationOn.eq_of_eqOn heq]
/-- A constant curve has arclength $0$. -/
@[simp] theorem arcLength_const (x : X) : arcLength (fun _ : ℝ ↦ x) = 0 := by
  rw [arcLength_def, (eVariationOn.eq_zero_iff (fun _ : ℝ ↦ x)).mpr fun _ _ _ _ ↦ edist_self x,
    ENNReal.toReal_zero]
/-- `ENNReal.ofReal (arcLength γ) = eVariationOn γ (Icc 0 1)` under bounded variation. -/
theorem ofReal_arcLength_of_boundedVariationOn (hbv : BoundedVariationOn γ (Icc 0 1)) :
    ENNReal.ofReal (arcLength γ) = eVariationOn γ (Icc 0 1) := ENNReal.ofReal_toReal hbv
/-- For a rectifiable curve, `ENNReal.ofReal (arcLength γ) = eVariationOn γ (Set.Icc 0 1)`. -/
theorem ofReal_arcLength (hγ : Metric.IsRectifiableCurve γ) :
    ENNReal.ofReal (arcLength γ) = eVariationOn γ (Icc 0 1) := ENNReal.ofReal_toReal hγ.2
/-- Reversing orientation via `Metric.affineSubcurve γ 1 0` preserves `arcLength`. -/
@[simp, grind =] theorem arcLength_affineSubcurve_symm (γ : ℝ → X) :
    arcLength (Metric.affineSubcurve γ 1 0) = arcLength γ := by
  rw [arcLength_def, arcLength_def, Metric.eVariationOn_affineSubcurve_eq, uIcc_comm,
    uIcc_of_le zero_le_one]
/-- Subcurve arclength via cumulative variation between $\min(a, b)$ and $\max(a, b)$. -/
theorem arcLength_affineSubcurve_eq_variationOnFromTo_sub (hγ : Metric.IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    arcLength (Metric.affineSubcurve γ a b) =
      variationOnFromTo γ (Icc 0 1) 0 (max a b) - variationOnFromTo γ (Icc 0 1) 0 (min a b) :=
  hγ.toReal_eVariationOn_affineSubcurve_eq ha hb
/-- Additivity of `arcLength` across adjacent affine subcurves on $0 \le a \le b \le c \le 1$. -/
theorem arcLength_affineSubcurve_add (hγ : Metric.IsRectifiableCurve γ) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    arcLength (Metric.affineSubcurve γ a b) + arcLength (Metric.affineSubcurve γ b c) =
      arcLength (Metric.affineSubcurve γ a c) := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, (hab.trans hbc).trans hc⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hbc.trans hc⟩
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨ha.trans (hab.trans hbc), hc⟩
  rw [arcLength_affineSubcurve_eq_variationOnFromTo_sub hγ haI hbI,
    arcLength_affineSubcurve_eq_variationOnFromTo_sub hγ hbI hcI,
    arcLength_affineSubcurve_eq_variationOnFromTo_sub hγ haI hcI,
    max_eq_right hab, min_eq_left hab, max_eq_right hbc, min_eq_left hbc,
    max_eq_right (hab.trans hbc), min_eq_left (hab.trans hbc)]; ring
/-- Splitting a rectifiable curve at $b \in [0, 1]$ adds the subcurve arclengths. -/
theorem arcLength_split (hγ : Metric.IsRectifiableCurve γ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    arcLength (Metric.affineSubcurve γ 0 b) + arcLength (Metric.affineSubcurve γ b 1) =
      arcLength γ := by
  simpa only [Metric.affineSubcurve_zero_one] using
    arcLength_affineSubcurve_add hγ le_rfl hb.1 hb.2 le_rfl
end PseudoEMetricLength

/-- Endpoint distance is bounded above by the arclength of any rectifiable joining curve. -/
theorem dist_le_arcLength {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsCurveJoining γ x y) (hrect : Metric.IsRectifiableCurve γ) :
    dist x y ≤ arcLength γ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (arcLength_nonneg γ), ← edist_dist, ofReal_arcLength hrect]
  exact hγ.edist_le

/-- **Path-to-arc variation reduction**: every continuous curve $\gamma$ joining $x$ to $y$ in a
metric space contains an arc $\alpha$ inside $\gamma([0, 1])$ of no greater total variation. -/
theorem exists_isArc_eVariationOn_le {X : Type*} [MetricSpace X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsCurveJoining γ x y) :
    ∃ α : ℝ → X, IsArc α x y ∧ α '' Icc 0 1 ⊆ γ '' Icc 0 1 ∧
      eVariationOn α (Icc 0 1) ≤ eVariationOn γ (Icc 0 1) := by
  rcases eq_or_ne x y with rfl | hxy
  · refine ⟨fun _ ↦ x, IsArc.const x, fun _ ⟨_, _, h⟩ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩,
      hγ.source.trans h⟩, ?_⟩
    rw [(eVariationOn.eq_zero_iff (fun _ : ℝ ↦ x)).mpr fun _ _ _ _ ↦ edist_self x]; exact zero_le
  · let p : Path x y :=
      ⟨⟨(Icc (0 : ℝ) 1).domRestrict γ, hγ.continuousOn.domRestrict⟩, hγ.source, hγ.target⟩
    have hrange_p : range p = γ '' Icc 0 1 := by
      ext z; exact ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩
    obtain ⟨α₀, hα₀_inj, hα₀_sub⟩ := Path.exists_injective_of_ne hxy p
    have hα_join : TauCeti.IsCurveJoining α₀.extend x y := TauCeti.isCurveJoining_extend α₀
    have hα_inj : InjOn α₀.extend (Icc 0 1) := fun s hs t ht heq ↦ by
      rw [Path.extend_apply α₀ hs, Path.extend_apply α₀ ht] at heq
      exact congrArg Subtype.val (hα₀_inj heq)
    have hsub : α₀.extend '' Icc 0 1 ⊆ γ '' Icc 0 1 := by
      rw [α₀.image_extend_of_subset Subset.rfl, ← hrange_p]; exact hα₀_sub
    let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
    exact ⟨α₀.extend, ⟨hα_join, Or.inl ⟨hxy, hα_inj⟩⟩, hsub,
      (hα_join.continuousOn.eVariationOn_le_hausdorffMeasure_image
        (hα_inj.mono Ioo_subset_Icc_self)).trans
        ((measure_mono hsub).trans (eVariationOn.hausdorffMeasure_image_le γ (Icc 0 1)))⟩

/-- **Path-to-arc arclength bound**: every rectifiable continuous curve $\gamma$ joining $x$ to $y$
contains a rectifiable arc $\alpha$ inside $\gamma([0, 1])$ with $l(\alpha) \le l(\gamma)$. -/
theorem exists_isArc_arcLength_le {X : Type*} [MetricSpace X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsCurveJoining γ x y) (hbv : BoundedVariationOn γ (Icc 0 1)) :
    ∃ α : ℝ → X, IsArc α x y ∧ α '' Icc 0 1 ⊆ γ '' Icc 0 1 ∧
      Metric.IsRectifiableCurve α ∧ arcLength α ≤ arcLength γ := by
  obtain ⟨α, hα, hsub, hvar⟩ := exists_isArc_eVariationOn_le hγ
  exact ⟨α, hα, hsub, ⟨hα.continuousOn, ne_top_of_le_ne_top hbv hvar⟩,
    ENNReal.toReal_mono hbv hvar⟩

/-- In a length space, `edist x y` is the infimum of total variations over arcs joining $x$ to $y$.
-/
theorem edist_eq_iInf_isArc {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X] (x y : X) :
    edist x y = ⨅ (α : ℝ → X) (_ : IsArc α x y), eVariationOn α (Icc 0 1) := by
  refine le_antisymm (le_iInf₂ fun α hα ↦ hα.toIsCurveJoining.edist_le) ?_
  rw [TauCeti.IsLengthSpace.edist_eq_iInf x y]; refine le_iInf₂ fun γ hγ ↦ ?_
  obtain ⟨α, hα, -, hle⟩ := exists_isArc_eVariationOn_le hγ; exact (iInf₂_le α hα).trans hle

/-- In a length space, `dist x y` is the infimum of arclengths over rectifiable arcs joining $x$ to
$y$. -/
theorem dist_eq_sInf_arcLength_isArc {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    (x y : X) : dist x y =
      sInf {L : ℝ | ∃ α : ℝ → X, IsArc α x y ∧ Metric.IsRectifiableCurve α ∧ L = arcLength α} := by
  let S := {L : ℝ | ∃ α : ℝ → X, IsArc α x y ∧ Metric.IsRectifiableCurve α ∧ L = arcLength α}
  have hne : S.Nonempty := by
    obtain ⟨γ, hγ, hlt⟩ :=
      TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal (lt_add_one (dist x y))
    obtain ⟨α, hα, -, hrect, -⟩ :=
      exists_isArc_arcLength_le hγ (ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top))
    exact ⟨arcLength α, α, hα, hrect, rfl⟩
  have hlow : ∀ L ∈ S, dist x y ≤ L := by
    rintro _ ⟨α, hα, hrect, rfl⟩; exact dist_le_arcLength hα.toIsCurveJoining hrect
  refine le_antisymm (le_csInf hne hlow) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨γ, hγ, hlt⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
    (lt_add_of_pos_right (dist x y) hε)
  obtain ⟨α, hα, -, hrect, hlen⟩ :=
    exists_isArc_arcLength_le hγ (ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top))
  have hγ_le : arcLength γ ≤ dist x y + ε := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ dist x y + ε)] at hto
  exact (csInf_le ⟨dist x y, hlow⟩ ⟨α, hα, hrect, rfl⟩).trans (hlen.trans hγ_le)
end ArcsAndLength

/-! ### 2. Short Arcs, Arclength Parameterization, Rough Geodesics, and Quasi-Isometries -/

section ShortArcsAndArclengthParam

/-- For $h \ge 0$, an arc $\alpha$ from $x$ to $y$ is $h$-short if it is rectifiable and satisfies
$l(\alpha) \le \mathrm{dist}(x, y) + h$. -/
@[expose] def IsShortArc {X : Type*} [MetricSpace X] (h : ℝ) (α : ℝ → X) (x y : X) : Prop :=
  0 ≤ h ∧ IsArc α x y ∧ Metric.IsRectifiableCurve α ∧ arcLength α ≤ dist x y + h
/-- Definitional equation for `IsShortArc`. -/
theorem isShortArc_def {X : Type*} [MetricSpace X] (h : ℝ) (α : ℝ → X) (x y : X) :
    IsShortArc h α x y =
      (0 ≤ h ∧ IsArc α x y ∧ Metric.IsRectifiableCurve α ∧ arcLength α ≤ dist x y + h) := rfl
/-- Logical characterization of `IsShortArc`. -/
@[simp, grind =] theorem isShortArc_iff {X : Type*} [MetricSpace X] {h : ℝ} {α : ℝ → X} {x y : X} :
    IsShortArc h α x y ↔
      0 ≤ h ∧ IsArc α x y ∧ Metric.IsRectifiableCurve α ∧ arcLength α ≤ dist x y + h := Iff.rfl

section ShortArcAPI
variable {X : Type*} [MetricSpace X] {h h' : ℝ} {α : ℝ → X} {x y : X}
/-- Nonnegativity of $h$ for an $h$-short arc. -/
theorem IsShortArc.nonneg_param (H : IsShortArc h α x y) : 0 ≤ h := H.1
/-- Underlying `IsArc` of an $h$-short arc. -/
theorem IsShortArc.isArc (H : IsShortArc h α x y) : IsArc α x y := H.2.1
/-- Underlying `TauCeti.IsCurveJoining` of an $h$-short arc. -/
theorem IsShortArc.toIsCurveJoining (H : IsShortArc h α x y) : TauCeti.IsCurveJoining α x y :=
  H.isArc.toIsCurveJoining
/-- Rectifiability of an $h$-short arc on $[0, 1]$. -/
theorem IsShortArc.isRectifiableCurve (H : IsShortArc h α x y) : Metric.IsRectifiableCurve α :=
  H.2.2.1
/-- Arclength upper bound $l(\alpha) \le \mathrm{dist}(x, y) + h$ for an $h$-short arc. -/
theorem IsShortArc.arcLength_le (H : IsShortArc h α x y) : arcLength α ≤ dist x y + h := H.2.2.2
/-- Endpoint distance lower bound $\mathrm{dist}(x, y) \le l(\alpha)$ for an $h$-short arc. -/
theorem IsShortArc.dist_le_arcLength (H : IsShortArc h α x y) : dist x y ≤ arcLength α :=
  Papers.arxiv_2411_00906.dist_le_arcLength H.toIsCurveJoining H.isRectifiableCurve
/-- Monotonicity of `IsShortArc` in the parameter $h \le h'$. -/
theorem IsShortArc.mono (H : IsShortArc h α x y) (hh : h ≤ h') : IsShortArc h' α x y :=
  ⟨H.nonneg_param.trans hh, H.isArc, H.isRectifiableCurve, by linarith [H.arcLength_le]⟩
/-- For any $h \ge 0$, the constant curve at $x$ is an $h$-short arc from $x$ to $x$. -/
theorem IsShortArc.const (hh : 0 ≤ h) (x : X) : IsShortArc h (fun _ ↦ x) x x := by
  refine ⟨hh, IsArc.const x, ⟨continuousOn_const, ?_⟩, by simp [hh]⟩
  rw [BoundedVariationOn,
    (eVariationOn.eq_zero_iff (fun _ : ℝ ↦ x)).mpr fun _ _ _ _ ↦ edist_self x]
  exact ENNReal.zero_ne_top
/-- Reversing an $h$-short arc from $x$ to $y$ gives an $h$-short arc from $y$ to $x$. -/
theorem IsShortArc.symm (H : IsShortArc h α x y) :
    IsShortArc h (Metric.affineSubcurve α 1 0) y x :=
  ⟨H.nonneg_param, H.isArc.symm,
    H.isRectifiableCurve.affineSubcurve ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩,
    by rw [arcLength_affineSubcurve_symm, dist_comm]; exact H.arcLength_le⟩
/-- Every oriented affine subcurve ($0 \le u \le v \le 1$) of an $h$-short arc is $h$-short. -/
theorem IsShortArc.affineSubcurve (H : IsShortArc h α x y) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    IsShortArc h (Metric.affineSubcurve α u v) (α u) (α v) := by
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, huv.trans hv1⟩
  have hv : v ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans huv, hv1⟩
  refine ⟨H.nonneg_param, H.isArc.affineSubcurve hu0 huv hv1,
    H.isRectifiableCurve.affineSubcurve hu hv, ?_⟩
  have hsum : arcLength (Metric.affineSubcurve α 0 u) + arcLength (Metric.affineSubcurve α u v) +
      arcLength (Metric.affineSubcurve α v 1) = arcLength α := by
    rw [arcLength_affineSubcurve_add H.isRectifiableCurve le_rfl hu0 huv hv.2,
      arcLength_split H.isRectifiableCurve hv]
  have hd1 : dist x (α u) ≤ arcLength (Metric.affineSubcurve α 0 u) := by
    have h0 := Papers.arxiv_2411_00906.dist_le_arcLength
      (H.isArc.affineSubcurve le_rfl hu0 hu.2).toIsCurveJoining
      (H.isRectifiableCurve.affineSubcurve ⟨le_rfl, zero_le_one⟩ hu)
    rwa [H.isArc.source] at h0
  have hd2 : dist (α v) y ≤ arcLength (Metric.affineSubcurve α v 1) := by
    have h1 := Papers.arxiv_2411_00906.dist_le_arcLength
      (H.isArc.affineSubcurve hv.1 hv1 le_rfl).toIsCurveJoining
      (H.isRectifiableCurve.affineSubcurve hv ⟨zero_le_one, le_rfl⟩)
    rwa [H.isArc.target] at h1
  linarith [H.arcLength_le, dist_triangle4 x (α u) (α v) y]
/-- Every affine subcurve $\alpha_{[u, v]}$ ($u, v \in [0, 1]$) of an $h$-short arc is $h$-short. -/
theorem IsShortArc.affineSubcurve_of_mem (H : IsShortArc h α x y) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    IsShortArc h (Metric.affineSubcurve α u v) (α u) (α v) := by
  rcases le_total u v with huv | hvu
  · exact H.affineSubcurve hu.1 huv hv.2
  · have hrev := (H.affineSubcurve hv.1 hvu hu.2).symm
    rwa [Metric.affineSubcurve_affineSubcurve, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero] at hrev
end ShortArcAPI

/-- In any length space, for every $h > 0$ and $x, y \in X$, an $h$-short arc exists. -/
theorem exists_isShortArc {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X] {h : ℝ}
    (hh : 0 < h) (x y : X) : ∃ α : ℝ → X, IsShortArc h α x y := by
  obtain ⟨γ, hγ, hlt⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
    (lt_add_of_pos_right (dist x y) hh)
  obtain ⟨α, hα, -, hrect, hlen⟩ :=
    exists_isArc_arcLength_le hγ (ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top))
  have hγ_le : arcLength γ ≤ dist x y + h := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ dist x y + h)] at hto
  exact ⟨α, hh.le, hα, hrect, hlen.trans hγ_le⟩

/-- In any length space, for every $h > 0$ and $x, y \in X$, there exists an $h$-short arc $\alpha$
from $x$ to $y$ with $l(\alpha) \le 2\,\mathrm{dist}(x, y)$. -/
theorem exists_isShortArc_le_two_mul_dist {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    {h : ℝ} (hh : 0 < h) (x y : X) :
    ∃ α : ℝ → X, IsShortArc h α x y ∧ arcLength α ≤ 2 * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨fun _ ↦ x, IsShortArc.const hh.le x, by simp⟩
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    let r : ℝ := min (2 * dist x y) (dist x y + h)
    have hr : dist x y < r := lt_min (by linarith) (by linarith)
    obtain ⟨γ, hγ, hlt⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hr
    obtain ⟨α, hα, -, hrect, hlen⟩ :=
      exists_isArc_arcLength_le hγ (ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top))
    have hγ_le : arcLength γ ≤ r := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
      rwa [ENNReal.toReal_ofReal (dist_nonneg.trans hr.le)] at hto
    exact ⟨α, ⟨hh.le, hα, hrect, (hlen.trans hγ_le).trans (min_le_right _ _)⟩,
      (hlen.trans hγ_le).trans (min_le_left _ _)⟩

/-- Canonical unit-speed arclength parameterization $\tilde{\gamma} : \mathbb{R} \to X$ on
$[0, l(\gamma)]$ of $\gamma : \mathbb{R} \to X$. -/
@[expose] noncomputable def arcLengthParam {X : Type*} [MetricSpace X] (γ : ℝ → X) : ℝ → X :=
  naturalParameterization γ (Icc 0 1) 0
/-- Definitional equation for `arcLengthParam`. -/
theorem arcLengthParam_def {X : Type*} [MetricSpace X] (γ : ℝ → X) :
    arcLengthParam γ = naturalParameterization γ (Icc 0 1) 0 := rfl

section ArclengthParamAPI
variable {X : Type*} [MetricSpace X] {γ α : ℝ → X} {x y : X}
/-- Evaluating `arcLengthParam γ` at $V_{[0, t]}(\gamma)$ ($t \in [0, 1]$) recovers $\gamma(t)$. -/
theorem arcLengthParam_variationOnFromTo (hγ : Metric.IsRectifiableCurve γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : arcLengthParam γ (variationOnFromTo γ (Icc 0 1) 0 t) = γ t :=
  hγ.naturalParameterization_variationOnFromTo ht
/-- At arclength $0$, `arcLengthParam γ` evaluates to $\gamma(0)$. -/
theorem arcLengthParam_zero_eq (hγ : Metric.IsRectifiableCurve γ) : arcLengthParam γ 0 = γ 0 :=
  hγ.2.locallyBoundedVariationOn.naturalParameterization_zero ⟨le_rfl, zero_le_one⟩
/-- At arclength $0$, `arcLengthParam γ` of a rectifiable curve from $x$ to $y$ equals $x$. -/
theorem arcLengthParam_zero (hγ : TauCeti.IsCurveJoining γ x y)
    (hbv : Metric.IsRectifiableCurve γ) : arcLengthParam γ 0 = x :=
  (arcLengthParam_zero_eq hbv).trans hγ.source
/-- At `arcLength γ`, `arcLengthParam γ` evaluates to $\gamma(1)$. -/
theorem arcLengthParam_arcLength_eq (hγ : Metric.IsRectifiableCurve γ) :
    arcLengthParam γ (arcLength γ) = γ 1 :=
  hγ.2.naturalParameterization_toReal_eVariationOn zero_le_one
/-- At `arcLength γ`, `arcLengthParam γ` of a rectifiable curve from $x$ to $y$ equals $y$. -/
theorem arcLengthParam_arcLength (hγ : TauCeti.IsCurveJoining γ x y)
    (hbv : Metric.IsRectifiableCurve γ) : arcLengthParam γ (arcLength γ) = y :=
  (arcLengthParam_arcLength_eq hbv).trans hγ.target
/-- `arcLengthParam γ` has unit speed on $[0, \mathrm{arcLength}(\gamma)]$. -/
theorem hasUnitSpeedOn_arcLengthParam (hγ : Metric.IsRectifiableCurve γ) :
    HasUnitSpeedOn (arcLengthParam γ) (Icc 0 (arcLength γ)) :=
  hγ.hasUnitSpeedOn_naturalParameterization
/-- `arcLengthParam γ` is $1$-Lipschitz on $[0, \mathrm{arcLength}(\gamma)]$. -/
theorem lipschitzOnWith_arcLengthParam (hγ : Metric.IsRectifiableCurve γ) :
    LipschitzOnWith 1 (arcLengthParam γ) (Icc 0 (arcLength γ)) :=
  hγ.lipschitzOnWith_naturalParameterization
/-- Pointwise $1$-Lipschitz bound for `arcLengthParam γ` on $[0, \mathrm{arcLength}(\gamma)]$. -/
theorem dist_arcLengthParam_le (hγ : Metric.IsRectifiableCurve γ) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength γ)) (ht : t ∈ Icc 0 (arcLength γ)) :
    dist (arcLengthParam γ s) (arcLengthParam γ t) ≤ |s - t| := by
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
    (lipschitzOnWith_arcLengthParam hγ).dist_le_mul s hs t ht
/-- `arcLengthParam γ` is continuous on $[0, \mathrm{arcLength}(\gamma)]$. -/
theorem continuousOn_arcLengthParam (hγ : Metric.IsRectifiableCurve γ) :
    ContinuousOn (arcLengthParam γ) (Icc 0 (arcLength γ)) :=
  (lipschitzOnWith_arcLengthParam hγ).continuousOn
/-- `arcLengthParam γ` maps $[0, \mathrm{arcLength}(\gamma)]$ onto $\gamma([0, 1])$. -/
theorem image_arcLengthParam_Icc (hγ : Metric.IsRectifiableCurve γ) :
    arcLengthParam γ '' Icc 0 (arcLength γ) = γ '' Icc 0 1 :=
  hγ.2.image_naturalParameterization_Icc hγ.1 zero_le_one
/-- For every rectifiable arc $\alpha$, `arcLengthParam α` is injective on $[0, l(\alpha)]$. -/
theorem IsArc.injOn_arcLengthParam (hα : IsArc α x y) (hrect : Metric.IsRectifiableCurve α) :
    InjOn (arcLengthParam α) (Icc 0 (arcLength α)) := by
  rcases hα.2 with ⟨_, hinj⟩ | ⟨_, hconst⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨t₁, ht₁, rfl⟩ : s₁ ∈ variationOnFromTo α (Icc 0 1) 0 '' Icc 0 1 :=
      hrect.image_variationOnFromTo_Icc.symm ▸ hs₁
    obtain ⟨t₂, ht₂, rfl⟩ : s₂ ∈ variationOnFromTo α (Icc 0 1) 0 '' Icc 0 1 :=
      hrect.image_variationOnFromTo_Icc.symm ▸ hs₂
    rw [arcLengthParam_variationOnFromTo hrect ht₁,
      arcLengthParam_variationOnFromTo hrect ht₂] at heq
    rw [hinj ht₁ ht₂ heq]
  · have hlen : arcLength α = 0 :=
      (arcLength_congr (γ₂ := fun _ ↦ x) hconst).trans (arcLength_const x)
    rw [hlen, Icc_self]; exact injOn_singleton _ _
/-- Reversing orientation reverses `arcLengthParam` via $s \mapsto l(\gamma) - s$. -/
theorem arcLengthParam_affineSubcurve_symm (hγ : Metric.IsRectifiableCurve γ) {s : ℝ}
    (hs : s ∈ Icc 0 (arcLength γ)) :
    arcLengthParam (Metric.affineSubcurve γ 1 0) s = arcLengthParam γ (arcLength γ - s) :=
  hγ.2.eqOn_naturalParameterization_comp_of_antitoneOn hγ.1
    (φ := AffineMap.lineMap (k := ℝ) 1 0) zero_le_one
    (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
    (fun _ _ _ _ hxy ↦ by simp only [AffineMap.lineMap_apply_ring']; nlinarith)
    (by simp) (by simp) hs
/-- Arclength parameterization of $\gamma_{[u, v]}$ ($0 \le u \le v \le 1$) shifts by
$V_{[0, u]}(\gamma)$. -/
theorem arcLengthParam_affineSubcurve (hγ : Metric.IsRectifiableCurve γ) {u v r : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (hr : r ∈ Icc 0 (arcLength (Metric.affineSubcurve γ u v))) :
    arcLengthParam (Metric.affineSubcurve γ u v) r =
      arcLengthParam γ (variationOnFromTo γ (Icc 0 1) 0 u + r) := by
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, huv.trans hv1⟩
  have hsub : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu0 hv1
  have hbv : BoundedVariationOn γ (Icc u v) := ne_top_of_le_ne_top hγ.2 (eVariationOn.mono γ hsub)
  have hcont : ContinuousOn γ (Icc u v) := hγ.1.mono hsub
  have hlen : arcLength (Metric.affineSubcurve γ u v) = (eVariationOn γ (Icc u v)).toReal := by
    rw [arcLength_def, Metric.eVariationOn_affineSubcurve_eq, uIcc_of_le huv]
  have hr' : r ∈ Icc 0 (eVariationOn γ (Icc u v)).toReal := hlen ▸ hr
  have hcomp := hbv.eqOn_naturalParameterization_comp_of_monotoneOn hcont
    (φ := AffineMap.lineMap (k := ℝ) u v) zero_le_one
    (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
    (fun _ _ _ _ hxy ↦ by simp only [AffineMap.lineMap_apply_ring']; nlinarith)
    (by simp) (by simp) hr'
  change naturalParameterization (γ ∘ AffineMap.lineMap (k := ℝ) u v) (Icc 0 1) 0 r = _
  rw [hcomp]
  obtain ⟨t, ht, rfl⟩ : r ∈ variationOnFromTo γ (Icc u v) u '' Icc u v :=
    (hbv.image_variationOnFromTo_Icc hcont huv).symm ▸ hr'
  have hadd : variationOnFromTo γ (Icc 0 1) 0 u + variationOnFromTo γ (Icc u v) u t =
      variationOnFromTo γ (Icc 0 1) 0 t := by
    rw [variationOnFromTo.eq_of_le _ _ ht.1,
      inter_eq_self_of_subset_right (Icc_subset_Icc_right ht.2),
      ← inter_eq_self_of_subset_right (s := Icc 0 1) ((Icc_subset_Icc_right ht.2).trans hsub),
      ← variationOnFromTo.eq_of_le _ _ ht.1,
      variationOnFromTo.add hγ.2.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩ hu (hsub ht)]
  rw [hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ⟨le_rfl, huv⟩ ht,
    hadd, arcLengthParam_variationOnFromTo hγ (hsub ht)]
/-- Extended-real line integral formula along `arcLengthParam γ`. -/
theorem curveELIntegral_eq_lintegral_arcLengthParam (hγ : Metric.IsRectifiableCurve γ)
    (ρ : X → ℝ≥0∞) : MeasureTheory.curveELIntegral ρ γ =
      ∫⁻ s in Icc 0 (arcLength γ), ρ (arcLengthParam γ s) := hγ.curveELIntegral_eq ρ
/-- Real-density line integral formula along `arcLengthParam γ`. -/
theorem curveLIntegral_eq_lintegral_arcLengthParam (hγ : Metric.IsRectifiableCurve γ)
    (ρ : X → ℝ) : MeasureTheory.curveLIntegral ρ γ =
      ∫⁻ s in Icc 0 (arcLength γ), ENNReal.ofReal (ρ (arcLengthParam γ s)) :=
  (MeasureTheory.curveLIntegral_apply ρ γ).trans (curveELIntegral_eq_lintegral_arcLengthParam hγ _)
/-- Existence of ordered curve parameters $0 \le u \le v \le 1$ realizing arclength parameters
$0 \le s \le t \le l(\alpha)$ together with endpoint, length, and line-integral identities. -/
theorem exists_affineSubcurve_of_arcLengthParam (hα : Metric.IsRectifiableCurve α) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htL : t ≤ arcLength α) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      u ≤ v ∧ variationOnFromTo α (Icc 0 1) 0 u = s ∧ variationOnFromTo α (Icc 0 1) 0 v = t ∧
      α u = arcLengthParam α s ∧ α v = arcLengthParam α t ∧
      arcLength (Metric.affineSubcurve α u v) = t - s ∧
      ∀ ρ : X → ℝ≥0∞, MeasureTheory.curveELIntegral ρ (Metric.affineSubcurve α u v) =
        ∫⁻ r in Icc s t, ρ (arcLengthParam α r) := by
  obtain ⟨v, hv, hfv⟩ : t ∈ variationOnFromTo α (Icc 0 1) 0 '' Icc 0 1 :=
    hα.image_variationOnFromTo_Icc.symm ▸ ⟨hs0.trans hst, htL⟩
  have himg_u : variationOnFromTo α (Icc 0 1) 0 '' Icc 0 v = Icc 0 t := by
    rw [(hα.continuousOn_variationOnFromTo.mono (Icc_subset_Icc_right hv.2)).image_Icc_of_monotoneOn
      hv.1 (hα.monotoneOn_variationOnFromTo.mono (Icc_subset_Icc_right hv.2)),
      variationOnFromTo.self, hfv]
  obtain ⟨u, hu0v, hfu⟩ : s ∈ variationOnFromTo α (Icc 0 1) 0 '' Icc 0 v := himg_u.symm ▸ ⟨hs0, hst⟩
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨hu0v.1, hu0v.2.trans hv.2⟩
  refine ⟨u, hu, v, hv, hu0v.2, hfu, hfv,
    (arcLengthParam_variationOnFromTo hα hu).symm.trans (congrArg (arcLengthParam α) hfu),
    (arcLengthParam_variationOnFromTo hα hv).symm.trans (congrArg (arcLengthParam α) hfv), ?_, ?_⟩
  · rw [arcLength_affineSubcurve_eq_variationOnFromTo_sub hα hu hv,
      max_eq_right hu0v.2, min_eq_left hu0v.2, hfv, hfu]
  · intro ρ
    rw [hα.curveELIntegral_affineSubcurve_eq ρ hu hv, max_eq_right hu0v.2, min_eq_left hu0v.2,
      hfu, hfv]; rfl
/-- Extracting an $h$-short subarc of an $h$-short arc $\alpha$ between arclength parameters
$0 \le s \le t \le l(\alpha)$, preserving shifted `arcLengthParam` and line integrals. -/
theorem IsShortArc.exists_subarc_of_arcLengthParam {h : ℝ} (H : IsShortArc h α x y) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htL : t ≤ arcLength α) :
    ∃ β : ℝ → X, IsShortArc h β (arcLengthParam α s) (arcLengthParam α t) ∧
      β '' Icc 0 1 ⊆ α '' Icc 0 1 ∧ arcLength β = t - s ∧
      (∀ r ∈ Icc 0 (t - s), arcLengthParam β r = arcLengthParam α (s + r)) ∧
      (∀ ρ : X → ℝ≥0∞,
        MeasureTheory.curveELIntegral ρ β = ∫⁻ r in Icc s t, ρ (arcLengthParam α r)) := by
  obtain ⟨u, hu, v, hv, huv, hfu, -, hαu, hαv, hlen, hint⟩ :=
    exists_affineSubcurve_of_arcLengthParam H.isRectifiableCurve hs0 hst htL
  refine ⟨Metric.affineSubcurve α u v, hαu ▸ hαv ▸ H.affineSubcurve hu.1 huv hv.2, ?_, hlen, ?_,
    hint⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨AffineMap.lineMap (k := ℝ) u v r, (convex_Icc (0 : ℝ) 1).lineMap_mem hu hv hr, rfl⟩
  · intro r hr
    rw [arcLengthParam_affineSubcurve H.isRectifiableCurve hu.1 huv hv.2 (hlen ▸ hr), hfu]
end ArclengthParamAPI

section RoughGeodesicsAndQuasiIsometries
variable {X : Type*} [MetricSpace X] {h : ℝ} {α : ℝ → X} {x y : X}
/-- Upper arclength-parameter distance bound $|\tilde{\alpha}(s) - \tilde{\alpha}(t)| \le |s - t|$.
-/
theorem IsShortArc.dist_arcLengthParam_le_abs_sub (H : IsShortArc h α x y) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength α)) (ht : t ∈ Icc 0 (arcLength α)) :
    dist (arcLengthParam α s) (arcLengthParam α t) ≤ |s - t| :=
  dist_arcLengthParam_le H.isRectifiableCurve hs ht
/-- Distance from the starting point $x$ to $\tilde{\alpha}(s)$ is at most $s$. -/
theorem IsShortArc.dist_source_arcLengthParam_le (H : IsShortArc h α x y) {s : ℝ}
    (hs : s ∈ Icc 0 (arcLength α)) : dist x (arcLengthParam α s) ≤ s := by
  have hd := H.dist_arcLengthParam_le_abs_sub ⟨le_rfl, arcLength_nonneg α⟩ hs
  rw [arcLengthParam_zero H.toIsCurveJoining H.isRectifiableCurve, zero_sub, abs_neg,
    abs_of_nonneg hs.1] at hd; exact hd
/-- Distance from $\tilde{\alpha}(s)$ to the ending point $y$ is at most $l(\alpha) - s$. -/
theorem IsShortArc.dist_arcLengthParam_target_le (H : IsShortArc h α x y) {s : ℝ}
    (hs : s ∈ Icc 0 (arcLength α)) : dist (arcLengthParam α s) y ≤ arcLength α - s := by
  have hd := H.dist_arcLengthParam_le_abs_sub hs ⟨arcLength_nonneg α, le_rfl⟩
  rw [arcLengthParam_arcLength H.toIsCurveJoining H.isRectifiableCurve, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hs.2)] at hd; exact hd
/-- Lower rough-geodesic bound $|s - t| - h \le |\tilde{\alpha}(s) - \tilde{\alpha}(t)|$. -/
theorem IsShortArc.abs_sub_sub_le_dist_arcLengthParam (H : IsShortArc h α x y) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength α)) (ht : t ∈ Icc 0 (arcLength α)) :
    |s - t| - h ≤ dist (arcLengthParam α s) (arcLengthParam α t) := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, dist_comm]; exact this ht hs (le_of_not_ge hst)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  linarith [H.arcLength_le, H.dist_source_arcLengthParam_le hs, H.dist_arcLengthParam_target_le ht,
    dist_triangle4 x (arcLengthParam α s) (arcLengthParam α t) y]
/-- Lower bound $s - h \le \mathrm{dist}(x, \tilde{\alpha}(s))$ along an $h$-short arc. -/
theorem IsShortArc.sub_le_dist_source_arcLengthParam (H : IsShortArc h α x y) {s : ℝ}
    (hs : s ∈ Icc 0 (arcLength α)) : s - h ≤ dist x (arcLengthParam α s) := by
  have hd := H.abs_sub_sub_le_dist_arcLengthParam ⟨le_rfl, arcLength_nonneg α⟩ hs
  rw [arcLengthParam_zero H.toIsCurveJoining H.isRectifiableCurve, zero_sub, abs_neg,
    abs_of_nonneg hs.1] at hd; exact hd
/-- Lower bound $l(\alpha) - s - h \le \mathrm{dist}(\tilde{\alpha}(s), y)$ along an $h$-short arc.
-/
theorem IsShortArc.sub_le_dist_arcLengthParam_target (H : IsShortArc h α x y) {s : ℝ}
    (hs : s ∈ Icc 0 (arcLength α)) : arcLength α - s - h ≤ dist (arcLengthParam α s) y := by
  have hd := H.abs_sub_sub_le_dist_arcLengthParam hs ⟨arcLength_nonneg α, le_rfl⟩
  rw [arcLengthParam_arcLength H.toIsCurveJoining H.isRectifiableCurve, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hs.2)] at hd; exact hd
/-- The arclength parameterization of an $h$-short arc is a $(1, h)$-quasi-geodesic. -/
theorem IsShortArc.isQuasiGeodesic_arcLengthParam (H : IsShortArc h α x y) :
    Metric.IsQuasiGeodesic 1 h (arcLengthParam α) 0 (arcLength α) := by
  refine ⟨arcLength_nonneg α, le_rfl, H.nonneg_param, fun s hs t ht ↦ ⟨?_, ?_⟩⟩
  · simpa using H.abs_sub_sub_le_dist_arcLengthParam hs ht
  · linarith [H.dist_arcLengthParam_le_abs_sub hs ht, H.nonneg_param]

/-- A map $\gamma : \mathbb{R} \to Y$ is a $k$-rough geodesic arc on $[a, b]$ if it is continuous
and injective on $[a, b]$ and satisfies `Metric.IsQuasiGeodesic 1 k γ a b`. -/
@[expose]
def IsRoughGeodesicArc {Y : Type*} [PseudoMetricSpace Y] (k : ℝ) (γ : ℝ → Y) (a b : ℝ) : Prop :=
  ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧ Metric.IsQuasiGeodesic 1 k γ a b
/-- Definitional equation for `IsRoughGeodesicArc`. -/
theorem isRoughGeodesicArc_def {Y : Type*} [PseudoMetricSpace Y] (k : ℝ) (γ : ℝ → Y) (a b : ℝ) :
    IsRoughGeodesicArc k γ a b =
      (ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧ Metric.IsQuasiGeodesic 1 k γ a b) := rfl
/-- Logical characterization of `IsRoughGeodesicArc`. -/
@[simp, grind =] theorem isRoughGeodesicArc_iff {Y : Type*} [PseudoMetricSpace Y] {k : ℝ}
    {γ : ℝ → Y} {a b : ℝ} : IsRoughGeodesicArc k γ a b ↔
      ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧ Metric.IsQuasiGeodesic 1 k γ a b := Iff.rfl

/-- Every $h$-short arc is, in its arclength parameterization on $[0, \mathrm{arcLength}(\alpha)]$,
an $h$-rough geodesic arc. -/
theorem IsShortArc.isRoughGeodesicArc (H : IsShortArc h α x y) :
    IsRoughGeodesicArc h (arcLengthParam α) 0 (arcLength α) :=
  ⟨continuousOn_arcLengthParam H.isRectifiableCurve,
    H.isArc.injOn_arcLengthParam H.isRectifiableCurve, H.isQuasiGeodesic_arcLengthParam⟩

/-- Concrete witness on $\mathbb{R}$ confirming that a $(1, 1)$-rough geodesic segment
(`Metric.IsQuasiGeodesic 1 1 γ 0 1`) need not be continuous on $[0, 1]$. -/
theorem exists_isQuasiGeodesic_not_continuousOn_real :
    ∃ γ : ℝ → ℝ, Metric.IsQuasiGeodesic 1 1 γ 0 1 ∧ ¬ ContinuousOn γ (Icc (0 : ℝ) 1) := by
  let γ : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 0 else 1
  refine ⟨γ, ⟨zero_le_one, le_rfl, zero_le_one, fun s hs t ht ↦ ?_⟩, fun hcont ↦ ?_⟩
  · rcases hs with ⟨hs0, hs1⟩; rcases ht with ⟨ht0, ht1⟩
    have habs : |s - t| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hd_le : dist (γ s) (γ t) ≤ 1 := by dsimp only [γ]; split_ifs <;> norm_num
    exact ⟨by linarith [@dist_nonneg ℝ _ (γ s) (γ t)], by linarith [abs_nonneg (s - t)]⟩
  · obtain ⟨t, _, ht⟩ : (1 / 2 : ℝ) ∈ γ '' Icc 0 1 :=
      intermediate_value_Icc zero_le_one hcont ⟨by norm_num [γ], by norm_num [γ]⟩
    dsimp only [γ] at ht; split_ifs at ht <;> norm_num at ht
end RoughGeodesicsAndQuasiIsometries

/-- Bi-Lipschitz $A$-quasi-isometry ($A \ge 1$):
$\mathrm{dist}(x, y) / A \le \mathrm{dist}(f(x), f(y)) \le A\,\mathrm{dist}(x, y)$ for all
$x, y \in X$. -/
@[expose] def IsBiLipschitzQuasiIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (A : ℝ) (f : X → Y) : Prop :=
  1 ≤ A ∧ ∀ x y : X, dist x y / A ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ A * dist x y
/-- Definitional equation for `IsBiLipschitzQuasiIsometry`. -/
theorem isBiLipschitzQuasiIsometry_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (A : ℝ) (f : X → Y) : IsBiLipschitzQuasiIsometry A f =
      (1 ≤ A ∧ ∀ x y : X, dist x y / A ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ A * dist x y) := rfl
/-- Logical characterization of `IsBiLipschitzQuasiIsometry`. -/
@[simp, grind =] theorem isBiLipschitzQuasiIsometry_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {A : ℝ} {f : X → Y} : IsBiLipschitzQuasiIsometry A f ↔
      1 ≤ A ∧ ∀ x y : X, dist x y / A ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ A * dist x y :=
  Iff.rfl

section BiLipschitzAPI
variable {W Y Z : Type*} [PseudoMetricSpace W] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {A A' B : ℝ} {f : W → Y} {g : Y → Z}

/-- Lower bound $1 \le A$ on the distortion constant. -/
theorem IsBiLipschitzQuasiIsometry.one_le (hf : IsBiLipschitzQuasiIsometry A f) : 1 ≤ A := hf.1
/-- Strict positivity $0 < A$ of the distortion constant. -/
theorem IsBiLipschitzQuasiIsometry.pos (hf : IsBiLipschitzQuasiIsometry A f) : 0 < A :=
  zero_lt_one.trans_le hf.1
/-- Lower distance bound $\mathrm{dist}(x, y) / A \le \mathrm{dist}(f(x), f(y))$. -/
theorem IsBiLipschitzQuasiIsometry.div_dist_le (hf : IsBiLipschitzQuasiIsometry A f) (x y : W) :
    dist x y / A ≤ dist (f x) (f y) := (hf.2 x y).1
/-- Upper distance bound $\mathrm{dist}(f(x), f(y)) \le A\,\mathrm{dist}(x, y)$. -/
theorem IsBiLipschitzQuasiIsometry.dist_le_mul (hf : IsBiLipschitzQuasiIsometry A f) (x y : W) :
    dist (f x) (f y) ≤ A * dist x y := (hf.2 x y).2
/-- Monotonicity of `IsBiLipschitzQuasiIsometry` in the constant $A \le A'$. -/
theorem IsBiLipschitzQuasiIsometry.mono (hf : IsBiLipschitzQuasiIsometry A f) (hA : A ≤ A') :
    IsBiLipschitzQuasiIsometry A' f :=
  ⟨hf.1.trans hA, fun x y ↦
    ⟨(div_le_div_of_nonneg_left dist_nonneg hf.pos hA).trans (hf.div_dist_le x y),
      (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hA dist_nonneg)⟩⟩
/-- Every $A$-quasi-isometry is $A$-Lipschitz. -/
theorem IsBiLipschitzQuasiIsometry.lipschitzWith (hf : IsBiLipschitzQuasiIsometry A f) :
    LipschitzWith ⟨A, hf.pos.le⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ hf.dist_le_mul x y
/-- Every $A$-quasi-isometry is continuous. -/
theorem IsBiLipschitzQuasiIsometry.continuous (hf : IsBiLipschitzQuasiIsometry A f) :
    Continuous f := hf.lipschitzWith.continuous
/-- Every $A$-quasi-isometry out of a metric space is injective. -/
theorem IsBiLipschitzQuasiIsometry.injective {X : Type*} [MetricSpace X] {f : X → Y}
    (hf : IsBiLipschitzQuasiIsometry A f) : Function.Injective f := fun x y hxy ↦ by
  have h0 : dist x y / A ≤ 0 := by simpa [hxy] using hf.div_dist_le x y
  have hle : dist x y ≤ 0 := by linarith [(div_le_iff₀ hf.pos).mp h0]
  exact dist_le_zero.mp hle
/-- Composition of a $B$-quasi-isometry with an $A$-quasi-isometry is a $(BA)$-quasi-isometry. -/
theorem IsBiLipschitzQuasiIsometry.comp (hg : IsBiLipschitzQuasiIsometry B g)
    (hf : IsBiLipschitzQuasiIsometry A f) : IsBiLipschitzQuasiIsometry (B * A) (g ∘ f) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hg.one_le hf.one_le, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc dist x y / (B * A) = (dist x y / A) / B := by rw [div_div, mul_comm]
      _ ≤ dist (f x) (f y) / B := div_le_div_of_nonneg_right (hf.div_dist_le x y) hg.pos.le
      _ ≤ dist (g (f x)) (g (f y)) := hg.div_dist_le (f x) (f y)
  · calc dist (g (f x)) (g (f y)) ≤ B * dist (f x) (f y) := hg.dist_le_mul (f x) (f y)
      _ ≤ B * (A * dist x y) := mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) hg.pos.le
      _ = (B * A) * dist x y := (mul_assoc B A _).symm
/-- The inverse of a bijective $A$-quasi-isometry `e : W ≃ Y` is again an $A$-quasi-isometry. -/
theorem IsBiLipschitzQuasiIsometry.symm_of_equiv (e : W ≃ Y) (he : IsBiLipschitzQuasiIsometry A e) :
    IsBiLipschitzQuasiIsometry A e.symm := by
  refine ⟨he.one_le, fun u v ↦ ?_⟩
  have h1 := he.div_dist_le (e.symm u) (e.symm v)
  have h2 := he.dist_le_mul (e.symm u) (e.symm v)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h1 h2
  exact ⟨(div_le_iff₀ he.pos).mpr (by linarith), by linarith [(div_le_iff₀ he.pos).mp h1]⟩
/-- A bijective $A$-quasi-isometry `e : W ≃ Y` upgrades to a homeomorphism `W ≃ₜ Y`. -/
def IsBiLipschitzQuasiIsometry.toHomeomorphOfEquiv (e : W ≃ Y)
    (he : IsBiLipschitzQuasiIsometry A e) : W ≃ₜ Y where
  toEquiv := e
  continuous_toFun := he.continuous
  continuous_invFun := (he.symm_of_equiv e).continuous
end BiLipschitzAPI
end ShortArcsAndArclengthParam

/-! ### 3. Short Triangles, Subdivision, Tripod Lemma, and Gromov-Product Bounds -/

section TrianglesAndTripod

/-- An $h$-short triangle with vertices $x, y, z \in X$ consists of three $h$-short arcs
$\alpha : y \curvearrowright z$, $\beta : x \curvearrowright z$, $\gamma : x \curvearrowright y$. -/
structure ShortTriangle {X : Type*} [MetricSpace X] (h : ℝ) (x y z : X) where
  /-- Side $\alpha : y \curvearrowright z$ opposite to vertex $x$. -/
  α : ℝ → X
  /-- Side $\beta : x \curvearrowright z$ opposite to vertex $y$. -/
  β : ℝ → X
  /-- Side $\gamma : x \curvearrowright y$ opposite to vertex $z$. -/
  γ : ℝ → X
  /-- Proof that $\alpha$ is an $h$-short arc from $y$ to $z$. -/
  short_α : IsShortArc h α y z
  /-- Proof that $\beta$ is an $h$-short arc from $x$ to $z$. -/
  short_β : IsShortArc h β x z
  /-- Proof that $\gamma$ is an $h$-short arc from $x$ to $y$. -/
  short_γ : IsShortArc h γ x y

/-- In any length space, for every $h > 0$ and $x, y, z \in X$, an $h$-short triangle exists. -/
theorem exists_shortTriangle {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X] {h : ℝ}
    (hh : 0 < h) (x y z : X) : Nonempty (ShortTriangle h x y z) := by
  obtain ⟨α, hα⟩ := exists_isShortArc hh y z
  obtain ⟨β, hβ⟩ := exists_isShortArc hh x z
  obtain ⟨γ, hγ⟩ := exists_isShortArc hh x y
  exact ⟨⟨α, β, γ, hα, hβ, hγ⟩⟩

/-- Left subdivision arclength parameter $(y \mid p)_x$ along a side from $x$ to $y$. -/
@[expose] noncomputable def subdivLeftParam {X : Type*} [PseudoMetricSpace X] (p x y : X) : ℝ :=
  Metric.gromovProduct x y p
/-- Definitional equation for `subdivLeftParam`. -/
theorem subdivLeftParam_def {X : Type*} [PseudoMetricSpace X] (p x y : X) :
    subdivLeftParam p x y = Metric.gromovProduct x y p := rfl
/-- Right subdivision parameter $l(\gamma) - (x \mid p)_y$ along $\gamma : x \curvearrowright y$. -/
@[expose]
noncomputable def subdivRightParam {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (p x y : X) : ℝ :=
  arcLength γ - Metric.gromovProduct y x p
/-- Definitional equation for `subdivRightParam`. -/
theorem subdivRightParam_def {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (p x y : X) :
    subdivRightParam γ p x y = arcLength γ - Metric.gromovProduct y x p := rfl
/-- Left subdivision point $x_\gamma := \tilde{\gamma}((y \mid p)_x)$ on $\gamma$. -/
@[expose] noncomputable def subdivLeftPt {X : Type*} [MetricSpace X] (γ : ℝ → X) (p x y : X) : X :=
  arcLengthParam γ (subdivLeftParam p x y)
/-- Definitional equation for `subdivLeftPt`. -/
theorem subdivLeftPt_def {X : Type*} [MetricSpace X] (γ : ℝ → X) (p x y : X) :
    subdivLeftPt γ p x y = arcLengthParam γ (subdivLeftParam p x y) := rfl
/-- Right subdivision point $y_\gamma := \tilde{\gamma}(l(\gamma) - (x \mid p)_y)$ on $\gamma$. -/
@[expose] noncomputable def subdivRightPt {X : Type*} [MetricSpace X] (γ : ℝ → X) (p x y : X) : X :=
  arcLengthParam γ (subdivRightParam γ p x y)
/-- Definitional equation for `subdivRightPt`. -/
theorem subdivRightPt_def {X : Type*} [MetricSpace X] (γ : ℝ → X) (p x y : X) :
    subdivRightPt γ p x y = arcLengthParam γ (subdivRightParam γ p x y) := rfl

section SubdivisionBounds
variable {X : Type*} [MetricSpace X] {δ h : ℝ} {γ : ℝ → X} {p x y : X}

private lemma gromovProduct_add_gromovProduct_eq_dist (x y p : X) :
    Metric.gromovProduct x y p + Metric.gromovProduct y x p = dist x y := by
  linarith [Metric.gromovProduct_eq x y p, Metric.gromovProduct_eq y x p, dist_comm x y]

/-- Nonnegativity of `subdivLeftParam`. -/
theorem subdivLeftParam_nonneg (p x y : X) : 0 ≤ subdivLeftParam p x y :=
  Metric.gromovProduct_nonneg x y p
/-- Upper bound `subdivLeftParam p x y ≤ dist x y`. -/
theorem subdivLeftParam_le_dist (p x y : X) : subdivLeftParam p x y ≤ dist x y :=
  Metric.gromovProduct_le_dist_left x y p
/-- Ordering `subdivLeftParam ≤ subdivRightParam` along a rectifiable joining curve. -/
theorem subdivLeftParam_le_subdivRightParam (hγ : TauCeti.IsCurveJoining γ x y)
    (hrect : Metric.IsRectifiableCurve γ) (p : X) :
    subdivLeftParam p x y ≤ subdivRightParam γ p x y := by
  rw [subdivLeftParam_def, subdivRightParam_def]
  linarith [gromovProduct_add_gromovProduct_eq_dist x y p, dist_le_arcLength hγ hrect]
/-- Ordering `subdivLeftParam p x y ≤ subdivRightParam γ p x y` along an $h$-short arc. -/
theorem IsShortArc.subdivLeftParam_le_subdivRightParam (H : IsShortArc h γ x y) (p : X) :
    subdivLeftParam p x y ≤ subdivRightParam γ p x y :=
  Papers.arxiv_2411_00906.subdivLeftParam_le_subdivRightParam H.toIsCurveJoining
    H.isRectifiableCurve p
/-- Upper bound `subdivRightParam γ p x y ≤ arcLength γ`. -/
theorem subdivRightParam_le_arcLength (γ : ℝ → X) (p x y : X) :
    subdivRightParam γ p x y ≤ arcLength γ := by
  rw [subdivRightParam_def]; linarith [Metric.gromovProduct_nonneg y x p]
/-- Membership `subdivLeftParam p x y ∈ Icc 0 (arcLength γ)` along an $h$-short arc. -/
theorem IsShortArc.subdivLeftParam_mem_Icc (H : IsShortArc h γ x y) (p : X) :
    subdivLeftParam p x y ∈ Icc 0 (arcLength γ) :=
  ⟨subdivLeftParam_nonneg p x y,
    (H.subdivLeftParam_le_subdivRightParam p).trans (subdivRightParam_le_arcLength γ p x y)⟩
/-- Membership `subdivRightParam γ p x y ∈ Icc 0 (arcLength γ)` along an $h$-short arc. -/
theorem IsShortArc.subdivRightParam_mem_Icc (H : IsShortArc h γ x y) (p : X) :
    subdivRightParam γ p x y ∈ Icc 0 (arcLength γ) :=
  ⟨(subdivLeftParam_nonneg p x y).trans (H.subdivLeftParam_le_subdivRightParam p),
    subdivRightParam_le_arcLength γ p x y⟩
/-- Center subarc parameter length bound `subdivRightParam - subdivLeftParam ≤ h`. -/
theorem IsShortArc.subdivRightParam_sub_subdivLeftParam_le (H : IsShortArc h γ x y) (p : X) :
    subdivRightParam γ p x y - subdivLeftParam p x y ≤ h := by
  rw [subdivLeftParam_def, subdivRightParam_def]
  linarith [gromovProduct_add_gromovProduct_eq_dist x y p, H.arcLength_le]
/-- Distance bound $\mathrm{dist}(x_\gamma, y_\gamma) \le h$ between subdivision points. -/
theorem IsShortArc.dist_subdivLeftPt_subdivRightPt_le (H : IsShortArc h γ x y) (p : X) :
    dist (subdivLeftPt γ p x y) (subdivRightPt γ p x y) ≤ h := by
  have hd := H.dist_arcLengthParam_le_abs_sub (H.subdivLeftParam_mem_Icc p)
    (H.subdivRightParam_mem_Icc p)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (H.subdivLeftParam_le_subdivRightParam p))] at hd
  exact hd.trans (H.subdivRightParam_sub_subdivLeftParam_le p)
/-- Both subdivision points $x_\gamma$ and $y_\gamma$ belong to the trace $\gamma([0, 1])$. -/
theorem IsShortArc.subdivPts_mem_image (H : IsShortArc h γ x y) (p : X) :
    subdivLeftPt γ p x y ∈ γ '' Icc 0 1 ∧ subdivRightPt γ p x y ∈ γ '' Icc 0 1 := by
  rw [← image_arcLengthParam_Icc H.isRectifiableCurve]
  exact ⟨mem_image_of_mem _ (H.subdivLeftParam_mem_Icc p),
    mem_image_of_mem _ (H.subdivRightParam_mem_Icc p)⟩
/-- Reversing an $h$-short arc swaps `subdivLeftPt` and `subdivRightPt`. -/
theorem IsShortArc.subdivLeftPt_symm (H : IsShortArc h γ x y) (p : X) :
    subdivLeftPt (Metric.affineSubcurve γ 1 0) p y x = subdivRightPt γ p x y := by
  rw [subdivLeftPt_def, subdivRightPt_def, subdivLeftParam_def, subdivRightParam_def,
    arcLengthParam_affineSubcurve_symm H.isRectifiableCurve]
  exact ⟨Metric.gromovProduct_nonneg y x p,
    (Metric.gromovProduct_le_dist_left y x p).trans (dist_comm y x ▸ H.dist_le_arcLength)⟩

private lemma shortArc_gromovProduct_ge_dist_sub_half {a b : X} {α : ℝ → X}
    (H : IsShortArc h α a b) {s : ℝ} (hs : s ∈ Icc 0 (arcLength α)) :
    dist a (arcLengthParam α s) - h / 2 ≤ Metric.gromovProduct a (arcLengthParam α s) b := by
  linarith [H.arcLength_le, H.dist_source_arcLengthParam_le hs, H.dist_arcLengthParam_target_le hs,
    Metric.gromovProduct_eq a (arcLengthParam α s) b]

private lemma shortArc_gromovProduct_ge_param_sub {a b : X} {α : ℝ → X}
    (H : IsShortArc h α a b) {s : ℝ} (hs : s ∈ Icc 0 (arcLength α)) :
    s - h ≤ Metric.gromovProduct a (arcLengthParam α s) b := by
  linarith [H.arcLength_le, H.sub_le_dist_source_arcLengthParam hs,
    H.dist_arcLengthParam_target_le hs, Metric.gromovProduct_eq a (arcLengthParam α s) b]

/-- **Tripod comparison at equal distance** ($\le 4\delta + h$) along $h$-short arcs. -/
theorem tripod_dist_le_of_dist_eq (hδ : Metric.IsGromovHyperbolicWith δ X)
    {a b₁ b₂ : X} {α₁ α₂ : ℝ → X} (h₁ : IsShortArc h α₁ a b₁) (h₂ : IsShortArc h α₂ a b₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 (arcLength α₁)) (hs₂ : s₂ ∈ Icc 0 (arcLength α₂))
    (hle : dist (arcLengthParam α₁ s₁) a ≤ Metric.gromovProduct a b₁ b₂)
    (heq : dist (arcLengthParam α₂ s₂) a = dist (arcLengthParam α₁ s₁) a) :
    dist (arcLengthParam α₁ s₁) (arcLengthParam α₂ s₂) ≤ 4 * δ + h := by
  let x₁ := arcLengthParam α₁ s₁; let x₂ := arcLengthParam α₂ s₂
  have hg1 : dist a x₁ - h / 2 ≤ Metric.gromovProduct a x₁ b₁ :=
    shortArc_gromovProduct_ge_dist_sub_half h₁ hs₁
  have hg2 : dist a x₂ - h / 2 ≤ Metric.gromovProduct a b₂ x₂ := by
    rw [Metric.gromovProduct_comm a b₂ x₂]; exact shortArc_gromovProduct_ge_dist_sub_half h₂ hs₂
  have h12 : dist a x₁ - h / 2 - δ ≤ Metric.gromovProduct a x₁ b₂ := by
    linarith [le_min hg1 (by linarith [h₁.nonneg_param, dist_comm x₁ a] :
      dist a x₁ - h / 2 ≤ Metric.gromovProduct a b₁ b₂), hδ.le_gromovProduct a x₁ b₁ b₂]
  have h12' : dist a x₁ - h / 2 - 2 * δ ≤ Metric.gromovProduct a x₁ x₂ := by
    linarith [le_min h12 (by linarith [hδ.nonneg, dist_comm x₁ a, dist_comm x₂ a] :
      dist a x₁ - h / 2 - δ ≤ Metric.gromovProduct a b₂ x₂), hδ.le_gromovProduct a x₁ b₂ x₂]
  linarith [Metric.gromovProduct_eq a x₁ x₂, dist_comm x₁ a, dist_comm x₂ a]

/-- **Tripod comparison at equal arclength** ($\le 4\delta + 2h$) along $h$-short arcs. -/
theorem tripod_dist_le_of_arcLength_eq (hδ : Metric.IsGromovHyperbolicWith δ X)
    {a b₁ b₂ : X} {α₁ α₂ : ℝ → X} (h₁ : IsShortArc h α₁ a b₁) (h₂ : IsShortArc h α₂ a b₂)
    {s : ℝ} (hs₁ : s ∈ Icc 0 (arcLength α₁)) (hs₂ : s ∈ Icc 0 (arcLength α₂))
    (hle : dist (arcLengthParam α₁ s) a ≤ Metric.gromovProduct a b₁ b₂) :
    dist (arcLengthParam α₁ s) (arcLengthParam α₂ s) ≤ 4 * δ + 2 * h := by
  let x₁ := arcLengthParam α₁ s; let x₂ := arcLengthParam α₂ s
  have hd1_lo : s - h ≤ dist x₁ a := by
    rw [dist_comm]; exact h₁.sub_le_dist_source_arcLengthParam hs₁
  have hg1 := shortArc_gromovProduct_ge_param_sub h₁ hs₁
  have hg2 : s - h ≤ Metric.gromovProduct a b₂ x₂ := by
    rw [Metric.gromovProduct_comm a b₂ x₂]; exact shortArc_gromovProduct_ge_param_sub h₂ hs₂
  have h12 : s - h - δ ≤ Metric.gromovProduct a x₁ b₂ := by
    linarith [le_min hg1 (hd1_lo.trans hle), hδ.le_gromovProduct a x₁ b₁ b₂]
  have h12' : s - h - 2 * δ ≤ Metric.gromovProduct a x₁ x₂ := by
    linarith [le_min h12 (by linarith [hδ.nonneg] : s - h - δ ≤ Metric.gromovProduct a b₂ x₂),
      hδ.le_gromovProduct a x₁ b₂ x₂]
  linarith [Metric.gromovProduct_eq a x₁ x₂, h₁.dist_source_arcLengthParam_le hs₁,
    h₂.dist_source_arcLengthParam_le hs₂]

/-- **Väisälä's Tripod Lemma** in curve-parameter form on $[0, 1]$. -/
theorem tripod_lemma (hδ : Metric.IsGromovHyperbolicWith δ X)
    {a b₁ b₂ : X} {α₁ α₂ : ℝ → X} (h₁ : IsShortArc h α₁ a b₁) (h₂ : IsShortArc h α₂ a b₂)
    {t₁ t₂ t₂' : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (ht₂' : t₂' ∈ Icc (0 : ℝ) 1) (hle : dist (α₁ t₁) a ≤ Metric.gromovProduct a b₁ b₂)
    (hdist : dist (α₂ t₂) a = dist (α₁ t₁) a)
    (hlen : arcLength (Metric.affineSubcurve α₂ 0 t₂') =
      arcLength (Metric.affineSubcurve α₁ 0 t₁)) :
    dist (α₁ t₁) (α₂ t₂) ≤ 4 * δ + h ∧ dist (α₁ t₁) (α₂ t₂') ≤ 4 * δ + 2 * h := by
  let s₁ := variationOnFromTo α₁ (Icc 0 1) 0 t₁
  let s₂ := variationOnFromTo α₂ (Icc 0 1) 0 t₂
  let s₂' := variationOnFromTo α₂ (Icc 0 1) 0 t₂'
  have hs₁ : s₁ ∈ Icc 0 (arcLength α₁) :=
    h₁.isRectifiableCurve.image_variationOnFromTo_Icc ▸ mem_image_of_mem _ ht₁
  have hs₂ : s₂ ∈ Icc 0 (arcLength α₂) :=
    h₂.isRectifiableCurve.image_variationOnFromTo_Icc ▸ mem_image_of_mem _ ht₂
  have hs₂' : s₂' ∈ Icc 0 (arcLength α₂) :=
    h₂.isRectifiableCurve.image_variationOnFromTo_Icc ▸ mem_image_of_mem _ ht₂'
  have heq_s : s₂' = s₁ := by
    have hlen₁ := arcLength_affineSubcurve_eq_variationOnFromTo_sub h₁.isRectifiableCurve
      ⟨le_rfl, zero_le_one⟩ ht₁
    have hlen₂ := arcLength_affineSubcurve_eq_variationOnFromTo_sub h₂.isRectifiableCurve
      ⟨le_rfl, zero_le_one⟩ ht₂'
    rw [max_eq_right ht₁.1, min_eq_left ht₁.1, variationOnFromTo.self, sub_zero] at hlen₁
    rw [max_eq_right ht₂'.1, min_eq_left ht₂'.1, variationOnFromTo.self, sub_zero] at hlen₂
    exact hlen₂.symm.trans (hlen.trans hlen₁)
  rw [← arcLengthParam_variationOnFromTo h₁.isRectifiableCurve ht₁,
    ← arcLengthParam_variationOnFromTo h₂.isRectifiableCurve ht₂,
    ← arcLengthParam_variationOnFromTo h₂.isRectifiableCurve ht₂'] at *
  change dist (arcLengthParam α₁ s₁) (arcLengthParam α₂ s₂) ≤ 4 * δ + h ∧
    dist (arcLengthParam α₁ s₁) (arcLengthParam α₂ s₂') ≤ 4 * δ + 2 * h
  rw [heq_s]
  exact ⟨tripod_dist_le_of_dist_eq hδ h₁ h₂ hs₁ hs₂ hle hdist,
    tripod_dist_le_of_arcLength_eq hδ h₁ h₂ hs₁ (heq_s ▸ hs₂') hle⟩

/-- Subdivision points $x_\gamma$ and $x_\alpha$ lie within distance $4\delta + 2h$. -/
theorem tripod_dist_subdivLeftPt_le (hδ : Metric.IsGromovHyperbolicWith δ X)
    {α : ℝ → X} (hγ : IsShortArc h γ x y) (hα : IsShortArc h α x p) :
    dist (subdivLeftPt γ p x y) (subdivLeftPt α y x p) ≤ 4 * δ + 2 * h := by
  have heq : subdivLeftParam y x p = subdivLeftParam p x y := Metric.gromovProduct_comm x p y
  rw [subdivLeftPt_def, subdivLeftPt_def, heq]
  have hsγ := hγ.subdivLeftParam_mem_Icc p
  have hd : dist (arcLengthParam γ (subdivLeftParam p x y)) x ≤ Metric.gromovProduct x y p := by
    rw [dist_comm, ← subdivLeftParam_def]; exact hγ.dist_source_arcLengthParam_le hsγ
  exact tripod_dist_le_of_arcLength_eq hδ hγ hα hsγ (heq ▸ hα.subdivLeftParam_mem_Icc y) hd

/-- Sharp arclength-parameter monotonicity $\mathrm{dist}(p, \tilde{\gamma}(s_u)) -
\mathrm{dist}(p, \tilde{\gamma}(s_z)) \ge (s_z - s_u) - 2\delta - 2h$ along subdivided $h$-short
arcs. -/
theorem dist_sub_dist_ge_of_shortArc_subdiv_sharp (hδ : Metric.IsGromovHyperbolicWith δ X)
    (hγ : IsShortArc h γ x y) (p : X) {su sz : ℝ}
    (hsu : 0 ≤ su) (hsuz : su ≤ sz) (hsz : sz ≤ subdivRightParam γ p x y) :
    (sz - su) - 2 * δ - 2 * h ≤
      dist p (arcLengthParam γ su) - dist p (arcLengthParam γ sz) := by
  let L := arcLength γ; let u := arcLengthParam γ su; let z := arcLengthParam γ sz
  have hszL : sz ≤ L := hsz.trans (subdivRightParam_le_arcLength γ p x y)
  have hsuI : su ∈ Icc 0 L := ⟨hsu, hsuz.trans hszL⟩
  have hszI : sz ∈ Icc 0 L := ⟨hsu.trans hsuz, hszL⟩
  have hdzu : dist z u ≤ sz - su := by
    have hd := hγ.dist_arcLengthParam_le_abs_sub hszI hsuI
    rwa [abs_of_nonneg (sub_nonneg.mpr hsuz)] at hd
  have htri_xp : dist x p ≤ su + dist p u :=
    by linarith [dist_triangle x u p, dist_comm u p, hγ.dist_source_arcLengthParam_le hsuI]
  have hfp := hδ.dist_add_dist_le p z u y
  rw [← max_add_add_right, le_max_iff] at hfp
  rcases hfp with hcase1 | hcase2
  · linarith [hγ.nonneg_param, hγ.sub_le_dist_arcLengthParam_target hsuI,
      hγ.dist_arcLengthParam_target_le hszI]
  · rw [subdivRightParam_def] at hsz
    linarith [hγ.arcLength_le, hγ.sub_le_dist_arcLengthParam_target hsuI,
      Metric.gromovProduct_eq y x p, dist_comm y x, dist_comm y p]

/-- Arclength-parameter distance-decrease bound $(s_z - s_u) - 8\delta - 8h \le
\mathrm{dist}(p, \tilde{\gamma}(s_u)) - \mathrm{dist}(p, \tilde{\gamma}(s_z))$. -/
theorem dist_sub_dist_ge_of_shortArc_subdiv_param (hδ : Metric.IsGromovHyperbolicWith δ X)
    (hγ : IsShortArc h γ x y) (p : X) {su sz : ℝ}
    (hsu : 0 ≤ su) (hsuz : su ≤ sz) (hsz : sz ≤ subdivRightParam γ p x y) :
    (sz - su) - 8 * δ - 8 * h ≤
      dist p (arcLengthParam γ su) - dist p (arcLengthParam γ sz) := by
  linarith [dist_sub_dist_ge_of_shortArc_subdiv_sharp hδ hγ p hsu hsuz hsz,
    hδ.nonneg, hγ.nonneg_param]

/-- **Subdivision distance-decrease inequality**: $\mathrm{dist}(\tilde{\gamma}(s_u),
\tilde{\gamma}(s_z)) - 8\delta - 8h \le \mathrm{dist}(p, \tilde{\gamma}(s_u)) -
\mathrm{dist}(p, \tilde{\gamma}(s_z))$ for $0 \le s_u \le s_z \le \mathrm{subdivRightParam}$. -/
theorem dist_sub_dist_ge_of_shortArc_subdiv (hδ : Metric.IsGromovHyperbolicWith δ X)
    (hγ : IsShortArc h γ x y) (p : X) {su sz : ℝ}
    (hsu : 0 ≤ su) (hsuz : su ≤ sz) (hsz : sz ≤ subdivRightParam γ p x y) :
    dist (arcLengthParam γ su) (arcLengthParam γ sz) - 8 * δ - 8 * h ≤
      dist p (arcLengthParam γ su) - dist p (arcLengthParam γ sz) := by
  have hszL : sz ≤ arcLength γ := hsz.trans (subdivRightParam_le_arcLength γ p x y)
  have hd := hγ.dist_arcLengthParam_le_abs_sub ⟨hsu, hsuz.trans hszL⟩ ⟨hsu.trans hsuz, hszL⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsuz)] at hd
  linarith [dist_sub_dist_ge_of_shortArc_subdiv_param hδ hγ p hsu hsuz hsz]

/-- Two-sided Gromov-product approximation $|\mathrm{dist}(p, x_\gamma) - (x \mid y)_p| \le
4\delta + 4h$ for the left subdivision point $x_\gamma$ on an $h$-short arc. -/
theorem abs_dist_subdivLeftPt_sub_gromovProduct_le (hδ : Metric.IsGromovHyperbolicWith δ X)
    (hγ : IsShortArc h γ x y) (p : X) :
    |dist p (subdivLeftPt γ p x y) - Metric.gromovProduct p x y| ≤ 4 * δ + 4 * h := by
  let xγ := subdivLeftPt γ p x y
  have hsI := hγ.subdivLeftParam_mem_Icc p
  have hd_xxγ : dist x xγ ≤ Metric.gromovProduct x y p := hγ.dist_source_arcLengthParam_le hsI
  have hd_xγy : dist xγ y ≤ arcLength γ - Metric.gromovProduct x y p :=
    hγ.dist_arcLengthParam_target_le hsI
  have hlo : Metric.gromovProduct p x y ≤ dist p xγ := by
    linarith [dist_triangle p xγ x, Metric.gromovProduct_eq x y p, Metric.gromovProduct_eq p x y,
      dist_comm x p, dist_comm y p, dist_comm x xγ]
  have hhi : dist p xγ - Metric.gromovProduct p x y ≤ 2 * δ + h := by
    have hfp := hδ.dist_add_dist_le p xγ x y
    rw [← max_add_add_right, le_max_iff] at hfp
    rcases hfp with hcase1 | hcase2
    · linarith [hγ.arcLength_le, Metric.gromovProduct_eq x y p, Metric.gromovProduct_eq p x y,
        dist_comm x p, dist_comm y p]
    · linarith [hγ.nonneg_param, Metric.gromovProduct_eq x y p, Metric.gromovProduct_eq p x y,
        dist_comm x p, dist_comm y p, dist_comm xγ x]
  rw [abs_le]
  exact ⟨by linarith [hδ.nonneg, hγ.nonneg_param], by linarith [hδ.nonneg, hγ.nonneg_param]⟩
end SubdivisionBounds
end TrianglesAndTripod

/-! ### 4. Roads, Road Existence to the Boundary, Rough Rays, and Concatenated Quasi-Geodesics -/

section Roads

/-- A sequence of arcs $\alpha_i : y \curvearrowright u_i$ is a $(\mu, h)$-road starting at $y$ if
$\mu \ge 0$, $h \ge 0$, each $\alpha_i$ is an $h$-short arc, $l(\alpha_i)$ is monotone and tends to
$+\infty$, and $\mathrm{dist}(\tilde{\alpha}_j(s), \tilde{\alpha}_i(s)) \le \mu$ for $i \le j$. -/
@[expose]
def IsRoad {X : Type*} [MetricSpace X] (μ h : ℝ) (y : X) (α : ℕ → ℝ → X) (u : ℕ → X) : Prop :=
  0 ≤ μ ∧ 0 ≤ h ∧ (∀ i, IsShortArc h (α i) y (u i)) ∧
    Monotone (fun i ↦ arcLength (α i)) ∧ Tendsto (fun i ↦ arcLength (α i)) atTop atTop ∧
    ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ s ∈ Icc 0 (arcLength (α i)),
      dist (arcLengthParam (α j) s) (arcLengthParam (α i) s) ≤ μ
/-- Definitional equation for `IsRoad`. -/
theorem isRoad_def {X : Type*} [MetricSpace X] (μ h : ℝ) (y : X) (α : ℕ → ℝ → X) (u : ℕ → X) :
    IsRoad μ h y α u = (0 ≤ μ ∧ 0 ≤ h ∧ (∀ i, IsShortArc h (α i) y (u i)) ∧
      Monotone (fun i ↦ arcLength (α i)) ∧ Tendsto (fun i ↦ arcLength (α i)) atTop atTop ∧
      ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ s ∈ Icc 0 (arcLength (α i)),
        dist (arcLengthParam (α j) s) (arcLengthParam (α i) s) ≤ μ) := rfl
/-- Logical characterization of `IsRoad`. -/
@[simp, grind =] theorem isRoad_iff {X : Type*} [MetricSpace X] {μ h : ℝ} {y : X} {α : ℕ → ℝ → X}
    {u : ℕ → X} : IsRoad μ h y α u ↔ 0 ≤ μ ∧ 0 ≤ h ∧ (∀ i, IsShortArc h (α i) y (u i)) ∧
      Monotone (fun i ↦ arcLength (α i)) ∧ Tendsto (fun i ↦ arcLength (α i)) atTop atTop ∧
      ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ s ∈ Icc 0 (arcLength (α i)),
        dist (arcLengthParam (α j) s) (arcLengthParam (α i) s) ≤ μ := Iff.rfl

section RoadAPI
variable {X : Type*} [MetricSpace X] {μ h : ℝ} {y : X} {α : ℕ → ℝ → X} {u : ℕ → X}
/-- Nonnegativity of $\mu$ for a $(\mu, h)$-road. -/
theorem IsRoad.nonneg_mu (H : IsRoad μ h y α u) : 0 ≤ μ := H.1
/-- Nonnegativity of $h$ for a $(\mu, h)$-road. -/
theorem IsRoad.nonneg_h (H : IsRoad μ h y α u) : 0 ≤ h := H.2.1
/-- Constituent $h$-short arc $\alpha_i : y \curvearrowright u_i$ of a $(\mu, h)$-road. -/
theorem IsRoad.shortArc (H : IsRoad μ h y α u) (i : ℕ) : IsShortArc h (α i) y (u i) := H.2.2.1 i
/-- Monotonicity of arclengths $i \mapsto l(\alpha_i)$ along a $(\mu, h)$-road. -/
theorem IsRoad.monotone_arcLength (H : IsRoad μ h y α u) : Monotone (fun i ↦ arcLength (α i)) :=
  H.2.2.2.1
/-- Unbounded growth $l(\alpha_i) \to +\infty$ along a $(\mu, h)$-road. -/
theorem IsRoad.tendsto_arcLength_atTop (H : IsRoad μ h y α u) :
    Tendsto (fun i ↦ arcLength (α i)) atTop atTop := H.2.2.2.2.1
/-- Pairwise arclength-parameter proximity $\mathrm{dist}(\tilde{\alpha}_j(s), \tilde{\alpha}_i(s))
\le \mu$ for $i \le j$ and $s \in [0, l(\alpha_i)]$. -/
theorem IsRoad.dist_arcLengthParam_le (H : IsRoad μ h y α u) {i j : ℕ} (hij : i ≤ j) {s : ℝ}
    (hs : s ∈ Icc 0 (arcLength (α i))) :
    dist (arcLengthParam (α j) s) (arcLengthParam (α i) s) ≤ μ := H.2.2.2.2.2 hij s hs

/-- Quantitative lower bound $(u_i \mid u_j)_y \ge l(\alpha_{\min(i, j)}) - h - \mu / 2$. -/
theorem IsRoad.gromovProduct_source_ge (H : IsRoad μ h y α u) (i j : ℕ) :
    arcLength (α (min i j)) - h - μ / 2 ≤ Metric.gromovProduct y (u i) (u j) := by
  wlog hij : i ≤ j generalizing i j
  · rw [min_comm, Metric.gromovProduct_comm]; exact this j i (le_of_not_ge hij)
  rw [min_eq_left hij]
  let Li := arcLength (α i); let Lj := arcLength (α j)
  have hLiLj : Li ≤ Lj := H.monotone_arcLength hij
  let w := arcLengthParam (α j) Li
  have hdw : dist w (u i) ≤ μ := by
    have hd := H.dist_arcLengthParam_le hij ⟨arcLength_nonneg (α i), le_rfl⟩
    rwa [arcLengthParam_arcLength (H.shortArc i).toIsCurveJoining
      (H.shortArc i).isRectifiableCurve] at hd
  have hduj := (H.shortArc j).dist_arcLengthParam_target_le ⟨arcLength_nonneg (α i), hLiLj⟩
  linarith [dist_triangle (u i) w (u j), dist_comm (u i) w, (H.shortArc i).arcLength_le,
    (H.shortArc j).arcLength_le, Metric.gromovProduct_eq y (u i) (u j)]

/-- The endpoint sequence $u$ of any $(\mu, h)$-road is a Gromov sequence at every basepoint $o$. -/
theorem IsRoad.isGromovSeq (H : IsRoad μ h y α u) (o : X) : Metric.IsGromovSeq o u := by
  have hy : Metric.IsGromovSeq y u := fun M ↦ by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp H.tendsto_arcLength_atTop) (M + h + μ / 2)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    linarith [hN (min m n) (le_min hm hn), H.gromovProduct_source_ge m n]
  exact hy.changeBasepoint o
end RoadAPI

/-- A $(\mu, h)$-road from $y$ whose endpoint sequence $u$ represents $\eta \in
\partial_\infty(X, o)$. -/
@[expose] def IsRoadToBoundary {X : Type*} [MetricSpace X] [Metric.IsGromovHyperbolic X]
    (μ h : ℝ) (o y : X) (η : Metric.GromovBoundary o) (α : ℕ → ℝ → X) (u : ℕ → X) : Prop :=
  IsRoad μ h y α u ∧ ∃ hu : Metric.IsGromovSeq o u, Metric.GromovBoundary.mk u hu = η
/-- Definitional equation for `IsRoadToBoundary`. -/
theorem isRoadToBoundary_def {X : Type*} [MetricSpace X] [Metric.IsGromovHyperbolic X]
    (μ h : ℝ) (o y : X) (η : Metric.GromovBoundary o) (α : ℕ → ℝ → X) (u : ℕ → X) :
    IsRoadToBoundary μ h o y η α u =
      (IsRoad μ h y α u ∧ ∃ hu : Metric.IsGromovSeq o u, Metric.GromovBoundary.mk u hu = η) := rfl
/-- Logical characterization of `IsRoadToBoundary`. -/
@[simp, grind =] theorem isRoadToBoundary_iff {X : Type*} [MetricSpace X]
    [Metric.IsGromovHyperbolic X] {μ h : ℝ} {o y : X} {η : Metric.GromovBoundary o}
    {α : ℕ → ℝ → X} {u : ℕ → X} : IsRoadToBoundary μ h o y η α u ↔
      IsRoad μ h y α u ∧ ∃ hu : Metric.IsGromovSeq o u, Metric.GromovBoundary.mk u hu = η := Iff.rfl
/-- Underlying `IsRoad` projection of `IsRoadToBoundary`. -/
theorem IsRoadToBoundary.isRoad {X : Type*} [MetricSpace X] [Metric.IsGromovHyperbolic X]
    {μ h : ℝ} {o y : X} {η : Metric.GromovBoundary o} {α : ℕ → ℝ → X} {u : ℕ → X}
    (H : IsRoadToBoundary μ h o y η α u) : IsRoad μ h y α u := H.1

/-- **Existence of Roads to the Gromov Boundary** (Väisälä): in an intrinsic $\delta$-hyperbolic
space $X$, for every $o, y \in X$, $\eta \in \partial_\infty(X, o)$, and $h > 0$, there exists a
$(4\delta + 2h, h)$-road from $y$ to $\eta$. -/
theorem exists_isRoadToBoundary {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    [Metric.IsGromovHyperbolic X] {δ h : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o y : X) (η : Metric.GromovBoundary o) (hh : 0 < h) :
    ∃ (α : ℕ → ℝ → X) (u : ℕ → X), IsRoadToBoundary (4 * δ + 2 * h) h o y η α u := by
  classical
  obtain ⟨v, hv_o, rfl⟩ := η.exists_rep
  have hv : Metric.IsGromovSeq y v := hv_o.changeBasepoint y
  choose N hN using fun i : ℕ ↦ hv ((i : ℝ) + 1)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun i prev ↦ max (prev + 1) (N (i + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦
    Nat.lt_of_succ_le (le_max_left (φ i + 1) (N (i + 1)))
  have hφ_ge_N : ∀ i : ℕ, N i ≤ φ i := fun i ↦ by
    cases i with | zero => exact le_rfl | succ i => exact le_max_right (φ i + 1) (N (i + 1))
  have hgp_φ : ∀ ⦃i j : ℕ⦄, i ≤ j → (i : ℝ) + 1 ≤ Metric.gromovProduct y (v (φ i)) (v (φ j)) :=
    fun i j hij ↦ hN i (φ i) (hφ_ge_N i) (φ j) ((hφ_ge_N i).trans (hφ_strict.monotone hij))
  choose β hβ using fun i : ℕ ↦ exists_isShortArc hh y (v (φ i))
  have hlen_β : ∀ i : ℕ, (i : ℝ) + 1 ≤ arcLength (β i) := fun i ↦ by
    have hd : (i : ℝ) + 1 ≤ dist y (v (φ i)) := by
      simpa only [Metric.gromovProduct_self] using hgp_φ (le_refl i)
    exact hd.trans (hβ i).dist_le_arcLength
  let u : ℕ → X := fun i ↦ arcLengthParam (β i) ((i : ℝ) + 1)
  have hsub : ∀ i : ℕ, ∃ αi : ℝ → X, IsShortArc h αi y (u i) ∧ arcLength αi = (i : ℝ) + 1 ∧
      ∀ r ∈ Icc 0 ((i : ℝ) + 1), arcLengthParam αi r = arcLengthParam (β i) r := fun i ↦ by
    obtain ⟨αi, hαi, -, hlen, hparam, -⟩ :=
      (hβ i).exists_subarc_of_arcLengthParam le_rfl (by positivity) (hlen_β i)
    rw [arcLengthParam_zero (hβ i).toIsCurveJoining (hβ i).isRectifiableCurve] at hαi
    simp only [sub_zero, zero_add] at hlen hparam; exact ⟨αi, hαi, hlen, hparam⟩
  choose α hα_short hα_len hα_param using hsub
  have hroad : IsRoad (4 * δ + 2 * h) h y α u := by
    refine ⟨by linarith [hδ.nonneg, hh.le], hh.le, hα_short, ?_, ?_, ?_⟩
    · intro i j hij; dsimp only; rw [hα_len i, hα_len j]; exact_mod_cast Nat.add_le_add_right hij 1
    · simp_rw [hα_len]; exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    · intro i j hij s hs; rw [hα_len i] at hs
      have hsj : s ∈ Icc 0 ((j : ℝ) + 1) :=
        ⟨hs.1, hs.2.trans (by exact_mod_cast Nat.add_le_add_right hij 1)⟩
      rw [hα_param i s hs, hα_param j s hsj]
      have hsβi : s ∈ Icc 0 (arcLength (β i)) := ⟨hs.1, hs.2.trans (hlen_β i)⟩
      have hsβj : s ∈ Icc 0 (arcLength (β j)) := ⟨hsj.1, hsj.2.trans (hlen_β j)⟩
      have hds : dist (arcLengthParam (β i) s) y ≤ Metric.gromovProduct y (v (φ i)) (v (φ j)) := by
        rw [dist_comm]
        exact ((hβ i).dist_source_arcLengthParam_le hsβi).trans (hs.2.trans (hgp_φ hij))
      rw [dist_comm]; exact tripod_dist_le_of_arcLength_eq hδ (hβ i) (hβ j) hsβi hsβj hds
  have hequiv_y : Metric.GromovSeqEquiv y u v := fun M ↦ by
    obtain ⟨Nv, hNv⟩ := hv (M + δ); obtain ⟨Ni, hNi⟩ := exists_nat_ge (M + δ + h)
    refine ⟨max Nv Ni, fun i hi k hk ↦ ?_⟩
    have h1 := shortArc_gromovProduct_ge_param_sub (hβ i) ⟨by positivity, hlen_β i⟩
    have h2 := hNv (φ i) (((le_max_left Nv Ni).trans hi).trans (hφ_strict.id_le i))
      k ((le_max_left Nv Ni).trans hk)
    have hi_M : M + δ + h ≤ (i : ℝ) := hNi.trans (Nat.cast_le.mpr ((le_max_right Nv Ni).trans hi))
    linarith [le_min (by linarith : M + δ ≤ Metric.gromovProduct y (u i) (v (φ i))) h2,
      hδ.le_gromovProduct y (u i) (v (φ i)) (v k)]
  have hu_o : Metric.IsGromovSeq o u := hroad.isGromovSeq o
  exact ⟨α, u, hroad, hu_o,
    (Metric.GromovBoundary.mk_eq_mk_iff hu_o hv_o).mpr (hequiv_y.changeBasepoint o)⟩

/-- **Rough-isometry ray from a road** (Väisälä): every $(\mu, h)$-road starting at $y$ induces a
ray $\psi : \mathbb{R} \to X$ with $\psi(0) = y$ and
$|s - t| - \mu - h \le \mathrm{dist}(\psi(s), \psi(t)) \le |s - t| + \mu$ for all $s, t \ge 0$. -/
theorem exists_rough_isometry_ray_of_isRoad {X : Type*} [MetricSpace X] {μ h : ℝ} {y : X}
    {α : ℕ → ℝ → X} {u : ℕ → X} (H : IsRoad μ h y α u) :
    ∃ ψ : ℝ → X, ψ 0 = y ∧ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
      |s - t| - μ - h ≤ dist (ψ s) (ψ t) ∧ dist (ψ s) (ψ t) ≤ |s - t| + μ := by
  classical
  have hex : ∀ s : ℝ, ∃ i : ℕ, s ≤ arcLength (α i) := fun s ↦ by
    obtain ⟨i, hi⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp H.tendsto_arcLength_atTop) s)
    exact ⟨i, hi i le_rfl⟩
  let idx : ℝ → ℕ := fun s ↦ Nat.find (hex s)
  have hidx : ∀ s : ℝ, s ≤ arcLength (α (idx s)) := fun s ↦ Nat.find_spec (hex s)
  let ψ : ℝ → X := fun s ↦ if 0 ≤ s then arcLengthParam (α (idx s)) s else y
  have hψ_nonneg : ∀ {s : ℝ}, 0 ≤ s → ψ s = arcLengthParam (α (idx s)) s := fun hs ↦ ite_eq_left hs
  refine ⟨ψ, (hψ_nonneg le_rfl).trans (arcLengthParam_zero (H.shortArc (idx 0)).toIsCurveJoining
    (H.shortArc (idx 0)).isRectifiableCurve), ?_⟩
  intro s t hs ht
  wlog hle : idx s ≤ idx t generalizing s t
  · rw [abs_sub_comm, dist_comm]; exact this ht hs (le_of_not_ge hle)
  rw [hψ_nonneg hs, hψ_nonneg ht]
  let xs := arcLengthParam (α (idx s)) s; let ys := arcLengthParam (α (idx t)) s
  let yt := arcLengthParam (α (idx t)) t
  have hs_j : s ∈ Icc 0 (arcLength (α (idx t))) :=
    ⟨hs, (hidx s).trans (H.monotone_arcLength hle)⟩
  have hd_mu : dist ys xs ≤ μ := H.dist_arcLengthParam_le hle ⟨hs, hidx s⟩
  have hd_lo := (H.shortArc (idx t)).abs_sub_sub_le_dist_arcLengthParam hs_j ⟨ht, hidx t⟩
  have hd_hi := (H.shortArc (idx t)).dist_arcLengthParam_le_abs_sub hs_j ⟨ht, hidx t⟩
  exact ⟨by linarith [dist_triangle ys xs yt],
    by linarith [dist_triangle xs ys yt, dist_comm xs ys]⟩

/-! ### Concatenated Rough Quasi-Geodesics along Roads -/

private lemma hasUnitSpeedOn_comp_sub {X : Type*} [PseudoEMetricSpace X] {g : ℝ → X}
    {a b c : ℝ} (hg : HasUnitSpeedOn g (Icc a b)) :
    HasUnitSpeedOn (fun t ↦ g (t - c)) (Icc (a + c) (b + c)) := by
  change HasConstantSpeedOnWith _ _ 1 at hg ⊢; rw [hasConstantSpeedOnWith_iff_ordered] at hg ⊢
  intro x hx y hy hxy
  have hxc : x - c ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hyc : y - c ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hinter1 : Icc (a + c) (b + c) ∩ Icc x y = Icc x y :=
    inter_eq_self_of_subset_right (Icc_subset_Icc hx.1 hy.2)
  have hinter2 : Icc a b ∩ Icc (x - c) (y - c) = Icc (x - c) (y - c) :=
    inter_eq_self_of_subset_right (Icc_subset_Icc hxc.1 hyc.2)
  have hmono : MonotoneOn (fun t : ℝ ↦ t - c) (Icc x y) := fun _ _ _ _ h ↦ sub_le_sub_right h c
  have himg : (fun t : ℝ ↦ t - c) '' Icc x y = Icc (x - c) (y - c) := by
    ext z; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨t, ⟨ht1, ht2⟩, htz⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨z + c, ⟨by linarith, by linarith⟩, add_sub_cancel_right z c⟩⟩
  rw [hinter1]; change eVariationOn (g ∘ fun t : ℝ ↦ t - c) (Icc x y) = _
  rw [eVariationOn.comp_eq_of_monotoneOn g _ hmono, himg, ← hinter2,
    hg hxc hyc (sub_le_sub_right hxy c)]
  congr 2; ring

private lemma hasUnitSpeedOn_congr {X : Type*} [PseudoEMetricSpace X] {f g : ℝ → X} {s : Set ℝ}
    (hf : HasUnitSpeedOn f s) (heq : EqOn f g s) : HasUnitSpeedOn g s := fun x hx y hy ↦ by
  rw [← eVariationOn.eq_of_eqOn (heq.mono inter_subset_left)]; exact hf hx hy

/-- Along a unit-speed curve $\gamma$ on $[a, b]$ ($a \le b$), the line integral of $\rho$ over
$\gamma_{[a, b]}$ equals $\int_{[a, b]} \rho(\gamma(t)) \, dt$. -/
theorem curveELIntegral_affineSubcurve_of_hasUnitSpeedOn {X : Type*} [MetricSpace X]
    {γ : ℝ → X} {a b : ℝ} (hunit : HasUnitSpeedOn γ (Icc a b)) (hab : a ≤ b) (ρ : X → ℝ≥0∞) :
    MeasureTheory.curveELIntegral ρ (Metric.affineSubcurve γ a b) =
      ∫⁻ t in Icc a b, ρ (γ t) := by
  have hvar : eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a) := by
    simpa [inter_self] using hunit ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have hbv : BoundedVariationOn γ (Icc a b) := by
    rw [BoundedVariationOn, hvar]; exact ENNReal.ofReal_ne_top
  have hcont : ContinuousOn γ (Icc a b) := hunit.lipschitzOnWith.continuousOn
  have hlen : (eVariationOn γ (Icc a b)).toReal = b - a := by
    rw [hvar, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hcomp := MeasureTheory.curveELIntegral_comp_of_monotoneOn (ρ := ρ)
    (φ := AffineMap.lineMap (k := ℝ) a b) hbv hcont
    (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
    (fun _ _ _ _ hxy ↦ by simp only [AffineMap.lineMap_apply_ring']; nlinarith) (by simp) (by simp)
  change MeasureTheory.curveELIntegral ρ (γ ∘ AffineMap.lineMap (k := ℝ) a b) = _
  rw [hcomp, hlen]
  have hnp : ∀ u ∈ Icc (0 : ℝ) (b - a),
      naturalParameterization γ (Icc a b) a u = γ (a + u) := fun u hu ↦ by
    have hau : a + u ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv : variationOnFromTo γ (Icc a b) a (a + u) = u := by
      simpa using (hasConstantSpeedOnWith_iff_variationOnFromTo_eq.mp hunit).2 ⟨le_rfl, hab⟩ hau
    have hnat := hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      ⟨le_rfl, hab⟩ hau
    rwa [hv] at hnat
  refine (setLIntegral_congr_fun measurableSet_Icc fun u hu ↦ congrArg ρ (hnp u hu)).trans ?_
  simpa only [preimage_const_add_Icc, sub_self] using
    (measurePreserving_add_left volume a).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft a) (fun t ↦ ρ (γ t)) (Icc a b)

private lemma exists_rough_quasiGeodesic_of_isRoad_aux {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {μ h h' : ℝ} {o : X} {α : ℕ → ℝ → X} {u : ℕ → X}
    (H : IsRoad μ h o α u) (hh' : 0 < h') (hhh' : h ≤ h') {n m : ℕ} (hnm : n ≤ m) :
    ∃ (T : ℝ) (γ : ℝ → X),
      arcLength (α n) ≤ T ∧ ContinuousOn γ (Icc 0 T) ∧ LipschitzOnWith 1 γ (Icc 0 T) ∧
      HasUnitSpeedOn γ (Icc 0 T) ∧ Metric.IsQuasiGeodesic 1 (3 * μ + 3 * h') γ 0 T ∧
      γ 0 = o ∧ γ T = u m ∧ γ (arcLength (α n)) = u n := by
  let Ln := arcLength (α n); let Lm := arcLength (α m)
  have hLn0 : 0 ≤ Ln := arcLength_nonneg (α n)
  have hLnLm : Ln ≤ Lm := H.monotone_arcLength hnm
  let w := arcLengthParam (α m) Ln
  have hdw : dist w (u n) ≤ μ := by
    have hd := H.dist_arcLengthParam_le hnm ⟨hLn0, le_rfl⟩
    rwa [arcLengthParam_arcLength (H.shortArc n).toIsCurveJoining
      (H.shortArc n).isRectifiableCurve] at hd
  obtain ⟨β, hβ⟩ := exists_isShortArc hh' (u n) w
  let lam := arcLength β
  have hlam0 : 0 ≤ lam := arcLength_nonneg β
  have hlam_le : lam ≤ μ + h' := by linarith [hβ.arcLength_le, dist_comm (u n) w]
  let T := Lm + lam
  let γ : ℝ → X := fun t ↦ if t ≤ Ln then arcLengthParam (α n) t
    else if t ≤ Ln + lam then arcLengthParam β (t - Ln) else arcLengthParam (α m) (t - lam)
  have hαn_L : arcLengthParam (α n) Ln = u n :=
    arcLengthParam_arcLength (H.shortArc n).toIsCurveJoining (H.shortArc n).isRectifiableCurve
  have hβ_0 : arcLengthParam β 0 = u n :=
    arcLengthParam_zero hβ.toIsCurveJoining hβ.isRectifiableCurve
  have hβ_lam : arcLengthParam β lam = w :=
    arcLengthParam_arcLength hβ.toIsCurveJoining hβ.isRectifiableCurve
  have heq1 : EqOn (arcLengthParam (α n)) γ (Icc 0 Ln) := fun t ht ↦ by
    dsimp only [γ]; rw [ite_eq_left ht.2]
  have heq2 : EqOn (fun t ↦ arcLengthParam β (t - Ln)) γ (Icc Ln (Ln + lam)) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with h1 h2
    · obtain rfl : t = Ln := le_antisymm h1 ht.1; rw [sub_self, hβ_0, hαn_L]
    · rfl
    · exact absurd ht.2 h2
  have heq3 : EqOn (fun t ↦ arcLengthParam (α m) (t - lam)) γ (Icc (Ln + lam) (Lm + lam)) :=
    fun t ht ↦ by
      by_cases h2 : t ≤ Ln + lam
      · obtain rfl : t = Ln + lam := le_antisymm h2 ht.1
        have hmid : γ (Ln + lam) = arcLengthParam β (Ln + lam - Ln) :=
          (heq2 ⟨by linarith, le_rfl⟩).symm
        dsimp only; rw [hmid, add_sub_cancel_left, hβ_lam, add_sub_cancel_right]
      · dsimp only [γ]; have h1 : ¬ t ≤ Ln := by linarith
        simp only [h1, h2, ↓reduceIte]
  have hunit1 : HasUnitSpeedOn γ (Icc 0 Ln) :=
    hasUnitSpeedOn_congr (hasUnitSpeedOn_arcLengthParam (H.shortArc n).isRectifiableCurve) heq1
  have hunit2 : HasUnitSpeedOn γ (Icc Ln (Ln + lam)) := by
    have hu := hasUnitSpeedOn_comp_sub (c := Ln)
      (hasUnitSpeedOn_arcLengthParam hβ.isRectifiableCurve)
    rw [zero_add, add_comm lam Ln] at hu; exact hasUnitSpeedOn_congr hu heq2
  have hunit3 : HasUnitSpeedOn γ (Icc (Ln + lam) (Lm + lam)) := by
    have hu : HasUnitSpeedOn (arcLengthParam (α m)) (Icc Ln Lm) := fun x hx y hy ↦ by
      have hsub : Icc Ln Lm ∩ Icc x y = Icc 0 Lm ∩ Icc x y := by
        rw [inter_eq_self_of_subset_right (Icc_subset_Icc hx.1 hy.2),
          inter_eq_self_of_subset_right (Icc_subset_Icc (hLn0.trans hx.1) hy.2)]
      rw [hsub]
      exact hasUnitSpeedOn_arcLengthParam (H.shortArc m).isRectifiableCurve
        ⟨hLn0.trans hx.1, hx.2⟩ ⟨hLn0.trans hy.1, hy.2⟩
    exact hasUnitSpeedOn_congr (hasUnitSpeedOn_comp_sub (c := lam) hu) heq3
  have hunit : HasUnitSpeedOn γ (Icc 0 T) := (hunit1.Icc_Icc hunit2).Icc_Icc hunit3
  have hlip : LipschitzOnWith 1 γ (Icc 0 T) := hunit.lipschitzOnWith
  have hγ0 : γ 0 = o := (heq1 ⟨le_rfl, hLn0⟩).symm.trans
    (arcLengthParam_zero (H.shortArc n).toIsCurveJoining (H.shortArc n).isRectifiableCurve)
  have hγLn : γ Ln = u n := (heq1 ⟨hLn0, le_rfl⟩).symm.trans hαn_L
  have hγT : γ T = u m := (heq3 ⟨by linarith, le_rfl⟩).symm.trans <| by
    dsimp only [T]; rw [add_sub_cancel_right]
    exact arcLengthParam_arcLength (H.shortArc m).toIsCurveJoining (H.shortArc m).isRectifiableCurve
  have hlow : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      t - s - (3 * μ + 3 * h') ≤ dist (γ s) (γ t) := by
    intro s hs t ht hst
    by_cases ht1 : t ≤ Ln
    · rw [← heq1 ⟨hs.1, hst.trans ht1⟩, ← heq1 ⟨hs.1.trans hst, ht1⟩]
      have hd := (H.shortArc n).abs_sub_sub_le_dist_arcLengthParam (s := s) (t := t)
        ⟨hs.1, hst.trans ht1⟩ ⟨hs.1.trans hst, ht1⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hd; linarith [H.nonneg_mu, hh'.le]
    · push Not at ht1; by_cases hs1 : s ≤ Ln
      · by_cases ht2 : t ≤ Ln + lam
        · rw [← heq1 ⟨hs.1, hs1⟩, ← heq2 ⟨ht1.le, ht2⟩]
          have hd1 := (H.shortArc n).sub_le_dist_arcLengthParam_target (s := s) ⟨hs.1, hs1⟩
          have hd2 := hβ.dist_source_arcLengthParam_le (s := t - Ln) ⟨by linarith, by linarith⟩
          linarith [dist_triangle (arcLengthParam (α n) s) (arcLengthParam β (t - Ln)) (u n),
            dist_comm (u n) (arcLengthParam β (t - Ln)), H.nonneg_mu]
        · push Not at ht2; rw [← heq1 ⟨hs.1, hs1⟩, ← heq3 ⟨ht2.le, ht.2⟩]
          have hd_road := H.dist_arcLengthParam_le hnm ⟨hs.1, hs1⟩
          have hd_m := (H.shortArc m).abs_sub_sub_le_dist_arcLengthParam (s := s) (t := t - lam)
            ⟨hs.1, hs1.trans hLnLm⟩ ⟨by linarith, by linarith [ht.2]⟩
          rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ t - lam - s)] at hd_m
          linarith [dist_triangle (arcLengthParam (α m) s) (arcLengthParam (α n) s)
            (arcLengthParam (α m) (t - lam)), H.nonneg_mu, hh'.le]
      · push Not at hs1; by_cases ht2 : t ≤ Ln + lam
        · rw [← heq2 ⟨hs1.le, hst.trans ht2⟩, ← heq2 ⟨(hs1.trans_le hst).le, ht2⟩]
          have hd := hβ.abs_sub_sub_le_dist_arcLengthParam (s := s - Ln) (t := t - Ln)
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          rw [show (s - Ln) - (t - Ln) = s - t by ring, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hst)] at hd; linarith [H.nonneg_mu, hh'.le]
        · push Not at ht2; by_cases hs2 : s ≤ Ln + lam
          · rw [← heq2 ⟨hs1.le, hs2⟩, ← heq3 ⟨ht2.le, ht.2⟩]
            have hd_m := (H.shortArc m).abs_sub_sub_le_dist_arcLengthParam (s := Ln) (t := t - lam)
              ⟨hLn0, hLnLm⟩ ⟨by linarith, by linarith [ht.2]⟩
            rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ t - lam - Ln)] at hd_m
            have hd_β := hβ.dist_source_arcLengthParam_le (s := s - Ln) ⟨by linarith, by linarith⟩
            linarith [dist_triangle w (u n) (arcLengthParam (α m) (t - lam)),
              dist_triangle (u n) (arcLengthParam β (s - Ln)) (arcLengthParam (α m) (t - lam)),
              H.nonneg_mu, hh'.le]
          · push Not at hs2
            rw [← heq3 ⟨hs2.le, hst.trans ht.2⟩, ← heq3 ⟨(hs2.trans_le hst).le, ht.2⟩]
            have hd := (H.shortArc m).abs_sub_sub_le_dist_arcLengthParam (s := s - lam)
              (t := t - lam) ⟨by linarith, by linarith [ht.2]⟩ ⟨by linarith, by linarith [ht.2]⟩
            rw [show (s - lam) - (t - lam) = s - t by ring, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hst)] at hd; linarith [H.nonneg_mu, hh'.le]
  refine ⟨T, γ, by linarith, hlip.continuousOn, hlip, hunit,
    ⟨by linarith, le_rfl, by linarith [H.nonneg_mu], fun s hs t ht ↦ ⟨?_, ?_⟩⟩, hγ0, hγT, hγLn⟩
  · rw [inv_one, one_mul]; rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]; exact hlow s hs t ht hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), dist_comm]; exact hlow t ht s hs hts
  · have hd : dist (γ s) (γ t) ≤ |s - t| := by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hlip.dist_le_mul s hs t ht
    linarith [H.nonneg_mu, hh'.le]

/-- **Concatenated Rough Quasi-Geodesic along a Road ($h > 0$)** (with explicit additive constant
$3\mu + 3h$): in any length space, given a $(\mu, h)$-road $\alpha_i : o \curvearrowright u_i$ with
$h > 0$ and $n \le m$, there exist $T \ge l(\alpha_n)$ and a unit-speed, $1$-Lipschitz, continuous
$(1, 3\mu + 3h)$-quasi-geodesic $\gamma$ on $[0, T]$ from $o$ to $u_m$ through $u_n$. -/
theorem exists_rough_quasiGeodesic_of_isRoad_pos {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {μ h : ℝ} {o : X} {α : ℕ → ℝ → X} {u : ℕ → X}
    (H : IsRoad μ h o α u) (hh : 0 < h) {n m : ℕ} (hnm : n ≤ m) :
    ∃ (T : ℝ) (γ : ℝ → X), arcLength (α n) ≤ T ∧ ContinuousOn γ (Icc 0 T) ∧
      LipschitzOnWith 1 γ (Icc 0 T) ∧ HasUnitSpeedOn γ (Icc 0 T) ∧
      Metric.IsQuasiGeodesic 1 (3 * μ + 3 * h) γ 0 T ∧
      γ 0 = o ∧ γ T = u m ∧ γ (arcLength (α n)) = u n :=
  exists_rough_quasiGeodesic_of_isRoad_aux H hh le_rfl hnm

/-- Rough quasi-geodesic additive constant $K(\mu, h)$ depending only on $\mu$ and $h$ ($3\mu + 3h$
when $h > 0$ and $3\mu + 3$ when $h \le 0$). -/
@[expose] noncomputable def roadQuasiGeodesicConst (μ h : ℝ) : ℝ :=
  if 0 < h then 3 * μ + 3 * h else 3 * μ + 3
/-- Definitional equation for `roadQuasiGeodesicConst`. -/
theorem roadQuasiGeodesicConst_def (μ h : ℝ) :
    roadQuasiGeodesicConst μ h = if 0 < h then 3 * μ + 3 * h else 3 * μ + 3 := rfl
/-- When $h > 0$, `roadQuasiGeodesicConst μ h = 3 * μ + 3 * h`. -/
@[simp, grind =] theorem roadQuasiGeodesicConst_of_pos {μ h : ℝ} (hh : 0 < h) :
    roadQuasiGeodesicConst μ h = 3 * μ + 3 * h := ite_eq_left hh
/-- For $\mu \ge 0$, `roadQuasiGeodesicConst μ h` is nonnegative. -/
theorem roadQuasiGeodesicConst_nonneg {μ h : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ roadQuasiGeodesicConst μ h := by
  rw [roadQuasiGeodesicConst_def]; split_ifs with hh <;> linarith

/-- **Concatenated Rough Quasi-Geodesic along a Road ($h \ge 0$)**: in any length space, given a
$(\mu, h)$-road $\alpha_i : o \curvearrowright u_i$ and $n \le m$, there exist $T \ge l(\alpha_n)$
and a unit-speed, $1$-Lipschitz, continuous
$(1, \mathrm{roadQuasiGeodesicConst}\,\mu\,h)$-quasi-geodesic $\gamma$ on $[0, T]$ from $o$ to
$u_m$ passing through $u_n$ at $l(\alpha_n)$. -/
theorem exists_rough_quasiGeodesic_of_isRoad {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {μ h : ℝ} {o : X} {α : ℕ → ℝ → X} {u : ℕ → X}
    (H : IsRoad μ h o α u) {n m : ℕ} (hnm : n ≤ m) :
    ∃ (T : ℝ) (γ : ℝ → X), arcLength (α n) ≤ T ∧ ContinuousOn γ (Icc 0 T) ∧
      LipschitzOnWith 1 γ (Icc 0 T) ∧ HasUnitSpeedOn γ (Icc 0 T) ∧
      Metric.IsQuasiGeodesic 1 (roadQuasiGeodesicConst μ h) γ 0 T ∧
      γ 0 = o ∧ γ T = u m ∧ γ (arcLength (α n)) = u n := by
  by_cases hh : 0 < h
  · rw [roadQuasiGeodesicConst_of_pos hh]; exact exists_rough_quasiGeodesic_of_isRoad_pos H hh hnm
  · have heq : roadQuasiGeodesicConst μ h = 3 * μ + 3 * 1 := by
      rw [roadQuasiGeodesicConst_def, ite_eq_right hh]; ring
    rw [heq]
    exact exists_rough_quasiGeodesic_of_isRoad_aux H zero_lt_one
      ((le_of_not_gt hh).trans zero_le_one) hnm

/-- Boundary-road specialization of `exists_rough_quasiGeodesic_of_isRoad`. -/
theorem IsRoadToBoundary.exists_rough_quasiGeodesic {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    {μ h : ℝ} {o : X} {ζ : Metric.GromovBoundary o} {α : ℕ → ℝ → X} {u : ℕ → X}
    (H : IsRoadToBoundary μ h o o ζ α u) {n m : ℕ} (hnm : n ≤ m) :
    ∃ (T : ℝ) (γ : ℝ → X), arcLength (α n) ≤ T ∧ ContinuousOn γ (Icc 0 T) ∧
      LipschitzOnWith 1 γ (Icc 0 T) ∧ HasUnitSpeedOn γ (Icc 0 T) ∧
      Metric.IsQuasiGeodesic 1 (roadQuasiGeodesicConst μ h) γ 0 T ∧
      γ 0 = o ∧ γ T = u m ∧ γ (arcLength (α n)) = u n :=
  exists_rough_quasiGeodesic_of_isRoad H.isRoad hnm
end Roads
end Papers.arxiv_2411_00906
