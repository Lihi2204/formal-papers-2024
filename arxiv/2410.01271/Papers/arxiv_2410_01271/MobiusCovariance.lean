module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Papers.arxiv_2410_01271.MobiusTransformations

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Sphere Pushforward and Weighted Laplacian Möbius Covariance

This module continues `Papers.«arxiv-2410.01271».MobiusTransformations` by proving the unit-sphere
surface-measure pushforward under $\varphi_a$ and the Möbius covariance formulas for the
$T_\alpha$-Laplacian and the Liu–Peng invariant Laplacian $\Delta_\gamma$ from
`arXiv:2410.01271v1` (`main.tex`, lines 780–796), unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.01271».mobiusMapSphere`,
  `Papers.«arxiv-2410.01271».map_withDensity_mobiusMapSphere_toSphere`,
  `Papers.«arxiv-2410.01271».integral_sphere_comp_mobiusMap`,
  `Papers.«arxiv-2410.01271».integral_sphere_mobiusPullback`: sphere change-of-variables and
  Poisson kernel pullback.
* `Papers.«arxiv-2410.01271».tAlpha_mobiusBracketPullback`,
  `Papers.«arxiv-2410.01271».tAlpha_mobiusBracketPullback_ball`,
  `Papers.«arxiv-2410.01271».liuPeng_mobiusPullback`,
  `Papers.«arxiv-2410.01271».liuPeng_opNorm_fderiv_mobiusPullback`: Möbius covariance of $T_\alpha$
  and $\Delta_\gamma$ (`\label{InvLapFor}`).
* `Papers.«arxiv-2410.01271».mobius_greenWeight_identity`: volume-integral weight transformation
  for the $T_\alpha$-Green potential.

## Source correspondence

* `main.tex` lines 780–796 (`\label{InvLapFor}`):
  `tAlpha_eq_four_div_one_sub_norm_sq_mul_liuPeng`, `tAlpha_mobiusBracketPullback`,
  `tAlpha_mobiusBracketPullback_ball`, `liuPeng_mobiusPullback`,
  `liuPeng_opNorm_fderiv_mobiusPullback`, `integral_sphere_mobiusPullback`,
  `mobius_greenWeight_identity`.

## Formalization notes

None.
-/

public section

noncomputable section

open EuclideanGeometry Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 4. Boundary Surface-Measure Transformation on `S^{n - 1}` -/

/-- Restriction of the Möbius involution $\varphi_a$ ($a \in \mathbb{B}^n$) to the unit sphere. -/
def mobiusMapSphere {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨mobiusMap a η.1, mapsTo_sphere_mobiusMap ha η.2⟩

/-- Definitional unfolding of `mobiusMapSphere`. -/
theorem mobiusMapSphere_def {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    mobiusMapSphere ha η = ⟨mobiusMap a η.1, mapsTo_sphere_mobiusMap ha η.2⟩ := by rfl

/-- Ambient coercion of `mobiusMapSphere`. -/
@[simp, grind =] theorem coe_mobiusMapSphere {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (mobiusMapSphere ha η : EuclideanSpace ℝ (Fin n)) = mobiusMap a η.1 := by rfl

/-- `mobiusMapSphere ha` is an involution on $\mathbb{S}^{n - 1}$. -/
theorem mobiusMapSphere_involutive {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Function.Involutive (mobiusMapSphere ha) := fun η ↦
  Subtype.ext (mobiusMap_involutive (mem_ball_zero_iff.mp ha)
    (mem_closedBall_zero_iff.mp (sphere_subset_closedBall η.2)))

/-- Iterated application of `mobiusMapSphere ha` is the identity. -/
@[simp, grind =] theorem mobiusMapSphere_mobiusMapSphere {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    mobiusMapSphere ha (mobiusMapSphere ha η) = η := mobiusMapSphere_involutive ha η

/-- `mobiusMapSphere ha` is continuous on $\mathbb{S}^{n - 1}$. -/
theorem continuous_mobiusMapSphere {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) : Continuous (mobiusMapSphere ha) :=
  ((continuousOn_mobiusMap_closedBall ha).comp_continuous continuous_subtype_val
    fun η ↦ sphere_subset_closedBall η.2).subtype_mk _

/-- `mobiusMapSphere ha` is Borel-measurable on $\mathbb{S}^{n - 1}$. -/
theorem measurable_mobiusMapSphere {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) : Measurable (mobiusMapSphere ha) :=
  (continuous_mobiusMapSphere ha).measurable

private def mobiusMapSphereMeasurableEquiv {n : ℕ} {a : Euc n} (ha : a ∈ Metric.ball 0 1) :
    Metric.sphere (0 : Euc n) 1 ≃ᵐ Metric.sphere (0 : Euc n) 1 where
  toFun := mobiusMapSphere ha
  invFun := mobiusMapSphere ha
  left_inv := mobiusMapSphere_involutive ha
  right_inv := mobiusMapSphere_involutive ha
  measurable_toFun := measurable_mobiusMapSphere ha
  measurable_invFun := measurable_mobiusMapSphere ha

@[simp] private lemma coe_mobiusMapSphereMeasurableEquiv {n : ℕ} {a : Euc n}
    (ha : a ∈ Metric.ball 0 1) (η : Metric.sphere (0 : Euc n) 1) :
    mobiusMapSphereMeasurableEquiv ha η = mobiusMapSphere ha η := rfl

private lemma normDet_comp_of_conformal {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L₁ : E →ₗ[ℝ] E) (L₂ : W →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hL₁ : ∀ u v : E, ⟪L₁ u, L₁ v⟫_ℝ = c ^ 2 * ⟪u, v⟫_ℝ) :
    (L₁.comp L₂).normDet = c ^ finrank ℝ W * L₂.normDet := by
  let b := stdOrthonormalBasis ℝ W
  have hgram : Matrix.gram ℝ ((L₁.comp L₂) <| b ·) = (c ^ 2) • Matrix.gram ℝ (L₂ <| b ·) := by
    ext i j; simp [Matrix.gram_apply, hL₁]
  have hsq1 := (L₁.comp L₂).normDet_sq_eq_det_gram b
  have hsq2 := L₂.normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq1 hsq2
  refine (sq_eq_sq₀ (L₁.comp L₂).normDet_nonneg
    (mul_nonneg (pow_nonneg hc _) L₂.normDet_nonneg)).mp ?_
  rw [hsq1, hgram, Matrix.det_smul, Fintype.card_fin, ← hsq2]; ring

private lemma mobiusSphere_hausdorff_key {n : ℕ} (hn : 1 ≤ n) {a v : Euc n}
    (ha : a ∈ Metric.ball 0 1) (hv : ‖v‖ = 1)
    {s : Set (Metric.sphere (0 : Euc n) 1)} (hs : MeasurableSet s)
    (hvs : ∀ x ∈ s, (x : Euc n) ≠ v) :
    μHE[n - 1] (((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' ((mobiusMapSphere ha) '' s)) =
      ∫⁻ η in s, ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1))
        ∂(volume : Measure (Euc n)).toSphere := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set ψ : (ℝ ∙ v)ᗮ → Euc n := stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → Euc n)
  set A : Set (Euc n) := ((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' s
  set t : Set (ℝ ∙ v)ᗮ := ψ ⁻¹' A
  have hemb := MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0 : Euc n)) (ε := 1)).measurableSet
  have hdψ : Differentiable ℝ ψ :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have ht : MeasurableSet t := (hemb.measurableSet_image.2 hs).preimage hdψ.continuous.measurable
  have hψ_sphere : ∀ w : (ℝ ∙ v)ᗮ, ψ w ∈ Metric.sphere (0 : Euc n) 1 :=
    fun w ↦ stereoInvFunAux_mem hv w.2
  have himgA : ψ '' t = A := image_preimage_eq_of_subset fun _ ⟨y, hy, hyx⟩ ↦
    hyx ▸ ⟨stereoToFun v y, congrArg Subtype.val (stereo_left_inv hv (hvs y hy))⟩
  have hdimW : finrank ℝ (ℝ ∙ v)ᗮ = n - 1 := by
    have hsum := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hv), finrank_euclideanSpace_fin] at hsum
    omega
  have hinjψ : InjOn ψ t := (Function.LeftInverse.injective (stereo_right_inv hv)).injOn
  have hinj_dψ : ∀ w ∈ t, Injective (fderiv ℝ ψ w) :=
    fun w _ ↦ TauCeti.injective_fderiv_stereoInvFunAux_comp_coe hv w
  set φψ : (ℝ ∙ v)ᗮ → Euc n := mobiusMap a ∘ ψ
  have hBψ : ∀ w : (ℝ ∙ v)ᗮ, 0 < mobiusBracketSq a (ψ w) := fun w ↦
    mobiusBracketSq_pos_of_lt_of_le ha' (mem_sphere_zero_iff_norm.mp (hψ_sphere w)).le
  have hdφψ : ∀ w ∈ t, DifferentiableAt ℝ φψ w := fun w _ ↦
    ((contDiffAt_mobiusMap (k := 1) (hBψ w).ne').differentiableAt one_ne_zero).comp w (hdψ w)
  have hinjφψ : InjOn φψ t := fun w₁ hw₁ w₂ hw₂ h ↦ hinjψ hw₁ hw₂
    (injOn_closedBall_mobiusMap ha (sphere_subset_closedBall (hψ_sphere w₁))
      (sphere_subset_closedBall (hψ_sphere w₂)) h)
  have hinj_dφψ : ∀ w ∈ t, Injective (fderiv ℝ φψ w) := fun w _ u₁ u₂ hu ↦ by
    rw [fderiv_comp w ((contDiffAt_mobiusMap (k := 1) (hBψ w).ne').differentiableAt one_ne_zero)
      (hdψ w), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hu
    have hq : 0 < (1 - ‖a‖ ^ 2) / mobiusBracketSq a (ψ w) :=
      div_pos (by nlinarith [norm_nonneg a]) (hBψ w)
    have h0 : ‖fderiv ℝ (mobiusMap a) (ψ w) (fderiv ℝ ψ w (u₁ - u₂))‖ = 0 := by
      rw [map_sub, map_sub, hu, sub_self, norm_zero]
    rw [norm_fderiv_mobiusMap_apply ha' (hBψ w).ne', mul_eq_zero] at h0
    exact sub_eq_zero.mp (TauCeti.injective_fderiv_stereoInvFunAux_comp_coe hv w
      (by simpa using norm_eq_zero.mp (h0.resolve_left hq.ne')))
  have himg_coe : ((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' ((mobiusMapSphere ha) '' s) =
      φψ '' t := by
    calc ((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' ((mobiusMapSphere ha) '' s)
        = mobiusMap a '' A := by
          ext z; simp only [A, mem_image]
          exact ⟨fun ⟨_, ⟨η, hη, rfl⟩, hz⟩ ↦ ⟨η.1, ⟨η, hη, rfl⟩, hz⟩,
            fun ⟨_, ⟨η, hη, rfl⟩, hz⟩ ↦ ⟨mobiusMapSphere ha η, ⟨η, hη, rfl⟩, hz⟩⟩
      _ = φψ '' t := by rw [← himgA, image_image]; rfl
  have harea1 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul ht hdφψ hinj_dφψ hinjφψ
    (fun _ ↦ 1)
  simp only [mul_one, hdimW] at harea1
  rw [setLIntegral_one] at harea1
  rw [himg_coe, harea1]
  let g : Euc n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖a - y‖ ^ 2) ^ (n - 1))
  have harea2 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul ht (fun w _ ↦ hdψ w)
    hinj_dψ hinjψ g
  rw [hdimW, himgA] at harea2
  have hcongr : ∫⁻ w in t, ENNReal.ofReal (fderiv ℝ φψ w).normDet =
      ∫⁻ w in t, ENNReal.ofReal (fderiv ℝ ψ w).normDet * g (ψ w) := by
    refine setLIntegral_congr_fun ht fun w _ ↦ ?_
    have hfd : (fderiv ℝ φψ w : (ℝ ∙ v)ᗮ →ₗ[ℝ] Euc n) =
        (fderiv ℝ (mobiusMap a) (ψ w) : Euc n →ₗ[ℝ] Euc n).comp (fderiv ℝ ψ w).toLinearMap := by
      rw [fderiv_comp w ((contDiffAt_mobiusMap (k := 1) (hBψ w).ne').differentiableAt one_ne_zero)
        (hdψ w)]; rfl
    have hq_nn : 0 ≤ (1 - ‖a‖ ^ 2) / mobiusBracketSq a (ψ w) :=
      div_nonneg (by nlinarith [norm_nonneg a]) (hBψ w).le
    rw [hfd, normDet_comp_of_conformal _ _ hq_nn (inner_fderiv_mobiusMap ha' (hBψ w).ne'),
      hdimW, mobiusBracketSq_of_norm_right_eq_one a (mem_sphere_zero_iff_norm.mp (hψ_sphere w)),
      mul_comm, ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)]
  rw [hcongr, ← harea2, TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    finrank_euclideanSpace_fin]
  have hcomap_eq : (Measure.comap ((↑) : Metric.sphere (0 : Euc n) 1 → Euc n)
      (μHE[n - 1] : Measure (Euc n))).restrict s =
      Measure.comap ((↑) : Metric.sphere (0 : Euc n) 1 → Euc n)
        ((μHE[n - 1] : Measure (Euc n)).restrict A) := by
    ext u hu
    rw [Measure.restrict_apply hu, hemb.comap_apply, hemb.comap_apply,
      Measure.restrict_apply (hemb.measurableSet_image.2 hu), ← image_inter Subtype.val_injective]
  rw [hcomap_eq]
  have hmap : Measure.map ((↑) : Metric.sphere (0 : Euc n) 1 → Euc n)
      (Measure.comap (↑) ((μHE[n - 1] : Measure (Euc n)).restrict A)) =
      (μHE[n - 1] : Measure (Euc n)).restrict A := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_restrict isClosed_sphere.measurableSet]
    congr 1
    exact inter_eq_right.mpr (by rintro _ ⟨η, _, rfl⟩; exact η.2)
  conv_lhs => rw [← hmap, hemb.lintegral_map]

/-- **Boundary Surface-Measure Transformation Theorem**: pushing forward `volume.toSphere` weighted
by $((1 - \|a\|^2)/\|a - \eta\|^2)^{n - 1}$ along `mobiusMapSphere ha` gives `volume.toSphere`. -/
theorem map_withDensity_mobiusMapSphere_toSphere {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).withDensity
        (fun η ↦ ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1)))).map
        (mobiusMapSphere ha) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Metric.sphere (0 : Euc 0) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim x.1 0] using x.2⟩
    ext s; simp [Set.eq_empty_of_isEmpty s]
  ext s' hs'
  rw [Measure.map_apply (measurable_mobiusMapSphere ha) hs',
    withDensity_apply _ (hs'.preimage (measurable_mobiusMapSphere ha))]
  set s := mobiusMapSphere ha ⁻¹' s'
  have hs : MeasurableSet s := hs'.preimage (measurable_mobiusMapSphere ha)
  have himg_s : mobiusMapSphere ha '' s = s' :=
    (mobiusMapSphere_involutive ha).surjective.image_preimage s'
  let v : Euc n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvneg : v ≠ -v := fun h ↦ by
    have h2 := congrArg (‖· + v‖) h
    simp only [neg_add_cancel, norm_zero, ← two_smul ℝ v, norm_smul, hv] at h2; norm_num at h2
  set p : Set (Metric.sphere (0 : Euc n) 1) := {x | x.1 = v}
  have hp : MeasurableSet p := measurableSet_eq_fun measurable_subtype_coe measurable_const
  have hemb := MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0 : Euc n)) (ε := 1)).measurableSet
  rw [← lintegral_inter_add_sdiff _ s hp,
    ← mobiusSphere_hausdorff_key hn ha (v := -v) (by simpa using hv) (hs.inter hp)
      (fun x hx ↦ hx.2.symm ▸ hvneg),
    ← mobiusSphere_hausdorff_key hn ha hv (hs.diff hp) (fun x hx ↦ hx.2),
    ← himg_s, TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    finrank_euclideanSpace_fin, hemb.comap_apply]
  have hpart : ((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' (mobiusMapSphere ha '' s) =
      (((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' (mobiusMapSphere ha '' (s ∩ p))) ∪
        (((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' (mobiusMapSphere ha '' (s \ p))) := by
    rw [← image_union, ← image_union, inter_union_sdiff]
  have hdisj : Disjoint
      (((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' (mobiusMapSphere ha '' (s ∩ p)))
      (((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' (mobiusMapSphere ha '' (s \ p))) :=
    (Set.disjoint_image_of_injective Subtype.val_injective
      (Set.disjoint_image_of_injective (mobiusMapSphere_involutive ha).injective
        ((disjoint_sdiff_self_right (x := p) (y := s)).mono_left inter_subset_right)))
  have hm2 : MeasurableSet
      (((↑) : Metric.sphere (0 : Euc n) 1 → Euc n) '' (mobiusMapSphere ha '' (s \ p))) :=
    hemb.measurableSet_image.2 ((mobiusMapSphereMeasurableEquiv ha).measurableEmbedding
      |>.measurableSet_image.2 (hs.diff hp))
  rw [hpart, measure_union hdisj hm2]

private lemma continuous_mobiusSphereWeight {n : ℕ} {a : Euc n} (ha : a ∈ Metric.ball 0 1) :
    Continuous (fun η : Metric.sphere (0 : Euc n) 1 ↦
      ((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1)) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  refine (continuous_const.div ((continuous_const.sub continuous_subtype_val).norm.pow 2)
    fun η ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))).pow (n - 1)
  intro heq; dsimp only at heq
  rw [heq, mem_sphere_zero_iff_norm.mp η.2] at ha'; exact lt_irrefl 1 ha'

private lemma mobiusSphereWeight_nonneg {n : ℕ} {a : Euc n} (ha : a ∈ Metric.ball 0 1)
    (η : Metric.sphere (0 : Euc n) 1) :
    0 ≤ ((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  exact pow_nonneg (div_nonneg (by nlinarith [norm_nonneg a]) (sq_nonneg _)) _

/-- Integrability equivalence on $\mathbb{S}^{n - 1}$ under `mobiusMap a` (normed-space
version). -/
theorem integrable_sphere_comp_mobiusMap_smul_iff {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f : EuclideanSpace ℝ (Fin n) → F} :
    Integrable
        (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1) • f (mobiusMap a η.1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ↔
      Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f ζ.1)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let w : Metric.sphere (0 : Euc n) 1 → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1))
  have hw_meas : Measurable w := (continuous_mobiusSphereWeight ha).measurable.ennreal_ofReal
  conv_rhs => rw [← map_withDensity_mobiusMapSphere_toSphere ha]
  rw [show mobiusMapSphere ha = ⇑(mobiusMapSphereMeasurableEquiv ha) from rfl,
    (mobiusMapSphereMeasurableEquiv ha).measurableEmbedding.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun η ↦ by
    simp [w, ENNReal.toReal_ofReal (mobiusSphereWeight_nonneg ha η)])

/-- Real-valued integrability equivalence on $\mathbb{S}^{n - 1}$ under `mobiusMap a`. -/
theorem integrable_sphere_comp_mobiusMap_iff {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    Integrable
        (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1) * f (mobiusMap a η.1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ↔
      Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f ζ.1)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  integrable_sphere_comp_mobiusMap_smul_iff ha

/-- Bochner change-of-variables formula on $\mathbb{S}^{n - 1}$ under `mobiusMap a`. -/
theorem integral_sphere_comp_mobiusMap_smul {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1) • f (mobiusMap a η.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let w : Metric.sphere (0 : Euc n) 1 → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1))
  have hw_meas : Measurable w := (continuous_mobiusSphereWeight ha).measurable.ennreal_ofReal
  conv_lhs => rw [← map_withDensity_mobiusMapSphere_toSphere ha]
  rw [show mobiusMapSphere ha = ⇑(mobiusMapSphereMeasurableEquiv ha) from rfl,
    (mobiusMapSphereMeasurableEquiv ha).measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun η ↦ by
    simp [w, ENNReal.toReal_ofReal (mobiusSphereWeight_nonneg ha η)])

/-- Real-valued change-of-variables formula on $\mathbb{S}^{n - 1}$ under `mobiusMap a`. -/
theorem integral_sphere_comp_mobiusMap {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((1 - ‖a‖ ^ 2) / ‖a - η.1‖ ^ 2) ^ (n - 1) * f (mobiusMap a η.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  integral_sphere_comp_mobiusMap_smul ha f

/-- Spherical integral transformation of $[a, \eta]^{-(n - 2 - \alpha)} u(\varphi_a(\eta))$ into
the $T_\alpha$-Poisson kernel integral. -/
theorem integral_sphere_mobiusPullback {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        mobiusBracket a η.1 ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap a η.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((1 - ‖a‖ ^ 2) ^ (1 + α) / ‖a - ζ.1‖ ^ ((n : ℝ) + α)) * u ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [integral_sphere_comp_mobiusMap ha
    (fun η ↦ mobiusBracket a η ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap a η))]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  have hζ_norm : ‖ζ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
  have hdist_pos : 0 < ‖a - ζ.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [h, hζ_norm] at ha'; exact lt_irrefl 1 ha')
  have hB_pos : 0 < mobiusBracketSq a ζ.1 := mobiusBracketSq_pos_of_lt_of_le ha' hζ_norm.le
  rw [mobiusMap_involutive ha' hζ_norm.le, mobiusBracket_mobiusMap ha'.le hB_pos.ne',
    mobiusBracket_of_norm_right_eq_one a hζ_norm, ← mul_assoc]
  congr 1
  rw [div_pow, ← Real.rpow_natCast (1 - ‖a‖ ^ 2) (n - 1),
    ← Real.rpow_natCast (‖a - ζ.1‖ ^ 2) (n - 1), ← Real.rpow_natCast ‖a - ζ.1‖ 2,
    ← Real.rpow_mul hdist_pos.le, Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat,
    Real.div_rpow ha1.le hdist_pos.le, div_mul_div_comm, ← Real.rpow_add ha1,
    ← Real.rpow_add hdist_pos]
  congr 1 <;> (congr 1; ring)

/-! ### 5. Möbius Covariance of `Δ`, `Δ_γ`, and `T_α` -/

private lemma laplacian_clm {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Euc n →L[ℝ] F) (y : Euc n) : Δ (⇑L) y = 0 := by
  rw [TauCeti.laplacian_eq_traceL,
    show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv]; simp

private lemma gradient_mobiusBracketSq {n : ℕ} (a y : Euc n) :
    ∇ (mobiusBracketSq a) y = (2 : ℝ) • (‖a‖ ^ 2 • y - a) := by
  rw [gradient, (hasFDerivAt_mobiusBracketSq a y).fderiv, map_smul, toDual_symm_innerSL]

private lemma norm_sub_smul_sq_eq_mobiusBracketSq {n : ℕ} (a y : Euc n) :
    ‖‖a‖ ^ 2 • y - a‖ ^ 2 = ‖a‖ ^ 2 * mobiusBracketSq a y := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm a y, mobiusBracketSq_def]; ring

private lemma laplacian_mobiusBracketSq {n : ℕ} (a y : Euc n) :
    Δ (mobiusBracketSq a) y = 2 * (n : ℝ) * ‖a‖ ^ 2 := by
  let f1 : Euc n → ℝ := fun _ ↦ 1
  let f2 : Euc n → ℝ := (‖a‖ ^ 2) • fun z : Euc n ↦ ‖z‖ ^ 2
  let f3 : Euc n → ℝ := (2 : ℝ) • ⇑(innerSL ℝ a)
  have hf1 : ContDiffAt ℝ 2 f1 y := contDiffAt_const
  have hf2 : ContDiffAt ℝ 2 f2 y := contDiffAt_const.smul (contDiff_norm_sq ℝ).contDiffAt
  have hf12 : ContDiffAt ℝ 2 (f1 + f2) y := hf1.add hf2
  have hf3 : ContDiffAt ℝ 2 f3 y := contDiffAt_const.smul (innerSL ℝ a).contDiff.contDiffAt
  rw [show mobiusBracketSq a = f1 + f2 - f3 from funext fun z ↦ by
      simp [f1, f2, f3, mobiusBracketSq_def],
    hf12.laplacian_sub hf3, hf1.laplacian_add hf2,
    laplacian_smul (‖a‖ ^ 2) (contDiff_norm_sq ℝ).contDiffAt,
    laplacian_smul (2 : ℝ) (innerSL ℝ a).contDiff.contDiffAt]
  simp only [f1, laplacian_const, Pi.zero_apply, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin, laplacian_clm, smul_eq_mul]; ring

private lemma gradient_mobiusBracketSq_rpow {n : ℕ} (s : ℝ) {a y : Euc n}
    (hy : mobiusBracketSq a y ≠ 0) :
    ∇ (fun z ↦ mobiusBracketSq a z ^ s) y =
      (2 * s * mobiusBracketSq a y ^ (s - 1)) • (‖a‖ ^ 2 • y - a) := by
  have hpos : 0 < mobiusBracketSq a y := (mobiusBracketSq_nonneg a y).lt_of_ne' hy
  have hd : HasFDerivAt (fun z ↦ mobiusBracketSq a z ^ s)
      ((2 * s * mobiusBracketSq a y ^ (s - 1)) • innerSL ℝ (‖a‖ ^ 2 • y - a)) y := by
    refine ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hpos.ne')).comp_hasFDerivAt y
      (hasFDerivAt_mobiusBracketSq a y)).congr_fderiv ?_
    ext v; simp; ring
  rw [gradient, hd.fderiv, map_smul, toDual_symm_innerSL]

private lemma laplacian_mobiusBracketSq_rpow {n : ℕ} (s : ℝ) {a y : Euc n}
    (hy : mobiusBracketSq a y ≠ 0) :
    Δ (fun z ↦ mobiusBracketSq a z ^ s) y =
      2 * s * (2 * s - 2 + (n : ℝ)) * ‖a‖ ^ 2 * mobiusBracketSq a y ^ (s - 1) := by
  have hpos : 0 < mobiusBracketSq a y := (mobiusBracketSq_nonneg a y).lt_of_ne' hy
  have hF : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ s) (mobiusBracketSq a y) :=
    contDiffAt_id.rpow_const_of_ne hpos.ne'
  have hq : ContDiffAt ℝ 2 (mobiusBracketSq a) y := (contDiff_mobiusBracketSq a).contDiffAt
  have hd1 : deriv (fun t : ℝ ↦ t ^ s) (mobiusBracketSq a y) =
      s * mobiusBracketSq a y ^ (s - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).deriv
  have hd2 : deriv (deriv fun t : ℝ ↦ t ^ s) (mobiusBracketSq a y) =
      s * (s - 1) * mobiusBracketSq a y ^ (s - 2) := by
    have hev : deriv (fun t : ℝ ↦ t ^ s) =ᶠ[𝓝 (mobiusBracketSq a y)]
        fun t ↦ s * t ^ (s - 1) := by
      filter_upwards [eventually_ne_nhds hpos.ne'] with t ht
      exact (Real.hasDerivAt_rpow_const (Or.inl ht)).deriv
    rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul s).deriv]; ring_nf
  have hnorm_grad : ‖∇ (mobiusBracketSq a) y‖ ^ 2 = 4 * ‖a‖ ^ 2 * mobiusBracketSq a y := by
    rw [gradient_mobiusBracketSq, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      norm_sub_smul_sq_eq_mobiusBracketSq]; ring
  have hrpow : mobiusBracketSq a y ^ (s - 2) * mobiusBracketSq a y =
      mobiusBracketSq a y ^ (s - 1) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  rw [show (fun z ↦ mobiusBracketSq a z ^ s) = (fun t : ℝ ↦ t ^ s) ∘ mobiusBracketSq a from rfl,
    hF.laplacian_comp hq, hd1, hd2, hnorm_grad, laplacian_mobiusBracketSq,
    show s * (s - 1) * mobiusBracketSq a y ^ (s - 2) * (4 * ‖a‖ ^ 2 * mobiusBracketSq a y) =
      4 * s * (s - 1) * ‖a‖ ^ 2 * (mobiusBracketSq a y ^ (s - 2) * mobiusBracketSq a y) by ring,
    hrpow]
  ring

private lemma laplacian_mobiusMap {n : ℕ} {a y : Euc n} (hy : mobiusBracketSq a y ≠ 0) :
    mobiusBracketSq a y • Δ (mobiusMap a) y =
      (2 * ((n : ℝ) - 2)) • fderiv ℝ (mobiusMap a) y (‖a‖ ^ 2 • y - a) := by
  have hpos : 0 < mobiusBracketSq a y := (mobiusBracketSq_nonneg a y).lt_of_ne' hy
  let cN : Euc n → ℝ := fun z ↦ 1 + ‖z‖ ^ 2 - 2 * ⟪a, z⟫_ℝ
  let N : Euc n → Euc n := fun z ↦ cN z • a - (1 - ‖a‖ ^ 2) • z
  have heq : mobiusMap a =ᶠ[𝓝 y] fun z ↦ mobiusBracketSq a z ^ (-1 : ℝ) • N z := by
    filter_upwards [isOpen_ne_fun (contDiff_mobiusBracketSq (k := 0) a).continuous
      continuous_const |>.mem_nhds hy] with z _
    rw [Real.rpow_neg_one, mobiusMap_eq_smul_sub]
  rw [(laplacian_congr_nhds heq).eq_of_nhds]
  have hcoef_c : ContDiffAt ℝ 2 cN y :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sub
      (contDiff_const.mul (innerSL ℝ a).contDiff)).contDiffAt
  have hfB : ContDiffAt ℝ 2 (fun z ↦ mobiusBracketSq a z ^ (-1 : ℝ)) y :=
    (contDiff_mobiusBracketSq a).contDiffAt.rpow_const_of_ne hy
  have h1 : ContDiffAt ℝ 2 (fun z : Euc n ↦ cN z • a) y := hcoef_c.smul contDiffAt_const
  have h2 : ContDiffAt ℝ 2 ((1 - ‖a‖ ^ 2) • (id : Euc n → Euc n)) y :=
    contDiffAt_id.const_smul (1 - ‖a‖ ^ 2)
  have hfN : ContDiffAt ℝ 2 N y := h1.sub h2
  have hΔN : Δ N y = (2 * (n : ℝ)) • a := by
    let g1 : Euc n → ℝ := (fun _ ↦ (1 : ℝ)) + (fun z : Euc n ↦ ‖z‖ ^ 2)
    let g2 : Euc n → ℝ := (2 : ℝ) • ⇑(innerSL ℝ a)
    have hc1 : ContDiffAt ℝ 2 g1 y := contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt
    have hc2 : ContDiffAt ℝ 2 g2 y := contDiffAt_const.smul (innerSL ℝ a).contDiff.contDiffAt
    have hΔinner : Δ (⇑(innerSL ℝ a)) y = 0 := laplacian_clm (innerSL ℝ a) y
    have hΔcoef : Δ cN y = 2 * (n : ℝ) := by
      rw [show cN = g1 - g2 from funext fun z ↦ by simp [cN, g1, g2], hc1.laplacian_sub hc2,
        (contDiffAt_const (c := (1 : ℝ))).laplacian_add (contDiff_norm_sq ℝ).contDiffAt,
        laplacian_smul (2 : ℝ) (innerSL ℝ a).contDiff.contDiffAt, hΔinner]
      simp [TauCeti.laplacian_norm_sq]
    have hΔid : Δ (id : Euc n → Euc n) y = 0 := laplacian_clm (ContinuousLinearMap.id ℝ (Euc n)) y
    rw [show N = (fun z : Euc n ↦ cN z • a) - ((1 - ‖a‖ ^ 2) • (id : Euc n → Euc n)) from rfl,
      h1.laplacian_sub h2, hcoef_c.laplacian_fun_smul contDiffAt_const,
      laplacian_smul (1 - ‖a‖ ^ 2) contDiffAt_id, hΔcoef, hΔid]
    simp
  have hfderivN : ∀ v : Euc n, fderiv ℝ N y v = (2 * ⟪y - a, v⟫_ℝ) • a - (1 - ‖a‖ ^ 2) • v :=
    fun v ↦ by
      have hcoef : HasFDerivAt cN ((2 : ℝ) • innerSL ℝ (y - a)) y := by
        refine (((hasFDerivAt_const (1 : ℝ) y).add (hasStrictFDerivAt_norm_sq y).hasFDerivAt).sub
          (((innerSL ℝ a).hasFDerivAt (x := y)).const_mul 2)).congr_fderiv ?_
        ext w; simp; ring
      have hdN : HasFDerivAt N _ y :=
        (hcoef.smul_const a).sub ((hasFDerivAt_id y).const_smul (1 - ‖a‖ ^ 2))
      rw [hdN.fderiv]; simp [inner_sub_left]
  rw [hfB.laplacian_fun_smul hfN, hΔN, gradient_mobiusBracketSq_rpow (-1) hy,
    laplacian_mobiusBracketSq_rpow (-1) hy, map_smul, hfderivN (‖a‖ ^ 2 • y - a),
    fderiv_mobiusMap_apply hy (‖a‖ ^ 2 • y - a), mobiusMap_eq_smul_sub a y,
    real_inner_self_eq_norm_sq (‖a‖ ^ 2 • y - a), norm_sub_smul_sq_eq_mobiusBracketSq,
    Real.rpow_neg_one, show mobiusBracketSq a y ^ (-1 - 1 : ℝ) = (mobiusBracketSq a y ^ 2)⁻¹ by
      rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]]
  dsimp only [N, cN]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [real_inner_comm a y]
  match_scalars
  · field_simp [hy]; rw [mobiusBracketSq_def]; ring
  · field_simp [hy]; ring

private lemma fderiv_mobiusMap_radial_combo {n : ℕ} {a y : Euc n}
    (hy : mobiusBracketSq a y ≠ 0) :
    (1 - ‖y‖ ^ 2) • fderiv ℝ (mobiusMap a) y (‖a‖ ^ 2 • y - a) +
        mobiusBracketSq a y • fderiv ℝ (mobiusMap a) y y =
      (1 - ‖a‖ ^ 2) • mobiusMap a y := by
  have hlin : (1 - ‖y‖ ^ 2) • fderiv ℝ (mobiusMap a) y (‖a‖ ^ 2 • y - a) +
      mobiusBracketSq a y • fderiv ℝ (mobiusMap a) y y =
      fderiv ℝ (mobiusMap a) y ((1 - ‖y‖ ^ 2) • (‖a‖ ^ 2 • y - a) + mobiusBracketSq a y • y) := by
    rw [map_add, map_smul, map_smul]
  set W := (1 - ‖y‖ ^ 2) • (‖a‖ ^ 2 • y - a) + mobiusBracketSq a y • y
  have hW : W = (1 + ‖a‖ ^ 2 - 2 * ⟪a, y⟫_ℝ) • y - (1 - ‖y‖ ^ 2) • a := by
    dsimp only [W]; rw [mobiusBracketSq_def]; module
  have hi1 : ⟪‖a‖ ^ 2 • y - a, W⟫_ℝ = mobiusBracketSq a y * (‖a‖ ^ 2 - ⟪a, y⟫_ℝ) := by
    rw [hW, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      mobiusBracketSq_def]
    simp only [real_inner_comm a y]; ring
  have hi2 : ⟪y - a, W⟫_ℝ =
      ‖y‖ ^ 2 - 2 * ⟪a, y⟫_ℝ - ‖a‖ ^ 2 * ⟪a, y⟫_ℝ - ‖y‖ ^ 2 * ⟪a, y⟫_ℝ +
        2 * ⟪a, y⟫_ℝ ^ 2 + ‖a‖ ^ 2 := by
    rw [hW, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [real_inner_comm a y]; ring
  rw [hlin, fderiv_mobiusMap_apply hy W, hi1, hi2, hW, mobiusMap_eq_smul_sub a y]
  match_scalars <;> field_simp [hy] <;> ring

private lemma laplacian_comp_mobiusMap {n : ℕ} {a y : Euc n}
    (ha : ‖a‖ < 1) (hy : mobiusBracketSq a y ≠ 0) {u : Euc n → ℝ}
    (hu : ContDiffAt ℝ 2 u (mobiusMap a y)) :
    Δ (u ∘ mobiusMap a) y =
      ((1 - ‖a‖ ^ 2) / mobiusBracketSq a y) ^ 2 * Δ u (mobiusMap a y) +
        ⟪∇ u (mobiusMap a y), Δ (mobiusMap a) y⟫_ℝ := by
  set φ := mobiusMap a
  have hB : 0 < mobiusBracketSq a y := (mobiusBracketSq_nonneg a y).lt_of_ne' hy
  set q := (1 - ‖a‖ ^ 2) / mobiusBracketSq a y
  have hq : 0 < q := div_pos (by nlinarith [norm_nonneg a]) hB
  have hφ2 : ContDiffAt ℝ 2 φ y := contDiffAt_mobiusMap hy
  have hg' : DifferentiableAt ℝ (fderiv ℝ (u ∘ φ)) y :=
    ((hu.comp y hφ2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) (φ y) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hφd : DifferentiableAt ℝ φ y := hφ2.differentiableAt (by norm_num)
  set b := stdOrthonormalBasis ℝ (Euc n)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hg']
  have hterm : ∀ i, fderiv ℝ (fun z ↦ fderiv ℝ (u ∘ φ) z (b i)) y (b i) =
      iteratedFDeriv ℝ 2 u (φ y) ![fderiv ℝ φ y (b i), fderiv ℝ φ y (b i)] +
        fderiv ℝ u (φ y) (iteratedFDeriv ℝ 2 φ y ![b i, b i]) := fun i ↦ by
    have hopen : IsOpen {z : Euc n | mobiusBracketSq a z ≠ 0} :=
      isOpen_ne_fun (contDiff_mobiusBracketSq (k := 0) a).continuous continuous_const
    have hfd : (fun z ↦ fderiv ℝ (u ∘ φ) z (b i)) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ u (φ z) (fderiv ℝ φ z (b i)) := by
      filter_upwards [hopen.mem_nhds hy, hφ2.continuousAt.eventually (hu.eventually (by simp))]
        with z hz huz
      have hφz : DifferentiableAt ℝ φ z :=
        (contDiffAt_mobiusMap (k := 2) hz).differentiableAt (by norm_num)
      rw [fderiv_comp z (huz.differentiableAt (by norm_num)) hφz, ContinuousLinearMap.comp_apply]
    rw [hfd.fderiv_eq, show (fun z ↦ fderiv ℝ u (φ z) (fderiv ℝ φ z (b i))) =
        fun z ↦ ((fderiv ℝ u ∘ φ) z) (fderiv ℝ φ z (b i)) from rfl,
      fderiv_clm_apply (hu'.comp y hφd) (hφ'.clm_apply (differentiableAt_const (b i))),
      fderiv_comp y hu' hφd, fderiv_clm_apply hφ' (differentiableAt_const (b i))]
    simp [iteratedFDeriv_two_apply, add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← map_sum,
    ← congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis φ b) y]
  rw [show fderiv ℝ u (φ y) (Δ φ y) = ⟪∇ u (φ y), Δ φ y⟫_ℝ by
    rw [gradient, InnerProductSpace.toDual_symm_apply]]
  congr 1
  let li : Euc n →ₗᵢ[ℝ] Euc n :=
    { toLinearMap := q⁻¹ • (fderiv ℝ φ y).toLinearMap
      norm_map' := fun v ↦ by
        simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hq.le), φ, norm_fderiv_mobiusMap_apply ha hy]
        exact inv_mul_cancel_left₀ hq.ne' ‖v‖ }
  let lie : Euc n ≃ₗᵢ[ℝ] Euc n :=
    { toLinearEquiv := LinearEquiv.ofInjectiveEndo li.toLinearMap li.injective
      norm_map' := li.norm_map }
  let b' := b.map lie
  have hb_smul : ∀ i, fderiv ℝ φ y (b i) = q • b' i := fun i ↦ by
    have hb_eq : (b' i : Euc n) = li (b i) := by
      simp [b', lie]; rfl
    rw [hb_eq]; dsimp only [li]; simp [smul_smul, mul_inv_cancel₀ hq.ne']
  have hbilin : ∀ i, iteratedFDeriv ℝ 2 u (φ y) ![fderiv ℝ φ y (b i), fderiv ℝ φ y (b i)] =
      q ^ 2 * iteratedFDeriv ℝ 2 u (φ y) ![b' i, b' i] := fun i ↦ by
    let M := iteratedFDeriv ℝ 2 u (φ y)
    let w : Fin 2 → Euc n := ![b' i, b' i]
    rw [show ![fderiv ℝ φ y (b i), fderiv ℝ φ y (b i)] = fun j ↦ q • w j by
      ext j; fin_cases j <;> simp [w, hb_smul]]
    change M (fun j ↦ q • w j) = q ^ 2 * M w
    rw [M.map_smul_univ]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  simp_rw [hbilin, ← Finset.mul_sum]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b') (φ y)]

/-- Smoothness of the bracket-weighted Möbius pullback $w \mapsto [a, w]^p u(\varphi_a(w))$. -/
theorem contDiffAt_mobiusBracketPullback {n : ℕ} {k : ℕ∞ω} (p : ℝ)
    {a y : EuclideanSpace ℝ (Fin n)} (hy : mobiusBracketSq a y ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ k u (mobiusMap a y)) :
    ContDiffAt ℝ k (fun w ↦ mobiusBracket a w ^ p * u (mobiusMap a w)) y :=
  ((contDiffAt_mobiusBracket hy).rpow_const_of_ne
    (by rw [mobiusBracket_def]
        exact (Real.sqrt_pos.mpr ((mobiusBracketSq_nonneg a y).lt_of_ne' hy)).ne')).mul
    (hu.comp y (contDiffAt_mobiusMap hy))

/-- **Möbius Covariance of the $T_\alpha$-Operator** (bracket-weight form): for $\|a\| < 1$,
$[a, y]^2 \neq 0$, and $u$ of class $C^2$ at $z = \varphi_a(y)$, setting
$v(w) = [a, w]^{-(n - 2 - \alpha)} u(\varphi_a(w))$ yields
$T_\alpha v(y) = \frac{1 - \|a\|^2}{[a, y]^{n - \alpha}} (T_\alpha u)(\varphi_a(y))$. -/
theorem tAlpha_mobiusBracketPullback {n : ℕ} (α : ℝ)
    {a y : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ < 1) (hy : mobiusBracketSq a y ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ 2 u (mobiusMap a y)) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun w ↦ mobiusBracket a w ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap a w)
    let z := mobiusMap a y
    (1 - ‖y‖ ^ 2) * Δ v y + 2 * α * ⟪y, ∇ v y⟫_ℝ + ((n : ℝ) - 2 - α) * α * v y =
      ((1 - ‖a‖ ^ 2) / mobiusBracket a y ^ ((n : ℝ) - α)) *
        ((1 - ‖z‖ ^ 2) * Δ u z + 2 * α * ⟪z, ∇ u z⟫_ℝ + ((n : ℝ) - 2 - α) * α * u z) := by
  intro v z
  set s : ℝ := -((n : ℝ) - 2 - α) / 2
  have hB : 0 < mobiusBracketSq a y := (mobiusBracketSq_nonneg a y).lt_of_ne' hy
  have hrpow_eq : ∀ w : Euc n,
      mobiusBracket a w ^ (-((n : ℝ) - 2 - α)) = mobiusBracketSq a w ^ s := fun w ↦ by
    rw [mobiusBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (mobiusBracketSq_nonneg a w)]
    dsimp only [s]; ring_nf
  have hv_eq : v = fun w ↦ mobiusBracketSq a w ^ s * (u ∘ mobiusMap a) w :=
    funext fun w ↦ by dsimp only [v, Function.comp_apply]; rw [hrpow_eq]
  have hfW : ContDiffAt ℝ 2 (fun w ↦ mobiusBracketSq a w ^ s) y :=
    (contDiff_mobiusBracketSq a).contDiffAt.rpow_const_of_ne hy
  have hfU : ContDiffAt ℝ 2 (u ∘ mobiusMap a) y := hu.comp y (contDiffAt_mobiusMap hy)
  have hgrad_comp : ∀ w : Euc n, ⟪w, ∇ (u ∘ mobiusMap a) y⟫_ℝ =
      ⟪fderiv ℝ (mobiusMap a) y w, ∇ u z⟫_ℝ := fun w ↦ by
    have hd : HasFDerivAt (u ∘ mobiusMap a) ((fderiv ℝ u z).comp (fderiv ℝ (mobiusMap a) y)) y :=
      (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
        ((contDiffAt_mobiusMap (k := 1) hy).differentiableAt one_ne_zero).hasFDerivAt
    rw [real_inner_comm, gradient, hd.fderiv, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.comp_apply, ← InnerProductSpace.toDual_symm_apply, ← gradient,
      real_inner_comm]
  have hgrad_v : ∇ v y =
      u z • ∇ (fun w ↦ mobiusBracketSq a w ^ s) y +
        mobiusBracketSq a y ^ s • ∇ (u ∘ mobiusMap a) y := by
    have hdV : HasFDerivAt v
        ((mobiusBracketSq a y ^ s) • fderiv ℝ (u ∘ mobiusMap a) y +
          (u ∘ mobiusMap a) y • fderiv ℝ (fun w ↦ mobiusBracketSq a w ^ s) y) y := by
      rw [show v = (fun w ↦ mobiusBracketSq a w ^ s) * (u ∘ mobiusMap a) from hv_eq]
      exact ((hfW.differentiableAt (by norm_num)).hasFDerivAt).mul
        ((hfU.differentiableAt (by norm_num)).hasFDerivAt)
    rw [gradient, hdV.fderiv, map_add, map_smul, map_smul]; dsimp only [z]; rw [add_comm]; rfl
  rw [hgrad_v, hv_eq, hfW.laplacian_fun_mul hfU, laplacian_comp_mobiusMap ha hy hu,
    laplacian_mobiusBracketSq_rpow s hy, gradient_mobiusBracketSq_rpow s hy,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, hgrad_comp, hgrad_comp y,
    real_inner_comm (Δ (mobiusMap a) y) (∇ u (mobiusMap a y))]
  have hΔφ : Δ (mobiusMap a) y =
      (2 * ((n : ℝ) - 2) * (mobiusBracketSq a y)⁻¹) •
        fderiv ℝ (mobiusMap a) y (‖a‖ ^ 2 • y - a) := by
    simpa [smul_smul, inv_mul_cancel₀ hy, mul_comm] using
      congrArg ((mobiusBracketSq a y)⁻¹ • ·) (laplacian_mobiusMap hy)
  rw [hΔφ, real_inner_smul_left]
  have hs1 : mobiusBracketSq a y ^ s * (mobiusBracketSq a y)⁻¹ = mobiusBracketSq a y ^ (s - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hB]; ring_nf
  have hs2 : mobiusBracketSq a y ^ s = mobiusBracketSq a y ^ (s - 1) * mobiusBracketSq a y := by
    rw [← Real.rpow_add_one hB.ne']; congr 1; ring
  have h2s : 2 * s = -((n : ℝ) - 2 - α) := by dsimp only [s]; ring
  have hvec_inner :
      ((1 - ‖y‖ ^ 2) * mobiusBracketSq a y ^ s * (2 * ((n : ℝ) - 2) * (mobiusBracketSq a y)⁻¹) +
        (1 - ‖y‖ ^ 2) * 2 * (2 * s * mobiusBracketSq a y ^ (s - 1))) *
        ⟪fderiv ℝ (mobiusMap a) y (‖a‖ ^ 2 • y - a), ∇ u z⟫_ℝ +
      2 * α * (mobiusBracketSq a y ^ s * ⟪fderiv ℝ (mobiusMap a) y y, ∇ u z⟫_ℝ) =
      2 * α * (1 - ‖a‖ ^ 2) * mobiusBracketSq a y ^ (s - 1) * ⟪z, ∇ u z⟫_ℝ := by
    have hrad := congrArg (⟪·, ∇ u z⟫_ℝ) (fderiv_mobiusMap_radial_combo hy)
    simp only [inner_add_left, real_inner_smul_left] at hrad
    calc
      _ = 2 * α * mobiusBracketSq a y ^ (s - 1) *
            ((1 - ‖y‖ ^ 2) * ⟪fderiv ℝ (mobiusMap a) y (‖a‖ ^ 2 • y - a), ∇ u z⟫_ℝ +
              mobiusBracketSq a y * ⟪fderiv ℝ (mobiusMap a) y y, ∇ u z⟫_ℝ) := by
          rw [show (1 - ‖y‖ ^ 2) * mobiusBracketSq a y ^ s *
                (2 * ((n : ℝ) - 2) * (mobiusBracketSq a y)⁻¹) =
              (1 - ‖y‖ ^ 2) * 2 * ((n : ℝ) - 2) *
                (mobiusBracketSq a y ^ s * (mobiusBracketSq a y)⁻¹) by ring, hs1, hs2, h2s]; ring
      _ = _ := by rw [hrad]; dsimp only [z]; ring
  have hBs1 : mobiusBracketSq a y ^ (s - 1) = (mobiusBracket a y ^ ((n : ℝ) - α))⁻¹ := by
    rw [mobiusBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le, ← Real.rpow_neg hB.le]
    congr 1; dsimp only [s]; ring
  have hBs2 : mobiusBracketSq a y ^ s * ((1 - ‖a‖ ^ 2) / mobiusBracketSq a y) ^ 2 =
      (1 - ‖a‖ ^ 2) ^ 2 * mobiusBracketSq a y ^ (s - 1) / mobiusBracketSq a y := by
    rw [div_pow, hs2]; field_simp [hy]
  have hy_in : ⟪y, ‖a‖ ^ 2 • y - a⟫_ℝ = ‖a‖ ^ 2 * ‖y‖ ^ 2 - ⟪a, y⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm a y]
  dsimp only [Function.comp_apply, z]
  calc
    _ = (1 - ‖y‖ ^ 2) * (mobiusBracketSq a y ^ s * ((1 - ‖a‖ ^ 2) / mobiusBracketSq a y) ^ 2) *
          Δ u (mobiusMap a y) +
        (((1 - ‖y‖ ^ 2) * mobiusBracketSq a y ^ s *
              (2 * ((n : ℝ) - 2) * (mobiusBracketSq a y)⁻¹) +
            (1 - ‖y‖ ^ 2) * 2 * (2 * s * mobiusBracketSq a y ^ (s - 1))) *
            ⟪fderiv ℝ (mobiusMap a) y (‖a‖ ^ 2 • y - a), ∇ u (mobiusMap a y)⟫_ℝ +
          2 * α * (mobiusBracketSq a y ^ s *
            ⟪fderiv ℝ (mobiusMap a) y y, ∇ u (mobiusMap a y)⟫_ℝ)) +
        ((1 - ‖y‖ ^ 2) * (2 * s * (2 * s - 2 + (n : ℝ)) * ‖a‖ ^ 2 *
              mobiusBracketSq a y ^ (s - 1)) +
          2 * α * (2 * s * mobiusBracketSq a y ^ (s - 1) * ⟪y, ‖a‖ ^ 2 • y - a⟫_ℝ) +
          ((n : ℝ) - 2 - α) * α * mobiusBracketSq a y ^ s) * u (mobiusMap a y) := by ring
    _ = ((1 - ‖a‖ ^ 2) / mobiusBracket a y ^ ((n : ℝ) - α)) *
          ((1 - ‖mobiusMap a y‖ ^ 2) * Δ u (mobiusMap a y) +
            2 * α * ⟪mobiusMap a y, ∇ u (mobiusMap a y)⟫_ℝ +
            ((n : ℝ) - 2 - α) * α * u (mobiusMap a y)) := by
          dsimp only [z] at hvec_inner
          rw [hvec_inner, hBs2, hs2, hy_in, h2s, one_sub_norm_sq_mobiusMap hy, hBs1]
          field_simp [hy]; rw [mobiusBracketSq_def]; ring

/-- Specialization of `tAlpha_mobiusBracketPullback` to $a, y \in \mathbb{B}^n$. -/
theorem tAlpha_mobiusBracketPullback_ball {n : ℕ} (α : ℝ)
    {a y : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ 2 u (mobiusMap a y)) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun w ↦ mobiusBracket a w ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap a w)
    let z := mobiusMap a y
    (1 - ‖y‖ ^ 2) * Δ v y + 2 * α * ⟪y, ∇ v y⟫_ℝ + ((n : ℝ) - 2 - α) * α * v y =
      ((1 - ‖a‖ ^ 2) / mobiusBracket a y ^ ((n : ℝ) - α)) *
        ((1 - ‖z‖ ^ 2) * Δ u z + 2 * α * ⟪z, ∇ u z⟫_ℝ + ((n : ℝ) - 2 - α) * α * u z) :=
  tAlpha_mobiusBracketPullback α (mem_ball_zero_iff.mp ha)
    (mobiusBracketSq_pos_of_lt_of_le (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hy).le).ne' hu

/-- Pointwise relation $T_\alpha u(x) = \frac{4}{1 - \|x\|^2} \Delta_{\alpha / 2} u(x)$ on
$\|x\| < 1$. -/
theorem tAlpha_eq_four_div_one_sub_norm_sq_mul_liuPeng {n : ℕ} (α : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (1 - ‖x‖ ^ 2) * Δ u x + 2 * α * ⟪x, ∇ u x⟫_ℝ + ((n : ℝ) - 2 - α) * α * u x =
      4 / (1 - ‖x‖ ^ 2) *
        ((1 - ‖x‖ ^ 2) *
          ((1 - ‖x‖ ^ 2) / 4 * Δ u x + (α / 2) * ⟪x, ∇ u x⟫_ℝ +
            (α / 2) * ((n : ℝ) / 2 - 1 - α / 2) * u x)) := by
  have hx1 : 1 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
  field_simp [hx1]; ring

/-- **Liu–Peng Covariance of $\Delta_\gamma$** (explicit bracket-ratio form). -/
theorem liuPeng_mobiusPullback {n : ℕ} (γ : ℝ)
    {a y : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ < 1) (hy : mobiusBracketSq a y ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ 2 u (mobiusMap a y)) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun η ↦ ((1 - ‖a‖ ^ 2) / mobiusBracketSq a η) ^ (((n : ℝ) - 2 - 2 * γ) / 2) *
        u (mobiusMap a η)
    let z := mobiusMap a y
    (1 - ‖y‖ ^ 2) *
        ((1 - ‖y‖ ^ 2) / 4 * Δ w y + γ * ⟪y, ∇ w y⟫_ℝ + γ * ((n : ℝ) / 2 - 1 - γ) * w y) =
      ((1 - ‖a‖ ^ 2) / mobiusBracketSq a y) ^ (((n : ℝ) - 2 - 2 * γ) / 2) *
        ((1 - ‖z‖ ^ 2) *
          ((1 - ‖z‖ ^ 2) / 4 * Δ u z + γ * ⟪z, ∇ u z⟫_ℝ + γ * ((n : ℝ) / 2 - 1 - γ) * u z)) := by
  intro w z
  set c : ℝ := (1 - ‖a‖ ^ 2) ^ (((n : ℝ) - 2 - 2 * γ) / 2)
  set v : Euc n → ℝ := fun η ↦ mobiusBracket a η ^ (-((n : ℝ) - 2 - 2 * γ)) * u (mobiusMap a η)
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hB : 0 < mobiusBracketSq a y := (mobiusBracketSq_nonneg a y).lt_of_ne' hy
  have hbr_pos : 0 < mobiusBracket a y := by rw [mobiusBracket_def]; exact Real.sqrt_pos.mpr hB
  have hw_eq : w = c • v := funext fun η ↦ by
    dsimp only [w, v, c, Pi.smul_apply, smul_eq_mul]
    rw [Real.div_rpow ha1.le (mobiusBracketSq_nonneg a η), ← sq_mobiusBracket,
      ← Real.rpow_natCast (mobiusBracket a η) 2, ← Real.rpow_mul (mobiusBracket_nonneg a η),
      Nat.cast_ofNat, div_eq_mul_inv, ← Real.rpow_neg (mobiusBracket_nonneg a η), mul_assoc]
    congr 1; congr 1; congr 1; ring
  have hcov := tAlpha_mobiusBracketPullback (2 * γ) ha hy hu
  dsimp only at hcov
  have hgrad_smul : ∇ (c • v) y = c • ∇ v y := by
    simpa using TauCeti.gradient_const_smul (f := v) (x := y) c
  rw [hw_eq, laplacian_smul c (contDiffAt_mobiusBracketPullback _ hy hu), hgrad_smul]
  simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_right]
  have hlin_lhs : (1 - ‖y‖ ^ 2) *
      ((1 - ‖y‖ ^ 2) / 4 * (c * Δ v y) + γ * (c * ⟪y, ∇ v y⟫_ℝ) +
        γ * ((n : ℝ) / 2 - 1 - γ) * (c * v y)) =
      c * ((1 - ‖y‖ ^ 2) / 4) *
        ((1 - ‖y‖ ^ 2) * Δ v y + 2 * (2 * γ) * ⟪y, ∇ v y⟫_ℝ +
          ((n : ℝ) - 2 - 2 * γ) * (2 * γ) * v y) := by ring
  have hlin_rhs : (1 - ‖z‖ ^ 2) *
      ((1 - ‖z‖ ^ 2) / 4 * Δ u z + γ * ⟪z, ∇ u z⟫_ℝ + γ * ((n : ℝ) / 2 - 1 - γ) * u z) =
      (1 - ‖z‖ ^ 2) / 4 *
        ((1 - ‖z‖ ^ 2) * Δ u z + 2 * (2 * γ) * ⟪z, ∇ u z⟫_ℝ +
          ((n : ℝ) - 2 - 2 * γ) * (2 * γ) * u z) := by ring
  rw [hlin_lhs, hcov, hlin_rhs, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hpow : mobiusBracketSq a y ^ (((n : ℝ) - 2 - 2 * γ) / 2) * mobiusBracketSq a y =
      mobiusBracket a y ^ ((n : ℝ) - 2 * γ) := by
    rw [← sq_mobiusBracket a y, ← Real.rpow_natCast (mobiusBracket a y) 2,
      ← Real.rpow_mul hbr_pos.le, ← Real.rpow_add hbr_pos, Nat.cast_ofNat]
    congr 1; ring
  have hfac : c * ((1 - ‖y‖ ^ 2) / 4) * ((1 - ‖a‖ ^ 2) / mobiusBracket a y ^ ((n : ℝ) - 2 * γ)) =
      ((1 - ‖a‖ ^ 2) / mobiusBracketSq a y) ^ (((n : ℝ) - 2 - 2 * γ) / 2) *
        ((1 - ‖z‖ ^ 2) / 4) := by
    rw [show 1 - ‖z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖y‖ ^ 2) / mobiusBracketSq a y from
        one_sub_norm_sq_mobiusMap hy, Real.div_rpow ha1.le hB.le]
    dsimp only [c]; rw [← hpow]; field_simp [hB.ne']
  rw [hfac, mul_assoc]

/-- **Liu–Peng Covariance of $\Delta_\gamma$** (operator-norm form): for $n \ge 1$, $\|a\| < 1$,
$[a, y]^2 \neq 0$, and $u$ of class $C^2$ at $z = \varphi_a(y)$,
$\Delta_\gamma(\|\varphi_a'(\cdot)\|^{(n - 2 - 2\gamma) / 2} u \circ \varphi_a)(y) =
\|\varphi_a'(y)\|^{(n - 2 - 2\gamma) / 2} (\Delta_\gamma u)(\varphi_a(y))$. -/
theorem liuPeng_opNorm_fderiv_mobiusPullback {n : ℕ} (hn : 1 ≤ n) (γ : ℝ)
    {a y : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ < 1) (hy : mobiusBracketSq a y ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ 2 u (mobiusMap a y)) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun η ↦ ‖fderiv ℝ (mobiusMap a) η‖ ^ (((n : ℝ) - 2 - 2 * γ) / 2) * u (mobiusMap a η)
    let z := mobiusMap a y
    (1 - ‖y‖ ^ 2) *
        ((1 - ‖y‖ ^ 2) / 4 * Δ w y + γ * ⟪y, ∇ w y⟫_ℝ + γ * ((n : ℝ) / 2 - 1 - γ) * w y) =
      ‖fderiv ℝ (mobiusMap a) y‖ ^ (((n : ℝ) - 2 - 2 * γ) / 2) *
        ((1 - ‖z‖ ^ 2) *
          ((1 - ‖z‖ ^ 2) / 4 * Δ u z + γ * ⟪z, ∇ u z⟫_ℝ + γ * ((n : ℝ) / 2 - 1 - γ) * u z)) := by
  intro w z
  let w' : Euc n → ℝ :=
    fun η ↦ ((1 - ‖a‖ ^ 2) / mobiusBracketSq a η) ^ (((n : ℝ) - 2 - 2 * γ) / 2) *
      u (mobiusMap a η)
  have hopen : IsOpen {η : Euc n | mobiusBracketSq a η ≠ 0} :=
    isOpen_ne_fun (contDiff_mobiusBracketSq (k := 0) a).continuous continuous_const
  have hev : w =ᶠ[𝓝 y] w' := by
    filter_upwards [hopen.mem_nhds hy] with η hη
    simp [w, w', opNorm_fderiv_mobiusMap hn ha hη]
  rw [(laplacian_congr_nhds hev).eq_of_nhds,
    show ∇ w y = ∇ w' y by simp only [gradient, hev.fderiv_eq],
    hev.eq_of_nhds, opNorm_fderiv_mobiusMap hn ha hy]
  exact liuPeng_mobiusPullback γ ha hy hu

/-- Volume-integral weight transformation on $\mathbb{B}^n$ under `mobiusMap a` in the
Green-function representation. -/
theorem mobius_greenWeight_identity {n : ℕ} (α : ℝ)
    {a z : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((1 - ‖a‖ ^ 2) / mobiusBracket a (mobiusMap a z) ^ ((n : ℝ) - α)) *
        (1 - ‖mobiusMap a z‖ ^ 2) ^ (-α - 1) *
        ((1 - ‖a‖ ^ 2) / mobiusBracketSq a z) ^ n =
      mobiusBracket a z ^ (-((n : ℝ) - 2 - α)) * (1 - ‖z‖ ^ 2) ^ (-α - 1) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hB : 0 < mobiusBracketSq a z := mobiusBracketSq_pos_of_lt_of_le ha' hz'.le
  have hbr : 0 < mobiusBracket a z := by rw [mobiusBracket_def]; exact Real.sqrt_pos.mpr hB
  have hsq_pow : mobiusBracketSq a z ^ n = mobiusBracket a z ^ (2 * (n : ℝ)) := by
    rw [← sq_mobiusBracket a z, ← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
  have hsq_rpow : mobiusBracketSq a z ^ (-α - 1) = mobiusBracket a z ^ (2 * (-α - 1)) := by
    rw [← sq_mobiusBracket a z, ← Real.rpow_natCast (mobiusBracket a z) 2, ← Real.rpow_mul hbr.le]
    push_cast; rfl
  rw [mobiusBracket_mobiusMap ha'.le hB.ne', one_sub_norm_sq_mobiusMap hB.ne',
    Real.div_rpow ha1.le hbr.le, Real.div_rpow (mul_nonneg ha1.le hz1.le) hB.le,
    Real.mul_rpow ha1.le hz1.le, div_pow, ← Real.rpow_natCast (1 - ‖a‖ ^ 2) n, hsq_pow, hsq_rpow]
  have h1 : (1 - ‖a‖ ^ 2) / ((1 - ‖a‖ ^ 2) ^ ((n : ℝ) - α) / mobiusBracket a z ^ ((n : ℝ) - α)) =
      (1 - ‖a‖ ^ 2) ^ (1 - ((n : ℝ) - α)) * mobiusBracket a z ^ ((n : ℝ) - α) := by
    rw [div_div_eq_mul_div, mul_div_right_comm]
    conv_lhs => enter [1, 1]; rw [← Real.rpow_one (1 - ‖a‖ ^ 2)]
    rw [← Real.rpow_sub ha1]
  have h2 : ((1 - ‖a‖ ^ 2) ^ (-α - 1) * (1 - ‖z‖ ^ 2) ^ (-α - 1)) /
      mobiusBracket a z ^ (2 * (-α - 1)) =
      (1 - ‖a‖ ^ 2) ^ (-α - 1) * mobiusBracket a z ^ (-(2 * (-α - 1))) *
        (1 - ‖z‖ ^ 2) ^ (-α - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hbr.le]; ring
  have h3 : (1 - ‖a‖ ^ 2) ^ (n : ℝ) / mobiusBracket a z ^ (2 * (n : ℝ)) =
      (1 - ‖a‖ ^ 2) ^ (n : ℝ) * mobiusBracket a z ^ (-(2 * (n : ℝ))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hbr.le]
  have ha_comb : (1 - ‖a‖ ^ 2) ^ (1 - ((n : ℝ) - α)) * (1 - ‖a‖ ^ 2) ^ (-α - 1) *
      (1 - ‖a‖ ^ 2) ^ (n : ℝ) = 1 := by
    rw [← Real.rpow_add ha1, ← Real.rpow_add ha1,
      show 1 - ((n : ℝ) - α) + (-α - 1) + (n : ℝ) = 0 by ring, Real.rpow_zero]
  have hbr_comb : mobiusBracket a z ^ ((n : ℝ) - α) * mobiusBracket a z ^ (-(2 * (-α - 1))) *
      mobiusBracket a z ^ (-(2 * (n : ℝ))) = mobiusBracket a z ^ (-((n : ℝ) - 2 - α)) := by
    rw [← Real.rpow_add hbr, ← Real.rpow_add hbr]; congr 1; ring
  rw [h1, h2, h3]
  calc
    _ = ((1 - ‖a‖ ^ 2) ^ (1 - ((n : ℝ) - α)) * (1 - ‖a‖ ^ 2) ^ (-α - 1) *
            (1 - ‖a‖ ^ 2) ^ (n : ℝ)) *
          (mobiusBracket a z ^ ((n : ℝ) - α) * mobiusBracket a z ^ (-(2 * (-α - 1))) *
            mobiusBracket a z ^ (-(2 * (n : ℝ)))) *
          (1 - ‖z‖ ^ 2) ^ (-α - 1) := by ring
    _ = mobiusBracket a z ^ (-((n : ℝ) - 2 - α)) * (1 - ‖z‖ ^ 2) ^ (-α - 1) := by
          rw [ha_comb, hbr_comb, one_mul]

end Papers.arxiv_2410_01271
