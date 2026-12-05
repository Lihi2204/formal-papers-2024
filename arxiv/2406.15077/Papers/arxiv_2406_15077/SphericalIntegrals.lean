module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import PaperLib.Analysis.KineticTransport.HalfSpaceReflection

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# 3D Spherical Integrals and Spherical Doubling

Analytical and geometric spherical integration infrastructure under standard Lean axioms for the
three-dimensional hard-sphere inelastic Boltzmann collision operator (`arXiv:2406.15077v2`).

## Main declarations

- **Orthogonal line-plane splitting on `ℝ³`**:
  `orthoSplitEquiv`, `measurePreserving_orthoSplit`, `measurableEmbedding_orthoSplit`.
- **3D spherical flux and hemisphere integrals**:
  `integral_sphereThree_abs_inner`, `lintegral_sphereThree_abs_inner`,
  `integral_incomingHemisphere_abs_inner_of_ne_zero`,
  `integral_incomingHemisphere_abs_inner`.
- **Newton's shell integral on `UnitSphere 3`**:
  `integrable_sphereThree_inv_norm_add`, `integral_sphereThree_inv_norm_add_le`,
  `lintegral_sphereThree_inv_norm_add_le`.
- **Cylindrical Archimedes disintegration and spherical doubling**:
  `finrank_orthogonal_span_singleton`, `toSphere_orthogonal_span_singleton_univ`,
  `lintegral_sphereThree_cylindrical`, `collisionSigmaDir`, `collisionSigmaDir_def`,
  `continuous_collisionSigmaDir`, `measurable_collisionSigmaDir`, `norm_collisionSigmaDir`,
  `inner_collisionSigmaDir_self`, `lintegral_sphereThree_abs_inner_collisionSigmaDir`,
  `integral_sphereThree_abs_inner_collisionSigmaDir`.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`):
  - Section 1.4.2 (loss frequency, `n` and `σ` coordinates, and spherical Jacobian,
    lines 466–495): spherical flux integrals and `n ↦ σ` spherical doubling.
  - Section 2 (Lemma 2.7, lines 728–755): Newton shell bound on `UnitSphere 3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private def unitSphereDir {w : R3} (hw : w ≠ 0) : UnitSphere 3 :=
  ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hw)⟩

private lemma smul_unitSphereDir {w : R3} (hw : w ≠ 0) :
    ‖w‖ • (unitSphereDir hw : R3) = w := by simp [unitSphereDir, smul_smul, hw]

private lemma norm_smul_add_smul_of_orth {x y : R3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (horth : ⟪x, y⟫_ℝ = 0) (a b : ℝ) :
    ‖a • x + b • y‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (a • x + b • y)), norm_add_sq_real, inner_smul_left,
    inner_smul_right, horth, RCLike.conj_to_real]
  simp only [mul_zero, add_zero, norm_smul, hx, hy, mul_one, Real.norm_eq_abs, sq_abs]

private lemma mem_orthogonal_span_singleton_iff {u x : R3} :
    x ∈ (Submodule.span ℝ {u})ᗮ ↔ ⟪u, x⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- Orthogonal isometric splitting `ℝ × (span {u})ᗮ ≃ₗᵢ[ℝ] ℝ³` along a unit vector `u ∈ ℝ³`. -/
def orthoSplitEquiv {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    WithLp 2 (ℝ × (Submodule.span ℝ {u})ᗮ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := (WithLp.ofLp p).1 • u + (WithLp.ofLp p).2.1
  invFun x := WithLp.toLp 2 (⟪u, x⟫_ℝ, ⟨x - ⟪u, x⟫_ℝ • u,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        sub_self]⟩)
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
      RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]
  left_inv p := by
    rcases p with ⟨⟨z, y⟩⟩; apply WithLp.ofLp_injective 2
    have hy : ⟪u, y.1⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    ext <;> simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hy, add_zero, add_sub_cancel_left]
  right_inv x := by simp only; abel
  norm_map' p := by
    rcases p with ⟨⟨z, y⟩⟩
    have hy : ⟪u, y.1⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    change ‖z • u + y.1‖ = ‖WithLp.toLp 2 (z, y)‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_add_sq_real, inner_smul_left, hy, RCLike.conj_to_real, mul_zero, mul_zero, add_zero,
      norm_smul, hu, mul_one]; rfl

/-- Volume preservation of the orthogonal splitting `(z, y) ↦ z • u + y` along a unit vector
`u ∈ ℝ³`. -/
theorem measurePreserving_orthoSplit {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ p.1 • u + p.2.1) volume volume :=
  (orthoSplitEquiv hu).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ _)

/-- Measurable embedding property of `(z, y) ↦ z • u + y` along a unit vector `u ∈ ℝ³`. -/
theorem measurableEmbedding_orthoSplit {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ p.1 • u + p.2.1) := by
  let e1 : ℝ × (Submodule.span ℝ {u})ᗮ ≃ₜ WithLp 2 (ℝ × (Submodule.span ℝ {u})ᗮ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.toHomeomorph
  exact (e1.trans (orthoSplitEquiv hu).toHomeomorph).toMeasurableEquiv.measurableEmbedding

/-! ### 1. 3D Spherical Flux and Hemisphere Integrals -/

/-- Exact spherical flux integral: `∫_{S²} |⟪w, n⟫| dσ(n) = 2π ‖w‖` for every `w ∈ ℝ³`. -/
theorem integral_sphereThree_abs_inner (w : EuclideanSpace ℝ (Fin 3)) :
    (∫ n : UnitSphere 3, |⟪w, n.1⟫_ℝ| ∂sphereMeasure 3) = 2 * Real.pi * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  let u := unitSphereDir hw
  have hcomp : (fun n : UnitSphere 3 ↦ |⟪w, n.1⟫_ℝ|) =
      fun n : UnitSphere 3 ↦ ‖w‖ * |⟪u.1, n.1⟫_ℝ| := by
    ext n
    conv_lhs => rw [← smul_unitSphereDir hw]
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (norm_nonneg w)]
  have hint : IntervalIntegrable (fun t : ℝ ↦ |t|) volume (-1) 1 :=
    continuous_abs.intervalIntegrable (-1) 1
  have habs_int : ∫ t in (-1 : ℝ)..1, |t| = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable (-1) 0) (continuous_abs.intervalIntegrable 0 1)]
    have hneg : ∫ t in (-1 : ℝ)..0, |t| = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ -t) fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht; exact abs_of_nonpos ht.2,
        intervalIntegral.integral_neg, integral_id]
      norm_num
    have hpos : ∫ t in (0 : ℝ)..1, |t| = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t) fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; exact abs_of_nonneg ht.1, integral_id]
      norm_num
    linarith
  rw [hcomp, integral_const_mul, sphereMeasure_def,
    MvPolynomial.integral_toSphere_comp_inner_fin_three u hint, habs_int]; ring

/-- Lebesgue-integral form of the spherical flux identity on `S²`:
`∫⁻_{S²} ofReal |⟪w, n⟫| dσ(n) = ofReal (2π ‖w‖)`. -/
theorem lintegral_sphereThree_abs_inner (w : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ n : UnitSphere 3, ENNReal.ofReal |⟪w, n.1⟫_ℝ| ∂sphereMeasure 3) =
      ENNReal.ofReal (2 * Real.pi * ‖w‖) := by
  have hint : Integrable (fun n : UnitSphere 3 ↦ |⟪w, n.1⟫_ℝ|) (sphereMeasure 3) :=
    ((continuous_const.inner continuous_subtype_val).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    integral_sphereThree_abs_inner]

/-- Exact incoming-hemisphere flux integral for any nonzero direction `ν ∈ ℝ³`:
`∫_{S⁺_ν} |⟪w, n⟫| dσ(n) = π ‖w‖` for all `w ∈ ℝ³`. -/
theorem integral_incomingHemisphere_abs_inner_of_ne_zero {ν : EuclideanSpace ℝ (Fin 3)}
    (hν : ν ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    (∫ n : incomingHemisphere ν, |⟪w, n.1.1⟫_ℝ| ∂incomingMeasure ν) = Real.pi * ‖w‖ := by
  have hint : Integrable (fun n : UnitSphere 3 ↦ |⟪w, n.1⟫_ℝ|) (sphereMeasure 3) :=
    ((continuous_const.inner continuous_subtype_val).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit := integral_sphere_eq_add_hemispheres hν hint
  let negMap := (LinearIsometryEquiv.neg ℝ (E := R3)).unitSphereEquiv
  let eHem : incomingHemisphere ν ≃ outgoingHemisphere ν :=
    { toFun := fun n ↦ ⟨negMap n.1, by
        rw [mem_outgoingHemisphere_iff, show ((negMap n.1 : UnitSphere 3) : R3) =
          -(n.1.1 : R3) by simp [negMap], inner_neg_left, neg_lt_zero]
        exact mem_incomingHemisphere_iff.mp n.2⟩
      invFun := fun n ↦ ⟨negMap n.1, by
        rw [mem_incomingHemisphere_iff, show ((negMap n.1 : UnitSphere 3) : R3) =
          -(n.1.1 : R3) by simp [negMap], inner_neg_left, neg_pos]
        exact mem_outgoingHemisphere_iff.mp n.2⟩
      left_inv := fun n ↦ Subtype.ext (Subtype.ext (by simp [negMap]))
      right_inv := fun n ↦ Subtype.ext (Subtype.ext (by simp [negMap])) }
  have hneg_cont := (LinearIsometryEquiv.neg ℝ (E := R3)).isometry_unitSphereEquiv.continuous
  have hme_hem : MeasurableEmbedding eHem :=
    (Homeomorph.mk eHem ((hneg_cont.comp continuous_subtype_val).subtype_mk _)
      ((hneg_cont.comp continuous_subtype_val).subtype_mk _)).measurableEmbedding
  have hmp_hem : MeasurePreserving eHem (incomingMeasure ν) (outgoingMeasure ν) := by
    refine ⟨hme_hem.measurable, ?_⟩; ext s hs
    have hmeIn := MeasurableEmbedding.subtype_coe (measurableSet_incomingHemisphere ν)
    have hmeOut := MeasurableEmbedding.subtype_coe (measurableSet_outgoingHemisphere ν)
    rw [Measure.map_apply hme_hem.measurable hs, incomingMeasure_def, outgoingMeasure_def,
      Measure.comap_apply _ Subtype.val_injective (fun _ ht ↦ hmeIn.measurableSet_image.mpr ht) _
        (hme_hem.measurable hs),
      Measure.comap_apply _ Subtype.val_injective (fun _ ht ↦ hmeOut.measurableSet_image.mpr ht) _
        hs,
      show Subtype.val '' (eHem ⁻¹' s) = negMap ⁻¹' (Subtype.val '' s) by
        ext u; refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ ⟨eHem v, hv, rfl⟩,
          fun ⟨y, hy, heq⟩ ↦ ⟨eHem.symm y, by simpa using hy, Subtype.ext ?_⟩⟩
        rw [show ((eHem.symm y : incomingHemisphere ν) : UnitSphere 3) = negMap y.1 from rfl, heq]
        simp [negMap]]
    exact (measurePreserving_unitSphereEquiv (LinearIsometryEquiv.neg ℝ (E := R3))).measure_preimage
      (hmeOut.measurableSet_image.mpr hs).nullMeasurableSet
  have hout : (∫ n : outgoingHemisphere ν, |⟪w, n.1.1⟫_ℝ| ∂outgoingMeasure ν) =
      ∫ n : incomingHemisphere ν, |⟪w, n.1.1⟫_ℝ| ∂incomingMeasure ν := by
    rw [← hmp_hem.integral_comp hme_hem (fun n : outgoingHemisphere ν ↦ |⟪w, n.1.1⟫_ℝ|)]
    refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
    dsimp only; rw [show ((eHem n : outgoingHemisphere ν) : UnitSphere 3) = negMap n.1 from rfl]
    simp [negMap, inner_neg_right]
  rw [integral_sphereThree_abs_inner, hout] at hsplit; linarith

/-- Exact incoming-hemisphere flux integral along `w`:
`∫_{S⁺_w} |⟪w, n⟫| dσ(n) = π ‖w‖` for all `w ∈ ℝ³`. -/
theorem integral_incomingHemisphere_abs_inner (w : EuclideanSpace ℝ (Fin 3)) :
    (∫ n : incomingHemisphere w, |⟪w, n.1.1⟫_ℝ| ∂incomingMeasure w) = Real.pi * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw <;>
    [simp; exact integral_incomingHemisphere_abs_inner_of_ne_zero hw w]

/-! ### 2. Newton's Shell Integral on `UnitSphere 3` -/

private lemma inv_norm_add_eq_inv_sqrt {A : R3} (hA : A ≠ 0) (σ : UnitSphere 3) :
    ‖σ.1 + A‖⁻¹ =
      (Real.sqrt (1 + ‖A‖ ^ 2 + 2 * ‖A‖ * ⟪(unitSphereDir hA : R3), σ.1⟫_ℝ))⁻¹ := by
  have hsq : ‖σ.1 + A‖ ^ 2 = 1 + ‖A‖ ^ 2 + 2 * ‖A‖ * ⟪(unitSphereDir hA : R3), σ.1⟫_ℝ := by
    rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp σ.2, one_pow]
    conv_lhs =>
      arg 1; arg 2; arg 2
      rw [← smul_unitSphereDir hA, inner_smul_right, real_inner_comm]
    ring
  congr 1; rw [← Real.sqrt_sq (norm_nonneg (σ.1 + A)), hsq]

private lemma newton_shell_poly_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 < 1 + a ^ 2 + 2 * a * t := by
  have hsq : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha1.symm)
  nlinarith [ht.1]

private lemma newton_shell_intervalIntegrable {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (1 + a ^ 2 + 2 * a * t))⁻¹) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun t ht ↦
    (Real.sqrt_pos.mpr (newton_shell_poly_pos ha0 ha1 ht)).ne').integrableOn_Icc

/-- Integrability of `σ ↦ ‖σ + A‖⁻¹` over `S²` for every shift `A ∈ ℝ³`. -/
theorem integrable_sphereThree_inv_norm_add (A : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun σ : UnitSphere 3 ↦ ‖σ.1 + A‖⁻¹) (sphereMeasure 3) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  by_cases hA1 : ‖A‖ = 1
  · let u : UnitSphere 3 := ⟨-A, mem_sphere_zero_iff_norm.mpr (by simpa [norm_neg] using hA1)⟩
    have hfun : (fun σ : UnitSphere 3 ↦ ‖σ.1 + A‖⁻¹) = fun σ ↦ ‖u.1 - σ.1‖⁻¹ := by
      ext σ; rw [show u.1 - σ.1 = -(σ.1 + A) by simp [u]; abel, norm_neg]
    rw [hfun, sphereMeasure_def]
    exact MvPolynomial.integrable_toSphere_inv_norm_sub u
  · simp_rw [inv_norm_add_eq_inv_sqrt hA]
    rw [sphereMeasure_def]
    exact MvPolynomial.integrable_toSphere_comp_inner_fin_three (unitSphereDir hA)
      (newton_shell_intervalIntegrable (norm_pos_iff.mpr hA) hA1)

/-- Newton's shell upper bound on `S²`: `∫_{S²} ‖σ + A‖⁻¹ dσ ≤ 4π` for every `A ∈ ℝ³`. -/
theorem integral_sphereThree_inv_norm_add_le (A : EuclideanSpace ℝ (Fin 3)) :
    (∫ σ : UnitSphere 3, ‖σ.1 + A‖⁻¹ ∂sphereMeasure 3) ≤ 4 * Real.pi := by
  rcases eq_or_ne A 0 with rfl | hA
  · have h1 : (fun σ : UnitSphere 3 ↦ ‖σ.1 + (0 : R3)‖⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext σ; simp [mem_sphere_zero_iff_norm.mp σ.2]
    rw [h1, integral_const, smul_eq_mul, mul_one, ← sphereArea_def, sphereArea_three]
  by_cases hA1 : ‖A‖ = 1
  · let u : UnitSphere 3 := ⟨-A, mem_sphere_zero_iff_norm.mpr (by simpa [norm_neg] using hA1)⟩
    have hfun : (fun σ : UnitSphere 3 ↦ ‖σ.1 + A‖⁻¹) = fun σ ↦ ‖u.1 - σ.1‖⁻¹ := by
      ext σ; rw [show u.1 - σ.1 = -(σ.1 + A) by simp [u]; abel, norm_neg]
    rw [hfun, sphereMeasure_def, MvPolynomial.integral_toSphere_inv_norm_sub u]
  · have ha0 : 0 < ‖A‖ := norm_pos_iff.mpr hA
    simp_rw [inv_norm_add_eq_inv_sqrt hA]
    rw [sphereMeasure_def, MvPolynomial.integral_toSphere_comp_inner_fin_three (unitSphereDir hA)
      (newton_shell_intervalIntegrable ha0 hA1)]
    let F : ℝ → ℝ := fun t ↦ (1 / ‖A‖) * Real.sqrt (1 + ‖A‖ ^ 2 + 2 * ‖A‖ * t)
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((Real.sqrt (1 + ‖A‖ ^ 2 + 2 * ‖A‖ * t))⁻¹) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hpos := newton_shell_poly_pos ha0 hA1 ht
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + ‖A‖ ^ 2 + 2 * ‖A‖ * x) (2 * ‖A‖) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * ‖A‖)).const_add (1 + ‖A‖ ^ 2)
      refine ((hlin.sqrt hpos.ne').const_mul (1 / ‖A‖)).congr_deriv ?_
      field_simp [ha0.ne', (Real.sqrt_pos.mpr hpos).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (newton_shell_intervalIntegrable ha0 hA1)]
    have hint_le : F 1 - F (-1) ≤ 2 := by
      dsimp only [F]
      rw [show 1 + ‖A‖ ^ 2 + 2 * ‖A‖ * (1 : ℝ) = (1 + ‖A‖) ^ 2 by ring,
        show 1 + ‖A‖ ^ 2 + 2 * ‖A‖ * (-1 : ℝ) = (1 - ‖A‖) ^ 2 by ring,
        Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne hA1 with hlt | hgt
      · rw [abs_of_pos (sub_pos.mpr hlt)]
        have : 1 / ‖A‖ * (1 + ‖A‖) - 1 / ‖A‖ * (1 - ‖A‖) = 2 := by field_simp [ha0.ne']; ring
        linarith
      · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
        have : 1 / ‖A‖ * (1 + ‖A‖) - 1 / ‖A‖ * (‖A‖ - 1) = 2 / ‖A‖ := by
          field_simp [ha0.ne']; ring
        rw [this, div_le_iff₀ ha0]; linarith
    nlinarith [Real.pi_pos]

/-- Lebesgue-integral form of Newton's shell bound on `S²`:
`∫⁻_{S²} ofReal ‖σ + A‖⁻¹ dσ ≤ ofReal (4π)` for every `A ∈ ℝ³`. -/
theorem lintegral_sphereThree_inv_norm_add_le (A : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ σ : UnitSphere 3, ENNReal.ofReal ‖σ.1 + A‖⁻¹ ∂sphereMeasure 3) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sphereThree_inv_norm_add A)
    (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (integral_sphereThree_inv_norm_add_le A)

/-! ### 3. Cylindrical Archimedes Disintegration and Spherical Doubling -/

/-- For any nonzero vector `u ∈ ℝ³`, the orthogonal complement `(span {u})ᗮ` has dimension `2`. -/
theorem finrank_orthogonal_span_singleton {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {u})ᗮ = 2 := by
  have hadd := (Submodule.span ℝ {u}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at hadd; omega

/-- For any unit vector `u ∈ S²`, the equatorial unit circle `S¹_u ⊆ (span {u})ᗮ` has total
surface measure `ofReal (2π)`. -/
theorem toSphere_orthogonal_span_singleton_univ (u : UnitSphere 3) :
    (volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi) := by
  have hu : u.1 ≠ 0 := fun h0 ↦ by have hn := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at hn
  rw [TauCeti.toSphere_volume_apply_univ, finrank_orthogonal_span_singleton hu]
  norm_num [Real.Gamma_one]

private lemma lintegral_Ioo_zero_one_sq :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 2) (Set.Ioo 0 1) volume :=
    (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

private lemma cos_image_Ioo_zero_pi :
    Real.cos '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-1 : ℝ) 1 := by
  ext μ; constructor
  · rintro ⟨φ, hφ, rfl⟩
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1
    have h2 := Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
    rw [Real.cos_zero] at h1; rw [Real.cos_pi] at h2; exact ⟨h2, h1⟩
  · intro hμ
    refine ⟨Real.arccos μ, ⟨?_, ?_⟩, Real.cos_arccos hμ.1.le hμ.2.le⟩ <;> by_contra hle
    · have h0 := le_antisymm (not_lt.mp hle) (Real.arccos_nonneg μ)
      have := congrArg Real.cos h0; rw [Real.cos_arccos hμ.1.le hμ.2.le, Real.cos_zero] at this
      linarith [hμ.2]
    · have hpi := le_antisymm (Real.arccos_le_pi μ) (not_lt.mp hle)
      have := congrArg Real.cos hpi; rw [Real.cos_arccos hμ.1.le hμ.2.le, Real.cos_pi] at this
      linarith [hμ.1]

private lemma norm_polar_vec {u θ : R3} (hu : ‖u‖ = 1) (hθ : ‖θ‖ = 1) (horth : ⟪u, θ⟫_ℝ = 0)
    {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖(r * Real.cos φ) • u + (r * Real.sin φ) • θ‖ = r := by
  rw [norm_smul_add_smul_of_orth hu hθ horth,
    show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ, Real.sqrt_sq hr]

private lemma sin_pos_of_Ioo_neg_pi_pi {φ : ℝ} (h1 : -Real.pi < φ) (hsin : 0 < Real.sin φ) :
    0 < φ := by
  by_contra hle; push Not at hle
  have hsin_le : Real.sin φ ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith)
    rw [Real.sin_neg] at this; linarith
  linarith

private lemma continuous_cyl_prod (u : UnitSphere 3) :
    Continuous fun p : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 × ℝ ↦
      p.2 • u.1 + Real.sqrt (1 - p.2 ^ 2) • (p.1.1 : R3) :=
  (continuous_snd.smul continuous_const).add
    ((Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_pow 2).comp continuous_snd))).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))

private lemma measurable_cyl_Ioo (u : UnitSphere 3) {a b : ℝ} {G : ℝ → R3 → ℝ≥0∞}
    (hG : Measurable fun p : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 × ℝ ↦
      G p.2 (p.2 • u.1 + Real.sqrt (1 - p.2 ^ 2) • (p.1.1 : R3))) :
    Measurable fun θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 ↦
      ∫⁻ μ in Set.Ioo a b, G μ (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)) := by
  have hm : Measurable fun p : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 × ℝ ↦
      if p.2 ∈ Set.Ioo a b then G p.2 (p.2 • u.1 + Real.sqrt (1 - p.2 ^ 2) • (p.1.1 : R3))
      else 0 := Measurable.ite (measurableSet_Ioo.preimage measurable_snd) hG measurable_const
  rw [show (fun θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 ↦
        ∫⁻ μ in Set.Ioo a b, G μ (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3))) =
      fun θ ↦ ∫⁻ μ : ℝ, if μ ∈ Set.Ioo a b then
        G μ (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)) else 0 from funext fun θ ↦ by
    rw [← lintegral_indicator measurableSet_Ioo]; simp only [Set.indicator_apply]]
  exact hm.lintegral_prod_right' (ν := (volume : Measure ℝ))

private lemma measurable_radialLift {F : R3 → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x : R3 ↦ if 0 < ‖x‖ ∧ ‖x‖ < 1 then F (‖x‖⁻¹ • x) else 0 :=
  Measurable.ite ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet)
    (hF.comp ((continuous_norm.measurable.inv).smul measurable_id)) measurable_const

private lemma if_pos_aux {α : Type*} {p q : Prop} [Decidable (p ∧ q)] (hp : p) (hq : q)
    (a b : α) : (if p ∧ q then a else b) = a := by simp [hp, hq]

private lemma cylindrical_halfplane_slice (u : UnitSphere 3) {F : R3 → ℝ≥0∞} (hF : Measurable F)
    (θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1) :
    let H : R3 → ℝ≥0∞ := fun x ↦ if 0 < ‖x‖ ∧ ‖x‖ < 1 then F (‖x‖⁻¹ • x) else 0
    (∫⁻ z : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * H (z • u.1 + ρ • (θ.1 : R3))) =
      ENNReal.ofReal (1 / 3) *
        ∫⁻ μ in Set.Ioo (-1 : ℝ) 1, F (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)) := by
  intro H
  have hH_meas := measurable_radialLift hF
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hθ1 : ‖(θ.1 : R3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have horth : ⟪u.1, (θ.1 : R3)⟫_ℝ = 0 := mem_orthogonal_span_singleton_iff.mp θ.1.2
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if 0 < p.2 then ENNReal.ofReal p.2 * H (p.1 • u.1 + p.2 • (θ.1 : R3)) else 0
  have hG_eq : (∫⁻ z : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ρ * H (z • u.1 + ρ • (θ.1 : R3))) = ∫⁻ p : ℝ × ℝ, G p := by
    have hcont_lin : Continuous fun p : ℝ × ℝ ↦ p.1 • u.1 + p.2 • (θ.1 : R3) :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hG_meas : Measurable G :=
      Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
        ((measurable_snd.ennreal_ofReal).mul (hH_meas.comp hcont_lin.measurable)) measurable_const
    rw [Measure.volume_eq_prod, lintegral_prod _ hG_meas.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ ↦ ?_; by_cases hρ : 0 < ρ <;> simp [G, Set.indicator, hρ]
  rw [hG_eq, ← lintegral_comp_polarCoord_symm G]
  have hpol_eq :
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • G (polarCoord.symm p) =
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (p.1 ^ 2) * (ENNReal.ofReal (Real.sin p.2) *
            F (Real.cos p.2 • u.1 + Real.sin p.2 • (θ.1 : R3))) := by
    rw [polarCoord_target, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun ⟨r, φ⟩ ↦ ?_
    by_cases htar : (r, φ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hnorm := norm_polar_vec hu1 hθ1 horth htar.1.le φ
      by_cases hsin : 0 < r * Real.sin φ
      · have hr0 : 0 < r := htar.1
        have hφ : 0 < φ := sin_pos_of_Ioo_neg_pi_pi htar.2.1 (pos_of_mul_pos_right hsin hr0.le)
        by_cases hr1 : r < 1
        · have hmem : (r, φ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi :=
            ⟨⟨hr0, hr1⟩, ⟨hφ, htar.2.2⟩⟩
          have hdir : r⁻¹ • ((r * Real.cos φ) • u.1 + (r * Real.sin φ) • (θ.1 : R3)) =
              Real.cos φ • u.1 + Real.sin φ • (θ.1 : R3) := by
            simp only [smul_add, smul_smul, inv_mul_cancel_left₀ hr0.ne']
          simp only [Set.indicator_of_mem htar, Set.indicator_of_mem hmem, smul_eq_mul, G,
            polarCoord_symm_apply, hsin, ↓reduceIte, H, hnorm, hdir]
          rw [if_pos_aux hr0 hr1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le,
            ← ENNReal.ofReal_mul (sq_nonneg r)]
          congr 2; ring
        · have hnot : (r, φ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi := fun h ↦ hr1 h.1.2
          simp [Set.indicator_of_mem htar, hnot, G, polarCoord_symm_apply, hsin, H, hnorm, hr1]
      · have hnot : (r, φ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi := fun h ↦
          hsin (mul_pos h.1.1 (Real.sin_pos_of_pos_of_lt_pi h.2.1 h.2.2))
        simp [Set.indicator_of_mem htar, hnot, G, polarCoord_symm_apply, hsin]
    · have hnot : (r, φ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi := fun h ↦
        htar ⟨h.1.1, by linarith [h.2.1, Real.pi_pos], h.2.2⟩
      simp [Set.indicator_of_notMem htar, Set.indicator_of_notMem hnot]
  have hsub_cos :
      ∫⁻ μ in Set.Ioo (-1 : ℝ) 1, F (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)) =
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin φ) * F (Real.cos φ • u.1 + Real.sin φ • (θ.1 : R3)) := by
    rw [← cos_image_Ioo_zero_pi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun φ _ ↦ (Real.hasDerivAt_cos φ).hasDerivWithinAt)
      (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    have hsin_nn : 0 ≤ Real.sin φ := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le
    rw [abs_neg, abs_of_nonneg hsin_nn, show Real.sqrt (1 - Real.cos φ ^ 2) = Real.sin φ by
      rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by
        linear_combination -Real.sin_sq_add_cos_sq φ, Real.sqrt_sq hsin_nn]]
  have hcont_phi : Continuous fun φ : ℝ ↦ Real.cos φ • u.1 + Real.sin φ • (θ.1 : R3) :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  rw [hpol_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r ↦ ENNReal.ofReal (r ^ 2))
      (g := fun φ ↦ ENNReal.ofReal (Real.sin φ) * F (Real.cos φ • u.1 + Real.sin φ • (θ.1 : R3)))
      ((continuous_pow 2).measurable.ennreal_ofReal.aemeasurable)
      (((Real.continuous_sin.measurable.ennreal_ofReal).mul
        (hF.comp hcont_phi.measurable)).aemeasurable),
    lintegral_Ioo_zero_one_sq, hsub_cos]

/-- **Cylindrical Archimedes disintegration on `S²`**: for any `u ∈ S²` and measurable
`F : ℝ³ → ℝ≥0∞`,
`∫⁻_{S²} F(ω) dσ(ω) = ∫⁻_{S¹_u} ∫⁻_{-1}^1 F(μ u + √(1 - μ²) θ) dμ dθ`. -/
theorem lintegral_sphereThree_cylindrical (u : UnitSphere 3)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω : UnitSphere 3, F ω.1 ∂sphereMeasure 3) =
      ∫⁻ θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1,
        ∫⁻ μ in Set.Ioo (-1 : ℝ) 1,
          F (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : EuclideanSpace ℝ (Fin 3))) ∂volume
        ∂(volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere := by
  let K := (Submodule.span ℝ {u.1})ᗮ
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hdimK : Module.finrank ℝ K = 2 :=
    finrank_orthogonal_span_singleton (fun h ↦ by simp [h] at hu1)
  have hK_nontriv : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let H : R3 → ℝ≥0∞ := fun x ↦ if 0 < ‖x‖ ∧ ‖x‖ < 1 then F (‖x‖⁻¹ • x) else 0
  have hH_meas := measurable_radialLift hF
  have hLHS : ∫⁻ x : R3, H x ∂volume =
      ENNReal.ofReal (1 / 3) * ∫⁻ ω : UnitSphere 3, F ω.1 ∂sphereMeasure 3 := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hH_meas,
      finrank_euclideanSpace_fin, ← sphereMeasure_def]
    have hray (ω : UnitSphere 3) :
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * H (r • ω.1)) =
          F ω.1 * ENNReal.ofReal (1 / 3) := by
      have hω1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      rw [← lintegral_indicator measurableSet_Ioi,
        show (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (3 - 1)) * H (r • ω.1)) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (r ^ 2) * F ω.1) by
          ext r; by_cases hr0 : 0 < r
          · have hn : ‖r • ω.1‖ = r := by
              rw [norm_smul, hω1, mul_one, Real.norm_of_nonneg hr0.le]
            have hdir : ‖r • ω.1‖⁻¹ • (r • ω.1) = ω.1 := by
              rw [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
            by_cases hr1 : r < 1
            · rw [Set.indicator_of_mem (mem_Ioi.mpr hr0),
                Set.indicator_of_mem (mem_Ioo.mpr ⟨hr0, hr1⟩)]
              have hlt : 0 < ‖r • ω.1‖ ∧ ‖r • ω.1‖ < 1 := ⟨hn.symm ▸ hr0, hn.symm ▸ hr1⟩
              simp only [H, hlt, and_self, ↓reduceIte, hdir]
            · rw [Set.indicator_of_mem (mem_Ioi.mpr hr0),
                Set.indicator_of_notMem (fun (h : r ∈ Set.Ioo (0 : ℝ) 1) ↦ hr1 h.2)]
              dsimp only [H]
              rw [hn, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hr1), mul_zero]
          · rw [Set.indicator_of_notMem hr0,
              Set.indicator_of_notMem (fun (h : r ∈ Set.Ioo (0 : ℝ) 1) ↦ hr0 h.1)]]
      rw [lintegral_indicator measurableSet_Ioo,
        lintegral_mul_const _ (continuous_pow 2).measurable.ennreal_ofReal,
        lintegral_Ioo_zero_one_sq, mul_comm]
    rw [show (∫⁻ ω : UnitSphere 3,
          (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * H (r • ω.1))
          ∂sphereMeasure 3) =
        ∫⁻ ω : UnitSphere 3, (F ∘ Subtype.val) ω * ENNReal.ofReal (1 / 3)
          ∂sphereMeasure 3 from lintegral_congr hray,
      lintegral_mul_const _ (hF.comp continuous_subtype_val.measurable), mul_comm]; rfl
  have hRHS : ∫⁻ x : R3, H x ∂volume =
      ENNReal.ofReal (1 / 3) *
        ∫⁻ θ : Metric.sphere (0 : K) 1,
          (∫⁻ μ in Set.Ioo (-1 : ℝ) 1, F (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)))
          ∂(volume : Measure K).toSphere := by
    rw [← (measurePreserving_orthoSplit hu1).lintegral_comp_emb
        (measurableEmbedding_orthoSplit hu1) H,
      Measure.volume_eq_prod, lintegral_prod (fun p : ℝ × K ↦ H (p.1 • u.1 + p.2.1))
        (hH_meas.comp (measurePreserving_orthoSplit hu1).measurable).aemeasurable]
    have hslice (z : ℝ) : ∫⁻ y : K, H (z • u.1 + y.1) =
        ∫⁻ θ : Metric.sphere (0 : K) 1,
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * H (z • u.1 + ρ • (θ.1 : R3)))
        ∂(volume : Measure K).toSphere := by
      have hHz : Measurable (fun y : K ↦ H (z • u.1 + y.1)) :=
        hH_meas.comp (continuous_const.add continuous_subtype_val).measurable
      simpa [hdimK] using TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hHz
    simp_rw [hslice]
    have hswap_meas : Measurable (Function.uncurry fun (z : ℝ) (θ : Metric.sphere (0 : K) 1) ↦
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * H (z • u.1 + ρ • (θ.1 : R3))) := by
      have hcont_add : Continuous fun p : (ℝ × Metric.sphere (0 : K) 1) × ℝ ↦
          p.1.1 • u.1 + p.2 • (p.1.2.1 : R3) :=
        ((continuous_fst.comp continuous_fst).smul continuous_const).add
          (continuous_snd.smul (continuous_subtype_val.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
      have hm_inner : Measurable fun p : (ℝ × Metric.sphere (0 : K) 1) × ℝ ↦
          if p.2 ∈ Set.Ioi (0 : ℝ) then
            ENNReal.ofReal p.2 * H (p.1.1 • u.1 + p.2 • (p.1.2.1 : R3)) else 0 :=
        Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
          ((measurable_snd.ennreal_ofReal).mul (hH_meas.comp hcont_add.measurable))
          measurable_const
      rw [show (Function.uncurry fun (z : ℝ) (θ : Metric.sphere (0 : K) 1) ↦
            ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * H (z • u.1 + ρ • (θ.1 : R3))) =
          fun q : ℝ × Metric.sphere (0 : K) 1 ↦ ∫⁻ ρ : ℝ, if ρ ∈ Set.Ioi (0 : ℝ) then
              ENNReal.ofReal ρ * H (q.1 • u.1 + ρ • (q.2.1 : R3)) else 0 from funext fun q ↦ by
        dsimp only [Function.uncurry]
        rw [← lintegral_indicator measurableSet_Ioi]; simp only [Set.indicator_apply]]
      exact hm_inner.lintegral_prod_right' (ν := (volume : Measure ℝ))
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    simp_rw [show ∀ θ : Metric.sphere (0 : K) 1,
        (∫⁻ z : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * H (z • u.1 + ρ • (θ.1 : R3))) =
          ENNReal.ofReal (1 / 3) * ∫⁻ μ in Set.Ioo (-1 : ℝ) 1,
            F (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)) from
      fun θ ↦ cylindrical_halfplane_slice u hF θ]
    exact lintegral_const_mul _
      (measurable_cyl_Ioo u (G := fun _ v ↦ F v) (hF.comp (continuous_cyl_prod u).measurable))
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)).ne'
    ENNReal.ofReal_ne_top).mp (hLHS.symm.trans hRHS)

/-- Post-collisional unit direction `σ(u, n) = 2 ⟪u, n⟫ n - u` for pre-collisional relative
direction `u` and impact direction `n`. -/
def collisionSigmaDir (u n : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 * ⟪u, n⟫_ℝ) • n - u

/-- Definitional unfolding lemma for `collisionSigmaDir`. -/
theorem collisionSigmaDir_def (u n : EuclideanSpace ℝ (Fin 3)) :
    collisionSigmaDir u n = (2 * ⟪u, n⟫_ℝ) • n - u := rfl

/-- Joint continuity of `collisionSigmaDir`. -/
@[fun_prop]
theorem continuous_collisionSigmaDir :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      collisionSigmaDir p.1 p.2) := by
  simp only [collisionSigmaDir_def]
  exact (((continuous_const : Continuous fun _ : R3 × R3 ↦ (2 : ℝ)).mul
    (continuous_fst.inner continuous_snd)).smul continuous_snd).sub continuous_fst

/-- Joint Borel measurability of `collisionSigmaDir`. -/
@[fun_prop]
theorem measurable_collisionSigmaDir :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      collisionSigmaDir p.1 p.2) :=
  continuous_collisionSigmaDir.measurable

/-- If `u` and `n` are unit vectors in `ℝ³`, then `collisionSigmaDir u n` is a unit vector. -/
theorem norm_collisionSigmaDir {u n : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) :
    ‖collisionSigmaDir u n‖ = 1 := by
  have hsq : ‖collisionSigmaDir u n‖ ^ 2 = 1 := by
    rw [collisionSigmaDir_def, norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_left, real_inner_comm n u, RCLike.conj_to_real, hu]; ring
  nlinarith [norm_nonneg (collisionSigmaDir u n)]

/-- Inner product of `collisionSigmaDir u n` with a unit vector `u`:
`⟪collisionSigmaDir u n, u⟫ = 2 ⟪u, n⟫² - 1`. -/
theorem inner_collisionSigmaDir_self {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (n : EuclideanSpace ℝ (Fin 3)) :
    ⟪collisionSigmaDir u n, u⟫_ℝ = 2 * ⟪u, n⟫_ℝ ^ 2 - 1 := by
  rw [collisionSigmaDir_def, inner_sub_left, inner_smul_left, real_inner_comm n u,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow]; ring

private def collisionSigmaDirMap (u : UnitSphere 3) (n : UnitSphere 3) : UnitSphere 3 :=
  ⟨collisionSigmaDir u.1 n.1, mem_sphere_zero_iff_norm.mpr
    (norm_collisionSigmaDir (mem_sphere_zero_iff_norm.mp u.2)
      (mem_sphere_zero_iff_norm.mp n.2))⟩

private lemma collisionSigmaDir_cyl {u θ : R3} (hu : ‖u‖ = 1) (horth : ⟪u, θ⟫_ℝ = 0)
    (μ : ℝ) :
    collisionSigmaDir u (μ • u + Real.sqrt (1 - μ ^ 2) • θ) =
      (2 * μ ^ 2 - 1) • u + (2 * μ * Real.sqrt (1 - μ ^ 2)) • θ := by
  have hinner : ⟪u, μ • u + Real.sqrt (1 - μ ^ 2) • θ⟫_ℝ = μ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, horth, mul_zero, add_zero, mul_one]
  rw [collisionSigmaDir_def, hinner]; module

private lemma continuous_collisionSigmaDir_right (u : R3) :
    Continuous (collisionSigmaDir u) := by
  rw [show collisionSigmaDir u = fun n : R3 ↦ (2 * ⟪u, n⟫_ℝ) • n - u from
    funext (collisionSigmaDir_def u)]
  exact (((continuous_const : Continuous fun _ : R3 ↦ (2 : ℝ)).mul
    (continuous_const.inner continuous_id)).smul continuous_id).sub continuous_const

private lemma lintegral_Ioo_zero_one_doubling (u : UnitSphere 3)
    {Φ : R3 → ℝ≥0∞} (hΦ : Measurable Φ)
    (θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1) :
    ∫⁻ μ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal μ *
          Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3))) =
      ENNReal.ofReal (1 / 4) *
        ∫⁻ ν in Set.Ioo (-1 : ℝ) 1, Φ (ν • u.1 + Real.sqrt (1 - ν ^ 2) • (θ.1 : R3)) := by
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have horth : ⟪u.1, (θ.1 : R3)⟫_ℝ = 0 := mem_orthogonal_span_singleton_iff.mp θ.1.2
  let q : ℝ → ℝ := fun μ ↦ 2 * μ ^ 2 - 1
  have hq_img : q '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext ν; constructor
    · rintro ⟨μ, hμ, rfl⟩; exact ⟨by nlinarith [sq_nonneg μ, hμ.1], by nlinarith [hμ.1, hμ.2]⟩
    · intro hν; refine ⟨Real.sqrt ((ν + 1) / 2), ⟨Real.sqrt_pos.mpr (by linarith [hν.1]), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos]; linarith [hν.2]
      · dsimp only [q]; rw [Real.sq_sqrt (by linarith [hν.1])]; ring
  have hq_inj : Set.InjOn q (Set.Ioo (0 : ℝ) 1) := fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ by
    dsimp only [q] at heq
    have hsq : μ₁ ^ 2 = μ₂ ^ 2 := by linarith
    nlinarith [hμ₁.1, hμ₂.1]
  have hq_deriv : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt q (4 * μ) (Set.Ioo 0 1) μ :=
    fun μ _ ↦ (((hasDerivAt_pow 2 μ).const_mul 2).sub_const 1).congr_deriv
      (by ring) |>.hasDerivWithinAt
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hq_deriv hq_inj
    (fun ν ↦ Φ (ν • u.1 + Real.sqrt (1 - ν ^ 2) • (θ.1 : R3)))
  rw [hq_img] at hsub; rw [hsub]
  have hcongr :
      ∫⁻ μ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal |4 * μ| * Φ (q μ • u.1 + Real.sqrt (1 - q μ ^ 2) • (θ.1 : R3)) =
        ∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal 4 * (ENNReal.ofReal μ *
          Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ?_
    have hq_sqrt : Real.sqrt (1 - q μ ^ 2) = 2 * μ * Real.sqrt (1 - μ ^ 2) := by
      rw [show 1 - q μ ^ 2 = (2 * μ) ^ 2 * (1 - μ ^ 2) by dsimp only [q]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hμ.1])]
    rw [abs_of_pos (by linarith [hμ.1]), ENNReal.ofReal_mul (by norm_num), mul_assoc, hq_sqrt,
      ← collisionSigmaDir_cyl hu1 horth μ]
  have hcont_dir : Continuous fun μ : ℝ ↦
      collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)) :=
    (continuous_collisionSigmaDir_right u.1).comp ((continuous_id.smul continuous_const).add
      ((Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_pow 2))).smul continuous_const))
  have hm : Measurable fun μ : ℝ ↦ ENNReal.ofReal μ *
      Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3))) :=
    ENNReal.measurable_ofReal.mul (hΦ.comp hcont_dir.measurable)
  rw [hcongr, lintegral_const_mul _ hm, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.ofReal_one, one_mul]

/-- **Coordinate-free `n ↦ σ` spherical doubling identity on `S²`**:
for any `u ∈ S²` and measurable `Φ : ℝ³ → ℝ≥0∞`,
`∫⁻_{S²} |⟪u, n⟫| Φ(σ(u, n)) dσ(n) = (1/2) ∫⁻_{S²} Φ(σ) dσ(σ)`. -/
theorem lintegral_sphereThree_abs_inner_collisionSigmaDir (u : UnitSphere 3)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ n : UnitSphere 3, ENNReal.ofReal |⟪u.1, n.1⟫_ℝ| * Φ (collisionSigmaDir u.1 n.1)
        ∂sphereMeasure 3) =
      ENNReal.ofReal (1 / 2) * ∫⁻ σ : UnitSphere 3, Φ σ.1 ∂sphereMeasure 3 := by
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hLHS_meas :
      Measurable (fun n : R3 ↦ ENNReal.ofReal |⟪u.1, n⟫_ℝ| * Φ (collisionSigmaDir u.1 n)) :=
    (ENNReal.measurable_ofReal.comp ((continuous_const.inner continuous_id).abs).measurable).mul
      (hΦ.comp (continuous_collisionSigmaDir_right u.1).measurable)
  rw [lintegral_sphereThree_cylindrical u hLHS_meas, lintegral_sphereThree_cylindrical u hΦ]
  have hsplit_set : Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioo (-1 : ℝ) 1 := by
    rw [ae_eq_set]; constructor
    · exact measure_mono_null (fun μ h ↦ by
        rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd ⟨by linarith, by linarith⟩ h.2)
        measure_empty
    · refine measure_mono_null (fun μ h ↦ ?_) (measure_singleton (0 : ℝ))
      by_contra hne
      rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hne) with hlt | hgt
      · exact h.2 (Or.inl ⟨h.1.1, hlt⟩)
      · exact h.2 (Or.inr ⟨hgt, h.1.2⟩)
  have hslice_split (θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1) :
      (∫⁻ μ in Set.Ioo (-1 : ℝ) 1,
          ENNReal.ofReal |⟪u.1, μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)⟫_ℝ| *
            Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)))) =
        (∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
          Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • ((-θ).1 : R3)))) +
        (∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
          Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)))) := by
    have horth : ⟪u.1, (θ.1 : R3)⟫_ℝ = 0 := mem_orthogonal_span_singleton_iff.mp θ.1.2
    have hinner (μ : ℝ) : ⟪u.1, μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3)⟫_ℝ = μ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu1,
        one_pow, horth, mul_zero, add_zero, mul_one]
    simp_rw [hinner]
    rw [← setLIntegral_congr hsplit_set,
      Measure.restrict_union (Set.disjoint_left.mpr fun μ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo, lintegral_add_measure]
    congr 1
    · have himg : (fun μ : ℝ ↦ -μ) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
        ext μ; simp only [Set.mem_image, Set.mem_Ioo]; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · intro hμ; exact ⟨-μ, ⟨by linarith [hμ.2], by linarith [hμ.1]⟩, neg_neg μ⟩
      have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioo (0 : ℝ) 1)
        measurableSet_Ioo (fun μ _ ↦ (hasDerivAt_neg μ).hasDerivWithinAt) neg_injective.injOn
        (fun μ ↦ ENNReal.ofReal |μ| *
          Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3))))
      rw [himg] at hsub; rw [hsub]
      refine setLIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ?_
      have horth_neg : ⟪u.1, ((-θ).1 : R3)⟫_ℝ = 0 := by
        rw [show ((-θ).1 : R3) = -(θ.1 : R3) from rfl, inner_neg_right, horth, neg_zero]
      have hpt : collisionSigmaDir u.1 ((-μ) • u.1 + Real.sqrt (1 - (-μ) ^ 2) • (θ.1 : R3)) =
          collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • ((-θ).1 : R3)) := by
        rw [collisionSigmaDir_cyl hu1 horth (-μ), collisionSigmaDir_cyl hu1 horth_neg μ,
          show 1 - (-μ) ^ 2 = 1 - μ ^ 2 by ring]
        change (2 * (-μ) ^ 2 - 1) • u.1 + (2 * (-μ) * Real.sqrt (1 - μ ^ 2)) • (θ.1 : R3) =
          (2 * μ ^ 2 - 1) • u.1 + (2 * μ * Real.sqrt (1 - μ ^ 2)) • -(θ.1 : R3)
        module
      rw [hpt]; simp [abs_neg, one_mul, abs_of_pos hμ.1]
    · exact setLIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ by rw [abs_of_pos hμ.1]
  simp_rw [hslice_split]
  have hm_plus : Measurable fun θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 ↦
      ∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
        Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3))) :=
    measurable_cyl_Ioo u (G := fun μ v ↦ ENNReal.ofReal μ * Φ (collisionSigmaDir u.1 v))
      ((ENNReal.measurable_ofReal.comp measurable_snd).mul
        (hΦ.comp ((continuous_collisionSigmaDir_right u.1).comp
          (continuous_cyl_prod u)).measurable))
  have hm_neg : Measurable fun θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 ↦
      ∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
        Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • ((-θ).1 : R3))) :=
    hm_plus.comp continuous_neg.measurable
  rw [lintegral_add_left hm_neg]
  let eNeg : (Submodule.span ℝ {u.1})ᗮ ≃ₗᵢ[ℝ] (Submodule.span ℝ {u.1})ᗮ :=
    LinearIsometryEquiv.neg ℝ
  let mNeg : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 →
      Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 :=
    Subtype.map eNeg fun x hx ↦ by simpa using hx
  have hneg_pres :
      ∫⁻ θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1,
          (∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
            Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • ((-θ).1 : R3))))
          ∂(volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere =
        ∫⁻ θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1,
          (∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
            Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • (θ.1 : R3))))
          ∂(volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere := by
    have hmap : (volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere.map mNeg =
        (volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere := by
      rw [eNeg.map_toSphere, eNeg.measurePreserving.map_eq]
    rw [show (∫⁻ θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1,
        (∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
          Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • ((-θ).1 : R3))))
        ∂(volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere) =
        ∫⁻ θ, (∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal μ *
          Φ (collisionSigmaDir u.1 (μ • u.1 + Real.sqrt (1 - μ ^ 2) • ((mNeg θ).1 : R3))))
        ∂(volume : Measure (Submodule.span ℝ {u.1})ᗮ).toSphere from rfl,
      ← lintegral_map hm_plus (eNeg.continuous.measurable.subtype_map _), hmap]
  rw [hneg_pres]; simp_rw [lintegral_Ioo_zero_one_doubling u hΦ]
  have hm_nu : Measurable fun θ : Metric.sphere (0 : (Submodule.span ℝ {u.1})ᗮ) 1 ↦
      ∫⁻ ν in Set.Ioo (-1 : ℝ) 1, Φ (ν • u.1 + Real.sqrt (1 - ν ^ 2) • (θ.1 : R3)) :=
    measurable_cyl_Ioo u (G := fun _ v ↦ Φ v) (hΦ.comp (continuous_cyl_prod u).measurable)
  rw [lintegral_const_mul _ hm_nu, ← two_mul, ← mul_assoc,
    show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]

private lemma map_collisionSigmaDir_sphereMeasure_withDensity (u : UnitSphere 3) :
    ((sphereMeasure 3).withDensity (fun n ↦ ENNReal.ofReal |⟪u.1, n.1⟫_ℝ|)).map
        (collisionSigmaDirMap u) =
      ENNReal.ofReal (1 / 2) • sphereMeasure 3 := by
  have hcont : Continuous (collisionSigmaDirMap u) :=
    (continuous_collisionSigmaDir.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
      _
  ext s hs
  rw [Measure.map_apply hcont.measurable hs, withDensity_apply _ (hcont.measurable hs),
    smul_apply, smul_eq_mul]
  let S_amb : Set R3 := Subtype.val '' s
  have hS_amb : MeasurableSet S_amb :=
    (isClosed_sphere.isClosedEmbedding_subtypeVal.measurableEmbedding).measurableSet_image.mpr hs
  let Φ : R3 → ℝ≥0∞ := S_amb.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hL : (∫⁻ n in collisionSigmaDirMap u ⁻¹' s,
        ENNReal.ofReal |⟪u.1, n.1⟫_ℝ| ∂sphereMeasure 3) =
      ∫⁻ n : UnitSphere 3, ENNReal.ofReal |⟪u.1, n.1⟫_ℝ| * Φ (collisionSigmaDir u.1 n.1)
        ∂sphereMeasure 3 := by
    rw [← lintegral_indicator (hcont.measurable hs)]; refine lintegral_congr fun n ↦ ?_
    have hmem : collisionSigmaDir u.1 n.1 ∈ S_amb ↔ collisionSigmaDirMap u n ∈ s :=
      ⟨fun ⟨m, hm, heq⟩ ↦ (Subtype.ext heq.symm : collisionSigmaDirMap u n = m) ▸ hm,
        fun hn ↦ ⟨collisionSigmaDirMap u n, hn, rfl⟩⟩
    by_cases hn : collisionSigmaDirMap u n ∈ s <;>
      simp [Φ, Set.indicator, hn, mt hmem.mp, hmem.mpr]
  have hR : (∫⁻ σ : UnitSphere 3, Φ σ.1 ∂sphereMeasure 3) = sphereMeasure 3 s := by
    rw [← lintegral_indicator_one hs]; refine lintegral_congr fun σ ↦ ?_
    have hmem : σ.1 ∈ S_amb ↔ σ ∈ s :=
      ⟨fun ⟨m, hm, heq⟩ ↦ (Subtype.ext heq.symm : σ = m) ▸ hm, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
    by_cases hσ : σ ∈ s <;> simp [Φ, Set.indicator, hσ, mt hmem.mp, hmem.mpr]
  rw [hL, lintegral_sphereThree_abs_inner_collisionSigmaDir u (measurable_const.indicator hS_amb),
    hR]

/-- Bochner-integral form of the `n ↦ σ` spherical doubling identity on `S²`:
for any `u ∈ S²` and integrable `σ ↦ Φ(σ)`,
`∫_{S²} |⟪u, n⟫| Φ(σ(u, n)) dσ(n) = (1/2) ∫_{S²} Φ(σ) dσ(σ)`. -/
theorem integral_sphereThree_abs_inner_collisionSigmaDir (u : UnitSphere 3)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦ : Integrable (fun σ : UnitSphere 3 ↦ Φ σ.1) (sphereMeasure 3)) :
    (∫ n : UnitSphere 3, |⟪u.1, n.1⟫_ℝ| * Φ (collisionSigmaDir u.1 n.1) ∂sphereMeasure 3) =
      (1 / 2) * ∫ σ : UnitSphere 3, Φ σ.1 ∂sphereMeasure 3 := by
  let μw := (sphereMeasure 3).withDensity (fun n ↦ ENNReal.ofReal |⟪u.1, n.1⟫_ℝ|)
  have hcont : Continuous (collisionSigmaDirMap u) :=
    (continuous_collisionSigmaDir.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
      _
  have hmap := map_collisionSigmaDir_sphereMeasure_withDensity u
  have hΦ_smul : Integrable (fun σ : UnitSphere 3 ↦ Φ σ.1) (μw.map (collisionSigmaDirMap u)) :=
    hmap ▸ hΦ.smul_measure ENNReal.ofReal_ne_top
  have hm : Measurable (fun n : UnitSphere 3 ↦ ENNReal.ofReal |⟪u.1, n.1⟫_ℝ|) :=
    ENNReal.measurable_ofReal.comp ((continuous_const.inner continuous_subtype_val).abs).measurable
  have hLHS :
      (∫ n : UnitSphere 3, |⟪u.1, n.1⟫_ℝ| * Φ (collisionSigmaDir u.1 n.1) ∂sphereMeasure 3) =
        ∫ n : UnitSphere 3, Φ (collisionSigmaDirMap u n).1 ∂μw := by
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun n ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]; rfl)
  rw [hLHS, ← integral_map hcont.measurable.aemeasurable hΦ_smul.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]

end Papers.arxiv_2406_15077

end
