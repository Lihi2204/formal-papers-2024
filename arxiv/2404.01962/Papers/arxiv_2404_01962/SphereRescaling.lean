module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Li, Yannan Liu, Jian Lu,
   "Existence of solutions to the generalized dual Minkowski problem", arXiv:2404.01962,
   https://arxiv.org/abs/2404.01962. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.HomogeneousMoments
public import PaperLib.MeasureTheory.Integral.SphereSlice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Linear Change of Variables on the Unit Sphere (`arXiv:2404.01962`)

This helper module provides three spherical change-of-variables tools used in
`SphereIntegrals` to establish the power-reducing formula and diagonal spherical integral
estimates in Section 3 of
`arXiv:2404.01962`:

- `Papers.arxiv_2404_01962.euclideanDiagScaleEquiv`: diagonal scaling linear equivalence on
  `EuclideanSpace ℝ (Fin m)` and its determinant;
- `Papers.arxiv_2404_01962.integral_toSphere_ambient_comp_piLpCongrLeft`: permutation invariance
  of spherical integrals;
- `Papers.arxiv_2404_01962.integral_toSphere_comp_linearEquiv_of_continuousOn`: change of
  variables on `S^{n-1}` for continuous functions positively homogeneous of degree `-n` off zero.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### Diagonal scaling linear equivalence on `EuclideanSpace ℝ (Fin m)` -/

section DiagScale

/-- Diagonal scaling linear equivalence `x ↦ (x_i / s_i)_i` on `EuclideanSpace ℝ (Fin m)` for
nonzero diagonal entries `s : Fin m → ℝ`. Its inverse is `x ↦ (s_i * x_i)_i`. -/
noncomputable def euclideanDiagScaleEquiv {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0) :
    EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (fun i ↦ x i / s i)
  map_add' x y := by
    ext i
    simp [add_div]
  map_smul' c x := by
    ext i
    simp [mul_div_assoc]
  invFun x := WithLp.toLp 2 (fun i ↦ s i * x i)
  left_inv x := by
    ext i
    exact mul_div_cancel₀ (x i) (hs i)
  right_inv x := by
    ext i
    exact mul_div_cancel_left₀ (x i) (hs i)

theorem euclideanDiagScaleEquiv_def {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    euclideanDiagScaleEquiv s hs x = WithLp.toLp 2 (fun i ↦ x i / s i) := by rfl

@[simp]
theorem euclideanDiagScaleEquiv_apply {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    euclideanDiagScaleEquiv s hs x i = x i / s i := by rfl

theorem euclideanDiagScaleEquiv_symm_def {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    (euclideanDiagScaleEquiv s hs).symm x = WithLp.toLp 2 (fun i ↦ s i * x i) := by rfl

@[simp]
theorem euclideanDiagScaleEquiv_symm_apply {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (euclideanDiagScaleEquiv s hs).symm x i = s i * x i := by rfl

@[simp]
theorem det_euclideanDiagScaleEquiv {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0) :
    LinearMap.det ((euclideanDiagScaleEquiv s hs :
        EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      ∏ i : Fin m, (s i)⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((euclideanDiagScaleEquiv s hs :
        EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      Matrix.diagonal (fun i ↦ (s i)⁻¹) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearEquiv.coe_coe,
      euclideanDiagScaleEquiv_apply, EuclideanSpace.single]
    split_ifs with hij
    · subst hij; simp [div_eq_inv_mul]
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]

end DiagScale

/-! ### Permutation invariance of spherical integrals -/

section PermInvariance

/-- Coordinate permutation invariance of integrals over the unit sphere of
`EuclideanSpace ℝ (Fin n)`. -/
theorem integral_toSphere_ambient_comp_piLpCongrLeft {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f x.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toFun := Subtype.map e (fun x hx ↦ by simpa using hx)
      invFun := Subtype.map e.symm (fun x hx ↦ by simpa using hx)
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      continuous_toFun :=
        (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hmp_amb : MeasurePreserving e volume volume := e.measurePreserving
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map φ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    change (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map
      (Subtype.map e fun x hx ↦ by simpa using hx) = _
    rw [LinearIsometryEquiv.map_toSphere e volume, hmp_amb.map_eq]
  have hmp : MeasurePreserving φ
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    ⟨φ.measurable, hmap⟩
  have heq := hmp.integral_comp φ.measurableEmbedding (fun x : sphere _ 1 ↦ f x.1)
  have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f (φ x).1) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f (e x.1) := rfl
  rwa [hfun] at heq

end PermInvariance

/-! ### Linear change of variables for `(-n)`-homogeneous spherical integrals -/

section LinearChangeOfVariables

private lemma integral_Ioi_indicator_Icc_inv {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ r in Ioi (0 : ℝ),
      (Icc a (Real.exp 1 * a)).indicator (fun t : ℝ ↦ t⁻¹ * c) r = c := by
  have hsub : Icc a (Real.exp 1 * a) ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le ha hr.1
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [Real.add_one_le_exp (1 : ℝ)]),
    intervalIntegral.integral_mul_const,
    integral_inv_of_pos ha (mul_pos (Real.exp_pos 1) ha),
    mul_div_cancel_right₀ _ ha.ne', Real.log_exp, one_mul]

private lemma volume_map_linearEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (T : E ≃ₗ[ℝ] E) :
    (volume : Measure E).map T =
      ENNReal.ofReal |LinearMap.det (T.symm : E →ₗ[ℝ] E)| • (volume : Measure E) := by
  have hT_meas : Measurable T := T.toLinearMap.continuous_of_finiteDimensional.measurable
  ext s hs
  rw [Measure.map_apply hT_meas hs, smul_apply, smul_eq_mul,
    Measure.addHaar_preimage_linearEquiv volume T s]

/-- Change of variables on the unit sphere of a finite-dimensional nontrivial real inner product
space `E`: if `H : E → ℝ` is continuous on `E \ {0}` and positively homogeneous of degree
`-finrank ℝ E` off zero, then for any linear equivalence `T : E ≃ₗ[ℝ] E`,
`∫ ω : S^{n-1}, H (T ω) = |det T|⁻¹ * ∫ η : S^{n-1}, H η`. -/
theorem integral_toSphere_comp_linearEquiv_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (T : E ≃ₗ[ℝ] E) {H : E → ℝ}
    (hH_cont : ContinuousOn H ({0}ᶜ : Set E))
    (hH_hom : MeasureTheory.IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H) :
    ∫ ω : sphere (0 : E) 1, H (T ω.1) ∂(volume : Measure E).toSphere =
      |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ *
        ∫ η : sphere (0 : E) 1, H η.1 ∂(volume : Measure E).toSphere := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_cast : ((d - 1 : ℕ) : ℝ) + -(d : ℝ) = -1 := by
    rw [Nat.cast_sub hd_pos, Nat.cast_one]
    ring
  let A : Set E := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ Real.exp 1}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA_bdd : Bornology.IsBounded A :=
    (isBounded_closedBall (x := (0 : E)) (r := Real.exp 1)).subset fun y hy ↦ by
      simpa [mem_closedBall_zero_iff] using hy.2
  have hA_compact : IsCompact A :=
    Metric.isCompact_of_isClosed_isBounded hA_closed hA_bdd
  have hA_sub : A ⊆ ({0}ᶜ : Set E) := fun y hy h0 ↦ by
    have hy0 : y = 0 := h0
    have h1 : (1 : ℝ) ≤ ‖y‖ := hy.1
    rw [hy0, norm_zero] at h1
    linarith
  let g : E → ℝ := A.indicator H
  have hg_int : Integrable g volume :=
    (hH_cont.mono hA_sub).integrableOn_compact hA_compact |>.integrable_indicator
      hA_closed.measurableSet
  have hT_cont : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hTsymm_cont : Continuous T.symm := T.symm.toLinearMap.continuous_of_finiteDimensional
  have hTA_compact : IsCompact (T ⁻¹' A) := by
    have heq : T ⁻¹' A = T.symm '' A := by
      ext x
      simp only [mem_preimage, mem_image]
      exact ⟨fun hx ↦ ⟨T x, hx, T.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, T.apply_symm_apply]; exact hy⟩
    rw [heq]
    exact hA_compact.image hTsymm_cont
  have hgT_eq : (fun x : E ↦ g (T x)) = (T ⁻¹' A).indicator (fun x ↦ H (T x)) := by
    ext x
    by_cases hx : T x ∈ A
    · simp [g, hx]
    · simp [g, hx]
  have hgT_int : Integrable (fun x : E ↦ g (T x)) volume := by
    rw [hgT_eq]
    have hcont_on : ContinuousOn (fun x ↦ H (T x)) (T ⁻¹' A) :=
      (hH_cont.mono hA_sub).comp hT_cont.continuousOn (mapsTo_preimage T A)
    exact hcont_on.integrableOn_compact hTA_compact |>.integrable_indicator
      (hA_closed.preimage hT_cont).measurableSet
  have hstep_base :
      ∫ y : E, g y = ∫ η : sphere (0 : E) 1, H η.1 ∂(volume : Measure E).toSphere := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi g hg_int]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    have hη_ne : (η : E) ≠ 0 := by
      intro h0
      have := norm_eq_of_mem_sphere η
      simp [h0] at this
    have hinner : EqOn (fun r : ℝ ↦ r ^ (d - 1) • g (r • (η : E)))
        ((Icc 1 (Real.exp 1 * 1)).indicator (fun r : ℝ ↦ r⁻¹ * H η.1)) (Ioi (0 : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ‖r • (η : E)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere η, mul_one]
      by_cases hmem : r ∈ Icc 1 (Real.exp 1 * 1)
      · have hA_mem : r • (η : E) ∈ A := by
          refine ⟨?_, ?_⟩
          · rw [hnorm]; exact hmem.1
          · rw [hnorm]; simpa using hmem.2
        simp only [smul_eq_mul, g, indicator_of_mem hA_mem, indicator_of_mem hmem]
        rw [hH_hom hη_ne hr_pos, ← mul_assoc, ← Real.rpow_natCast r (d - 1),
          ← Real.rpow_add hr_pos, hd_cast, Real.rpow_neg_one]
      · have hA_nmem : r • (η : E) ∉ A := by
          intro hA_mem
          apply hmem
          refine ⟨?_, ?_⟩
          · rw [← hnorm]; exact hA_mem.1
          · rw [mul_one, ← hnorm]; exact hA_mem.2
        simp only [smul_eq_mul, g, indicator_of_notMem hA_nmem, indicator_of_notMem hmem, mul_zero]
    dsimp only
    rw [show Module.finrank ℝ E = d from rfl, setIntegral_congr_fun measurableSet_Ioi hinner]
    exact integral_Ioi_indicator_Icc_inv zero_lt_one (H η.1)
  have hstep_T : ∫ x : E, g (T x) =
      ∫ ω : sphere (0 : E) 1, H (T ω.1) ∂(volume : Measure E).toSphere := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi (fun x ↦ g (T x)) hgT_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hω_ne : (ω : E) ≠ 0 := by
      intro h0
      have := norm_eq_of_mem_sphere ω
      simp [h0] at this
    have hTω_ne : T ω.1 ≠ 0 := (map_ne_zero_iff T T.injective).mpr hω_ne
    have hTω_pos : 0 < ‖T ω.1‖ := norm_pos_iff.mpr hTω_ne
    let a : ℝ := ‖T ω.1‖⁻¹
    have ha_pos : 0 < a := inv_pos.mpr hTω_pos
    have hinner : EqOn (fun r : ℝ ↦ r ^ (d - 1) • g (T (r • (ω : E))))
        ((Icc a (Real.exp 1 * a)).indicator (fun r : ℝ ↦ r⁻¹ * H (T ω.1))) (Ioi (0 : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ‖T (r • (ω : E))‖ = r * ‖T ω.1‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hr_pos.le]
      by_cases hmem : r ∈ Icc a (Real.exp 1 * a)
      · have hA_mem : T (r • (ω : E)) ∈ A := by
          refine ⟨?_, ?_⟩
          · rw [hnorm]
            have h1 := (inv_le_iff_one_le_mul₀ hTω_pos).mp hmem.1
            linarith
          · rw [hnorm]
            have h2 := mul_le_mul_of_nonneg_right hmem.2 hTω_pos.le
            simpa [a, mul_assoc, inv_mul_cancel₀ hTω_pos.ne'] using h2
        simp only [smul_eq_mul, g, indicator_of_mem hA_mem, indicator_of_mem hmem]
        rw [map_smul, hH_hom hTω_ne hr_pos, ← mul_assoc, ← Real.rpow_natCast r (d - 1),
          ← Real.rpow_add hr_pos, hd_cast, Real.rpow_neg_one]
      · have hA_nmem : T (r • (ω : E)) ∉ A := by
          intro hA_mem
          apply hmem
          refine ⟨?_, ?_⟩
          · exact (inv_le_iff_one_le_mul₀ hTω_pos).mpr
              (by rw [← hnorm]; exact hA_mem.1)
          · have h2 := mul_le_mul_of_nonneg_right hA_mem.2 ha_pos.le
            rw [hnorm, mul_assoc, mul_inv_cancel₀ hTω_pos.ne', mul_one] at h2
            exact h2
        simp only [smul_eq_mul, g, indicator_of_notMem hA_nmem, indicator_of_notMem hmem, mul_zero]
    dsimp only
    rw [show Module.finrank ℝ E = d from rfl, setIntegral_congr_fun measurableSet_Ioi hinner]
    exact integral_Ioi_indicator_Icc_inv ha_pos (H (T ω.1))
  have hcov : ∫ x : E, g (T x) = |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ * ∫ y : E, g y := by
    let eT : E ≃ₜ E :=
      { toEquiv := T.toEquiv
        continuous_toFun := hT_cont
        continuous_invFun := hTsymm_cont }
    have hmap_int : ∫ y : E, g y ∂((volume : Measure E).map T) = ∫ x : E, g (T x) :=
      eT.measurableEmbedding.integral_map g
    have hdet_mul : LinearMap.det (T : E →ₗ[ℝ] E) * LinearMap.det (T.symm : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (T : E →ₗ[ℝ] E).comp (T.symm : E →ₗ[ℝ] E) = LinearMap.id := by ext x; simp
      rw [hcomp, LinearMap.det_id]
    have hdet_symm : |LinearMap.det (T.symm : E →ₗ[ℝ] E)| = |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right hdet_mul, abs_inv]
    rw [← hmap_int, volume_map_linearEquiv T, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), hdet_symm]
  rw [← hstep_T, hcov, hstep_base]

end LinearChangeOfVariables

end Papers.arxiv_2404_01962
