module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_02257.Potentials
public import Papers.arxiv_2410_02257.RenormalizedPotentials

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Count

/-!
# Barycenters and Holomorphic Barycenters in Bergman Balls

This module formalizes Section 5 (`\ref{Bergman}`, Theorem 5.1 `\ref{mainth2}`, Definitions 5.2–5.3,
Corollary 5.4 `\ref{t2}`, Definition 5.5, and Theorem 5.6; Remark 5.7 is formalized in
`RemarkComparison.lean`) of Vladimir Jaćimović and David Kalaj, *"Conformal and holomorphic
barycenters in hyperbolic balls"* (`arXiv:2410.02257`), proved under standard Lean axioms:

* Stationary-point optimality on `BergmanUnitBall E` via Corollary 3.6
  (`isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn`) and parametric differentiation
  under the integral sign at the origin for the renormalized potential
  `z ↦ renormalizedBergmanPotential μ K (p_a(z))`, without requiring boundary logarithmic moment
  integrability on `K`.
* **Theorem 5.1** (`\ref{mainth2}`): existence and uniqueness of the Bergman barycenter
  `bergmanMeasureBarycenter μ K ∈ ball (0 : E) 1` (Definition 5.2) for any `μ`-null-measurable
  subset `K ⊆ ball (0 : E) 1` with `0 < μ K < ⊤`, characterizing it as the unique global minimizer
  of `renormalizedBergmanPotential μ K` (and of `bergmanPotential μ K` whenever boundary
  logarithmic integrability holds).
* **Definition 5.3**: the holomorphic barycenter `holomorphicBarycenter E K` with respect to the
  Bergman hyperbolic volume measure `bergmanMeasure E` (`\ref{hyp_meas}`).
* **Corollary 5.4** (`\ref{t2}`) and **Definition 5.5** (`finiteHolomorphicBarycenter`): existence
  and uniqueness (up to unitary transformation) of a holomorphic ball automorphism centering a
  finite tuple of points in `ball (0 : E) 1`, together with agreement with the counting-measure
  barycenter on finite sets.
* **Theorem 5.6**: holomorphic invariance of `holomorphicBarycenter` (for arbitrary
  `bergmanMeasure`-null-measurable subsets of finite positive measure) and
  `finiteHolomorphicBarycenter` under arbitrary automorphisms `bergmanAut U a`.

## Main declarations

* `integral_ballAutomorphism_eq_zero_iff_isMinOn_renormalizedBergmanPotential`,
  `Papers.arxiv_2410_02257.renormalizedBergmanPotential_eq_sub`,
  `Papers.arxiv_2410_02257.integral_ballAutomorphism_eq_zero_iff_isMinOn_bergmanPotential`,
  `Papers.arxiv_2410_02257.existsUnique_integral_ballAutomorphism_eq_zero`:
  Theorem 5.1 (`\ref{mainth2}`).
* `Papers.arxiv_2410_02257.bergmanMeasureBarycenter`,
  `Papers.arxiv_2410_02257.isMinOn_renormalizedBergmanPotential_bergmanMeasureBarycenter`,
  `Papers.arxiv_2410_02257.isMinOn_bergmanPotential_bergmanMeasureBarycenter`,
  `Papers.arxiv_2410_02257.holomorphicBarycenter`: Definitions 5.2 and 5.3.
* `Papers.arxiv_2410_02257.finiteBergmanPotential`,
  `Papers.arxiv_2410_02257.existsUnique_sum_ballAutomorphism_eq_zero`,
  `Papers.arxiv_2410_02257.corollary_t2_bergmanAut_centered`,
  `Papers.arxiv_2410_02257.finiteHolomorphicBarycenter`,
  `Papers.arxiv_2410_02257.bergmanMeasureBarycenter_count_eq_finiteHolomorphicBarycenter`:
  Corollary 5.4 (`\ref{t2}`) and Definition 5.5.
* `Papers.arxiv_2410_02257.holomorphicBarycenter_image_bergmanAut`,
  `Papers.arxiv_2410_02257.finiteHolomorphicBarycenter_comp_bergmanAut`: Theorem 5.6.

## Source correspondence

* `\ref{mainth2}`, Definitions 5.2–5.3 (Section 5, Theorem 5.1):
  `integral_ballAutomorphism_eq_zero_iff_isMinOn_renormalizedBergmanPotential`,
  `integral_ballAutomorphism_eq_zero_iff_isMinOn_bergmanPotential`,
  `existsUnique_integral_ballAutomorphism_eq_zero`, `bergmanMeasureBarycenter`,
  `holomorphicBarycenter`.
* `\ref{t2}`, Definition 5.5, Theorem 5.6 (Section 5.1): `finiteBergmanPotential`,
  `existsUnique_sum_ballAutomorphism_eq_zero`, `corollary_t2_bergmanAut_centered`,
  `finiteHolomorphicBarycenter`, `bergmanMeasureBarycenter_count_eq_finiteHolomorphicBarycenter`,
  `holomorphicBarycenter_image_bergmanAut`, `finiteHolomorphicBarycenter_comp_bergmanAut`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02257

open Filter MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### Radial Geodesics and Stationary-Point Optimality on `BergmanUnitBall` -/

section BergmanRadialOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma bergmanGeodesic_origin_val {w : E} (hw : w ∈ ball (0 : E) 1) (t : ℝ) :
    (bergmanGeodesic (BergmanUnitBall.origin : BergmanUnitBall E)
      ⟨w, mem_ball_zero_iff.mp hw⟩ t).val =
      @ite _ (w = 0) (Classical.dec _) 0
        (((Real.tanh (t * Real.artanh ‖w‖) * ‖w‖⁻¹ : ℝ) : ℂ) • w) := by
  by_cases hw0 : w = 0
  · subst hw0
    simp [val_bergmanGeodesic, BergmanUnitBall.val_origin]
  · simp only [val_bergmanGeodesic, BergmanUnitBall.val_origin, hw0, ↓reduceIte]
    rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero]
    simp [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero, hw0, smul_smul]

private lemma hasDerivAt_bergmanGeodesic_origin_zero {w : E} (hw : w ∈ ball (0 : E) 1) :
    HasDerivAt (fun t : ℝ ↦ (bergmanGeodesic (BergmanUnitBall.origin : BergmanUnitBall E)
      ⟨w, mem_ball_zero_iff.mp hw⟩ t).val)
      (@ite _ (w = 0) (Classical.dec _) 0
        (((Real.artanh ‖w‖ * ‖w‖⁻¹ : ℝ) : ℂ) • w)) 0 := by
  have heq : (fun t : ℝ ↦ (bergmanGeodesic (BergmanUnitBall.origin : BergmanUnitBall E)
      ⟨w, mem_ball_zero_iff.mp hw⟩ t).val) =
      fun t : ℝ ↦ @ite _ (w = 0) (Classical.dec _) 0
        (((Real.tanh (t * Real.artanh ‖w‖) * ‖w‖⁻¹ : ℝ) : ℂ) • w) :=
    funext (bergmanGeodesic_origin_val hw)
  rw [heq]
  by_cases hw0 : w = 0
  · simp [hw0, hasDerivAt_const]
  · simp only [hw0, ↓reduceIte]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.tanh (t * Real.artanh ‖w‖))
        ((1 / Real.cosh (0 * Real.artanh ‖w‖) ^ 2) * (1 * Real.artanh ‖w‖)) 0 :=
      ((Real.hasDerivAt_tanh (0 * Real.artanh ‖w‖)).comp 0
        ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.artanh ‖w‖)) :
        HasDerivAt (Real.tanh ∘ fun t : ℝ ↦ t * Real.artanh ‖w‖) _ 0)
    simp only [zero_mul, Real.cosh_zero, one_pow, div_one, one_mul] at h1
    have h2 : HasDerivAt (fun t : ℝ ↦ ((Real.tanh (t * Real.artanh ‖w‖) * ‖w‖⁻¹ : ℝ) : ℂ))
        (((Real.artanh ‖w‖ * ‖w‖⁻¹ : ℝ) : ℂ)) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (h1.mul_const (‖w‖⁻¹))
    exact h2.smul_const w

private lemma isMinOn_of_hasFDerivAt_zero_of_isStrictlyGeodesicallyConvexOn_bergmanBall
    {f : E → ℝ} (hf_conv : IsStrictlyGeodesicallyConvexOn (Set.univ : Set (BergmanUnitBall E))
      (fun z ↦ f z.val))
    (hf_diff : DifferentiableAt ℝ f 0) (hf_stat : fderiv ℝ f 0 = 0) :
    IsMinOn f (ball (0 : E) 1) 0 := by
  have hmin : IsMinOn (f ∘ fun z : BergmanUnitBall E ↦ z.val)
      (Set.univ : Set (BergmanUnitBall E)) BergmanUnitBall.origin :=
    isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn
      (X := BergmanUnitBall E) (φ := fun z : BergmanUnitBall E ↦ z.val)
      (S := Set.univ) (f := f) (a := BergmanUnitBall.origin)
      hf_conv (mem_univ _) hf_diff hf_stat fun y _ _ ↦
        ⟨bergmanGeodesic BergmanUnitBall.origin y, _,
          isGeodesicSegment_bergmanGeodesic BergmanUnitBall.origin y,
          (hasDerivAt_bergmanGeodesic_origin_zero
            (mem_ball_zero_iff.mpr y.norm_lt_one)).hasDerivWithinAt⟩
  intro w hw
  exact hmin (mem_univ (⟨w, mem_ball_zero_iff.mp hw⟩ : BergmanUnitBall E))

end BergmanRadialOptimality

/-! ### Differentiation Under the Integral and Theorem 5.1 (`\ref{mainth2}`) -/

section BergmanBarycenterThm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma norm_sq_one_sub_inner_ge_of_norm_lt_quarter {z u : E}
    (hz : ‖z‖ < 1 / 4) (hu : ‖u‖ < 1) :
    (9 / 16 : ℝ) ≤ ‖1 - ⟪u, z⟫_ℂ‖ ^ 2 := by
  have hcs : ‖⟪u, z⟫_ℂ‖ ≤ 1 / 4 := by
    calc ‖⟪u, z⟫_ℂ‖ ≤ ‖u‖ * ‖z‖ := norm_inner_le_norm u z
      _ ≤ 1 * (1 / 4) := by nlinarith [norm_nonneg u, norm_nonneg z]
      _ = 1 / 4 := by ring
  have hge : 3 / 4 ≤ ‖1 - ⟪u, z⟫_ℂ‖ := by
    calc (3 / 4 : ℝ) = ‖(1 : ℂ)‖ - 1 / 4 := by norm_num
      _ ≤ ‖(1 : ℂ)‖ - ‖⟪u, z⟫_ℂ‖ := by linarith
      _ ≤ ‖(1 : ℂ) - ⟪u, z⟫_ℂ‖ := norm_sub_norm_le 1 ⟪u, z⟫_ℂ
  nlinarith

private noncomputable def bergmanDenomFDeriv (z u : E) : E →L[ℝ] ℝ :=
  (-2 : ℝ) • (Complex.reCLM.comp (((1 - ⟪z, u⟫_ℂ) • innerSL ℂ u).restrictScalars ℝ))

private lemma hasFDerivAt_norm_sq_one_sub_inner (z u : E) :
    HasFDerivAt (fun w : E ↦ ‖1 - ⟪u, w⟫_ℂ‖ ^ 2) (bergmanDenomFDeriv z u) z := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  have hlin : HasFDerivAt (fun w : E ↦ (1 : ℂ) - ⟪u, w⟫_ℂ) (-innerSL ℂ u) z := by
    have h := ((innerSL ℂ u).hasFDerivAt (x := z)).const_sub (1 : ℂ)
    simpa only [innerSL_apply_apply] using h
  have hnsq : HasFDerivAt (fun w : E ↦ ‖1 - ⟪u, w⟫_ℂ‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ ((1 : ℂ) - ⟪u, z⟫_ℂ)).comp
        ((-innerSL ℂ u).restrictScalars ℝ)) z := by
    have h := hlin.restrictScalars ℝ
    simpa [real_inner_self_eq_norm_sq, two_smul] using h.norm_sq
  refine hnsq.congr_fderiv ?_
  ext v
  simp only [bergmanDenomFDeriv, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', neg_apply, Pi.smul_apply,
    innerSL_apply_apply, Complex.reCLM_apply, smul_eq_mul, Complex.inner]
  have hconj : starRingEnd ℂ (1 - ⟪u, z⟫_ℂ) = 1 - ⟪z, u⟫_ℂ := by
    simp [inner_conj_symm]
  rw [hconj]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.neg_re, Complex.neg_im]
  ring

private noncomputable def bergmanShiftKernel (z u : E) : ℝ :=
  -Real.log (1 - ‖z‖ ^ 2) + Real.log (‖1 - ⟪u, z⟫_ℂ‖ ^ 2)

private noncomputable def bergmanShiftKernelFDeriv (z u : E) : E →L[ℝ] ℝ :=
  let _ := InnerProductSpace.rclikeToReal ℂ E
  ((2 * (1 - ‖z‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ z +
    (‖1 - ⟪u, z⟫_ℂ‖ ^ 2)⁻¹ • bergmanDenomFDeriv z u

private lemma hasFDerivAt_bergmanShiftKernel {z u : E} (hz : ‖z‖ < 1 / 4) (hu : ‖u‖ < 1) :
    HasFDerivAt (fun w : E ↦ bergmanShiftKernel w u) (bergmanShiftKernelFDeriv z u) z := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd : 0 < ‖1 - ⟪u, z⟫_ℂ‖ ^ 2 := lt_of_lt_of_le (by norm_num)
    (norm_sq_one_sub_inner_ge_of_norm_lt_quarter hz hu)
  have h1 : HasFDerivAt (fun w : E ↦ -Real.log (1 - ‖w‖ ^ 2))
      (((2 * (1 - ‖z‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ z) z := by
    have hnsq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      simpa [real_inner_self_eq_norm_sq, two_smul] using (hasFDerivAt_id z).norm_sq
    refine ((hnsq.const_sub 1).log hz1.ne').neg.congr_fderiv ?_
    ext v
    simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun w : E ↦ Real.log (‖1 - ⟪u, w⟫_ℂ‖ ^ 2))
      ((‖1 - ⟪u, z⟫_ℂ‖ ^ 2)⁻¹ • bergmanDenomFDeriv z u) z :=
    (hasFDerivAt_norm_sq_one_sub_inner z u).log hd.ne'
  exact h1.add h2

private lemma norm_bergmanShiftKernelFDeriv_le {z u : E} (hz : ‖z‖ < 1 / 4) (hu : ‖u‖ < 1) :
    ‖bergmanShiftKernelFDeriv z u‖ ≤ 6 := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  have hz1 : 15 / 16 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd : (9 / 16 : ℝ) ≤ ‖1 - ⟪u, z⟫_ℂ‖ ^ 2 := norm_sq_one_sub_inner_ge_of_norm_lt_quarter hz hu
  have h1_le : ‖((2 * (1 - ‖z‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
    have hinv : (1 - ‖z‖ ^ 2)⁻¹ ≤ 16 / 15 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    nlinarith [norm_nonneg z]
  have h2_le : ‖(‖1 - ⟪u, z⟫_ℂ‖ ^ 2)⁻¹ • bergmanDenomFDeriv z u‖ ≤ 5 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinv : (‖1 - ⟪u, z⟫_ℂ‖ ^ 2)⁻¹ ≤ 16 / 9 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hnum : ‖bergmanDenomFDeriv z u‖ ≤ 5 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      dsimp only [bergmanDenomFDeriv]
      simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', Pi.smul_apply,
        innerSL_apply_apply, Complex.reCLM_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg]
      have hmul_le : ‖(1 - ⟪z, u⟫_ℂ) * ⟪u, v⟫_ℂ‖ ≤ (5 / 4) * ‖v‖ := by
        rw [norm_mul]
        have h1 : ‖1 - ⟪z, u⟫_ℂ‖ ≤ 5 / 4 := by
          calc ‖(1 : ℂ) - ⟪z, u⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪z, u⟫_ℂ‖ := norm_sub_le _ _
            _ ≤ 1 + ‖z‖ * ‖u‖ := by rw [norm_one]; gcongr; exact norm_inner_le_norm z u
            _ ≤ 5 / 4 := by nlinarith [norm_nonneg z, norm_nonneg u]
        have h2 : ‖⟪u, v⟫_ℂ‖ ≤ ‖v‖ := by
          calc ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
            _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hu.le (norm_nonneg v)
            _ = ‖v‖ := one_mul _
        exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      have habs2 : |(2 : ℝ)| = 2 := by norm_num
      have hre' : |((1 - ⟪z, u⟫_ℂ) * ⟪u, v⟫_ℂ).re| ≤ (5 / 4) * ‖v‖ :=
        (Complex.abs_re_le_norm _).trans hmul_le
      nlinarith
    nlinarith [norm_nonneg (bergmanDenomFDeriv z u)]
  calc ‖bergmanShiftKernelFDeriv z u‖
      ≤ ‖((2 * (1 - ‖z‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ z‖ +
          ‖(‖1 - ⟪u, z⟫_ℂ‖ ^ 2)⁻¹ • bergmanDenomFDeriv z u‖ := norm_add_le _ _
    _ ≤ 1 + 5 := add_le_add h1_le h2_le
    _ = 6 := by norm_num

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma integrableOn_ballAutomorphism [FiniteDimensional ℝ E]
    {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1) (hK_fin : μ K < ⊤)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    IntegrableOn (Complex.ballAutomorphism a) K μ := by
  have : Fact (μ K < ⊤) := ⟨hK_fin⟩
  have hcont : ContinuousOn (Complex.ballAutomorphism a) (ball (0 : E) 1) :=
    (Complex.differentiableOn_ballAutomorphism ha).continuousOn
  refine (integrableOn_const (C := (1 : ℝ))).mono'
    ((hcont.aestronglyMeasurable isOpen_ball.measurableSet).mono_measure
      (Measure.restrict_mono hK_sub le_rfl)) ?_
  filter_upwards [ae_restrict_mem₀ hK_meas] with w hwK
  exact (mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha (hK_sub hwK))).le

private lemma hasFDerivAt_renormalizedBergmanPotential_ballAutomorphism_zero
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_fin : μ K < ⊤) {a : E} (ha : a ∈ ball (0 : E) 1) :
    HasFDerivAt (fun z : E ↦ renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z))
      ((-2 : ℝ) •
        (Complex.reCLM.comp
          ((innerSL ℂ (∫ w in K, Complex.ballAutomorphism a w ∂μ)).restrictScalars ℝ))) 0 := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  have : Fact (μ K < ⊤) := ⟨hK_fin⟩
  set F : E → E → ℝ := fun z w ↦ bergmanShiftKernel z (Complex.ballAutomorphism a w)
  set F' : E → E → E →L[ℝ] ℝ := fun z w ↦ bergmanShiftKernelFDeriv z (Complex.ballAutomorphism a w)
  have hF_meas : ∀ z ∈ ball (0 : E) (1 / 4), AEStronglyMeasurable (F z) (μ.restrict K) := by
    intro z hz
    have hcont : ContinuousOn (fun w ↦ F z w) (ball (0 : E) 1) := by
      have hsymm_eq : (fun w ↦ ‖1 - ⟪Complex.ballAutomorphism a w, z⟫_ℂ‖ ^ 2) =
          (fun w ↦ ‖1 - ⟪z, Complex.ballAutomorphism a w⟫_ℂ‖ ^ 2) := by
        ext w
        have hc : starRingEnd ℂ (1 - ⟪Complex.ballAutomorphism a w, z⟫_ℂ) =
            1 - ⟪z, Complex.ballAutomorphism a w⟫_ℂ := by simp [inner_conj_symm]
        rw [← hc, Complex.norm_conj]
      have h1 : ContinuousOn (fun w ↦ ‖1 - ⟪Complex.ballAutomorphism a w, z⟫_ℂ‖ ^ 2)
          (ball (0 : E) 1) := by
        rw [hsymm_eq]
        refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
        exact continuousOn_const.sub ((innerSL ℂ z).continuous.comp_continuousOn
          (Complex.differentiableOn_ballAutomorphism ha).continuousOn)
      refine ContinuousOn.add continuousOn_const (ContinuousOn.log h1 fun w hw ↦ ?_)
      have hw' : ‖Complex.ballAutomorphism a w‖ < 1 :=
        mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha hw)
      have hz' : ‖z‖ < 1 / 4 := mem_ball_zero_iff.mp hz
      exact (lt_of_lt_of_le (by norm_num)
        (norm_sq_one_sub_inner_ge_of_norm_lt_quarter hz' hw')).ne'
    exact (hcont.aestronglyMeasurable isOpen_ball.measurableSet).mono_measure
      (Measure.restrict_mono hK_sub le_rfl)
  have hF_int : Integrable (F 0) (μ.restrict K) := by
    have hzero : F 0 = fun _ ↦ (0 : ℝ) := by
      ext w
      simp [F, bergmanShiftKernel]
    rw [hzero]
    exact integrable_zero _ _ _
  have hF'0_eq : F' 0 = fun w ↦ (-2 : ℝ) • innerSL ℝ (Complex.ballAutomorphism a w) := by
    ext w v
    simp [F', bergmanShiftKernelFDeriv, bergmanDenomFDeriv, innerSL_apply_apply]
    rfl
  have hF'0_cont : ContinuousOn
      (fun w ↦ (-2 : ℝ) • innerSL ℝ (Complex.ballAutomorphism a w)) (ball (0 : E) 1) :=
    ContinuousOn.smul (continuousOn_const (c := (-2 : ℝ)))
      ((innerSL ℝ (E := E)).continuous.comp_continuousOn
        (Complex.differentiableOn_ballAutomorphism ha).continuousOn)
  have hF'_meas : AEStronglyMeasurable (F' 0) (μ.restrict K) := by
    rw [hF'0_eq]
    exact (hF'0_cont.aestronglyMeasurable isOpen_ball.measurableSet).mono_measure
      (Measure.restrict_mono hK_sub le_rfl)
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball (0 : E) (1 / 4)) (bound := fun _ ↦ (6 : ℝ))
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))) hF_meas)
    hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem₀ hK_meas] with w hwK z hz
      exact norm_bergmanShiftKernelFDeriv_le (mem_ball_zero_iff.mp hz)
        (mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha (hK_sub hwK))))
    integrableOn_const
    (by
      filter_upwards [ae_restrict_mem₀ hK_meas] with w hwK z hz
      exact hasFDerivAt_bergmanShiftKernel (mem_ball_zero_iff.mp hz)
        (mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha (hK_sub hwK))))
  have hpot_eq : ∀ᶠ z in 𝓝 (0 : E),
      renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z) =
        (∫ w in K, F z w ∂μ) + renormalizedBergmanPotential μ K a := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
    have hz' : ‖z‖ < 1 := lt_trans (mem_ball_zero_iff.mp hz) (by norm_num)
    have hz_ball : z ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hz'
    have hsub := renormalizedBergmanPotential_ballAutomorphism_sub hK_meas hK_sub hK_fin ha hz_ball
    have hcongr : ∀ᵐ w ∂μ, w ∈ K →
        Real.log (‖1 - ⟪Complex.ballAutomorphism a w, z⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2)) = F z w := by
      refine ae_of_all _ fun w hwK ↦ ?_
      have haw' : ‖Complex.ballAutomorphism a w‖ < 1 :=
        mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha (hK_sub hwK))
      have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hd : 0 < ‖1 - ⟪Complex.ballAutomorphism a w, z⟫_ℂ‖ ^ 2 :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 16)
          (norm_sq_one_sub_inner_ge_of_norm_lt_quarter (mem_ball_zero_iff.mp hz) haw')
      rw [Real.log_div hd.ne' hz1.ne']
      dsimp only [F, bergmanShiftKernel]
      ring
    rw [setIntegral_congr_ae₀ hK_meas hcongr] at hsub
    linarith
  have hderiv_add := (hdiff.add_const (renormalizedBergmanPotential μ K a)).congr_of_eventuallyEq
    hpot_eq
  refine hderiv_add.congr_fderiv ?_
  ext v
  have hint_aut := integrableOn_ballAutomorphism hK_meas hK_sub hK_fin ha
  have hF'0_int : Integrable (F' 0) (μ.restrict K) := by
    rw [hF'0_eq]
    refine (integrableOn_const (C := (2 : ℝ))).mono'
      ((hF'0_cont.aestronglyMeasurable isOpen_ball.measurableSet).mono_measure
        (Measure.restrict_mono hK_sub le_rfl)) ?_
    filter_upwards [ae_restrict_mem₀ hK_meas] with w hwK
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_neg]
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    have hre : |⟪Complex.ballAutomorphism a w, u⟫_ℝ| ≤ ‖u‖ := by
      calc |⟪Complex.ballAutomorphism a w, u⟫_ℝ|
          ≤ ‖Complex.ballAutomorphism a w‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right
            (mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha (hK_sub hwK))).le
            (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    rw [habs2]
    linarith
  rw [ContinuousLinearMap.integral_apply hF'0_int]
  let L_v : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have hcongr_v : ∀ᵐ w ∂μ, w ∈ K →
      F' 0 w v = (-2 : ℝ) * L_v (Complex.ballAutomorphism a w) := by
    refine ae_of_all _ fun w _ ↦ ?_
    dsimp only [L_v]
    simp only [F', bergmanShiftKernelFDeriv, bergmanDenomFDeriv,
      add_apply, FunLike.coe_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Pi.smul_apply, innerSL_apply_apply, Complex.reCLM_apply, smul_eq_mul,
      inner_zero_right, inner_zero_left, sub_zero, norm_zero, norm_one, one_pow,
      inv_one, one_mul]
    have hconj : (⟪Complex.ballAutomorphism a w, v⟫_ℂ).re =
        (⟪v, Complex.ballAutomorphism a w⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    linarith
  rw [setIntegral_congr_ae₀ hK_meas hcongr_v, integral_const_mul,
    ContinuousLinearMap.integral_comp_comm L_v hint_aut]
  simp only [L_v, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, Complex.reCLM_apply]
  rw [← inner_conj_symm, Complex.conj_re]

/-- **Theorem 5.1 (renormalized stationarity characterization)** (`\ref{mainth2}`): for a
`μ`-null-measurable subset `K ⊆ ball (0 : E) 1` with `0 < μ K < ⊤` and `a ∈ ball (0 : E) 1`,
`a` is a global minimum of `renormalizedBergmanPotential μ K` on `ball (0 : E) 1` if and only if
`∫ w in K, Complex.ballAutomorphism a w ∂μ = 0`. -/
theorem integral_ballAutomorphism_eq_zero_iff_isMinOn_renormalizedBergmanPotential
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < μ K) (hK_fin : μ K < ⊤)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0 ↔
      IsMinOn (renormalizedBergmanPotential μ K) (ball (0 : E) 1) a := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hdf := hasFDerivAt_renormalizedBergmanPotential_ballAutomorphism_zero
    hK_meas hK_sub hK_fin ha
  refine ⟨fun hint0 ↦ ?_, fun hmin ↦ ?_⟩
  · have hstat :
        fderiv ℝ (fun z ↦ renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z)) 0 =
          0 := by
      rw [hdf.fderiv, hint0, map_zero]
      ext
      simp
    have hconv_shift : IsStrictlyGeodesicallyConvexOn (Set.univ : Set (BergmanUnitBall E))
        (fun z ↦ renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z.val)) := by
      intro u v γ _ _ huv hγ t ht
      refine ⟨mem_univ _, ?_⟩
      let φ : BergmanUnitBall E ≃ᵢ BergmanUnitBall E :=
        bergmanAutIso (LinearIsometryEquiv.refl ℂ E) ha
      have hφ_uv : φ u ≠ φ v := fun h ↦ huv (φ.injective h)
      have hφ_γ : TauCeti.IsGeodesicSegment (φ ∘ γ) (φ u) (φ v) :=
        ⟨by simp [hγ.source], by simp [hγ.target], fun s hs r hr ↦ by
          simp only [Function.comp_apply, φ.dist_eq, hγ.dist_eq s hs r hr]⟩
      have hφ_val : ∀ w : BergmanUnitBall E, (φ w).val = Complex.ballAutomorphism a w.val :=
        fun _ ↦ rfl
      simpa only [Function.comp_apply, hφ_val] using
        (strictlyGeodesicallyConvexOn_renormalizedBergmanPotential
          hK_meas hK_sub hK_pos hK_fin (mem_univ (φ u)) (mem_univ (φ v)) hφ_uv hφ_γ ht).2
    have hmin0 : IsMinOn (fun z ↦ renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z))
        (ball (0 : E) 1) 0 :=
      isMinOn_of_hasFDerivAt_zero_of_isStrictlyGeodesicallyConvexOn_bergmanBall
        hconv_shift hdf.differentiableAt hstat
    intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h := hmin0 (Complex.mapsTo_ballAutomorphism ha hw)
    dsimp only [Set.mem_ofPred_eq] at h ⊢
    rwa [Complex.ballAutomorphism_zero, ballAutomorphism_involutive ha' hw'] at h
  · have hmin0 : IsMinOn (fun z ↦ renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z))
        (ball (0 : E) 1) 0 := by
      intro z hz
      dsimp only [Set.mem_ofPred_eq]
      rw [Complex.ballAutomorphism_zero]
      exact hmin (Complex.mapsTo_ballAutomorphism ha hz)
    have hlocal :
        IsLocalMin (fun z ↦ renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z)) 0 :=
      hmin0.isLocalMin (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hfd0 :
        fderiv ℝ (fun z ↦ renormalizedBergmanPotential μ K (Complex.ballAutomorphism a z)) 0 = 0 :=
      hlocal.fderiv_eq_zero
    rw [hdf.fderiv] at hfd0
    set I := ∫ w in K, Complex.ballAutomorphism a w ∂μ
    have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L I) hfd0
    simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Pi.smul_apply,
      innerSL_apply_apply, Complex.reCLM_apply, smul_eq_mul, zero_apply,
      inner_self_eq_norm_sq_to_K, mul_eq_zero, OfNat.ofNat_ne_zero,
      neg_eq_zero, false_or] at happ
    norm_cast at happ
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp happ)

/-- Under boundary logarithmic moment integrability on `K`, the renormalized Bergman potential
differs from `bergmanPotential μ K` by the constant `-bergmanPotential μ K 0`. -/
theorem renormalizedBergmanPotential_eq_sub {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1) (hK_fin : μ K < ⊤)
    (hK_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) K μ)
    {z : E} (hz : z ∈ ball (0 : E) 1) :
    renormalizedBergmanPotential μ K z = bergmanPotential μ K z - bergmanPotential μ K 0 := by
  have hint_lc := integrableOn_logCoshSq_bergmanDist hK_meas hK_sub hK_fin hK_log hz
  have h0 : bergmanPotential μ K 0 = -∫ w in K, Real.log (1 - ‖w‖ ^ 2) ∂μ := by
    simp [bergmanPotential_def]
  rw [renormalizedBergmanPotential_def, bergmanPotential_eq_integral_logCoshSq hK_meas hK_sub hz,
    h0, sub_neg_eq_add, ← integral_add hint_lc hK_log]
  refine setIntegral_congr_ae₀ hK_meas ?_
  filter_upwards with w hwK
  exact renormalizedBergmanIntegrand_eq_logCoshSq_add
    (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (hK_sub hwK))

/-- **Theorem 5.1 (stationarity characterization)** (`\ref{mainth2}`): for `a ∈ ball (0 : E) 1` and
a `μ`-null-measurable subset `K ⊆ ball (0 : E) 1` with `0 < μ K < ⊤` and boundary logarithmic
moment integrability, `a` is a global minimum of `bergmanPotential μ K` on `ball (0 : E) 1` if and
only if `∫ w in K, Complex.ballAutomorphism a w ∂μ = 0`. -/
theorem integral_ballAutomorphism_eq_zero_iff_isMinOn_bergmanPotential
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < μ K) (hK_fin : μ K < ⊤)
    (hK_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) K μ)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0 ↔
      IsMinOn (bergmanPotential μ K) (ball (0 : E) 1) a := by
  rw [integral_ballAutomorphism_eq_zero_iff_isMinOn_renormalizedBergmanPotential
    hK_meas hK_sub hK_pos hK_fin ha]
  constructor <;> intro h w hw
  · have h' := h hw
    change renormalizedBergmanPotential μ K a ≤ renormalizedBergmanPotential μ K w at h'
    rw [renormalizedBergmanPotential_eq_sub hK_meas hK_sub hK_fin hK_log ha,
      renormalizedBergmanPotential_eq_sub hK_meas hK_sub hK_fin hK_log hw] at h'
    change bergmanPotential μ K a ≤ bergmanPotential μ K w
    linarith
  · have h' := h hw
    change bergmanPotential μ K a ≤ bergmanPotential μ K w at h'
    change renormalizedBergmanPotential μ K a ≤ renormalizedBergmanPotential μ K w
    rw [renormalizedBergmanPotential_eq_sub hK_meas hK_sub hK_fin hK_log ha,
      renormalizedBergmanPotential_eq_sub hK_meas hK_sub hK_fin hK_log hw]
    linarith

/-- **Theorem 5.1** (`\ref{mainth2}`): for a Borel measure `μ` on a finite-dimensional complex
inner product space `E` and a `μ`-null-measurable subset `K ⊆ ball (0 : E) 1` with `0 < μ K < ⊤`,
there exists a unique point `a ∈ ball (0 : E) 1` such that
`∫ w in K, Complex.ballAutomorphism a w ∂μ = 0`, and this point `a` is the unique global minimum of
`renormalizedBergmanPotential μ K` on `ball (0 : E) 1`. -/
theorem existsUnique_integral_ballAutomorphism_eq_zero
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < μ K) (hK_fin : μ K < ⊤) :
    ∃! a ∈ ball (0 : E) 1, ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0 := by
  obtain ⟨a, ⟨ha_mem, ha_min⟩, ha_uniq⟩ :=
    existsUnique_isMinOn_renormalizedBergmanPotential hK_meas hK_sub hK_pos hK_fin
  refine ⟨a, ⟨ha_mem, (integral_ballAutomorphism_eq_zero_iff_isMinOn_renormalizedBergmanPotential
    hK_meas hK_sub hK_pos hK_fin ha_mem).mpr ha_min⟩, ?_⟩
  rintro b ⟨hb_mem, hb_int⟩
  exact ha_uniq b ⟨hb_mem,
    (integral_ballAutomorphism_eq_zero_iff_isMinOn_renormalizedBergmanPotential
      hK_meas hK_sub hK_pos hK_fin hb_mem).mp hb_int⟩

/-! ### Definitions 5.2 and 5.3: Bergman Measure Barycenter and Holomorphic Barycenter -/

/-- **Definition 5.2**: the Bergman barycenter `a(K)` of a subset `K ⊆ ball (0 : E) 1` with respect
to a measure `μ`, defined as the unique point `a ∈ ball (0 : E) 1` satisfying
`∫ w in K, Complex.ballAutomorphism a w ∂μ = 0`
(and `0` outside the existence/uniqueness regime). -/
noncomputable def bergmanMeasureBarycenter (μ : Measure E) (K : Set E) : E :=
  @dite _ (∃! a ∈ ball (0 : E) 1, ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0)
    (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

omit [OpensMeasurableSpace E] in
lemma bergmanMeasureBarycenter_def (μ : Measure E) (K : Set E) :
    bergmanMeasureBarycenter μ K =
      @dite _ (∃! a ∈ ball (0 : E) 1, ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0)
        (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

omit [OpensMeasurableSpace E] in
lemma bergmanMeasureBarycenter_mem_ball {μ : Measure E} {K : Set E}
    (h : ∃! a ∈ ball (0 : E) 1, ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0) :
    bergmanMeasureBarycenter μ K ∈ ball (0 : E) 1 := by
  by_cases h' : ∃! a ∈ ball (0 : E) 1, ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0
  · simp only [bergmanMeasureBarycenter, h', dite_eq_left]
    exact h'.choose_spec.1.1
  · exact False.elim (h' h)

theorem integral_ballAutomorphism_bergmanMeasureBarycenter
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < μ K) (hK_fin : μ K < ⊤) :
    ∫ w in K, Complex.ballAutomorphism (bergmanMeasureBarycenter μ K) w ∂μ = 0 := by
  have h := existsUnique_integral_ballAutomorphism_eq_zero hK_meas hK_sub hK_pos hK_fin
  by_cases h' : ∃! a ∈ ball (0 : E) 1, ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0
  · simp only [bergmanMeasureBarycenter, h', dite_eq_left]
    exact h'.choose_spec.1.2
  · exact False.elim (h' h)

theorem isMinOn_renormalizedBergmanPotential_bergmanMeasureBarycenter
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < μ K) (hK_fin : μ K < ⊤) :
    IsMinOn (renormalizedBergmanPotential μ K) (ball (0 : E) 1)
      (bergmanMeasureBarycenter μ K) := by
  have h := existsUnique_integral_ballAutomorphism_eq_zero hK_meas hK_sub hK_pos hK_fin
  exact (integral_ballAutomorphism_eq_zero_iff_isMinOn_renormalizedBergmanPotential
    hK_meas hK_sub hK_pos hK_fin (bergmanMeasureBarycenter_mem_ball h)).mp
    (integral_ballAutomorphism_bergmanMeasureBarycenter hK_meas hK_sub hK_pos hK_fin)

theorem isMinOn_bergmanPotential_bergmanMeasureBarycenter
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < μ K) (hK_fin : μ K < ⊤)
    (hK_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) K μ) :
    IsMinOn (bergmanPotential μ K) (ball (0 : E) 1) (bergmanMeasureBarycenter μ K) := by
  have h := existsUnique_integral_ballAutomorphism_eq_zero hK_meas hK_sub hK_pos hK_fin
  exact (integral_ballAutomorphism_eq_zero_iff_isMinOn_bergmanPotential
    hK_meas hK_sub hK_pos hK_fin hK_log (bergmanMeasureBarycenter_mem_ball h)).mp
    (integral_ballAutomorphism_bergmanMeasureBarycenter hK_meas hK_sub hK_pos hK_fin)

theorem eq_bergmanMeasureBarycenter_of_integral_eq_zero
    [FiniteDimensional ℝ E] {μ : Measure E} {K : Set E}
    (hK_meas : NullMeasurableSet K μ) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < μ K) (hK_fin : μ K < ⊤)
    {a : E} (ha : a ∈ ball (0 : E) 1)
    (hint : ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0) :
    a = bergmanMeasureBarycenter μ K := by
  have h := existsUnique_integral_ballAutomorphism_eq_zero hK_meas hK_sub hK_pos hK_fin
  by_cases h' : ∃! a ∈ ball (0 : E) 1, ∫ w in K, Complex.ballAutomorphism a w ∂μ = 0
  · simp only [bergmanMeasureBarycenter, h', dite_eq_left]
    exact h'.choose_spec.2 a ⟨ha, hint⟩
  · exact False.elim (h' h)

end BergmanBarycenterThm

section HolomorphicBarycenterDef

/-- **Definition 5.3**: the holomorphic barycenter `c(K)` of a subset `K ⊆ ball (0 : E) 1`,
defined as the barycenter of `K` with respect to the Bergman hyperbolic volume measure
`bergmanMeasure E` (`\ref{hyp_meas}`). -/
noncomputable def holomorphicBarycenter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasureSpace E] (K : Set E) : E :=
  bergmanMeasureBarycenter (bergmanMeasure E) K

lemma holomorphicBarycenter_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasureSpace E] (K : Set E) :
    holomorphicBarycenter E K = bergmanMeasureBarycenter (bergmanMeasure E) K := rfl

theorem holomorphicBarycenter_mem_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : NullMeasurableSet K (bergmanMeasure E)) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < bergmanMeasure E K) (hK_fin : bergmanMeasure E K < ⊤) :
    holomorphicBarycenter E K ∈ ball (0 : E) 1 := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  exact bergmanMeasureBarycenter_mem_ball
    (existsUnique_integral_ballAutomorphism_eq_zero hK_meas hK_sub hK_pos hK_fin)

theorem integral_ballAutomorphism_holomorphicBarycenter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E] {K : Set E}
    (hK_meas : NullMeasurableSet K (bergmanMeasure E)) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < bergmanMeasure E K) (hK_fin : bergmanMeasure E K < ⊤) :
    ∫ w in K, Complex.ballAutomorphism (holomorphicBarycenter E K) w ∂bergmanMeasure E = 0 := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  exact integral_ballAutomorphism_bergmanMeasureBarycenter hK_meas hK_sub hK_pos hK_fin

theorem eq_holomorphicBarycenter_of_integral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E] {K : Set E}
    (hK_meas : NullMeasurableSet K (bergmanMeasure E)) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < bergmanMeasure E K) (hK_fin : bergmanMeasure E K < ⊤)
    {c : E} (hc : c ∈ ball (0 : E) 1)
    (hint : ∫ w in K, Complex.ballAutomorphism c w ∂bergmanMeasure E = 0) :
    c = holomorphicBarycenter E K := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  exact eq_bergmanMeasureBarycenter_of_integral_eq_zero hK_meas hK_sub hK_pos hK_fin hc hint

end HolomorphicBarycenterDef

section BergmanFiniteAndInvariance

/-! ### Corollary 5.4 (`\ref{t2}`), Definition 5.5, and Theorem 5.6 -/

/-- The finite Bergman potential `L_N(z)` for a tuple `w : ι → E` of points in `ball (0 : E) 1`. -/
noncomputable def finiteBergmanPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (w : ι → E) (z : E) : ℝ :=
  -∑ i : ι, Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w i‖ ^ 2) / ‖1 - ⟪z, w i⟫_ℂ‖ ^ 2)

lemma finiteBergmanPotential_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (w : ι → E) (z : E) :
    finiteBergmanPotential w z =
      -∑ i : ι, Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w i‖ ^ 2) / ‖1 - ⟪z, w i⟫_ℂ‖ ^ 2) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

private noncomputable def complexTupleDiracMeasure {ι : Type*} [Fintype ι]
    (w : ι → E) : Measure E :=
  ∑ i : ι, Measure.dirac (w i)

private lemma restrict_dirac_of_mem_complex {α : Type*} [MeasurableSpace α]
    {s : Set α} (hs : MeasurableSet s) {a : α} (ha : a ∈ s) :
    (Measure.dirac a).restrict s = Measure.dirac a := by
  ext t ht
  by_cases hta : a ∈ t
  · simp [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs),
      Measure.dirac_apply' _ ht, ha, hta]
  · simp [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs),
      Measure.dirac_apply' _ ht, hta]

private lemma bergmanPotential_complexTupleDiracMeasure {ι : Type*} [Fintype ι] {w : ι → E}
    (hw : ∀ i, w i ∈ ball (0 : E) 1) (z : E) :
    bergmanPotential (complexTupleDiracMeasure w) (ball (0 : E) 1) z =
      finiteBergmanPotential w z := by
  classical
  rw [bergmanPotential_def, finiteBergmanPotential_def, complexTupleDiracMeasure]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
      integral_add_measure, ih, restrict_dirac_of_mem_complex measurableSet_ball (hw a),
      integral_dirac]
    · rw [restrict_dirac_of_mem_complex measurableSet_ball (hw a)]
      exact integrable_dirac (by simp)
    · have hint_s : Integrable
          (fun w_1 ↦ Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w_1‖ ^ 2) / ‖1 - ⟪z, w_1⟫_ℂ‖ ^ 2))
          ((∑ x ∈ s, Measure.dirac (w x)).restrict (ball (0 : E) 1)) := by
        clear a ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.sum_insert hb, Measure.restrict_add]
          refine Integrable.add_measure ?_ iht
          rw [restrict_dirac_of_mem_complex measurableSet_ball (hw b)]
          exact integrable_dirac (by simp)
      exact hint_s

private lemma integral_complexTupleDiracMeasure [CompleteSpace E] {ι : Type*} [Fintype ι]
    {w : ι → E} (hw : ∀ i, w i ∈ ball (0 : E) 1) (f : E → E) :
    ∫ z in ball (0 : E) 1, f z ∂complexTupleDiracMeasure w = ∑ i : ι, f (w i) := by
  classical
  rw [complexTupleDiracMeasure]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
      integral_add_measure, ih, restrict_dirac_of_mem_complex measurableSet_ball (hw a),
      integral_dirac]
    · rw [restrict_dirac_of_mem_complex measurableSet_ball (hw a)]
      exact integrable_dirac (by simp)
    · have hint_s : Integrable (fun z ↦ f z)
          ((∑ x ∈ s, Measure.dirac (w x)).restrict (ball (0 : E) 1)) := by
        clear a ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.sum_insert hb, Measure.restrict_add]
          refine Integrable.add_measure ?_ iht
          rw [restrict_dirac_of_mem_complex measurableSet_ball (hw b)]
          exact integrable_dirac (by simp)
      exact hint_s

omit [InnerProductSpace ℂ E] [OpensMeasurableSpace E] in
private lemma complexTupleDiracMeasure_ball_eq_card {ι : Type*} [Fintype ι] {z : ι → E}
    (hz : ∀ i, z i ∈ ball (0 : E) 1) :
    complexTupleDiracMeasure z (ball (0 : E) 1) = Fintype.card ι := by
  classical
  simp [complexTupleDiracMeasure, Measure.dirac_apply_of_mem (hz _)]

omit [InnerProductSpace ℂ E] in
private lemma integrableOn_complexTupleDiracMeasure {ι : Type*} [Fintype ι]
    (z : ι → E) (hz : ∀ i, z i ∈ ball (0 : E) 1) (f : E → ℝ) :
    IntegrableOn f (ball (0 : E) 1) (complexTupleDiracMeasure z) := by
  classical
  rw [IntegrableOn, complexTupleDiracMeasure]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.restrict_add]
    refine Integrable.add_measure ?_ ih
    rw [restrict_dirac_of_mem_complex measurableSet_ball (hz a)]
    exact integrable_dirac (by simp)

/-- **Corollary 5.4 (existence and uniqueness of centering automorphism)** (`\ref{t2}`): for any
nonempty finite tuple `z : ι → E` of points in `ball (0 : E) 1`, there exists a unique point
`c ∈ ball (0 : E) 1` such that `∑ i : ι, Complex.ballAutomorphism c (z i) = 0`. -/
theorem existsUnique_sum_ballAutomorphism_eq_zero
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {z : ι → E} (hz : ∀ i, z i ∈ ball (0 : E) 1) :
    ∃! c ∈ ball (0 : E) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0 := by
  have hpos : 0 < complexTupleDiracMeasure z (ball (0 : E) 1) := by
    rw [complexTupleDiracMeasure_ball_eq_card hz]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hfin : complexTupleDiracMeasure z (ball (0 : E) 1) < ⊤ := by
    rw [complexTupleDiracMeasure_ball_eq_card hz]
    exact ENNReal.natCast_lt_top _
  obtain ⟨c, ⟨hc_mem, hc_int⟩, hc_uniq⟩ :=
    existsUnique_integral_ballAutomorphism_eq_zero
      measurableSet_ball.nullMeasurableSet Subset.rfl hpos hfin
  rw [integral_complexTupleDiracMeasure hz] at hc_int
  refine ⟨c, ⟨hc_mem, hc_int⟩, ?_⟩
  rintro b ⟨hb_mem, hb_sum⟩
  exact hc_uniq b ⟨hb_mem, by rw [integral_complexTupleDiracMeasure hz]; exact hb_sum⟩

/-- **Corollary 5.4** (`\ref{t2}`):
1. There exists a holomorphic automorphism `p = bergmanAut U c` (`c ∈ ball (0 : E) 1`) centering
   `z : ι → E` (`∑ i, p (z i) = 0`), unique up to post-composition by a unitary linear isometry
   `U' : E ≃ₗᵢ[ℂ] E`.
2. For any such decomposition `p = bergmanAut U c`, the center `c` is the unique global minimum of
   `finiteBergmanPotential z` on `ball (0 : E) 1`. -/
theorem corollary_t2_bergmanAut_centered
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {z : ι → E} (hz : ∀ i, z i ∈ ball (0 : E) 1) :
    (∃ (U : E ≃ₗᵢ[ℂ] E) (c : E),
      c ∈ ball (0 : E) 1 ∧ ∑ i : ι, bergmanAut U c (z i) = 0) ∧
    (∀ (U₁ U₂ : E ≃ₗᵢ[ℂ] E) {c₁ c₂ : E},
      c₁ ∈ ball (0 : E) 1 → c₂ ∈ ball (0 : E) 1 →
      ∑ i : ι, bergmanAut U₁ c₁ (z i) = 0 →
      ∑ i : ι, bergmanAut U₂ c₂ (z i) = 0 →
      c₁ = c₂ ∧ ∃ U' : E ≃ₗᵢ[ℂ] E, ∀ w, bergmanAut U₂ c₂ w = U' (bergmanAut U₁ c₁ w)) ∧
    (∀ (U : E ≃ₗᵢ[ℂ] E) {c : E},
      c ∈ ball (0 : E) 1 → ∑ i : ι, bergmanAut U c (z i) = 0 →
      IsMinOn (finiteBergmanPotential z) (ball (0 : E) 1) c ∧
      ∀ b ∈ ball (0 : E) 1, IsMinOn (finiteBergmanPotential z) (ball (0 : E) 1) b → b = c) := by
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_sum⟩, hc₀_uniq⟩ := existsUnique_sum_ballAutomorphism_eq_zero hz
  have hpos : 0 < complexTupleDiracMeasure z (ball (0 : E) 1) := by
    rw [complexTupleDiracMeasure_ball_eq_card hz]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hfin : complexTupleDiracMeasure z (ball (0 : E) 1) < ⊤ := by
    rw [complexTupleDiracMeasure_ball_eq_card hz]
    exact ENNReal.natCast_lt_top _
  have hlog : IntegrableOn (fun w : E ↦ Real.log (1 - ‖w‖ ^ 2))
      (ball (0 : E) 1) (complexTupleDiracMeasure z) :=
    integrableOn_complexTupleDiracMeasure z hz _
  refine ⟨⟨LinearIsometryEquiv.refl ℂ E, c₀, hc₀_mem, by simpa [bergmanAut_def] using hc₀_sum⟩,
    ?_, ?_⟩
  · intro U₁ U₂ c₁ c₂ hc₁ hc₂ hsum₁ hsum₂
    have hs₁ : ∑ i : ι, Complex.ballAutomorphism c₁ (z i) = 0 := by
      apply U₁.injective
      rw [map_sum, map_zero]
      simpa [bergmanAut_def] using hsum₁
    have hs₂ : ∑ i : ι, Complex.ballAutomorphism c₂ (z i) = 0 := by
      apply U₂.injective
      rw [map_sum, map_zero]
      simpa [bergmanAut_def] using hsum₂
    have hc12 : c₁ = c₂ := (hc₀_uniq c₁ ⟨hc₁, hs₁⟩).trans (hc₀_uniq c₂ ⟨hc₂, hs₂⟩).symm
    subst hc12
    refine ⟨rfl, U₁.symm.trans U₂, fun w ↦ ?_⟩
    simp [bergmanAut_def]
  · intro U c hc hsum
    have hs : ∑ i : ι, Complex.ballAutomorphism c (z i) = 0 := by
      apply U.injective
      rw [map_sum, map_zero]
      simpa [bergmanAut_def] using hsum
    have hmin_pot : IsMinOn (bergmanPotential (complexTupleDiracMeasure z) (ball (0 : E) 1))
        (ball (0 : E) 1) c :=
      (integral_ballAutomorphism_eq_zero_iff_isMinOn_bergmanPotential
        measurableSet_ball.nullMeasurableSet Subset.rfl hpos hfin hlog hc).mp
        (by rw [integral_complexTupleDiracMeasure hz]; exact hs)
    have hmin_fin : IsMinOn (finiteBergmanPotential z) (ball (0 : E) 1) c := by
      intro w hw
      have h := hmin_pot hw
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      rwa [bergmanPotential_complexTupleDiracMeasure hz,
        bergmanPotential_complexTupleDiracMeasure hz] at h
    refine ⟨hmin_fin, fun b hb hb_min ↦ ?_⟩
    have hb_pot : IsMinOn (bergmanPotential (complexTupleDiracMeasure z) (ball (0 : E) 1))
        (ball (0 : E) 1) b := by
      intro w hw
      have h := hb_min hw
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      rw [bergmanPotential_complexTupleDiracMeasure hz,
        bergmanPotential_complexTupleDiracMeasure hz]
      exact h
    have hb_sum : ∑ i : ι, Complex.ballAutomorphism b (z i) = 0 := by
      rw [← integral_complexTupleDiracMeasure hz]
      exact (integral_ballAutomorphism_eq_zero_iff_isMinOn_bergmanPotential
        measurableSet_ball.nullMeasurableSet Subset.rfl hpos hfin hlog hb).mpr hb_pot
    exact (hc₀_uniq b ⟨hb, hb_sum⟩).trans (hc₀_uniq c ⟨hc, hs⟩).symm

/-- **Definition 5.5**: the holomorphic barycenter of a finite tuple `z : ι → E` of points in
`ball (0 : E) 1`, defined as the unique point `c ∈ ball (0 : E) 1` satisfying
`∑ i : ι, Complex.ballAutomorphism c (z i) = 0`
(and `0` outside the existence/uniqueness regime). -/
noncomputable def finiteHolomorphicBarycenter {ι : Type*} [Fintype ι] (z : ι → E) : E :=
  @dite _ (∃! c ∈ ball (0 : E) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0)
    (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma finiteHolomorphicBarycenter_def {ι : Type*} [Fintype ι] (z : ι → E) :
    finiteHolomorphicBarycenter z =
      @dite _ (∃! c ∈ ball (0 : E) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0)
        (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma finiteHolomorphicBarycenter_mem_ball {ι : Type*} [Fintype ι] {z : ι → E}
    (h : ∃! c ∈ ball (0 : E) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0) :
    finiteHolomorphicBarycenter z ∈ ball (0 : E) 1 := by
  by_cases h' : ∃! c ∈ ball (0 : E) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0
  · simp only [finiteHolomorphicBarycenter, h', dite_eq_left]
    exact h'.choose_spec.1.1
  · exact False.elim (h' h)

theorem sum_ballAutomorphism_finiteHolomorphicBarycenter
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {z : ι → E} (hz : ∀ i, z i ∈ ball (0 : E) 1) :
    ∑ i : ι, Complex.ballAutomorphism (finiteHolomorphicBarycenter z) (z i) = 0 := by
  have h := existsUnique_sum_ballAutomorphism_eq_zero hz
  by_cases h' : ∃! c ∈ ball (0 : E) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0
  · simp only [finiteHolomorphicBarycenter, h', dite_eq_left]
    exact h'.choose_spec.1.2
  · exact False.elim (h' h)

theorem isMinOn_finiteBergmanPotential_finiteHolomorphicBarycenter
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {z : ι → E} (hz : ∀ i, z i ∈ ball (0 : E) 1) :
    IsMinOn (finiteBergmanPotential z) (ball (0 : E) 1) (finiteHolomorphicBarycenter z) := by
  have h := existsUnique_sum_ballAutomorphism_eq_zero hz
  exact ((corollary_t2_bergmanAut_centered hz).2.2 (LinearIsometryEquiv.refl ℂ E)
    (finiteHolomorphicBarycenter_mem_ball h)
    (by simpa [bergmanAut_def] using sum_ballAutomorphism_finiteHolomorphicBarycenter hz)).1

theorem eq_finiteHolomorphicBarycenter_of_sum_eq_zero
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {z : ι → E} (hz : ∀ i, z i ∈ ball (0 : E) 1)
    {c : E} (hc : c ∈ ball (0 : E) 1)
    (hsum : ∑ i : ι, Complex.ballAutomorphism c (z i) = 0) :
    c = finiteHolomorphicBarycenter z := by
  have h := existsUnique_sum_ballAutomorphism_eq_zero hz
  by_cases h' : ∃! c ∈ ball (0 : E) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0
  · simp only [finiteHolomorphicBarycenter, h', dite_eq_left]
    exact h'.choose_spec.2 c ⟨hc, hsum⟩
  · exact False.elim (h' h)

omit [InnerProductSpace ℂ E] [OpensMeasurableSpace E] in
private lemma integrableOn_finset_count {α E' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E'] (S : Finset α) (f : α → E') :
    IntegrableOn f (S : Set α) Measure.count := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, insert_eq]
    exact IntegrableOn.union
      (integrableOn_singleton eNorm_ne_top
        (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)) ih

omit [InnerProductSpace ℂ E] [OpensMeasurableSpace E] in
private lemma setIntegral_finset_count {α E' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    (S : Finset α) (f : α → E') :
    ∫ w in (S : Set α), f w ∂Measure.count = ∑ w ∈ S, f w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsing : IntegrableOn f ({a} : Set α) Measure.count :=
      integrableOn_singleton eNorm_ne_top
        (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)
    have hrest : IntegrableOn f (s : Set α) Measure.count := integrableOn_finset_count s f
    rw [Finset.coe_insert, insert_eq,
      setIntegral_union (disjoint_singleton_left.mpr ha) s.measurableSet hsing hrest,
      integral_singleton, Finset.sum_insert ha, ih]
    simp [Measure.real]

/-- Agreement of the counting-measure Bergman barycenter on a nonempty finite subset
`S ⊆ ball (0 : E) 1` with `finiteHolomorphicBarycenter` of its subtype enumeration. -/
theorem bergmanMeasureBarycenter_count_eq_finiteHolomorphicBarycenter
    [FiniteDimensional ℝ E] [MeasurableSingletonClass E]
    {S : Finset E} (hS_ne : S.Nonempty) (hS_sub : (S : Set E) ⊆ ball (0 : E) 1) :
    bergmanMeasureBarycenter (Measure.count : Measure E) (S : Set E) =
      finiteHolomorphicBarycenter (fun i : S ↦ (i : E)) := by
  have : Nonempty S := hS_ne.to_subtype
  have hS_meas : MeasurableSet (S : Set E) := S.measurableSet
  have hS_pos : 0 < (Measure.count : Measure E) (S : Set E) := by
    rw [Measure.count_apply hS_meas, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_pos.mpr hS_ne.card_pos
  have hS_fin : (Measure.count : Measure E) (S : Set E) < ⊤ := by
    rw [Measure.count_apply hS_meas, Set.encard_coe_eq_coe_finsetCard]
    exact ENNReal.natCast_lt_top _
  have hz : ∀ i : S, (i : E) ∈ ball (0 : E) 1 := fun i ↦ hS_sub i.2
  have hsum : ∑ i : S, Complex.ballAutomorphism
      (bergmanMeasureBarycenter (Measure.count : Measure E) (S : Set E)) (i : E) = 0 := by
    have hint := integral_ballAutomorphism_bergmanMeasureBarycenter
      hS_meas.nullMeasurableSet hS_sub hS_pos hS_fin
    rw [setIntegral_finset_count, ← Finset.sum_coe_sort S] at hint
    exact hint
  exact eq_finiteHolomorphicBarycenter_of_sum_eq_zero hz
    (bergmanMeasureBarycenter_mem_ball
      (existsUnique_integral_ballAutomorphism_eq_zero
        hS_meas.nullMeasurableSet hS_sub hS_pos hS_fin))
    hsum

/-- **Theorem 5.6 (holomorphic invariance for finite sets)**: for any holomorphic automorphism
`q = bergmanAut U a` (`a ∈ ball (0 : E) 1`) and finite tuple `z : ι → E` in `ball (0 : E) 1`,
`finiteHolomorphicBarycenter (fun i ↦ q (z i)) = q (finiteHolomorphicBarycenter z)`. -/
theorem finiteHolomorphicBarycenter_comp_bergmanAut
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {z : ι → E} (hz : ∀ i, z i ∈ ball (0 : E) 1) :
    finiteHolomorphicBarycenter (fun i ↦ bergmanAut U a (z i)) =
      bergmanAut U a (finiteHolomorphicBarycenter z) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set q := bergmanAut U a
  have hq_maps : MapsTo q (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_bergmanAut_ball U ha
  set c := finiteHolomorphicBarycenter z
  have hc_mem : c ∈ ball (0 : E) 1 :=
    finiteHolomorphicBarycenter_mem_ball (existsUnique_sum_ballAutomorphism_eq_zero hz)
  obtain ⟨U', hU'⟩ := bergmanAut_conj_ballAutomorphism U ha' (mem_ball_zero_iff.mp hc_mem)
  have hsum_c : ∑ i : ι, Complex.ballAutomorphism c (z i) = 0 :=
    sum_ballAutomorphism_finiteHolomorphicBarycenter hz
  have hsum_qc : ∑ i : ι, Complex.ballAutomorphism (q c) (q (z i)) = 0 := by
    have hsum_eq : ∑ i : ι, Complex.ballAutomorphism (q c) (q (z i)) =
        ∑ i : ι, U' (Complex.ballAutomorphism c (z i)) :=
      Finset.sum_congr rfl fun i _ ↦ hU' (z i) (hz i)
    rw [hsum_eq, ← map_sum, hsum_c, map_zero]
  exact (eq_finiteHolomorphicBarycenter_of_sum_eq_zero
    (fun i ↦ hq_maps (hz i)) (hq_maps hc_mem) hsum_qc).symm

end BergmanFiniteAndInvariance

section HolomorphicInvarianceSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Theorem 5.6 (holomorphic invariance for sets)**: for any holomorphic automorphism
`q = bergmanAut U a` (`a ∈ ball (0 : E) 1`) and `bergmanMeasure`-null-measurable
`K ⊆ ball (0 : E) 1` with `0 < bergmanMeasure E K < ⊤`, the holomorphic barycenter satisfies
`holomorphicBarycenter E (q '' K) = q (holomorphicBarycenter E K)`. -/
theorem holomorphicBarycenter_image_bergmanAut
    [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {K : Set E} (hK_meas : NullMeasurableSet K (bergmanMeasure E)) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < bergmanMeasure E K) (hK_fin : bergmanMeasure E K < ⊤) :
    holomorphicBarycenter E (bergmanAut U a '' K) =
      bergmanAut U a (holomorphicBarycenter E K) := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set q := bergmanAut U a
  have hq_maps : MapsTo q (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_bergmanAut_ball U ha
  have himg_meas : NullMeasurableSet (q '' K) (bergmanMeasure E) :=
    nullMeasurableSet_image_bergmanAut U ha hK_meas hK_sub
  have himg_sub : q '' K ⊆ ball (0 : E) 1 := (image_mono hK_sub).trans hq_maps.image_subset
  have himg_pos : 0 < bergmanMeasure E (q '' K) := by
    rwa [bergmanMeasure_image_bergmanAut_nullMeasurable U ha hK_meas hK_sub]
  have himg_fin : bergmanMeasure E (q '' K) < ⊤ := by
    rwa [bergmanMeasure_image_bergmanAut_nullMeasurable U ha hK_meas hK_sub]
  set c := holomorphicBarycenter E K
  have hc_mem : c ∈ ball (0 : E) 1 :=
    holomorphicBarycenter_mem_ball hK_meas hK_sub hK_pos hK_fin
  have hqc_mem : q c ∈ ball (0 : E) 1 := hq_maps hc_mem
  obtain ⟨U', hU'⟩ := bergmanAut_conj_ballAutomorphism U ha' (mem_ball_zero_iff.mp hc_mem)
  have hint_c : ∫ z in K, Complex.ballAutomorphism c z ∂bergmanMeasure E = 0 :=
    integral_ballAutomorphism_holomorphicBarycenter hK_meas hK_sub hK_pos hK_fin
  have hint_qc : ∫ w in q '' K, Complex.ballAutomorphism (q c) w ∂bergmanMeasure E = 0 := by
    rw [integral_image_bergmanAut_bergmanMeasure_nullMeasurable U ha hK_meas hK_sub]
    have hcongr : ∀ᵐ z ∂bergmanMeasure E, z ∈ K →
        Complex.ballAutomorphism (q c) (q z) =
          U'.toContinuousLinearEquiv.toContinuousLinearMap
            (Complex.ballAutomorphism c z) :=
      ae_of_all _ fun z hzK ↦ hU' z (hK_sub hzK)
    rw [setIntegral_congr_ae₀ hK_meas hcongr]
    have hint_U' :
        ∫ x in K, U'.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
            (Complex.ballAutomorphism c x) ∂bergmanMeasure E =
          U'.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
            (∫ x in K, Complex.ballAutomorphism c x ∂bergmanMeasure E) :=
      ContinuousLinearMap.integral_comp_comm _
        (integrableOn_ballAutomorphism hK_meas hK_sub hK_fin hc_mem)
    change ∫ x in K, U'.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
        (Complex.ballAutomorphism c x) ∂bergmanMeasure E = 0
    rw [hint_U', hint_c, map_zero]
  exact (eq_holomorphicBarycenter_of_integral_eq_zero
    himg_meas himg_sub himg_pos himg_fin hqc_mem hint_qc).symm

end HolomorphicInvarianceSets

end Papers.arxiv_2410_02257
