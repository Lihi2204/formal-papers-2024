module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_04236.ModelSelectionOracle

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Source Discrepancy Counterexamples and Intended-Domain Witness

Counterexamples documenting five compiled-source statement discrepancies in Li, Lan, Syrgkanis,
Wang, and Uehara (`arXiv:2403.04236v1`, compiled entrypoint `colt2024-sample.tex`, inputting
`Sections/*.tex`), together with intended-domain non-vacuity witnesses on non-degenerate models.

## Main declarations and source correspondence

- `counterexample_weighted_hellinger_const` (Lemma 30,
  `Sections/appdx.tex:622-627`): refutes the `1 / (1 - u) ^ 2` mixture Hellinger prefactor on `ℝ`.
- `counterexample_constrained_tikhonov_bias_gt_one` (Lemma 8, `Sections/method.tex:132-136`;
  Appendix C, `Sections/appdx.tex:77-81`): refutes the `O(α ^ min β 2)` constrained Tikhonov bias
  bound for `β > 1` without unconstrained realizability on `Fin 2`.
- `counterexample_misspecified_mle_without_lower_bound` (Theorem 24,
  `Sections/appdx.tex:470-475`; Theorem 12 & Theorem 13, `Sections/method.tex:207-213, 299`):
  shows misspecified conditional MLE fails to concentrate without a lower density bound on `g†`.
- `counterexample_chi2mle_l1_misspec` (Appendix G.2, `Sections/appdx.tex:581-608`): shows
  misspecified `χ²`-MLE cannot be bounded by squared `L₁` approximation error.
- `counterexample_logM_div_n_not_critical_radius` (Theorem 13,
  `Sections/method.tex:299-300`): shows `log 2 / n` fails `IsCriticalRadius` for a 2-element class.
- `intendedDomain_npiv_witness` (`Sections/{pre,method,appdx}.tex`): jointly instantiates all
  standing and local hypotheses on a non-degenerate `Fin 2` NPIV model.
- `intendedDomain_partialSupport_mle_witness` (`Sections/method.tex`, Eq. 4): exhibits a 3-element
  `Fin 2` density class with two partial-support densities and one positive density, verifying
  `⊤` extended-real `empNegLogLik` and automatic positivity of every conditional MLE.
- `intendedDomain_validation_delta_witness` (`Sections/method.tex`, Thm. 13): unconditionally
  exhibits validation radii `δ_best, δ_conv` satisfying the automatic critical-radius lower bounds,
  logarithmic condition, `O(√((M + log n) / n))` upper bounds, and `IsCriticalRadius` on
  `bestERMClass` and `convexERMClass` for every `n ≥ 1`, `M ≥ 1`, and `C_H > 0`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_04236

/-! ### 1. Weighted Mixture Hellinger Constant -/

section WeightedHellingerCounterexample

/-- Counterexample showing that the mixture Hellinger upper bound cannot hold with prefactor
`1 / (1 - u) ^ 2`: there exist measurable Lebesgue probability densities `p, q` on `ℝ` and
weight `u ∈ (0, 1)` (specifically `u = 1 / 2`) for which
`(1 / (1 - u) ^ 2) * sqHellingerIntegral volume p (u * p + (1 - u) * q) <
sqHellingerIntegral volume p q`. -/
theorem counterexample_weighted_hellinger_const :
    ∃ (p q : ℝ → ℝ) (u : ℝ),
      u ∈ Set.Ioo (0 : ℝ) 1 ∧
      Measurable p ∧ Measurable q ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      (∫ x, p x ∂volume = 1) ∧ (∫ x, q x ∂volume = 1) ∧
      (1 / (1 - u) ^ 2) *
        InformationTheory.sqHellingerIntegral volume p (fun x ↦ u * p x + (1 - u) * q x) <
        InformationTheory.sqHellingerIntegral volume p q := by
  obtain ⟨p, q, hp, hq, hp0, hq0, hp1, hq1, _, hlt⟩ :=
    InformationTheory.exists_sqHellingerIntegral_gt_one_div_sq_mixture
  refine ⟨p, q, 1 / 2, ⟨by norm_num, by norm_num⟩, hp, hq, hp0, hq0, hp1, hq1, ?_⟩
  rw [show (fun x ↦ (1 / 2 : ℝ) * p x + (1 - 1 / 2) * q x) =
      fun x ↦ (1 / 2) * p x + (1 / 2) * q x by ext x; ring]
  exact hlt

end WeightedHellingerCounterexample

/-! ### 2. Non-Degenerate `Fin 2` NPIV Model and Constrained Tikhonov Bias -/

section FinTwoNPIVModel

private def uniformFin2 : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
private def constOneDensity : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
private def liftY1Fin2 : Fin 2 × Fin 2 → Fin 2 × ℝ × Fin 2 := fun p ↦ (p.1, (1 : ℝ), p.2)
private def constOnePXYZ : Measure (Fin 2 × ℝ × Fin 2) :=
  (jointXZMeasure uniformFin2 uniformFin2 constOneDensity).map liftY1Fin2
private def e0Fin2 : Fin 2 → ℝ := fun _ ↦ 1
private def e1Fin2 : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else -1

private lemma measurable_liftY1Fin2 : Measurable liftY1Fin2 :=
  measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
private lemma measurable_e0Fin2 : Measurable e0Fin2 := measurable_const
private lemma measurable_e1Fin2 : Measurable e1Fin2 := by unfold e1Fin2; measurability

private lemma isProbabilityMeasure_half_count {α : Type*} [MeasurableSpace α]
    [Fintype α] (hcard : Fintype.card α = 2) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure α)) :=
  ⟨by rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, hcard, smul_eq_mul]
      norm_num; exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)⟩

private lemma isProbabilityMeasure_uniformFin2 : IsProbabilityMeasure uniformFin2 :=
  isProbabilityMeasure_half_count (Fintype.card_fin 2)

private lemma integral_uniformFin2 (f : Fin 2 → ℝ) :
    ∫ x, f x ∂uniformFin2 = (1 / 2 : ℝ) * (f 0 + f 1) := by
  have := isProbabilityMeasure_uniformFin2
  have hsing (i : Fin 2) : uniformFin2.real {i} = 1 / 2 := by
    rw [Measure.real, uniformFin2, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp only [hsing, smul_eq_mul]; ring

private lemma isCondDensity_constOne : IsCondDensity uniformFin2 constOneDensity :=
  ⟨measurable_const, fun _ _ ↦ zero_le_one, fun _ ↦ by
    rw [integral_uniformFin2]; norm_num [constOneDensity]⟩
private lemma jointXZMeasure_constOne :
    jointXZMeasure uniformFin2 uniformFin2 constOneDensity = uniformFin2.prod uniformFin2 := by
  rw [jointXZMeasure_def, show (fun p : Fin 2 × Fin 2 ↦ ENNReal.ofReal (constOneDensity p.1 p.2)) =
    1 by ext p; simp [constOneDensity], withDensity_one]
private lemma marginalXMeasure_constOne :
    marginalXMeasure uniformFin2 uniformFin2 constOneDensity = uniformFin2 := by
  have := isProbabilityMeasure_uniformFin2
  rw [marginalXMeasure_def, jointXZMeasure_constOne, Measure.map_fst_prod, measure_univ, one_smul]
private lemma isProbabilityMeasure_constOnePXYZ : IsProbabilityMeasure constOnePXYZ := by
  have := isProbabilityMeasure_uniformFin2
  have := isProbabilityMeasure_jointXZMeasure uniformFin2 uniformFin2 isCondDensity_constOne
  exact (Measure.isProbabilityMeasure_map_iff measurable_liftY1Fin2.aemeasurable).mpr inferInstance
private lemma constOnePXYZ_map_projXZ :
    constOnePXYZ.map (fun ω : Fin 2 × ℝ × Fin 2 ↦ (ω.1, ω.2.2)) =
      jointXZMeasure uniformFin2 uniformFin2 constOneDensity := by
  have hπ : Measurable (fun ω : Fin 2 × ℝ × Fin 2 ↦ (ω.1, ω.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [constOnePXYZ, Measure.map_map hπ measurable_liftY1Fin2]; exact Measure.map_id
private lemma constOnePXYZ_Y_bdd : ∀ᵐ ω ∂constOnePXYZ, |ω.2.1| ≤ (1 : ℝ) := by
  rw [constOnePXYZ, ae_map_iff measurable_liftY1Fin2.aemeasurable]
  · exact ae_of_all _ fun _ ↦ by norm_num [liftY1Fin2]
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))
      measurable_const

private def u0Fin2 : Lp ℝ 2 (marginalXMeasure uniformFin2 uniformFin2 constOneDensity) :=
  let _ := isProbabilityMeasure_uniformFin2
  toLpX uniformFin2 uniformFin2 isCondDensity_constOne measurable_e0Fin2 (C := 1)
    (fun _ ↦ by norm_num [e0Fin2])
private def u1Fin2 : Lp ℝ 2 (marginalXMeasure uniformFin2 uniformFin2 constOneDensity) :=
  let _ := isProbabilityMeasure_uniformFin2
  toLpX uniformFin2 uniformFin2 isCondDensity_constOne measurable_e1Fin2 (C := 1)
    (fun x ↦ by fin_cases x <;> norm_num [e1Fin2])
private lemma coeFn_u0Fin2 :
    (u0Fin2 : Fin 2 → ℝ) =ᵐ[marginalXMeasure uniformFin2 uniformFin2 constOneDensity] e0Fin2 :=
  let _ := isProbabilityMeasure_uniformFin2
  coeFn_toLpX uniformFin2 uniformFin2 isCondDensity_constOne measurable_e0Fin2 (C := 1)
    (fun _ ↦ by norm_num [e0Fin2])
private lemma coeFn_u1Fin2 :
    (u1Fin2 : Fin 2 → ℝ) =ᵐ[marginalXMeasure uniformFin2 uniformFin2 constOneDensity] e1Fin2 :=
  let _ := isProbabilityMeasure_uniformFin2
  coeFn_toLpX uniformFin2 uniformFin2 isCondDensity_constOne measurable_e1Fin2 (C := 1)
    (fun x ↦ by fin_cases x <;> norm_num [e1Fin2])

private lemma orthonormal_fin2 :
    ‖u0Fin2‖ ^ 2 = 1 ∧ ‖u1Fin2‖ ^ 2 = 1 ∧ ⟪u0Fin2, u1Fin2⟫_ℝ = 0 := by
  have := isProbabilityMeasure_uniformFin2
  refine ⟨?_, ?_, ?_⟩
  · rw [u0Fin2, norm_sq_toLpX, marginalXMeasure_constOne, integral_uniformFin2]; norm_num [e0Fin2]
  · rw [u1Fin2, norm_sq_toLpX, marginalXMeasure_constOne, integral_uniformFin2]; norm_num [e1Fin2]
  · have heq : ∫ x, ⟪(u0Fin2 : Fin 2 → ℝ) x, (u1Fin2 : Fin 2 → ℝ) x⟫_ℝ
          ∂(marginalXMeasure uniformFin2 uniformFin2 constOneDensity) =
        ∫ x, e1Fin2 x * e0Fin2 x ∂(marginalXMeasure uniformFin2 uniformFin2 constOneDensity) :=
      integral_congr_ae (coeFn_u0Fin2.mp (coeFn_u1Fin2.mono fun x hx1 hx0 ↦ by
        simp only [RCLike.inner_apply, conj_trivial, hx0, hx1]))
    rw [L2.inner_def, heq, marginalXMeasure_constOne, integral_uniformFin2]
    norm_num [e0Fin2, e1Fin2]

private lemma norm_u0Fin2 : ‖u0Fin2‖ = 1 := by nlinarith [orthonormal_fin2.1, norm_nonneg u0Fin2]
private lemma norm_sq_linComb_fin2 (a b : ℝ) : ‖a • u0Fin2 + b • u1Fin2‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, orthonormal_fin2.1, orthonormal_fin2.2.1,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, orthonormal_fin2.2.2]; ring
private lemma lp_fin2_decomp
    (h : Lp ℝ 2 (marginalXMeasure uniformFin2 uniformFin2 constOneDensity)) :
    ∃ a b : ℝ, h = a • u0Fin2 + b • u1Fin2 := by
  let a : ℝ := ((h : Fin 2 → ℝ) 0 + (h : Fin 2 → ℝ) 1) / 2
  let b : ℝ := ((h : Fin 2 → ℝ) 0 - (h : Fin 2 → ℝ) 1) / 2
  refine ⟨a, b, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_add (a • u0Fin2) (b • u1Fin2), Lp.coeFn_smul a u0Fin2,
    Lp.coeFn_smul b u1Fin2, coeFn_u0Fin2, coeFn_u1Fin2] with x hadd hsm0 hsm1 h0 h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm0 hsm1
  rw [hadd, hsm0, hsm1, h0, h1]; fin_cases x <;> dsimp [a, b, e0Fin2, e1Fin2] <;> ring

private def condExpOpFin2 :
    Lp ℝ 2 (marginalXMeasure uniformFin2 uniformFin2 constOneDensity) →L[ℝ] Lp ℝ 2 uniformFin2 :=
  let _ := isProbabilityMeasure_uniformFin2
  condExpOp uniformFin2 uniformFin2 constOneDensity isCondDensity_constOne
private lemma condExpOpFin2_action :
    ‖condExpOpFin2 u0Fin2‖ ^ 2 = 1 ∧ condExpOpFin2 u1Fin2 = 0 := by
  have := isProbabilityMeasure_uniformFin2; refine ⟨?_, ?_⟩
  · rw [condExpOpFin2, u0Fin2, norm_sq_condExpOp_toLpX, integral_uniformFin2]
    simp only [condExpFn_apply, constOneDensity, e0Fin2, one_mul, integral_uniformFin2]; norm_num
  · have hsq : ‖condExpOpFin2 u1Fin2‖ ^ 2 = 0 := by
      rw [condExpOpFin2, u1Fin2, norm_sq_condExpOp_toLpX, integral_uniformFin2]
      simp only [condExpFn_apply, constOneDensity, one_mul, integral_uniformFin2]; norm_num [e1Fin2]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
private lemma ker_condExpOpFin2_ne_bot : condExpOpFin2.ker ≠ ⊥ := fun hbot ↦ by
  have hmem : u1Fin2 ∈ condExpOpFin2.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, condExpOpFin2_action.2]
  rw [hbot, Submodule.mem_bot] at hmem
  have hsq := orthonormal_fin2.2.1; rw [hmem, norm_zero] at hsq; norm_num at hsq

private lemma condExpOpFin2_u0_eq_condExpY :
    let _ := isProbabilityMeasure_uniformFin2
    let _ := isProbabilityMeasure_constOnePXYZ
    condExpOpFin2 u0Fin2 = condExpY uniformFin2 constOnePXYZ
      (map_projZ_eq_of_map_projXZ uniformFin2 uniformFin2 isCondDensity_constOne constOnePXYZ
        constOnePXYZ_map_projXZ) zero_le_one constOnePXYZ_Y_bdd := by
  have := isProbabilityMeasure_uniformFin2; have := isProbabilityMeasure_constOnePXYZ
  dsimp only; refine ext_inner_right ℝ fun f ↦ ?_; rw [inner_condExpY, L2.inner_def]
  have hT_ae : (condExpOpFin2 u0Fin2 : Fin 2 → ℝ) =ᵐ[uniformFin2] fun _ ↦ (1 : ℝ) := by
    rw [show u0Fin2 = (memLp_two_marginalXMeasure_of_bdd uniformFin2 uniformFin2
          isCondDensity_constOne measurable_e0Fin2 (C := 1)
          (fun _ ↦ by norm_num [e0Fin2])).toLp e0Fin2 from
        Lp.ext (coeFn_u0Fin2.trans (MemLp.coeFn_toLp _).symm),
      condExpOpFin2, condExpOp_toLp uniformFin2 uniformFin2 isCondDensity_constOne _
        measurable_e0Fin2]
    refine (MemLp.coeFn_toLp _).trans (ae_of_all _ fun z ↦ ?_)
    simp only [condExpFn_apply, constOneDensity, e0Fin2, one_mul, integral_uniformFin2]; norm_num
  have hLHS : ∫ z, ⟪(condExpOpFin2 u0Fin2 : Fin 2 → ℝ) z, (f : Fin 2 → ℝ) z⟫_ℝ ∂uniformFin2 =
      ∫ z, (f : Fin 2 → ℝ) z ∂uniformFin2 :=
    integral_congr_ae (hT_ae.mono fun z hz ↦ by
      dsimp only; rw [hz, RCLike.inner_apply, conj_trivial, mul_one])
  rw [hLHS, constOnePXYZ, integral_map measurable_liftY1Fin2.aemeasurable (by fun_prop)]
  simp only [liftY1Fin2, one_mul]
  rw [jointXZMeasure_constOne,
    integral_prod_symm (fun p : Fin 2 × Fin 2 ↦ (f : Fin 2 → ℝ) p.2) Integrable.of_finite]
  simp [integral_const]
private lemma leastNormNPIV_fin2 :
    let _ := isProbabilityMeasure_uniformFin2
    let _ := isProbabilityMeasure_constOnePXYZ
    leastNormNPIV uniformFin2 uniformFin2 constOneDensity isCondDensity_constOne constOnePXYZ
      (map_projZ_eq_of_map_projXZ uniformFin2 uniformFin2 isCondDensity_constOne constOnePXYZ
        constOnePXYZ_map_projXZ) zero_le_one constOnePXYZ_Y_bdd
      ⟨u0Fin2, condExpOpFin2_u0_eq_condExpY⟩ = u0Fin2 := by
  have := isProbabilityMeasure_uniformFin2; have := isProbabilityMeasure_constOnePXYZ
  dsimp only; symm
  refine leastNormNPIV_unique _ _ _ _ _ _ _ _ _ condExpOpFin2_u0_eq_condExpY fun h hh ↦ ?_
  obtain ⟨a, b, rfl⟩ := lp_fin2_decomp h
  have hTh : a • condExpOpFin2 u0Fin2 = condExpOpFin2 u0Fin2 := by
    have hlin : condExpOpFin2 (a • u0Fin2 + b • u1Fin2) = a • condExpOpFin2 u0Fin2 := by
      rw [map_add, map_smul, map_smul, condExpOpFin2_action.2, smul_zero, add_zero]
    exact hlin ▸ hh.trans condExpOpFin2_u0_eq_condExpY.symm
  have ha1 : a = 1 := by
    have hsub : (a - 1) • condExpOpFin2 u0Fin2 = 0 := by rw [sub_smul, one_smul, hTh, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right fun h0 ↦ by
      have := condExpOpFin2_action.1; rw [h0, norm_zero] at this; norm_num at this)
  have hsq : ‖u0Fin2‖ ^ 2 ≤ ‖a • u0Fin2 + b • u1Fin2‖ ^ 2 := by
    rw [orthonormal_fin2.1, norm_sq_linComb_fin2, ha1]; nlinarith [sq_nonneg b]
  nlinarith [norm_nonneg u0Fin2, norm_nonneg (a • u0Fin2 + b • u1Fin2)]
private lemma adjoint_comp_condExpOpFin2_u0 :
    (condExpOpFin2.adjoint ∘L condExpOpFin2) u0Fin2 = u0Fin2 := by
  refine ext_inner_right ℝ fun w ↦ ?_; obtain ⟨a, b, rfl⟩ := lp_fin2_decomp w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, map_add, map_smul,
    map_smul, condExpOpFin2_action.2, smul_zero, add_zero, inner_smul_right,
    real_inner_self_eq_norm_sq, condExpOpFin2_action.1, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, orthonormal_fin2.1, orthonormal_fin2.2.2]; ring
private lemma cfc_adjoint_comp_condExpOpFin2_u0 (f : ℝ → ℝ) :
    cfc f (condExpOpFin2.adjoint ∘L condExpOpFin2) u0Fin2 = f 1 • u0Fin2 := by
  set A := condExpOpFin2.adjoint ∘L condExpOpFin2
  have hAsa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hnt : Nontrivial (Lp ℝ 2 (marginalXMeasure uniformFin2 uniformFin2 constOneDensity) →L[ℝ]
      Lp ℝ 2 (marginalXMeasure uniformFin2 uniformFin2 constOneDensity)) :=
    ⟨⟨1, 0, fun h ↦ by
      have h0 : u0Fin2 = 0 := by simpa using congrArg (fun T ↦ T u0Fin2) h
      have := norm_u0Fin2; rw [h0, norm_zero] at this; norm_num at this⟩⟩
  have hAsq : A ^ 2 - A = 0 := by
    ext1 v; obtain ⟨a, b, rfl⟩ := lp_fin2_decomp v
    have hAv : A (a • u0Fin2 + b • u1Fin2) = a • u0Fin2 := by
      rw [map_add, map_smul, map_smul, adjoint_comp_condExpOpFin2_u0,
        ContinuousLinearMap.comp_apply, condExpOpFin2_action.2, map_zero, smul_zero, add_zero]
    change A (A (a • u0Fin2 + b • u1Fin2)) - A (a • u0Fin2 + b • u1Fin2) = 0
    rw [hAv, map_smul, adjoint_comp_condExpOpFin2_u0, sub_self]
  have hspec : ∀ t ∈ spectrum ℝ A, t = 0 ∨ t = 1 := fun t ht ↦ by
    have hcfc0 : cfc (fun s : ℝ ↦ s ^ 2 - s) A = 0 := by
      rw [cfc_sub (a := A) (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ s) (continuousOn_id.pow 2)
        continuousOn_id, cfc_pow_id A 2 hAsa, cfc_id' ℝ A hAsa, hAsq]
    have hmap : t ^ 2 - t ∈ spectrum ℝ (cfc (fun s : ℝ ↦ s ^ 2 - s) A) := by
      rw [cfc_map_spectrum (fun s : ℝ ↦ s ^ 2 - s) A hAsa
        ((continuousOn_id.pow 2).sub continuousOn_id)]; exact ⟨t, ht, rfl⟩
    rw [hcfc0, CFC.spectrum_zero_eq, Set.mem_singleton_iff] at hmap
    exact (mul_eq_zero.mp (show t * (t - 1) = 0 by linarith)).imp id sub_eq_zero.mp
  rw [cfc_congr (show (spectrum ℝ A).EqOn f (fun t ↦ f 0 + (f 1 - f 0) * t) from
      fun t ht ↦ by rcases hspec t ht with rfl | rfl <;> simp),
    cfc_add (a := A) (fun _ : ℝ ↦ f 0) (fun t : ℝ ↦ (f 1 - f 0) * t) continuousOn_const
      (continuousOn_const.mul continuousOn_id),
    cfc_const (f 0) A hAsa, cfc_const_mul (f 1 - f 0) (fun t : ℝ ↦ t) A continuousOn_id,
    cfc_id' ℝ A hAsa, Algebra.algebraMap_eq_smul_one]
  change f 0 • u0Fin2 + (f 1 - f 0) • A u0Fin2 = f 1 • u0Fin2
  rw [adjoint_comp_condExpOpFin2_u0, ← add_smul, add_sub_cancel]
private lemma satisfiesSourceCond_fin2 (β : ℝ) :
    ContinuousLinearMap.SatisfiesSourceCond condExpOpFin2 β u0Fin2 u0Fin2 := by
  rw [ContinuousLinearMap.satisfiesSourceCond_iff]
  have hnonneg : 0 ≤ condExpOpFin2.adjoint ∘L condExpOpFin2 := by
    have h1 : condExpOpFin2.adjoint ∘L (1 : Lp ℝ 2 uniformFin2 →L[ℝ] Lp ℝ 2 uniformFin2) ∘L
        condExpOpFin2 = condExpOpFin2.adjoint ∘L condExpOpFin2 := by ext x; simp
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (h1 ▸ ContinuousLinearMap.IsPositive.adjoint_conj ContinuousLinearMap.isPositive_one _)
  simp only [CFC.rpow_eq_pow]
  rw [CFC.rpow_eq_cfc_real hnonneg, cfc_adjoint_comp_condExpOpFin2_u0, Real.one_rpow, one_smul]
private lemma iteratedTikhonovOp_fin2 {α : ℝ} (hα : 0 < α) :
    ContinuousLinearMap.iteratedTikhonovOp condExpOpFin2 α u0Fin2 0 = (1 / (1 + α)) • u0Fin2 := by
  have hsub := ContinuousLinearMap.iteratedTikhonovOp_sub_eq condExpOpFin2 hα u0Fin2 0
  rw [zero_sub, map_neg, cfc_adjoint_comp_condExpOpFin2_u0, smul_neg, smul_smul] at hsub
  have hcoef : (1 : ℝ) - α * (1 + α)⁻¹ = 1 / (1 + α) := by
    field_simp [show (1 : ℝ) + α ≠ 0 by linarith]; ring
  rw [eq_add_of_sub_eq hsub, add_comm, ← sub_eq_add_neg, ← hcoef, sub_smul, one_smul]

private lemma constrained_tikhonov_fin2_lb {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ S : Set (Lp ℝ 2 (marginalXMeasure uniformFin2 uniformFin2 constOneDensity)),
      Convex ℝ S ∧ IsCompact S ∧ u0Fin2 ∈ S ∧ (∀ h ∈ S, ‖h‖ ≤ 2) ∧
      ContinuousLinearMap.iteratedTikhonovOp condExpOpFin2 α u0Fin2 0 ∉ S ∧
      ∃ hStar ∈ S,
        (∀ h ∈ S, ContinuousLinearMap.tikhonovResidualObj condExpOpFin2
          (condExpOpFin2 u0Fin2) α 0 hStar ≤
          ContinuousLinearMap.tikhonovResidualObj condExpOpFin2
            (condExpOpFin2 u0Fin2) α 0 h) ∧
        (2 / 9 : ℝ) * α / (1 + α) ≤ ‖hStar - u0Fin2‖ ^ 2 ∧
        α / 9 ≤ ‖hStar - u0Fin2‖ ^ 2 := by
  have h1α : (0 : ℝ) < 1 + α := by linarith
  let a : ℝ := α / (1 + α); let b : ℝ := Real.sqrt (α / (2 * (1 + α)))
  have ha_pos : 0 < a := div_pos hα0 h1α
  have hb_sq : b ^ 2 = α / (2 * (1 + α)) := Real.sq_sqrt (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  let u₁ := (1 - a) • u0Fin2 + b • u1Fin2; let S := convexHull ℝ ({u0Fin2, u₁} : Set _)
  have hS_seg : S = segment ℝ u0Fin2 u₁ := convexHull_pair u0Fin2 u₁
  have hseg : ∀ t : ℝ, (1 - t) • u0Fin2 + t • u₁ = (1 - t * a) • u0Fin2 + (t * b) • u1Fin2 :=
    fun t ↦ by simp only [u₁, smul_add, smul_smul, ← add_assoc, ← add_smul]; congr 2; ring
  have hobj : ∀ t : ℝ,
      ContinuousLinearMap.tikhonovResidualObj condExpOpFin2 (condExpOpFin2 u0Fin2) α 0
        ((1 - t) • u0Fin2 + t • u₁) =
        α - (2 / 3 : ℝ) * α * a + (3 / 2 : ℝ) * α * a * (t - 2 / 3) ^ 2 := fun t ↦ by
    rw [hseg t, ContinuousLinearMap.tikhonovResidualObj_apply, sub_zero, map_add, map_smul,
      map_smul, condExpOpFin2_action.2, smul_zero, add_zero,
      show (1 - t * a) • condExpOpFin2 u0Fin2 - condExpOpFin2 u0Fin2 =
        (-(t * a)) • condExpOpFin2 u0Fin2 by rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul],
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, condExpOpFin2_action.1,
      norm_sq_linComb_fin2, mul_one, mul_pow, hb_sq]
    have hrel : (1 + α) * a ^ 2 = α * a := by dsimp only [a]; field_simp [h1α.ne']
    have hrel2 : α * (α / (2 * (1 + α))) = (1 / 2 : ℝ) * α * a := by
      dsimp only [a]; field_simp [h1α.ne']
    nlinarith [hrel, hrel2]
  have hS_bdd : ∀ h ∈ S, ‖h‖ ≤ 2 := fun h hh ↦ by
    rw [hS_seg, segment_eq_image] at hh; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hh
    dsimp only; rw [hseg t]
    have hsq : ‖(1 - t * a) • u0Fin2 + (t * b) • u1Fin2‖ ^ 2 ≤ 4 := by
      rw [norm_sq_linComb_fin2, mul_pow, hb_sq]
      have ha_le : a ≤ 1 := (div_le_one h1α).mpr (by linarith)
      have h1ta : 0 ≤ 1 - t * a ∧ 1 - t * a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hb_le : α / (2 * (1 + α)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [sq_nonneg t]
    nlinarith [norm_nonneg ((1 - t * a) • u0Fin2 + (t * b) • u1Fin2)]
  have hnotmem : ContinuousLinearMap.iteratedTikhonovOp condExpOpFin2 α u0Fin2 0 ∉ S := by
    rw [iteratedTikhonovOp_fin2 hα0, hS_seg, segment_eq_image]; rintro ⟨t, _, ht_eq⟩
    dsimp only at ht_eq; rw [hseg t] at ht_eq
    have h1a : (1 : ℝ) / (1 + α) = 1 - a := by dsimp only [a]; field_simp [h1α.ne']; ring
    have h10 : ⟪u1Fin2, u0Fin2⟫_ℝ = 0 := by rw [real_inner_comm, orthonormal_fin2.2.2]
    have hi0 := congrArg (fun v ↦ ⟪v, u0Fin2⟫_ℝ) ht_eq
    have hi1 := congrArg (fun v ↦ ⟪v, u1Fin2⟫_ℝ) ht_eq
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      orthonormal_fin2.1, orthonormal_fin2.2.1, orthonormal_fin2.2.2, h10] at hi0 hi1
    have ht1 : t = 1 := mul_right_cancel₀ ha_pos.ne' (by linarith : t * a = 1 * a)
    exact hb_pos.ne' (by nlinarith : b = 0)
  let hStar := (1 - (2 / 3 : ℝ)) • u0Fin2 + (2 / 3 : ℝ) • u₁
  have hdiff_lb : (2 / 9 : ℝ) * α / (1 + α) ≤ ‖hStar - u0Fin2‖ ^ 2 := by
    rw [show hStar - u0Fin2 = (-((2 / 3 : ℝ) * a)) • u0Fin2 + ((2 / 3 : ℝ) * b) • u1Fin2 by
        dsimp only [hStar]; rw [hseg (2 / 3), sub_smul, one_smul, neg_smul]; abel,
      norm_sq_linComb_fin2, mul_pow, hb_sq]
    have hterm : (2 / 3 : ℝ) ^ 2 * (α / (2 * (1 + α))) = (2 / 9 : ℝ) * α / (1 + α) := by
      field_simp [h1α.ne']; ring
    nlinarith [sq_nonneg (-((2 / 3 : ℝ) * a)), hterm]
  refine ⟨S, convex_convexHull ℝ _,
    by rw [hS_seg, segment_eq_image]; exact isCompact_Icc.image (by fun_prop),
    subset_convexHull ℝ _ (Or.inl rfl), hS_bdd, hnotmem, hStar,
    by rw [hS_seg, segment_eq_image]; exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩,
    fun h hh ↦ by
      rw [hS_seg, segment_eq_image] at hh; obtain ⟨t, _, rfl⟩ := hh
      dsimp only; rw [hobj (2 / 3), hobj t]; nlinarith [mul_pos hα0 ha_pos, sq_nonneg (t - 2 / 3)],
    hdiff_lb, le_trans (by rw [div_le_div_iff₀ (by norm_num) h1α]; nlinarith) hdiff_lb⟩

/-- Counterexample showing that for `β > 1` the constrained population Tikhonov minimizer over a
compact convex bounded hypothesis class `S` containing `h₀` (and `w₀ = h₀`) need not satisfy
`‖hStar - h₀‖ ^ 2 = O(α ^ min β 2 * ‖w₀‖ ^ 2)` unless the unconstrained Tikhonov solution `h_α^*`
also lies in `S`. Built on a non-degenerate `Fin 2` NPIV model with `ker T ≠ ⊥`, `‖T‖ ≤ 1`,
`1 ≤ g₀ ≤ 1`, and `SatisfiesSourceCond T β h₀ h₀` for every `β ≥ 0`. -/
theorem counterexample_constrained_tikhonov_bias_gt_one :
    ∃ (μX PZ : Measure (Fin 2)) (hμX : IsProbabilityMeasure μX) (hPZ : IsProbabilityMeasure PZ)
      (g₀ : Fin 2 → Fin 2 → ℝ) (hg₀ : IsCondDensity μX g₀)
      (PXYZ : Measure (Fin 2 × ℝ × Fin 2)) (hPXYZ : IsProbabilityMeasure PXYZ)
      (hjoint : PXYZ.map (fun ω : Fin 2 × ℝ × Fin 2 ↦ (ω.1, ω.2.2)) =
        jointXZMeasure μX PZ g₀)
      (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ (1 : ℝ))
      (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) zero_le_one hY_bdd),
      let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
      let T := @condExpOp (Fin 2) (Fin 2) _ _ μX PZ
        ⟨hμX.measure_univ.trans_lt ENNReal.one_lt_top⟩ hPZ g₀ hg₀
      let h₀ := @leastNormNPIV (Fin 2) (Fin 2) _ _ μX PZ
        ⟨hμX.measure_univ.trans_lt ENNReal.one_lt_top⟩ hPZ g₀ hg₀ PXYZ
        hPXYZ hPZ_map 1 zero_le_one hY_bdd hex
      (∀ x z, (1 : ℝ) ≤ g₀ x z ∧ g₀ x z ≤ 1) ∧
      T.ker ≠ ⊥ ∧ ‖T‖ ≤ 1 ∧ ‖h₀‖ = 1 ∧
      (∀ β : ℝ, 0 ≤ β → ContinuousLinearMap.SatisfiesSourceCond T β h₀ h₀) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∃ S : Set (Lp ℝ 2 (marginalXMeasure μX PZ g₀)),
          Convex ℝ S ∧ IsCompact S ∧ h₀ ∈ S ∧ (∀ h ∈ S, ‖h‖ ≤ 2) ∧
          ContinuousLinearMap.iteratedTikhonovOp T α h₀ 0 ∉ S ∧
          ∃ hStar ∈ S,
            (∀ h ∈ S, ContinuousLinearMap.tikhonovResidualObj T (T h₀) α 0 hStar ≤
              ContinuousLinearMap.tikhonovResidualObj T (T h₀) α 0 h) ∧
            (2 / 9 : ℝ) * α / (1 + α) ≤ ‖hStar - h₀‖ ^ 2 ∧
            α / 9 ≤ ‖hStar - h₀‖ ^ 2) ∧
      ∀ C > (0 : ℝ),
        ∃ α ∈ Set.Ioo (0 : ℝ) 1,
          ∃ S : Set (Lp ℝ 2 (marginalXMeasure μX PZ g₀)),
            Convex ℝ S ∧ IsCompact S ∧ h₀ ∈ S ∧ (∀ h ∈ S, ‖h‖ ≤ 2) ∧
            ∃ hStar ∈ S,
              (∀ h ∈ S, ContinuousLinearMap.tikhonovResidualObj T (T h₀) α 0 hStar ≤
                ContinuousLinearMap.tikhonovResidualObj T (T h₀) α 0 h) ∧
              C * α ^ min (2 : ℝ) 2 * ‖h₀‖ ^ 2 < ‖hStar - h₀‖ ^ 2 := by
  have hμX := isProbabilityMeasure_uniformFin2; have hPXYZ := isProbabilityMeasure_constOnePXYZ
  refine ⟨uniformFin2, uniformFin2, hμX, hμX, constOneDensity, isCondDensity_constOne,
    constOnePXYZ, hPXYZ, constOnePXYZ_map_projXZ, constOnePXYZ_Y_bdd,
    ⟨u0Fin2, condExpOpFin2_u0_eq_condExpY⟩, ?_⟩
  dsimp only; rw [leastNormNPIV_fin2,
    show condExpOp uniformFin2 uniformFin2 constOneDensity isCondDensity_constOne =
      condExpOpFin2 from rfl]
  refine ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ker_condExpOpFin2_ne_bot,
    norm_condExpOp_le_one uniformFin2 uniformFin2 constOneDensity isCondDensity_constOne,
    norm_u0Fin2, fun β _ ↦ satisfiesSourceCond_fin2 β,
    fun α hα ↦ constrained_tikhonov_fin2_lb hα.1 hα.2, fun C hC ↦ ?_⟩
  let α : ℝ := min (1 / 2 : ℝ) (1 / (18 * C))
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨S, hconv, hcomp, h0S, hbdd, _, hStar, hhS, hmin, _, hlb⟩ :=
    constrained_tikhonov_fin2_lb hα0 hα1
  refine ⟨α, ⟨hα0, hα1⟩, S, hconv, hcomp, h0S, hbdd, hStar, hhS, hmin, ?_⟩
  have hCα : C * α ≤ 1 / 18 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
  rw [min_self, Real.rpow_two, norm_u0Fin2, one_pow, mul_one]; nlinarith

end FinTwoNPIVModel

/-! ### 3. Misspecified Conditional MLE and `χ²`-MLE Counterexamples on `[0, 1]` -/

section UnitIntervalCounterexamples

private def unitIccMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
private def unitConstDensity : ℝ → Unit → ℝ := fun _ _ ↦ 1

private lemma isProbabilityMeasure_unitIccMeasure : IsProbabilityMeasure unitIccMeasure :=
  ⟨by rw [unitIccMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma integral_ite_le_unitIcc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (a b : ℝ) :
    ∫ x, (if x ≤ c then a else b) ∂unitIccMeasure = c * a + (1 - c) * b := by
  have hdisj : Disjoint (Set.Icc (0 : ℝ) c) (Set.Ioc c 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hint_a : IntegrableOn (fun x : ℝ ↦ if x ≤ c then a else b) (Set.Icc 0 c) volume :=
    (integrableOn_const (C := a) (by simp [Real.volume_Icc])).congr_fun
      (fun _ hx ↦ by simp [hx.2]) measurableSet_Icc
  have hint_b : IntegrableOn (fun x : ℝ ↦ if x ≤ c then a else b) (Set.Ioc c 1) volume :=
    (integrableOn_const (C := b) (by simp [Real.volume_Ioc])).congr_fun
      (fun _ hx ↦ by simp [not_le.mpr hx.1]) measurableSet_Ioc
  rw [unitIccMeasure, (Set.Icc_union_Ioc_eq_Icc hc0 hc1).symm,
    setIntegral_union hdisj measurableSet_Ioc hint_a hint_b,
    setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ a) (fun _ hx ↦ by simp [hx.2]),
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ b) (fun _ hx ↦ by simp [not_le.mpr hx.1]),
    setIntegral_const, setIntegral_const, Measure.real, Measure.real, Real.volume_Icc,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc1), smul_eq_mul, smul_eq_mul]

private lemma integral_comp_ite_unitIcc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (f : ℝ → ℝ)
    (a b : ℝ) : ∫ x, f (if x ≤ c then a else b) ∂unitIccMeasure = c * f a + (1 - c) * f b := by
  rw [show (fun x ↦ f (if x ≤ c then a else b)) = fun x ↦ if x ≤ c then f a else f b by
      ext x; split_ifs <;> rfl, integral_ite_le_unitIcc hc0 hc1]

private lemma isCondDensity_ite_le_unitIcc {c a b : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hint : c * a + (1 - c) * b = 1) :
    IsCondDensity unitIccMeasure (fun x (_ : Unit) ↦ if x ≤ c then a else b) :=
  ⟨measurable_const.ite (measurableSet_Iic.preimage measurable_fst) measurable_const,
    fun _ _ ↦ by dsimp only; split_ifs <;> assumption,
    fun _ ↦ (integral_ite_le_unitIcc hc0 hc1 a b).trans hint⟩
private lemma isCondDensity_unitConst : IsCondDensity unitIccMeasure unitConstDensity := by
  have := isProbabilityMeasure_unitIccMeasure
  exact ⟨measurable_const, fun _ _ ↦ zero_le_one, fun _ ↦ by simp [unitConstDensity]⟩
private lemma marginalXMeasure_unitConst :
    marginalXMeasure unitIccMeasure (Measure.dirac ()) unitConstDensity = unitIccMeasure := by
  rw [marginalXMeasure_def, jointXZMeasure_def,
    show (fun p : ℝ × Unit ↦ ENNReal.ofReal (unitConstDensity p.1 p.2)) = 1 by
      ext p; simp [unitConstDensity],
    withDensity_one, Measure.map_fst_prod, measure_univ, one_smul]
private lemma klDiv_unitIcc_of_ite_le {c a b : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hint : c * a + (1 - c) * b = 1) :
    InformationTheory.klDiv
      (unitIccMeasure.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)))
      (unitIccMeasure.withDensity (fun x ↦ ENNReal.ofReal (if x ≤ c then a else b))) =
      ENNReal.ofReal (c * (-Real.log a) + (1 - c) * (-Real.log b)) := by
  have := isProbabilityMeasure_unitIccMeasure
  let q : ℝ → ℝ := fun x ↦ if x ≤ c then a else b
  have hq_m : Measurable q := measurable_const.ite measurableSet_Iic measurable_const
  have hq_pos : ∀ x, 0 < q x := fun x ↦ by dsimp only [q]; split_ifs <;> assumption
  have hdiv_m : Measurable (fun x ↦ 1 / q x) := measurable_const.div hq_m
  let P := unitIccMeasure.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))
  let Q := unitIccMeasure.withDensity (fun x ↦ ENNReal.ofReal (q x))
  have hP_eq : P = unitIccMeasure := by
    dsimp only [P]; rw [show (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 by ext; simp, withDensity_one]
  have hQ_prob : IsProbabilityMeasure Q := InformationTheory.isProbabilityMeasure_withDensity_ofReal
    (fun x ↦ (hq_pos x).le) ((integral_ite_le_unitIcc hc0 hc1 a b).trans hint)
  have hP_Q : P = Q.withDensity (fun x ↦ ENNReal.ofReal (1 / q x)) := by
    dsimp only [P, Q]
    rw [show (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) =
        (fun x ↦ ENNReal.ofReal (q x)) * (fun x ↦ ENNReal.ofReal (1 / q x)) by
          ext x; dsimp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (hq_pos x).le, mul_one_div_cancel (hq_pos x).ne'],
      withDensity_mul unitIccMeasure hq_m.ennreal_ofReal hdiv_m.ennreal_ofReal]
  have hac : P ≪ Q := hP_Q ▸ withDensity_absolutelyContinuous _ _
  have hllr : llr P Q =ᵐ[P] fun x ↦ -Real.log (q x) := by
    filter_upwards [hac.ae_le (hP_Q ▸ Measure.rnDeriv_withDensity Q hdiv_m.ennreal_ofReal)]
      with x hx
    rw [llr_def]; dsimp only
    rw [hx, ENNReal.toReal_ofReal (div_nonneg zero_le_one (hq_pos x).le), one_div, Real.log_inv]
  have hint_log : Integrable (fun x ↦ -Real.log (q x)) P := by
    rw [hP_eq]; refine Integrable.of_bound hq_m.log.neg.aestronglyMeasurable
      (max |-Real.log a| |-Real.log b|) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [q]
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hP_prob : IsProbabilityMeasure P := hP_eq ▸ isProbabilityMeasure_unitIccMeasure
  rw [InformationTheory.klDiv_of_ac_of_integrable hac ((integrable_congr hllr).mpr hint_log),
    probReal_univ (μ := Q), probReal_univ (μ := P), add_sub_cancel_right,
    integral_congr_ae hllr, hP_eq]
  exact congrArg ENNReal.ofReal (integral_comp_ite_unitIcc hc0 hc1 (fun t ↦ -Real.log t) a b)

/-- Counterexample showing that misspecified conditional MLE convergence fails without a positive
lower bound on the approximating density `g†`: on `[0, 1]` with `g₀ ≡ 1`, for every `n ≥ 1` and
`ε ∈ (0, 1 / 4)` there exist bounded conditional densities `g†, g₁` with `KL(g₀ ‖ g†) ≤ ε` and
`∫ (g† - g₀)² ≤ ε` such that on a measurable event of probability at least `ε / 4` (independent of
`n`) every conditional MLE over `{g†, g₁}` selects `g₁`, which remains at squared Hellinger
distance at least `1 / 20` from `g₀`. -/
theorem counterexample_misspecified_mle_without_lower_bound :
    ∃ (μX : Measure ℝ) (PZ : Measure Unit) (g₀ : ℝ → Unit → ℝ),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure PZ ∧ IsCondDensity μX g₀ ∧
      (∀ x z, (1 / 2 : ℝ) ≤ g₀ x z ∧ g₀ x z ≤ 2) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
        ∃ (gDagger g₁ : ℝ → Unit → ℝ) (E : Set (Fin n → ℝ × Unit)),
          IsCondDensity μX gDagger ∧ IsCondDensity μX g₁ ∧
          (∀ x z, 0 < gDagger x z ∧ gDagger x z ≤ 2) ∧
          (∀ x z, (1 / 2 : ℝ) ≤ g₁ x z ∧ g₁ x z ≤ 2) ∧
          InformationTheory.klDiv
            (μX.withDensity (fun x ↦ ENNReal.ofReal (g₀ x ())))
            (μX.withDensity (fun x ↦ ENNReal.ofReal (gDagger x ()))) ≤ ENNReal.ofReal ε ∧
          ∫ x, (gDagger x () - g₀ x ()) ^ 2 ∂μX ≤ ε ∧
          (1 / 20 : ℝ) ≤ InformationTheory.sqHellingerIntegral μX (g₁ · ()) (g₀ · ()) ∧
          MeasurableSet E ∧
          ε / 4 ≤ (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E ∧
          ∀ ω ∈ E, empNegLogLik ω g₁ < empNegLogLik ω gDagger ∧
            ∀ gHat, IsConditionalMLE ω {gDagger, g₁} gHat →
              gHat = g₁ ∧
                (1 / 20 : ℝ) ≤
                  InformationTheory.sqHellingerIntegral μX (gHat · ()) (g₀ · ()) := by
  have hμX := isProbabilityMeasure_unitIccMeasure
  refine ⟨unitIccMeasure, Measure.dirac (), unitConstDensity, hμX, inferInstance,
    isCondDensity_unitConst, fun _ _ ↦ by norm_num [unitConstDensity], ?_⟩
  intro n hn ε hε0 hε1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let M : ℝ := 2 * (n : ℝ); let p : ℝ := ε / (2 * (n : ℝ))
  have hp_pos : 0 < p := div_pos hε0 (by positivity)
  have hp_lt : p < 1 / 8 := by
    have : p ≤ ε / 2 := div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith); linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hexp_lt1 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by dsimp [M]; linarith)
  let a : ℝ := (1 - p * Real.exp (-M)) / (1 - p); let b : ℝ := Real.exp (-M)
  have ha_ge1 : 1 ≤ a := (one_le_div h1p_pos).mpr (by nlinarith)
  have ha_le2 : a ≤ 2 := (div_le_iff₀ h1p_pos).mpr (by nlinarith)
  let gDagger : ℝ → Unit → ℝ := fun x _ ↦ if x ≤ 1 - p then a else b
  let g₁ : ℝ → Unit → ℝ := fun x _ ↦ if x ≤ 1 / 2 then 3 / 2 else 1 / 2
  let E : Set (Fin n → ℝ × Unit) := { ω | ∃ i : Fin n, (ω i).1 ∈ Set.Ioc (1 - p) 1 }
  have hint_dag : (1 - p) * a + (1 - (1 - p)) * b = 1 := by
    dsimp only [a, b]; field_simp [h1p_pos.ne']; ring
  have hkl_le : InformationTheory.klDiv
      (unitIccMeasure.withDensity (fun x ↦ ENNReal.ofReal (unitConstDensity x ())))
      (unitIccMeasure.withDensity (fun x ↦ ENNReal.ofReal (gDagger x ()))) ≤ ENNReal.ofReal ε := by
    dsimp only [unitConstDensity, gDagger]
    rw [klDiv_unitIcc_of_ite_le h1p_pos.le (by linarith) (by linarith) hexp_pos hint_dag]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_a : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
    have hpM : p * M = ε := by dsimp only [p, M]; field_simp [hn_pos.ne']
    rw [sub_sub_cancel, show -Real.log b = M by simp [b], hpM]; nlinarith
  have hl2_le : ∫ x, (gDagger x () - unitConstDensity x ()) ^ 2 ∂unitIccMeasure ≤ ε := by
    dsimp only [gDagger, unitConstDensity]
    rw [integral_comp_ite_unitIcc h1p_pos.le (by linarith) (fun t ↦ (t - 1) ^ 2),
      show (1 - p) * (a - 1) ^ 2 + (1 - (1 - p)) * (b - 1) ^ 2 = (p / (1 - p)) * (1 - b) ^ 2 by
        dsimp only [a]; field_simp [h1p_pos.ne']; ring]
    have hp_div : p / (1 - p) ≤ 2 * p := (div_le_iff₀ h1p_pos).mpr (by nlinarith)
    have h2p : 2 * p ≤ ε := by
      dsimp only [p]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    exact ((mul_le_mul_of_nonneg_left (show (1 - b) ^ 2 ≤ 1 by nlinarith)
      (div_nonneg hp_pos.le h1p_pos.le)).trans_eq (mul_one _)).trans (hp_div.trans h2p)
  have hhell : (1 / 20 : ℝ) ≤
      InformationTheory.sqHellingerIntegral unitIccMeasure (g₁ · ()) (unitConstDensity · ()) := by
    rw [InformationTheory.sqHellingerIntegral_def]; dsimp only [g₁, unitConstDensity]
    rw [integral_comp_ite_unitIcc (by norm_num) (by norm_num)
        (fun t ↦ (Real.sqrt t - Real.sqrt 1) ^ 2),
      Real.sqrt_one, sub_sq, sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    have h32 : Real.sqrt (3 / 2 : ℝ) < 123 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h12 : Real.sqrt (1 / 2 : ℝ) < 71 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hEc_eq : Eᶜ = Set.univ.pi (fun _ : Fin n ↦ Prod.fst ⁻¹' (Set.Ioc (1 - p) 1)ᶜ) := by
    ext ω; simp [E]
  have hE_meas : MeasurableSet E := by
    rw [← compl_compl E, hEc_eq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.compl.preimage measurable_fst).compl
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure unitIccMeasure (Measure.dirac ())
    isCondDensity_unitConst
  have hPn_E : ε / 4 ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure unitIccMeasure (Measure.dirac ())
        unitConstDensity).real E := by
    let Pn := Measure.pi fun _ : Fin n ↦
      jointXZMeasure unitIccMeasure (Measure.dirac ()) unitConstDensity
    have hA_prob : jointXZMeasure unitIccMeasure (Measure.dirac ()) unitConstDensity
        (Prod.fst ⁻¹' (Set.Ioc (1 - p) 1)ᶜ) = ENNReal.ofReal (1 - p) := by
      rw [← Measure.map_apply measurable_fst measurableSet_Ioc.compl, ← marginalXMeasure_def,
        marginalXMeasure_unitConst, prob_compl_eq_one_sub measurableSet_Ioc, unitIccMeasure,
        Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left h1p_pos.le)),
        Real.volume_Ioc, sub_sub_cancel, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp_pos.le]
    have hEc_prob : Pn Eᶜ = ENNReal.ofReal ((1 - p) ^ n) := by
      rw [hEc_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hA_prob,
        ENNReal.ofReal_pow h1p_pos.le]
    rw [show Pn.real E = 1 - Pn.real Eᶜ by rw [probReal_compl_eq_one_sub hE_meas]; ring,
      Measure.real, hEc_prob, ENNReal.toReal_ofReal (pow_nonneg h1p_pos.le n)]
    have hpow_le : (1 - p) ^ n ≤ Real.exp (-(ε / 2)) :=
      calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
            pow_le_pow_left₀ h1p_pos.le (by linarith [Real.add_one_le_exp (-p)]) n
        _ = Real.exp ((n : ℝ) * (-p)) := (Real.exp_nat_mul (-p) n).symm
        _ = Real.exp (-(ε / 2)) := by congr 1; dsimp only [p]; field_simp [hn_pos.ne']
    have hexp_le : Real.exp (-(ε / 2)) ≤ 1 - ε / 4 := by
      have h1 : Real.exp (-(ε / 2)) ≤ (1 + ε / 2)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (ε / 2)])
      exact h1.trans ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by nlinarith))
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨gDagger, g₁, E,
    isCondDensity_ite_le_unitIcc h1p_pos.le (by linarith) (by linarith) hexp_pos.le hint_dag,
    isCondDensity_ite_le_unitIcc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    fun x _ ↦ by dsimp only [gDagger]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
    fun x _ ↦ by dsimp only [g₁]; split_ifs <;> norm_num,
    hkl_le, hl2_le, hhell, hE_meas, hPn_E, fun ω ⟨i₀, hi₀⟩ ↦ ?_⟩
  have hlt_nll : empNegLogLik ω g₁ < empNegLogLik ω gDagger := by
    have hg₁_pos : ∀ i : Fin n, 0 < g₁ (ω i).1 (ω i).2 := fun i ↦ by
      dsimp only [g₁]; split_ifs <;> norm_num
    have hgD_pos : ∀ i : Fin n, 0 < gDagger (ω i).1 (ω i).2 := fun i ↦ by
      dsimp only [gDagger]; split_ifs <;> linarith
    rw [empNegLogLik_eq_coe_empiricalExpectation ω hg₁_pos,
      empNegLogLik_eq_coe_empiricalExpectation ω hgD_pos, EReal.coe_lt_coe_iff,
      empiricalExpectation_def, empiricalExpectation_def, Fintype.card_fin]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn_pos)
    have hsum1 : ∑ i : Fin n, -Real.log (g₁ (ω i).1 (ω i).2) ≤ (n : ℝ) :=
      calc ∑ i : Fin n, -Real.log (g₁ (ω i).1 (ω i).2)
          ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hlog := Real.log_le_log (by norm_num)
                (show (1 / 2 : ℝ) ≤ g₁ (ω i).1 (ω i).2 by dsimp only [g₁]; split_ifs <;> norm_num)
              rw [one_div, Real.log_inv] at hlog; linarith
        _ = (n : ℝ) := by simp
    have hsum2 : (n : ℝ) + 1 ≤ ∑ i : Fin n, -Real.log (gDagger (ω i).1 (ω i).2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        show -Real.log (gDagger (ω i₀).1 (ω i₀).2) = 2 * (n : ℝ) by
          simp [gDagger, not_le.mpr hi₀.1, b, M]]
      have herase : -((n : ℝ) - 1) ≤
          ∑ i ∈ Finset.univ.erase i₀, -Real.log (gDagger (ω i).1 (ω i).2) :=
        calc -((n : ℝ) - 1) = ∑ _ ∈ Finset.univ.erase i₀, (-1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
              ring
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, -Real.log (gDagger (ω i).1 (ω i).2) :=
              Finset.sum_le_sum fun i _ ↦ by
                have hlog := Real.log_le_log
                  (show 0 < gDagger (ω i).1 (ω i).2 by dsimp only [gDagger]; split_ifs <;> linarith)
                  (show gDagger (ω i).1 (ω i).2 ≤ 2 by dsimp only [gDagger]; split_ifs <;> linarith)
                linarith
      linarith
    linarith
  refine ⟨hlt_nll, fun gHat hgHat ↦ ?_⟩
  rcases hgHat.1 with rfl | rfl
  · exact (not_lt_of_ge (hgHat.2 g₁ (Or.inr rfl)) hlt_nll).elim
  · exact ⟨rfl, hhell⟩

private lemma chi2mle_unitIcc_pair {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∃ g₁ g₂ : ℝ → Unit → ℝ,
      IsCondDensity unitIccMeasure g₁ ∧ IsCondDensity unitIccMeasure g₂ ∧
      (∀ x z, 0 ≤ g₁ x z ∧ g₁ x z ≤ 2) ∧ (∀ x z, 0 ≤ g₂ x z ∧ g₂ x z ≤ 2) ∧
      ∫ x, (g₂ x () - unitConstDensity x ()) ^ 2 ∂unitIccMeasure <
        ∫ x, (g₁ x () - unitConstDensity x ()) ^ 2 ∂unitIccMeasure ∧
      (1 / 2 : ℝ) * (∫ x, (g₂ x ()) ^ 2 ∂unitIccMeasure) - ∫ x, g₂ x () ∂unitIccMeasure <
        (1 / 2 : ℝ) * (∫ x, (g₁ x ()) ^ 2 ∂unitIccMeasure) - ∫ x, g₁ x () ∂unitIccMeasure ∧
      (∫ x, |g₁ x () - unitConstDensity x ()| ∂unitIccMeasure) ^ 2 = 4 * η ^ 2 ∧
      (∫ x, |g₂ x () - unitConstDensity x ()| ∂unitIccMeasure) ^ 2 =
        (1 / (8 * η)) * (∫ x, |g₁ x () - unitConstDensity x ()| ∂unitIccMeasure) ^ 2 := by
  have h1η : 0 < 1 - η := by linarith
  let s : ℝ := Real.sqrt (η / 2); have hs_sq : s ^ 2 = η / 2 := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_lt1 : s < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  let g₁ : ℝ → Unit → ℝ := fun x _ ↦ if x ≤ η then 2 else (1 - 2 * η) / (1 - η)
  let g₂ : ℝ → Unit → ℝ := fun x _ ↦ if x ≤ 1 / 2 then 1 + s else 1 - s
  have hg₁_dens : IsCondDensity unitIccMeasure g₁ := isCondDensity_ite_le_unitIcc hη0.le
    (by linarith) (by norm_num) (div_nonneg (by linarith) h1η.le) (by field_simp [h1η.ne']; ring)
  have hg₂_dens : IsCondDensity unitIccMeasure g₂ :=
    isCondDensity_ite_le_unitIcc (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
  have hl2_g₁ : ∫ x, (g₁ x () - unitConstDensity x ()) ^ 2 ∂unitIccMeasure = η / (1 - η) := by
    dsimp only [g₁, unitConstDensity]; rw [integral_comp_ite_unitIcc hη0.le (by linarith)
      (fun t ↦ (t - 1) ^ 2)]; field_simp [h1η.ne']; ring
  have hl2_g₂ : ∫ x, (g₂ x () - unitConstDensity x ()) ^ 2 ∂unitIccMeasure = η / 2 := by
    dsimp only [g₂, unitConstDensity]; rw [integral_comp_ite_unitIcc (by norm_num) (by norm_num)
      (fun t ↦ (t - 1) ^ 2)]; nlinarith [hs_sq]
  have hsq_g₁ : ∫ x, (g₁ x ()) ^ 2 ∂unitIccMeasure = 1 + η / (1 - η) := by
    dsimp only [g₁]; rw [integral_comp_ite_unitIcc hη0.le (by linarith) (fun t ↦ t ^ 2)]
    field_simp [h1η.ne']; ring
  have hsq_g₂ : ∫ x, (g₂ x ()) ^ 2 ∂unitIccMeasure = 1 + η / 2 := by
    dsimp only [g₂]; rw [integral_comp_ite_unitIcc (by norm_num) (by norm_num) (fun t ↦ t ^ 2)]
    nlinarith [hs_sq]
  have hl1_g₁ : ∫ x, |g₁ x () - unitConstDensity x ()| ∂unitIccMeasure = 2 * η := by
    dsimp only [g₁, unitConstDensity]
    rw [integral_comp_ite_unitIcc hη0.le (by linarith) (fun t ↦ |t - 1|),
      show |(2 : ℝ) - 1| = 1 by norm_num, show |(1 - 2 * η) / (1 - η) - 1| = η / (1 - η) by
        rw [show (1 - 2 * η) / (1 - η) - 1 = -(η / (1 - η)) by field_simp [h1η.ne']; ring,
          abs_neg, abs_of_pos (div_pos hη0 h1η)]]
    field_simp [h1η.ne']; ring
  have hl1_g₂ : ∫ x, |g₂ x () - unitConstDensity x ()| ∂unitIccMeasure = s := by
    dsimp only [g₂, unitConstDensity]; rw [integral_comp_ite_unitIcc (by norm_num) (by norm_num)
      (fun t ↦ |t - 1|), add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
    ring
  have hdiv : η / 2 < η / (1 - η) := (div_lt_div_iff₀ (by norm_num) h1η).mpr (by nlinarith)
  refine ⟨g₁, g₂, hg₁_dens, hg₂_dens, fun x _ ↦ by
      dsimp only [g₁]; split_ifs
      · norm_num
      · exact ⟨div_nonneg (by linarith) h1η.le, (div_le_iff₀ h1η).mpr (by linarith)⟩,
    fun x _ ↦ by dsimp only [g₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
    by rw [hl2_g₂, hl2_g₁]; exact hdiv,
    by rw [hsq_g₂, hsq_g₁, hg₂_dens.integral_eq_one (), hg₁_dens.integral_eq_one ()]; linarith,
    by rw [hl1_g₁]; ring,
    by rw [hl1_g₂, hl1_g₁, hs_sq]; field_simp [hη0.ne']; ring⟩

/-- Counterexample showing that misspecified `χ²`-MLE cannot satisfy an oracle bound with squared
`L₁` approximation error on the right-hand side: on `[0, 1]` with `g₀ ≡ 1`, for every
`η ∈ (0, 1 / 4)` there exist bounded conditional densities `g₁, g₂` such that `g₂` strictly
minimizes the population `χ²`-MLE objective over `{g₁, g₂}` while
`(∫ |g₂ - g₀|) ^ 2 = (1 / (8 * η)) * (∫ |g₁ - g₀|) ^ 2`. -/
theorem counterexample_chi2mle_l1_misspec :
    ∃ (μX : Measure ℝ) (PZ : Measure Unit) (g₀ : ℝ → Unit → ℝ),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure PZ ∧ IsCondDensity μX g₀ ∧
      (∀ x z, (1 / 2 : ℝ) ≤ g₀ x z ∧ g₀ x z ≤ 2) ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4),
        ∃ g₁ g₂ : ℝ → Unit → ℝ,
          IsCondDensity μX g₁ ∧ IsCondDensity μX g₂ ∧
          (∀ x z, 0 ≤ g₁ x z ∧ g₁ x z ≤ 2) ∧ (∀ x z, 0 ≤ g₂ x z ∧ g₂ x z ≤ 2) ∧
          ∫ x, (g₂ x () - g₀ x ()) ^ 2 ∂μX < ∫ x, (g₁ x () - g₀ x ()) ^ 2 ∂μX ∧
          (1 / 2 : ℝ) * (∫ x, (g₂ x ()) ^ 2 ∂μX) - ∫ x, g₂ x () ∂μX <
            (1 / 2 : ℝ) * (∫ x, (g₁ x ()) ^ 2 ∂μX) - ∫ x, g₁ x () ∂μX ∧
          (∫ x, |g₂ x () - g₀ x ()| ∂μX) ^ 2 =
            (1 / (8 * η)) * (∫ x, |g₁ x () - g₀ x ()| ∂μX) ^ 2) ∧
      ∀ C > (0 : ℝ),
        ∃ g₁ g₂ : ℝ → Unit → ℝ,
          IsCondDensity μX g₁ ∧ IsCondDensity μX g₂ ∧
          (∀ x z, 0 ≤ g₁ x z ∧ g₁ x z ≤ 2) ∧ (∀ x z, 0 ≤ g₂ x z ∧ g₂ x z ≤ 2) ∧
          ∫ x, (g₂ x () - g₀ x ()) ^ 2 ∂μX < ∫ x, (g₁ x () - g₀ x ()) ^ 2 ∂μX ∧
          (1 / 2 : ℝ) * (∫ x, (g₂ x ()) ^ 2 ∂μX) - ∫ x, g₂ x () ∂μX <
            (1 / 2 : ℝ) * (∫ x, (g₁ x ()) ^ 2 ∂μX) - ∫ x, g₁ x () ∂μX ∧
          C * (∫ x, |g₁ x () - g₀ x ()| ∂μX) ^ 2 < (∫ x, |g₂ x () - g₀ x ()| ∂μX) ^ 2 := by
  refine ⟨unitIccMeasure, Measure.dirac (), unitConstDensity, isProbabilityMeasure_unitIccMeasure,
    inferInstance, isCondDensity_unitConst, fun _ _ ↦ by norm_num [unitConstDensity],
    fun η hη ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨g₁, g₂, h1, h2, hb1, hb2, hl2, hobj, _, hrat⟩ := chi2mle_unitIcc_pair hη.1 hη.2
    exact ⟨g₁, g₂, h1, h2, hb1, hb2, hl2, hobj, hrat⟩
  · let η : ℝ := min (1 / 8 : ℝ) (1 / (16 * C))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨g₁, g₂, h1, h2, hb1, hb2, hl2, hobj, hl1_1, hrat⟩ := chi2mle_unitIcc_pair hη0 hη1
    refine ⟨g₁, g₂, h1, h2, hb1, hb2, hl2, hobj, ?_⟩
    rw [hrat, hl1_1]
    have hle : 8 * η ≤ 1 / (2 * C) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq
        (by field_simp [hC.ne']; ring)
    have h2C : 2 * C ≤ 1 / (8 * η) := (le_div_iff₀ (by positivity)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 * C by positivity),
        show 2 * C * (1 / (2 * C)) = 1 by field_simp [hC.ne']])
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

end UnitIntervalCounterexamples

/-! ### 4. Model-Selection Critical Radius Counterexample -/

section CriticalRadiusCounterexample

private lemma card_sign_fin (n : ℕ) : Fintype.card (Fin n → ℤˣ) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 by decide]

private lemma expect_sign_eq_sum {n : ℕ} {inst : Fintype (Fin n → ℤˣ)}
    (f : (Fin n → ℤˣ) → ℝ) :
    @Finset.expect (Fin n → ℤˣ) ℝ _ _ (@Finset.univ (Fin n → ℤˣ) inst) f =
      ((2 : ℝ) ^ n)⁻¹ * ∑ ε ∈ @Finset.univ (Fin n → ℤˣ) Pi.instFintype, f ε := by
  have hcard : @Fintype.card (Fin n → ℤˣ) inst = 2 ^ n :=
    (@Fintype.card_congr _ _ inst Pi.instFintype (Equiv.refl _)).trans (card_sign_fin n)
  have hsum : @Finset.sum (Fin n → ℤˣ) ℝ _ (@Finset.univ (Fin n → ℤˣ) inst) f =
      ∑ ε ∈ @Finset.univ (Fin n → ℤˣ) Pi.instFintype, f ε :=
    @Fintype.sum_equiv (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ inst Pi.instFintype _
      (Equiv.refl _) f f fun _ ↦ rfl
  change ((@Finset.univ (Fin n → ℤˣ) inst).card : ℚ≥0)⁻¹ •
      @Finset.sum (Fin n → ℤˣ) ℝ _ (@Finset.univ (Fin n → ℤˣ) inst) f = _
  rw [NNRat.smul_def, show (@Finset.univ (Fin n → ℤˣ) inst).card = 2 ^ n from hcard,
    NNRat.cast_inv, NNRat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, hsum]

private lemma sum_sign_fin_moments (n : ℕ) :
    (∑ ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ)) ^ 2 = (2 : ℝ) ^ n * (n : ℝ)) ∧
    (∑ ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ)) ^ 4 =
      (2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep (g : ℝ → ℝ) :
        ∑ ε : Fin (k + 1) → ℤˣ, g (∑ i : Fin (k + 1), ((ε i : ℤ) : ℝ)) =
          ∑ ε' : Fin k → ℤˣ,
            (g (1 + ∑ i : Fin k, ((ε' i : ℤ) : ℝ)) + g (-1 + ∑ i : Fin k, ((ε' i : ℤ) : ℝ))) := by
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℤˣ))
        (fun p : ℤˣ × (Fin k → ℤˣ) ↦ g (((p.1 : ℤ) : ℝ) + ∑ i : Fin k, ((p.2 i : ℤ) : ℝ))) _
        (fun p ↦ by rw [Fin.sum_univ_succ]; simp), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by decide, Finset.sum_pair (by decide)]; norm_num
    refine ⟨?_, ?_⟩
    · rw [hstep (fun x ↦ x ^ 2)]; simp_rw [show ∀ x : ℝ, (1 + x) ^ 2 + (-1 + x) ^ 2 =
        2 * x ^ 2 + 2 by intro x; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, card_sign_fin, nsmul_eq_mul, ih.1]; push_cast; ring
    · rw [hstep (fun x ↦ x ^ 4)]; simp_rw [show ∀ x : ℝ, (1 + x) ^ 4 + (-1 + x) ^ 4 =
        2 * x ^ 4 + 12 * x ^ 2 + 2 by intro x; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, card_sign_fin, nsmul_eq_mul, ih.1, ih.2]
      push_cast; ring

private lemma expect_abs_sum_rademacher_sq_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 3 ≤
      (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ)|) ^ 2 := by
  let S : (Fin n → ℤˣ) → ℝ := fun ε ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ)|
  set S₁ := ∑ ε : Fin n → ℤˣ, S ε; set S₂ := ∑ ε : Fin n → ℤˣ, (S ε) ^ 2
  set S₃ := ∑ ε : Fin n → ℤˣ, (S ε) ^ 3; set S₄ := ∑ ε : Fin n → ℤˣ, (S ε) ^ 4
  have hS₂ : S₂ = (2 : ℝ) ^ n * (n : ℝ) := by
    simpa only [S₂, S, sq_abs] using (sum_sign_fin_moments n).1
  have hS₄ : S₄ = (2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) := by
    have h4eq (ε : Fin n → ℤˣ) : (S ε) ^ 4 = (∑ i : Fin n, ((ε i : ℤ) : ℝ)) ^ 4 := by
      dsimp only [S]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    simpa only [S₄, h4eq] using (sum_sign_fin_moments n).2
  have hcs1 : S₂ ^ 2 ≤ S₁ * S₃ := by
    simpa only [S₁, S₂, S₃,
      show ∀ ε, Real.sqrt (S ε) * (S ε * Real.sqrt (S ε)) = (S ε) ^ 2 by
        intro ε; rw [← mul_assoc, mul_comm (Real.sqrt (S ε)), mul_assoc,
          Real.mul_self_sqrt (abs_nonneg _), pow_two],
      show ∀ ε, (Real.sqrt (S ε)) ^ 2 = S ε by intro ε; exact Real.sq_sqrt (abs_nonneg _),
      show ∀ ε, (S ε * Real.sqrt (S ε)) ^ 2 = (S ε) ^ 3 by
        intro ε; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ℤˣ))
        (fun ε ↦ Real.sqrt (S ε)) (fun ε ↦ S ε * Real.sqrt (S ε))
  have hcs2 : S₃ ^ 2 ≤ S₂ * S₄ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ℤˣ))
      (fun ε ↦ S ε) (fun ε ↦ (S ε) ^ 2)
    simpa only [S₂, S₃, S₄, show ∀ x : ℝ, x * x ^ 2 = x ^ 3 by intro x; ring,
      show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow3 : S₂ ^ 3 ≤ S₁ ^ 2 * S₄ :=
    le_of_mul_le_mul_left (calc S₂ * S₂ ^ 3 = (S₂ ^ 2) ^ 2 := by ring
      _ ≤ (S₁ * S₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = S₁ ^ 2 * S₃ ^ 2 := mul_pow _ _ 2
      _ ≤ S₁ ^ 2 * (S₂ * S₄) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = S₂ * (S₁ ^ 2 * S₄) := by ring) (by rw [hS₂]; positivity)
  have hkey : ((2 : ℝ) ^ n * (n : ℝ)) ^ 3 ≤ S₁ ^ 2 * ((2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2)) :=
    hS₂ ▸ hpow3.trans (mul_le_mul_of_nonneg_left (by rw [hS₄]; nlinarith) (sq_nonneg _))
  rw [mul_pow, inv_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 3), mul_assoc, ← div_eq_inv_mul,
    le_div_iff₀ (sq_pos_of_pos h2n_pos)]
  exact le_of_mul_le_mul_left (show (2 : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) * ((2 : ℝ) ^ n) ^ 2) ≤
      (2 : ℝ) ^ n * (n : ℝ) ^ 2 * (S₁ ^ 2 * 3) by
    linarith [
      (show (2 : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) * ((2 : ℝ) ^ n) ^ 2) =
        ((2 : ℝ) ^ n * (n : ℝ)) ^ 3 by ring),
      (show (2 : ℝ) ^ n * (n : ℝ) ^ 2 * (S₁ ^ 2 * 3) =
        S₁ ^ 2 * ((2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2)) by ring)]) (by positivity)

/-- Counterexample showing that `log(M) / n` is not a valid critical radius for a finite class of
size `M = 2`: on `Bool` under the uniform Bernoulli probability measure `μ`, the two-element
bounded class `ℱ = {0, 1}` fails `IsCriticalRadius μ n ℱ (Real.log 2 / n)` for every sample
size `n ≥ 2`. -/
theorem counterexample_logM_div_n_not_critical_radius :
    ∃ (μ : Measure Bool) (ℱ : Set (Bool → ℝ)),
      IsProbabilityMeasure μ ∧ ℱ.Finite ∧ ℱ.ncard = 2 ∧
      (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ b, |f b| ≤ 1) ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ¬ ProbabilityTheory.IsCriticalRadius μ n ℱ (Real.log 2 / (n : ℝ)) := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_half_count Fintype.card_bool
  let f₀ : Bool → ℝ := fun _ ↦ 0; let f₁ : Bool → ℝ := fun _ ↦ 1
  let ℱ : Set (Bool → ℝ) := {f₀, f₁}
  have hbdd : ∀ f ∈ ℱ, ∀ b, |f b| ≤ 1 := by rintro f (rfl | rfl) b <;> norm_num [f₀, f₁]
  refine ⟨μ, ℱ, hμ, Set.finite_insert.mpr (Set.finite_singleton f₁),
    Set.ncard_pair fun h ↦ by have := congrFun h true; simp [f₀, f₁] at this,
    fun _ _ _ _ ↦ trivial, hbdd, fun {n} hn hcrit ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let δ : ℝ := Real.log 2 / (n : ℝ); have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 47 / 60 := by
    rw [show (2 : ℝ) = (5 / 4 : ℝ) * (4 / 3) * (6 / 5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  have hδ_pos : 0 < δ := div_pos hlog2_pos hn_pos
  have hδ_le1 : δ ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  let gδ : Bool → ℝ := fun _ ↦ δ
  have hgδ_mem : gδ ∈ { f ∈ ProbabilityTheory.symmStarHull ℱ |
      ProbabilityTheory.l2Norm μ f ≤ δ } := by
    refine ⟨ProbabilityTheory.mem_symmStarHull_iff.mpr
      ⟨δ, ⟨hδ_pos.le, hδ_le1⟩, f₁, Or.inr rfl, f₀, Or.inl rfl, by ext b; simp [gδ, f₁, f₀]⟩, ?_⟩
    rw [ProbabilityTheory.l2Norm_def]; dsimp only [gδ]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq hδ_pos.le]
  let Eabs : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ)|
  have hemp_lb (x : Fin n → Bool) :
      δ * (n : ℝ)⁻¹ * Eabs ≤ ProbabilityTheory.absEmpiricalRademacherComplexity
        { f ∈ ProbabilityTheory.symmStarHull ℱ | ProbabilityTheory.l2Norm μ f ≤ δ } x := by
    rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def, expect_sign_eq_sum,
      Fintype.card_fin]
    dsimp only [Eabs]; rw [mul_left_comm (δ * (n : ℝ)⁻¹) ((2 : ℝ) ^ n)⁻¹, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
    have hbd : BddAbove ((fun f : Bool → ℝ ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ''
        { f ∈ ProbabilityTheory.symmStarHull ℱ | ProbabilityTheory.l2Norm μ f ≤ δ }) := by
      refine ⟨2, ?_⟩; rintro _ ⟨f, ⟨hf, _⟩, rfl⟩; dsimp only
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hsum : |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)| ≤ (n : ℝ) * 2 :=
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ 2 fun i _ ↦ by
          have := ProbabilityTheory.abs_le_of_mem_symmStarHull hbdd hf (x i)
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h] <;> linarith)).trans_eq
          (by simp)
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hn_pos.ne' 2)
    have hval : δ * (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ)| =
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * gδ (x i)| := by
      simp only [gδ, ← Finset.sum_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), abs_of_pos hδ_pos]
      ring
    exact hval ▸ le_csSup hbd ⟨gδ, hgδ_mem, rfl⟩
  have hrad_le : δ * (n : ℝ)⁻¹ * Eabs ≤ δ ^ 2 := by
    refine le_trans ?_ hcrit.2; rw [ProbabilityTheory.absPopulationRademacherComplexity_def]
    calc δ * (n : ℝ)⁻¹ * Eabs
        = ∫ _ : Fin n → Bool, (δ * (n : ℝ)⁻¹ * Eabs) ∂(Measure.pi fun _ : Fin n ↦ μ) := by simp
      _ ≤ _ := integral_mono (integrable_const _) Integrable.of_finite hemp_lb
  have hlog_ge : Eabs ≤ Real.log 2 := le_of_mul_le_mul_left (le_of_mul_le_mul_left
    (by have : δ ^ 2 = δ * ((n : ℝ)⁻¹ * Real.log 2) := by dsimp only [δ]; rw [sq, div_eq_inv_mul]
        linarith : δ * ((n : ℝ)⁻¹ * Eabs) ≤ δ * ((n : ℝ)⁻¹ * Real.log 2)) hδ_pos)
    (inv_pos.mpr hn_pos)
  have hEabs_sq : Eabs ^ 2 ≤ (47 / 60 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (hlog_ge.trans hlog2_le) 2
  linarith [expect_abs_sum_rademacher_sq_ge hn1, hEabs_sq,
    show ((47 / 60 : ℝ) ^ 2 : ℝ) < 2 / 3 by norm_num]

end CriticalRadiusCounterexample

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness -/

section IntendedDomainWitness

/-- Concrete intended-domain non-vacuity witness on a non-degenerate `Fin 2` NPIV model:
jointly exhibits `ker T ≠ ⊥`, `‖T‖ ≤ 1`, `h₀ = leastNormNPIV` (`‖h₀‖ = 1`),
`SatisfiesSourceCond T β h₀ h₀` for all `β ≥ 0`, realizability of `h₀` and `iteratedTikhonovOp` in
a finite `1`-bounded `γ`-smooth class `ℋ` (for all `γ ∈ [0, 1]`), bounded density class `𝒢` with
`g₀ ∈ 𝒢`, countable pointwise density, and explicit finite-class critical radii. -/
theorem intendedDomain_npiv_witness :
    ∃ (μX PZ : Measure (Fin 2)) (hμX : IsProbabilityMeasure μX) (hPZ : IsProbabilityMeasure PZ)
      (g₀ : Fin 2 → Fin 2 → ℝ) (hg₀ : IsCondDensity μX g₀)
      (PXYZ : Measure (Fin 2 × ℝ × Fin 2)) (hPXYZ : IsProbabilityMeasure PXYZ)
      (hjoint : PXYZ.map (fun ω : Fin 2 × ℝ × Fin 2 ↦ (ω.1, ω.2.2)) =
        jointXZMeasure μX PZ g₀)
      (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ (1 : ℝ))
      (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) zero_le_one hY_bdd)
      (𝒢 : Set (Fin 2 → Fin 2 → ℝ)),
      let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
      let T := @condExpOp (Fin 2) (Fin 2) _ _ μX PZ
        ⟨hμX.measure_univ.trans_lt ENNReal.one_lt_top⟩ hPZ g₀ hg₀
      let h₀ := @leastNormNPIV (Fin 2) (Fin 2) _ _ μX PZ
        ⟨hμX.measure_univ.trans_lt ENNReal.one_lt_top⟩ hPZ g₀ hg₀ PXYZ
        hPXYZ hPZ_map 1 zero_le_one hY_bdd hex
      let PX := marginalXMeasure μX PZ g₀
      let PXZ := jointXZMeasure μX PZ g₀
      T.ker ≠ ⊥ ∧ ‖T‖ ≤ 1 ∧ ‖h₀‖ = 1 ∧
      (∀ β : ℝ, 0 ≤ β → ContinuousLinearMap.SatisfiesSourceCond T β h₀ h₀) ∧
      𝒢.Finite ∧ g₀ ∈ 𝒢 ∧
      (∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, (1 : ℝ) ≤ g x z ∧ g x z ≤ 1) ∧
      ProbabilityTheory.HasCountablePointwiseDense (Function.uncurry '' 𝒢) ∧
      (∀ {n : ℕ}, 0 < n →
        ProbabilityTheory.IsCriticalRadius PXZ n (Function.uncurry '' 𝒢)
          (12 * 1 * √(Real.log (((Function.uncurry '' 𝒢).ncard : ℝ) + 2) / (n : ℝ)))) ∧
      ∀ {α : ℝ}, 0 < α →
        ∃ (ℋ : Set (Fin 2 → ℝ)) (h₀Fn hStarFn : Fin 2 → ℝ)
          (hh₀_m : Measurable h₀Fn) (hh₀_b : ∀ x, |h₀Fn x| ≤ (1 : ℝ))
          (hhS_m : Measurable hStarFn) (hhS_b : ∀ x, |hStarFn x| ≤ (1 : ℝ)),
          ℋ.Finite ∧ (∀ h ∈ ℋ, Measurable h) ∧ (∀ h ∈ ℋ, ∀ x, |h x| ≤ (1 : ℝ)) ∧
          h₀Fn ∈ ℋ ∧ toLpX μX PZ hg₀ hh₀_m hh₀_b = h₀ ∧
          hStarFn ∈ ℋ ∧
          toLpX μX PZ hg₀ hhS_m hhS_b = ContinuousLinearMap.iteratedTikhonovOp T α h₀ 0 ∧
          (∀ γ ∈ Set.Icc (0 : ℝ) 1, IsGammaSmooth μX PZ g₀ ℋ γ) ∧
          ProbabilityTheory.HasCountablePointwiseDense ℋ ∧
          ∀ {n : ℕ}, 0 < n →
            ProbabilityTheory.IsCriticalRadius PX n ℋ
              (12 * 1 * √(Real.log ((ℋ.ncard : ℝ) + 2) / (n : ℝ))) := by
  have hμX := isProbabilityMeasure_uniformFin2; have hPXYZ := isProbabilityMeasure_constOnePXYZ
  have hPX := isProbabilityMeasure_marginalXMeasure uniformFin2 uniformFin2 isCondDensity_constOne
  have hPXZ := isProbabilityMeasure_jointXZMeasure uniformFin2 uniformFin2 isCondDensity_constOne
  let 𝒢 : Set (Fin 2 → Fin 2 → ℝ) := {constOneDensity}
  refine ⟨uniformFin2, uniformFin2, hμX, hμX, constOneDensity, isCondDensity_constOne,
    constOnePXYZ, hPXYZ, constOnePXYZ_map_projXZ, constOnePXYZ_Y_bdd,
    ⟨u0Fin2, condExpOpFin2_u0_eq_condExpY⟩, 𝒢, ?_⟩
  dsimp only; rw [leastNormNPIV_fin2,
    show condExpOp uniformFin2 uniformFin2 constOneDensity isCondDensity_constOne =
      condExpOpFin2 from rfl]
  have h𝒢_fin : 𝒢.Finite := Set.finite_singleton constOneDensity
  have h𝒢_img_fin : (Function.uncurry '' 𝒢).Finite := h𝒢_fin.image Function.uncurry
  refine ⟨ker_condExpOpFin2_ne_bot,
    norm_condExpOp_le_one uniformFin2 uniformFin2 constOneDensity isCondDensity_constOne,
    norm_u0Fin2, fun β _ ↦ satisfiesSourceCond_fin2 β, h𝒢_fin, rfl,
    fun g hg ↦ by rcases hg with rfl; exact ⟨isCondDensity_constOne, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    ProbabilityTheory.HasCountablePointwiseDense.of_countable h𝒢_img_fin.countable,
    fun {n} hn ↦ ProbabilityTheory.exists_isCriticalRadius_finset _ hn h𝒢_img_fin
      ⟨Function.uncurry constOneDensity, constOneDensity, rfl, rfl⟩
      (by rintro _ ⟨g, rfl, rfl⟩; exact measurable_const) (B := 1) le_rfl
      (by rintro _ ⟨g, rfl, rfl⟩ ⟨_, _⟩; norm_num [constOneDensity]),
    fun {α} hα ↦ ?_⟩
  let hStarFn : Fin 2 → ℝ := fun _ ↦ 1 / (1 + α)
  let ℋ : Set (Fin 2 → ℝ) := {(0 : Fin 2 → ℝ), hStarFn, e0Fin2}
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have hstar_nn : 0 ≤ 1 / (1 + α) := div_nonneg zero_le_one h1α.le
  have hstar_le1 : 1 / (1 + α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
  have hh₀_b : ∀ x : Fin 2, |e0Fin2 x| ≤ (1 : ℝ) := fun _ ↦ by norm_num [e0Fin2]
  have hhS_m : Measurable hStarFn := measurable_const
  have hhS_b : ∀ x : Fin 2, |hStarFn x| ≤ (1 : ℝ) := fun _ ↦ by
    dsimp only [hStarFn]; rw [abs_of_nonneg hstar_nn]; exact hstar_le1
  have hℋ_fin : ℋ.Finite := Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton _))
  have hℋ_meas : ∀ h ∈ ℋ, Measurable h := by rintro h (rfl | rfl | rfl) <;> exact measurable_const
  have hℋ_bdd : ∀ h ∈ ℋ, ∀ x : Fin 2, |h x| ≤ (1 : ℝ) := by
    rintro h (rfl | rfl | rfl) x; · norm_num
    · exact hhS_b x
    · exact hh₀_b x
  have htoLp_star : toLpX uniformFin2 uniformFin2 isCondDensity_constOne hhS_m hhS_b =
      ContinuousLinearMap.iteratedTikhonovOp condExpOpFin2 α u0Fin2 0 := by
    rw [iteratedTikhonovOp_fin2 hα]; refine Lp.ext ?_
    filter_upwards [coeFn_toLpX uniformFin2 uniformFin2 isCondDensity_constOne hhS_m hhS_b,
      Lp.coeFn_smul (1 / (1 + α)) u0Fin2, coeFn_u0Fin2] with x hL hsm h0
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [show (toLpX uniformFin2 uniformFin2 isCondDensity_constOne hhS_m hhS_b : Fin 2 → ℝ) x =
        hStarFn x from hL, hsm, h0]; simp [hStarFn, e0Fin2]
  have hgamma : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      IsGammaSmooth uniformFin2 uniformFin2 constOneDensity ℋ γ := by
    intro γ ⟨_, hγ1⟩; rw [isGammaSmooth_iff]
    have hconst : ∀ h ∈ ℋ, ∃ c : ℝ, (0 ≤ c ∧ c ≤ 1) ∧ h = fun _ ↦ c := by
      rintro h (rfl | rfl | rfl)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact ⟨1 / (1 + α), ⟨hstar_nn, hstar_le1⟩, rfl⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    intro h hh h' hh' x
    obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := hconst h hh; obtain ⟨c', ⟨hc'0, hc'1⟩, rfl⟩ := hconst h' hh'
    rw [show ProbabilityTheory.l2Norm
        (marginalXMeasure uniformFin2 uniformFin2 constOneDensity) (fun _ ↦ c - c') = |c - c'| by
      rw [ProbabilityTheory.l2Norm_def, integral_const, probReal_univ, smul_eq_mul, one_mul,
        Real.sqrt_sq_eq_abs]]
    rcases (abs_nonneg (c - c')).eq_or_lt with h0 | hpos
    · rw [← h0]; exact Real.rpow_nonneg le_rfl γ
    · exact (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hpos (abs_le.mpr ⟨by linarith, by linarith⟩) hγ1)
  refine ⟨ℋ, e0Fin2, hStarFn, measurable_e0Fin2, hh₀_b, hhS_m, hhS_b, hℋ_fin, hℋ_meas,
    hℋ_bdd, Or.inr (Or.inr rfl), rfl, Or.inr (Or.inl rfl), htoLp_star, hgamma,
    ProbabilityTheory.HasCountablePointwiseDense.of_countable hℋ_fin.countable,
    fun {n} hn ↦ ProbabilityTheory.exists_isCriticalRadius_finset _ hn hℋ_fin
      ⟨e0Fin2, Or.inr (Or.inr rfl)⟩ hℋ_meas (B := 1) le_rfl hℋ_bdd⟩

/-- Unconditional non-vacuity witness for extended-real conditional MLE (`empNegLogLik` and
`IsConditionalMLE` on `Fin 2`): exhibits a 3-element conditional density class `𝒢_part` containing
two partial-support densities and one positive density (`constOneDensity`), showing that on sample
`ω₀ i = (i, 0)` only `constOneDensity` is an MLE (while the partial-support densities have
`empNegLogLik = ⊤`) and that for every sample size `n` and sample `ω`, any conditional MLE over
`𝒢_part` is strictly positive on every sample observation. -/
theorem intendedDomain_partialSupport_mle_witness :
    ∃ (μX : Measure (Fin 2)) (𝒢_part : Set (Fin 2 → Fin 2 → ℝ))
      (gPos gSupp0 gSupp1 : Fin 2 → Fin 2 → ℝ) (ω₀ : Fin 2 → Fin 2 × Fin 2),
      IsProbabilityMeasure μX ∧
      𝒢_part = {gPos, gSupp0, gSupp1} ∧
      gPos ≠ gSupp0 ∧ gPos ≠ gSupp1 ∧ gSupp0 ≠ gSupp1 ∧
      (∀ g ∈ 𝒢_part, IsCondDensity μX g ∧ ∀ x z, 0 ≤ g x z ∧ g x z ≤ 2) ∧
      (∀ x z, gPos x z = 1) ∧
      (∃ x z, gSupp0 x z = 0) ∧ (∃ x z, gSupp1 x z = 0) ∧
      IsConditionalMLE ω₀ 𝒢_part gPos ∧
      empNegLogLik ω₀ gSupp0 = ⊤ ∧ ¬ IsConditionalMLE ω₀ 𝒢_part gSupp0 ∧
      empNegLogLik ω₀ gSupp1 = ⊤ ∧ ¬ IsConditionalMLE ω₀ 𝒢_part gSupp1 ∧
      (∀ {n : ℕ} (ω : Fin n → Fin 2 × Fin 2) (gHat : Fin 2 → Fin 2 → ℝ),
        IsConditionalMLE ω 𝒢_part gHat → ∀ i : Fin n, 0 < gHat (ω i).1 (ω i).2) := by
  have hμX := isProbabilityMeasure_uniformFin2
  let gSupp0 : Fin 2 → Fin 2 → ℝ := fun x _ ↦ if x = 0 then 2 else 0
  let gSupp1 : Fin 2 → Fin 2 → ℝ := fun x _ ↦ if x = 1 then 2 else 0
  let 𝒢_part : Set (Fin 2 → Fin 2 → ℝ) := {constOneDensity, gSupp0, gSupp1}
  let ω₀ : Fin 2 → Fin 2 × Fin 2 := fun i ↦ (i, 0)
  have hgSupp0_dens : IsCondDensity uniformFin2 gSupp0 := ⟨Measurable.of_discrete, fun x _ ↦ by
    dsimp only [gSupp0]; split_ifs <;> norm_num,
    fun _ ↦ by rw [integral_uniformFin2]; norm_num [gSupp0]⟩
  have hgSupp1_dens : IsCondDensity uniformFin2 gSupp1 := ⟨Measurable.of_discrete, fun x _ ↦ by
    dsimp only [gSupp1]; split_ifs <;> norm_num,
    fun _ ↦ by rw [integral_uniformFin2]; norm_num [gSupp1]⟩
  have hne01 : constOneDensity ≠ gSupp0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [constOneDensity, gSupp0] at this
  have hne02 : constOneDensity ≠ gSupp1 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [constOneDensity, gSupp1] at this
  have hne12 : gSupp0 ≠ gSupp1 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [gSupp0, gSupp1] at this
  have htop0 : empNegLogLik ω₀ gSupp0 = ⊤ :=
    empNegLogLik_eq_top_of_exists_nonpos (by norm_num) ω₀ ⟨1, by simp [ω₀, gSupp0]⟩
  have htop1 : empNegLogLik ω₀ gSupp1 = ⊤ :=
    empNegLogLik_eq_top_of_exists_nonpos (by norm_num) ω₀ ⟨0, by simp [ω₀, gSupp1]⟩
  have hpos_lt : empNegLogLik ω₀ constOneDensity < ⊤ :=
    (empNegLogLik_lt_top_iff (by norm_num : 0 < 2)).mpr fun _ ↦ by norm_num [constOneDensity]
  refine ⟨uniformFin2, 𝒢_part, constOneDensity, gSupp0, gSupp1, ω₀, hμX, rfl, hne01, hne02,
    hne12, ?_, fun _ _ ↦ rfl, ⟨1, 0, by simp [gSupp0]⟩, ⟨0, 0, by simp [gSupp1]⟩,
    ⟨Or.inl rfl, ?_⟩, htop0, ?_, htop1, ?_, fun {n} ω gHat hmle ↦ hmle.pos_of_exists_pos
      ⟨constOneDensity, Or.inl rfl, fun _ ↦ by norm_num [constOneDensity]⟩⟩
  · rintro g (rfl | rfl | rfl)
    · exact ⟨isCondDensity_constOne, fun _ _ ↦ by norm_num [constOneDensity]⟩
    · exact ⟨hgSupp0_dens, fun x _ ↦ by dsimp only [gSupp0]; split_ifs <;> norm_num⟩
    · exact ⟨hgSupp1_dens, fun x _ ↦ by dsimp only [gSupp1]; split_ifs <;> norm_num⟩
  · rintro g (rfl | rfl | rfl) <;> [exact le_rfl; exact htop0 ▸ le_top; exact htop1 ▸ le_top]
  · intro hmle; have hle := hmle.2 constOneDensity (Or.inl rfl)
    rw [htop0] at hle; exact not_le_of_gt hpos_lt hle
  · intro hmle; have hle := hmle.2 constOneDensity (Or.inl rfl)
    rw [htop1] at hle; exact not_le_of_gt hpos_lt hle

/-- Unconditional non-vacuity witness for the model-selection validation critical-radius and
logarithmic conditions (`hnδ_val` in `ModelSelection.lean`): for every `n ≥ 1`, `M ≥ 1`, and
`C_H > 0`, there exist `δ_best, δ_conv : ℝ` exceeding the automatic critical-radius thresholds
`12 * max 1 C_H * √(log (M + 2) / n)` and `12 * max 1 C_H * √((M + 1) / n)`, satisfying
`2 * log (2 + C_H / δ) ≤ n * δ ^ 2`, bounded above by
`max δ_aut √(2 * log (2 + C_H * √n) / n)`, and certifying `IsCriticalRadius` for both
`bestERMClass` and `convexERMClass` on any `IsFiniteMeasure μX`, `IsProbabilityMeasure PZ`,
`IsCondDensity μX g₀`, and bounded measurable candidate family `hCand`. -/
theorem intendedDomain_validation_delta_witness {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {C_H : ℝ} (hCH : 0 < C_H) :
    let δ_best_aut := 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ))
    let δ_conv_aut := 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ))
    ∃ δ_best δ_conv : ℝ, δ_best_aut ≤ δ_best ∧
      2 * Real.log (2 + C_H / δ_best) ≤ (n : ℝ) * δ_best ^ 2 ∧
      δ_best ≤
        max δ_best_aut (Real.sqrt (2 * Real.log (2 + C_H * Real.sqrt (n : ℝ)) / (n : ℝ))) ∧
      δ_conv_aut ≤ δ_conv ∧ 2 * Real.log (2 + C_H / δ_conv) ≤ (n : ℝ) * δ_conv ^ 2 ∧
      δ_conv ≤
        max δ_conv_aut (Real.sqrt (2 * Real.log (2 + C_H * Real.sqrt (n : ℝ)) / (n : ℝ))) ∧
      ∀ (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
        {g₀ : 𝒳 → 𝒵 → ℝ}, IsCondDensity μX g₀ → ∀ (hCand : Fin M → 𝒳 → ℝ),
        (∀ j, Measurable (hCand j)) → (∀ j x, |hCand j x| ≤ C_H) →
        ProbabilityTheory.IsCriticalRadius (marginalXMeasure μX PZ g₀) n
          (bestERMClass hCand) δ_best ∧
        (∀ gHat, IsCondDensity μX gHat → ProbabilityTheory.IsCriticalRadius PZ n
          (condExpFn μX gHat '' bestERMClass hCand) δ_best) ∧
        ProbabilityTheory.IsCriticalRadius (marginalXMeasure μX PZ g₀) n
          (convexERMClass hCand) δ_conv ∧
        (∀ gHat, IsCondDensity μX gHat → ProbabilityTheory.IsCriticalRadius PZ n
          (condExpFn μX gHat '' convexERMClass hCand) δ_conv) := by
  intro δ_best_aut δ_conv_aut
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hmax_pos : 0 < max 1 C_H := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_H)
  have hδ_best_pos : 0 < δ_best_aut := mul_pos (mul_pos (by norm_num) hmax_pos)
    (Real.sqrt_pos.mpr (div_pos (Real.log_pos (by linarith)) hn_pos))
  have hδ_conv_pos : 0 < δ_conv_aut := mul_pos (mul_pos (by norm_num) hmax_pos)
    (Real.sqrt_pos.mpr (div_pos (by linarith) hn_pos))
  obtain ⟨δ_best, hb_ge, hb_log, hb_ub⟩ := exists_validation_radius_log_bound hn hCH hδ_best_pos
  obtain ⟨δ_conv, hc_ge, hc_log, hc_ub⟩ := exists_validation_radius_log_bound hn hCH hδ_conv_pos
  refine ⟨δ_best, δ_conv, hb_ge, hb_log, hb_ub, hc_ge, hc_log, hc_ub, fun μX PZ _ _ g₀ hg₀
    hCand hm_cand hb_cand ↦
    ⟨bestERMClass_isCriticalRadius_of_le μX PZ hg₀ hn hM hm_cand hCH hb_cand hb_ge,
      fun gHat hgHat ↦ bestERMClass_condExpFn_isCriticalRadius_of_le μX PZ hgHat hn hM hm_cand
        hCH hb_cand hb_ge,
      convexERMClass_isCriticalRadius_of_le μX PZ hg₀ hn hM hm_cand hCH hb_cand hc_ge,
      fun gHat hgHat ↦ convexERMClass_condExpFn_isCriticalRadius_of_le μX PZ hgHat hn hM hm_cand
        hCH hb_cand hc_ge⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2403_04236
