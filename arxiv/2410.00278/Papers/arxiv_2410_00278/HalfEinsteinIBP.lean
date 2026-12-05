module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.HalfEinsteinMartingale

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto

/-!
# Pathwise Itô Integration-by-Parts Decomposition for the Half-Einstein Estimator

This module establishes the pathwise $\mathbf{P}$-almost-sure Itô integration-by-parts
decomposition of the single-path generalized half-Einstein estimator from Proposition 2.6 in
`arXiv:2410.00278v1` (*Neural network approaches for variance reduction in fluctuation formulas* by
G. A. Pavliotis, R. Spacek, G. Stoltz, and U. Vaes):

* `heSingle_ae_eq_decomp`: $\widehat{\rho}^{\mathrm{HE}}_{1, T} =_{\mathbf{P}\text{-a.s.}}
  T^{-1} M_T + T^{-1} A_T + T^{-1} R_{T, 1} + T^{-2} R_{T, 2}$
  (`\eqref{eq:HE_est_proof}`, `\eqref{eq:It_ito_rewrite}`, `\eqref{eq:var_sqr_split}`), built
  from the dyadic Riemann–Itô integration-by-parts identity between the continuous semimartingale
  $G(X_t)$ and the bounded-variation filtered process $I_t = \frac{1}{T}\int_0^t
  w\bigl(\frac{t - s}{T}\bigr) f(X_s)\,\mathrm{d}s$.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 2, proof of Proposition 2.6
  (`\label{prop:var_standard_HE}`, lines 830–915 and 954–965).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology

section IntegrationByParts

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma it_ito_rewrite_of_good
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T)
    {Y_F : ℝ≥0 → Ω → ℝ} {b_I I_proc : ℝ≥0 → Ω → ℝ} {ω' : Ω}
    (hb_I_def : ∀ u, b_I u ω' = T⁻¹ * w 0 * (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj u ω') +
      (T ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(u : ℝ),
        derivWithin w (Icc 0 1) (clampUnit (((u : ℝ) - s) / T)) *
          (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj s.toNNReal ω'))
    (hI_def : ∀ t, I_proc t ω' = ∫ u in Ioc 0 t, b_I u ω' ∂nnvolume)
    (hYF_eq : ∀ s ≤ T.toNNReal, Y_F s ω' = Y_F 0 ω' +
      indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω)) s ω' +
      ∫ r in Iic s, (D.genApply (D.poissonSol hdec hf.to_two)) (D.traj r ω') ∂nnvolume)
    (hgen_neg : ∀ᵐ r : ℝ ∂volume,
      (D.genApply (D.poissonSol hdec hf.to_two)) (D.traj r.toNNReal ω') =
        -(hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj r.toNNReal ω'))
    (hYF0 : Y_F 0 ω' = (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj 0 ω'))
    (hf_int : IntegrableOn
      (fun r ↦ (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj r.toNNReal ω')) (Icc 0 T) volume)
    (hYF_cont : Continuous (fun r : ℝ≥0 ↦ Y_F r ω'))
    (hMF_cont : Continuous (fun r : ℝ≥0 ↦ indepMultiIto D.isFilteredIndepPreBrownian
      (fun k s ω ↦ (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω)) r ω'))
    (hYF_ae : ∀ᵐ r ∂(volume.restrict (Ioc 0 T)),
      Y_F r.toNNReal ω' = (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj r.toNNReal ω'))
    {t : ℝ≥0} (htT : (t : ℝ) ≤ T)
    (ht_eq : Y_F t ω' = (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj t ω')) :
    I_proc t ω' =
      T⁻¹ * (w ((t : ℝ) / T) * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj 0 ω') -
          w 0 * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj t ω')) -
        (T ^ 2)⁻¹ * (∫ s in (0 : ℝ)..(t : ℝ),
          derivWithin w (Icc 0 1) (((t : ℝ) - s) / T) *
            (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj s.toNNReal ω')) +
        T⁻¹ * heMartingaleInnerCont D hdec hf w T t ω' := by
  let F := D.poissonSol hdec hf.to_two
  let Ff : 𝒳 → ℝ := (F : Lp ℝ 2 μ)
  let f' : 𝒳 → ℝ := (hf.to_two.memLp.toLp f : 𝒳 → ℝ)
  let w₁ : ℝ → ℝ := derivWithin w (Icc 0 1)
  let M_F : ℝ≥0 → Ω → ℝ := indepMultiIto D.isFilteredIndepPreBrownian
    (fun k s ω ↦ (D.diffGrad F k) (D.traj s ω))
  have hI_eq_conv : I_proc t ω' =
      T⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ), w (((t : ℝ) - s) / T) * f' (D.traj s.toNNReal ω') := by
    rw [hI_def]; simp_rw [hb_I_def]
    simpa only [Real.toNNReal_coe] using integral_Ioc_kernel_eq_conv hw hT hf_int htT
  have hint_f_eq {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
      ∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω') =
        Ff (D.traj 0 ω') + M_F u.toNNReal ω' - Y_F u.toNNReal ω' := by
    have hY := hYF_eq u.toNNReal (Real.toNNReal_le_toNNReal huT)
    have hgen_int : ∫ r in Iic u.toNNReal, (D.genApply F) (D.traj r ω') ∂nnvolume =
        -∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω') := by
      rw [integral_Iic_eq_Ioc, ← intervalIntegral_toNNReal_eq_nnvolume
          (fun r ↦ (D.genApply F) (D.traj r ω')) hu0, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr_ae (hgen_neg.mono fun r hr _ ↦ hr)
    rw [hgen_int, hYF0] at hY; linarith
  have hw₁_sub_cont : ContinuousOn (fun u ↦ w₁ (((t : ℝ) - u) / T)) (Icc 0 (t : ℝ)) :=
    (continuousOn_derivWithin_Icc hw).comp
      ((continuous_const.sub continuous_id).div_const T).continuousOn
      fun u hu ↦ ⟨div_nonneg (sub_nonneg.mpr hu.2) hT.le,
        (div_le_one hT).mpr (by linarith [hu.1, htT])⟩
  have hiiv {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 (t : ℝ))) :
      IntervalIntegrable (fun u ↦ w₁ (((t : ℝ) - u) / T) * φ u) volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
      (hw₁_sub_cont.mul hφ).integrableOn_Icc
  have hinner_split :
      ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) *
          (∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω')) =
        (∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * Ff (D.traj 0 ω')) +
          (∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * M_F u.toNNReal ω') -
          ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * Y_F u.toNNReal ω' := by
    have hcongr :
        ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) *
            (∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω')) =
          ∫ u in (0 : ℝ)..(t : ℝ), (w₁ (((t : ℝ) - u) / T) * Ff (D.traj 0 ω') +
            w₁ (((t : ℝ) - u) / T) * M_F u.toNNReal ω' -
            w₁ (((t : ℝ) - u) / T) * Y_F u.toNNReal ω') := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le t.coe_nonneg] at hu
      rw [hint_f_eq hu.1.le (hu.2.trans htT)]; ring
    have h_c := hiiv (φ := fun _ ↦ Ff (D.traj 0 ω')) continuousOn_const
    have h_m := hiiv (φ := fun u ↦ M_F u.toNNReal ω')
      (hMF_cont.comp continuous_real_toNNReal).continuousOn
    have h_y := hiiv (φ := fun u ↦ Y_F u.toNNReal ω')
      (hYF_cont.comp continuous_real_toNNReal).continuousOn
    rw [hcongr, intervalIntegral.integral_sub (h_c.add h_m) h_y,
      intervalIntegral.integral_add h_c h_m]
  have hconst_term :
      ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * Ff (D.traj 0 ω') =
        T * ((w ((t : ℝ) / T) - w 0) * Ff (D.traj 0 ω')) := by
    rw [intervalIntegral.integral_mul_const,
      show ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) =
        T * (T⁻¹ * ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T)) by
          rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul],
      integral_derivWithin_sub_left hw hT le_rfl t.coe_nonneg htT, sub_zero, mul_assoc]
  have hYF_term :
      ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * Y_F u.toNNReal ω' =
        ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * Ff (D.traj u.toNNReal ω') := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_congr_ae measurableSet_Ioc (((ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htT) hYF_ae)).mono
        fun u hu hmem ↦ by rw [hu hmem])
  have htop_term : ∫ s in (0 : ℝ)..(t : ℝ), f' (D.traj s.toNNReal ω') =
      Ff (D.traj 0 ω') + M_F t ω' - Ff (D.traj t ω') := by
    have h := hint_f_eq t.coe_nonneg htT; rwa [Real.toNNReal_coe, ht_eq] at h
  rw [hI_eq_conv, (conv_eq_fubini_and_ibp hw hT t.coe_nonneg htT hf_int).2, htop_term, hinner_split,
    hconst_term, hYF_term, heMartingaleInnerCont_apply]
  calc T⁻¹ * (w 0 * (Ff (D.traj 0 ω') + M_F t ω' - Ff (D.traj t ω')) +
        T⁻¹ * ((T * ((w ((t : ℝ) / T) - w 0) * Ff (D.traj 0 ω')) +
          ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * M_F u.toNNReal ω') -
          ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * Ff (D.traj u.toNNReal ω')))
      = T⁻¹ * (w 0 * Ff (D.traj 0 ω') + w 0 * M_F t ω' - w 0 * Ff (D.traj t ω')) +
        (T⁻¹ * T) * T⁻¹ * ((w ((t : ℝ) / T) - w 0) * Ff (D.traj 0 ω')) +
        T⁻¹ * (T⁻¹ * ∫ u in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - u) / T) * M_F u.toNNReal ω') -
        (T⁻¹ * T⁻¹) * ∫ u in (0 : ℝ)..(t : ℝ),
          w₁ (((t : ℝ) - u) / T) * Ff (D.traj u.toNNReal ω') := by ring
    _ = _ := by rw [inv_mul_cancel₀ hT.ne', one_mul, ← inv_pow]; ring

/-- Pathwise $\mathbf{P}$-almost-sure Itô integration-by-parts decomposition of the single-path
half-Einstein estimator:
$\widehat{\rho}^{\mathrm{HE}}_{1, T} =_{\mathbf{P}\text{-a.s.}}
T^{-1} M_T + T^{-1} A_T + T^{-1} R_{T, 1} + T^{-2} R_{T, 2}$. -/
theorem heSingle_ae_eq_decomp
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T) :
    heSingle D w f g T =ᵐ[P] fun ω ↦
      T⁻¹ * heMartingaleTerm D hdec hf hg w T ω + heNonMartingale D hdec hf hg w T ω := by
  have := D.isProbabilityMeasure
  let T₀ : ℝ≥0 := T.toNNReal
  have hT₀_coe : (T₀ : ℝ) = T := Real.coe_toNNReal T hT.le
  let F := D.poissonSol hdec hf.to_two
  let G := D.poissonSol hdec hg.to_two
  let f' : 𝒳 → ℝ := (hf.to_two.memLp.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.to_two.memLp.toLp g : 𝒳 → ℝ)
  let Ff : 𝒳 → ℝ := (F : Lp ℝ 2 μ)
  let Gf : 𝒳 → ℝ := (G : Lp ℝ 2 μ)
  have hf'_meas : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hg'_meas : Measurable g' := (Lp.stronglyMeasurable _).measurable
  have hFf_meas : Measurable Ff := (Lp.stronglyMeasurable _).measurable
  have hGf_meas : Measurable Gf := (Lp.stronglyMeasurable _).measurable
  have hf'_L2 : MemLp f' 2 μ := (hf.memLp.ae_eq hf.to_two.memLp.coeFn_toLp.symm).mono_exponent
    (by norm_num)
  have hgenF_ae : (fun x ↦ -(D.genApply F) x) =ᵐ[μ] f' :=
    (Lp.coeFn_neg (D.genApply F)).mono fun x hx ↦ by
      have hneg := D.neg_genApply_poissonSol hdec hf.to_two
      dsimp only [f', F] at hneg hx ⊢; rw [← hneg]; exact hx.symm
  have hgenG_ae : (fun x ↦ -(D.genApply G) x) =ᵐ[μ] g' :=
    (Lp.coeFn_neg (D.genApply G)).mono fun x hx ↦ by
      have hneg := D.neg_genApply_poissonSol hdec hg.to_two
      dsimp only [g', G] at hneg hx ⊢; rw [← hneg]; exact hx.symm
  let w₁ : ℝ → ℝ := derivWithin w (Icc 0 1)
  have hw₁_cont := continuousOn_derivWithin_Icc hw
  obtain ⟨M₀, hM₀, hw₀_bdd⟩ := exists_nonneg_bound_Icc hw.continuousOn
  obtain ⟨M₁, hM₁, hw₁_bdd⟩ := exists_nonneg_bound_Icc hw₁_cont
  let b_I : ℝ≥0 → Ω → ℝ := fun u ω ↦
    T⁻¹ * w 0 * f' (D.traj u ω) +
      (T ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(u : ℝ), w₁ (clampUnit (((u : ℝ) - s) / T)) *
        f' (D.traj s.toNNReal ω)
  let K_w : ℝ≥0 × ℝ → ℝ := fun q ↦ w₁ (clampUnit (((q.1 : ℝ) - q.2) / T))
  have hK_cont : Continuous K_w := (continuous_comp_clampUnit hw₁_cont).comp
    (((NNReal.continuous_coe.comp continuous_fst).sub continuous_snd).div_const T)
  have hb_I_pred : IsStronglyPredictable ℱ b_I :=
    ((isStronglyPredictable_traj_comp D hf'_meas).const_mul (T⁻¹ * w 0)).add
      ((isStronglyPredictable_intervalIntegral_kernel hK_cont.measurable
        (isStronglyPredictable_traj_comp D hf'_meas)).const_mul (T ^ 2)⁻¹)
  let I_proc : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ u in Ioc 0 t, b_I u ω ∂nnvolume
  have hI_pred : IsStronglyPredictable ℱ I_proc := isStronglyPredictable_integral_Ioc hb_I_pred
  have hb_I_int_all :
      ∀ᵐ ω ∂P, ∀ U : ℝ≥0, IntegrableOn (fun u ↦ b_I u ω) (Ioc 0 U) nnvolume := by
    have hnat (n : ℕ) :
        ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ b_I u ω) (Ioc 0 (n : ℝ≥0)) nnvolume := by
      filter_upwards [(integrable_prod_traj_comp D (n : ℝ≥0) hf'_meas
        (hf'_L2.integrable one_le_two)).prod_left_ae,
        ae_integrableOn_traj_Icc D hf'_meas one_le_two hf'_L2 (n : ℝ)] with ω hω_nn hω_r
      have h_f_nn : IntegrableOn (fun u ↦ f' (D.traj u ω)) (Ioc 0 (n : ℝ≥0)) nnvolume := by
        simpa only [IntegrableOn, timeMeasure_eq_nnvolume_restrict] using hω_nn
      let C_n : ℝ := (T ^ 2)⁻¹ * M₁ * ∫ s in Ioc (0 : ℝ) (n : ℝ), |f' (D.traj s.toNNReal ω)|
      have hm_j : AEStronglyMeasurable
          (fun u : ℝ≥0 ↦ (T ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(u : ℝ),
            w₁ (clampUnit (((u : ℝ) - s) / T)) * f' (D.traj s.toNNReal ω))
          (nnvolume.restrict (Ioc 0 (n : ℝ≥0))) :=
        ((((isStronglyPredictable_intervalIntegral_kernel hK_cont.measurable
          (isStronglyPredictable_traj_comp D hf'_meas)).const_mul (T ^ 2)⁻¹).mono
            ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      have hJ_int : IntegrableOn
          (fun u : ℝ≥0 ↦ (T ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(u : ℝ),
            w₁ (clampUnit (((u : ℝ) - s) / T)) * f' (D.traj s.toNNReal ω))
          (Ioc 0 (n : ℝ≥0)) nnvolume := by
        refine (integrableOn_const (by simp : nnvolume (Ioc (0 : ℝ≥0) (n : ℝ≥0)) ≠ ∞)
          (C := C_n)).mono' hm_j ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg T))]
        have h_n_ioc :
            IntegrableOn (fun s ↦ |f' (D.traj s.toNNReal ω)|) (Ioc 0 (n : ℝ)) volume := by
          simpa only [IntegrableOn, Real.norm_eq_abs, restrict_Ioc_eq_restrict_Icc] using hω_r.norm
        have hnorm : ‖∫ s in Ioc (0 : ℝ) (u : ℝ),
            w₁ (clampUnit (((u : ℝ) - s) / T)) * f' (D.traj s.toNNReal ω)‖ ≤
            ∫ s in Ioc (0 : ℝ) (u : ℝ), M₁ * |f' (D.traj s.toNNReal ω)| :=
          norm_integral_le_of_norm_le ((h_n_ioc.mono_set (Ioc_subset_Ioc_right
            (by exact_mod_cast hu.2))).const_mul M₁) (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hw₁_bdd _) (abs_nonneg _))
        rw [Real.norm_eq_abs, integral_const_mul,
          ← intervalIntegral.integral_of_le u.coe_nonneg] at hnorm
        have hmono : ∫ s in Ioc (0 : ℝ) (u : ℝ), |f' (D.traj s.toNNReal ω)| ≤
            ∫ s in Ioc (0 : ℝ) (n : ℝ), |f' (D.traj s.toNNReal ω)| :=
          setIntegral_mono_set h_n_ioc (.of_forall fun _ ↦ abs_nonneg _)
            (.of_forall (Ioc_subset_Ioc_right (by exact_mod_cast hu.2)))
        exact (mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hmono hM₁))
          (inv_nonneg.mpr (sq_nonneg T))).trans_eq (mul_assoc _ _ _).symm
      exact (h_f_nn.const_mul (T⁻¹ * w 0)).add hJ_int
    filter_upwards [ae_all_iff.mpr hnat] with ω hω U
    obtain ⟨n, hn⟩ := exists_nat_ge U; exact (hω n).mono_set (Ioc_subset_Ioc_right hn)
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I_proc t ω) :=
    hb_I_int_all.mono fun ω hω ↦ continuous_integral_Ioc_of_forall_integrable hω
  obtain ⟨Y_F, hYF_mod, hYF_ito⟩ := D.exists_ito_modification F
  obtain ⟨Y_G, hYG_mod, hYG_ito⟩ := D.exists_ito_modification G
  let dG : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (D.diffGrad G k) (D.traj s ω)
  let dF : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (D.diffGrad F k) (D.traj s ω)
  have hdG_bi := hYG_ito.brownianIntegrable_diff
  have hdF_bi := hYF_ito.brownianIntegrable_diff
  let M_F := indepMultiIto D.isFilteredIndepPreBrownian dF
  let coord := D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
  have hI_cut_bi (k : κ) :
      BrownianIntegrable ℱ P
        (fun t ω ↦ (if (t : ℝ) ≤ T then I_proc t ω else 0) * dG k t ω) := by
    have h1_r := ae_integrableOn_traj_Icc D hf'_meas one_le_two hf'_L2 T
    refine brownianIntegrable_cutoff_mul_diffGrad D G hchiG (isStronglyPredictable_ite_le hI_pred T)
      (C := M₀ ^ 4 * ∫ x, (f' x) ^ 4 ∂μ) (fun t ht ↦ ?_) k
    have hsm : StronglyMeasurable (I_proc t) := (hI_pred.stronglyAdapted t).mono (ℱ.le t)
    let J_t : Ω → ℝ := fun ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), w (((t : ℝ) - s) / T) * f' (D.traj s.toNNReal ω)
    have hae_J : J_t =ᵐ[P] fun ω ↦ T * I_proc t ω := by
      filter_upwards [h1_r] with ω hω_f
      have hI_eq_conv : I_proc t ω = T⁻¹ * J_t ω := by
        dsimp only [I_proc, b_I, J_t]
        simpa only [Real.toNNReal_coe] using integral_Ioc_kernel_eq_conv hw hT hω_f ht
      rw [hI_eq_conv, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    obtain ⟨hJ_mem, hJ_le⟩ := memLp_four_conv_traj_le D hf'_meas
      (hf.memLp.ae_eq hf.to_two.memLp.coeFn_toLp.symm) (t := t)
      (ker := fun s ↦ w (((t : ℝ) - s) / T)) hM₀
      (fun s hs ↦ clampUnit_sub_div_eq hT hs.1.le hs.2 ht ▸ hw₀_bdd _)
      ((hsm.const_mul T).aestronglyMeasurable.congr hae_J.symm)
    have hae_I : I_proc t =ᵐ[P] fun ω ↦ T⁻¹ * J_t ω := hae_J.mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
    have hae_I4 : (fun ω ↦ (I_proc t ω) ^ 4) =ᵐ[P] fun ω ↦ (T⁻¹) ^ 4 * (J_t ω) ^ 4 :=
      hae_I.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, mul_pow]
    refine ⟨(hJ_mem.const_mul T⁻¹).ae_eq hae_I.symm, ?_⟩
    rw [integral_congr_ae hae_I4, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hJ_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.coe_nonneg ht 4) (pow_nonneg hM₀ 4))
      (integral_nonneg fun x ↦ by positivity))) (by positivity)).trans_eq (by
      calc (T⁻¹) ^ 4 * (M₀ ^ 4 * T ^ 4 * ∫ x, (f' x) ^ 4 ∂μ)
          = (T⁻¹ * T) ^ 4 * (M₀ ^ 4 * ∫ x, (f' x) ^ 4 ∂μ) := by ring
        _ = M₀ ^ 4 * ∫ x, (f' x) ^ 4 ∂μ := by rw [inv_mul_cancel₀ hT.ne', one_pow, one_mul])
  have hYG_eq_all : ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      Y_G t ω = Y_G 0 ω + multiLocalItoIntegral D.isFilteredIndepPreBrownian dG t ω +
        ∫ s in Iic t, (D.genApply G) (D.traj s ω) ∂nnvolume := by
    simpa only [← D.genApply_def] using ae_forall_le_ito_process_eq D hYG_ito T₀
  have hYF_eq_all : ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      Y_F t ω = Y_F 0 ω + multiLocalItoIntegral D.isFilteredIndepPreBrownian dF t ω +
        ∫ s in Iic t, (D.genApply F) (D.traj s ω) ∂nnvolume := by
    simpa only [← D.genApply_def] using ae_forall_le_ito_process_eq D hYF_ito T₀
  have hYG_drift_ic :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (D.genApply G) (D.traj s ω)) (Iic T₀) nnvolume := by
    filter_upwards [hYG_ito.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn]
      with ω hω
    simpa only [IntegrableOn, ← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, bot_eq_zero,
      ← D.genApply_def] using hω T₀
  have hI_drift_ic : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b_I s ω) (Iic T₀) nnvolume :=
    hb_I_int_all.mono fun ω hω ↦ by
      simpa only [IntegrableOn, ← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, bot_eq_zero]
        using hω T₀
  have hI_proc_all : ∀ᵐ ω ∂P, ∀ t ≤ T₀, I_proc t ω = I_proc 0 ω +
      multiLocalItoIntegral D.isFilteredIndepPreBrownian (fun _ _ _ ↦ 0) t ω +
      ∫ s in Iic t, b_I s ω ∂nnvolume := by
    have hM0_forall : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        multiLocalItoIntegral D.isFilteredIndepPreBrownian (fun _ _ _ ↦ 0) t ω = 0 := by
      filter_upwards [ae_all_iff.mpr fun k ↦
        (coord k).localItoIntegral_zero_indist (D.ae_continuous_W k)] with ω hω t
      simp only [multiLocalItoIntegral_apply]; exact Finset.sum_eq_zero fun k _ ↦ hω k t
    filter_upwards [hM0_forall] with ω hω t _
    rw [show I_proc 0 ω = 0 by simp [I_proc], hω t, zero_add, zero_add, integral_Iic_eq_Ioc]
  have hlim1 := D.isFilteredIndepPreBrownian.tendstoInMeasure_dyadic_riemannIto_multiLocal
    D.ae_continuous_W (fun t ↦ (hI_pred.stronglyAdapted t).measurable) hI_cont
    (fun t ↦ (hYG_ito.isStronglyPredictable_X.stronglyAdapted t).measurable)
    (fun k ↦ (hdG_bi k).locallyBrownianIntegrable) hYG_drift_ic hYG_eq_all
  have hzero_pred : IsStronglyPredictable ℱ (fun _ (_ : Ω) ↦ (0 : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_zero)
      (fun _ ↦ continuous_const)
  have hlim2 := D.isFilteredIndepPreBrownian.tendstoInMeasure_dyadic_riemannIto_multiLocal
    D.ae_continuous_W (fun t ↦ (hYG_ito.isStronglyPredictable_X.stronglyAdapted t).measurable)
    hYG_ito.ae_continuous_X (fun t ↦ (hI_pred.stronglyAdapted t).measurable)
    (fun _ ↦ ⟨hzero_pred, .of_forall fun _ _ ↦ MemLp.zero⟩) hI_drift_ic hI_proc_all
  have hlim3 := tendstoInMeasure_zero_cross_variation D
    hYG_ito.isStronglyPredictable_X.stronglyAdapted hYG_ito.ae_continuous_X
    hI_pred.stronglyAdapted (hb_I_int_all.mono fun _ hω ↦ hω T₀) (.of_forall fun _ _ _ ↦ rfl)
  have hM0_zero_lim :
      multiLocalItoIntegral D.isFilteredIndepPreBrownian
        (fun k s ω' ↦ predictableLeftSample Y_G s ω' * 0) T₀ =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr fun k ↦
      (coord k).localItoIntegral_zero_indist (D.ae_continuous_W k)] with ω hω
    simp only [multiLocalItoIntegral_apply, mul_zero, Pi.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ hω k T₀
  have hsum123 := tendstoInMeasure_add_real (tendstoInMeasure_add_real hlim1
    (hlim2.congr_right (hM0_zero_lim.mono fun ω hω ↦ by simp only [hω]; rfl))) hlim3
  let pt (m k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * T₀) / (2 ^ m : ℝ≥0)
  have htel_eq (m : ℕ) (ω : Ω) :
      (∑ k ∈ Finset.range (2 ^ m),
        I_proc (pt m k) ω * (Y_G (pt m (k + 1)) ω - Y_G (pt m k) ω)) +
      (∑ k ∈ Finset.range (2 ^ m),
        Y_G (pt m k) ω * (I_proc (pt m (k + 1)) ω - I_proc (pt m k) ω)) +
      (∑ k ∈ Finset.range (2 ^ m),
        (Y_G (pt m (k + 1)) ω - Y_G (pt m k) ω) *
          (I_proc (pt m (k + 1)) ω - I_proc (pt m k) ω)) = Y_G T₀ ω * I_proc T₀ ω := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt (k : ℕ) :
        I_proc (pt m k) ω * (Y_G (pt m (k + 1)) ω - Y_G (pt m k) ω) +
          Y_G (pt m k) ω * (I_proc (pt m (k + 1)) ω - I_proc (pt m k) ω) +
          (Y_G (pt m (k + 1)) ω - Y_G (pt m k) ω) *
            (I_proc (pt m (k + 1)) ω - I_proc (pt m k) ω) =
        Y_G (pt m (k + 1)) ω * I_proc (pt m (k + 1)) ω -
          Y_G (pt m k) ω * I_proc (pt m k) ω := by ring
    simp_rw [hpt, Finset.sum_range_sub (fun k ↦ Y_G (pt m k) ω * I_proc (pt m k) ω)]
    have h2m : pt m (2 ^ m) = T₀ := by
      dsimp only [pt]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
    rw [show pt m 0 = 0 by simp [pt], h2m, show I_proc 0 ω = 0 by simp [I_proc], mul_zero,
      sub_zero]
  have hibp_raw := tendstoInMeasure_ae_unique
    (hsum123.congr_left (fun m ↦ .of_forall fun ω ↦ htel_eq m ω))
    (tendstoInMeasure_of_tendsto_ae (fun _ ↦
      (((hYG_ito.isStronglyPredictable_X.stronglyAdapted T₀).mono (ℱ.le T₀)).mul
        ((hI_pred.stronglyAdapted T₀).mono (ℱ.le T₀))).aestronglyMeasurable)
      (.of_forall fun _ ↦ tendsto_const_nhds))
  have hstoch_match :
      multiLocalItoIntegral D.isFilteredIndepPreBrownian
          (fun k s ω' ↦ predictableLeftSample I_proc s ω' * dG k s ω') T₀ =ᵐ[P]
        indepMultiIto D.isFilteredIndepPreBrownian
          (fun k t ω' ↦ (if (t : ℝ) ≤ T then I_proc t ω' else 0) * dG k t ω') T₀ := by
    have hI_pls_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ predictableLeftSample I_proc t ω) :=
      hI_cont.mono fun ω hcω ↦ by
        simpa only [show (fun t ↦ predictableLeftSample I_proc t ω) = fun t ↦ I_proc t ω from
          funext (predictableLeftSample_eq_of_continuous hcω)] using hcω
    have hcoord (k : κ) :
        (coord k).localItoIntegral
            (fun s ω' ↦ predictableLeftSample I_proc s ω' * dG k s ω') T₀ =ᵐ[P]
          (coord k).itoIntegral
            (fun t ω' ↦ (if (t : ℝ) ≤ T then I_proc t ω' else 0) * dG k t ω') T₀ := by
      have hloc_k := (hdG_bi k).locallyBrownianIntegrable.mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample hI_pred.stronglyAdapted) hI_pls_cont
      filter_upwards [(coord k).localItoIntegral_eq_itoIntegral_on_event_ae
        (D.ae_continuous_W k) hloc_k (hI_cut_bi k) T₀, hI_cont] with ω' hω_ev hcω'
      refine hω_ev fun s hs ↦ ?_
      rw [predictableLeftSample_eq_of_continuous hcω' s]
      simp only [(Real.le_toNNReal_iff_coe_le hT.le).mp hs.2, ↓reduceIte]; rfl
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hω k
  have hYG_prod := ae_eq_prod_of_forall_ae_eq D
    (hYG_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
    (show Measurable (Function.uncurry fun t ω ↦ Gf (D.traj t ω)) from
      hGf_meas.comp D.measurable_uncurry_traj) hYG_mod
  have hYF_prod := ae_eq_prod_of_forall_ae_eq D
    (hYF_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
    (show Measurable (Function.uncurry fun t ω ↦ Ff (D.traj t ω)) from
      hFf_meas.comp D.measurable_uncurry_traj) hYF_mod
  have hae_good : ∀ᵐ ω' ∂P,
      (∀ s ≤ T₀, Y_F s ω' = Y_F 0 ω' + M_F s ω' +
        ∫ r in Iic s, (D.genApply F) (D.traj r ω') ∂nnvolume) ∧
      (∀ᵐ r : ℝ ∂volume, (D.genApply F) (D.traj r.toNNReal ω') = -f' (D.traj r.toNNReal ω')) ∧
      (Y_F 0 ω' = Ff (D.traj 0 ω')) ∧
      IntegrableOn (fun r ↦ f' (D.traj r.toNNReal ω')) (Icc 0 T) volume ∧
      Continuous (fun r : ℝ≥0 ↦ Y_F r ω') ∧
      Continuous (fun r : ℝ≥0 ↦ M_F r ω') ∧
      (∀ᵐ r ∂(volume.restrict (Ioc 0 T)), Y_F r.toNNReal ω' = Ff (D.traj r.toNNReal ω')) := by
    have hgen_neg : (fun x ↦ (D.genApply F) x) =ᵐ[μ] fun x ↦ -f' x :=
      hgenF_ae.mono fun x hx ↦ by dsimp only at hx ⊢; linarith
    filter_upwards [hYF_eq_all,
      D.isFilteredIndepPreBrownian.multiLocalItoIntegral_eq_indepMultiIto_indist
        D.ae_continuous_W hdF_bi,
      D.ae_ae_traj_eq_of_ae_eq hgen_neg, hYF_mod 0,
      ae_integrableOn_traj_Icc D hf'_meas one_le_two hf'_L2 T, hYF_ito.ae_continuous_X,
      D.isFilteredIndepPreBrownian.ae_continuous_indepMultiIto D.ae_continuous_W hdF_bi,
      hYF_prod.2 T] with ω' h1 h1_ind h2 h3 h4 h5 h6 h7
    exact ⟨fun s hs ↦ by have hs1 := h1 s hs; rwa [show multiLocalItoIntegral
      D.isFilteredIndepPreBrownian dF s ω' = M_F s ω' from h1_ind s] at hs1,
      h2, h3, h4, h5, h6, h7⟩
  have hI_formula : ∀ S' : ℝ≥0,
      Function.uncurry (fun (t : ℝ≥0) (ω' : Ω) ↦ if (t : ℝ) ≤ T then I_proc t ω' else 0) =ᵐ[
        (timeMeasure S').prod P]
      Function.uncurry (fun (t : ℝ≥0) (ω' : Ω) ↦ if (t : ℝ) ≤ T then
        T⁻¹ * (w ((t : ℝ) / T) * Ff (D.traj 0 ω') - w 0 * Ff (D.traj t ω')) -
          (T ^ 2)⁻¹ * (∫ s in (0 : ℝ)..(t : ℝ),
            w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω')) +
          T⁻¹ * heMartingaleInnerCont D hdec hf w T t ω' else 0) := by
    intro S'
    filter_upwards [hYF_prod.1 S', ae_prod_timeMeasure_lift D S' hae_good]
      with ⟨t, ω'⟩ hYF_pt ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only [Function.uncurry]; by_cases ht : (t : ℝ) ≤ T <;> simp only [ht, ↓reduceIte]
    exact it_ito_rewrite_of_good D hdec hf hw hT (b_I := b_I) (I_proc := I_proc)
      (fun _ ↦ rfl) (fun _ ↦ rfl) h1 h2 h3 h4 h5 h6 h7 ht hYF_pt
  have hI_at_T₀ : ∀ᵐ ω' ∂P, I_proc T₀ ω' =
      T⁻¹ * (w 1 * Ff (D.traj 0 ω') - w 0 * Ff (D.traj T₀ ω')) -
        (T ^ 2)⁻¹ * (∫ s in (0 : ℝ)..T, w₁ ((T - s) / T) * Ff (D.traj s.toNNReal ω')) +
        T⁻¹ * heMartingaleInner D hdec hf w T T₀ ω' := by
    filter_upwards [hae_good, hYF_mod T₀,
      heMartingaleInnerCont_ae_eq_heMartingaleInner D hdec hf hw hT hT₀_coe.le]
      with ω' ⟨h1, h2, h3, h4, h5, h6, h7⟩ hYF_T hN_eq
    have hrew := it_ito_rewrite_of_good D hdec hf hw hT (b_I := b_I) (I_proc := I_proc)
      (fun _ ↦ rfl) (fun _ ↦ rfl) h1 h2 h3 h4 h5 h6 h7 hT₀_coe.le hYF_T
    rwa [hT₀_coe, div_self hT.ne', hN_eq] at hrew
  have h_ito_split :
      indepMultiIto D.isFilteredIndepPreBrownian
          (fun k t ω' ↦ (if (t : ℝ) ≤ T then I_proc t ω' else 0) * dG k t ω') T₀ =ᵐ[P]
        fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω -
          T⁻¹ * indepMultiIto D.isFilteredIndepPreBrownian
            (fun k t ω' ↦ (if (t : ℝ) ≤ T then
              w 0 * Ff (D.traj t ω') - w ((t : ℝ) / T) * Ff (D.traj 0 ω') else 0) *
              dG k t ω') T₀ ω -
          (T ^ 2)⁻¹ * indepMultiIto D.isFilteredIndepPreBrownian
            (fun k t ω' ↦ (if (t : ℝ) ≤ T then
              ∫ s in (0 : ℝ)..(t : ℝ),
                w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω') else 0) *
              dG k t ω') T₀ ω := by
    let H_M : κ → ℝ≥0 → Ω → ℝ := fun k t ω' ↦
      (if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω' else 0) * dG k t ω'
    let H_A : κ → ℝ≥0 → Ω → ℝ := fun k t ω' ↦
      (if (t : ℝ) ≤ T then w 0 * Ff (D.traj t ω') - w ((t : ℝ) / T) * Ff (D.traj 0 ω') else 0) *
        dG k t ω'
    let H_B : κ → ℝ≥0 → Ω → ℝ := fun k t ω' ↦
      (if (t : ℝ) ≤ T then
        ∫ s in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω') else 0) *
        dG k t ω'
    have hHM_bi := brownianIntegrable_heMartingaleTerm D hdec hf hg hchiF hchiG hw hT
    have hHA_bi := brownianIntegrable_heRemA D hdec hf hg hF_L4 hchiG hw.continuousOn hT
    have hHB_bi := brownianIntegrable_heRemB D hdec hf hg hF_L4 hchiG hw hT
    let K_comb : κ → ℝ≥0 → Ω → ℝ := fun k t ω' ↦
      T⁻¹ * H_M k t ω' - T⁻¹ * H_A k t ω' - (T ^ 2)⁻¹ * H_B k t ω'
    have hK_bi (k : κ) : BrownianIntegrable ℱ P (K_comb k) :=
      ((hHM_bi k).const_mul T⁻¹).sub ((hHA_bi k).const_mul T⁻¹) |>.sub
        ((hHB_bi k).const_mul (T ^ 2)⁻¹)
    have hcongr := indepMultiIto_congr_ae_eq D hI_cut_bi
      (fun k ↦ (hK_bi k).isStronglyPredictable) (fun k S' ↦ by
        filter_upwards [hI_formula S'] with ⟨t, ω'⟩ htI
        dsimp only [Function.uncurry] at htI
        change (if (t : ℝ) ≤ T then I_proc t ω' else 0) * dG k t ω' = K_comb k t ω'
        rw [htI]; dsimp only [K_comb, H_M, H_A, H_B]
        by_cases ht : (t : ℝ) ≤ T <;> simp only [ht, ↓reduceIte] <;> ring) T₀
    have hsub1 := indepMultiIto_sub_ae_eq D
      (H := fun k t ω' ↦ T⁻¹ * H_M k t ω' - T⁻¹ * H_A k t ω')
      (K := fun k t ω' ↦ (T ^ 2)⁻¹ * H_B k t ω')
      (fun k ↦ ((hHM_bi k).const_mul T⁻¹).sub ((hHA_bi k).const_mul T⁻¹))
      (fun k ↦ (hHB_bi k).const_mul (T ^ 2)⁻¹) T₀
    have hsub2 := indepMultiIto_sub_ae_eq D
      (H := fun k t ω' ↦ T⁻¹ * H_M k t ω') (K := fun k t ω' ↦ T⁻¹ * H_A k t ω')
      (fun k ↦ (hHM_bi k).const_mul T⁻¹) (fun k ↦ (hHA_bi k).const_mul T⁻¹) T₀
    filter_upwards [hcongr, hsub1, hsub2, indepMultiIto_const_mul_ae_eq D T⁻¹ hHM_bi T₀,
      indepMultiIto_const_mul_ae_eq D T⁻¹ hHA_bi T₀,
      indepMultiIto_const_mul_ae_eq D (T ^ 2)⁻¹ hHB_bi T₀] with ω h1 h2 h3 ha1 ha2 ha3
    rw [h1]; dsimp only [K_comb]; rw [h2, h3, ha1, ha2, ha3, heMartingaleTerm_apply]
  have h_heSingle_eq : ∀ᵐ ω ∂P,
      ∫ s in Iic T₀, I_proc s ω * (D.genApply G) (D.traj s ω) ∂nnvolume =
        -heSingle D w f g T ω := by
    have hgen_negG : (fun x ↦ (D.genApply G) x) =ᵐ[μ] fun x ↦ -g' x :=
      hgenG_ae.mono fun x hx ↦ by dsimp only at hx ⊢; linarith
    filter_upwards [D.ae_ae_traj_eq_of_ae_eq hgen_negG,
      D.ae_ae_traj_eq_of_ae_eq hf.to_two.memLp.coeFn_toLp.symm,
      D.ae_ae_traj_eq_of_ae_eq hg.to_two.memLp.coeFn_toLp.symm,
      ae_integrableOn_traj_Icc D hf'_meas one_le_two hf'_L2 T]
      with ω hω_genG hω_f hω_g hω_f_int
    rw [integral_Iic_eq_Ioc, ← intervalIntegral_toNNReal_eq_nnvolume
        (fun s ↦ I_proc s ω * (D.genApply G) (D.traj s ω)) hT.le]
    have h1 : ∫ t in (0 : ℝ)..T, I_proc t.toNNReal ω * (D.genApply G) (D.traj t.toNNReal ω) =
        ∫ t in (0 : ℝ)..T,
          (T⁻¹ * ∫ s in (0 : ℝ)..t, w ((t - s) / T) * f' (D.traj s.toNNReal ω)) *
            (-g' (D.traj t.toNNReal ω)) := by
      refine intervalIntegral.integral_congr_ae (hω_genG.mono fun t ht_gen ht ↦ ?_)
      rw [uIoc_of_le hT.le] at ht
      have hI_eq_conv : I_proc t.toNNReal ω =
          T⁻¹ * ∫ s in (0 : ℝ)..t, w ((t - s) / T) * f' (D.traj s.toNNReal ω) := by
        dsimp only [I_proc, b_I]
        simpa only [Real.toNNReal_coe, Real.coe_toNNReal t ht.1.le] using
          integral_Ioc_kernel_eq_conv hw hT hω_f_int (t := t.toNNReal)
            (by rw [Real.coe_toNNReal t ht.1.le]; exact ht.2)
      rw [hI_eq_conv, ht_gen]
    have h2 : (∫ t in (0 : ℝ)..T,
          (T⁻¹ * ∫ s in (0 : ℝ)..t, w ((t - s) / T) * f' (D.traj s.toNNReal ω)) *
            (-g' (D.traj t.toNNReal ω))) = -heSingle D w f g T ω := by
      have hrw (t : ℝ) :
          (T⁻¹ * ∫ s in (0 : ℝ)..t, w ((t - s) / T) * f' (D.traj s.toNNReal ω)) *
            (-g' (D.traj t.toNNReal ω)) =
          -(T⁻¹ * ∫ s in (0 : ℝ)..t,
            w ((t - s) / T) * f' (D.traj s.toNNReal ω) * g' (D.traj t.toNNReal ω)) := by
        rw [mul_neg, mul_assoc, ← intervalIntegral.integral_mul_const]
      simp_rw [hrw, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        heSingle_apply]
      congr 2
      refine intervalIntegral.integral_congr_ae (hω_g.mono fun t ht_g _ ↦
        intervalIntegral.integral_congr_ae (hω_f.mono fun s ht_f _ ↦ by rw [ht_f, ht_g]))
    exact h1.trans h2
  have h_driftI_eq : ∀ᵐ ω ∂P,
      ∫ s in Iic T₀, Y_G s ω * b_I s ω ∂nnvolume =
        T⁻¹ * heStaticTerm D hdec hf hg w T ω +
          (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, Gf (D.traj t.toNNReal ω) *
            ∫ s in (0 : ℝ)..t, w₁ ((t - s) / T) * f' (D.traj s.toNNReal ω) := by
    have hGf_L2 : MemLp Gf 2 μ := Lp.memLp (G : Lp ℝ 2 μ)
    filter_upwards [hYG_prod.2 T, ae_integrableOn_traj_Icc D hf'_meas one_le_two hf'_L2 T,
      ae_integrableOn_traj_Icc D hGf_meas one_le_two hGf_L2 T,
      ae_integrableOn_traj_Icc D (hGf_meas.mul hf'_meas) le_rfl
        (memLp_one_iff_integrable.mpr (hGf_L2.integrable_mul hf'_L2)) T]
      with ω hYG_ae hω_f hω_G hω_Gf
    rw [integral_Iic_eq_Ioc, ← intervalIntegral_toNNReal_eq_nnvolume
        (fun s ↦ Y_G s ω * b_I s ω) hT.le, intervalIntegral.integral_of_le hT.le]
    have hcongr :
        ∫ t in Ioc (0 : ℝ) T, Y_G t.toNNReal ω * b_I t.toNNReal ω =
          ∫ t in Ioc (0 : ℝ) T,
            (T⁻¹ * w 0 * (Gf (D.traj t.toNNReal ω) * f' (D.traj t.toNNReal ω)) +
              (T ^ 2)⁻¹ * (Gf (D.traj t.toNNReal ω) *
                ∫ s in (0 : ℝ)..t, w₁ ((t - s) / T) * f' (D.traj s.toNNReal ω))) := by
      refine setIntegral_congr_ae measurableSet_Ioc
        (((ae_restrict_iff' measurableSet_Ioc).mp hYG_ae).mono fun t ht_YG ht ↦ ?_)
      rw [ht_YG ht]; dsimp only [b_I]; rw [Real.coe_toNNReal t ht.1.le]
      have hconv_in : ∫ s in (0 : ℝ)..t, w₁ (clampUnit ((t - s) / T)) * f' (D.traj s.toNNReal ω) =
          ∫ s in (0 : ℝ)..t, w₁ ((t - s) / T) * f' (D.traj s.toNNReal ω) := by
        refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le ht.1.le] at hs; rw [clampUnit_sub_div_eq hT hs.1.le hs.2 ht.2]
      rw [hconv_in]; ring
    have hiiv1 : IntervalIntegrable
        (fun t ↦ T⁻¹ * w 0 * (Gf (D.traj t.toNNReal ω) * f' (D.traj t.toNNReal ω))) volume 0 T :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hω_Gf).const_mul _
    have hconv_cont := continuousOn_conv_Icc hw₁_cont hT hω_f
    have hiiv2 : IntervalIntegrable
        (fun t ↦ (T ^ 2)⁻¹ * (Gf (D.traj t.toNNReal ω) *
          ∫ s in (0 : ℝ)..t, w₁ ((t - s) / T) * f' (D.traj s.toNNReal ω))) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      obtain ⟨C_c, hC_c⟩ := isCompact_Icc.exists_bound_of_continuousOn hconv_cont
      have hG_sm : AEStronglyMeasurable (fun t : ℝ ↦ Gf (D.traj t.toNNReal ω))
          (volume.restrict (Icc 0 T)) :=
        (hGf_meas.comp (D.measurable_uncurry_traj.comp
          (measurable_real_toNNReal.prodMk measurable_const))).aestronglyMeasurable
      refine (Integrable.mono' (hω_G.norm.const_mul (max C_c 0))
        (hG_sm.mul (hconv_cont.aestronglyMeasurable measurableSet_Icc)) ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max C_c 0)]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _ ▸ hC_c t ht).trans (le_max_left _ _)) (abs_nonneg _)
    rw [hcongr, ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_add hiiv1 hiiv2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, heStaticTerm_apply]
    ring
  filter_upwards [hibp_raw, hstoch_match, hYG_mod T₀, hI_at_T₀, h_ito_split,
    h_heSingle_eq, h_driftI_eq]
    with ω h_ibp h_sm h_YG h_IT h_isplit h_heS h_dI
  rw [h_sm, h_isplit, h_heS, h_dI, h_YG, h_IT] at h_ibp
  dsimp only [Ff, Gf, f', w₁, T₀] at h_ibp
  simp only [Pi.zero_apply, mul_add, mul_sub] at h_ibp
  have hcomm1 : ∀ a b : ℝ, a * (T⁻¹ * b) = T⁻¹ * (a * b) := fun _ _ ↦ by ring
  have hcomm2 : ∀ a b : ℝ, a * ((T ^ 2)⁻¹ * b) = (T ^ 2)⁻¹ * (a * b) := fun _ _ ↦ by ring
  simp only [hcomm1, hcomm2] at h_ibp
  rw [heNonMartingale_apply, heRemA_apply, heRemB_apply]
  simp only [mul_add, mul_sub]
  linarith [h_ibp]

end IntegrationByParts

end Papers.arxiv_2410_00278

end
end
