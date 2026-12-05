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

public import Papers.arxiv_2410_00278.GeneralWeightsApprox

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance

/-!
# Unbounded-Variance Regime for General Lag Weights (Corollary A.4 and Remark C.1)

Building on `GeneralWeightsApprox` (Corollary A.3), this module formalizes the infinite-variance
regime for general measurable lag weights in `arXiv:2410.00278v1` (*Neural network approaches for
variance reduction in fluctuation formulas* by G. A. Pavliotis, R. Spacek, G. Stoltz, and U. Vaes)
under standard Lean axioms:

1. **Corollary A.4 (`\label{corollary:unbounded_variance}`)**:
   Divergence $\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) = +\infty$
   when $w \ge 0$ is continuous at $0$, $\mathrm{ess\,sup}_{\theta \in (0, 1]} \theta w(1 - \theta)
   < \infty$, $\zeta_w = \infty$, and $\rho(f, f), \rho(g, g) > 0$, unified in
   $\mathbb{R}_{\ge 0}^\infty$ with the finite-$\zeta_w$ limit.
2. **Remark C.1 (`main.tex:2467`)**:
   Verification that `unbiasedLagWeight` ($w(x) = (1 - x)^{-1}$) satisfies $\zeta_w = \infty$ and
   the essential-supremum bound, yielding diverging variance as $T \to \infty$.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Appendix A (`\label{corollary:unbounded_variance}`,
  lines 2168–2290) and Appendix C (Remark C.1, line 2467).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Corollary A.4 (`\label{corollary:unbounded_variance}`) and Remark C.1 -/

section CorollaryA4

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma ae_one_sub_mul_le_of_essSup {w : ℝ → ℝ} {W_bd : ℝ}
    (hW : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ * w (1 - θ) ≤ W_bd) :
    ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w u ≤ W_bd := by
  let N : Set ℝ := {θ : ℝ | θ ∈ Ioc (0 : ℝ) 1 ∧ ¬ θ * w (1 - θ) ≤ W_bd}
  have hN0 : volume N = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hW] with θ hθ ⟨hm, hnot⟩
    exact hnot (hθ hm)
  have hpre : volume ((fun u : ℝ ↦ 1 - u) ⁻¹' N) = 0 := by
    rw [(Measure.measurePreserving_sub_left volume 1).measure_preimage
      (NullMeasurableSet.of_null hN0), hN0]
  rw [ae_restrict_iff' measurableSet_Ico]
  filter_upwards [compl_mem_ae_iff.mpr hpre] with u hu hmem
  by_contra hnot
  exact hu ⟨⟨sub_pos.mpr hmem.2, sub_le_self 1 hmem.1⟩, by simpa [sub_sub_cancel] using hnot⟩

private lemma integrableOn_one_sub_mul_abs_of_ae_le {v : ℝ → ℝ} {W' : ℝ}
    (hv_m : AEStronglyMeasurable v (volume.restrict (Ico 0 1)))
    (hv_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ v u)
    (hv_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * v u ≤ W') :
    IntegrableOn (fun u ↦ (1 - u) * |v u|) (Ico 0 1) volume := by
  refine (integrableOn_const (C := W') (by simp : volume (Ico (0 : ℝ) 1) ≠ ∞)).mono'
    (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ico).mul
      (continuous_abs.comp_aestronglyMeasurable hv_m)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico, hv_bd] with u hu hle
  rw [abs_of_nonneg (hv_nn u hu),
    Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (hv_nn u hu))]
  exact hle

private lemma heWeightFactorENNReal_trunc_lt_top {w : ℝ → ℝ} {W' : ℝ}
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    (hw_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w u ≤ W')
    {ε : ℝ} (hε : 0 < ε) :
    heWeightFactorENNReal ((Icc (0 : ℝ) (1 - ε)).indicator w) < ⊤ := by
  rw [heWeightFactorENNReal_def]
  have hle : ∫⁻ u in Ico (0 : ℝ) 1,
      ENNReal.ofReal ((1 - u) * ((Icc (0 : ℝ) (1 - ε)).indicator w u) ^ 2) ≤
      ∫⁻ _ in Ico (0 : ℝ) 1, ENNReal.ofReal (W' ^ 2 / ε) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico, hw_bd] with u hu hle
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h : u ∈ Icc (0 : ℝ) (1 - ε)
    · rw [indicator_of_mem h]
      have h1u : ε ≤ 1 - u := by linarith [h.2]
      have h1u_pos : 0 < 1 - u := hε.trans_le h1u
      have hsq : ((1 - u) * w u) ^ 2 ≤ W' ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1u_pos.le (hw_nn u hu)) hle 2
      calc (1 - u) * (w u) ^ 2 = ((1 - u) * w u) ^ 2 / (1 - u) := by
            field_simp [h1u_pos.ne']
        _ ≤ W' ^ 2 / ε := div_le_div₀ (sq_nonneg W') hsq hε h1u
    · rw [indicator_of_notMem h, zero_pow two_ne_zero, mul_zero]
      exact div_nonneg (sq_nonneg W') hε.le
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)

private lemma abs_integral_heSingle_le_of_ae_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {v : ℝ → ℝ} {W' : ℝ} (hW' : 0 ≤ W')
    (hv_m : AEStronglyMeasurable v (volume.restrict (Ico 0 1)))
    (hv_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ v u)
    (hv_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * v u ≤ W')
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    |∫ ω, heSingle D v f g T ω ∂P| ≤
      W' * L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ / lam := by
  have hv_int := integrableOn_one_sub_mul_abs_of_ae_le hv_m hv_nn hv_bd
  rw [integral_heSingle_eq_of_integrableOn_one_sub_mul_abs D hv_m hv_int hf.memLp hg.memLp hT,
    abs_mul, abs_of_nonneg hT.le, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  let c : ℝ → ℝ := fun u ↦ ⟪hf.memLp.toLp f, D.semigroup (u * T).toNNReal (hg.memLp.toLp g)⟫_ℝ
  have hc_cont : Continuous c :=
    continuous_const.inner
      ((Continuous.congr
        (D.semigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply (hg.memLp.toLp g))
        fun t ↦ by
          rw [StronglyContinuousSemigroup.realOperator_def,
            ContractionSemigroup.toStronglyContinuousSemigroup_apply]
          : Continuous fun t : ℝ ↦ D.semigroup t.toNNReal (hg.memLp.toLp g)).comp
        (continuous_id.mul_const T))
  have hc_bd (u : ℝ) (hu : 0 ≤ u) :
      |c u| ≤ L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ * Real.exp (-lam * T * u) := by
    dsimp only [c]
    have hcs := abs_real_inner_le_norm (hf.memLp.toLp f)
      (D.semigroup (u * T).toNNReal (hg.memLp.toLp g))
    have hdec_g := hdec.norm_semigroup_le (u * T).toNNReal hg.toMeanZeroLp
    rw [hg.coe_toMeanZeroLp, Real.coe_toNNReal (u * T) (mul_nonneg hu hT.le)] at hdec_g
    calc |⟪hf.memLp.toLp f, D.semigroup (u * T).toNNReal (hg.memLp.toLp g)⟫_ℝ|
        ≤ ‖hf.memLp.toLp f‖ * (L * Real.exp (-lam * (u * T)) * ‖hg.memLp.toLp g‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hdec_g (norm_nonneg _))
      _ = L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ * Real.exp (-lam * T * u) := by
          rw [show -lam * (u * T) = -lam * T * u by ring]; ring
  have hint_lhs : IntegrableOn (fun u ↦ (1 - u) * v u * c u) (Ioo 0 1) volume := by
    have hdom : IntegrableOn (fun u ↦ W' * (L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
        Real.exp (-lam * T * u))) (Ioo 0 1) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul
        continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
        |>.const_mul _
    refine hdom.mono' ((((continuousOn_const.sub continuousOn_id).aestronglyMeasurable
      measurableSet_Ioo).mul (hv_m.mono_set Ioo_subset_Ico_self)).mul
      hc_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hv_bd] with u hu hle
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le)
      (hv_nn u (Ioo_subset_Ico_self hu)))]
    exact mul_le_mul hle (hc_bd u hu.1.le) (abs_nonneg _) hW'
  have hint_rhs : IntegrableOn (fun u ↦ W' * L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
      Real.exp (-lam * T * u)) (Ioo 0 1) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have hle_int : |∫ u in Ioo (0 : ℝ) 1, (1 - u) * v u * c u| ≤
      W' * L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
        ∫ u in (0 : ℝ)..1, Real.exp (-(lam * T) * u) := by
    calc |∫ u in Ioo (0 : ℝ) 1, (1 - u) * v u * c u|
        ≤ ∫ u in Ioo (0 : ℝ) 1, |(1 - u) * v u * c u| := abs_integral_le_integral_abs
      _ ≤ ∫ u in Ioo (0 : ℝ) 1, W' * L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
            Real.exp (-lam * T * u) := by
          refine integral_mono_ae hint_lhs.abs hint_rhs ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo,
            ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hv_bd] with u hu hle
          rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le)
            (hv_nn u (Ioo_subset_Ico_self hu)))]
          exact (mul_le_mul hle (hc_bd u hu.1.le) (abs_nonneg _) hW').trans_eq (by ring)
      _ = W' * L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
            ∫ u in (0 : ℝ)..1, Real.exp (-(lam * T) * u) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo]
          congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by congr 1; ring
  have hexp_le : ∫ u in (0 : ℝ)..1, Real.exp (-(lam * T) * u) ≤ (lam * T)⁻¹ := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ -(lam * T)⁻¹ * Real.exp (-(lam * T) * x))
          (Real.exp (-(lam * T) * u)) u := fun u _ ↦
      (((Real.hasDerivAt_exp (-(lam * T) * u)).comp u
        ((hasDerivAt_id u).const_mul (-(lam * T)))).const_mul (-(lam * T)⁻¹)).congr_deriv
        (by field_simp [hdec.lam_pos.ne', hT.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hnn : 0 ≤ (lam * T)⁻¹ * Real.exp (-(lam * T)) := by have := hdec.lam_pos; positivity
    linarith
  calc T * |∫ u in Ioo (0 : ℝ) 1, (1 - u) * v u * c u|
      ≤ T * (W' * L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ * (lam * T)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (hle_int.trans ?_) hT.le
        exact mul_le_mul_of_nonneg_left hexp_le (by have := hdec.L_nonneg; positivity)
    _ = W' * L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ / lam := by
        have hTne := hT.ne'; have hlamne := hdec.lam_pos.ne'; field_simp [hTne, hlamne]

private lemma integral_exp_split_le {a ε : ℝ} (ha : 0 < a) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (∫ u in (0 : ℝ)..(1 - ε), ∫ v in (1 - ε)..1, Real.exp (-a * (v - u))) ≤ 1 / a ^ 2 := by
  have h1 : (∫ u in (0 : ℝ)..(1 - ε), Real.exp (a * u)) ≤ Real.exp (a * (1 - ε)) / a := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) (1 - ε),
        HasDerivAt (fun x ↦ a⁻¹ * Real.exp (a * x)) (Real.exp (a * u)) u := fun u _ ↦
      (((Real.hasDerivAt_exp (a * u)).comp u
        ((hasDerivAt_id u).const_mul a)).const_mul a⁻¹).congr_deriv (by field_simp [ha.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero, mul_one, div_eq_inv_mul]
    have hnn : 0 ≤ a⁻¹ := (inv_pos.mpr ha).le
    linarith
  have h2 : (∫ v in (1 - ε)..1, Real.exp (-a * v)) ≤ Real.exp (-a * (1 - ε)) / a := by
    have hd : ∀ v ∈ uIcc (1 - ε) (1 : ℝ),
        HasDerivAt (fun x ↦ -a⁻¹ * Real.exp (-a * x)) (Real.exp (-a * v)) v := fun v _ ↦
      (((Real.hasDerivAt_exp (-a * v)).comp v
        ((hasDerivAt_id v).const_mul (-a))).const_mul (-a⁻¹)).congr_deriv
        (by field_simp [ha.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hnn : 0 ≤ a⁻¹ * Real.exp (-a * 1) := by positivity
    rw [div_eq_inv_mul]; linarith
  have hfac : (∫ u in (0 : ℝ)..(1 - ε), ∫ v in (1 - ε)..1, Real.exp (-a * (v - u))) =
      (∫ u in (0 : ℝ)..(1 - ε), Real.exp (a * u)) * (∫ v in (1 - ε)..1, Real.exp (-a * v)) := by
    have hcongr (u : ℝ) : (∫ v in (1 - ε)..1, Real.exp (-a * (v - u))) =
        Real.exp (a * u) * ∫ v in (1 - ε)..1, Real.exp (-a * v) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by
        rw [← Real.exp_add]; congr 1; ring
    simp_rw [hcongr, intervalIntegral.integral_mul_const]
  rw [hfac]
  calc (∫ u in (0 : ℝ)..(1 - ε), Real.exp (a * u)) * (∫ v in (1 - ε)..1, Real.exp (-a * v))
      ≤ (Real.exp (a * (1 - ε)) / a) * (Real.exp (-a * (1 - ε)) / a) :=
        mul_le_mul h1 h2
          (intervalIntegral.integral_nonneg (by linarith [hε.1]) fun _ _ ↦ Real.exp_nonneg _)
          (by positivity)
    _ = 1 / a ^ 2 := by
        rw [div_mul_div_comm, ← Real.exp_add, show a * (1 - ε) + -a * (1 - ε) = 0 by ring,
          Real.exp_zero, sq]

private lemma abs_integral_heSingle_split_mul_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {w : ℝ → ℝ} {W' : ℝ} (hW' : 0 ≤ W')
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    (hw_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w u ≤ W')
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) {T : ℝ} (hT : 0 < T) :
    let w_ε := (Icc (0 : ℝ) (1 - ε)).indicator w
    let ω_ε := fun u ↦ w u - w_ε u
    |∫ ω, heSingle D w_ε f g T ω * heSingle D ω_ε f g T ω ∂P| ≤
      L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 * (W' ^ 2 / lam4 ^ 2) := by
  intro w_ε ω_ε
  have hwε_m : AEStronglyMeasurable w_ε (volume.restrict (Ico 0 1)) :=
    hw_m.indicator measurableSet_Icc
  have hωε_m : AEStronglyMeasurable ω_ε (volume.restrict (Ico 0 1)) := hw_m.sub hwε_m
  have hwε_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w_ε u := fun u _ ↦
    indicator_nonneg (s := Icc (0 : ℝ) (1 - ε))
      (fun v hv ↦ hw_nn v ⟨hv.1, hv.2.trans_lt (by linarith [hε.1])⟩) u
  have hωε_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ω_ε u := fun u hu ↦ by
    dsimp only [ω_ε, w_ε]
    by_cases h : u ∈ Icc (0 : ℝ) (1 - ε)
    · rw [indicator_of_mem h, sub_self]
    · rw [indicator_of_notMem h, sub_zero]; exact hw_nn u hu
  have hwε_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w_ε u ≤ W' := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hw_bd] with u _ hle
    dsimp only [w_ε]
    by_cases h : u ∈ Icc (0 : ℝ) (1 - ε)
    · rw [indicator_of_mem h]; exact hle
    · rw [indicator_of_notMem h, mul_zero]; exact hW'
  have hωε_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * ω_ε u ≤ W' := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hw_bd] with u _ hle
    dsimp only [ω_ε, w_ε]
    by_cases h : u ∈ Icc (0 : ℝ) (1 - ε)
    · rw [indicator_of_mem h, sub_self, mul_zero]; exact hW'
    · rw [indicator_of_notMem h, sub_zero]; exact hle
  have hwε_int := integrableOn_one_sub_mul_abs_of_ae_le hwε_m hwε_nn hwε_bd
  have hωε_int := integrableOn_one_sub_mul_abs_of_ae_le hωε_m hωε_nn hωε_bd
  have hbil := abs_integral_heSingle_mul_heSingle_le D hdec4 hwε_m hωε_m hwε_int hωε_int hf hg hT
  let ν : Measure (ℝ × ℝ) := volume.restrict unitTriangle
  let w₁' : ℝ → ℝ := hwε_m.mk w_ε
  let w₂' : ℝ → ℝ := hωε_m.mk ω_ε
  have hw₁_abs : IntegrableOn (fun u ↦ (1 - u) * |w₁' u|) (Ico 0 1) volume :=
    Integrable.congr hwε_int (hwε_m.ae_eq_mk.mono fun _ h ↦ by dsimp only; rw [h])
  have hw₂_abs : IntegrableOn (fun u ↦ (1 - u) * |w₂' u|) (Ico 0 1) volume :=
    Integrable.congr hωε_int (hωε_m.ae_eq_mk.mono fun _ h ↦ by dsimp only; rw [h])
  have hw₁_tri : Integrable (fun p : ℝ × ℝ ↦ |w₁' (p.1 - p.2)|) ν :=
    (integral_unitTriangle_sub (continuous_abs.measurable.comp hwε_m.measurable_mk)
      (by simpa only [Function.comp_apply, abs_abs] using hw₁_abs)).1
  have hw₂_tri : Integrable (fun p : ℝ × ℝ ↦ |w₂' (p.1 - p.2)|) ν :=
    (integral_unitTriangle_sub (continuous_abs.measurable.comp hωε_m.measurable_mk)
      (by simpa only [Function.comp_apply, abs_abs] using hw₂_abs)).1
  let E : ℝ → ℝ → ℝ := fun a b ↦ Real.exp (-lam4 * T * |a - b|)
  have hE_le_one (a b : ℝ) : E a b ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg (a - b)); linarith)
  have htri_max (p q : ℝ × ℝ) :
      max (Real.exp (-lam4 * T * |p.2 - q.2| - lam4 * T * |p.1 - q.1|))
          (Real.exp (-lam4 * T * |p.1 - p.2| - lam4 * T * |q.1 - q.2|)) ≤
        E (p.1 - p.2) (q.1 - q.2) := by
    have hlamT : 0 ≤ lam4 * T := mul_nonneg hdec4.lam4_pos.le hT.le
    refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · have h1 : |(p.1 - p.2) - (q.1 - q.2)| ≤ |p.2 - q.2| + |p.1 - q.1| := by
        rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by ring]
        linarith [abs_sub (p.1 - q.1) (p.2 - q.2)]
      nlinarith
    · have h2 : |(p.1 - p.2) - (q.1 - q.2)| ≤ |p.1 - p.2| + |q.1 - q.2| := abs_sub _ _
      nlinarith
  have hM_int : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |w₁' (x.1.1 - x.1.2)| * |w₂' (x.2.1 - x.2.2)| *
        max (Real.exp (-lam4 * T * |x.1.2 - x.2.2| - lam4 * T * |x.1.1 - x.2.1|))
          (Real.exp (-lam4 * T * |x.1.1 - x.1.2| - lam4 * T * |x.2.1 - x.2.2|))) (ν.prod ν) := by
    have hcont : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
        max (Real.exp (-lam4 * T * |x.1.2 - x.2.2| - lam4 * T * |x.1.1 - x.2.1|))
          (Real.exp (-lam4 * T * |x.1.1 - x.1.2| - lam4 * T * |x.2.1 - x.2.2|)) :=
      (Real.continuous_exp.comp ((continuous_const.mul ((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd)).abs).sub (continuous_const.mul
          ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).abs))).max
        (Real.continuous_exp.comp ((continuous_const.mul ((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst)).abs).sub (continuous_const.mul
          ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).abs)))
    refine (hw₁_tri.mul_prod hw₂_tri).mono'
      ((hw₁_tri.mul_prod hw₂_tri).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_max_of_le_left (Real.exp_nonneg _)))]
    exact mul_le_of_le_one_right (by positivity) ((htri_max x.1 x.2).trans (hE_le_one _ _))
  have hE_int : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |w₁' (x.1.1 - x.1.2)| * |w₂' (x.2.1 - x.2.2)| * E (x.1.1 - x.1.2) (x.2.1 - x.2.2))
      (ν.prod ν) := by
    have hE_cont : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ E (x.1.1 - x.1.2) (x.2.1 - x.2.2) :=
      Real.continuous_exp.comp (continuous_const.mul
        (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).sub
          ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))).abs)
    refine (hw₁_tri.mul_prod hw₂_tri).mono'
      ((hw₁_tri.mul_prod hw₂_tri).aestronglyMeasurable.mul hE_cont.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) (hE_le_one _ _)
  have hmono1 : (∫ x, |w₁' (x.1.1 - x.1.2)| * |w₂' (x.2.1 - x.2.2)| *
      max (Real.exp (-lam4 * T * |x.1.2 - x.2.2| - lam4 * T * |x.1.1 - x.2.1|))
        (Real.exp (-lam4 * T * |x.1.1 - x.1.2| - lam4 * T * |x.2.1 - x.2.2|)) ∂(ν.prod ν)) ≤
      ∫ x, |w₁' (x.1.1 - x.1.2)| * |w₂' (x.2.1 - x.2.2)| * E (x.1.1 - x.1.2) (x.2.1 - x.2.2)
        ∂(ν.prod ν) :=
    integral_mono hM_int hE_int fun x ↦ mul_le_mul_of_nonneg_left (htri_max x.1 x.2) (by positivity)
  have hinner_eq (a : ℝ) :
      (∫ q, |w₂' (q.1 - q.2)| * E a (q.1 - q.2) ∂ν) =
        ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b := by
    let φ : ℝ → ℝ := fun b ↦ |w₂' b| * E a b
    have hφ_m : Measurable φ := (continuous_abs.measurable.comp hωε_m.measurable_mk).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id).abs)).measurable
    have hφ_int : IntegrableOn (fun b ↦ (1 - b) * |φ b|) (Ico 0 1) volume := by
      refine hw₂_abs.mono' (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable
        measurableSet_Ico).mul (continuous_abs.measurable.comp hφ_m).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with b hb
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _)),
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (hE_le_one a b)) (sub_nonneg.mpr hb.2.le)
    simpa only [φ, mul_assoc] using (integral_unitTriangle_sub hφ_m hφ_int).2
  have hdouble_eq : (∫ x, |w₁' (x.1.1 - x.1.2)| * |w₂' (x.2.1 - x.2.2)| *
        E (x.1.1 - x.1.2) (x.2.1 - x.2.2) ∂(ν.prod ν)) =
      ∫ a in (0 : ℝ)..1, (1 - a) * |w₁' a| * ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b := by
    rw [integral_prod _ hE_int]
    have hpull (p : ℝ × ℝ) : (∫ q, |w₁' (p.1 - p.2)| * |w₂' (q.1 - q.2)| *
        E (p.1 - p.2) (q.1 - q.2) ∂ν) =
        |w₁' (p.1 - p.2)| * ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E (p.1 - p.2) b := by
      rw [← hinner_eq (p.1 - p.2), ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun q ↦ by ring)
    simp_rw [hpull]
    let g_int : ℝ → ℝ := fun a ↦ ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b
    have hg_meas : Measurable g_int := by
      have h1 : g_int = fun a ↦ ∫ b in Ioc (0 : ℝ) 1, (1 - b) * |w₂' b| * E a b := by
        ext a; exact intervalIntegral.integral_of_le zero_le_one
      rw [h1]
      exact StronglyMeasurable.measurable <| StronglyMeasurable.integral_prod_right <|
        (((measurable_const.sub measurable_snd).mul
          (continuous_abs.measurable.comp (hωε_m.measurable_mk.comp measurable_snd))).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul
            (continuous_abs.measurable.comp
              (measurable_fst.sub measurable_snd))))).stronglyMeasurable
    let ψ : ℝ → ℝ := fun a ↦ |w₁' a| * g_int a
    have hψ_m : Measurable ψ := (continuous_abs.measurable.comp hwε_m.measurable_mk).mul hg_meas
    have hg_bd (a : ℝ) : |g_int a| ≤ ∫ b in Ico (0 : ℝ) 1, (1 - b) * |w₂' b| := by
      dsimp only [g_int]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun b hb ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _)) (Real.exp_nonneg _))]
      have hle1 : (∫ b in Ioo (0 : ℝ) 1, (1 - b) * |w₂' b| * E a b) ≤
          ∫ b in Ioo (0 : ℝ) 1, (1 - b) * |w₂' b| :=
        setIntegral_mono_on
          ((hw₂_abs.mono_set Ioo_subset_Ico_self).mono'
            ((((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ioo).mul
              (continuous_abs.measurable.comp hωε_m.measurable_mk).aestronglyMeasurable).mul
              (Real.continuous_exp.comp (continuous_const.mul
                (continuous_const.sub continuous_id).abs)).aestronglyMeasurable)
            (ae_restrict_mem measurableSet_Ioo |>.mono fun b hb ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le)
                (abs_nonneg _)) (Real.exp_nonneg _))]
              exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _))
                (hE_le_one a b)))
          (hw₂_abs.mono_set Ioo_subset_Ico_self) measurableSet_Ioo fun b hb ↦
            mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _))
              (hE_le_one a b)
      have hEqR : (∫ b in Ioo (0 : ℝ) 1, (1 - b) * |w₂' b|) =
          ∫ b in Ico (0 : ℝ) 1, (1 - b) * |w₂' b| :=
        integral_Ico_eq_integral_Ioo.symm
      rw [hEqR] at hle1
      exact hle1
    have hψ_int : IntegrableOn (fun a ↦ (1 - a) * |ψ a|) (Ico 0 1) volume := by
      let C2 : ℝ := ∫ b in Ico (0 : ℝ) 1, (1 - b) * |w₂' b|
      have hC2_nn : 0 ≤ C2 := setIntegral_nonneg measurableSet_Ico fun b hb ↦
        mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _)
      refine (hw₁_abs.const_mul C2).mono'
        (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ico).mul
          (continuous_abs.measurable.comp hψ_m).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with a ha
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) (abs_nonneg _)),
        abs_mul, abs_abs]
      calc (1 - a) * (|w₁' a| * |g_int a|)
          ≤ (1 - a) * (|w₁' a| * C2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_bd a) (abs_nonneg _))
              (sub_nonneg.mpr ha.2.le)
        _ = C2 * ((1 - a) * |w₁' a|) := by ring
    simpa only [ψ, g_int, mul_assoc] using (integral_unitTriangle_sub hψ_m hψ_int).2
  have h1e_pos : 0 ≤ 1 - ε := by linarith [hε.2]
  have h1e_le : 1 - ε ≤ 1 := by linarith [hε.1]
  have hbound_double : (∫ a in (0 : ℝ)..1, (1 - a) * |w₁' a| *
        ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b) ≤
      W' ^ 2 * (1 / (lam4 * T) ^ 2) := by
    have hinner_le (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 - ε)) :
        (∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b) ≤
          W' * ∫ b in (1 - ε)..1, Real.exp (-(lam4 * T) * (b - a)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le h1e_le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      have hsub_ind : (∫ b in Ioo (0 : ℝ) 1,
          (Ioo (1 - ε) (1 : ℝ)).indicator (fun b ↦ W' * Real.exp (-(lam4 * T) * (b - a))) b) =
          ∫ b in Ioo (1 - ε) (1 : ℝ), W' * Real.exp (-(lam4 * T) * (b - a)) := by
        rw [setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo h1e_pos le_rfl)]
      rw [← hsub_ind]
      have h_sub_ae : AEStronglyMeasurable (fun x : ℝ ↦ 1 - x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (measurable_const.sub measurable_id).aestronglyMeasurable
      refine integral_mono_ae
        ((hw₂_abs.mono_set Ioo_subset_Ico_self).mono'
          ((h_sub_ae.mul
            (continuous_abs.measurable.comp hωε_m.measurable_mk).aestronglyMeasurable).mul
            (Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.sub continuous_id).abs)).aestronglyMeasurable)
          (ae_restrict_mem measurableSet_Ioo |>.mono fun b hb ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le)
              (abs_nonneg _)) (Real.exp_nonneg _))]
            exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _))
              (hE_le_one a b)))
        (((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).const_mul
            W').continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self |>.indicator measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hωε_m.ae_eq_mk,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hωε_bd] with b hb hmk hbd
      change ω_ε b = w₂' b at hmk
      rw [← hmk]
      by_cases hgt : 1 - ε < b
      · rw [indicator_of_mem (s := Ioo (1 - ε) (1 : ℝ)) ⟨hgt, hb.2⟩,
          abs_of_nonneg (hωε_nn b (Ioo_subset_Ico_self hb))]
        have hba : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith [ha.2, hgt])]
        dsimp only [E]; rw [hba]
        have heq : -lam4 * T * (b - a) = -(lam4 * T) * (b - a) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hbd (Real.exp_nonneg _)
      · push Not at hgt
        have h0 : ω_ε b = 0 := by
          dsimp only [ω_ε, w_ε]; rw [indicator_of_mem (s := Icc (0 : ℝ) (1 - ε)) ⟨hb.1.le, hgt⟩,
            sub_self]
        rw [h0, abs_zero, mul_zero, zero_mul]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg hW' (Real.exp_nonneg _)) b
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have houter_ind : (∫ a in Ioo (0 : ℝ) 1,
        (Ioo (0 : ℝ) (1 - ε)).indicator
          (fun a ↦ W' * (W' * ∫ b in (1 - ε)..1, Real.exp (-(lam4 * T) * (b - a)))) a) =
        W' ^ 2 * ∫ a in (0 : ℝ)..(1 - ε), ∫ b in (1 - ε)..1,
          Real.exp (-(lam4 * T) * (b - a)) := by
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo le_rfl h1e_le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1e_pos]
      simp_rw [← mul_assoc, ← sq, intervalIntegral.integral_const_mul]
    have hcont_inner : Continuous fun a : ℝ ↦
        W' * (W' * ∫ b in (1 - ε)..1, Real.exp (-(lam4 * T) * (b - a))) := by
      have hfac (a : ℝ) : (∫ b in (1 - ε)..1, Real.exp (-(lam4 * T) * (b - a))) =
          Real.exp (lam4 * T * a) * ∫ b in (1 - ε)..1, Real.exp (-(lam4 * T) * b) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun b _ ↦ by rw [← Real.exp_add]; congr 1; ring
      simp_rw [hfac]
      exact continuous_const.mul (continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const))
    have hint_lhs : IntegrableOn (fun a ↦ (1 - a) * |w₁' a| *
        ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b) (Ioo 0 1) volume := by
      let C2 : ℝ := ∫ b in Ico (0 : ℝ) 1, (1 - b) * |w₂' b|
      have hC2_nn : 0 ≤ C2 := setIntegral_nonneg measurableSet_Ico fun b hb ↦
        mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _)
      have hmeas_g : Measurable fun a : ℝ ↦ ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b := by
        have h1 : (fun a : ℝ ↦ ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b) =
            fun a ↦ ∫ b in Ioc (0 : ℝ) 1, (1 - b) * |w₂' b| * E a b := by
          ext a; exact intervalIntegral.integral_of_le zero_le_one
        rw [h1]
        exact StronglyMeasurable.measurable <| StronglyMeasurable.integral_prod_right <|
          (((measurable_const.sub measurable_snd).mul
            (continuous_abs.measurable.comp (hωε_m.measurable_mk.comp measurable_snd))).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul
              (continuous_abs.measurable.comp
                (measurable_fst.sub measurable_snd))))).stronglyMeasurable
      have h_sub_ae : AEStronglyMeasurable (fun x : ℝ ↦ 1 - x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (measurable_const.sub measurable_id).aestronglyMeasurable
      refine ((hw₁_abs.mono_set Ioo_subset_Ico_self).const_mul C2).mono'
        ((h_sub_ae.mul
          (continuous_abs.measurable.comp hwε_m.measurable_mk).aestronglyMeasurable).mul
          hmeas_g.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      have hg_nn : 0 ≤ ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b :=
        intervalIntegral.integral_nonneg zero_le_one fun b hb ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) (abs_nonneg _)) (Real.exp_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) (abs_nonneg _))
        hg_nn)]
      have hg_le : (∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b) ≤ C2 := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        have h1 : (∫ b in Ioo (0 : ℝ) 1, (1 - b) * |w₂' b| * E a b) ≤
            ∫ b in Ioo (0 : ℝ) 1, (1 - b) * |w₂' b| :=
          setIntegral_mono_on
            ((hw₂_abs.mono_set Ioo_subset_Ico_self).mono'
              ((h_sub_ae.mul
                (continuous_abs.measurable.comp hωε_m.measurable_mk).aestronglyMeasurable).mul
                (Real.continuous_exp.comp (continuous_const.mul
                  (continuous_const.sub continuous_id).abs)).aestronglyMeasurable)
              (ae_restrict_mem measurableSet_Ioo |>.mono fun b hb ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le)
                  (abs_nonneg _)) (Real.exp_nonneg _))]
                exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _))
                  (hE_le_one a b)))
            (hw₂_abs.mono_set Ioo_subset_Ico_self) measurableSet_Ioo fun b hb ↦
              mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hb.2.le) (abs_nonneg _))
                (hE_le_one a b)
        have hEqR : (∫ b in Ioo (0 : ℝ) 1, (1 - b) * |w₂' b|) = C2 :=
          integral_Ico_eq_integral_Ioo.symm
        rw [hEqR] at h1
        exact h1
      calc (1 - a) * |w₁' a| * ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b
          ≤ (1 - a) * |w₁' a| * C2 :=
            mul_le_mul_of_nonneg_left hg_le (mul_nonneg (sub_nonneg.mpr ha.2.le) (abs_nonneg _))
        _ = C2 * ((1 - a) * |w₁' a|) := by ring
    have hle_out : (∫ a in Ioo (0 : ℝ) 1, (1 - a) * |w₁' a| *
        ∫ b in (0 : ℝ)..1, (1 - b) * |w₂' b| * E a b) ≤
        ∫ a in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (1 - ε)).indicator
          (fun a ↦ W' * (W' * ∫ b in (1 - ε)..1, Real.exp (-(lam4 * T) * (b - a)))) a := by
      refine integral_mono_ae hint_lhs
        ((hcont_inner.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator
          measurableSet_Ioo) ?_
      have hne_pt : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1), a ≠ 1 - ε :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hwε_m.ae_eq_mk,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hwε_bd, hne_pt] with
        a ha hmk hbd hne
      change w_ε a = w₁' a at hmk
      rw [← hmk]
      by_cases hlt : a < 1 - ε
      · rw [indicator_of_mem (s := Ioo (0 : ℝ) (1 - ε)) ⟨ha.1, hlt⟩,
          abs_of_nonneg (hwε_nn a (Ioo_subset_Ico_self ha))]
        exact mul_le_mul hbd (hinner_le a ⟨ha.1, hlt⟩)
          (intervalIntegral.integral_nonneg zero_le_one fun b hb ↦
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) (abs_nonneg _)) (Real.exp_nonneg _)) hW'
      · have hgt : 1 - ε < a := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have h0 : w_ε a = 0 := by
          dsimp only [w_ε]
          rw [indicator_of_notMem (fun (h : a ∈ Icc (0 : ℝ) (1 - ε)) ↦ not_lt.mpr h.2 hgt)]
        rw [h0, abs_zero, mul_zero, zero_mul]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg hW' (mul_nonneg hW'
          (intervalIntegral.integral_nonneg h1e_le fun _ _ ↦ Real.exp_nonneg _))) a
    rw [houter_ind] at hle_out
    exact hle_out.trans (mul_le_mul_of_nonneg_left
      (integral_exp_split_le (mul_pos hdec4.lam4_pos hT) ⟨hε.1, hε.2.trans (by norm_num)⟩)
      (sq_nonneg W'))
  calc |∫ ω, heSingle D w_ε f g T ω * heSingle D ω_ε f g T ω ∂P|
      ≤ L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
          (T ^ 2 * (W' ^ 2 * (1 / (lam4 * T) ^ 2))) :=
        hbil.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmono1.trans (hdouble_eq ▸ hbound_double)) (sq_nonneg T))
          (by positivity))
    _ = L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 * (W' ^ 2 / lam4 ^ 2) := by
        have hTne := hT.ne'; have hlamne := hdec4.lam4_pos.ne'; field_simp [hTne, hlamne]

private lemma exists_heWeightFactor_trunc_gt {w : ℝ → ℝ} {W' : ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    (hw_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w u ≤ W')
    (hw_top : heWeightFactorENNReal w = ⊤) (R : ℝ) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2),
      R < heWeightFactor ((Icc (0 : ℝ) (1 - ε)).indicator w) := by
  let εn : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 3)
  have hεn_mem (n : ℕ) : εn n ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let F : ℕ → ℝ → ℝ≥0∞ := fun n u ↦
    (Icc (0 : ℝ) (1 - εn n)).indicator (fun v ↦ ENNReal.ofReal ((1 - v) * (w v) ^ 2)) u
  have hF_mono : Monotone F := fun m n hmn u ↦ by
    dsimp only [F]
    by_cases hm : u ∈ Icc (0 : ℝ) (1 - εn m)
    · have hn : u ∈ Icc (0 : ℝ) (1 - εn n) := by
        refine ⟨hm.1, hm.2.trans (sub_le_sub_left ?_ 1)⟩
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]; exact zero_le
  have hF_meas (n : ℕ) : AEMeasurable (F n) (volume.restrict (Ico (0 : ℝ) 1)) := by
    have hbase : AEMeasurable (fun v : ℝ ↦ ENNReal.ofReal ((1 - v) * (w v) ^ 2))
        (volume.restrict (Ico (0 : ℝ) 1)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ico).mul
          (hw_m.pow 2)).aemeasurable
    exact hbase.indicator measurableSet_Icc
  have hsup_eq : ∫⁻ u in Ico (0 : ℝ) 1, ⨆ n, F n u = ⊤ := by
    rw [← hw_top, heWeightFactorENNReal_def]
    refine setLIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ u) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - u))
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hε_lt : εn n < 1 - u := by
      dsimp only [εn]
      rw [div_lt_iff₀ (by positivity)]
      have hlt : 1 / (1 - u) < (n : ℝ) + 3 := hn.trans (by linarith)
      rwa [div_lt_iff₀ h1u, mul_comm] at hlt
    exact le_iSup_of_le n (show ENNReal.ofReal ((1 - u) * (w u) ^ 2) ≤ F n u from
      le_of_eq (indicator_of_mem (s := Icc (0 : ℝ) (1 - εn n)) ⟨hu.1, by linarith⟩
        (fun v ↦ ENNReal.ofReal ((1 - v) * (w v) ^ 2))).symm)
  have hiSup_top : ⨆ n, ∫⁻ u in Ico (0 : ℝ) 1, F n u = ⊤ := by
    rw [← lintegral_iSup' hF_meas (.of_forall fun _ _ _ h ↦ hF_mono h _), hsup_eq]
  have hlt : ENNReal.ofReal R < ⨆ n, ∫⁻ u in Ico (0 : ℝ) 1, F n u := by
    rw [hiSup_top]; exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
  refine ⟨εn n, hεn_mem n, ?_⟩
  let w_ε := (Icc (0 : ℝ) (1 - εn n)).indicator w
  have hF_eq : ∫⁻ u in Ico (0 : ℝ) 1, F n u =
      ∫⁻ u in Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - u) * (w_ε u) ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ico fun u _ ↦ ?_
    dsimp only [F, w_ε]
    by_cases h : u ∈ Icc (0 : ℝ) (1 - εn n)
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_pow two_ne_zero, mul_zero,
        ENNReal.ofReal_zero]
  rw [hF_eq] at hn
  have hfin : heWeightFactorENNReal w_ε < ⊤ :=
    heWeightFactorENNReal_trunc_lt_top hw_nn hw_bd (hεn_mem n).1
  have hwε_sq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top
    (hw_m.indicator measurableSet_Icc) hfin
  have heq_ofReal : ∫⁻ u in Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - u) * (w_ε u) ^ 2) =
      ENNReal.ofReal (heWeightFactor w_ε) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwε_sq
      (ae_restrict_mem measurableSet_Ico |>.mono fun u hu ↦
        mul_nonneg (sub_nonneg.mpr hu.2.le) (sq_nonneg _)),
      heWeightFactor_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
  rw [heq_ofReal] at hn
  have hpos : 0 < heWeightFactor w_ε := by
    by_contra hle
    exact absurd hn
      (by rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)]; exact not_lt.mpr zero_le)
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hn

/-- Infinite-variance regime ($K = 1$): when $w \ge 0$ is continuous at $0$,
$\theta w(1 - \theta) \le W$ a.e. on $(0, 1]$, $\zeta_w = \infty$, and
$\rho(f, f), \rho(g, g) > 0$,
$\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{1, T}) = +\infty$. -/
theorem tendsto_variance_heSingle_atTop_of_heWeightFactorENNReal_eq_top
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0)
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    {W_bd : ℝ} (hW : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ * w (1 - θ) ≤ W_bd)
    (hw_top : heWeightFactorENNReal w = ⊤)
    (hρf : 0 < D.transportCoeff hdec hf.to_two hf.to_two)
    (hρg : 0 < D.transportCoeff hdec hg.to_two hg.to_two) :
    Tendsto (fun T : ℝ ↦ variance (heSingle D w f g T) P) atTop atTop := by
  have := D.isProbabilityMeasure
  let W' : ℝ := max W_bd 0
  have hW'_nn : 0 ≤ W' := le_max_right _ _
  have hw_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w u ≤ W' :=
    (ae_one_sub_mul_le_of_essSup hW).mono fun _ h ↦ h.trans (le_max_left _ _)
  let C_mean : ℝ := W' * L * ‖hf.to_two.memLp.toLp f‖ * ‖hg.to_two.memLp.toLp g‖ / lam
  let C_cross : ℝ :=
    L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 * (W' ^ 2 / lam4 ^ 2)
  let B_cov : ℝ := C_cross + C_mean ^ 2
  rw [tendsto_atTop_atTop]
  intro M
  let ρf := D.transportCoeff hdec hf.to_two hf.to_two
  let ρg := D.transportCoeff hdec hg.to_two hg.to_two
  let R : ℝ := (M + 2 * B_cov + 1) / (4 * ρf * ρg)
  have hρ_pos : 0 < 4 * ρf * ρg := by positivity
  obtain ⟨ε, hε, hζ_gt⟩ := exists_heWeightFactor_trunc_gt hw_m hw_nn hw_bd hw_top R
  let w_ε : ℝ → ℝ := (Icc (0 : ℝ) (1 - ε)).indicator w
  let ω_ε : ℝ → ℝ := fun u ↦ w u - w_ε u
  have hwε_m : AEStronglyMeasurable w_ε (volume.restrict (Ico 0 1)) :=
    hw_m.indicator measurableSet_Icc
  have hωε_m : AEStronglyMeasurable ω_ε (volume.restrict (Ico 0 1)) := hw_m.sub hwε_m
  have hwε_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w_ε u := fun u _ ↦
    indicator_nonneg (s := Icc (0 : ℝ) (1 - ε))
      (fun v hv ↦ hw_nn v ⟨hv.1, hv.2.trans_lt (by linarith [hε.1])⟩) u
  have hωε_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ω_ε u := fun u hu ↦ by
    dsimp only [ω_ε, w_ε]
    by_cases h : u ∈ Icc (0 : ℝ) (1 - ε)
    · rw [indicator_of_mem h, sub_self]
    · rw [indicator_of_notMem h, sub_zero]; exact hw_nn u hu
  have hwε_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w_ε u ≤ W' := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hw_bd] with u _ hle
    dsimp only [w_ε]
    by_cases h : u ∈ Icc (0 : ℝ) (1 - ε)
    · rw [indicator_of_mem h]; exact hle
    · rw [indicator_of_notMem h, mul_zero]; exact hW'_nn
  have hωε_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * ω_ε u ≤ W' := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hw_bd] with u _ hle
    dsimp only [ω_ε, w_ε]
    by_cases h : u ∈ Icc (0 : ℝ) (1 - ε)
    · rw [indicator_of_mem h, sub_self, mul_zero]; exact hW'_nn
    · rw [indicator_of_notMem h, sub_zero]; exact hle
  have hwε_int := integrableOn_one_sub_mul_abs_of_ae_le hwε_m hwε_nn hwε_bd
  have hωε_int := integrableOn_one_sub_mul_abs_of_ae_le hωε_m hωε_nn hωε_bd
  have hwε_fin : heWeightFactorENNReal w_ε < ⊤ :=
    heWeightFactorENNReal_trunc_lt_top hw_nn hw_bd hε.1
  have hwε0 : ContinuousWithinAt w_ε (Ico 0 1) 0 := by
    have hmem : {u : ℝ | u ∈ Icc (0 : ℝ) (1 - ε)} ∈ 𝓝[Ico (0 : ℝ) 1] 0 :=
      mem_nhdsWithin.mpr ⟨Iio (1 - ε), isOpen_Iio, show (0 : ℝ) < 1 - ε by linarith [hε.2],
        fun u ⟨hu1, hu2⟩ ↦ ⟨hu2.1, le_of_lt hu1⟩⟩
    have hev : w_ε =ᶠ[𝓝[Ico (0 : ℝ) 1] 0] w :=
      Filter.eventually_of_mem hmem fun u hu ↦ indicator_of_mem hu w
    exact hw0.congr_of_eventuallyEq hev
      (show w_ε 0 = w 0 from indicator_of_mem (s := Icc (0 : ℝ) (1 - ε))
        ⟨le_rfl, by linarith [hε.2]⟩ w)
  have hlim_r := tendsto_variance_heSingle_of_heWeightFactorENNReal_lt_top D hdec hdec4 hf hg hF_L4
    hG_L4 hchiF hchiG hwε_m hwε0 hwε_fin
  have htarget_gt : M + 2 * B_cov < 4 * heWeightFactor w_ε * ρf * ρg := by
    have h1 := (div_lt_iff₀ hρ_pos).mp hζ_gt
    linarith [show 4 * heWeightFactor w_ε * ρf * ρg = heWeightFactor w_ε * (4 * ρf * ρg) by ring]
  have hev_r : ∀ᶠ T : ℝ in atTop, M + 2 * B_cov < variance (heSingle D w_ε f g T) P :=
    hlim_r.eventually (lt_mem_nhds htarget_gt)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev_r.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨hr_gt, hT_pos⟩ := hT₀ T hT
  have hmem_r := memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hwε_m hwε_int hf.memLp
    hg.memLp hT_pos
  have hmem_d := memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hωε_m hωε_int hf.memLp
    hg.memLp hT_pos
  have hadd_ae : heSingle D w f g T =ᵐ[P]
      fun ω ↦ heSingle D w_ε f g T ω + heSingle D ω_ε f g T ω := by
    have hw_eq : w = fun u ↦ w_ε u + ω_ε u := funext fun u ↦ by dsimp only [ω_ε]; ring
    conv_lhs => rw [hw_eq]
    exact heSingle_add_ae_eq D hwε_m hωε_m hwε_int hωε_int hf.to_two.memLp hg.to_two.memLp hT_pos
  have hv_ge : variance (heSingle D w_ε f g T) P +
      2 * covariance (heSingle D w_ε f g T) (heSingle D ω_ε f g T) P ≤
      variance (heSingle D w f g T) P := by
    rw [variance_congr hadd_ae,
      show (fun ω ↦ heSingle D w_ε f g T ω + heSingle D ω_ε f g T ω) =
        heSingle D w_ε f g T + heSingle D ω_ε f g T from rfl,
      variance_add hmem_r hmem_d]
    linarith [variance_nonneg (heSingle D ω_ε f g T) P]
  have hcov_bd : |covariance (heSingle D w_ε f g T) (heSingle D ω_ε f g T) P| ≤ B_cov := by
    rw [covariance_eq_sub hmem_r hmem_d]
    have h1 := abs_integral_heSingle_split_mul_le D hdec4 hW'_nn hw_m hw_nn hw_bd hf hg hε hT_pos
    have h2 := abs_integral_heSingle_le_of_ae_le D hdec hW'_nn hwε_m hwε_nn hwε_bd hf.to_two
      hg.to_two hT_pos
    have h3 := abs_integral_heSingle_le_of_ae_le D hdec hW'_nn hωε_m hωε_nn hωε_bd hf.to_two
      hg.to_two hT_pos
    have hCmean_nn : 0 ≤ C_mean := by have := hdec.L_nonneg; have := hdec.lam_pos; positivity
    calc |(∫ ω, heSingle D w_ε f g T ω * heSingle D ω_ε f g T ω ∂P) -
            (∫ ω, heSingle D w_ε f g T ω ∂P) * (∫ ω, heSingle D ω_ε f g T ω ∂P)|
        ≤ |∫ ω, heSingle D w_ε f g T ω * heSingle D ω_ε f g T ω ∂P| +
            |∫ ω, heSingle D w_ε f g T ω ∂P| * |∫ ω, heSingle D ω_ε f g T ω ∂P| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul])
      _ ≤ C_cross + C_mean * C_mean :=
          add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) hCmean_nn)
      _ = B_cov := by dsimp only [B_cov]; ring
  have hcov_ge : -B_cov ≤ covariance (heSingle D w_ε f g T) (heSingle D ω_ε f g T) P :=
    (abs_le.mp hcov_bd).1
  linarith

/-- Infinite-variance regime ($K$-replica estimator): when $w \ge 0$ is continuous at $0$,
$\theta w(1 - \theta) \le W$ a.e. on $(0, 1]$, $\zeta_w = \infty$, and
$\rho(f, f), \rho(g, g) > 0$,
$\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) = +\infty$. -/
theorem tendsto_variance_heEstimator_atTop_of_heWeightFactorENNReal_eq_top
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0)
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    {W_bd : ℝ} (hW : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ * w (1 - θ) ≤ W_bd)
    (hw_top : heWeightFactorENNReal w = ⊤)
    (hρf : 0 < D.transportCoeff hdec hf.to_two hf.to_two)
    (hρg : 0 < D.transportCoeff hdec hg.to_two hg.to_two) :
    Tendsto (fun T : ℝ ↦ variance (heEstimator X w f g T) P_rep) atTop atTop := by
  have hw_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w u ≤ max W_bd 0 :=
    (ae_one_sub_mul_le_of_essSup hW).mono fun _ h ↦ h.trans (le_max_left _ _)
  have hw_int := integrableOn_one_sub_mul_abs_of_ae_le hw_m hw_nn hw_bd
  have hK_pos : 0 < (K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))
  have hlim := (tendsto_variance_heSingle_atTop_of_heWeightFactorENNReal_eq_top D hdec hdec4 hf hg
    hF_L4 hG_L4 hchiF hchiG hw_m hw0 hw_nn hW hw_top hρf hρg).const_mul_atTop hK_pos
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  dsimp only
  exact (variance_heEstimator_eq_heSingle hrep
    (memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hw_m hw_int hf.memLp hg.memLp hT)).symm

/-- Unified finite-or-infinite `ℝ≥0∞` asymptotic variance limit for nonnegative lag weights
continuous at $0$ with $\theta w(1 - \theta) \le W$ a.e. on $(0, 1]$, excluding the
indeterminate $0 \cdot \infty$ case:
$\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) =
\frac{4}{K} \rho(f, f) \rho(g, g) \zeta_w \in [0, +\infty]$. -/
theorem tendsto_variance_heEstimator_of_essSup_le
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0)
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    {W_bd : ℝ} (hW : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ * w (1 - θ) ≤ W_bd)
    (hpos : heWeightFactorENNReal w < ⊤ ∨
      (0 < D.transportCoeff hdec hf.to_two hf.to_two ∧
        0 < D.transportCoeff hdec hg.to_two hg.to_two)) :
    Tendsto (fun T : ℝ ↦ ENNReal.ofReal (variance (heEstimator X w f g T) P_rep)) atTop
      (𝓝 (ENNReal.ofReal (4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two) * heWeightFactorENNReal w)) := by
  by_cases hw_fin : heWeightFactorENNReal w < ⊤
  · have hlim := tendsto_variance_heEstimator_of_heWeightFactorENNReal_lt_top hdec hdec4 hrep hf hg
      hF_L4 hG_L4 hchiF hchiG hw_m hw0 hw_fin
    have hcont := (ENNReal.continuous_ofReal.tendsto _).comp hlim
    have hw_sq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top hw_m hw_fin
    have hζ_eq : heWeightFactorENNReal w = ENNReal.ofReal (heWeightFactor w) := by
      rw [heWeightFactorENNReal_def, ← ofReal_integral_eq_lintegral_ofReal hw_sq
        (ae_restrict_mem measurableSet_Ico |>.mono fun u hu ↦
          mul_nonneg (sub_nonneg.mpr hu.2.le) (sq_nonneg _)),
        heWeightFactor_def, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
    have hcoeff_nn : 0 ≤ 4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two := by
      have := D.transportCoeff_self_nonneg hdec hf.to_two
      have := D.transportCoeff_self_nonneg hdec hg.to_two
      positivity
    rw [hζ_eq, ← ENNReal.ofReal_mul hcoeff_nn]
    simpa only [Function.comp_def, show 4 * heWeightFactor w / (K : ℝ) *
        D.transportCoeff hdec hf.to_two hf.to_two * D.transportCoeff hdec hg.to_two hg.to_two =
      4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two * heWeightFactor w by ring] using hcont
  · have hw_top : heWeightFactorENNReal w = ⊤ := eq_top_iff.mpr (not_lt.mp hw_fin)
    obtain ⟨hρf, hρg⟩ := hpos.resolve_left hw_fin
    have hcoeff_pos : 0 < 4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two := by
      have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
      positivity
    rw [hw_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoeff_pos).ne']
    have hlim := tendsto_variance_heEstimator_atTop_of_heWeightFactorENNReal_eq_top hdec hdec4 hrep
      hf hg hF_L4 hG_L4 hchiF hchiG hw_m hw0 hw_nn hW hw_top hρf hρg
    exact ENNReal.tendsto_ofReal_atTop.comp hlim

/-- Unified finite-or-infinite `ℝ≥0∞` asymptotic variance limit phrased directly with the
$L^\infty((0, 1])$ essential-supremum norm `eLpNorm ... ⊤ < ⊤`. -/
theorem tendsto_variance_heEstimator_of_eLpNorm_top_lt_top
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0)
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    (hW : eLpNorm (fun θ : ℝ ↦ θ * w (1 - θ)) ⊤ (volume.restrict (Ioc (0 : ℝ) 1)) < ⊤)
    (hpos : heWeightFactorENNReal w < ⊤ ∨
      (0 < D.transportCoeff hdec hf.to_two hf.to_two ∧
        0 < D.transportCoeff hdec hg.to_two hg.to_two)) :
    Tendsto (fun T : ℝ ↦ ENNReal.ofReal (variance (heEstimator X w f g T) P_rep)) atTop
      (𝓝 (ENNReal.ofReal (4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two) * heWeightFactorENNReal w)) := by
  have hm : AEStronglyMeasurable (fun θ : ℝ ↦ θ * w (1 - θ))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    by_contra hnot
    have htop : eLpNorm (fun θ : ℝ ↦ θ * w (1 - θ)) ⊤
        (volume.restrict (Ioc (0 : ℝ) 1)) = ⊤ := by simp [eLpNorm, hnot]
    exact absurd htop hW.ne
  have hae : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
      θ * w (1 - θ) ≤
        (eLpNorm (fun θ : ℝ ↦ θ * w (1 - θ)) ⊤ (volume.restrict (Ioc (0 : ℝ) 1))).toReal := by
    have hle := ae_le_eLpNormEssSup (f := fun θ : ℝ ↦ θ * w (1 - θ))
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
    rw [eLpNorm_exponent_top hm] at hW ⊢
    filter_upwards [hle] with θ hθ
    have hto := ENNReal.toReal_mono hW.ne hθ
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hto
    exact (le_abs_self _).trans hto
  exact tendsto_variance_heEstimator_of_essSup_le hdec hdec4 hrep hf hg hF_L4 hG_L4 hchiF hchiG
    hw_m hw0 hw_nn hae hpos

/-- The unbiased lag-covariance weight $w(x) = (1 - x)^{-1}$ has infinite weight factor
$\zeta_w = \int_0^1 (1 - u)^{-1}\,\mathrm{d}u = \infty$. -/
theorem heWeightFactorENNReal_unbiasedLagWeight_eq_top :
    heWeightFactorENNReal unbiasedLagWeight = ⊤ := by
  by_contra hne
  have hfin : heWeightFactorENNReal unbiasedLagWeight < ⊤ := lt_top_iff_ne_top.mpr hne
  let M : ℝ := (heWeightFactorENNReal unbiasedLagWeight).toReal
  let ε : ℝ := min (1 / 2) (Real.exp (-(M + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hlog : M + 1 ≤ -Real.log ε := by
    have h1 : Real.log ε ≤ -(M + 1) := by
      have := Real.log_le_log hε_pos (min_le_right (1 / 2) (Real.exp (-(M + 1))))
      rwa [Real.log_exp] at this
    linarith
  have hftc : ∫ u in (0 : ℝ)..(1 - ε), (1 - u)⁻¹ = -Real.log ε := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) (1 - ε),
        HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - u)⁻¹ u := fun u hu ↦ by
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - ε)] at hu
      have hne1 : 1 - u ≠ 0 := by linarith [hu.2, hε_pos]
      exact (((Real.hasDerivAt_log hne1).comp u
        ((hasDerivAt_id u).const_sub (1 : ℝ))).neg).congr_deriv (by ring)
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u)⁻¹) (uIcc 0 (1 - ε)) := by
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - ε)]
      exact (continuousOn_const.sub continuousOn_id).inv₀ fun u hu ↦ by
        dsimp; linarith [hu.2, hε_pos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
    simp
  have hle : ENNReal.ofReal (-Real.log ε) ≤ heWeightFactorENNReal unbiasedLagWeight := by
    rw [← hftc, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 - ε),
      ofReal_integral_eq_lintegral_ofReal (f := fun u : ℝ ↦ (1 - u)⁻¹)
        (((continuousOn_const.sub continuousOn_id).inv₀ fun u hu ↦ by
            dsimp; linarith [hu.2, hε_pos]).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ by
          have h1u_pos : 0 < 1 - u := by linarith [hu.2, hε_pos]
          exact inv_nonneg.mpr h1u_pos.le),
      heWeightFactorENNReal_def]
    calc ∫⁻ u in Ioc (0 : ℝ) (1 - ε), ENNReal.ofReal (1 - u)⁻¹
        = ∫⁻ u in Ioc (0 : ℝ) (1 - ε),
            ENNReal.ofReal ((1 - u) * (unbiasedLagWeight u) ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          have hmem : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, by linarith [hu.2, hε_pos]⟩
          rw [unbiasedLagWeight_of_mem_Ico hmem]
          congr 1
          have hne1 : 1 - u ≠ 0 := by linarith [hu.2, hε_pos]
          field_simp [hne1]
      _ ≤ ∫⁻ u in Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - u) * (unbiasedLagWeight u) ^ 2) :=
          lintegral_mono_set (fun u hu ↦ ⟨hu.1.le, by linarith [hu.2, hε_pos]⟩)
  have hto := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_ofReal (by
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg; linarith)] at hto
  linarith

/-- Using the unbiased lag-covariance weight $w(x) = (1 - x)^{-1}$ (`unbiasedLagWeight`) yields an
estimator whose variance diverges as $T \to +\infty$ whenever $\rho(f, f) > 0$ and
$\rho(g, g) > 0$. -/
theorem tendsto_variance_heEstimator_unbiasedLagWeight_atTop
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    (hρf : 0 < D.transportCoeff hdec hf.to_two hf.to_two)
    (hρg : 0 < D.transportCoeff hdec hg.to_two hg.to_two) :
    Tendsto (fun T : ℝ ↦ variance (heEstimator X unbiasedLagWeight f g T) P_rep) atTop atTop := by
  have hw_m : AEStronglyMeasurable unbiasedLagWeight (volume.restrict (Ico 0 1)) :=
    continuousOn_unbiasedLagWeight_Ico.aestronglyMeasurable measurableSet_Ico
  have hw0 : ContinuousWithinAt unbiasedLagWeight (Ico 0 1) 0 :=
    continuousOn_unbiasedLagWeight_Ico 0 ⟨le_rfl, zero_lt_one⟩
  have hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ unbiasedLagWeight u := fun u hu ↦ by
    rw [unbiasedLagWeight_of_mem_Ico hu]
    exact inv_nonneg.mpr (sub_nonneg.mpr hu.2.le)
  have hW : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ * unbiasedLagWeight (1 - θ) ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hmem : 1 - θ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hθ.2, sub_lt_self 1 hθ.1⟩
    rw [unbiasedLagWeight_of_mem_Ico hmem, sub_sub_cancel, mul_inv_cancel₀ hθ.1.ne']
  exact tendsto_variance_heEstimator_atTop_of_heWeightFactorENNReal_eq_top hdec hdec4 hrep hf hg
    hF_L4 hG_L4 hchiF hchiG hw_m hw0 hw_nn hW heWeightFactorENNReal_unbiasedLagWeight_eq_top hρf hρg

/-- For a reversible (self-adjoint) diffusion semigroup, a mean-zero $L^2(\mu)$ observable with
vanishing transport coefficient $\rho(f, f) = 0$ vanishes $\mu$-almost everywhere. -/
theorem ae_eq_zero_of_transportCoeff_self_eq_zero
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    (hsym : ∀ t : ℝ≥0, D.semigroup.hilbertAdjoint t = D.semigroup t)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    (hρ : D.transportCoeff hdec hf hf = 0) : f =ᵐ[μ] 0 := by
  let φ : Lp ℝ 2 μ := hf.memLp.toLp f
  have hinner_eq : ∀ t : ℝ≥0, ⟪φ, D.semigroup t φ⟫_ℝ = ‖D.semigroup (t / 2) φ‖ ^ 2 := fun t ↦ by
    have hhalf : t / 2 + t / 2 = t := add_halves t
    have hcomp : D.semigroup t φ = D.semigroup (t / 2) (D.semigroup (t / 2) φ) := by
      conv_lhs => rw [← hhalf]
      exact congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T φ) (D.semigroup.map_add (t / 2) (t / 2))
    calc ⟪φ, D.semigroup t φ⟫_ℝ
        = ⟪φ, D.semigroup (t / 2) (D.semigroup (t / 2) φ)⟫_ℝ := by rw [hcomp]
      _ = ⟪ContinuousLinearMap.adjoint (D.semigroup (t / 2)) φ, D.semigroup (t / 2) φ⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left (D.semigroup (t / 2))
            (D.semigroup (t / 2) φ) φ).symm
      _ = ⟪D.semigroup.hilbertAdjoint (t / 2) φ, D.semigroup (t / 2) φ⟫_ℝ := by
          rw [ContractionSemigroup.hilbertAdjoint_apply]
      _ = ⟪D.semigroup (t / 2) φ, D.semigroup (t / 2) φ⟫_ℝ := by rw [hsym]
      _ = ‖D.semigroup (t / 2) φ‖ ^ 2 := real_inner_self_eq_norm_sq _
  let g : ℝ → ℝ := fun t ↦ ⟪φ, D.semigroup t.toNNReal φ⟫_ℝ
  have hg_cont : Continuous g := by
    have hS : Continuous fun t : ℝ ↦ D.semigroup t.toNNReal φ := by
      simpa only [StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
        D.semigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply φ
    exact continuous_const.inner hS
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
    dsimp [g]; rw [hinner_eq]; exact sq_nonneg _
  have hg_eq_corr : ∀ t : ℝ, g t = ∫ ω, f (D.traj 0 ω) * f (D.traj t.toNNReal ω) ∂P := fun t ↦ by
    have h := D.integral_traj_mul_eq_inner_semigroup (zero_le : (0 : ℝ≥0) ≤ t.toNNReal)
      hf.memLp hf.memLp
    simpa only [tsub_zero] using h.symm
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    refine ((D.integrableOn_corr_Ici hdec hf hf).mono_set Ioi_subset_Ici_self).congr_fun
      (fun t _ ↦ (hg_eq_corr t).symm) measurableSet_Ioi
  have hg_zero_int : ∫ t in Ioi (0 : ℝ), g t = 0 := by
    have h := D.transportCoeff_eq_greenKubo_integral_Ioi hdec hf hf
    rw [hρ] at h
    exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hg_eq_corr t).trans h.symm
  have hg_ae : g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t ↦ hg_nn t) hg_int).mp hg_zero_int
  have hg_on : ∀ t ∈ Ioi (0 : ℝ), g t = 0 := fun t ht ↦
    Measure.eqOn_open_of_ae_eq hg_ae isOpen_Ioi hg_cont.continuousOn continuousOn_const ht
  have hg0 : g 0 = 0 := by
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg_cont.continuousWithinAt
    have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hg_on t ht).symm)
    exact tendsto_nhds_unique hlim hlim0
  have hS0 : D.semigroup 0 φ = φ := by
    exact congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T φ) D.semigroup.map_zero
  have hnorm0 : ‖φ‖ ^ 2 = 0 := by
    dsimp [g] at hg0
    rw [Real.toNNReal_zero, hS0, real_inner_self_eq_norm_sq] at hg0
    exact hg0
  have hφ0 : φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have h0 : (φ : 𝒳 → ℝ) =ᵐ[μ] 0 := by rw [hφ0]; exact Lp.coeFn_zero ℝ 2 μ
  exact hf.memLp.coeFn_toLp.symm.trans h0

private lemma variance_heSingle_eq_zero_of_ae_eq_zero_left
    (D : StationaryItoDiffusion μ ℱ W P) (w : ℝ → ℝ) {f g : 𝒳 → ℝ} (hf : f =ᵐ[μ] 0) (T : ℝ) :
    variance (heSingle D w f g T) P = 0 := by
  have hae : heSingle D w f g T =ᵐ[P] 0 := by
    filter_upwards [D.ae_ae_traj_eq_of_ae_eq hf] with ω hω
    rw [heSingle_apply, Pi.zero_apply]
    have hinner : ∀ t : ℝ, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω) = 0 := fun t ↦ by
      have hzero : (fun s : ℝ ↦
          w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) =ᵐ[volume]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hω] with s hs
        simp [hs]
      rw [intervalIntegral.integral_congr_ae (hzero.mono fun s hs _ ↦ hs),
        intervalIntegral.integral_zero]
    simp_rw [hinner, intervalIntegral.integral_zero, mul_zero]
  rw [variance_congr hae, variance_zero]

private lemma variance_heSingle_eq_zero_of_ae_eq_zero_right
    (D : StationaryItoDiffusion μ ℱ W P) (w : ℝ → ℝ) {f g : 𝒳 → ℝ} (hg : g =ᵐ[μ] 0) (T : ℝ) :
    variance (heSingle D w f g T) P = 0 := by
  have hae : heSingle D w f g T =ᵐ[P] 0 := by
    filter_upwards [D.ae_ae_traj_eq_of_ae_eq hg] with ω hω
    rw [heSingle_apply, Pi.zero_apply]
    have houter : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hω] with t ht
      simp [ht]
    rw [intervalIntegral.integral_congr_ae (houter.mono fun t ht _ ↦ ht),
      intervalIntegral.integral_zero, mul_zero]
  rw [variance_congr hae, variance_zero]

/-- Unconditional finite-or-infinite `ℝ≥0∞` asymptotic variance limit for reversible (self-adjoint)
diffusions without any positivity hypothesis on $\rho(f, f)$ or $\rho(g, g)$:
$\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) =
\frac{4}{K} \rho(f, f) \rho(g, g) \zeta_w \in [0, +\infty]$. -/
theorem tendsto_variance_heEstimator_of_essSup_le_of_selfAdjoint
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    (hsym : ∀ t : ℝ≥0, D.semigroup.hilbertAdjoint t = D.semigroup t)
    {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0)
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    {W_bd : ℝ} (hW : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ * w (1 - θ) ≤ W_bd) :
    Tendsto (fun T : ℝ ↦ ENNReal.ofReal (variance (heEstimator X w f g T) P_rep)) atTop
      (𝓝 (ENNReal.ofReal (4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two) * heWeightFactorENNReal w)) := by
  by_cases hpos : heWeightFactorENNReal w < ⊤ ∨
      (0 < D.transportCoeff hdec hf.to_two hf.to_two ∧
        0 < D.transportCoeff hdec hg.to_two hg.to_two)
  · exact tendsto_variance_heEstimator_of_essSup_le hdec hdec4 hrep hf hg hF_L4 hG_L4 hchiF hchiG
      hw_m hw0 hw_nn hW hpos
  · push Not at hpos
    have hw_bd : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), (1 - u) * w u ≤ max W_bd 0 :=
      (ae_one_sub_mul_le_of_essSup hW).mono fun _ h ↦ h.trans (le_max_left _ _)
    have hw_int := integrableOn_one_sub_mul_abs_of_ae_le hw_m hw_nn hw_bd
    have hρf_nn := D.transportCoeff_self_nonneg hdec hf.to_two
    have hρg_nn := D.transportCoeff_self_nonneg hdec hg.to_two
    have hzero_case : D.transportCoeff hdec hf.to_two hf.to_two = 0 ∨
        D.transportCoeff hdec hg.to_two hg.to_two = 0 := by
      by_cases hf0 : 0 < D.transportCoeff hdec hf.to_two hf.to_two
      · exact Or.inr (le_antisymm (hpos.2 hf0) hρg_nn)
      · exact Or.inl (le_antisymm (not_lt.mp hf0) hρf_nn)
    have hvar_zero : ∀ T > (0 : ℝ), variance (heEstimator X w f g T) P_rep = 0 := fun T hT ↦ by
      rw [variance_heEstimator_eq_heSingle hrep
        (memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hw_m hw_int hf.memLp hg.memLp hT)]
      rcases hzero_case with hρf0 | hρg0
      · rw [variance_heSingle_eq_zero_of_ae_eq_zero_left D w
          (ae_eq_zero_of_transportCoeff_self_eq_zero hdec hsym hf.to_two hρf0) T, mul_zero]
      · rw [variance_heSingle_eq_zero_of_ae_eq_zero_right D w
          (ae_eq_zero_of_transportCoeff_self_eq_zero hdec hsym hg.to_two hρg0) T, mul_zero]
    have hrhs : ENNReal.ofReal (4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two) * heWeightFactorENNReal w = 0 := by
      rcases hzero_case with hρf0 | hρg0
      · simp [hρf0]
      · simp [hρg0]
    rw [hrhs]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    simp [hvar_zero T hT]

/-- Unconditional finite-or-infinite `ℝ≥0∞` asymptotic variance limit for reversible (self-adjoint)
diffusions phrased with `eLpNorm ... ⊤ < ⊤`. -/
theorem tendsto_variance_heEstimator_of_eLpNorm_top_lt_top_of_selfAdjoint
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    (hsym : ∀ t : ℝ≥0, D.semigroup.hilbertAdjoint t = D.semigroup t)
    {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0)
    (hw_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ w u)
    (hW : eLpNorm (fun θ : ℝ ↦ θ * w (1 - θ)) ⊤ (volume.restrict (Ioc (0 : ℝ) 1)) < ⊤) :
    Tendsto (fun T : ℝ ↦ ENNReal.ofReal (variance (heEstimator X w f g T) P_rep)) atTop
      (𝓝 (ENNReal.ofReal (4 / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two) * heWeightFactorENNReal w)) := by
  have hm : AEStronglyMeasurable (fun θ : ℝ ↦ θ * w (1 - θ))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    by_contra hnot
    have htop : eLpNorm (fun θ : ℝ ↦ θ * w (1 - θ)) ⊤
        (volume.restrict (Ioc (0 : ℝ) 1)) = ⊤ := by simp [eLpNorm, hnot]
    exact absurd htop hW.ne
  have hae : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
      θ * w (1 - θ) ≤
        (eLpNorm (fun θ : ℝ ↦ θ * w (1 - θ)) ⊤ (volume.restrict (Ioc (0 : ℝ) 1))).toReal := by
    have hle := ae_le_eLpNormEssSup (f := fun θ : ℝ ↦ θ * w (1 - θ))
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
    rw [eLpNorm_exponent_top hm] at hW ⊢
    filter_upwards [hle] with θ hθ
    have hto := ENNReal.toReal_mono hW.ne hθ
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hto
    exact (le_abs_self _).trans hto
  exact tendsto_variance_heEstimator_of_essSup_le_of_selfAdjoint hdec hdec4 hsym hrep hf hg
    hF_L4 hG_L4 hchiF hchiG hw_m hw0 hw_nn hae

end CorollaryA4

end Papers.arxiv_2410_00278
end
end
