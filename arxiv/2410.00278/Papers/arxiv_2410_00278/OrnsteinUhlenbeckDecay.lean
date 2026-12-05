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

public import Papers.arxiv_2410_00278.OrnsteinUhlenbeck

import PaperLib.Analysis.SpecialFunctions.Mehler
import PaperLib.Probability.BrownianMotion.StrongMarkov
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.LogSobolev.Hypercontractivity
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Papers.arxiv_2410_00278.HalfEinsteinBias
import Papers.arxiv_2410_00278.HalfEinsteinHelpers
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Independence.CondExp

/-!
# Stationary Ornstein–Uhlenbeck Markov Diffusion, $L^2$/$L^4$ Decay, and Non-Vacuity

Completes the canonical stationary 1D Ornstein–Uhlenbeck `StationaryItoDiffusion` `ouDiffusion`
on `OUSampleSpace` with invariant law $\mathcal{N}(0, 1)$ under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 2 (`\label{as:semigroup_decay}`), Appendix A
  (`\label{as:semigroup_decay_L4}`, `\label{lemma:regularity_asym_var}`), Appendix C.1
  (`\label{appendix:weight_num_ill}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set Polynomial TauCeti TauCeti.Probability
  TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Markov conditional expectation of `ouTraj` -/

private abbrev postShiftedSpace (s : ℝ≥0) : MeasurableSpace SingleWienerSpace := .comap
  (fun w r ↦ shiftedBrownian gluedWienerProcess (fun _ ↦ (s : WithTop ℝ≥0)) r w) inferInstance
private lemma postShiftedSpace_le (s : ℝ≥0) : postShiftedSpace s ≤ MeasurableSpace.pi :=
  (Measurable.of_eval fun r ↦ measurable_shiftedBrownian (fun k ↦
    (isFilteredPreBrownianReal_singleGluedWiener.adapted k).mono (singleWienerFiltration.le k)
      le_rfl) continuous_gluedWienerProcess (isStoppingTime_const singleWienerFiltration s) r
    ).comap_le
private lemma ouTraj_add_shift (γ : ℝ) (s u : ℝ≥0) (ω : OUSampleSpace) :
    ouTraj γ (u + s) ω = Real.exp (-γ * (u : ℝ)) * ouTraj γ s ω + ornsteinUhlenbeckPathwise γ 0
      (Real.sqrt (2 * γ)) 0 (shiftedBrownian gluedWienerProcess (fun _ ↦ (s : WithTop ℝ≥0)))
      u ω.2 := by
  have hcw := continuous_gluedWienerProcess ω.2
  let Ws := shiftedBrownian gluedWienerProcess (fun _ ↦ (s : WithTop ℝ≥0))
  have hco : Continuous fun v : ℝ ↦ ouTraj γ v.toNNReal ω :=
    (continuous_ouTraj γ ω).comp continuous_real_toNNReal
  have hY_eq (r : ℝ≥0) : ouTraj γ (r + s) ω = ouTraj γ s ω - γ * (∫ v in (0 : ℝ)..r,
      ouTraj γ (v.toNNReal + s) ω - 0) + Real.sqrt (2 * γ) * (Ws r ω.2 - Ws 0 ω.2) := by
    let ow := ornsteinUhlenbeckPathwise_eq_integral γ 0 (Real.sqrt (2 * γ)) ω.1 hcw
    have hrs := ow (r + s); have hs := ow s
    have hcomp : ∫ x in (s : ℝ)..(r : ℝ) + s, ouTraj γ x.toNNReal ω =
        ∫ v in (0 : ℝ)..r, ouTraj γ (v.toNNReal + s) ω := by
      simpa only [zero_add] using (intervalIntegral.integral_comp_add_right (fun v : ℝ ↦
        ouTraj γ v.toNNReal ω) (s : ℝ) (a := (0 : ℝ)) (b := r)).symm.trans <|
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [Real.toNNReal_add (uIcc_of_le r.coe_nonneg ▸ hv).1 s.coe_nonneg, Real.toNNReal_coe]
    simp_rw [← ouTraj_apply, sub_zero] at hrs hs ⊢
    rw [NNReal.coe_add, ← intervalIntegral.integral_add_adjacent_intervals
      (hco.intervalIntegrable 0 s) (hco.intervalIntegrable s _), hcomp] at hrs; dsimp only [Ws]
    rw [hrs, hs, shiftedBrownian_zero _ _ ω.2, shiftedBrownian_const _ s r ω.2]; ring
  have hcY : Continuous fun r : ℝ≥0 ↦ ouTraj γ (r + s) ω :=
    (continuous_ouTraj γ ω).comp (continuous_id.add continuous_const)
  rw [congrFun (eq_ornsteinUhlenbeckPathwise_of_integral_eq γ 0 (Real.sqrt (2 * γ)) (ouTraj γ s ω)
    (W := Ws) (ω₀ := ω.2) ((hcw.comp (continuous_id.add continuous_const)).sub continuous_const)
    hcY hY_eq) u, ornsteinUhlenbeckPathwise_apply, ornsteinUhlenbeckPathwise_apply]
  simp only [sub_zero, mul_zero, zero_add]; ring

/-- **Markov conditional expectation identity for `ouTraj`**: for $0 \le s \le t$ and
$\varphi \in L^2(\mathcal{N}(0, 1))$,
$\mathbf{E}[\varphi(X_t) \mid \mathcal{F}_s] = (e^{(t-s)\mathcal{L}}\varphi)(X_s)$ almost
surely under `ouSampleMeasure`. -/
theorem condExp_ouTraj {γ : ℝ} (hγ : 0 < γ) {s t : ℝ≥0} (hst : s ≤ t)
    {φ : ℝ → ℝ} (hφ : MemLp φ 2 (gaussianReal 0 1)) :
    ouSampleMeasure[fun ω ↦ φ (ouTraj γ t ω) | ouFiltration s] =ᵐ[ouSampleMeasure]
      fun ω ↦ (ouContractionSemigroup γ (t - s) (hφ.toLp φ)) (ouTraj γ s ω) := by
  let u := t - s; let Ws := shiftedBrownian gluedWienerProcess (fun _ ↦ (s : WithTop ℝ≥0))
  let inc₀ := ornsteinUhlenbeckPathwise γ 0 (Real.sqrt (2 * γ)) 0 Ws u
  let inc : OUSampleSpace → ℝ := inc₀ ∘ Prod.snd
  have hτ := isStoppingTime_const singleWienerFiltration s
  have hdecomp (ω) : ouTraj γ t ω = Real.exp (-γ * (u : ℝ)) * ouTraj γ s ω + inc ω :=
    tsub_add_cancel_of_le hst ▸ ouTraj_add_shift γ s u ω
  have hinc₀_sm : StronglyMeasurable[postShiftedSpace s] inc₀ :=
    stronglyAdapted_ornsteinUhlenbeckPathwise γ 0 (Real.sqrt (2 * γ)) 0 (ℱ := ⟨fun _ ↦
      postShiftedSpace s, fun _ _ _ ↦ le_rfl, fun _ ↦ postShiftedSpace_le s⟩) (fun r ↦
      ((measurable_pi_apply r).comp (f := fun w r' ↦ Ws r' w) (Measurable.of_comap_le
        (le_rfl : postShiftedSpace s ≤ _))).stronglyMeasurable) (fun w ↦
      ((continuous_gluedWienerProcess w).comp (continuous_id.add continuous_const)).sub
        continuous_const) u
  have hinc_meas : Measurable[(postShiftedSpace s).comap Prod.snd] inc :=
    hinc₀_sm.measurable.comp (Measurable.of_comap_le le_rfl)
  have hind_inc : Indep (.comap inc Real.measurableSpace) (ouFiltration s) ouSampleMeasure :=
    indep_of_indep_of_le_left (indep_comap_snd_ouFiltration (postShiftedSpace_le s) s
      (indep_of_indep_of_le_right
        (isFilteredPreBrownianReal_singleGluedWiener.indep_shiftedBrownian_stoppedMeasurableSpace
          continuous_gluedWienerProcess hτ (.of_forall fun _ ↦ WithTop.coe_ne_top))
        (IsStoppingTime.measurableSpace_const singleWienerFiltration s).ge)) hinc_meas.comap_le
  let b_u := Real.sqrt (1 - Real.exp (-2 * γ * (u : ℝ)))
  have hlaw_inc_eq : ouSampleMeasure.map inc = (gaussianReal 0 1).map (fun r ↦ b_u * r) := by
    have hl := (isFilteredPreBrownianReal_singleGluedWiener.isBrownianReal_shiftedBrownian
      (.of_forall continuous_gluedWienerProcess) hτ (.of_forall fun _ ↦ WithTop.coe_ne_top)
      ).hasLaw_ornsteinUhlenbeckPathwise hγ 0 (Real.sqrt (2 * γ)) 0 u
    have hmap := by simpa only [zero_add, mul_zero, add_zero, mul_one] using
      gaussianReal_map_const_add_const_mul 0 1 0 b_u
    rw [show ornsteinUhlenbeckMean γ 0 u 0 = 0 by simp [ornsteinUhlenbeckMean_apply]] at hl
    rw [← Measure.map_map (hinc₀_sm.measurable.mono (postShiftedSpace_le s) le_rfl)
      measurable_snd, ouSampleMeasure_def, MeasurePreserving.map_eq measurePreserving_snd,
      hl.map_eq, hmap]
    congr 1; apply NNReal.coe_injective; rw [NNReal.coe_mk, coe_ornsteinUhlenbeckVar hγ
      u.coe_nonneg (Real.sqrt (2 * γ)), Real.sq_sqrt (by positivity), Real.sq_sqrt (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by nlinarith [hγ.le, u.coe_nonneg]))), div_self (by positivity)]
    ring
  let f : ℝ × ℝ → ℝ := fun p ↦ (hφ.toLp φ : ℝ → ℝ) (Real.exp (-γ * (u : ℝ)) * p.1 + p.2)
  have hf_sm : StronglyMeasurable f := (Lp.stronglyMeasurable (hφ.toLp φ)).comp_measurable
    ((measurable_const.mul measurable_fst).add measurable_snd)
  refine (condExp_congr_ae ((ae_eq_comp_of_hasLaw (hasLaw_ouTraj hγ t) hφ.coeFn_toLp.symm).mono
    fun ω hω ↦ by dsimp only [f]; rwa [← hdecomp ω])).trans
    ((condExp_comp_prodMk_ae_eq_integral_of_indep (ouFiltration.le s)
      (stronglyAdapted_ouTraj γ s).measurable (hinc_meas.mono ((MeasurableSpace.comap_mono
        (postShiftedSpace_le s)).trans measurable_snd.comap_le) le_rfl) hind_inc hf_sm
      (((hasLaw_ouTraj hγ t).integrable_comp ((Lp.memLp (hφ.toLp φ)).integrable one_le_two)).congr
        (.of_forall fun ω ↦ by dsimp [f]; rw [← hdecomp ω]))).trans ?_)
  filter_upwards [ae_eq_comp_of_hasLaw (hasLaw_ouTraj hγ s)
    (coeFn_ouContractionSemigroup hγ.le u (hφ.toLp φ))] with ω hω
  rw [hlaw_inc_eq, integral_map (f := fun y : ℝ ↦ f (ouTraj γ s ω, y))
    (measurable_const_mul b_u).aemeasurable
    (hf_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  dsimp [f, b_u]; rw [neg_mul, mul_assoc (-2), ← mehler_def]; exact hω.symm

/-! ### 2. Itô–Dynkin decomposition on the generator domain of `ouContractionSemigroup` -/

private abbrev ouSCS (γ : ℝ) := (ouContractionSemigroup γ).toStronglyContinuousSemigroup
private abbrev ouDom (γ : ℝ) := ↥(ouSCS γ).domain
private def ouGenLM (γ : ℝ) : ouDom γ →ₗ[ℝ] Lp ℝ 2 (gaussianReal 0 1) where
  toFun Φ := (ouSCS γ).generator ⟨Φ.1, (ouSCS γ).generator_domain.symm ▸ Φ.2⟩
  map_add' _ _ := by convert (ouSCS γ).generator.map_add ⟨_, _⟩ ⟨_, _⟩
  map_smul' c _ := by convert (ouSCS γ).generator.map_smul c ⟨_, _⟩
private lemma ouGenLM_apply (γ : ℝ) (Φ : ouDom γ) :
    ouGenLM γ Φ = (ouSCS γ).generator ⟨Φ.1, (ouSCS γ).generator_domain.symm ▸ Φ.2⟩ := rfl
private lemma ae_continuous_ouBrownian (k : Unit) :
    ∀ᵐ ω ∂ouSampleMeasure, Continuous (fun t ↦ ouBrownian k t ω) := .of_forall fun ω ↦
  (continuous_gluedWienerProcess ω.2).congr fun t ↦ (ouBrownian_apply k t ω).symm
private lemma norm_sq_lp_two {α : Type*} [MeasurableSpace α] {ν : Measure α} (φ : Lp ℝ 2 ν) :
    ‖φ‖ ^ 2 = ∫ x, (φ x) ^ 2 ∂ν := (real_inner_self_eq_norm_sq φ).symm.trans <|
  (L2.inner_def φ φ).trans <| integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
private lemma ae_prod_ouTraj_eq_of_ae_eq {γ : ℝ} (hγ : 0 < γ) (ν : Measure ℝ≥0) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[gaussianReal 0 1] g) : (fun p : ℝ≥0 × OUSampleSpace ↦ f (ouTraj γ p.1 p.2))
      =ᵐ[ν.prod ouSampleMeasure] fun p ↦ g (ouTraj γ p.1 p.2) := by
  let N := toMeasurable (gaussianReal 0 1) {x | f x ≠ g x}
  have hNm := measurableSet_toMeasurable (gaussianReal 0 1) {x | f x ≠ g x}
  have hψm : Measurable (fun p : ℝ≥0 × OUSampleSpace ↦ ouTraj γ p.1 p.2) :=
    (isStronglyPredictable_ouTraj γ).measurable.mono ouFiltration.predictable_le_prod le_rfl
  refine measure_mono_null (t := (fun p : ℝ≥0 × OUSampleSpace ↦ ouTraj γ p.1 p.2) ⁻¹' N)
    (fun _ hp ↦ subset_toMeasurable _ _ hp) ?_
  rw [Measure.prod_apply (hNm.preimage hψm), lintegral_eq_zero_iff'
    (measurable_measure_prodMk_left (hNm.preimage hψm)).aemeasurable]
  exact .of_forall fun s ↦ (Measure.map_apply_of_aemeasurable (hasLaw_ouTraj hγ s).aemeasurable
    hNm).symm.trans (by rw [(hasLaw_ouTraj hγ s).map_eq, measure_toMeasurable]; exact hfg)
private lemma ae_nnvolume_ae_ouTraj_eq_of_ae_eq {γ : ℝ} (hγ : 0 < γ) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[gaussianReal 0 1] g) : ∀ᵐ ω ∂ouSampleMeasure,
      ∀ᵐ s : ℝ≥0 ∂nnvolume, f (ouTraj γ s ω) = g (ouTraj γ s ω) :=
  Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ouSampleMeasure)
    (ν := nnvolume)).quasiMeasurePreserving.ae_eq_comp (ae_prod_ouTraj_eq_of_ae_eq hγ _ hfg))
private lemma brownianIntegrable_comp_ouTraj {γ : ℝ} (hγ : 0 < γ)
    (ψ : Lp ℝ 2 (gaussianReal 0 1)) :
    BrownianIntegrable ouFiltration ouSampleMeasure (fun s ω ↦ ψ (ouTraj γ s ω)) := by
  have hp : IsStronglyPredictable ouFiltration (fun s ω ↦ ψ (ouTraj γ s ω)) :=
    ((Lp.stronglyMeasurable ψ).measurable.comp
      (isStronglyPredictable_ouTraj γ).measurable).stronglyMeasurable
  refine ⟨hp, fun T ↦ ?_⟩; rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hm : AEStronglyMeasurable _ ((timeMeasure T).prod ouSampleMeasure) :=
    (hp.mono ouFiltration.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ (hm.aemeasurable.pow_const 2).eNorm]
  simp_rw [Function.uncurry_apply_pair, fun s ↦ (hasLaw_ouTraj hγ s).lintegral_comp
    ((Lp.stronglyMeasurable ψ).measurable.pow_const 2).eNorm.aemeasurable, lintegral_const]
  exact ENNReal.mul_lt_top (Lp.memLp ψ).integrable_sq.hasFiniteIntegral (measure_lt_top _ _)
private lemma integral_sq_comp_ouTraj {γ : ℝ} (hγ : 0 < γ) (ψ : Lp ℝ 2 (gaussianReal 0 1))
    (s : ℝ≥0) : ∫ ω, (ψ (ouTraj γ s ω)) ^ 2 ∂ouSampleMeasure = ‖ψ‖ ^ 2 :=
  ((hasLaw_ouTraj hγ s).integral_comp ((Lp.stronglyMeasurable ψ).measurable.pow_const
    2).aestronglyMeasurable).trans (norm_sq_lp_two ψ).symm
private lemma integral_sq_comp_ouTraj_timeMeasure {γ : ℝ} (hγ : 0 < γ)
    (ψ : Lp ℝ 2 (gaussianReal 0 1)) (T : ℝ≥0) :
    ∫ p, (ψ (ouTraj γ p.1 p.2)) ^ 2 ∂((timeMeasure T).prod ouSampleMeasure) = (T : ℝ) * ‖ψ‖ ^ 2 :=
  (integral_prod _ ((brownianIntegrable_comp_ouTraj hγ ψ).memLp_timeMeasure T
    ).integrable_sq).trans (by simp_rw [Function.uncurry_apply_pair, integral_sq_comp_ouTraj hγ ψ,
    integral_const, smul_eq_mul, Measure.real, timeMeasure_eq_nnvolume_restrict,
    Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal])
private lemma memLp_and_integral_sq_Ioc_comp_ouTraj {γ : ℝ} (hγ : 0 < γ)
    (ψ : Lp ℝ 2 (gaussianReal 0 1)) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, ψ (ouTraj γ s ω) ∂nnvolume) 2 ouSampleMeasure ∧
      ∫ ω, (∫ s in Set.Ioc 0 t, ψ (ouTraj γ s ω) ∂nnvolume) ^ 2 ∂ouSampleMeasure ≤
        (t : ℝ) * ((t : ℝ) * ‖ψ‖ ^ 2) := by
  have hbi := brownianIntegrable_comp_ouTraj hγ ψ
  have hi : Integrable (fun p : ℝ≥0 × OUSampleSpace ↦ (ψ (ouTraj γ p.1 p.2)) ^ 2)
      ((timeMeasure t).prod ouSampleMeasure) := (hbi.memLp_timeMeasure t).integrable_sq
  have hsm :=
    ((isStronglyPredictable_integral_Ioc hbi.1).stronglyAdapted t).mono (ouFiltration.le t)
  have hdom := hi.integral_prod_right.const_mul (t : ℝ)
  simp_rw [timeMeasure_eq_nnvolume_restrict] at hdom
  have hpt : ∀ᵐ ω ∂ouSampleMeasure, (∫ s in Set.Ioc 0 t, ψ (ouTraj γ s ω) ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Set.Ioc 0 t, (ψ (ouTraj γ s ω)) ^ 2 ∂nnvolume :=
    hbi.locallyBrownianIntegrable.ae_memLp.mono fun ω hmem ↦ by
      rw [← sq_abs, ← Real.norm_eq_abs]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
      simpa only [Real.norm_eq_abs, sq_abs] using sq_setIntegral_Ioc_abs_le (by
        simpa only [timeMeasure_def, NNReal.comap_volume_restrict_Ioc] using hmem t)
  have hsq := hdom.mono' (hsm.pow 2).aestronglyMeasurable (hpt.mono fun _ hω ↦ by
    dsimp only [Pi.pow_apply]; rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hsq,
    (integral_mono_ae hsq hdom hpt).trans_eq ?_⟩
  rw [integral_const_mul]; simp_rw [← timeMeasure_eq_nnvolume_restrict]
  rw [← integral_prod_symm _ hi, integral_sq_comp_ouTraj_timeMeasure hγ ψ t]
private lemma isItoProcess_ouTraj (γ : ℝ) :
    IsItoProcess ouFiltration (ouBrownian ()) ouSampleMeasure (ouTraj γ)
      (fun s ω ↦ -γ * ouTraj γ s ω) (fun _ _ ↦ Real.sqrt (2 * γ)) := by
  let hW := isFilteredPreBrownianReal_ouBrownian; have hcw := ae_continuous_ouBrownian ()
  refine ⟨hW, hcw, isStronglyPredictable_ouTraj γ, .of_forall (continuous_ouTraj γ),
    stronglyMeasurable_const.mul (isStronglyPredictable_ouTraj γ),
    .of_forall fun ω _ ↦ (continuous_const.mul (continuous_ouTraj γ ω)).integrableOn_Ioc,
    (locallyBrownianIntegrable_const_iff (P := ouSampleMeasure)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_const_indist hcw
    (ξ := fun _ : OUSampleSpace ↦ Real.sqrt (2 * γ)) stronglyMeasurable_const] with ω hω t
  have hid := ornsteinUhlenbeckPathwise_eq_integral γ 0 (Real.sqrt (2 * γ)) ω.1
    (continuous_gluedWienerProcess ω.2) t
  simp_rw [← ouTraj_apply, ← ouBrownian_apply (), sub_zero] at hid
  rw [ouTraj_zero, integral_const_mul, hω t, hid,
    intervalIntegral_toNNReal_eq_nnvolume (fun s ↦ ouTraj γ s ω) t.coe_nonneg,
    Real.toNNReal_coe]; ring
private def ouItoRHS (γ : ℝ) (Φ : ouDom γ) (t : ℝ≥0) (ω : OUSampleSpace) : ℝ :=
  Φ.1 (ouTraj γ 0 ω) + (∫ s in Set.Ioc 0 t, (ouGenLM γ Φ) (ouTraj γ s ω) ∂nnvolume) +
    isFilteredPreBrownianReal_ouBrownian.itoIntegral
      (fun s ω' ↦ ouDiffGrad γ Φ () (ouTraj γ s ω')) t ω
private lemma coeFn_smul_add {u v : Lp ℝ 2 (gaussianReal 0 1)} (a b : ℝ) :
    ((a • u + b • v : Lp ℝ 2 (gaussianReal 0 1)) : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
      fun x ↦ a * u x + b * v x :=
  (Lp.coeFn_add (a • u) (b • v) |>.and ((Lp.coeFn_smul a u).and (Lp.coeFn_smul b v))).mono
    fun _ ⟨h1, h2, h3⟩ ↦ by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h3] using h1
private lemma ouItoRHS_smul_add {γ : ℝ} (hγ : 0 < γ) (a b : ℝ) (Φ Ψ : ouDom γ) (t : ℝ≥0) :
    ouItoRHS γ (a • Φ + b • Ψ) t =ᵐ[ouSampleMeasure] a • ouItoRHS γ Φ t + b • ouItoRHS γ Ψ t := by
  let hW := isFilteredPreBrownianReal_ouBrownian; have hcw := ae_continuous_ouBrownian ()
  have hbΦ := brownianIntegrable_comp_ouTraj hγ (ouDiffGrad γ Φ ())
  have hbΨ := brownianIntegrable_comp_ouTraj hγ (ouDiffGrad γ Ψ ())
  have hL_ae : (ouGenLM γ (a • Φ + b • Ψ) : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
      fun x ↦ a * ouGenLM γ Φ x + b * ouGenLM γ Ψ x := by
    rw [map_add, map_smul, map_smul]; exact coeFn_smul_add a b
  have hD_ae : (ouDiffGrad γ (a • Φ + b • Ψ) () : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
      fun x ↦ a * ouDiffGrad γ Φ () x + b * ouDiffGrad γ Ψ () x := by
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]; exact coeFn_smul_add a b
  filter_upwards [ae_eq_comp_of_hasLaw (hasLaw_ouTraj hγ 0)
      (coeFn_smul_add (u := Φ.1) (v := Ψ.1) a b),
    (brownianIntegrable_comp_ouTraj hγ (ouGenLM γ Φ)).locallyBrownianIntegrable.ae_integrableOn,
    (brownianIntegrable_comp_ouTraj hγ (ouGenLM γ Ψ)).locallyBrownianIntegrable.ae_integrableOn,
    ae_nnvolume_ae_ouTraj_eq_of_ae_eq hγ hL_ae,
    (hW.itoIntegral_const_mul_indist hcw hbΦ a).ae_eq_eval t,
    (hW.itoIntegral_const_mul_indist hcw hbΨ b).ae_eq_eval t,
    (hW.itoIntegral_add_indist hcw (hbΦ.const_mul a) (hbΨ.const_mul b)).ae_eq_eval t,
    (hW.itoIntegral_congr_indist hcw (brownianIntegrable_comp_ouTraj hγ (ouDiffGrad γ
      (a • Φ + b • Ψ) ())) ((hbΦ.const_mul a).isStronglyPredictable.add
      (hbΨ.const_mul b).isStronglyPredictable) fun T ↦
      ae_prod_ouTraj_eq_of_ae_eq hγ (timeMeasure T) hD_ae).ae_eq_eval t] with
    ω h0 hΦi hΨi hLs ha hb hab hc
  simp only [ouItoRHS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.add_def] at ha hb hab ⊢
  rw [show (a • Φ + b • Ψ).1 (ouTraj γ 0 ω) = a * Φ.1 (ouTraj γ 0 ω) + b * Ψ.1 (ouTraj γ 0 ω)
    from h0, setIntegral_congr_ae measurableSet_Ioc (hLs.mono fun _ hs _ ↦ hs), integral_add
    ((hΦi t).const_mul a) ((hΨi t).const_mul b), integral_const_mul, integral_const_mul, hc,
    hab, ha, hb]; ring
private lemma ouItoRHS_eq_basis {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (t : ℝ≥0) :
    ouItoRHS γ ⟨gaussianHermiteHilbertBasis ℝ n, gaussianHermiteHilbertBasis_mem_ouDomain γ n⟩ t
      =ᵐ[ouSampleMeasure] fun ω ↦ (gaussianHermiteHilbertBasis ℝ n) (ouTraj γ t ω) := by
  let hW := isFilteredPreBrownianReal_ouBrownian; have hcw := ae_continuous_ouBrownian ()
  let c_n := Real.sqrt (n.factorial : ℝ); let F : ℝ → ℝ := fun x ↦ aeval x (hermite n) / c_n
  have hF_c2 : ContDiff ℝ 2 F := ((hermite n).contDiff_aeval 2).div_const c_n
  let Φn : ouDom γ := ⟨_, gaussianHermiteHilbertBasis_mem_ouDomain γ n⟩
  have hF_ae : F =ᵐ[gaussianReal 0 1] (gaussianHermiteHilbertBasis ℝ n : ℝ → ℝ) :=
    (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) n).symm
  have hL_ae : (fun x ↦ (-γ * (n : ℝ)) * F x) =ᵐ[gaussianReal 0 1] (ouGenLM γ Φn : ℝ → ℝ) := by
    rw [ouGenLM_apply, ouGenerator_gaussianHermiteHilbertBasis hγ.le n]
    exact (hF_ae.and (Lp.coeFn_smul (-γ * (n : ℝ)) (gaussianHermiteHilbertBasis ℝ n))).mono
      fun _ ⟨hx1, hx2⟩ ↦ by dsimp only; rw [hx2, Pi.smul_apply, smul_eq_mul, hx1]
  have hD_ae : (fun x ↦ deriv F x * Real.sqrt (2 * γ)) =ᵐ[gaussianReal 0 1]
      (ouDiffGrad γ Φn () : ℝ → ℝ) := (coeFn_ouDiffGrad_gaussianHermiteHilbertBasis hγ.le n
    ()).mono fun _ hx ↦ by dsimp only [F, c_n]; rw [hx]; ring
  have hD_bi : BrownianIntegrable ouFiltration ouSampleMeasure
      (fun s ω ↦ deriv F (ouTraj γ s ω) * Real.sqrt (2 * γ)) :=
    (brownianIntegrable_comp_ouTraj hγ (ouDiffGrad γ Φn ())).congr
      (((hF_c2.continuous_deriv one_le_two).measurable.mul_const (Real.sqrt (2 * γ))).comp
        (isStronglyPredictable_ouTraj γ).measurable).stronglyMeasurable fun T ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      exact ae_prod_ouTraj_eq_of_ae_eq hγ (timeMeasure T) hD_ae.symm
  filter_upwards [((isItoProcess_ouTraj γ).comp_contDiff hF_c2).eq_indist.ae_eq_eval t,
    (hW.localItoIntegral_eq_itoIntegral_indist hcw hD_bi).ae_eq_eval t,
    (hW.itoIntegral_congr_indist hcw hD_bi (brownianIntegrable_comp_ouTraj hγ (ouDiffGrad γ Φn
      ())).isStronglyPredictable (fun T ↦ ae_prod_ouTraj_eq_of_ae_eq hγ (timeMeasure T)
      hD_ae)).ae_eq_eval t, ae_eq_comp_of_hasLaw (hasLaw_ouTraj hγ t) hF_ae,
    ae_eq_comp_of_hasLaw (hasLaw_ouTraj hγ 0) hF_ae, ae_nnvolume_ae_ouTraj_eq_of_ae_eq hγ hL_ae]
    with ω heq hloc hc_it ht0 h00 ha0
  rw [ht0] at heq; rw [heq, h00, hloc, hc_it]; dsimp only [ouItoRHS]; congr 2
  refine setIntegral_congr_ae measurableSet_Ioc (ha0.mono fun s hs _ ↦ ?_); rw [← hs]
  have hgen := ornsteinUhlenbeckGenerator_aeval_hermite hγ.le n (ouTraj γ s ω)
  rw [ornsteinUhlenbeckGenerator_apply, Real.sq_sqrt (by positivity), sub_zero] at hgen
  rw [show deriv F = fun x ↦ deriv (fun y ↦ aeval y (hermite n)) x / c_n from funext fun _ ↦
    deriv_div_const c_n, deriv_div_const, Real.sq_sqrt (by positivity)]
  dsimp only [F]; linear_combination -hgen / c_n
private lemma tendsto_eLpNorm_comp_ouTraj {γ : ℝ} (hγ : 0 < γ)
    {u : ℕ → Lp ℝ 2 (gaussianReal 0 1)} (hu : Tendsto u atTop (𝓝 0)) (t : ℝ≥0) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ u N (ouTraj γ t ω)) 2 ouSampleMeasure) atTop (𝓝 0) :=
  tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun N ↦ (hasLaw_ouTraj hγ t).memLp_comp
    (Lp.memLp (u N))) (by simp_rw [integral_sq_comp_ouTraj hγ]; simpa using hu.norm.pow 2)

/-- **Itô–Dynkin trajectory decomposition for `ouTraj`**: every
$\Phi \in \mathcal{D}(\mathcal{L})$ admits a continuous $L^2$ Itô modification with drift
$(\mathcal{L}\Phi)(X_s)$ and diffusion $(D_\sigma\Phi)(X_s)$. -/
theorem exists_ito_modification_ou {γ : ℝ} (hγ : 0 < γ)
    (Φ : ↥(ouContractionSemigroup γ).toStronglyContinuousSemigroup.domain) :
    ∃ Y : ℝ≥0 → OUSampleSpace → ℝ,
      (∀ t : ℝ≥0, Y t =ᵐ[ouSampleMeasure]
        fun ω ↦ (Φ : Lp ℝ 2 (gaussianReal 0 1)) (ouTraj γ t ω)) ∧
      IsMultiItoProcess ouFiltration ouBrownian ouSampleMeasure
        (fun k ↦ isFilteredIndepPreBrownian_ouBrownian.coord_isFilteredPreBrownianReal k)
        Y (fun ω ↦ (Φ : Lp ℝ 2 (gaussianReal 0 1)) (ouTraj γ 0 ω))
        (fun s ω ↦ ((ouContractionSemigroup γ).toStronglyContinuousSemigroup.generator
          ⟨(Φ : Lp ℝ 2 (gaussianReal 0 1)),
            (ouContractionSemigroup γ).toStronglyContinuousSemigroup.generator_domain.symm ▸
              Φ.2⟩) (ouTraj γ s ω))
        (fun k s ω ↦ (ouDiffGrad γ Φ k) (ouTraj γ s ω)) := by
  let hW := isFilteredPreBrownianReal_ouBrownian; have hcw := ae_continuous_ouBrownian ()
  have ha_bi := brownianIntegrable_comp_ouTraj hγ (ouGenLM γ Φ)
  have hb_bi := brownianIntegrable_comp_ouTraj hγ (ouDiffGrad γ Φ ())
  have hX0_sm : StronglyMeasurable[ouFiltration 0] (fun ω ↦ Φ.1 (ouTraj γ 0 ω)) :=
    (Lp.stronglyMeasurable Φ.1).comp_measurable (stronglyAdapted_ouTraj γ 0).measurable
  have hX0_mem := (hasLaw_ouTraj hγ 0).memLp_comp (Lp.memLp Φ.1)
  refine ⟨ouItoRHS γ Φ, fun t ↦ ?_, (isMultiItoProcess_iff ..).mpr ⟨hX0_sm, hX0_mem,
    ((StronglyAdapted.isStronglyPredictable_of_continuous (ℱ := ouFiltration)
      (u := fun _ ω ↦ Φ.1 (ouTraj γ 0 ω)) (fun _ ↦ hX0_sm.mono (ouFiltration.mono zero_le))
      fun _ ↦ continuous_const).add (isStronglyPredictable_integral_Ioc ha_bi.1)).add
      (hW.isStronglyPredictable_itoIntegral hcw hb_bi),
    (ha_bi.locallyBrownianIntegrable.ae_integrableOn.and (hW.ae_continuous_itoIntegral hcw
      hb_bi)).mono fun _ ⟨hω, hc2⟩ ↦ (continuous_const.add
      (continuous_integral_Ioc_of_forall_integrable hω)).add hc2,
    fun t ↦ (hX0_mem.add (memLp_and_integral_sq_Ioc_comp_ouTraj hγ (ouGenLM γ Φ) t).1).add
      (hW.memLp_itoIntegral hcw hb_bi t), ha_bi, fun k ↦ by cases k; exact hb_bi,
    fun _ ↦ .of_forall fun _ ↦ by simp [ouItoRHS, ouGenLM]⟩⟩
  let b := gaussianHermiteHilbertBasis ℝ; let c (n : ℕ) := ⟪b n, Φ.1⟫_ℝ
  let Φ_bas (n : ℕ) : ouDom γ := ⟨b n, gaussianHermiteHilbertBasis_mem_ouDomain γ n⟩
  let Φ_N (N : ℕ) : ouDom γ := ∑ n ∈ Finset.range N, c n • Φ_bas n; let Δ (N : ℕ) := Φ_N N - Φ
  have happrox (N : ℕ) :
      ouItoRHS γ (Φ_N N) t =ᵐ[ouSampleMeasure] fun ω ↦ (Φ_N N).1 (ouTraj γ t ω) := by
    induction N with
    | zero =>
      filter_upwards [ouItoRHS_smul_add hγ 0 0 (0 : ouDom γ) 0 t, ae_eq_comp_of_hasLaw
        (hasLaw_ouTraj hγ t) (Lp.coeFn_zero ℝ 2 (gaussianReal 0 1))] with ω h1 h2
      simp only [zero_smul, add_zero, Pi.add_apply, Pi.zero_apply] at h1 h2
      simpa [Φ_N] using h1.trans h2.symm
    | succ k ih =>
      rw [show Φ_N (k + 1) = (1 : ℝ) • Φ_N k + c k • Φ_bas k by simp [Φ_N, Finset.sum_range_succ]]
      filter_upwards [ouItoRHS_smul_add hγ 1 (c k) (Φ_N k) (Φ_bas k) t, ouItoRHS_eq_basis hγ k t,
        ih, ae_eq_comp_of_hasLaw (hasLaw_ouTraj hγ t) (coeFn_smul_add (u := (Φ_N k).1) (v := b k)
        1 (c k))] with ω hs hbas h_ih hcoe
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at hs hcoe
      rw [hs, h_ih, hbas]; exact hcoe.symm
  have htend_Φ : Tendsto (fun N ↦ (Δ N).1) atTop (𝓝 0) := by
    simpa [Δ, Φ_N, Φ_bas, c, b.repr_apply_apply] using
      (b.hasSum_repr Φ.1).tendsto_sum_nat.sub (tendsto_const_nhds (x := Φ.1))
  have htend_L : Tendsto (fun N ↦ ouGenLM γ (Δ N)) atTop (𝓝 0) := by
    have hL (N) : ouGenLM γ (Φ_N N) = ∑ n ∈ Finset.range N, ⟪b n, ouGenLM γ Φ⟫_ℝ • b n := by
      simp only [Φ_N, map_sum, map_smul, ouGenLM_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ouGenerator_gaussianHermiteHilbertBasis hγ.le n, smul_smul, inner_ouGenerator_eq γ Φ n,
        Real.coe_toNNReal γ hγ.le]; congr 1; dsimp [c]; ring
    simp_rw [Δ, map_sub, hL]
    simpa [b.repr_apply_apply] using
      (b.hasSum_repr (ouGenLM γ Φ)).tendsto_sum_nat.sub (tendsto_const_nhds (x := ouGenLM γ Φ))
  have htend_D : Tendsto (fun N ↦ ‖ouDiffGrad γ (Δ N) ()‖ ^ 2) atTop (𝓝 0) := by
    have heq (N) : ‖ouDiffGrad γ (Δ N) ()‖ ^ 2 = 2 * ⟪(Δ N).1, -ouGenLM γ (Δ N)⟫_ℝ := by
      rw [norm_sq_lp_two]; simpa only [Fintype.sum_unique, ouGenLM_apply] using
        integral_ouDiffGrad_sq_eq hγ.le (Δ N)
    simp_rw [heq]; simpa using (htend_Φ.inner htend_L.neg).const_mul (2 : ℝ)
  let hL_mem (N) := memLp_and_integral_sq_Ioc_comp_ouTraj hγ (ouGenLM γ (Δ N)) t
  let hbN (N) := brownianIntegrable_comp_ouTraj hγ (ouDiffGrad γ (Δ N) ())
  have hl2 := tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun N ↦ (hL_mem N).1)
    (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ (hL_mem N).2)
      (by simpa using ((htend_L.norm.pow 2).const_mul (t : ℝ)).const_mul (t : ℝ)))
  have hl3 := tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
    (fun N ↦ hW.memLp_itoIntegral hcw (hbN N) t) (by
      simp_rw [fun N ↦ hW.integral_sq_itoIntegral hcw (hbN N) t,
        integral_sq_comp_ouTraj_timeMeasure hγ]; simpa using htend_D.const_mul (t : ℝ))
  refine (ae_eq_of_tendsto_eLpNorm_two (fun N ↦ (hasLaw_ouTraj hγ t).memLp_comp (Lp.memLp _))
    ((hasLaw_ouTraj hγ t).memLp_comp (Lp.memLp Φ.1)) ((hX0_mem.add
      (memLp_and_integral_sq_Ioc_comp_ouTraj hγ (ouGenLM γ Φ) t).1).add
      (hW.memLp_itoIntegral hcw hb_bi t)) ((tendsto_eLpNorm_comp_ouTraj hγ htend_Φ t).congr
      fun N ↦ eLpNorm_congr_ae (ae_eq_comp_of_hasLaw (hasLaw_ouTraj hγ t)
      (Lp.coeFn_sub (Φ_N N).1 Φ.1))) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa only [add_zero] using ((tendsto_eLpNorm_comp_ouTraj hγ htend_Φ 0).add hl2).add hl3)
      (fun _ ↦ zero_le) fun N ↦ ?_)).symm
  have hcongr : (fun ω ↦ (Φ_N N).1 (ouTraj γ t ω)) - ouItoRHS γ Φ t =ᵐ[ouSampleMeasure]
      ouItoRHS γ (Δ N) t := (happrox N).and (ouItoRHS_smul_add hγ 1 (-1) (Φ_N N) Φ t) |>.mono
    fun ω ⟨ha, hs⟩ ↦ by simp only [Δ, sub_eq_add_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      one_smul, neg_one_smul] at ha hs ⊢; linarith
  exact (eLpNorm_congr_ae hcongr).trans_le ((eLpNorm_add_le one_le_two).trans
    (add_le_add (eLpNorm_add_le (f := fun ω ↦ (Δ N).1 (ouTraj γ 0 ω)) one_le_two) le_rfl))

/-! ### 3. Complete `ouDiffusion`, $L^2_0(\mu)$ decay, and $L^4_0(\mu)$ decay -/

/-- Canonical stationary one-dimensional Ornstein–Uhlenbeck `StationaryItoDiffusion` on
`OUSampleSpace` with invariant law $\mathcal{N}(0, 1)$ for any rate $\gamma > 0$. -/
def ouDiffusion {γ : ℝ} (hγ : 0 < γ) :
    StationaryItoDiffusion (gaussianReal 0 1) ouFiltration ouBrownian ouSampleMeasure where
  isFilteredIndepPreBrownian := isFilteredIndepPreBrownian_ouBrownian
  ae_continuous_W := ae_continuous_ouBrownian; semigroup := ouContractionSemigroup γ
  semigroup_const_one := ouContractionSemigroup_const_one γ; diffGrad := ouDiffGrad γ
  integral_semigroup := integral_ouContractionSemigroup γ; traj := ouTraj γ
  semigroup_nonneg _ _ hφ := ouContractionSemigroup_nonneg γ _ hφ
  integral_chi_eq := integral_ouDiffGrad_sq_eq hγ.le; hasLaw_traj := hasLaw_ouTraj hγ
  adapted_traj := (stronglyAdapted_ouTraj γ).adapted
  measurable_predictable_traj := (isStronglyPredictable_ouTraj γ).measurable
  condExp_traj _ _ hst _ hφ := condExp_ouTraj hγ hst hφ
  exists_ito_modification := exists_ito_modification_ou hγ

@[simp] lemma ouDiffusion_semigroup {γ : ℝ} (hγ : 0 < γ) :
    (ouDiffusion hγ).semigroup = ouContractionSemigroup γ := by rfl
@[simp] lemma ouDiffusion_diffGrad_apply {γ : ℝ} (hγ : 0 < γ)
    (Φ : ↥(ouDiffusion hγ).generatorDomain) (hΦ : (Φ : Lp ℝ 2 (gaussianReal 0 1)) ∈
      (ouContractionSemigroup γ).toStronglyContinuousSemigroup.domain) :
    (ouDiffusion hγ).diffGrad Φ = ouDiffGrad γ ⟨Φ, hΦ⟩ := by rfl
@[simp] lemma ouDiffusion_traj {γ : ℝ} (hγ : 0 < γ) : (ouDiffusion hγ).traj = ouTraj γ := by rfl
private lemma gaussianHermiteHilbertBasis_zero_eq_const :
    gaussianHermiteHilbertBasis ℝ 0 = constLpTwo (gaussianReal 0 1) 1 := Lp.ext_iff.mpr <|
  (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 0 |>.and (coeFn_constLpTwo (gaussianReal 0 1)
    1)).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2]
private lemma semigroupDecayL2_mehler (s : ℝ≥0) {φ : Lp ℝ 2 (gaussianReal 0 1)}
    (hφ : φ ∈ meanZeroLp ℝ (gaussianReal 0 1)) :
    ‖mehlerContractionSemigroup s φ‖ ≤ Real.exp (-(s : ℝ)) * ‖φ‖ := by
  let b := gaussianHermiteHilbertBasis ℝ
  have h0 : ⟪b 0, φ⟫_ℝ = 0 := by rw [gaussianHermiteHilbertBasis_zero_eq_const, real_inner_comm,
    inner_constLpTwo_one, (mem_meanZeroLp_iff ℝ (gaussianReal 0 1)).mp hφ]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [← b.tsum_norm_sq_inner _, mul_pow, ← b.tsum_norm_sq_inner φ, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (b.summable_norm_sq_inner _)
    ((b.summable_norm_sq_inner φ).mul_left _)
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContractionSemigroup.hilbertAdjoint_apply,
    hilbertAdjoint_mehlerContractionSemigroup,
    mehlerContractionSemigroup_gaussianHermiteHilbertBasis, real_inner_smul_left]
  rcases n with _ | m
  · rw [h0]; simp
  · simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr
      (by push_cast; nlinarith [s.coe_nonneg, Nat.cast_nonneg (α := ℝ) m])) 2) (sq_nonneg _)

/-- Sharp exponential decay of the Ornstein–Uhlenbeck semigroup $e^{t\mathcal{L}}$ on
$L^2_0(\mathcal{N}(0, 1))$ with rate $\gamma > 0$ and prefactor $1$. -/
theorem semigroupDecayL2_ouDiffusion {γ : ℝ} (hγ : 0 < γ) :
    SemigroupDecayL2 (gaussianReal 0 1) (ouDiffusion hγ).semigroup 1 γ := by
  rw [semigroupDecayL2_iff]; refine ⟨zero_le_one, hγ, fun t φ ↦ ?_⟩
  rw [ouDiffusion_semigroup, ouContractionSemigroup_apply, one_mul]
  simpa [NNReal.coe_mul, Real.coe_toNNReal γ hγ.le, neg_mul] using
    semigroupDecayL2_mehler (γ.toNNReal * t) φ.2
private lemma mehler_congr_ae {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[gaussianReal 0 1] g) : mehler t f =ᵐ[gaussianReal 0 1] mehler t g := by
  let μ := gaussianReal 0 1
  let m (p : ℝ × ℝ) := Real.exp (-t) * p.1 + Real.sqrt (1 - Real.exp (-2 * t)) * p.2
  have hz : (μ.prod μ) (m ⁻¹' toMeasurable μ {z | f z ≠ g z}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_toMeasurable μ _),
      gaussianReal_map_mehler t ht, measure_toMeasurable]; exact hfg
  filter_upwards [(Measure.ae_prod_iff_ae_ae ((measurableSet_toMeasurable μ _).preimage
    (by fun_prop : Measurable m)).compl).mp (compl_mem_ae_iff.mpr hz)] with _ hx
  rw [mehler_def, mehler_def]
  exact integral_congr_ae (hx.mono fun _ hy ↦ by_contra fun h ↦ hy (subset_toMeasurable μ _ h))
private lemma memLp_pow_four_gaussianReal (k : ℕ) :
    MemLp (fun x : ℝ ↦ x ^ k) 4 (gaussianReal 0 1) :=
  (integrable_pow_four_iff_memLp_four (continuous_pow k).aestronglyMeasurable).mp
    (by simpa [← pow_mul] using integrable_pow_gaussianReal 0 1 (k * 4))
private lemma eLpNorm_eq_ofReal_integral_rpow {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤)
    {f : ℝ → ℝ} (hf : MemLp f q (gaussianReal 0 1)) : eLpNorm f q (gaussianReal 0 1) =
      ENNReal.ofReal ((∫ x, |f x| ^ q.toReal ∂gaussianReal 0 1) ^ (1 / q.toReal)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.aestronglyMeasurable,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ofReal_integral_eq_lintegral_ofReal (by
      simpa [Real.norm_eq_abs] using hf.integrable_norm_rpow hq0 hq_top)
      (.of_forall fun _ ↦ by positivity)]
  congr 1; exact lintegral_congr fun _ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
private lemma memLp_mehler_four_and_le {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf : MemLp f 4 (gaussianReal 0 1)) : MemLp (mehler s f) 4 (gaussianReal 0 1) ∧
      eLpNorm (mehler s f) 4 (gaussianReal 0 1) ≤ eLpNorm f 4 (gaussianReal 0 1) := by
  let f₀ : ℝ → ℝ := (hf.toLp f : ℝ → ℝ); have hf₀_4 := Lp.memLp (hf.toLp f)
  have hf₀_4i := (integrable_pow_four_iff_memLp_four hf₀_4.aestronglyMeasurable).mpr hf₀_4
  have hsm : StronglyMeasurable (mehler s f₀) := (show mehler s f₀ = _ from funext (mehler_def s
    f₀)) ▸ ((Lp.stronglyMeasurable (hf.toLp f)).comp_measurable (by fun_prop : Measurable fun
      p : ℝ × ℝ ↦ Real.exp (-s) * p.1 + Real.sqrt (1 - Real.exp (-2 * s)) * p.2)
    ).integral_prod_right'
  have hpt (x : ℝ) : (mehler s f₀ x) ^ 4 ≤ mehler s (fun z ↦ f₀ z ^ 4) x := by
    rw [mehler_def, mehler_def]; exact (Even.convexOn_pow (by decide : Even 4)).map_integral_le
      (continuous_pow 4).continuousOn isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _)
      (integrable_mehler_section_of_integrable hs x (hf₀_4.integrable (by norm_num)))
      (integrable_mehler_section_of_integrable hs x hf₀_4i)
  have hint_4 : Integrable (fun x ↦ (mehler s f₀ x) ^ 4) (gaussianReal 0 1) :=
    (integrable_mehler s hs hf₀_4i).mono' (hsm.aestronglyMeasurable.pow 4) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
  have hmem₀ := (integrable_pow_four_iff_memLp_four hsm.aestronglyMeasurable).mp hint_4
  have hae := mehler_congr_ae hs hf.coeFn_toLp; refine ⟨hmem₀.ae_eq hae, ?_⟩
  rw [← eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_eq_ofReal_integral_rpow (by norm_num) (by norm_num) hmem₀,
    eLpNorm_eq_ofReal_integral_rpow (by norm_num) (by norm_num) hf₀_4]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (by
    simp_rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Even.pow_abs (by decide : Even 4)]
    exact (integral_mono hint_4 (integrable_mehler s hs hf₀_4i) hpt).trans_eq
      (integral_mehler s hs hf₀_4i)) (by positivity))
private def mehlerT0 : ℝ≥0 := ((1 / 2 : ℝ) * Real.log 3).toNNReal
private lemma exp_neg_mehlerT0 : Real.exp (-(mehlerT0 : ℝ)) = (Real.sqrt 3)⁻¹ := by
  rw [show (mehlerT0 : ℝ) = (1 / 2 : ℝ) * Real.log 3 from Real.coe_toNNReal _ (mul_nonneg
    (by norm_num) (Real.log_nonneg (by norm_num))), Real.exp_neg, mul_comm, Real.exp_mul,
    Real.exp_log (by norm_num), ← Real.sqrt_eq_rpow]
private lemma hypercontractivity_mehler_lp_two_four (φ : Lp ℝ 2 (gaussianReal 0 1)) :
    MemLp (mehlerContractionSemigroup mehlerT0 φ : ℝ → ℝ) 4 (gaussianReal 0 1) ∧
      eLpNorm (mehlerContractionSemigroup mehlerT0 φ : ℝ → ℝ) 4 (gaussianReal 0 1) ≤
        ENNReal.ofReal ‖φ‖ := by
  let μ := gaussianReal 0 1; let b := gaussianHermiteHilbertBasis ℝ
  let s_N (N : ℕ) : Lp ℝ 2 μ := ∑ n ∈ Finset.range N, ⟪b n, φ⟫_ℝ • b n
  let f_N (N : ℕ) (x : ℝ) : ℝ :=
    ∑ n ∈ Finset.range N, ⟪b n, φ⟫_ℝ * (aeval x (hermite n) / Real.sqrt (n.factorial : ℝ))
  have hf_aeval (p : ℤ[X]) : MemLp (fun x : ℝ ↦ aeval x p) 4 μ := p.induction_on'
    (fun _ _ hp hq ↦ (hp.add hq).ae_eq (.of_forall fun _ ↦ by simp)) fun n a ↦
      ((memLp_pow_four_gaussianReal n).const_mul (a : ℝ)).ae_eq (.of_forall fun _ ↦ by simp)
  have hf_ae (N) : f_N N =ᵐ[μ] (s_N N : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun n ↦ ⟪b n, φ⟫_ℝ • b n),
      ae_all_iff.mpr fun n ↦ Lp.coeFn_smul (⟪b n, φ⟫_ℝ) (b n),
      ae_all_iff.mpr fun n ↦ coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) n] with x hs hsm hbk
    rw [hs, Finset.sum_apply]; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [hsm n, Pi.smul_apply, smul_eq_mul, hbk n]; simp
  have htend_N : Tendsto s_N atTop (𝓝 φ) := by
    simpa only [b.repr_apply_apply] using (b.hasSum_repr φ).tendsto_sum_nat
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp <| (mehlerContractionSemigroup
    mehlerT0).continuous.tendsto _ |>.comp htend_N).exists_seq_tendsto_ae
  have hg_cont (k) : Continuous (f_N (ns k)) := continuous_finsetSum _ fun n _ ↦
    continuous_const.mul ((hermite n).continuous_aeval.div_const _)
  have hf_4 (k) : MemLp (f_N (ns k)) 4 μ := memLp_finsetSum _ fun n _ ↦ by
    simpa only [div_eq_inv_mul, mul_comm _ (Real.sqrt _)⁻¹] using
      ((hf_aeval (hermite n)).const_mul _).const_mul _
  have hm4 (k) := (memLp_mehler_four_and_le mehlerT0.coe_nonneg (hf_4 k)).1
  have hle (k) : eLpNorm (mehler mehlerT0 (f_N (ns k))) 4 μ ≤ eLpNorm (f_N (ns k)) 2 μ := by
    have hg_2 := (hf_4 k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    rw [eLpNorm_eq_ofReal_integral_rpow (by norm_num) (by norm_num) (hm4 k),
      eLpNorm_eq_ofReal_integral_rpow (by norm_num) (by norm_num) hg_2]
    simpa only [ENNReal.toReal_ofNat] using ENNReal.ofReal_le_ofReal
      (hypercontractivity_mehler_gaussianReal_zero_one (by norm_num) (by norm_num)
        mehlerT0.coe_nonneg (by rw [exp_neg_mehlerT0, show (2 - 1 : ℝ) / (4 - 1) = (3 : ℝ)⁻¹ by
          norm_num, Real.sqrt_inv]) (hg_cont k) (by
          simpa [Real.norm_eq_abs] using hg_2.integrable_norm_rpow (by norm_num) (by norm_num)))
  have hle4 : eLpNorm (mehlerContractionSemigroup mehlerT0 φ : ℝ → ℝ) 4 μ ≤ ENNReal.ofReal ‖φ‖ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4) (fun k ↦ (hm4 k).aestronglyMeasurable) _
      (Lp.aestronglyMeasurable _) ((hns_ae.and (ae_all_iff.mpr fun k ↦
        (coeFn_mehlerContractionSemigroup mehlerT0 (s_N (ns k))).trans (mehler_congr_ae
          mehlerT0.coe_nonneg (hf_ae (ns k)).symm))).mono fun _ ⟨hx, hc⟩ ↦ hx.congr hc)).trans
      ((liminf_le_liminf (.of_forall fun k ↦ (hle k).trans_eq (by
        dsimp only [Function.comp_apply]; rw [eLpNorm_congr_ae (hf_ae (ns k)), Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]))).trans_eq
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (htend_N.comp hns_mono.tendsto_atTop).norm).liminf_eq)
  exact ⟨hle4.trans_lt ENNReal.ofReal_lt_top, hle4⟩

/-- Exponential decay of the Ornstein–Uhlenbeck semigroup $e^{t\mathcal{L}}$ and its adjoint
$e^{t\mathcal{L}^*}$ on $L^4_0(\mathcal{N}(0, 1))$ with constants $(\sqrt{3}, \gamma)$ via Nelson
hypercontractivity and $L^4$ Mehler contraction. -/
theorem semigroupDecayL4_ouDiffusion {γ : ℝ} (hγ : 0 < γ) :
    SemigroupDecayL4 (ouDiffusion hγ) (Real.sqrt 3) γ := by
  let μ := gaussianReal 0 1
  have hbound (t : ℝ≥0) (φ_fn : ℝ → ℝ) (hφ : MemLpZero φ_fn 4 μ) :
      MemLp ((ouDiffusion hγ).semigroup t (hφ.to_two.memLp.toLp φ_fn) : ℝ → ℝ) 4 μ ∧
        eLpNorm ((ouDiffusion hγ).semigroup t (hφ.to_two.memLp.toLp φ_fn) : ℝ → ℝ) 4 μ ≤
          ENNReal.ofReal (Real.sqrt 3 * Real.exp (-γ * (t : ℝ))) * eLpNorm φ_fn 4 μ := by
    let φ := hφ.to_two.memLp.toLp φ_fn; let s := γ.toNNReal * t
    have hs_coe : (s : ℝ) = γ * (t : ℝ) := by rw [NNReal.coe_mul, Real.coe_toNNReal γ hγ.le]
    have hexp_t₀ : Real.exp (mehlerT0 : ℝ) = Real.sqrt 3 := by
      rw [← neg_neg (mehlerT0 : ℝ), Real.exp_neg, exp_neg_mehlerT0, inv_inv]
    rw [ouDiffusion_semigroup, ouContractionSemigroup_apply, show γ.toNNReal * t = s from rfl]
    by_cases hst : mehlerT0 ≤ s
    · rw [show s = mehlerT0 + (s - mehlerT0) from (add_tsub_cancel_of_le hst).symm]
      simp_rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        StronglyContinuousSemigroup.map_add_apply,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      obtain ⟨hmem4, hle4⟩ :=
        hypercontractivity_mehler_lp_two_four (mehlerContractionSemigroup (s - mehlerT0) φ)
      refine ⟨hmem4, hle4.trans ((ENNReal.ofReal_le_ofReal (semigroupDecayL2_mehler _ (by
        rw [mem_meanZeroLp_iff, integral_congr_ae hφ.to_two.memLp.coeFn_toLp,
          hφ.integral_eq_zero]))).trans ?_)⟩
      rw [show Real.exp (-((s - mehlerT0 : ℝ≥0) : ℝ)) = Real.sqrt 3 * Real.exp (-γ * (t : ℝ)) by
        rw [NNReal.coe_sub hst, hs_coe, neg_sub, sub_eq_add_neg, Real.exp_add, hexp_t₀, neg_mul,
          mul_comm], ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (by
        rw [← eLpNorm_congr_ae hφ.to_two.memLp.coeFn_toLp, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top φ)]
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4)) zero_le
    · push Not at hst; have hcon := memLp_mehler_four_and_le s.coe_nonneg
        (hφ.memLp.ae_eq hφ.to_two.memLp.coeFn_toLp.symm)
      refine ⟨hcon.1.ae_eq (coeFn_mehlerContractionSemigroup s φ).symm, ?_⟩
      rw [eLpNorm_congr_ae (coeFn_mehlerContractionSemigroup s φ)]
      refine (hcon.2.trans_eq (eLpNorm_congr_ae hφ.to_two.memLp.coeFn_toLp)).trans
        (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr ?_))
      rw [neg_mul, ← hs_coe, ← hexp_t₀, ← Real.exp_add]
      exact Real.one_le_exp (by linarith [NNReal.coe_le_coe.mpr hst.le])
  rw [semigroupDecayL4_def]; refine ⟨Real.sqrt_pos.mpr (by norm_num), hγ, hbound, fun t φ hφ ↦ ?_⟩
  rw [ouDiffusion_semigroup, hilbertAdjoint_ouContractionSemigroup]; exact hbound t φ hφ

/-! ### 4. Hermite observables, Poisson solutions, and joint non-vacuity -/

/-- First normalized Hermite observable $\varphi_1(x) = H_1(x) / \sqrt{1!} = x$ on
$\mathbb{R}$. -/
def ouHermiteOne (x : ℝ) : ℝ := x
lemma ouHermiteOne_def : ouHermiteOne = fun x : ℝ ↦ x := by rfl
@[simp, grind =] lemma ouHermiteOne_apply (x : ℝ) : ouHermiteOne x = x := by rfl

/-- Second normalized Hermite observable $\varphi_2(x) = H_2(x) / \sqrt{2!} =
(x^2 - 1) / \sqrt{2}$ on $\mathbb{R}$. -/
def ouHermiteTwo (x : ℝ) : ℝ := (x ^ 2 - 1) / Real.sqrt 2
lemma ouHermiteTwo_def : ouHermiteTwo = fun x : ℝ ↦ (x ^ 2 - 1) / Real.sqrt 2 := by rfl
@[simp, grind =] lemma ouHermiteTwo_apply (x : ℝ) :
    ouHermiteTwo x = (x ^ 2 - 1) / Real.sqrt 2 := by rfl

/-- `ouHermiteOne` belongs to $L^4_0(\mathcal{N}(0, 1))$. -/
theorem memLpZero_ouHermiteOne : MemLpZero ouHermiteOne 4 (gaussianReal 0 1) :=
  memLpZero_iff.mpr ⟨by simpa [ouHermiteOne_def] using memLp_pow_four_gaussianReal 1, by simp⟩

/-- `ouHermiteTwo` belongs to $L^4_0(\mathcal{N}(0, 1))$. -/
theorem memLpZero_ouHermiteTwo : MemLpZero ouHermiteTwo 4 (gaussianReal 0 1) :=
  memLpZero_iff.mpr ⟨by simpa [ouHermiteTwo_def, div_eq_inv_mul, mul_comm] using
      ((memLp_pow_four_gaussianReal 2).sub (memLp_const 1)).const_mul (Real.sqrt 2)⁻¹,
    by simp [ouHermiteTwo_apply, integral_div, integral_sub (integrable_pow_gaussianReal 0 1 2)
      (integrable_const 1), integral_sq_gaussianReal]⟩
private lemma toLp_ouHermiteOne :
    memLpZero_ouHermiteOne.to_two.memLp.toLp ouHermiteOne = gaussianHermiteHilbertBasis ℝ 1 :=
  Lp.ext_iff.mpr <| (memLpZero_ouHermiteOne.to_two.memLp.coeFn_toLp.and
    (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 1)).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2]
private lemma toLp_ouHermiteTwo :
    memLpZero_ouHermiteTwo.to_two.memLp.toLp ouHermiteTwo = gaussianHermiteHilbertBasis ℝ 2 :=
  Lp.ext_iff.mpr <| (memLpZero_ouHermiteTwo.to_two.memLp.coeFn_toLp.and
    (coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 2)).mono fun _ ⟨h1, h2⟩ ↦ by
      rw [h1, h2, hermite_add_two 0, hermite_one, hermite_zero]; simp [Nat.factorial_two]; ring
private lemma poissonSol_hermite_succ_eq {γ : ℝ} (hγ : 0 < γ) (m : ℕ) {φ_fn : ℝ → ℝ}
    (hφ : MemLpZero φ_fn 2 (gaussianReal 0 1))
    (hbas : hφ.memLp.toLp φ_fn = gaussianHermiteHilbertBasis ℝ (m + 1)) :
    (ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ) hφ =
      (((m + 1 : ℕ) : ℝ) * γ)⁻¹ • ⟨gaussianHermiteHilbertBasis ℝ (m + 1),
        gaussianHermiteHilbertBasis_mem_ouDomain γ (m + 1)⟩ := by
  refine ((ouDiffusion hγ).eq_poissonSol_of_neg_genApply_eq (semigroupDecayL2_ouDiffusion hγ) hφ
    (G' := (((m + 1 : ℕ) : ℝ) * γ)⁻¹ • ⟨gaussianHermiteHilbertBasis ℝ (m + 1),
      gaussianHermiteHilbertBasis_mem_ouDomain γ (m + 1)⟩) ?_ ?_).symm
  · rw [mem_meanZeroLp_iff, ← inner_constLpTwo_one, ← gaussianHermiteHilbertBasis_zero_eq_const]
    exact (inner_smul_left _ _ _).trans (by
      rw [(orthonormal_iff_ite.mp (gaussianHermiteHilbertBasis ℝ).orthonormal) (m + 1) 0]; simp)
  · rw [StationaryItoDiffusion.genApply_smul, StationaryItoDiffusion.genApply_def,
      show (ouDiffusion hγ).semigroup.toStronglyContinuousSemigroup.generator
        ⟨gaussianHermiteHilbertBasis ℝ (m + 1), _⟩ = (-γ * ((m + 1 : ℕ) : ℝ)) •
        gaussianHermiteHilbertBasis ℝ (m + 1) from ouGenerator_gaussianHermiteHilbertBasis
        hγ.le (m + 1), smul_smul, show (((m + 1 : ℕ) : ℝ) * γ)⁻¹ *
        (-γ * ((m + 1 : ℕ) : ℝ)) = -1 from by
          field_simp [hγ.ne', Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)],
      neg_smul, one_smul, neg_neg, hbas]

/-- Explicit forward Poisson solution $-\mathcal{L}^{-1}\varphi_1 = \gamma^{-1}\varphi_1$. -/
theorem poissonSol_ouHermiteOne {γ : ℝ} (hγ : 0 < γ) :
    ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteOne.to_two : Lp ℝ 2 (gaussianReal 0 1)) =
      γ⁻¹ • gaussianHermiteHilbertBasis ℝ 1 := by
  simpa using congrArg Subtype.val
    (poissonSol_hermite_succ_eq hγ 0 memLpZero_ouHermiteOne.to_two toLp_ouHermiteOne)

/-- Explicit forward Poisson solution $-\mathcal{L}^{-1}\varphi_2 = (2\gamma)^{-1}\varphi_2$. -/
theorem poissonSol_ouHermiteTwo {γ : ℝ} (hγ : 0 < γ) :
    ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteTwo.to_two : Lp ℝ 2 (gaussianReal 0 1)) =
      (2 * γ)⁻¹ • gaussianHermiteHilbertBasis ℝ 2 := by
  simpa [one_add_one_eq_two] using congrArg Subtype.val
    (poissonSol_hermite_succ_eq hγ 1 memLpZero_ouHermiteTwo.to_two toLp_ouHermiteTwo)
private lemma chi_poissonSol_hermite_succ {γ : ℝ} (hγ : 0 < γ) (m : ℕ) {φ_fn : ℝ → ℝ}
    (hφ : MemLpZero φ_fn 2 (gaussianReal 0 1))
    (hbas : hφ.memLp.toLp φ_fn = gaussianHermiteHilbertBasis ℝ (m + 1)) :
    (ouDiffusion hγ).chi ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ) hφ)
      =ᵐ[gaussianReal 0 1] fun x ↦
        (2 / (((m + 1 : ℕ) : ℝ) * γ)) * (aeval x (hermite m) ^ 2 / (m.factorial : ℝ)) := by
  let c := (((m + 1 : ℕ) : ℝ) * γ)⁻¹ * Real.sqrt (2 * γ * ((m + 1 : ℕ) : ℝ))
  filter_upwards [Lp.coeFn_smul c (gaussianHermiteHilbertBasis ℝ m),
    coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) m] with x h1 h2
  rw [StationaryItoDiffusion.chi_apply, Fintype.sum_unique, poissonSol_hermite_succ_eq hγ m hφ
      hbas, map_smul, Pi.smul_apply, ouDiffusion_diffGrad_apply hγ _
      (gaussianHermiteHilbertBasis_mem_ouDomain γ (m + 1)),
    ouDiffGrad_gaussianHermiteHilbertBasis, smul_smul, h1, Pi.smul_apply, h2, smul_eq_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_pow, div_pow, c, Real.sq_sqrt
    (Nat.cast_nonneg _), Real.sq_sqrt (by positivity : 0 ≤ 2 * γ * ((m + 1 : ℕ) : ℝ))]
  field_simp [hγ.ne', Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]

/-- Explicit carré du champ observable $\chi_{G_1}(x) = 2\gamma^{-1}$ almost everywhere. -/
theorem chi_poissonSol_ouHermiteOne {γ : ℝ} (hγ : 0 < γ) :
    (ouDiffusion hγ).chi ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteOne.to_two) =ᵐ[gaussianReal 0 1] fun _ ↦ 2 * γ⁻¹ :=
  (chi_poissonSol_hermite_succ hγ 0 _ toLp_ouHermiteOne).mono fun _ hx ↦ by
    rw [hx, hermite_zero]; simp; ring

/-- Explicit carré du champ observable $\chi_{G_2}(x) = \gamma^{-1}x^2$ almost everywhere. -/
theorem chi_poissonSol_ouHermiteTwo {γ : ℝ} (hγ : 0 < γ) :
    (ouDiffusion hγ).chi ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteTwo.to_two) =ᵐ[gaussianReal 0 1] fun x ↦ γ⁻¹ * x ^ 2 :=
  (chi_poissonSol_hermite_succ hγ 1 _ toLp_ouHermiteTwo).mono fun _ hx ↦ by
    rw [hx, hermite_one]; simp only [aeval_X, Nat.factorial_one]; push_cast; field_simp [hγ.ne']

/-- Fourth-moment integrability of $\chi_{G_1}$ under $\mathcal{N}(0, 1)$. -/
theorem memLp_chi_poissonSol_ouHermiteOne {γ : ℝ} (hγ : 0 < γ) :
    MemLp ((ouDiffusion hγ).chi ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteOne.to_two)) 4 (gaussianReal 0 1) :=
  (memLp_const (2 * γ⁻¹)).ae_eq (chi_poissonSol_ouHermiteOne hγ).symm

/-- Fourth-moment integrability of $\chi_{G_2}$ under $\mathcal{N}(0, 1)$. -/
theorem memLp_chi_poissonSol_ouHermiteTwo {γ : ℝ} (hγ : 0 < γ) :
    MemLp ((ouDiffusion hγ).chi ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteTwo.to_two)) 4 (gaussianReal 0 1) :=
  ((memLp_pow_four_gaussianReal 2).const_mul γ⁻¹).ae_eq (chi_poissonSol_ouHermiteTwo hγ).symm
private lemma transportCoeff_hermite_succ {γ : ℝ} (hγ : 0 < γ) (m : ℕ) {φ_fn : ℝ → ℝ}
    (hφ : MemLpZero φ_fn 2 (gaussianReal 0 1))
    (hbas : hφ.memLp.toLp φ_fn = gaussianHermiteHilbertBasis ℝ (m + 1)) :
    (ouDiffusion hγ).transportCoeff (semigroupDecayL2_ouDiffusion hγ) hφ hφ =
      (((m + 1 : ℕ) : ℝ) * γ)⁻¹ := by
  rw [StationaryItoDiffusion.transportCoeff_def, ← StationaryItoDiffusion.coe_poissonSol,
    poissonSol_hermite_succ_eq hγ m hφ hbas, SetLike.val_smul, MemLpZero.coe_toMeanZeroLp, hbas,
    inner_smul_right, (orthonormal_iff_ite.mp (gaussianHermiteHilbertBasis ℝ).orthonormal)
      (m + 1) (m + 1)]; simp

/-- Exact transport coefficient $\rho(\varphi_1, \varphi_1) = \gamma^{-1}$. -/
theorem transportCoeff_ouHermiteOne {γ : ℝ} (hγ : 0 < γ) :
    (ouDiffusion hγ).transportCoeff (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteOne.to_two = γ⁻¹ := by
  simpa using transportCoeff_hermite_succ hγ 0 _ toLp_ouHermiteOne

/-- Exact transport coefficient $\rho(\varphi_2, \varphi_2) = (2\gamma)^{-1}$. -/
theorem transportCoeff_ouHermiteTwo {γ : ℝ} (hγ : 0 < γ) :
    (ouDiffusion hγ).transportCoeff (semigroupDecayL2_ouDiffusion hγ)
      memLpZero_ouHermiteTwo.to_two memLpZero_ouHermiteTwo.to_two = (2 * γ)⁻¹ := by
  simpa [one_add_one_eq_two] using transportCoeff_hermite_succ hγ 1 _ toLp_ouHermiteTwo

/-- **Joint non-vacuity witness**: all standing, $L^2_0(\mu)$ and $L^4_0(\mu)$ semigroup decay,
fourth-moment $\chi_{G}$ regularity, $K$-replica independence, and generalized half-Einstein bias
hypotheses (for the Bartlett weight $w(u) = 1 - u$) hold simultaneously on `ouDiffusion hγ`. -/
theorem exists_stationaryItoDiffusion_nonvacuous {γ : ℝ} (hγ : 0 < γ) {K : ℕ} [NeZero K] :
    SemigroupDecayL2 (gaussianReal 0 1) (ouDiffusion hγ).semigroup 1 γ ∧
      SemigroupDecayL4 (ouDiffusion hγ) (Real.sqrt 3) γ ∧ IsIIDReplicas (ouDiffusion hγ)
        (fun (k : Fin K) (t : ℝ≥0) (ω : Fin K → OUSampleSpace) ↦
          (ouDiffusion hγ).traj t (ω k))
        (Measure.pi fun _ : Fin K ↦ ouSampleMeasure) ∧
      MemLpZero ouHermiteOne 4 (gaussianReal 0 1) ∧ MemLpZero ouHermiteTwo 4 (gaussianReal 0 1) ∧
      MemLp ((ouDiffusion hγ).chi ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
        memLpZero_ouHermiteOne.to_two)) 4 (gaussianReal 0 1) ∧
      MemLp ((ouDiffusion hγ).chi ((ouDiffusion hγ).poissonSol (semigroupDecayL2_ouDiffusion hγ)
        memLpZero_ouHermiteTwo.to_two)) 4 (gaussianReal 0 1) ∧
      Tendsto (fun T : ℝ ↦ ∫ ω, heEstimator (fun (k : Fin K) (t : ℝ≥0)
          (ω' : Fin K → OUSampleSpace) ↦ (ouDiffusion hγ).traj t (ω' k))
          (fun u ↦ 1 - u) ouHermiteOne ouHermiteTwo T ω
          ∂(Measure.pi fun _ : Fin K ↦ ouSampleMeasure)) atTop
        (𝓝 ((ouDiffusion hγ).transportCoeff (semigroupDecayL2_ouDiffusion hγ)
          memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteTwo.to_two)) ∧
      (fun T : ℝ ↦ (∫ ω, heEstimator (fun (k : Fin K) (t : ℝ≥0)
          (ω' : Fin K → OUSampleSpace) ↦ (ouDiffusion hγ).traj t (ω' k))
          (fun u ↦ 1 - u) ouHermiteOne ouHermiteTwo T ω
          ∂(Measure.pi fun _ : Fin K ↦ ouSampleMeasure)) -
        (ouDiffusion hγ).transportCoeff (semigroupDecayL2_ouDiffusion hγ)
          memLpZero_ouHermiteOne.to_two memLpZero_ouHermiteTwo.to_two) =O[atTop]
        (fun T : ℝ ↦ T⁻¹) := by
  let hdec2 := semigroupDecayL2_ouDiffusion hγ; let hrep := isIIDReplicas_pi (ouDiffusion hγ) K
  exact ⟨hdec2, semigroupDecayL4_ouDiffusion hγ, hrep, memLpZero_ouHermiteOne,
    memLpZero_ouHermiteTwo, memLp_chi_poissonSol_ouHermiteOne hγ,
    memLp_chi_poissonSol_ouHermiteTwo hγ, tendsto_expect_heEstimator hdec2 hrep
      (continuous_const.sub continuous_id).continuousOn (by simp) _ _,
    isBigO_expect_heEstimator_sub_transportCoeff_of_contDiffOn hdec2 hrep
      ((contDiff_const.sub (contDiff_id (E := ℝ))).contDiffOn (n := 1)) (by simp) _ _⟩

end Papers.arxiv_2410_00278
end
end
