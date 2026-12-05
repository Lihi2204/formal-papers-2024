module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.BrownianVariations

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Deterministic Mean Spike Growth and General-Initial Coercivity

Deterministic mean-state `O(√(b - a))` Gronwall estimate for `detSpikeVal` and general-initial
state coercivity of `forwardCostFunctional` derived from Theorem 3.1,
supporting Corollary 3.2 (`lines 509–535`) of Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.expectedProcess_forwardSDEDrift_ae`.
- `Papers.arxiv_2412_20650.det_spike_mean_growth`.
- `Papers.arxiv_2412_20650.exists_forward_uniformConvex_general_init_of_isAssumptionA3`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1,
  `Corollary 3.2` (`lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section ForwardCoercivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Expectation of `meanFieldSDEDrift` for the forward state equation along `timeMeasure T`. -/
theorem expectedProcess_forwardSDEDrift_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : MemProgressiveL2 ℱ P T X)
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T),
      expectedProcess P (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) t =
        matVecMul (c.ATilde (t : ℝ)) (expectedProcess P X t) +
          matVecMul (c.BTilde (t : ℝ)) (expectedProcess P u t) +
          matVecMul (c.CTilde (t : ℝ)) (expectedProcess P v t) := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hX, ae_memLp_two_of_memProgressiveL2 hu,
    ae_memLp_two_of_memProgressiveL2 hv] with t hXt hut hvt
  have iX := hXt.integrable one_le_two
  have iu := hut.integrable one_le_two
  have iv := hvt.integrable one_le_two
  have mM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)}
      (hf : Integrable f P) : Integrable (fun ω ↦ matVecMul M (f ω)) P := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integrable_comp hf
  have eM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)}
      (hf : Integrable f P) : ∫ ω, matVecMul M (f ω) ∂P = matVecMul M (∫ ω, f ω ∂P) := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integral_comp_comm hf
  have a1 := mM (c.A (t : ℝ)) iX
  have a2 : Integrable (fun _ : Ω ↦ matVecMul (c.AHat (t : ℝ)) (∫ ω', X t ω' ∂P)) P :=
    integrable_const _
  have a3 := mM (c.B (t : ℝ)) iu
  have a4 : Integrable (fun _ : Ω ↦ matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P :=
    integrable_const _
  have a5 := mM (c.C (t : ℝ)) iv
  have a6 : Integrable (fun _ : Ω ↦ matVecMul (c.CHat (t : ℝ)) (∫ ω', v t ω' ∂P)) P :=
    integrable_const _
  have i12 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (X t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', X t ω' ∂P)) P := a1.add a2
  have i34 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P := a3.add a4
  have i345 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P) + matVecMul (c.C (t : ℝ)) (v t ω)) P :=
    i34.add a5
  have i3456 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P) + matVecMul (c.C (t : ℝ)) (v t ω) +
      matVecMul (c.CHat (t : ℝ)) (∫ ω', v t ω' ∂P)) P := i345.add a6
  simp only [expectedProcess_apply, meanFieldSDEDrift_apply, forwardStateInhomog_apply]
  rw [integral_add i12 i3456, integral_add a1 a2, integral_add i345 a6, integral_add i34 a5,
    integral_add a3 a4, eM _ iX, eM _ iu, eM _ iv, integral_const, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, one_smul]
  simp only [MeanFieldCoeffs.ATilde_apply, MeanFieldCoeffs.BTilde_apply,
    MeanFieldCoeffs.CTilde_apply, add_matVecMul]
  abel

/-- Uniform `O(√(b - a))` mean-state growth bound when `ξ = 0` and `(E[u], E[v])` equal
`detSpikeVal a b`. -/
theorem det_spike_mean_growth (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) :
    ∃ C_m ≥ 0, ∀ {a b : ℝ≥0}, a < b → b ≤ T →
      ∀ (udir : EuclideanSpace ℝ (Fin m)) (vdir : EuclideanSpace ℝ (Fin n)),
        ∀ {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
          MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
          IsForwardStateSol hSW.isFilteredPreBrownian T c 0 u v X →
          (∀ t ≤ T, expectedProcess P u t = detSpikeVal a b udir t) →
          (∀ t ≤ T, expectedProcess P v t = detSpikeVal a b vdir t) →
          ∀ t ≤ T, ‖expectedProcess P X t‖ ≤
            C_m * Real.sqrt ((b : ℝ) - a) * (‖udir‖ + ‖vdir‖) := by
  have := hSW.isProbabilityMeasure
  obtain ⟨cAT, hcAT0, hATe⟩ := hc.memDetLinfty_ATilde.exists_ae_norm_le
  obtain ⟨cBT, hcBT0, hBTe⟩ := hc.memDetLinfty_BTilde.exists_ae_norm_le
  obtain ⟨cCT, hcCT0, hCTe⟩ := hc.memDetLinfty_CTilde.exists_ae_norm_le
  let C_m : ℝ := max cBT cCT * Real.exp (cAT * T)
  refine ⟨C_m, by positivity, fun {a b} hab hbT udir vdir u v X hu hv hsol hEu hEv t ht ↦ ?_⟩
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ expectedProcess P X s.toNNReal
  have hy_cont : ContinuousOn y (Icc (0 : ℝ) T) := by
    have hcontX := continuousOn_expectedProcess hsol.1
    exact hcontX.comp continuous_real_toNNReal.continuousOn fun r hr ↦
      ⟨bot_le, by simpa using Real.toNNReal_le_toNNReal hr.2⟩
  let fu : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ detSpikeVal a b udir s.toNNReal
  let fv : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ detSpikeVal a b vdir s.toNNReal
  have hf_iff (s : ℝ) : (a < s.toNNReal ∧ s.toNNReal ≤ b) ↔ s ∈ Ioc (a : ℝ) (b : ℝ) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hs0 : 0 < s := by
        by_contra hle; push Not at hle
        rw [Real.toNNReal_of_nonpos hle] at h1; exact not_lt.mpr bot_le h1
      exact ⟨by simpa [Real.coe_toNNReal s hs0.le] using NNReal.coe_lt_coe.mpr h1,
        by simpa [Real.coe_toNNReal s hs0.le] using NNReal.coe_le_coe.mpr h2⟩
    · rintro ⟨h1, h2⟩
      have hs0 : 0 < s := a.coe_nonneg.trans_lt h1
      exact ⟨NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal s hs0.le] using h1),
        NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal s hs0.le] using h2)⟩
  have hmem_det {k : ℕ} (dir : EuclideanSpace ℝ (Fin k)) :
      MemDetLinfty T (fun s : ℝ ↦ detSpikeVal a b dir s.toNNReal) := by
    have heq : (fun s : ℝ ↦ detSpikeVal a b dir s.toNNReal) =
        fun s ↦ if s ∈ Ioc (a : ℝ) (b : ℝ) then (Real.sqrt ((b : ℝ) - a))⁻¹ • dir else 0 := by
      funext s; simp only [detSpikeVal_def, hf_iff]
    rw [heq]
    refine (memDetLinfty_iff_exists_ae_norm_le T _).mpr
      ⟨(StronglyMeasurable.ite measurableSet_Ioc stronglyMeasurable_const
        stronglyMeasurable_zero).comp_measurable measurable_subtype_coe,
        |(Real.sqrt ((b : ℝ) - a))⁻¹| * ‖dir‖, by positivity, .of_forall fun s ↦ ?_⟩
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs]
    · rw [norm_zero]; positivity
  have hint_mvm {p q : ℕ} {M : ℝ → Matrix (Fin p) (Fin q) ℝ} {g : ℝ → EuclideanSpace ℝ (Fin q)}
      (hM : MemDetLinfty T M) (hg : MemDetLinfty T g) :
      IntegrableOn (fun s ↦ matVecMul (M s) (g s)) (Icc (0 : ℝ) T) := by
    obtain ⟨CM, _, hCM⟩ := hM.exists_ae_norm_le
    obtain ⟨CG, _, hCG⟩ := hg.exists_ae_norm_le
    have haesm : AEStronglyMeasurable (fun s ↦ matVecMul (M s) (g s))
        (volume.restrict (Icc (0 : ℝ) T)) :=
      continuous_matVecMul.comp_aestronglyMeasurable
        (hM.2.aestronglyMeasurable.prodMk hg.2.aestronglyMeasurable)
    refine (integrableOn_const (C := CM * CG) (hs := measure_Icc_lt_top.ne)).mono' haesm ?_
    filter_upwards [hCM, hCG] with s hsM hsG
    exact (norm_matVecMul_le (M s) (g s)).trans (mul_le_mul hsM hsG (norm_nonneg _)
      ((norm_nonneg (M s)).trans hsM))
  let rhs : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    matVecMul (c.ATilde s) (y s) + matVecMul (c.BTilde s) (fu s) + matVecMul (c.CTilde s) (fv s)
  have hrhs_int : IntegrableOn rhs (Icc (0 : ℝ) T) :=
    ((hint_mvm hc.memDetLinfty_ATilde (memDetLinfty_of_continuousOn hy_cont)).add
      (hint_mvm hc.memDetLinfty_BTilde (hmem_det udir))).add
      (hint_mvm hc.memDetLinfty_CTilde (hmem_det vdir))
  have hy_eq : ∀ r ∈ Icc (0 : ℝ) T, y r = ∫ s in (0 : ℝ)..r, rhs s := by
    intro r hr
    let rNN : ℝ≥0 := r.toNNReal
    have hrNN : rNN ≤ T := by simpa [rNN] using Real.toNNReal_le_toNNReal hr.2
    have hEX := expectedProcess_eq_add_intervalIntegral_of_isVecItoProcessOn hSW.ae_continuous
      hsol.2 hr
    simp only [Pi.zero_apply, integral_zero, zero_add] at hEX
    change y r = ∫ s in (0 : ℝ)..r, expectedProcess P
      (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal at hEX
    rw [hEX]
    have hb_ii : IntervalIntegrable (fun s : ℝ ↦ expectedProcess P
        (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal)
        volume 0 r := by
      have h1 : Integrable (fun q : ℝ≥0 ↦ expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) q) (timeMeasure T) := by
        simpa only [Function.uncurry, integral_const, probReal_univ, one_smul] using
          (hsol.2.memProgressiveL2_drift.expectedProcess.2.integrable one_le_two).integral_prod_left
      have h1' : Integrable ((fun s : ℝ ↦ expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal) ∘
          ((↑) : ℝ≥0 → ℝ)) (timeMeasure T) := by
        simpa only [Function.comp_def, Real.toNNReal_coe] using h1
      have h2 : Integrable (fun s : ℝ ↦ expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal)
          (volume.restrict (Ioc (0 : ℝ) T)) := by
        rwa [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
          map_coe_timeMeasure] at h1'
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (h2.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl))
    have hr_ii : IntervalIntegrable rhs volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hrhs_int.mono_set (Icc_subset_Icc_right hr.2))
    ext i
    have hLc : (∫ s in (0 : ℝ)..r, expectedProcess P
        (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal).ofLp i =
        ∫ s in (0 : ℝ)..r, (expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal).ofLp i :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).intervalIntegral_comp_comm
        hb_ii).symm
    have hRc : (∫ s in (0 : ℝ)..r, rhs s).ofLp i = ∫ s in (0 : ℝ)..r, (rhs s).ofLp i :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).intervalIntegral_comp_comm
        hr_ii).symm
    rw [hLc, hRc, intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
    have hL_set : ∫ s in Ioc (0 : ℝ) r, (expectedProcess P
        (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) s.toNNReal).ofLp i =
        ∫ q, (expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) q).ofLp i
          ∂(timeMeasure rNN) := by
      rw [← Real.coe_toNNReal r hr.1]
      exact (integral_timeMeasure_eq_setIntegral rNN
        (fun q : ℝ≥0 ↦ (expectedProcess P
          (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) q).ofLp i)).symm
    have hR_set : ∫ s in Ioc (0 : ℝ) r, (rhs s).ofLp i =
        ∫ q, (rhs (q : ℝ)).ofLp i ∂(timeMeasure rNN) := by
      rw [← Real.coe_toNNReal r hr.1]
      refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans
        (integral_timeMeasure_eq_setIntegral rNN (fun q : ℝ≥0 ↦ (rhs (q : ℝ)).ofLp i)).symm
      rw [Real.coe_toNNReal s hs.1.le]
    rw [hL_set, hR_set]
    refine integral_congr_ae ?_
    have htime_le : timeMeasure rNN ≤ timeMeasure T := by
      rw [← timeMeasure_restrict_Iic_of_le hrNN]; exact Measure.restrict_le_self
    have hEb := (expectedProcess_forwardSDEDrift_ae (c := c)
      hsol.1.memProgressiveL2 hu hv).filter_mono (ae_mono htime_le)
    filter_upwards [ae_timeMeasure_mem_Ioc rNN, hEb] with q hq hEbq
    refine congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) ?_
    have hqT : q ≤ T := hq.2.trans hrNN
    dsimp only [rhs, y, fu, fv]
    simp only [Real.toNNReal_coe]
    rw [hEbq, hEu q hqT, hEv q hqT]
  let C_sp : ℝ := max cBT cCT * Real.sqrt ((b : ℝ) - a) * (‖udir‖ + ‖vdir‖)
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hba_eq : ((b : ℝ) - a) * (Real.sqrt ((b : ℝ) - a))⁻¹ = Real.sqrt ((b : ℝ) - a) := by
    have hrt : 0 < Real.sqrt ((b : ℝ) - a) := Real.sqrt_pos.mpr hba
    calc ((b : ℝ) - a) * (Real.sqrt ((b : ℝ) - a))⁻¹
        = (Real.sqrt ((b : ℝ) - a) * Real.sqrt ((b : ℝ) - a)) * (Real.sqrt ((b : ℝ) - a))⁻¹ := by
          rw [Real.mul_self_sqrt hba.le]
      _ = Real.sqrt ((b : ℝ) - a) := by field_simp [hrt.ne']
  have hgron : ∀ r ∈ Icc (0 : ℝ) T, ‖y r‖ ≤ C_sp + ∫ s in (0 : ℝ)..r, cAT * ‖y s‖ := by
    intro r hr
    rw [hy_eq r hr]
    let sp : ℝ → ℝ := fun s ↦
      if s ∈ Ioc (a : ℝ) (b : ℝ) then (Real.sqrt ((b : ℝ) - a))⁻¹ *
        (cBT * ‖udir‖ + cCT * ‖vdir‖) else 0
    have hsp_int : IntegrableOn sp (Icc (0 : ℝ) T) := by
      have hsm : AEStronglyMeasurable sp (volume.restrict (Icc (0 : ℝ) T)) :=
        (StronglyMeasurable.ite measurableSet_Ioc stronglyMeasurable_const
          stronglyMeasurable_zero).aestronglyMeasurable
      refine (integrableOn_const (C := |(Real.sqrt ((b : ℝ) - a))⁻¹ *
        (cBT * ‖udir‖ + cCT * ‖vdir‖)|) (hs := measure_Icc_lt_top.ne)).mono' hsm
          (.of_forall fun s ↦ ?_)
      dsimp only [sp]; split_ifs
      · exact (Real.norm_eq_abs _).le
      · rw [norm_zero]; exact abs_nonneg _
    have hdom_int : IntegrableOn (fun s ↦ cAT * ‖y s‖ + sp s) (Icc (0 : ℝ) T) :=
      ((memDetLinfty_of_continuousOn (continuousOn_const.mul hy_cont.norm)).integrableOn).add
        hsp_int
    have hr_ii : IntervalIntegrable (fun s ↦ cAT * ‖y s‖ + sp s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hdom_int.mono_set (Icc_subset_Icc_right hr.2))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := rhs) hr.1 ?_ hr_ii
    · have h_sum : ∫ s in (0 : ℝ)..r, (cAT * ‖y s‖ + sp s) =
          (∫ s in (0 : ℝ)..r, cAT * ‖y s‖) + ∫ s in (0 : ℝ)..r, sp s :=
        intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (((memDetLinfty_of_continuousOn
              (continuousOn_const.mul hy_cont.norm)).integrableOn).mono_set
                (Icc_subset_Icc_right hr.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hsp_int.mono_set (Icc_subset_Icc_right hr.2)))
      have hsp_le : ∫ s in (0 : ℝ)..r, sp s ≤ C_sp := by
        have hsp_nn : ∀ s : ℝ, 0 ≤ sp s := fun s ↦ by
          dsimp only [sp]; split_ifs with hs
          · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
          · exact le_rfl
        have hle_T : ∫ s in (0 : ℝ)..r, sp s ≤ ∫ s in Ioc (0 : ℝ) T, sp s := by
          rw [intervalIntegral.integral_of_le hr.1]
          exact setIntegral_mono_set (hsp_int.mono_set Ioc_subset_Icc_self) (.of_forall hsp_nn)
            (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right hr.2 hx)
        have hIoc_eq : ∫ s in Ioc (0 : ℝ) T, sp s =
            ((b : ℝ) - a) * ((Real.sqrt ((b : ℝ) - a))⁻¹ * (cBT * ‖udir‖ + cCT * ‖vdir‖)) := by
          have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ioc (0 : ℝ) T :=
            Ioc_subset_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr hbT)
          have h_ind : sp = (Ioc (a : ℝ) (b : ℝ)).indicator
              (fun _ ↦ (Real.sqrt ((b : ℝ) - a))⁻¹ * (cBT * ‖udir‖ + cCT * ‖vdir‖)) := by
            funext s; simp only [sp, Set.indicator_apply]
          rw [h_ind, setIntegral_indicator measurableSet_Ioc,
            inter_eq_right.mpr hsub, integral_const, Measure.real_def,
            Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc,
            ENNReal.toReal_ofReal hba.le, smul_eq_mul]
        have h_bnd : ((b : ℝ) - a) * ((Real.sqrt ((b : ℝ) - a))⁻¹ * (cBT * ‖udir‖ + cCT * ‖vdir‖)) ≤
            C_sp := by
          rw [← mul_assoc, hba_eq]
          have h1 : cBT * ‖udir‖ + cCT * ‖vdir‖ ≤ max cBT cCT * (‖udir‖ + ‖vdir‖) := by
            have hL := mul_le_mul_of_nonneg_right (le_max_left cBT cCT) (norm_nonneg udir)
            have hR := mul_le_mul_of_nonneg_right (le_max_right cBT cCT) (norm_nonneg vdir)
            linarith
          exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq
            (by dsimp only [C_sp]; ring)
        exact hle_T.trans (hIoc_eq ▸ h_bnd)
      linarith
    · rw [← ae_restrict_iff' measurableSet_Ioc]
      have hres : volume.restrict (Ioc (0 : ℝ) r) ≤ volume.restrict (Icc (0 : ℝ) T) :=
        Measure.restrict_mono Ioc_subset_Icc_self le_rfl |>.trans
          (Measure.restrict_mono (Icc_subset_Icc_right hr.2) le_rfl)
      filter_upwards [hATe.filter_mono (ae_mono hres), hBTe.filter_mono (ae_mono hres),
        hCTe.filter_mono (ae_mono hres)] with s hA hB hC
      have htri : ‖rhs s‖ ≤ ‖matVecMul (c.ATilde s) (y s)‖ + ‖matVecMul (c.BTilde s) (fu s)‖ +
          ‖matVecMul (c.CTilde s) (fv s)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hn1 : ‖matVecMul (c.ATilde s) (y s)‖ ≤ cAT * ‖y s‖ :=
        (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      have hn2 : ‖matVecMul (c.BTilde s) (fu s)‖ ≤ cBT * ‖fu s‖ :=
        (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      have hn3 : ‖matVecMul (c.CTilde s) (fv s)‖ ≤ cCT * ‖fv s‖ :=
        (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      have hfu_bd : ‖fu s‖ ≤ if s ∈ Ioc (a : ℝ) (b : ℝ) then
          (Real.sqrt ((b : ℝ) - a))⁻¹ * ‖udir‖ else 0 := by
        simp only [fu, detSpikeVal_def, hf_iff]; split_ifs
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        · rw [norm_zero]
      have hfv_bd : ‖fv s‖ ≤ if s ∈ Ioc (a : ℝ) (b : ℝ) then
          (Real.sqrt ((b : ℝ) - a))⁻¹ * ‖vdir‖ else 0 := by
        simp only [fv, detSpikeVal_def, hf_iff]; split_ifs
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        · rw [norm_zero]
      have hsp_eq : sp s = cBT * (if s ∈ Ioc (a : ℝ) (b : ℝ) then
          (Real.sqrt ((b : ℝ) - a))⁻¹ * ‖udir‖ else 0) +
          cCT * (if s ∈ Ioc (a : ℝ) (b : ℝ) then
          (Real.sqrt ((b : ℝ) - a))⁻¹ * ‖vdir‖ else 0) := by
        dsimp only [sp]; split_ifs <;> ring
      linarith [mul_le_mul_of_nonneg_left hfu_bd hcBT0, mul_le_mul_of_nonneg_left hfv_bd hcCT0]
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (.of_forall fun _ ↦ hcAT0) hgron
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hexp_le : Real.exp (∫ _ in (0 : ℝ)..(t : ℝ), cAT) ≤ Real.exp (cAT * T) := by
    refine Real.exp_le_exp.mpr ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hcAT0
  have hCsp_nn : 0 ≤ C_sp := by dsimp only [C_sp]; positivity
  calc ‖expectedProcess P X t‖ = ‖y (t : ℝ)‖ := by simp only [y, Real.toNNReal_coe]
    _ ≤ C_sp * Real.exp (∫ _ in (0 : ℝ)..(t : ℝ), cAT) := hres
    _ ≤ C_sp * Real.exp (cAT * T) := mul_le_mul_of_nonneg_left hexp_le hCsp_nn
    _ = C_m * Real.sqrt ((b : ℝ) - a) * (‖udir‖ + ‖vdir‖) := by dsimp only [C_m, C_sp]; ring

/-- General-initial-state coercivity lower bound for `forwardCostFunctional` derived directly from
`exists_forward_uniformConvex_of_isAssumptionA3` (Theorem 3.1) and quadratic/Young bounds. -/
theorem exists_forward_uniformConvex_general_init_of_isAssumptionA3
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) :
    ∃ ρ₁ > 0, ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ C_ξ ≥ 0,
      ∀ ξ, MemAtTimeL2 ℱ P 0 ξ →
        ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
          ρ₁ * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) -
              C_ξ * ∫ ω, ‖ξ ω‖ ^ 2 ∂P ≤
            forwardCostFunctional hSW T c w lam ξ u v := by
  have := hSW.isProbabilityMeasure
  obtain ⟨ρ, hρ, lam₀, hlam₀, hconv⟩ := exists_forward_uniformConvex_of_isAssumptionA3 hSW hc hw ha3
  obtain ⟨K_sde, hK_sde, hsde_bd⟩ := exists_sSup_bound_isForwardStateSol (ℱ := ℱ) (P := P) hc
  refine ⟨ρ / 2, by positivity, lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C_B, hCB, hB_bd⟩ := exists_forwardCostBilinOfQuad_bound (ℱ := ℱ) (P := P) hw lam
  let r₀ : ℝ := ρ / (C_B * (K_sde + 1))
  have hr₀ : 0 < r₀ := by positivity
  let C_ξ : ℝ := (C_B / 2 + C_B / (2 * r₀)) * (K_sde + 1)
  refine ⟨C_ξ, by positivity, fun ξ hξ u v hu hv ↦ ?_⟩
  have h00 := forwardCostFunctional_add_smul hSW hc hw lam hξ
    (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T) hu hv 1
  simp only [zero_add, one_smul, one_pow, one_mul] at h00
  have hu_id : (fun t ω ↦ u t ω) = u := rfl
  have hv_id : (fun t ω ↦ v t ω) = v := rfl
  rw [hu_id, hv_id] at h00
  have hX0 := memContinuousL2_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu hv
  have hXξ := memContinuousL2_forwardStateX hSW hc hξ (memProgressiveL2_zero ℱ P T)
    (memProgressiveL2_zero ℱ P T)
  have hb_cross := hB_bd (hX0.memAtTimeL2 le_rfl) (hXξ.memAtTimeL2 le_rfl)
    hX0.memProgressiveL2 hv hu hXξ.memProgressiveL2 (memProgressiveL2_zero ℱ P T)
    (memProgressiveL2_zero ℱ P T) r₀ hr₀
  have hb_self := hB_bd (hXξ.memAtTimeL2 le_rfl) (hXξ.memAtTimeL2 le_rfl)
    hXξ.memProgressiveL2 (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T)
    hXξ.memProgressiveL2 (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T) 1 zero_lt_one
  have he1 := hsde_bd hSW.ae_continuous hu hv
    (isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu hv)
  have he2 := hsde_bd hSW.ae_continuous (memProgressiveL2_zero ℱ P T)
    (memProgressiveL2_zero ℱ P T) (isForwardStateSol_forwardStateX hSW hc hξ
      (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T))
  have hz0 : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
  have h0_en : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) = 0 := by
    simp [expectedTimeEnergy_apply]
  have h0_enm : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) = 0 := by
    simp [expectedTimeEnergy_apply]
  have hsSup_nn1 : 0 ≤ ∫ ω, (sSup ((fun t ↦
      ‖forwardStateX hSW T c 0 u v t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsSup_nn2 : 0 ≤ ∫ ω, (sSup ((fun t ↦
      ‖forwardStateX hSW T c ξ 0 0 t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hu_nn := expectedTimeEnergy_nonneg P T u
  have hv_nn := expectedTimeEnergy_nonneg P T v
  have hξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  let E0 : ℝ := ∫ ω, ‖forwardStateX hSW T c 0 u v T ω‖ ^ 2 ∂P +
    expectedTimeEnergy P T (forwardStateX hSW T c 0 u v) + expectedTimeEnergy P T v +
    expectedTimeEnergy P T u
  let Eξ : ℝ := ∫ ω, ‖forwardStateX hSW T c ξ 0 0 T ω‖ ^ 2 ∂P +
    expectedTimeEnergy P T (forwardStateX hSW T c ξ 0 0) + 0 + 0
  have hE0_le : E0 ≤ (K_sde + 1) * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
    dsimp only [E0]; rw [hz0, zero_add] at he1; linarith
  have hEξ_le : Eξ ≤ (K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P := by
    dsimp only [Eξ]; rw [h0_en, h0_enm, add_zero, add_zero] at he2; linarith
  have hself_eq : forwardCostFunctional hSW T c w lam ξ 0 0 =
      (1 / 2 : ℝ) * forwardCostBilinOfQuad P T w lam
        (forwardStateX hSW T c ξ 0 0) 0 0 (forwardStateX hSW T c ξ 0 0) 0 0 := by
    simp only [forwardCostFunctional_def, forwardCostOfTriple_def, forwardCostBilinOfQuad_def,
      quadraticCostBilinOfTriple_def, zero_matVecMul, inner_zero_left, integral_zero, zero_add,
      runningQuadForm_eq_runningBilinForm, add_assoc]
  rw [h0_en, h0_enm] at hb_cross hb_self
  have hJξ_bd : |forwardCostFunctional hSW T c w lam ξ 0 0| ≤
      (C_B / 2) * ((K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P) := by
    have hq : |forwardCostBilinOfQuad P T w lam (forwardStateX hSW T c ξ 0 0) 0 0
        (forwardStateX hSW T c ξ 0 0) 0 0| ≤ C_B * Eξ := by
      refine hb_self.trans_eq ?_; dsimp only [Eξ]; ring
    calc |forwardCostFunctional hSW T c w lam ξ 0 0|
        = (1 / 2 : ℝ) * |forwardCostBilinOfQuad P T w lam (forwardStateX hSW T c ξ 0 0) 0 0
            (forwardStateX hSW T c ξ 0 0) 0 0| := by
          rw [hself_eq, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (C_B * Eξ) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (C_B / 2) * ((K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P) := by
          rw [show (1 / 2 : ℝ) * (C_B * Eξ) = (C_B / 2) * Eξ by ring]
          exact mul_le_mul_of_nonneg_left hEξ_le (by positivity)
  have hr_id : C_B * (r₀ / 2) * (K_sde + 1) = ρ / 2 := by
    dsimp only [r₀]; field_simp [hCB.ne', show K_sde + 1 ≠ 0 by positivity]
  have hcross_le : |forwardCostBilinOfQuad P T w lam (forwardStateX hSW T c 0 u v) v u
      (forwardStateX hSW T c ξ 0 0) 0 0| ≤
      (ρ / 2) * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) +
        (C_B / (2 * r₀)) * ((K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P) := by
    have h1 := hb_cross
    change |forwardCostBilinOfQuad P T w lam (forwardStateX hSW T c 0 u v) v u
        (forwardStateX hSW T c ξ 0 0) 0 0| ≤
      C_B * ((r₀ / 2) * E0 + (1 / (2 * r₀)) * Eξ) at h1
    have hmul1 : C_B * (r₀ / 2) * E0 ≤ (ρ / 2) *
        (expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
      calc C_B * (r₀ / 2) * E0 ≤ C_B * (r₀ / 2) * ((K_sde + 1) *
              (expectedTimeEnergy P T u + expectedTimeEnergy P T v)) :=
            mul_le_mul_of_nonneg_left hE0_le (by positivity)
        _ = _ := by rw [← mul_assoc, hr_id]
    have hmul2 : C_B * (1 / (2 * r₀)) * Eξ ≤ (C_B / (2 * r₀)) *
        ((K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P) := by
      rw [show C_B * (1 / (2 * r₀)) = C_B / (2 * r₀) by ring]
      exact mul_le_mul_of_nonneg_left hEξ_le (by positivity)
    linarith
  have hc0 := (hconv lam hlam).1 u v hu hv
  have hJξ_low := (abs_le.mp hJξ_bd).1
  have hcross_low := (abs_le.mp hcross_le).1
  have hCξ_id : C_ξ * ∫ ω, ‖ξ ω‖ ^ 2 ∂P = (C_B / 2) * ((K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P) +
      (C_B / (2 * r₀)) * ((K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P) := by
    dsimp only [C_ξ]; ring
  linarith

end ForwardCoercivity

end Papers.arxiv_2412_20650

end
