module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_15930.EulerVectorMoments

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.Stopping

/-!
# Strong $O(h^{p/2})$ Convergence for Vector State and First-Order Sensitivities

Establishes the coupled error-process Grönwall engine and the strong $O(h^{p/2})$ running-supremum
$L^p$ convergence theorems for the vector state SDE and first-order Jacobian sensitivity matrix in
Section 4.1 (`Vector SDEs and vector parameters`, `SDE_analysis.tex:478-490`) of Michael B. Giles,
*Strong convergence of path sensitivities* (`arXiv:2411.15930v1`):
1. `eulerVectorStateSDE_memLp_and_rpow_sSup_sub_le`: strong $O(h^{p/2})$ convergence of the
   Euler–Maruyama vector state $\widehat{S}_t \in \mathbb{R}^d$ to $S_t \in \mathbb{R}^d$.
2. `eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_sub_le`: strong $O(h^{p/2})$ convergence of
   the Euler Jacobian sensitivity matrix $\widehat{J}_{i,j}(t) \in \mathbb{R}^{d \times r}$ to
   $J_{i,j}(t) = \partial (S_t)_i / \partial \theta_j$.

## Main declarations

* `Papers.«arxiv-2411.15930».eulerVectorStateSDE_memLp_and_rpow_sSup_sub_le`.
* `Papers.«arxiv-2411.15930».eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_sub_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.1 (`SDE_analysis.tex:478-490`): extension of state and first-order path sensitivity
    $O(h^{p/2})$ strong convergence to $d$-dimensional state SDEs driven by $m$-dimensional
    Brownian motion with $r$-dimensional parameter vector $\theta$.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Coupled error-process Fubini and Grönwall engine -/

section ErrorProcessEngine

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Joint `(timeMeasure T).prod P`-measurability for a strongly adapted continuous process. -/
lemma aestronglyMeasurable_uncurry_adapted (T : ℝ≥0)
    {Z : ℝ≥0 → Ω → ℝ} (hZ_adap : StronglyAdapted ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) :
    AEStronglyMeasurable (Function.uncurry Z) ((timeMeasure T).prod P) := by
  obtain ⟨Zpred, hZpred, hind⟩ :=
    hZ_adap.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hZ_cont.mono fun _ hω ↦ hω.isLeftContinuous)
  refine ((hZpred.mono ℱ.predictable_le_prod).measurable).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hind] with ⟨s, ω⟩ hω
  exact hω s

/-- Joint `(timeMeasure T).prod P`-measurability for a grid-frozen strongly adapted continuous
process `s ↦ Z (floorStep h s) ω`. -/
lemma aestronglyMeasurable_uncurry_floorStep (T h : ℝ≥0)
    {Z : ℝ≥0 → Ω → ℝ} (hZ_adap : StronglyAdapted ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) :
    AEStronglyMeasurable (Function.uncurry fun s ω ↦ Z (floorStep h s) ω)
      ((timeMeasure T).prod P) := by
  obtain ⟨Zpred, hZpred, hind⟩ :=
    hZ_adap.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hZ_cont.mono fun _ hω ↦ hω.isLeftContinuous)
  have hm : Measurable (fun z : ℝ≥0 × Ω ↦ Zpred (floorStep h z.1) z.2) :=
    ((hZpred.mono ℱ.predictable_le_prod).measurable).comp
      (((measurable_floorStep h).comp measurable_fst).prodMk measurable_snd)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hind] with ⟨s, ω⟩ hω
  exact hω (floorStep h s)

private lemma aestronglyMeasurable_uncurry_sum {ι : Type*} (s : Finset ι)
    {T : ℝ≥0} {f : ι → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (Function.uncurry (f i)) ((timeMeasure T).prod P)) :
    AEStronglyMeasurable (Function.uncurry fun t ω ↦ ∑ i ∈ s, f i t ω)
      ((timeMeasure T).prod P) := by
  have hm := Finset.aestronglyMeasurable_sum s hf
  refine hm.congr (.of_forall fun ⟨t, ω⟩ ↦ ?_)
  simp [Function.uncurry]

/-- Joint `(timeMeasure T).prod P`-measurability of `|f s ω|`. -/
lemma aestronglyMeasurable_uncurry_abs {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) ((timeMeasure T).prod P)) :
    AEStronglyMeasurable (Function.uncurry fun s ω ↦ |f s ω|) ((timeMeasure T).prod P) :=
  hf.norm.congr (.of_forall fun ⟨s, ω⟩ ↦ by simp [Function.uncurry, Real.norm_eq_abs])

/-- Joint `(timeMeasure T).prod P`-measurability of `|f s ω - g s ω|`. -/
lemma aestronglyMeasurable_uncurry_abs_sub {T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) ((timeMeasure T).prod P))
    (hg : AEStronglyMeasurable (Function.uncurry g) ((timeMeasure T).prod P)) :
    AEStronglyMeasurable (Function.uncurry fun s ω ↦ |f s ω - g s ω|) ((timeMeasure T).prod P) :=
  (hf.sub hg).norm.congr (.of_forall fun ⟨s, ω⟩ ↦ by simp [Function.uncurry, Real.norm_eq_abs])

private lemma prod_integrable_and_fubini_const_bound [IsProbabilityMeasure P]
    {T : ℝ≥0} {p c : ℝ} (_hp : 0 < p) (_hc : 0 ≤ c)
    {Z : ℝ≥0 → Ω → ℝ} (hZ_nn : ∀ s ω, 0 ≤ Z s ω)
    (hZ_meas : AEStronglyMeasurable (Function.uncurry Z) ((timeMeasure T).prod P))
    (hZ_slice : ∀ s ∈ Set.Ioc 0 T,
      Integrable (fun ω ↦ Z s ω ^ p) P ∧ ∫ ω, Z s ω ^ p ∂P ≤ c) :
    Integrable (fun z : ℝ≥0 × Ω ↦ |Z z.1 z.2| ^ p) ((timeMeasure T).prod P) ∧
      ∀ t ∈ Set.Icc 0 T,
        ∫ ω, (∫ s in Set.Ioc 0 t, |Z s ω| ^ p ∂nnvolume) ∂P ≤ c * (t : ℝ) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure_vec T
  have hZp_meas :
      AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ |Z z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    refine ((hZ_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable).congr
      (.of_forall fun z ↦ ?_)
    simp [Function.uncurry, Real.norm_eq_abs]
  have hae_Ioc : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hprod_T : Integrable (fun z : ℝ≥0 × Ω ↦ |Z z.1 z.2| ^ p) ((timeMeasure T).prod P) := by
    rw [integrable_prod_iff hZp_meas]
    refine ⟨hae_Ioc.mono fun s hs ↦ ?_, ?_⟩
    · refine (hZ_slice s hs).1.congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hZ_nn s ω)]
    · refine Integrable.of_bound (hZp_meas.norm.integral_prod_right') c
        (hae_Ioc.mono fun s hs ↦ ?_)
      have hnorm_eq : (fun ω ↦ ‖|Z s ω| ^ p‖) = fun ω ↦ Z s ω ^ p := by
        ext ω; rw [abs_of_nonneg (hZ_nn s ω),
          Real.norm_of_nonneg (Real.rpow_nonneg (hZ_nn s ω) p)]
      simp_rw [hnorm_eq]
      rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn s ω) p)]
      exact (hZ_slice s hs).2
  refine ⟨hprod_T, fun t ht ↦ ?_⟩
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hsub_m : (nnvolume.restrict (Set.Ioc 0 t)).prod P ≤ (timeMeasure T).prod P := by
    refine Measure.prod_mono ?_ le_rfl
    rw [timeMeasure_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le ht.2) (by rw [nnvolume_def])
  have hprod_t := hprod_T.mono_measure hsub_m
  rw [← integral_integral_swap hprod_t]
  have hslice_le : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)),
      (∫ ω, |Z s ω| ^ p ∂P) ≤ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have heq : (fun ω ↦ |Z s ω| ^ p) = fun ω ↦ Z s ω ^ p := by
      ext ω; rw [abs_of_nonneg (hZ_nn s ω)]
    rw [heq]; exact (hZ_slice s hsT).2
  calc ∫ s in Set.Ioc 0 t, (∫ ω, |Z s ω| ^ p ∂P) ∂nnvolume
      ≤ ∫ _ in Set.Ioc 0 t, c ∂nnvolume :=
        setIntegral_mono_ae_restrict hprod_t.integral_prod_left (integrable_const c) hslice_le
    _ = c * (t : ℝ) := by
        rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_vec zero_le, NNReal.coe_zero,
          sub_zero, mul_comm]

/-- Coupled localized multi-dimensional Itô error bound under a shared nonnegative forcing
envelope `G` with time-uniform $L^p$ slice sum bounded by `c_G * r`. -/
lemma localized_multiItoSystem_shared_error_bound [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {E₀ : ι → Ω → ℝ} {μ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {E : ι → ℝ≥0 → Ω → ℝ}
    (hE : ∀ α : ι, IsComponentMultiItoProcess hW (E₀ α) (μ α) (σ α) (E α))
    (hE₀ : ∀ α : ι, E₀ α =ᵐ[P] 0)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    {G : ι → ℝ≥0 → Ω → ℝ} (hG_nn : ∀ α s ω, 0 ≤ G α s ω)
    (hG_meas : ∀ α : ι, AEStronglyMeasurable (Function.uncurry (G α)) ((timeMeasure T).prod P))
    {c_G : ℝ} (hc_G : 0 ≤ c_G) {r : ℝ} (hr : 0 ≤ r)
    (hG_slice_int : ∀ (α : ι), ∀ s ∈ Set.Ioc 0 T, Integrable (fun ω ↦ G α s ω ^ p) P)
    (hG_slice_sum : ∀ s ∈ Set.Ioc 0 T, ∑ α : ι, ∫ ω, G α s ω ^ p ∂P ≤ c_G * r)
    (hμ_bound : ∀ α : ι, ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |μ α s ω| ≤ L_a * G α s ω + L_a * ∑ β : ι, sSup ((fun u ↦ |E β u ω|) '' Set.Icc 0 s))
    (hσ_bound : ∀ (α : ι) (l : Fin m), ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |σ α l s ω| ≤ L_b * G α s ω + L_b * ∑ β : ι, sSup ((fun u ↦ |E β u ω|) '' Set.Icc 0 s)) :
    (∀ α : ι, MemLp (fun ω ↦ sSup ((fun t ↦ |E α t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) ∧
      ∑ α : ι, ∫ ω, (sSup ((fun t ↦ |E α t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        (multiConstShortTimeConst (Fintype.card ι) m p L_a L_b 0 T
          (L_a ^ p * c_G) ((m : ℝ) * (L_b ^ p * c_G)) * (T : ℝ) ^ (p / 2)) * r := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp2_pos : 0 < p / 2 := half_pos hp0
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hE0_zero (α : ι) : E α 0 =ᵐ[P] 0 := ((hE α).zero_ae_eq hc).trans (hE₀ α)
  let A (α : ι) (s : ℝ≥0) (ω : Ω) : ℝ := L_a * G α s ω
  let B (α : ι) (_ : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := L_b * G α s ω
  have hG_α_le (α : ι) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      ∫ ω, G α s ω ^ p ∂P ≤ c_G * r :=
    (Finset.single_le_sum (fun β _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (hG_nn β s ω) p)
      (Finset.mem_univ α)).trans (hG_slice_sum s hs)
  have hA_fub (α : ι) := prod_integrable_and_fubini_const_bound hp0
    (mul_nonneg (Real.rpow_nonneg hLa p) (mul_nonneg hc_G hr))
    (fun s ω ↦ mul_nonneg hLa (hG_nn α s ω)) ((hG_meas α).const_mul L_a)
    fun s hs ↦ by
      have heq : (fun ω ↦ (L_a * G α s ω) ^ p) = fun ω ↦ L_a ^ p * G α s ω ^ p := by
        ext ω; exact Real.mul_rpow hLa (hG_nn α s ω)
      rw [heq]
      refine ⟨(hG_slice_int α s hs).const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hG_α_le α s hs) (Real.rpow_nonneg hLa p)
  have hB_fub (α : ι) (l : Fin m) := prod_integrable_and_fubini_const_bound hp0
    (mul_nonneg (Real.rpow_nonneg hLb p) (mul_nonneg hc_G hr))
    (fun s ω ↦ mul_nonneg hLb (hG_nn α s ω)) ((hG_meas α).const_mul L_b)
    fun s hs ↦ by
      have heq : (fun ω ↦ (L_b * G α s ω) ^ p) = fun ω ↦ L_b ^ p * G α s ω ^ p := by
        ext ω; exact Real.mul_rpow hLb (hG_nn α s ω)
      rw [heq]
      refine ⟨(hG_slice_int α s hs).const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hG_α_le α s hs) (Real.rpow_nonneg hLb p)
  have hG_int_sum : ∀ t ∈ Set.Icc 0 T,
      ∑ α : ι, ∫ ω, (∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume) ∂P ≤ c_G * r * (t : ℝ) := by
    intro t ht
    have h1_fub (α : ι) := prod_integrable_and_fubini_const_bound hp0 (mul_nonneg hc_G hr)
      (hG_nn α) (hG_meas α) fun s hs ↦ ⟨hG_slice_int α s hs, hG_α_le α s hs⟩
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hsub_m : (nnvolume.restrict (Set.Ioc 0 t)).prod P ≤ (timeMeasure T).prod P := by
      refine Measure.prod_mono ?_ le_rfl
      rw [timeMeasure_def]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le ht.2) (by rw [nnvolume_def])
    have hswap (α : ι) :
        (∫ ω, (∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume) ∂P) =
          ∫ s in Set.Ioc 0 t, (∫ ω, G α s ω ^ p ∂P) ∂nnvolume := by
      have hpr := (h1_fub α).1.mono_measure hsub_m
      have heq : (∫ ω, (∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume) ∂P) =
          ∫ ω, (∫ s in Set.Ioc 0 t, |G α s ω| ^ p ∂nnvolume) ∂P := by
        congr 1 with ω; congr 1 with s; rw [abs_of_nonneg (hG_nn α s ω)]
      rw [heq, ← integral_integral_swap hpr]
      congr 1 with s; congr 1 with ω; rw [abs_of_nonneg (hG_nn α s ω)]
    simp_rw [hswap]
    have hα_int (α : ι) :
        Integrable (fun s ↦ ∫ ω, G α s ω ^ p ∂P) (nnvolume.restrict (Set.Ioc 0 t)) := by
      refine (((h1_fub α).1.mono_measure hsub_m).integral_prod_left).congr (.of_forall fun s ↦ ?_)
      dsimp only; congr 1 with ω; rw [abs_of_nonneg (hG_nn α s ω)]
    rw [← integral_sum_finset Finset.univ fun α _ ↦ hα_int α]
    calc ∫ s in Set.Ioc 0 t, (∑ α : ι, ∫ ω, G α s ω ^ p ∂P) ∂nnvolume
        ≤ ∫ _ in Set.Ioc 0 t, (c_G * r) ∂nnvolume :=
          setIntegral_mono_ae_restrict
            (integrable_sum_finset Finset.univ fun α _ ↦ hα_int α)
            (integrable_const _)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
              hG_slice_sum s ⟨hs.1, hs.2.trans ht.2⟩)
      _ = c_G * r * (t : ℝ) := by
          rw [integral_const, smul_eq_mul, nnvolume_Ioc_real_vec zero_le, NNReal.coe_zero,
            sub_zero, mul_comm]
  let C_μ (t : ℝ≥0) : ℝ := (L_a ^ p * c_G * r) * (t : ℝ)
  let C_σ (t : ℝ≥0) : ℝ := ((m : ℝ) * (L_b ^ p * c_G) * r) * (t : ℝ)
  have hC_μ_mono : MonotoneOn C_μ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12) (by positivity)
  have hC_σ_mono : MonotoneOn C_σ (Set.Icc 0 T) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h12) (by positivity)
  have hC_μ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_μ t := fun t _ ↦ by dsimp [C_μ]; positivity
  have hC_σ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C_σ t := fun t _ ↦ by dsimp [C_σ]; positivity
  have hC_μ_bound : ∀ t ∈ Set.Icc 0 T,
      ∑ α : ι, ∫ ω, (∫ s in Set.Ioc 0 t, |A α s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t := by
    intro t ht
    have heq (α : ι) : (∫ ω, (∫ s in Set.Ioc 0 t, |A α s ω| ^ p ∂nnvolume) ∂P) =
        L_a ^ p * ∫ ω, (∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume) ∂P := by
      have h1 : ∀ ω, (∫ s in Set.Ioc 0 t, |A α s ω| ^ p ∂nnvolume) =
          L_a ^ p * ∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume := fun ω ↦ by
        have hs_eq : ∀ s, |A α s ω| ^ p = L_a ^ p * G α s ω ^ p := fun s ↦ by
          dsimp [A]; rw [abs_of_nonneg (mul_nonneg hLa (hG_nn α s ω)),
            Real.mul_rpow hLa (hG_nn α s ω)]
        simp_rw [hs_eq, integral_const_mul]
      simp_rw [h1, integral_const_mul]
    simp_rw [heq, ← Finset.mul_sum]
    calc L_a ^ p * ∑ α : ι, ∫ ω, (∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume) ∂P
        ≤ L_a ^ p * (c_G * r * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hG_int_sum t ht) (Real.rpow_nonneg hLa p)
      _ = C_μ t := by dsimp [C_μ]; ring
  have hC_σ_bound : ∀ t ∈ Set.Icc 0 T,
      ∑ α : ι, ∑ l : Fin m, ∫ ω, (∫ s in Set.Ioc 0 t, |B α l s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t := by
    intro t ht
    have heq (α : ι) (l : Fin m) :
        (∫ ω, (∫ s in Set.Ioc 0 t, |B α l s ω| ^ p ∂nnvolume) ∂P) =
        L_b ^ p * ∫ ω, (∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume) ∂P := by
      have h1 : ∀ ω, (∫ s in Set.Ioc 0 t, |B α l s ω| ^ p ∂nnvolume) =
          L_b ^ p * ∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume := fun ω ↦ by
        have hs_eq : ∀ s, |B α l s ω| ^ p = L_b ^ p * G α s ω ^ p := fun s ↦ by
          dsimp [B]; rw [abs_of_nonneg (mul_nonneg hLb (hG_nn α s ω)),
            Real.mul_rpow hLb (hG_nn α s ω)]
        simp_rw [hs_eq, integral_const_mul]
      simp_rw [h1, integral_const_mul]
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    calc (m : ℝ) * (L_b ^ p * ∑ α : ι, ∫ ω, (∫ s in Set.Ioc 0 t, G α s ω ^ p ∂nnvolume) ∂P)
        ≤ (m : ℝ) * (L_b ^ p * (c_G * r * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hG_int_sum t ht) (Real.rpow_nonneg hLb p))
            (Nat.cast_nonneg m)
      _ = C_σ t := by dsimp [C_σ]; ring
  have hsup_eq_ae : ∀ᵐ ω ∂P, ∀ (β : ι) (s : ℝ≥0),
      sSup ((fun u ↦ |E β u ω|) '' Set.Icc 0 s) =
        sSup ((fun u ↦ |E β u ω - E β 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr hE0_zero] with ω h0 β s
    congr 1; ext y
    constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;> simp [h0 β]
  have hμ_b' (α : ι) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |μ α s ω| ≤ A α s ω + L_a * ∑ β : ι, sSup ((fun u ↦ |E β u ω - E β 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hμ_bound α, hsup_eq_ae] with ω hμω heq s hs
    simp_rw [← heq _ s]; exact hμω s hs
  have hσ_b' (α : ι) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |σ α l s ω| ≤
        B α l s ω + L_b * ∑ β : ι, sSup ((fun u ↦ |E β u ω - E β 0 ω|) '' Set.Icc 0 s) := by
    filter_upwards [hσ_bound α l, hsup_eq_ae] with ω hσω heq s hs
    simp_rw [← heq _ s]; exact hσω s hs
  obtain ⟨hmem_sub, hbound_sub⟩ := localized_multiItoSystem_memLp_and_rpow_sSup_sub_le hW hc hE
    (zero_le : (0 : ℝ≥0) ≤ T) hp hLa hLb (fun α ↦ (hA_fub α).1) (fun α l ↦ (hB_fub α l).1)
    hμ_b' hσ_b' hC_μ_mono hC_σ_mono hC_μ_nn hC_σ_nn hC_μ_bound hC_σ_bound
  have hmem_tot (α : ι) :
      MemLp (fun ω ↦ sSup ((fun t ↦ |E α t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P :=
    (hmem_sub α).ae_eq (hsup_eq_ae.mono fun ω heq ↦ (heq α T).symm)
  refine ⟨hmem_tot, ?_⟩
  have hsum_eq :
      (∑ α : ι, ∫ ω, (sSup ((fun t ↦ |E α t ω|) '' Set.Icc 0 T)) ^ p ∂P) =
        ∑ α : ι, ∫ ω, (sSup ((fun t ↦ |E α t ω - E α 0 ω|) '' Set.Icc 0 T)) ^ p ∂P :=
    Finset.sum_congr rfl fun α _ ↦ integral_congr_ae
      (hsup_eq_ae.mono fun ω heq ↦ by dsimp only; rw [heq α T])
  rw [hsum_eq]
  refine (hbound_sub T ⟨zero_le, le_rfl⟩).trans ?_
  dsimp [multiGronwallBound, multiConstShortTimeConst, C_μ, C_σ]
  simp only [sub_zero]
  rcases (NNReal.coe_nonneg T).eq_or_lt with hT0 | hT_pos
  · rw [← hT0]; simp [Real.zero_rpow hp2_pos.ne']
  · have hr1 : (T : ℝ) ^ (p - 1) * (L_a ^ p * c_G * r * (T : ℝ)) =
        (T : ℝ) ^ (p / 2) * (L_a ^ p * c_G) * (T : ℝ) ^ (p / 2) * r := by
      have heq : (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ (p / 2) * (T : ℝ) ^ (p / 2) := by
        calc (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ (p - 1) * (T : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (T : ℝ) ^ p := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
          _ = (T : ℝ) ^ (p / 2 + p / 2) := by ring_nf
          _ = (T : ℝ) ^ (p / 2) * (T : ℝ) ^ (p / 2) := Real.rpow_add hT_pos _ _
      calc (T : ℝ) ^ (p - 1) * (L_a ^ p * c_G * r * (T : ℝ))
          = ((T : ℝ) ^ (p - 1) * (T : ℝ)) * L_a ^ p * c_G * r := by ring
        _ = (T : ℝ) ^ (p / 2) * (L_a ^ p * c_G) * (T : ℝ) ^ (p / 2) * r := by rw [heq]; ring
    have hr2 : (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
          ((m : ℝ) * (L_b ^ p * c_G) * r * (T : ℝ)) =
        (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * ((m : ℝ) * (L_b ^ p * c_G)) *
          (T : ℝ) ^ (p / 2) * r := by
      have heq : (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) = (T : ℝ) ^ (p / 2) := by
        calc (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) = (T : ℝ) ^ (p / 2 - 1) * (T : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (T : ℝ) ^ (p / 2) := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
      calc (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
            ((m : ℝ) * (L_b ^ p * c_G) * r * (T : ℝ))
          = (max 1 (m : ℝ)) ^ (p - 1) * brownianBdgConst p * ((m : ℝ) * (L_b ^ p * c_G)) *
              ((T : ℝ) ^ (p / 2 - 1) * (T : ℝ)) * r := by ring
        _ = _ := by rw [heq]
    rw [hr1, hr2]
    exact le_of_eq (by ring)

/-- Finite-sum $L^p$ and $p$-th moment bound via `rpow_fintype_sum_le`. -/
lemma memLp_and_rpow_sum_le [IsProbabilityMeasure P] {κ : Type*} [Fintype κ]
    {p : ℝ} (hp1 : 1 ≤ p) {f : κ → Ω → ℝ}
    (hf_nn : ∀ q : κ, ∀ ω, 0 ≤ f q ω)
    (hf_lp : ∀ q : κ, MemLp (f q) (ENNReal.ofReal p) P)
    {C : ℝ} (hsum_le : ∑ q : κ, ∫ ω, f q ω ^ p ∂P ≤ C) :
    MemLp (fun ω ↦ ∑ q : κ, f q ω) (ENNReal.ofReal p) P ∧
      Integrable (fun ω ↦ (∑ q : κ, f q ω) ^ p) P ∧
      ∫ ω, (∑ q : κ, f q ω) ^ p ∂P ≤ (max 1 (Fintype.card κ : ℝ)) ^ (p - 1) * C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hS_lp : MemLp (fun ω ↦ ∑ q : κ, f q ω) (ENNReal.ofReal p) P :=
    memLp_sum_finset Finset.univ fun q _ ↦ hf_lp q
  have hS_int : Integrable (fun ω ↦ (∑ q : κ, f q ω) ^ p) P := by
    refine (integrable_rpow_of_memLp_abs_vec hp0 hS_lp).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [abs_of_nonneg (Finset.sum_nonneg fun q _ ↦ hf_nn q ω)]
  have hq_int (q : κ) : Integrable (fun ω ↦ f q ω ^ p) P := by
    refine (integrable_rpow_of_memLp_abs_vec hp0 (hf_lp q)).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [abs_of_nonneg (hf_nn q ω)]
  have hrhs_int := (integrable_sum_finset Finset.univ fun q _ ↦ hq_int q).const_mul
    ((max 1 (Fintype.card κ : ℝ)) ^ (p - 1))
  refine ⟨hS_lp, hS_int, ?_⟩
  calc ∫ ω, (∑ q : κ, f q ω) ^ p ∂P
      ≤ ∫ ω, ((max 1 (Fintype.card κ : ℝ)) ^ (p - 1) * ∑ q : κ, f q ω ^ p) ∂P :=
        integral_mono hS_int hrhs_int fun ω ↦ rpow_fintype_sum_le (fun q ↦ hf_nn q ω) hp1
    _ = (max 1 (Fintype.card κ : ℝ)) ^ (p - 1) * ∑ q : κ, ∫ ω, f q ω ^ p ∂P := by
        rw [integral_const_mul, integral_sum_finset Finset.univ fun q _ ↦ hq_int q]
    _ ≤ (max 1 (Fintype.card κ : ℝ)) ^ (p - 1) * C :=
        mul_le_mul_of_nonneg_left hsum_le
          (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

/-- Pointwise $L^p$ evaluation bound dominated by the `[0, T]` running supremum. -/
lemma memLp_eval_le_sSup {T t : ℝ≥0} (ht : t ∈ Set.Icc 0 T)
    {p : ℝ} (hp0 : 0 < p) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_adap : StronglyAdapted ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ Z u ω))
    (hM_lp : MemLp (fun ω ↦ sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ |Z t ω|) (ENNReal.ofReal p) P ∧
      ∫ ω, |Z t ω| ^ p ∂P ≤ ∫ ω, (sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 T)) ^ p ∂P := by
  have hm : AEStronglyMeasurable (fun ω ↦ |Z t ω|) P :=
    (((hZ_adap t).mono (ℱ.le t)).norm).aestronglyMeasurable
  have hpt : ∀ᵐ ω ∂P, |Z t ω| ≤ sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 T) :=
    hZ_cont.mono fun ω hcω ↦ le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ht, rfl⟩
  have hM_nn : ∀ᵐ ω ∂P, 0 ≤ sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 T) :=
    hZ_cont.mono fun ω hcω ↦ sSup_abs_Icc_nonneg_vec zero_le hcω
  have hlp : MemLp (fun ω ↦ |Z t ω|) (ENNReal.ofReal p) P := by
    refine hM_lp.mono hm ?_
    filter_upwards [hpt, hM_nn] with ω hle hnn
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg hnn]; exact hle
  have hint1 : Integrable (fun ω ↦ |Z t ω| ^ p) P := by
    simpa only [abs_abs] using integrable_rpow_of_memLp_abs_vec hp0 hlp
  have hint2 : Integrable (fun ω ↦ (sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 T)) ^ p) P := by
    refine (integrable_rpow_of_memLp_abs_vec hp0 hM_lp).congr ?_
    filter_upwards [hM_nn] with ω hnn
    rw [abs_of_nonneg hnn]
  refine ⟨hlp, integral_mono_ae hint1 hint2 ?_⟩
  filter_upwards [hpt] with ω hle
  exact Real.rpow_le_rpow (abs_nonneg _) hle hp0.le

/-- Pointwise $L^p$ increment bound dominated by the `[t₀, s]` running-supremum increment. -/
lemma memLp_eval_sub_le_sSup {t₀ s : ℝ≥0} (hts : t₀ ≤ s)
    {p : ℝ} (hp0 : 0 < p) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_adap : StronglyAdapted ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ Z u ω))
    (hM_lp : MemLp (fun ω ↦ sSup ((fun u ↦ |Z u ω - Z t₀ ω|) '' Set.Icc t₀ s))
      (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ |Z s ω - Z t₀ ω|) (ENNReal.ofReal p) P ∧
      ∫ ω, |Z s ω - Z t₀ ω| ^ p ∂P ≤
        ∫ ω, (sSup ((fun u ↦ |Z u ω - Z t₀ ω|) '' Set.Icc t₀ s)) ^ p ∂P := by
  let W (u : ℝ≥0) (ω : Ω) : ℝ := Z u ω - Z t₀ ω
  have hm : AEStronglyMeasurable (fun ω ↦ |W s ω|) P :=
    ((((hZ_adap s).sub ((hZ_adap t₀).mono (ℱ.mono hts))).mono (ℱ.le s)).norm).aestronglyMeasurable
  have hW_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ W u ω) :=
    hZ_cont.mono fun ω hcω ↦ hcω.sub continuous_const
  have hpt : ∀ᵐ ω ∂P, |W s ω| ≤ sSup ((fun u ↦ |W u ω|) '' Set.Icc t₀ s) :=
    hW_cont.mono fun ω hcW ↦ le_csSup (isCompact_Icc.image hcW.abs).bddAbove ⟨s, ⟨hts, le_rfl⟩, rfl⟩
  have hM_nn : ∀ᵐ ω ∂P, 0 ≤ sSup ((fun u ↦ |W u ω|) '' Set.Icc t₀ s) :=
    hW_cont.mono fun ω hcW ↦ sSup_abs_Icc_nonneg_vec hts hcW
  have hlp : MemLp (fun ω ↦ |W s ω|) (ENNReal.ofReal p) P := by
    refine hM_lp.mono hm ?_
    filter_upwards [hpt, hM_nn] with ω hle hnn
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg hnn]; exact hle
  have hint1 : Integrable (fun ω ↦ |W s ω| ^ p) P := by
    simpa only [abs_abs] using integrable_rpow_of_memLp_abs_vec hp0 hlp
  have hint2 : Integrable (fun ω ↦ (sSup ((fun u ↦ |W u ω|) '' Set.Icc t₀ s)) ^ p) P := by
    refine (integrable_rpow_of_memLp_abs_vec hp0 hM_lp).congr ?_
    filter_upwards [hM_nn] with ω hnn
    rw [abs_of_nonneg hnn]
  refine ⟨hlp, integral_mono_ae hint1 hint2 ?_⟩
  filter_upwards [hpt] with ω hle
  exact Real.rpow_le_rpow (abs_nonneg _) hle hp0.le

private lemma sqrt_mul_rpow_eq {C hr p : ℝ} (hC : 0 ≤ C) (hhr : 0 ≤ hr) :
    (C * hr ^ p) ^ ((1 : ℝ) / 2) = C ^ ((1 : ℝ) / 2) * hr ^ (p / 2) := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg hhr p), ← Real.rpow_mul hhr,
    show p * ((1 : ℝ) / 2) = p / 2 by ring]

private lemma integral_add3_eq {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    (∫ ω, (f₁ ω + f₂ ω + f₃ ω) ∂P) = ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

end ErrorProcessEngine

/-! ### Theorem 1: Strong $O(h^{p/2})$ convergence for the vector state SDE -/

section VectorStateConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Strong $O(h^{p/2})$ $L^p$ running-supremum convergence for the $d$-dimensional vector state
SDE** (`SDE_analysis.tex:133-138, 480-489`): under global state-Lipschitz drift and diffusion
bounds, if $(S_0)_i \in L^p(P)$ ($p \ge 2$) for all $i \in \mathrm{Fin}\,d$, there exists
$c_p^{(3,S)} \ge 0$ (independent of $h$ and $\widehat{S}$) such that for every $h > 0$ and every
continuous Euler–Maruyama solution $\widehat{S}_t$,
$$\sum_{i=1}^d \mathbb{E}\Bigl[\sup_{0 \le t \le T} |(\widehat{S}_t)_i - (S_t)_i|^p\Bigr]
  \le c_p^{(3,S)}\, h^{p/2}.$$ -/
theorem eulerVectorStateSDE_memLp_and_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ}
    {b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha_lip : ∀ x y i, |a θ x i - a θ y i| ≤ L_a * ∑ q : Fin d, |x q - y q|)
    (hb_lip : ∀ x y i l, |b θ x i l - b θ y i l| ≤ L_b * ∑ q : Fin d, |x q - y q|)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S₀ : Ω → Fin d → ℝ} (hS₀_lp : ∀ i : Fin d, MemLp (fun ω ↦ S₀ ω i) (ENNReal.ofReal p) P)
    {S : ℝ≥0 → Ω → Fin d → ℝ} (hS : IsVectorStateSDE hW a b θ S₀ S) :
    ∃ c₃ : ℝ, 0 ≤ c₃ ∧
      ∀ (h : ℝ≥0), 0 < h → ∀ (Shat : ℝ≥0 → Ω → Fin d → ℝ),
        IsEulerVectorStateSDE hW a b θ h S₀ Shat →
        (∀ i : Fin d,
          MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω i - S t ω i|) '' Set.Icc 0 T))
            (ENNReal.ofReal p) P) ∧
        ∑ i : Fin d,
          ∫ ω, (sSup ((fun t ↦ |Shat t ω i - S t ω i|) '' Set.Icc 0 T)) ^ p ∂P ≤
            c₃ * (h : ℝ) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp2_nn : 0 ≤ p / 2 := (half_pos hp0).le
  have hS_proc (i : Fin d) := (isVectorStateSDE_iff hW a b θ S₀ S).mp hS i
  obtain ⟨c₂_S, hc₂_S_nn, hS_inc⟩ := vectorStateSDE_rpow_sSup_sub_le hW hc hLa hLb ha_lip hb_lip
    T hp hS₀_lp hS
  let c_G : ℝ := (d : ℝ) * ((max 1 (d : ℝ)) ^ (p - 1) * c₂_S)
  have hc_G_nn : 0 ≤ c_G := by
    dsimp [c_G]
    have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let c₃ : ℝ := multiConstShortTimeConst (Fintype.card (Fin d)) m p L_a L_b 0 T
    (L_a ^ p * c_G) ((m : ℝ) * (L_b ^ p * c_G)) * (T : ℝ) ^ (p / 2)
  have hc₃_nn : 0 ≤ c₃ :=
    mul_nonneg (multiConstShortTimeConst_nonneg (N := Fintype.card (Fin d)) (m := m) hp hLa hLb
      (zero_le : (0 : ℝ≥0) ≤ T) (by positivity) (by positivity)) (by positivity)
  refine ⟨c₃, hc₃_nn, fun h hh Shat hShat ↦ ?_⟩
  have hShat_proc (i : Fin d) := (isEulerVectorStateSDE_iff hW a b θ h S₀ Shat).mp hShat i
  have hE_proc (i : Fin d) := (hShat_proc i).sub hc (hS_proc i)
  let G (_ : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ q : Fin d, |S s ω q - S (floorStep h s) ω q|
  have hG_nn (i : Fin d) (s : ℝ≥0) (ω : Ω) : 0 ≤ G i s ω :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hG_meas (i : Fin d) :
      AEStronglyMeasurable (Function.uncurry (G i)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      ((aestronglyMeasurable_uncurry_adapted T (hS_proc q).stronglyAdapted
        (hS_proc q).ae_continuous).sub
        (aestronglyMeasurable_uncurry_floorStep T h (hS_proc q).stronglyAdapted
          (hS_proc q).ae_continuous)).norm.congr
        (.of_forall fun ⟨_, _⟩ ↦ Real.norm_eq_abs _)
  have hslice (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      Integrable (fun ω ↦ (∑ q : Fin d, |S s ω q - S (floorStep h s) ω q|) ^ p) P ∧
        ∫ ω, (∑ q : Fin d, |S s ω q - S (floorStep h s) ω q|) ^ p ∂P ≤
          ((max 1 (d : ℝ)) ^ (p - 1) * c₂_S) * (h : ℝ) ^ (p / 2) := by
    obtain ⟨hinc_lp, hinc_b⟩ := hS_inc (floorStep h s) s (floorStep_le h s) hs.2
    have hq (q : Fin d) := memLp_eval_sub_le_sSup (floorStep_le h s) hp0
      (hS_proc q).stronglyAdapted (hS_proc q).ae_continuous (hinc_lp q)
    have hq_lp (q : Fin d) := (hq q).1
    have hq_int_le (q : Fin d) := (hq q).2
    have hsum_q : ∑ q : Fin d, ∫ ω, |S s ω q - S (floorStep h s) ω q| ^ p ∂P ≤
        c₂_S * (h : ℝ) ^ (p / 2) := by
      calc ∑ q : Fin d, ∫ ω, |S s ω q - S (floorStep h s) ω q| ^ p ∂P
          ≤ ∑ q : Fin d, ∫ ω, (sSup ((fun u ↦ |S u ω q - S (floorStep h s) ω q|) ''
              Set.Icc (floorStep h s) s)) ^ p ∂P := Finset.sum_le_sum fun q _ ↦ hq_int_le q
        _ ≤ c₂_S * ((s : ℝ) - (floorStep h s : ℝ)) ^ (p / 2) := hinc_b
        _ ≤ c₂_S * (h : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h s)))
                (sub_floorStep_le hh s) hp2_nn) hc₂_S_nn
    obtain ⟨_, hint, hle⟩ := memLp_and_rpow_sum_le hp1 (fun _ _ ↦ abs_nonneg _) hq_lp hsum_q
    rw [Fintype.card_fin] at hle
    exact ⟨hint, hle.trans_eq (by ring)⟩
  have hG_slice_sum : ∀ s ∈ Set.Ioc 0 T,
      ∑ i : Fin d, ∫ ω, G i s ω ^ p ∂P ≤ c_G * (h : ℝ) ^ (p / 2) := by
    intro s hs
    calc ∑ i : Fin d, ∫ ω, G i s ω ^ p ∂P
        ≤ ∑ _ : Fin d, (((max 1 (d : ℝ)) ^ (p - 1) * c₂_S) * (h : ℝ) ^ (p / 2)) :=
          Finset.sum_le_sum fun _ _ ↦ (hslice s hs).2
      _ = c_G * (h : ℝ) ^ (p / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [c_G]; ring
  have hμ_b (i : Fin d) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |a θ (Shat (floorStep h s) ω) i - a θ (S s ω) i| ≤
        L_a * G i s ω +
          L_a * ∑ q : Fin d, sSup ((fun u ↦ |Shat u ω q - S u ω q|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hE_proc q).ae_continuous] with ω hcE s _
    have h1 := ha_lip (Shat (floorStep h s) ω) (S s ω) i
    have h2 : (∑ q : Fin d, |Shat (floorStep h s) ω q - S s ω q|) ≤
        G i s ω + ∑ q : Fin d, sSup ((fun u ↦ |Shat u ω q - S u ω q|) '' Set.Icc 0 s) := by
      dsimp only [G]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have htri : |Shat (floorStep h s) ω q - S s ω q| ≤
          |S s ω q - S (floorStep h s) ω q| +
            |Shat (floorStep h s) ω q - S (floorStep h s) ω q| := by
        linarith [abs_sub_le (Shat (floorStep h s) ω q) (S (floorStep h s) ω q) (S s ω q),
          abs_sub_comm (S (floorStep h s) ω q) (S s ω q)]
      exact htri.trans (add_le_add le_rfl
        (le_csSup (isCompact_Icc.image (hcE q).abs).bddAbove
          ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩))
    linarith [mul_le_mul_of_nonneg_left h2 hLa]
  have hσ_b (i : Fin d) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |b θ (Shat (floorStep h s) ω) i l - b θ (S s ω) i l| ≤
        L_b * G i s ω +
          L_b * ∑ q : Fin d, sSup ((fun u ↦ |Shat u ω q - S u ω q|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hE_proc q).ae_continuous] with ω hcE s _
    have h1 := hb_lip (Shat (floorStep h s) ω) (S s ω) i l
    have h2 : (∑ q : Fin d, |Shat (floorStep h s) ω q - S s ω q|) ≤
        G i s ω + ∑ q : Fin d, sSup ((fun u ↦ |Shat u ω q - S u ω q|) '' Set.Icc 0 s) := by
      dsimp only [G]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have htri : |Shat (floorStep h s) ω q - S s ω q| ≤
          |S s ω q - S (floorStep h s) ω q| +
            |Shat (floorStep h s) ω q - S (floorStep h s) ω q| := by
        linarith [abs_sub_le (Shat (floorStep h s) ω q) (S (floorStep h s) ω q) (S s ω q),
          abs_sub_comm (S (floorStep h s) ω q) (S s ω q)]
      exact htri.trans (add_le_add le_rfl
        (le_csSup (isCompact_Icc.image (hcE q).abs).bddAbove
          ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩))
    linarith [mul_le_mul_of_nonneg_left h2 hLb]
  exact localized_multiItoSystem_shared_error_bound hW hc hE_proc
    (fun _ ↦ .of_forall fun _ ↦ sub_self _) T hp hLa hLb hG_nn hG_meas hc_G_nn
    (Real.rpow_nonneg (NNReal.coe_nonneg h) _) (fun _ s hs ↦ (hslice s hs).1)
    hG_slice_sum hμ_b hσ_b

end VectorStateConvergence

/-! ### Theorem 2: Strong $O(h^{p/2})$ convergence for Jacobian first sensitivities -/

section VectorFirstSensitivityConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Strong $O(h^{p/2})$ $L^p$ running-supremum convergence for the first-order Jacobian
sensitivity matrix** $J_{i,j}(t) = \partial (S_t)_i / \partial \theta_j$
(`SDE_analysis.tex:380-390, 484`): under bounded and state-Lipschitz first-order drift and
diffusion derivatives, if $S_0, J_0 \in L^{2p}(P)$ ($p \ge 2$), there exists
$c_p^{(3,J)} \ge 0$ (independent of $h$, $\widehat{S}$, and $\widehat{J}$) such that for every
$h > 0$,
$$\sum_{i=1}^d \sum_{j=1}^r
  \mathbb{E}\Bigl[\sup_{0 \le t \le T} |\widehat{J}_{i,j}(t) - J_{i,j}(t)|^p\Bigr]
  \le c_p^{(3,J)}\, h^{p/2}.$$ -/
theorem eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ}
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ}
    {b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha_lip : ∀ x y i, |a θ x i - a θ y i| ≤ L_a * ∑ q : Fin d, |x q - y q|)
    (hb_lip : ∀ x y i l, |b θ x i l - b θ y i l| ≤ L_b * ∑ q : Fin d, |x q - y q|)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a) (hda_bdd : ∀ x i j, |da θ x i j| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b) (hdb_bdd : ∀ x i l j, |db θ x i l j| ≤ L_b)
    (ha'_lip : ∀ x y i q, |a' θ x i q - a' θ y i q| ≤ L_a * ∑ u : Fin d, |x u - y u|)
    (hda_lip : ∀ x y i j, |da θ x i j - da θ y i j| ≤ L_a * ∑ u : Fin d, |x u - y u|)
    (hb'_lip : ∀ x y i l q, |b' θ x i l q - b' θ y i l q| ≤ L_b * ∑ u : Fin d, |x u - y u|)
    (hdb_lip : ∀ x y i l j, |db θ x i l j - db θ y i l j| ≤ L_b * ∑ u : Fin d, |x u - y u|)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S₀ : Ω → Fin d → ℝ}
    (hS₀_lp2 : ∀ i : Fin d, MemLp (fun ω ↦ S₀ ω i) (ENNReal.ofReal (2 * p)) P)
    {J₀ : Ω → Fin d → Fin r → ℝ}
    (hJ₀_lp2 : ∀ (i : Fin d) (j : Fin r), MemLp (fun ω ↦ J₀ ω i j) (ENNReal.ofReal (2 * p)) P)
    {S : ℝ≥0 → Ω → Fin d → ℝ} (hS : IsVectorStateSDE hW a b θ S₀ S)
    {J : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJ : IsVectorFirstSensitivitySDE hW a' da b' db θ S J₀ J) :
    ∃ c₃ : ℝ, 0 ≤ c₃ ∧
      ∀ (h : ℝ≥0), 0 < h →
        ∀ (Shat : ℝ≥0 → Ω → Fin d → ℝ) (Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ),
          IsEulerVectorStateSDE hW a b θ h S₀ Shat →
          IsEulerVectorFirstSensitivitySDE hW a' da b' db θ h Shat J₀ Jhat →
          (∀ (i : Fin d) (j : Fin r),
            MemLp (fun ω ↦ sSup ((fun t ↦ |Jhat t ω i j - J t ω i j|) '' Set.Icc 0 T))
              (ENNReal.ofReal p) P) ∧
          ∑ x : Fin d × Fin r,
            ∫ ω, (sSup ((fun t ↦ |Jhat t ω x.1 x.2 - J t ω x.1 x.2|) '' Set.Icc 0 T)) ^ p ∂P ≤
              c₃ * (h : ℝ) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  have h2p1 : 1 ≤ 2 * p := by linarith
  have hp2_nn : 0 ≤ p / 2 := (half_pos hp0).le
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hJ₀_lp (i : Fin d) (j : Fin r) : MemLp (fun ω ↦ J₀ ω i j) (ENNReal.ofReal p) P :=
    (hJ₀_lp2 i j).mono_exponent hp_le_2p
  have hS_proc (i : Fin d) := (isVectorStateSDE_iff hW a b θ S₀ S).mp hS i
  have hJ_proc (x : Fin d × Fin r) :=
    (isVectorFirstSensitivitySDE_iff hW a' da b' db θ S J₀ J).mp hJ x.1 x.2
  obtain ⟨c₃_S2, hc₃_S2_nn, hS_conv2⟩ := eulerVectorStateSDE_memLp_and_rpow_sSup_sub_le hW hc
    hLa hLb ha_lip hb_lip T h2p hS₀_lp2 hS
  obtain ⟨c₂_S2, hc₂_S2_nn, hS_inc2⟩ := vectorStateSDE_rpow_sSup_sub_le hW hc hLa hLb ha_lip hb_lip
    T h2p hS₀_lp2 hS
  obtain ⟨hMJ_lp2, c₁_J2, hc₁_J2_nn, hMJ_b2⟩ := vectorFirstSensitivitySDE_memLp_and_rpow_sSup_le
    hW hc hLa hLb ha'_bdd hda_bdd hb'_bdd hdb_bdd T h2p hJ₀_lp2 hJ
  obtain ⟨c₂_Jp, hc₂_Jp_nn, hJ_incp⟩ := vectorFirstSensitivitySDE_rpow_sSup_sub_le hW hc hLa hLb
    ha'_bdd hda_bdd hb'_bdd hdb_bdd T hp hJ₀_lp hJ
  let N₁ := Fintype.card (Fin d × Fin r)
  let K_DS2 : ℝ := (2 : ℝ) ^ (2 * p - 1) * (max 1 (d : ℝ)) ^ (2 * p - 1) * (c₃_S2 + c₂_S2)
  have hK_DS2_nn : 0 ≤ K_DS2 := by
    dsimp [K_DS2]
    have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let K_SJ2 : ℝ := (max 1 (d : ℝ)) ^ (2 * p - 1) * c₁_J2
  have hK_SJ2_nn : 0 ≤ K_SJ2 := by
    dsimp [K_SJ2]
    have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let c_single : ℝ := (3 : ℝ) ^ (p - 1) *
    (K_DS2 ^ ((1 : ℝ) / 2) + K_DS2 ^ ((1 : ℝ) / 2) * K_SJ2 ^ ((1 : ℝ) / 2) +
      (max 1 (d : ℝ)) ^ (p - 1) * c₂_Jp)
  let c_G : ℝ := (N₁ : ℝ) * c_single
  have hc_G_nn : 0 ≤ c_G := by
    dsimp [c_G, c_single]
    have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let c₃ : ℝ := multiConstShortTimeConst N₁ m p L_a L_b 0 T
    (L_a ^ p * c_G) ((m : ℝ) * (L_b ^ p * c_G)) * (T : ℝ) ^ (p / 2)
  have hc₃_nn : 0 ≤ c₃ :=
    mul_nonneg (multiConstShortTimeConst_nonneg (N := N₁) (m := m) hp hLa hLb
      (zero_le : (0 : ℝ≥0) ≤ T) (by positivity) (by positivity)) (by positivity)
  refine ⟨c₃, hc₃_nn, fun h hh Shat Jhat hShat hJhat ↦ ?_⟩
  have hhr_nn : 0 ≤ (h : ℝ) := NNReal.coe_nonneg h
  have hShat_proc (i : Fin d) := (isEulerVectorStateSDE_iff hW a b θ h S₀ Shat).mp hShat i
  have hJhat_proc (x : Fin d × Fin r) :=
    (isEulerVectorFirstSensitivitySDE_iff hW a' da b' db θ h Shat J₀ Jhat).mp hJhat x.1 x.2
  have hEJ_proc (x : Fin d × Fin r) := (hJhat_proc x).sub hc (hJ_proc x)
  obtain ⟨hMS_err_lp2, hMS_err_b2⟩ := hS_conv2 h hh Shat hShat
  have hp_div2 : (2 * p) / 2 = p := by ring
  rw [hp_div2] at hMS_err_b2
  let D_S (s : ℝ≥0) (ω : Ω) : ℝ := ∑ u : Fin d,
    (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| + |S s ω u - S (floorStep h s) ω u|)
  let SJ_s (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ q : Fin d, |J s ω q j|
  let Lag_J (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ q : Fin d, |J s ω q j - J (floorStep h s) ω q j|
  let G (x : Fin d × Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    D_S s ω + D_S s ω * SJ_s x.2 s ω + Lag_J x.2 s ω
  have hDS_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ D_S s ω :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hSJs_nn (j : Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ SJ_s j s ω :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLagJ_nn (j : Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ Lag_J j s ω :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hG_nn (x : Fin d × Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ G x s ω := by
    dsimp only [G]; exact add_nonneg (add_nonneg (hDS_nn s ω)
      (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2 s ω))) (hLagJ_nn x.2 s ω)
  have hDS_meas : AEStronglyMeasurable (Function.uncurry D_S) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun u _ ↦
      (aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_floorStep T h (hShat_proc u).stronglyAdapted
          (hShat_proc u).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hS_proc u).stronglyAdapted
          (hS_proc u).ae_continuous)).add
      (aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_adapted T (hS_proc u).stronglyAdapted
          (hS_proc u).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hS_proc u).stronglyAdapted
          (hS_proc u).ae_continuous))
  have hSJs_meas (j : Fin r) :
      AEStronglyMeasurable (Function.uncurry (SJ_s j)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      aestronglyMeasurable_uncurry_abs
        (aestronglyMeasurable_uncurry_adapted T (hJ_proc (q, j)).stronglyAdapted
          (hJ_proc (q, j)).ae_continuous)
  have hLagJ_meas (j : Fin r) :
      AEStronglyMeasurable (Function.uncurry (Lag_J j)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_adapted T (hJ_proc (q, j)).stronglyAdapted
          (hJ_proc (q, j)).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hJ_proc (q, j)).stronglyAdapted
          (hJ_proc (q, j)).ae_continuous)
  have hG_meas (x : Fin d × Fin r) :
      AEStronglyMeasurable (Function.uncurry (G x)) ((timeMeasure T).prod P) :=
    (hDS_meas.add (hDS_meas.mul (hSJs_meas x.2))).add (hLagJ_meas x.2)
  have hDS_slice (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (D_S s) (ENNReal.ofReal (2 * p)) P ∧
        ∫ ω, |D_S s ω| ^ (2 * p) ∂P ≤ K_DS2 * (h : ℝ) ^ p := by
    have hfl_mem : floorStep h s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h s).trans hs.2⟩
    have hu1 (u : Fin d) := memLp_eval_le_sSup hfl_mem h2p0
      ((hShat_proc u).sub hc (hS_proc u)).stronglyAdapted
      ((hShat_proc u).sub hc (hS_proc u)).ae_continuous (hMS_err_lp2 u)
    obtain ⟨hinc_lp, hinc_b⟩ := hS_inc2 (floorStep h s) s (floorStep_le h s) hs.2
    rw [hp_div2] at hinc_b
    have hu2_lp (u : Fin d) := memLp_eval_sub_le_sSup (floorStep_le h s) h2p0
      (hS_proc u).stronglyAdapted (hS_proc u).ae_continuous (hinc_lp u)
    have hterm_lp (u : Fin d) : MemLp (fun ω ↦
        |Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
          |S s ω u - S (floorStep h s) ω u|) (ENNReal.ofReal (2 * p)) P :=
      (hu1 u).1.add (hu2_lp u).1
    have hterm_sum : ∑ u : Fin d, ∫ ω,
        (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
          |S s ω u - S (floorStep h s) ω u|) ^ (2 * p) ∂P ≤
        (2 : ℝ) ^ (2 * p - 1) * (c₃_S2 + c₂_S2) * (h : ℝ) ^ p := by
      have hu_le (u : Fin d) : ∫ ω,
          (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
            |S s ω u - S (floorStep h s) ω u|) ^ (2 * p) ∂P ≤
          (2 : ℝ) ^ (2 * p - 1) *
            (∫ ω, |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P +
              ∫ ω, |S s ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) := by
        have hi_lhs : Integrable (fun ω ↦
            (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
              |S s ω u - S (floorStep h s) ω u|) ^ (2 * p)) P := by
          refine (integrable_rpow_of_memLp_abs_vec h2p0 (hterm_lp u)).congr (.of_forall fun _ ↦ ?_)
          dsimp only; rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        have hi1 : Integrable (fun ω ↦
            |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p)) P := by
          simpa only [abs_abs, Pi.sub_apply] using
            integrable_rpow_of_memLp_abs_vec h2p0 (hu1 u).1
        have hi2 : Integrable (fun ω ↦
            |S s ω u - S (floorStep h s) ω u| ^ (2 * p)) P := by
          simpa only [abs_abs] using integrable_rpow_of_memLp_abs_vec h2p0 (hu2_lp u).1
        calc ∫ ω, (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
              |S s ω u - S (floorStep h s) ω u|) ^ (2 * p) ∂P
            ≤ ∫ ω, ((2 : ℝ) ^ (2 * p - 1) *
                |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) +
              (2 : ℝ) ^ (2 * p - 1) *
                |S s ω u - S (floorStep h s) ω u| ^ (2 * p)) ∂P :=
              integral_mono hi_lhs ((hi1.const_mul _).add (hi2.const_mul _)) fun _ ↦
                (rpow_add2_le (abs_nonneg _) (abs_nonneg _) h2p1).trans_eq (mul_add _ _ _)
          _ = _ := by
              rw [integral_add (hi1.const_mul _) (hi2.const_mul _),
                integral_const_mul, integral_const_mul, mul_add]
      have h1 : ∑ u : Fin d,
          ∫ ω, |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P ≤
          c₃_S2 * (h : ℝ) ^ p :=
        (Finset.sum_le_sum fun u _ ↦ (hu1 u).2).trans hMS_err_b2
      have h2 : ∑ u : Fin d, ∫ ω, |S s ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P ≤
          c₂_S2 * (h : ℝ) ^ p :=
        (Finset.sum_le_sum fun u _ ↦ (hu2_lp u).2).trans
          (hinc_b.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h s)))
              (sub_floorStep_le hh s) hp0.le) hc₂_S2_nn))
      calc ∑ u : Fin d, ∫ ω, (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
              |S s ω u - S (floorStep h s) ω u|) ^ (2 * p) ∂P
          ≤ ∑ u : Fin d, (2 : ℝ) ^ (2 * p - 1) *
              (∫ ω, |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P +
                ∫ ω, |S s ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) :=
            Finset.sum_le_sum fun u _ ↦ hu_le u
        _ = (2 : ℝ) ^ (2 * p - 1) *
              ((∑ u : Fin d,
                  ∫ ω, |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) +
                ∑ u : Fin d, ∫ ω, |S s ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ (2 * p - 1) * (c₃_S2 * (h : ℝ) ^ p + c₂_S2 * (h : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
        _ = (2 : ℝ) ^ (2 * p - 1) * (c₃_S2 + c₂_S2) * (h : ℝ) ^ p := by ring
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le h2p1
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hterm_lp hterm_sum
    rw [Fintype.card_fin] at hle
    have habs_eq : (∫ ω, |D_S s ω| ^ (2 * p) ∂P) = ∫ ω, D_S s ω ^ (2 * p) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hDS_nn s ω)])
    exact ⟨hlp, habs_eq.trans_le (hle.trans_eq (by dsimp [K_DS2]; ring))⟩
  have hSJs_slice (j : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (SJ_s j s) (ENNReal.ofReal (2 * p)) P ∧
        ∫ ω, |SJ_s j s ω| ^ (2 * p) ∂P ≤ K_SJ2 := by
    have hq (q : Fin d) := memLp_eval_le_sSup ⟨zero_le, hs.2⟩ h2p0
      (hJ_proc (q, j)).stronglyAdapted (hJ_proc (q, j)).ae_continuous (hMJ_lp2 q j)
    have hsum_q : ∑ q : Fin d, ∫ ω, |J s ω q j| ^ (2 * p) ∂P ≤ c₁_J2 :=
      (Finset.sum_le_sum fun q _ ↦ (hq q).2).trans
        ((sum_slice_prod_le_vec
          (f := fun y : Fin d × Fin r ↦
            ∫ ω, (sSup ((fun t ↦ |J t ω y.1 y.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P)
          (fun y ↦ integral_nonneg_of_ae ((hJ_proc y).ae_continuous.mono fun _ hcJ ↦
            Real.rpow_nonneg (sSup_abs_Icc_nonneg_vec zero_le hcJ) _)) j).trans hMJ_b2)
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le h2p1 (fun _ _ ↦ abs_nonneg _)
      (fun q ↦ (hq q).1) hsum_q
    rw [Fintype.card_fin] at hle
    have habs_eq : (∫ ω, |SJ_s j s ω| ^ (2 * p) ∂P) = ∫ ω, SJ_s j s ω ^ (2 * p) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hSJs_nn j s ω)])
    exact ⟨hlp, habs_eq.trans_le hle⟩
  have hLagJ_slice (j : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (Lag_J j s) (ENNReal.ofReal p) P ∧
        ∫ ω, Lag_J j s ω ^ p ∂P ≤
          ((max 1 (d : ℝ)) ^ (p - 1) * c₂_Jp) * (h : ℝ) ^ (p / 2) := by
    obtain ⟨hinc_lp, hinc_b⟩ := hJ_incp (floorStep h s) s (floorStep_le h s) hs.2
    have hq (q : Fin d) := memLp_eval_sub_le_sSup (floorStep_le h s) hp0
      (hJ_proc (q, j)).stronglyAdapted (hJ_proc (q, j)).ae_continuous (hinc_lp q j)
    have hsum_q : ∑ q : Fin d, ∫ ω, |J s ω q j - J (floorStep h s) ω q j| ^ p ∂P ≤
        c₂_Jp * (h : ℝ) ^ (p / 2) := by
      calc ∑ q : Fin d, ∫ ω, |J s ω q j - J (floorStep h s) ω q j| ^ p ∂P
          ≤ ∑ q : Fin d, ∫ ω, (sSup ((fun r ↦ |J r ω q j - J (floorStep h s) ω q j|) ''
              Set.Icc (floorStep h s) s)) ^ p ∂P := Finset.sum_le_sum fun q _ ↦ (hq q).2
        _ ≤ ∑ y : Fin d × Fin r,
              ∫ ω, (sSup ((fun r ↦ |J r ω y.1 y.2 - J (floorStep h s) ω y.1 y.2|) ''
                Set.Icc (floorStep h s) s)) ^ p ∂P :=
            sum_slice_prod_le_vec
              (f := fun y : Fin d × Fin r ↦
                ∫ ω, (sSup ((fun r ↦ |J r ω y.1 y.2 - J (floorStep h s) ω y.1 y.2|) ''
                  Set.Icc (floorStep h s) s)) ^ p ∂P)
              (fun y ↦ integral_nonneg_of_ae ((hJ_proc y).ae_continuous.mono fun _ hcJ ↦
                Real.rpow_nonneg
                  (sSup_abs_Icc_nonneg_vec (floorStep_le h s) (hcJ.sub continuous_const)) _)) j
        _ ≤ c₂_Jp * ((s : ℝ) - (floorStep h s : ℝ)) ^ (p / 2) := hinc_b
        _ ≤ c₂_Jp * (h : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h s)))
                (sub_floorStep_le hh s) hp2_nn) hc₂_Jp_nn
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le hp1 (fun _ _ ↦ abs_nonneg _)
      (fun q ↦ (hq q).1) hsum_q
    rw [Fintype.card_fin] at hle
    exact ⟨hlp, hle.trans_eq (by ring)⟩
  have hG_slice (x : Fin d × Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      Integrable (fun ω ↦ G x s ω ^ p) P ∧
        ∫ ω, G x s ω ^ p ∂P ≤ c_single * (h : ℝ) ^ (p / 2) := by
    obtain ⟨hDS_lp2, hDS_b2⟩ := hDS_slice s hs
    obtain ⟨hSJ_lp2, hSJ_b2⟩ := hSJs_slice x.2 s hs
    obtain ⟨hLag_lp, hLag_b⟩ := hLagJ_slice x.2 s hs
    obtain ⟨hDS1_lp, hDS1_b⟩ := memLp_mul_of_memLp_two_mul_vec hp0 hDS_lp2 (memLp_const (1 : ℝ))
    obtain ⟨hprod_lp, hprod_b⟩ := memLp_mul_of_memLp_two_mul_vec hp0 hDS_lp2 hSJ_lp2
    have hDS_lp : MemLp (D_S s) (ENNReal.ofReal p) P := hDS_lp2.mono_exponent hp_le_2p
    have hG_lp : MemLp (G x s) (ENNReal.ofReal p) P := (hDS_lp.add hprod_lp).add hLag_lp
    have hG_int : Integrable (fun ω ↦ G x s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hG_lp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hG_nn x s ω)]
    have i1 : Integrable (fun ω ↦ D_S s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hDS_lp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hDS_nn s ω)]
    have i2 : Integrable (fun ω ↦ (D_S s ω * SJ_s x.2 s ω) ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hprod_lp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2 s ω))]
    have i3 : Integrable (fun ω ↦ Lag_J x.2 s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hLag_lp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hLagJ_nn x.2 s ω)]
    have b1 : ∫ ω, D_S s ω ^ p ∂P ≤ K_DS2 ^ ((1 : ℝ) / 2) * (h : ℝ) ^ (p / 2) := by
      have heq : (∫ ω, D_S s ω ^ p ∂P) = ∫ ω, |D_S s ω * 1| ^ p ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by simp [abs_of_nonneg (hDS_nn s ω)])
      have h1_int : (∫ _ : Ω, |(1 : ℝ)| ^ (2 * p) ∂P) = 1 := by simp [probReal_univ]
      rw [heq]
      refine hDS1_b.trans ?_
      rw [h1_int, Real.one_rpow, mul_one, ← sqrt_mul_rpow_eq hK_DS2_nn hhr_nn]
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hDS_b2 (by norm_num)
    have b2 : ∫ ω, (D_S s ω * SJ_s x.2 s ω) ^ p ∂P ≤
        (K_DS2 ^ ((1 : ℝ) / 2) * K_SJ2 ^ ((1 : ℝ) / 2)) * (h : ℝ) ^ (p / 2) := by
      have heq : (∫ ω, (D_S s ω * SJ_s x.2 s ω) ^ p ∂P) =
          ∫ ω, |D_S s ω * SJ_s x.2 s ω| ^ p ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [abs_of_nonneg (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2 s ω))])
      rw [heq]
      refine hprod_b.trans ?_
      have m1 : (∫ ω, |D_S s ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) ≤
          (K_DS2 * (h : ℝ) ^ p) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hDS_b2 (by norm_num)
      have m2 : (∫ ω, |SJ_s x.2 s ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) ≤ K_SJ2 ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hSJ_b2 (by norm_num)
      exact (mul_le_mul m1 m2
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg (mul_nonneg hK_DS2_nn (Real.rpow_nonneg hhr_nn p)) _)).trans_eq
        (by rw [sqrt_mul_rpow_eq hK_DS2_nn hhr_nn]; ring)
    refine ⟨hG_int, ?_⟩
    calc ∫ ω, G x s ω ^ p ∂P
        ≤ ∫ ω, (3 : ℝ) ^ (p - 1) *
            (D_S s ω ^ p + (D_S s ω * SJ_s x.2 s ω) ^ p + Lag_J x.2 s ω ^ p) ∂P :=
          integral_mono hG_int (((i1.add i2).add i3).const_mul _) fun ω ↦
            rpow_add3_le (hDS_nn s ω) (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2 s ω))
              (hLagJ_nn x.2 s ω) hp1
      _ = (3 : ℝ) ^ (p - 1) *
            (∫ ω, D_S s ω ^ p ∂P + ∫ ω, (D_S s ω * SJ_s x.2 s ω) ^ p ∂P +
              ∫ ω, Lag_J x.2 s ω ^ p ∂P) := by
          rw [integral_const_mul, integral_add3_eq i1 i2 i3]
      _ ≤ c_single * (h : ℝ) ^ (p / 2) := by
          dsimp [c_single]
          have hc3 : 0 ≤ (3 : ℝ) ^ (p - 1) := by positivity
          have hadd := add_le_add (add_le_add b1 b2) hLag_b
          linarith [mul_le_mul_of_nonneg_left hadd hc3]
  have hG_slice_sum : ∀ s ∈ Set.Ioc 0 T,
      ∑ x : Fin d × Fin r, ∫ ω, G x s ω ^ p ∂P ≤ c_G * (h : ℝ) ^ (p / 2) := by
    intro s hs
    calc ∑ x : Fin d × Fin r, ∫ ω, G x s ω ^ p ∂P
        ≤ ∑ _ : Fin d × Fin r, (c_single * (h : ℝ) ^ (p / 2)) :=
          Finset.sum_le_sum fun x _ ↦ (hG_slice x s hs).2
      _ = c_G * (h : ℝ) ^ (p / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [c_G, N₁]; ring
  have hS_tri (s : ℝ≥0) (ω : Ω) :
      (∑ u : Fin d, |Shat (floorStep h s) ω u - S s ω u|) ≤ D_S s ω := by
    dsimp only [D_S]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [abs_sub_comm (S s ω u)]
    simpa using abs_add_le (Shat (floorStep h s) ω u - S (floorStep h s) ω u)
      (S (floorStep h s) ω u - S s ω u)
  have hμ_b (x : Fin d × Fin r) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |(da θ (Shat (floorStep h s) ω) x.1 x.2 +
          ∑ q : Fin d, a' θ (Shat (floorStep h s) ω) x.1 q * Jhat (floorStep h s) ω q x.2) -
        (da θ (S s ω) x.1 x.2 + ∑ q : Fin d, a' θ (S s ω) x.1 q * J s ω q x.2)| ≤
        L_a * G x s ω + L_a * ∑ y : Fin d × Fin r,
          sSup ((fun u ↦ |Jhat u ω y.1 y.2 - J u ω y.1 y.2|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hEJ_proc y).ae_continuous] with
      ω hcEJ s _
    have hsplit : (da θ (Shat (floorStep h s) ω) x.1 x.2 +
          ∑ q : Fin d, a' θ (Shat (floorStep h s) ω) x.1 q * Jhat (floorStep h s) ω q x.2) -
        (da θ (S s ω) x.1 x.2 + ∑ q : Fin d, a' θ (S s ω) x.1 q * J s ω q x.2) =
        (da θ (Shat (floorStep h s) ω) x.1 x.2 - da θ (S s ω) x.1 x.2) +
          ∑ q : Fin d,
            ((a' θ (Shat (floorStep h s) ω) x.1 q - a' θ (S s ω) x.1 q) * J s ω q x.2 +
              a' θ (Shat (floorStep h s) ω) x.1 q *
                (J (floorStep h s) ω q x.2 - J s ω q x.2) +
              a' θ (Shat (floorStep h s) ω) x.1 q *
                (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)) := by
      rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsplit]
    have t1 : |da θ (Shat (floorStep h s) ω) x.1 x.2 - da θ (S s ω) x.1 x.2| ≤
        L_a * D_S s ω :=
      (hda_lip _ _ x.1 x.2).trans (mul_le_mul_of_nonneg_left (hS_tri s ω) hLa)
    have t2 : |∑ q : Fin d,
          ((a' θ (Shat (floorStep h s) ω) x.1 q - a' θ (S s ω) x.1 q) * J s ω q x.2 +
            a' θ (Shat (floorStep h s) ω) x.1 q *
              (J (floorStep h s) ω q x.2 - J s ω q x.2) +
            a' θ (Shat (floorStep h s) ω) x.1 q *
              (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2))| ≤
        L_a * (D_S s ω * SJ_s x.2 s ω) + L_a * Lag_J x.2 s ω +
          L_a * ∑ y : Fin d × Fin r,
            sSup ((fun u ↦ |Jhat u ω y.1 y.2 - J u ω y.1 y.2|) '' Set.Icc 0 s) := by
      have hsum_q : (∑ q : Fin d,
            |(a' θ (Shat (floorStep h s) ω) x.1 q - a' θ (S s ω) x.1 q) * J s ω q x.2 +
              a' θ (Shat (floorStep h s) ω) x.1 q *
                (J (floorStep h s) ω q x.2 - J s ω q x.2) +
              a' θ (Shat (floorStep h s) ω) x.1 q *
                (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)|) ≤
          ∑ q : Fin d,
            (L_a * D_S s ω * |J s ω q x.2| +
              L_a * |J s ω q x.2 - J (floorStep h s) ω q x.2| +
              L_a * sSup ((fun u ↦ |Jhat u ω q x.2 - J u ω q x.2|) '' Set.Icc 0 s)) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have a1 := abs_add_le
          ((a' θ (Shat (floorStep h s) ω) x.1 q - a' θ (S s ω) x.1 q) * J s ω q x.2 +
            a' θ (Shat (floorStep h s) ω) x.1 q * (J (floorStep h s) ω q x.2 - J s ω q x.2))
          (a' θ (Shat (floorStep h s) ω) x.1 q *
            (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2))
        have a2 := abs_add_le
          ((a' θ (Shat (floorStep h s) ω) x.1 q - a' θ (S s ω) x.1 q) * J s ω q x.2)
          (a' θ (Shat (floorStep h s) ω) x.1 q * (J (floorStep h s) ω q x.2 - J s ω q x.2))
        have p1 : |(a' θ (Shat (floorStep h s) ω) x.1 q - a' θ (S s ω) x.1 q) * J s ω q x.2| ≤
            L_a * D_S s ω * |J s ω q x.2| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((ha'_lip _ _ x.1 q).trans (mul_le_mul_of_nonneg_left (hS_tri s ω) hLa))
            (abs_nonneg _)
        have p2 : |a' θ (Shat (floorStep h s) ω) x.1 q *
              (J (floorStep h s) ω q x.2 - J s ω q x.2)| ≤
            L_a * |J s ω q x.2 - J (floorStep h s) ω q x.2| := by
          rw [abs_mul, abs_sub_comm (J (floorStep h s) ω q x.2)]
          exact mul_le_mul_of_nonneg_right (ha'_bdd _ x.1 q) (abs_nonneg _)
        have p3 : |a' θ (Shat (floorStep h s) ω) x.1 q *
              (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)| ≤
            L_a * sSup ((fun u ↦ |Jhat u ω q x.2 - J u ω q x.2|) '' Set.Icc 0 s) := by
          rw [abs_mul]
          exact mul_le_mul (ha'_bdd _ x.1 q)
            (le_csSup (isCompact_Icc.image (hcEJ (q, x.2)).abs).bddAbove
              ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩) (abs_nonneg _) hLa
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_q
      have hslice := sum_slice_prod_le_vec
        (f := fun y : Fin d × Fin r ↦
          sSup ((fun u ↦ |Jhat u ω y.1 y.2 - J u ω y.1 y.2|) '' Set.Icc 0 s))
        (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le (hcEJ y)) x.2
      dsimp only [SJ_s, Lag_J]
      linarith [(Finset.abs_sum_le_sum_abs _ Finset.univ).trans hsum_q,
        mul_le_mul_of_nonneg_left hslice hLa,
        mul_assoc L_a (D_S s ω) (∑ q : Fin d, |J s ω q x.2|)]
    dsimp only [G]
    linarith [abs_add_le (da θ (Shat (floorStep h s) ω) x.1 x.2 - da θ (S s ω) x.1 x.2)
      (∑ q : Fin d,
        ((a' θ (Shat (floorStep h s) ω) x.1 q - a' θ (S s ω) x.1 q) * J s ω q x.2 +
          a' θ (Shat (floorStep h s) ω) x.1 q *
            (J (floorStep h s) ω q x.2 - J s ω q x.2) +
          a' θ (Shat (floorStep h s) ω) x.1 q *
            (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)))]
  have hσ_b (x : Fin d × Fin r) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |(db θ (Shat (floorStep h s) ω) x.1 l x.2 +
          ∑ q : Fin d, b' θ (Shat (floorStep h s) ω) x.1 l q * Jhat (floorStep h s) ω q x.2) -
        (db θ (S s ω) x.1 l x.2 + ∑ q : Fin d, b' θ (S s ω) x.1 l q * J s ω q x.2)| ≤
        L_b * G x s ω + L_b * ∑ y : Fin d × Fin r,
          sSup ((fun u ↦ |Jhat u ω y.1 y.2 - J u ω y.1 y.2|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hEJ_proc y).ae_continuous] with
      ω hcEJ s _
    have hsplit : (db θ (Shat (floorStep h s) ω) x.1 l x.2 +
          ∑ q : Fin d, b' θ (Shat (floorStep h s) ω) x.1 l q * Jhat (floorStep h s) ω q x.2) -
        (db θ (S s ω) x.1 l x.2 + ∑ q : Fin d, b' θ (S s ω) x.1 l q * J s ω q x.2) =
        (db θ (Shat (floorStep h s) ω) x.1 l x.2 - db θ (S s ω) x.1 l x.2) +
          ∑ q : Fin d,
            ((b' θ (Shat (floorStep h s) ω) x.1 l q - b' θ (S s ω) x.1 l q) * J s ω q x.2 +
              b' θ (Shat (floorStep h s) ω) x.1 l q *
                (J (floorStep h s) ω q x.2 - J s ω q x.2) +
              b' θ (Shat (floorStep h s) ω) x.1 l q *
                (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)) := by
      rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsplit]
    have t1 : |db θ (Shat (floorStep h s) ω) x.1 l x.2 - db θ (S s ω) x.1 l x.2| ≤
        L_b * D_S s ω :=
      (hdb_lip _ _ x.1 l x.2).trans (mul_le_mul_of_nonneg_left (hS_tri s ω) hLb)
    have t2 : |∑ q : Fin d,
          ((b' θ (Shat (floorStep h s) ω) x.1 l q - b' θ (S s ω) x.1 l q) * J s ω q x.2 +
            b' θ (Shat (floorStep h s) ω) x.1 l q *
              (J (floorStep h s) ω q x.2 - J s ω q x.2) +
            b' θ (Shat (floorStep h s) ω) x.1 l q *
              (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2))| ≤
        L_b * (D_S s ω * SJ_s x.2 s ω) + L_b * Lag_J x.2 s ω +
          L_b * ∑ y : Fin d × Fin r,
            sSup ((fun u ↦ |Jhat u ω y.1 y.2 - J u ω y.1 y.2|) '' Set.Icc 0 s) := by
      have hsum_q : (∑ q : Fin d,
            |(b' θ (Shat (floorStep h s) ω) x.1 l q - b' θ (S s ω) x.1 l q) * J s ω q x.2 +
              b' θ (Shat (floorStep h s) ω) x.1 l q *
                (J (floorStep h s) ω q x.2 - J s ω q x.2) +
              b' θ (Shat (floorStep h s) ω) x.1 l q *
                (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)|) ≤
          ∑ q : Fin d,
            (L_b * D_S s ω * |J s ω q x.2| +
              L_b * |J s ω q x.2 - J (floorStep h s) ω q x.2| +
              L_b * sSup ((fun u ↦ |Jhat u ω q x.2 - J u ω q x.2|) '' Set.Icc 0 s)) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have a1 := abs_add_le
          ((b' θ (Shat (floorStep h s) ω) x.1 l q - b' θ (S s ω) x.1 l q) * J s ω q x.2 +
            b' θ (Shat (floorStep h s) ω) x.1 l q * (J (floorStep h s) ω q x.2 - J s ω q x.2))
          (b' θ (Shat (floorStep h s) ω) x.1 l q *
            (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2))
        have a2 := abs_add_le
          ((b' θ (Shat (floorStep h s) ω) x.1 l q - b' θ (S s ω) x.1 l q) * J s ω q x.2)
          (b' θ (Shat (floorStep h s) ω) x.1 l q * (J (floorStep h s) ω q x.2 - J s ω q x.2))
        have p1 : |(b' θ (Shat (floorStep h s) ω) x.1 l q - b' θ (S s ω) x.1 l q) * J s ω q x.2| ≤
            L_b * D_S s ω * |J s ω q x.2| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((hb'_lip _ _ x.1 l q).trans (mul_le_mul_of_nonneg_left (hS_tri s ω) hLb))
            (abs_nonneg _)
        have p2 : |b' θ (Shat (floorStep h s) ω) x.1 l q *
              (J (floorStep h s) ω q x.2 - J s ω q x.2)| ≤
            L_b * |J s ω q x.2 - J (floorStep h s) ω q x.2| := by
          rw [abs_mul, abs_sub_comm (J (floorStep h s) ω q x.2)]
          exact mul_le_mul_of_nonneg_right (hb'_bdd _ x.1 l q) (abs_nonneg _)
        have p3 : |b' θ (Shat (floorStep h s) ω) x.1 l q *
              (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)| ≤
            L_b * sSup ((fun u ↦ |Jhat u ω q x.2 - J u ω q x.2|) '' Set.Icc 0 s) := by
          rw [abs_mul]
          exact mul_le_mul (hb'_bdd _ x.1 l q)
            (le_csSup (isCompact_Icc.image (hcEJ (q, x.2)).abs).bddAbove
              ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩) (abs_nonneg _) hLb
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_q
      have hslice := sum_slice_prod_le_vec
        (f := fun y : Fin d × Fin r ↦
          sSup ((fun u ↦ |Jhat u ω y.1 y.2 - J u ω y.1 y.2|) '' Set.Icc 0 s))
        (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le (hcEJ y)) x.2
      dsimp only [SJ_s, Lag_J]
      linarith [(Finset.abs_sum_le_sum_abs _ Finset.univ).trans hsum_q,
        mul_le_mul_of_nonneg_left hslice hLb,
        mul_assoc L_b (D_S s ω) (∑ q : Fin d, |J s ω q x.2|)]
    dsimp only [G]
    linarith [abs_add_le (db θ (Shat (floorStep h s) ω) x.1 l x.2 - db θ (S s ω) x.1 l x.2)
      (∑ q : Fin d,
        ((b' θ (Shat (floorStep h s) ω) x.1 l q - b' θ (S s ω) x.1 l q) * J s ω q x.2 +
          b' θ (Shat (floorStep h s) ω) x.1 l q *
            (J (floorStep h s) ω q x.2 - J s ω q x.2) +
          b' θ (Shat (floorStep h s) ω) x.1 l q *
            (Jhat (floorStep h s) ω q x.2 - J (floorStep h s) ω q x.2)))]
  obtain ⟨hmem, hbound⟩ := localized_multiItoSystem_shared_error_bound hW hc hEJ_proc
    (fun _ ↦ .of_forall fun _ ↦ sub_self _) T hp hLa hLb hG_nn hG_meas hc_G_nn
    (Real.rpow_nonneg hhr_nn _) (fun x s hs ↦ (hG_slice x s hs).1) hG_slice_sum hμ_b hσ_b
  exact ⟨fun i j ↦ hmem (i, j), hbound⟩

end VectorFirstSensitivityConvergence

end Papers.arxiv_2411_15930

end
end
