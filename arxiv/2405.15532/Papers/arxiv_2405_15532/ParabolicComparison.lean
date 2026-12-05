module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
public import Papers.arxiv_2405_15532.Trajectory

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Scalar Parabolic Comparison Principles, Time-Shift/Rescaling, and Barbălat Lemma

This module establishes the elementary one-sided Lipschitz Barbălat asymptotic lemma, time-shift
invariance and exponential integrating-factor rescaling of `IsLinearNeumannParabolicSolution`, and
constant ODE supersolution and subsolution comparison principles under homogeneous Neumann boundary
conditions for `arXiv:2405.15532v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».tendsto_zero_of_integrableOn_Ici_of_upper_lip`: non-negative
  integrable functions on `[t₀, ∞)` satisfying a one-sided upper Lipschitz increment bound tend
  to `0` as `t → ∞`.
- `Papers.«arxiv-2405.15532».isLinearNeumannParabolicSolution_shift`,
  `isLinearNeumannParabolicSolution_exp_mul`: time-shift invariance and exponential integrating
  factor transformation for `IsLinearNeumannParabolicSolution`.
- `Papers.«arxiv-2405.15532».ae_le_const_add_exp_of_linear_reaction`,
  `ae_ge_exp_mul_of_linear_lower`, `ae_ge_recruitment_floor_of_linear_lower`: constant ODE
  supersolution and subsolution comparison bounds under homogeneous Neumann boundary conditions.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 3 (`\label{S3}`), Section 6 (`\label{S6}`), Section 7.1, Section 7.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Elementary one-sided Lipschitz Barbălat lemma -/

/-- Non-negative integrable functions on `[t₀, ∞)` with a one-sided upper Lipschitz bound
`f t - f s ≤ K * (t - s)` converge to `0` as `t → ∞`. -/
theorem tendsto_zero_of_integrableOn_Ici_of_upper_lip
    {f : ℝ → ℝ} {t₀ K : ℝ} (hK : 0 ≤ K)
    (hf_nn : ∀ t ≥ t₀, 0 ≤ f t)
    (hf_int : IntegrableOn f (Ici t₀) volume)
    (hf_lip : ∀ s t, t₀ ≤ s → s ≤ t → f t - f s ≤ K * (t - s)) :
    Tendsto f atTop (𝓝 0) := by
  have htail : Tendsto (fun T : ℝ ↦ ∫ x, (Ici T).indicator f x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖(Ici t₀).indicator f x‖) ?_ ?_ ((integrable_indicator_iff measurableSet_Ici).mpr
        hf_int).norm ?_
    · filter_upwards [eventually_ge_atTop t₀] with T hT
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
        (hf_int.aestronglyMeasurable.mono_set (Ici_subset_Ici.mpr hT))
    · filter_upwards [eventually_ge_atTop t₀] with T hT
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ Ici T
      · have hx0 : x ∈ Ici t₀ := Ici_subset_Ici.mpr hT hx
        simp [hx, hx0]
      · simp [hx]
    · refine Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop x] with T hT
      have hx : x ∉ Ici T := not_le.mpr hT
      simp [hx]
  rw [integral_zero] at htail
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let δ : ℝ := ε / (2 * (K + 1))
  have hK1 : 0 < K + 1 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hKδ : K * δ ≤ ε / 2 := by
    dsimp only [δ]
    have hle : K * ε ≤ (K + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    calc K * (ε / (2 * (K + 1))) = (K * ε) / (2 * (K + 1)) := by ring
      _ ≤ ((K + 1) * ε) / (2 * (K + 1)) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = ε / 2 := by field_simp
  have hεδ_pos : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨T₁, hT₁⟩ := htail ((ε / 2) * δ) hεδ_pos
  let N : ℝ := max (t₀ + δ) (T₁ + δ)
  obtain ⟨t, htN, htε⟩ := hfreq N
  have ht0_δ : t₀ ≤ t - δ := by
    have : t₀ + δ ≤ t := (le_max_left _ _).trans htN
    linarith
  have hT₁_δ : T₁ ≤ t - δ := by
    have : T₁ + δ ≤ t := (le_max_right _ _).trans htN
    linarith
  have ht0 : t₀ ≤ t := by linarith
  have hft_ge : ε ≤ f t := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn t ht0)] at htε
    exact htε
  have hlow_on : ∀ s ∈ Icc (t - δ) t, ε / 2 ≤ f s := fun s hs ↦ by
    have hlip := hf_lip s t (ht0_δ.trans hs.1) hs.2
    have hts : t - s ≤ δ := by linarith [hs.1]
    have hmul : K * (t - s) ≤ K * δ := mul_le_mul_of_nonneg_left hts hK
    linarith
  have hint_tail : IntegrableOn f (Ici (t - δ)) volume :=
    hf_int.mono_set (Ici_subset_Ici.mpr ht0_δ)
  have hint_Icc : IntegrableOn f (Icc (t - δ) t) volume :=
    hint_tail.mono_set Icc_subset_Ici_self
  have hmeas_Icc : volume.real (Icc (t - δ) t) = δ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hle_Icc : (ε / 2) * δ ≤ ∫ s in Icc (t - δ) t, f s := by
    have hc : ∫ _ in Icc (t - δ) t, (ε / 2) = (ε / 2) * δ := by
      rw [setIntegral_const, smul_eq_mul, hmeas_Icc, mul_comm]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      hint_Icc measurableSet_Icc hlow_on
  have hle_tail : ∫ s in Icc (t - δ) t, f s ≤ ∫ s in Ici (t - δ), f s :=
    setIntegral_mono_set hint_tail
      ((ae_restrict_iff' measurableSet_Ici).mpr
        (Filter.Eventually.of_forall fun s hs ↦ hf_nn s (ht0_δ.trans hs)))
      (Filter.Eventually.of_forall fun _ hx ↦ Icc_subset_Ici_self hx)
  have hlt_tail : ∫ s in Ici (t - δ), f s < (ε / 2) * δ := by
    have h1 := hT₁ (t - δ) hT₁_δ
    rw [← integral_indicator measurableSet_Ici]
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  linarith

/-! ### Time-shift and exponential rescaling of `IsLinearNeumannParabolicSolution` -/

private lemma isFiniteMeasure_restrict_Ioo_aux (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Time-shift invariance of `IsLinearNeumannParabolicSolution`: restricting a solution on
`[0, t₁ + T]` to `[t₁, t₁ + T]` gives a solution on `[0, T]` starting from `u t₁`. -/
theorem isLinearNeumannParabolicSolution_shift
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {t₁ T κ : ℝ} (ht₁ : 0 ≤ t₁) (hT : 0 ≤ T)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 (t₁ + T) κ u₀ h u u') :
    IsLinearNeumannParabolicSolution 𝒰 T κ (u t₁) (fun s ↦ h (t₁ + s))
      (fun s ↦ u (t₁ + s)) (fun s ↦ u' (t₁ + s)) := by
  have := isFiniteMeasure_restrict_Ioo_aux 0 (t₁ + T)
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, _, hu'_mem, hu_ftc, hpde⟩
  have hmp_base : MeasurePreserving (fun s : ℝ ↦ t₁ + s) volume volume :=
    measurePreserving_add_left volume t₁
  have hpre : (fun s : ℝ ↦ t₁ + s) ⁻¹' Ioo t₁ (t₁ + T) = Ioo 0 T := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro hs <;>
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmp_rest : MeasurePreserving (fun s : ℝ ↦ t₁ + s)
      (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo t₁ (t₁ + T))) := by
    rw [← hpre]
    exact hmp_base.restrict_preimage measurableSet_Ioo
  have hsub_Ioo : Ioo t₁ (t₁ + T) ⊆ Ioo 0 (t₁ + T) := Ioo_subset_Ioo_left ht₁
  have hu'_sub : MemLp u' 2 (volume.restrict (Ioo t₁ (t₁ + T))) :=
    hu'_mem.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)
  refine isLinearNeumannParabolicSolution_iff.mpr ⟨?_, by simp, ?_, ?_, ?_⟩
  · exact hu_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact hu'_sub.comp_measurePreserving hmp_rest
  · intro s hs
    have ht1_mem : t₁ ∈ Icc 0 (t₁ + T) := ⟨ht₁, by linarith⟩
    have hts_mem : t₁ + s ∈ Icc 0 (t₁ + T) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu'_int : IntegrableOn u' (Ioo 0 (t₁ + T)) volume := hu'_mem.integrable one_le_two
    have hint1 : IntervalIntegrable u' volume 0 t₁ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht1_mem.1).mpr
        (hu'_int.mono_set (Ioo_subset_Ioo_right ht1_mem.2))
    have hint2 : IntervalIntegrable u' volume 0 (t₁ + s) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hts_mem.1).mpr
        (hu'_int.mono_set (Ioo_subset_Ioo_right hts_mem.2))
    rw [hu_ftc (t₁ + s) hts_mem, hu_ftc t₁ ht1_mem, add_assoc]
    congr 1
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      ← intervalIntegral.integral_interval_sub_left hint2 hint1]
    abel
  · have hpde_sub : ∀ᵐ τ ∂volume.restrict (Ioo t₁ (t₁ + T)), ∀ v : W1p volume 𝒰 2,
        κ * ⟪u' τ, W1p.value v⟫_ℝ + ⟪W1p.gradient (u τ), W1p.gradient v⟫_ℝ =
          ⟪h τ, W1p.value v⟫_ℝ :=
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hpde
    exact hmp_rest.quasiMeasurePreserving.ae hpde_sub

/-- Exponential rescaling `t ↦ exp(α * t) • u t` of a strong-in-time linear Neumann parabolic
solution on `[0, T]`. -/
theorem isLinearNeumannParabolicSolution_exp_mul
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {T κ : ℝ} (hT : 0 ≤ T) (α : ℝ)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T κ u₀ h u u') :
    IsLinearNeumannParabolicSolution 𝒰 T κ u₀
      (fun t ↦ Real.exp (α * t) • (h t + (κ * α) • W1p.value (u t)))
      (fun t ↦ Real.exp (α * t) • u t)
      (fun t ↦ Real.exp (α * t) • (u' t + α • W1p.value (u t))) := by
  have := isFiniteMeasure_restrict_Ioo_aux 0 T
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩
  let φ : ℝ → ℝ := fun t ↦ Real.exp (α * t)
  have hφ_deriv : ∀ t, HasDerivAt φ (α * φ t) t := fun t ↦ by
    simpa [φ, mul_comm] using ((hasDerivAt_id t).const_mul α).exp
  have hφ_cd : ContDiff ℝ 1 φ :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hφ_deriv t).differentiableAt, by
      have heq : deriv φ = fun t ↦ α * φ t := funext fun t ↦ (hφ_deriv t).deriv
      rw [heq]
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))⟩
  have hφ_cont : Continuous φ := hφ_cd.continuous
  have hval_cont : ContinuousOn (fun s ↦ W1p.value (u s)) (Icc 0 T) :=
    ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn hu_cont).congr
      fun s _ ↦ (W1p.valueL_apply (u s)).symm
  have hval_mem : MemLp (fun s ↦ W1p.value (u s)) 2 (volume.restrict (Ioo 0 T)) :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hφ_bdd : MemLp φ ∞ (volume.restrict (Ioo 0 T)) :=
    (hφ_cont.continuousOn (s := uIcc 0 T)).memLp_restrict_of_subset_isCompact isCompact_uIcc
      measurableSet_Ioo (uIcc_of_le hT ▸ Ioo_subset_Icc_self) ∞
  have hsum_mem : MemLp (fun t ↦ u' t + α • W1p.value (u t)) 2 (volume.restrict (Ioo 0 T)) :=
    hu'_mem.add (hval_mem.const_smul α)
  have hv'_mem : MemLp (fun t ↦ φ t • (u' t + α • W1p.value (u t))) 2
      (volume.restrict (Ioo 0 T)) :=
    hφ_bdd.smul hsum_mem
  refine isLinearNeumannParabolicSolution_iff.mpr ⟨?_, ?_, hv'_mem, ?_, ?_⟩
  · exact hφ_cont.continuousOn.smul hu_cont
  · simp [hu0]
  · intro t ht
    have hv_val : ∀ w : W1p volume 𝒰 2, ∀ c : ℝ, W1p.value (c • w) = c • W1p.value w :=
      fun w c ↦ by rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    rw [hv_val]
    have hu'_int : IntervalIntegrable u' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.mono_set (hu'_mem.integrable one_le_two) (Ioo_subset_Ioo_right ht.2))
    have hφu'_int : IntervalIntegrable (fun s ↦ φ s • u' s) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr ?_
      have h1 : IntegrableOn (fun s ↦ φ s • u' s) (Ioo 0 T) volume :=
        (hφ_bdd.smul hu'_mem).integrable one_le_two
      exact h1.mono_set (Ioo_subset_Ioo_right ht.2)
    have hφval_int : IntervalIntegrable (fun s ↦ φ s • (α • W1p.value (u s))) volume 0 t :=
      ((hφ_cont.continuousOn.smul (hval_cont.const_smul α)).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le ht.1 hφ_cd
      hu'_int
    have hderiv_eq : ∀ s, deriv φ s = α * φ s := fun s ↦ (hφ_deriv s).deriv
    have hφ_ftc : ∫ s in (0 : ℝ)..t, deriv φ s = φ t - φ 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ (hφ_deriv s).differentiableAt)
        ((hφ_cd.continuous_deriv le_rfl).intervalIntegrable 0 t)
    have hconst_int : ∫ s in (0 : ℝ)..t, deriv φ s • W1p.value u₀ =
        (φ t - 1) • W1p.value u₀ := by
      rw [intervalIntegral.integral_smul_const, hφ_ftc]
      simp [φ]
    have hint_split : ∫ s in (0 : ℝ)..t, φ s • (u' s + α • W1p.value (u s)) =
        (∫ s in (0 : ℝ)..t, φ s • u' s) +
          ∫ s in (0 : ℝ)..t, φ s • (α • W1p.value (u s)) := by
      simpa only [smul_add] using intervalIntegral.integral_add hφu'_int hφval_int
    have hprim_int : ∫ s in (0 : ℝ)..t, φ s • (α • W1p.value (u s)) =
        (∫ s in (0 : ℝ)..t, deriv φ s • W1p.value u₀) +
          ∫ s in (0 : ℝ)..t, deriv φ s • ∫ r in (0 : ℝ)..s, u' r := by
      have hcongr : ∫ s in (0 : ℝ)..t, φ s • (α • W1p.value (u s)) =
          ∫ s in (0 : ℝ)..t, (deriv φ s • W1p.value u₀ +
            deriv φ s • ∫ r in (0 : ℝ)..s, u' r) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [hu_ftc s hs_Icc, hderiv_eq s, ← smul_add, smul_smul, mul_comm]
      rw [hcongr]
      refine intervalIntegral.integral_add
        (((hφ_cd.continuous_deriv le_rfl).smul continuous_const).intervalIntegrable 0 t) ?_
      have hP : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, u' r) (Icc 0 t) :=
        TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hu'_int) ⟨le_rfl, ht.1⟩
      exact ((hφ_cd.continuous_deriv le_rfl).continuousOn.smul hP).intervalIntegrable_of_Icc ht.1
    rw [hint_split, hprim_int, hconst_int, hibp, hu_ftc t ht, smul_add, sub_smul, one_smul]
    abel
  · filter_upwards [hpde] with t ht v
    have hg_val : ∀ w : W1p volume 𝒰 2, ∀ c : ℝ, W1p.gradient (c • w) = c • W1p.gradient w :=
      fun w c ↦ by rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    simp only [hg_val, inner_add_left, real_inner_smul_left]
    have htv := congr_arg (Real.exp (α * t) * ·) (ht v)
    linarith

/-! ### Scalar ODE comparison bounds under homogeneous Neumann boundary conditions -/

private lemma isLinearNeumannParabolicSolution_sub_const
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {T κ : ℝ} (c : ℝ) {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰}
    {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T κ u₀ h u u') :
    IsLinearNeumannParabolicSolution 𝒰 T κ (u₀ - W1p.const c) h
      (fun t ↦ u t - W1p.const c) u' := by
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩
  refine isLinearNeumannParabolicSolution_iff.mpr
    ⟨hu_cont.sub continuousOn_const, by rw [hu0], hu'_mem, fun t ht ↦ ?_, ?_⟩
  · have hv_sub : ∀ w : W1p volume 𝒰 2,
        W1p.value (w - W1p.const c) = W1p.value w - W1p.value (W1p.const c) := fun w ↦ by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    rw [hv_sub, hv_sub, hu_ftc t ht]
    abel
  · filter_upwards [hpde] with t ht v
    have hg_sub : W1p.gradient (u t - W1p.const c) = W1p.gradient (u t) := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
        W1p.gradient_const, sub_zero]
    rw [hg_sub]
    exact ht v

/-- Constant ODE supersolution comparison bound: if `∂_t u - d Δ u = h` with Neumann boundary
conditions and `h(t) ≤ Λ - α u(t)` almost everywhere, then
`u(t) ≤ Λ / α + M₀ exp(-α t)` almost everywhere on `𝒰`. -/
theorem ae_le_const_add_exp_of_linear_reaction
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {T d α Λ M₀ : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hα : 0 < α)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T d⁻¹ u₀ (fun t ↦ d⁻¹ • h t) u u')
    (hu₀ : (W1p.value u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ Λ / α + M₀)
    (hh : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (h t : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ Λ - α * W1p.value (u t) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (W1p.value (u t) : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ Λ / α + M₀ * Real.exp (-α * t) := by
  have := isFiniteMeasure_restrict_of_isBounded hBdd
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let c : ℝ := Λ / α
  have hw_sol := isLinearNeumannParabolicSolution_sub_const c hsol
  have hv_sol := isLinearNeumannParabolicSolution_exp_mul hT α hw_sol
  have hval_sub : ∀ w : W1p volume 𝒰 2,
      (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
        fun x ↦ W1p.value w x - c := fun w ↦ by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]
    filter_upwards [Lp.coeFn_sub (W1p.value w) (Lp.const 2 μ c), Lp.coeFn_const 2 μ c]
      with x hs hc
    rw [hs, Pi.sub_apply, hc, Function.const_apply]
  have hv0_le : (W1p.value (u₀ - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ]
      fun _ ↦ M₀ := by
    filter_upwards [hval_sub u₀, hu₀] with x hx hle
    rw [hx]; dsimp only [c] at hx ⊢; linarith
  have hforce_le : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂μ,
      M₀ < W1p.value (Real.exp (α * s) • (u s - W1p.const c)) x →
        (Real.exp (α * s) • (d⁻¹ • h s + (d⁻¹ * α) • W1p.value (u s - W1p.const c)) :
          SpatialL2 𝒰) x ≤ 0 := by
    filter_upwards [hh] with s hs
    let A : SpatialL2 𝒰 := d⁻¹ • h s
    let B : SpatialL2 𝒰 := (d⁻¹ * α) • W1p.value (u s - W1p.const c)
    filter_upwards [hs, hval_sub (u s),
      Lp.coeFn_smul (Real.exp (α * s)) (A + B), Lp.coeFn_add A B,
      Lp.coeFn_smul d⁻¹ (h s),
      Lp.coeFn_smul (d⁻¹ * α) (W1p.value (u s - W1p.const c))]
      with x hsx hwx hsm1 hadd hsmA hsmB _
    rw [hsm1, Pi.smul_apply, hadd, Pi.add_apply, hsmA, Pi.smul_apply, hsmB, Pi.smul_apply,
      hwx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hc_mul : α * c = Λ := mul_div_cancel₀ Λ hα.ne'
    have hlin : d⁻¹ * h s x + d⁻¹ * α * (W1p.value (u s) x - c) =
        d⁻¹ * (h s x - (Λ - α * W1p.value (u s) x)) := by
      rw [← hc_mul]; ring
    rw [hlin]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hd).le (sub_nonpos.mpr hsx))
  have hcmp := (ae_le_const_of_isLinearNeumannParabolicSolution hT (inv_pos.mpr hd) M₀
    hv_sol hv0_le hforce_le ht).2
  have hv_val : W1p.value (Real.exp (α * t) • (u t - W1p.const c)) =
      Real.exp (α * t) • W1p.value (u t - W1p.const c) := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  rw [hv_val] at hcmp
  filter_upwards [hcmp, Lp.coeFn_smul (Real.exp (α * t)) (W1p.value (u t - W1p.const c)),
    hval_sub (u t)] with x hle hsm hwx
  rw [hsm, Pi.smul_apply, smul_eq_mul, hwx] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-α * t)).le
  have hexp_cancel : Real.exp (-α * t) * (Real.exp (α * t) * (W1p.value (u t) x - c)) =
      W1p.value (u t) x - c := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -α * t + α * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  dsimp only [c] at hmul
  linarith

/-- Exponential subsolution lower bound: if `∂_t u - d Δ u = h` with Neumann boundary conditions,
`c₀ ≤ u₀` almost everywhere, and `-α u(t) ≤ h(t)` almost everywhere, then
`c₀ exp(-α t) ≤ u(t)` almost everywhere on `𝒰`. -/
theorem ae_ge_exp_mul_of_linear_lower
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {T d α c₀ : ℝ} (hT : 0 ≤ T) (hd : 0 < d)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T d⁻¹ u₀ (fun t ↦ d⁻¹ • h t) u u')
    (hu₀ : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value u₀)
    (hh : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -α * W1p.value (u t) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] h t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀ * Real.exp (-α * t))
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value (u t) := by
  have := isFiniteMeasure_restrict_of_isBounded hBdd
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hv_sol := isLinearNeumannParabolicSolution_exp_mul hT α hsol
  have hforce_ge : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂μ,
      W1p.value (Real.exp (α * s) • u s) x < c₀ →
        0 ≤ (Real.exp (α * s) • (d⁻¹ • h s + (d⁻¹ * α) • W1p.value (u s)) :
          SpatialL2 𝒰) x := by
    filter_upwards [hh] with s hs
    let A : SpatialL2 𝒰 := d⁻¹ • h s
    let B : SpatialL2 𝒰 := (d⁻¹ * α) • W1p.value (u s)
    filter_upwards [hs, Lp.coeFn_smul (Real.exp (α * s)) (A + B), Lp.coeFn_add A B,
      Lp.coeFn_smul d⁻¹ (h s), Lp.coeFn_smul (d⁻¹ * α) (W1p.value (u s))]
      with x hsx hsm1 hadd hsmA hsmB _
    rw [hsm1, Pi.smul_apply, hadd, Pi.add_apply, hsmA, Pi.smul_apply, hsmB, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hsum_nn : 0 ≤ h s x + α * W1p.value (u s) x := by linarith
    have hlin : d⁻¹ * h s x + d⁻¹ * α * W1p.value (u s) x =
        d⁻¹ * (h s x + α * W1p.value (u s) x) := by ring
    rw [hlin]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_pos.mpr hd).le hsum_nn)
  have hcmp := (ae_ge_const_of_isLinearNeumannParabolicSolution hT (inv_pos.mpr hd) c₀
    hv_sol hu₀ hforce_ge ht).2
  have hv_val : W1p.value (Real.exp (α * t) • u t) = Real.exp (α * t) • W1p.value (u t) := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  rw [hv_val] at hcmp
  filter_upwards [hcmp, Lp.coeFn_smul (Real.exp (α * t)) (W1p.value (u t))] with x hge hsm
  rw [hsm, Pi.smul_apply, smul_eq_mul] at hge
  have hmul := mul_le_mul_of_nonneg_right hge (Real.exp_pos (-α * t)).le
  have hexp_cancel : Real.exp (α * t) * W1p.value (u t) x * Real.exp (-α * t) =
      W1p.value (u t) x := by
    rw [mul_right_comm, ← Real.exp_add]
    have : α * t + -α * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rwa [hexp_cancel] at hmul

/-- Recruitment floor subsolution bound: if `∂_t u - d Δ u = h` with Neumann boundary conditions,
`0 ≤ u₀` almost everywhere, and `Λ - α u(t) ≤ h(t)` almost everywhere (`α > 0`), then
`(Λ / α) (1 - exp(-α t)) ≤ u(t)` almost everywhere on `𝒰`. -/
theorem ae_ge_recruitment_floor_of_linear_lower
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {T d α Λ : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hα : 0 < α)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T d⁻¹ u₀ (fun t ↦ d⁻¹ • h t) u u')
    (hu₀ : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value u₀)
    (hh : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Λ - α * W1p.value (u t) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] h t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (Λ / α) * (1 - Real.exp (-α * t)))
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value (u t) := by
  have := isFiniteMeasure_restrict_of_isBounded hBdd
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let c : ℝ := Λ / α
  have hw_sol := isLinearNeumannParabolicSolution_sub_const c hsol
  have hval_sub : ∀ w : W1p volume 𝒰 2,
      (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
        fun x ↦ W1p.value w x - c := fun w ↦ by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]
    filter_upwards [Lp.coeFn_sub (W1p.value w) (Lp.const 2 μ c), Lp.coeFn_const 2 μ c]
      with x hs hc
    rw [hs, Pi.sub_apply, hc, Function.const_apply]
  have hw0 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ -c) ≤ᵐ[μ] W1p.value (u₀ - W1p.const c) := by
    filter_upwards [hu₀, hval_sub u₀] with x hx0 hwx
    rw [hwx]; linarith [hx0]
  have hwh : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -α * W1p.value (u s - W1p.const c) x) ≤ᵐ[μ] h s := by
    filter_upwards [hh] with s hs
    filter_upwards [hs, hval_sub (u s)] with x hsx hwx
    rw [hwx]
    have hc_mul : α * c = Λ := mul_div_cancel₀ Λ hα.ne'
    linarith [hsx]
  have hcmp := ae_ge_exp_mul_of_linear_lower hBdd hT hd hw_sol hw0 hwh ht
  filter_upwards [hcmp, hval_sub (u t)] with x hge hwx
  rw [hwx] at hge
  dsimp only [c] at hge ⊢
  linarith

end Papers.arxiv_2405_15532
