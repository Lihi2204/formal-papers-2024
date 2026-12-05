module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18362.KingmanNecessityAnalytic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.LaplaceFunctional
import TauCeti.Probability.Renewal.Restart.Basic
import TauCeti.Probability.Renewal.UnusedTail

/-!
# Pathwise Binary Support & Initial State of DSPP-Renewal Intensity (Property 3.1)

This module proves Property 3.1 and initial-state concentration for any
nonnegative bounded almost surely right-continuous intensity process `Λ` whose directed Cox
process `(N, Λ)` has the same point-process law as a renewal arrival measure
`renewalArrivalMeasure W` (`W_m ~ i.i.d. F`):

1. **Automatic non-atomicity at zero (`renewal_atom_zero_eq_zero_of_cox_eq`)**: because the
   Lebesgue-density directing measure puts zero mass on `{0}`, the renewal inter-arrival law `F`
   automatically satisfies `F {0} = 0`.
2. **Shifted resolvent Laplace identity (`shifted_laplace_resolvent_eq`)**: combining
   `renewalCountNat_renewalRestart`, `indepFun_renewalUnusedTail_renewalCountNat_renewalExcess`,
   and analytic continuation of the moment-generating function on `(0, ∞)` yields the exact
   exponentially killed increment identity at every observation time `t₀ ≥ 0`.
3. **High-frequency resolvent scaling & binary support
   (`ae_binary_and_initial_of_cox_eq_renewal`)**: scaling `z = c * θ` as `θ → +∞` identifies the
   Stieltjes transform `E[Λ(t₀) / (1 + c * Λ(t₀))] = p(t₀) * lam / (1 + c * lam)` for all `c > 0`,
   forcing `Λ(t₀) ∈ {0, lam}` almost surely, `Λ(0) = lam` almost surely, and—by right-continuity
   along nonnegative rationals—`∀ t : ℝ≥0, Λ(t) ∈ {0, lam}` almost surely.

## Main declarations

* `Papers.arxiv_2409_18362.renewal_atom_zero_eq_zero_of_cox_eq`
* `Papers.arxiv_2409_18362.ae_binary_and_initial_of_cox_eq_renewal`

## Source correspondence

* Section 3 (`Property \ref{binary}`, necessity direction of `Theorem \ref{mainthm}`) of
  `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

section BinaryIntensityNecessity

private lemma expNeg_ofReal_nn {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-r)) := by
  have h1 : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := rfl
  rw [h1, ENNReal.expNeg_coe, Real.coe_toNNReal r hr]
  rfl

/-- Any renewal process `renewalArrivalMeasure W` (`W_m ~ i.i.d. F`) equal in distribution to a
directed Cox process whose directing measure is absolutely continuous with respect to `nnvolume`
automatically has `F {0} = 0`. -/
theorem renewal_atom_zero_eq_zero_of_cox_eq
    {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁}
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {F : Measure ℝ≥0}
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁)
    (hmap : P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W)) :
    F {0} = 0 := by
  let _ := hCox.isProbabilityMeasure
  let _ := hW_indep.isProbabilityMeasure
  let f₀ : ℝ≥0 → ℝ≥0∞ := ({0} : Set ℝ≥0).indicator fun _ ↦ ∞
  have hf₀_meas : Measurable f₀ := measurable_const.indicator (measurableSet_singleton 0)
  have hlap := (Measure.map_eq_iff_laplaceFunctional_eq
    hCox.measurable_left.aemeasurable
    (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas).aemeasurable).mp
    hmap f₀ hf₀_meas
  have hcox_one : P.laplaceFunctional N f₀ = 1 := by
    rw [hCox.laplaceFunctional_eq hf₀_meas]
    have hpt : (fun x : ℝ≥0 ↦ 1 - (ENNReal.expNeg (f₀ x) : ℝ≥0∞)) =
        ({0} : Set ℝ≥0).indicator fun _ ↦ 1 := by
      ext x
      by_cases hx : x = 0 <;> simp [f₀, hx]
    have hdir0 : ∀ ω : Ω,
        (TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)) {0} = 0 := by
      intro ω
      rw [withDensity_apply _ (measurableSet_singleton 0)]
      have hnn0 : TauCeti.nnvolume {0} = 0 := by
        have hsub : ({0} : Set ℝ≥0) ⊆ Set.Iic 0 := fun u hu ↦ by simp [Set.mem_singleton_iff.mp hu]
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
      rw [Measure.restrict_eq_zero.mpr hnn0, lintegral_zero_measure]
    have hcongr : ∀ ω : Ω,
        (ENNReal.expNeg (∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (f₀ x) : ℝ≥0∞)
          ∂(TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω))) : ℝ≥0∞) =
        1 := fun ω ↦ by
      simp_rw [hpt]
      rw [lintegral_indicator_const (measurableSet_singleton 0), one_mul, hdir0]
      simp
    simp_rw [hcongr]
    rw [lintegral_const, measure_univ, one_mul]
  have hren_void : P₁ {ω | TauCeti.Probability.renewalArrivalMeasure W ω {0} = 0} = 1 := by
    rw [← Measure.laplaceFunctional_indicator_top
      (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas) (measurableSet_singleton 0),
      ← hlap, hcox_one]
  have hm_ev : MeasurableSet {ω | TauCeti.Probability.renewalArrivalMeasure W ω {0} = 0} :=
    measurableSet_eq_fun
      ((Measure.measurable_coe (measurableSet_singleton 0)).comp
        (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas))
      measurable_const
  have hcompl0 : P₁ ({ω | TauCeti.Probability.renewalArrivalMeasure W ω {0} = 0}ᶜ) = 0 := by
    rw [measure_compl hm_ev (measure_ne_top P₁ _), measure_univ, hren_void, tsub_self]
  have hsub : W 0 ⁻¹' ({0} : Set ℝ≥0) ⊆
      {ω | TauCeti.Probability.renewalArrivalMeasure W ω {0} = 0}ᶜ := by
    intro ω hω hzero
    have hw0 : W 0 ω = 0 := Set.mem_singleton_iff.mp hω
    have harr1 : TauCeti.Probability.arrival W 1 ω = 0 := by
      simp [TauCeti.Probability.arrival_succ, hw0]
    have hge1 : (1 : ℝ≥0∞) ≤ TauCeti.Probability.renewalArrivalMeasure W ω {0} := by
      rw [TauCeti.Probability.renewalArrivalMeasure_def]
      calc (1 : ℝ≥0∞)
          = (Measure.dirac (TauCeti.Probability.arrival W 1 ω)) {0} := by simp [harr1]
        _ ≤ (Measure.sum fun n ↦ Measure.dirac (TauCeti.Probability.arrival W (n + 1) ω)) {0} := by
            rw [Measure.sum_apply _ (measurableSet_singleton 0)]
            exact le_tsum (fun n ↦ (Measure.dirac (TauCeti.Probability.arrival W (n + 1) ω)) {0}) 0
    rw [hzero] at hge1
    exact not_le_of_gt zero_lt_one hge1
  rw [← (hW_law 0).map_eq, Measure.map_apply (hW_meas 0) (measurableSet_singleton 0)]
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (le_of_eq hcompl0))

private lemma integral_exp_neg_mul_arrival
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {F : Measure ℝ≥0}
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁) {θ : ℝ} (_ : 0 < θ) (m : ℕ) :
    ∫ ω, Real.exp (-(θ * (TauCeti.Probability.arrival W m ω : ℝ))) ∂P₁ =
      (TauCeti.laplaceTransform F θ) ^ m := by
  let _ := hW_indep.isProbabilityMeasure
  have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-(θ * (x : ℝ))) := by fun_prop
  induction m with
  | zero => simp [TauCeti.Probability.arrival_zero]
  | succ m ih =>
    have hind_mw : IndepFun (TauCeti.Probability.arrival W m) (W m) P₁ := by
      have hfin := hW_indep.indepFun_finset (Finset.range m) ({m} : Finset ℕ)
        (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hW_meas
      let m_idx : ({m} : Finset ℕ) := ⟨m, Finset.mem_singleton_self m⟩
      have hc := hfin.comp
        (φ := fun g : Finset.range m → ℝ≥0 ↦ ∑ i, g i)
        (ψ := fun g : ({m} : Finset ℕ) → ℝ≥0 ↦ g m_idx)
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply (X := fun _ : ({m} : Finset ℕ) ↦ ℝ≥0) m_idx)
      exact hc.congr (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [TauCeti.Probability.arrival_def]
        exact Finset.sum_coe_sort (Finset.range m) (fun i ↦ W i ω))
        (ae_of_all _ fun _ ↦ rfl)
    have hpt : ∀ ω : Ω₁,
        Real.exp (-(θ * (TauCeti.Probability.arrival W (m + 1) ω : ℝ))) =
          Real.exp (-(θ * (TauCeti.Probability.arrival W m ω : ℝ))) *
            Real.exp (-(θ * (W m ω : ℝ))) := fun ω ↦ by
      rw [TauCeti.Probability.arrival_succ, NNReal.coe_add, mul_add, neg_add, Real.exp_add]
    simp_rw [hpt]
    have hind_exp := hind_mw.comp hcont.measurable hcont.measurable
    have hmul := hind_exp.integral_fun_mul_eq_mul_integral
      (hcont.comp_aestronglyMeasurable
        (TauCeti.Probability.measurable_arrival hW_meas m).aestronglyMeasurable)
      (hcont.comp_aestronglyMeasurable (hW_meas m).aestronglyMeasurable)
    dsimp only [Function.comp_apply] at hmul
    have hwm : ∫ ω, Real.exp (-(θ * (W m ω : ℝ))) ∂P₁ = TauCeti.laplaceTransform F θ := by
      rw [TauCeti.laplaceTransform_apply, ← (hW_law m).map_eq,
        integral_map (hW_law m).aemeasurable hcont.aestronglyMeasurable]
    rw [hmul, ih, hwm, pow_succ]

private lemma arrival_renewalRestart_succ_eq {Ω₁ : Type*} (W : ℕ → Ω₁ → ℝ≥0)
    (t₀ : ℝ≥0) (k : ℕ) (ω : Ω₁) :
    TauCeti.Probability.arrival (TauCeti.Probability.renewalRestart W t₀) (k + 1) ω =
      TauCeti.Probability.renewalExcess W t₀ ω +
        TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k
          (TauCeti.Probability.renewalUnusedTail W t₀ ω) := by
  induction k with
  | zero =>
    simp [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero]
  | succ k ih =>
    rw [TauCeti.Probability.arrival_succ, ih, TauCeti.Probability.renewalRestart_succ,
      TauCeti.Probability.arrival_succ, add_assoc]
    congr 2
    rw [TauCeti.Probability.renewalUnusedTail_apply, Nat.add_right_comm]

private lemma tendsto_avg_Ioc_of_continuousWithinAt {g : ℝ → ℝ} (hg_meas : Measurable g)
    {L : ℝ} (_hL : 0 ≤ L) (hg_nn : ∀ u, 0 ≤ g u) (hg_le : ∀ u, g u ≤ L)
    {t₀ : ℝ} (hcont : ContinuousWithinAt g (Set.Ici t₀) t₀)
    {h : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun m ↦ (1 / h m) * ∫ u in Set.Ioc t₀ (t₀ + h m), g u) atTop (𝓝 (g t₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (ε / 2) (half_pos hε)
  have hev_lt : ∀ᶠ m in atTop, h m < δ := by
    rw [Metric.tendsto_nhds] at hh_lim
    filter_upwards [hh_lim δ hδ] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos m)] at hm
    exact hm
  filter_upwards [hev_lt] with m hm_lt
  have hpos := hh_pos m
  have hint_g : IntegrableOn g (Set.Ioc t₀ (t₀ + h m)) volume := by
    refine (integrableOn_const (C := L) (by simp)).mono' hg_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ ?_
    rw [Real.norm_of_nonneg (hg_nn u)]
    exact hg_le u
  have hconst_int : (1 / h m) * (∫ _ in Set.Ioc t₀ (t₀ + h m), g t₀) = g t₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.toReal_ofReal hpos.le, smul_eq_mul, ← mul_assoc, one_div_mul_cancel hpos.ne',
      one_mul]
  rw [Real.dist_eq, ← hconst_int, ← mul_sub, ← integral_sub hint_g (integrableOn_const (by simp)),
    abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
  have hnorm_le : ‖∫ u in Set.Ioc t₀ (t₀ + h m), (g u - g t₀)‖ ≤ (ε / 2) * h m := by
    have hvol : volume.real (Set.Ioc t₀ (t₀ + h m)) = h m := by
      rw [Measure.real, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hpos.le]
    calc ‖∫ u in Set.Ioc t₀ (t₀ + h m), (g u - g t₀)‖
        ≤ (ε / 2) * volume.real (Set.Ioc t₀ (t₀ + h m)) := by
          refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun u hu ↦ ?_
          have hmem : u ∈ Set.Ici t₀ := Set.mem_Ici.mpr hu.1.le
          have hdist : dist u t₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
            linarith [hu.2]
          exact (hball hmem hdist).le
      _ = (ε / 2) * h m := by rw [hvol]
  rw [← Real.norm_eq_abs]
  calc 1 / h m * ‖∫ u in Set.Ioc t₀ (t₀ + h m), (g u - g t₀)‖
      ≤ 1 / h m * ((ε / 2) * h m) := mul_le_mul_of_nonneg_left hnorm_le (one_div_pos.mpr hpos).le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma map_expMeasure_one_scale_toNNReal {θ : ℝ} (hθ : 0 < θ) :
    (expMeasure 1).map (fun y : ℝ ↦ Real.toNNReal ((1 / θ) * y)) =
      TauCeti.Probability.nnrealExpMeasure θ := by
  have hcomp : (fun y : ℝ ↦ Real.toNNReal ((1 / θ) * y)) =
      Real.toNNReal ∘ ((1 / θ) * ·) := rfl
  rw [hcomp, ← Measure.map_map measurable_real_toNNReal (measurable_const_mul (1 / θ)),
    TauCeti.Probability.expMeasure_map_const_mul (one_div_pos.mpr hθ), one_div_one_div,
    ← TauCeti.Probability.nnrealExpMeasure_def]

private lemma shifted_laplace_resolvent_eq
    {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁}
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {L : ℝ} (hL : 0 < L) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ L)
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {F : Measure ℝ≥0} (hF0 : F {0} = 0)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁)
    (hmap : P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W))
    (hφ_pos : ∀ θ : ℝ, 0 < θ → 0 < TauCeti.laplaceTransform F θ)
    (hφ_lt1 : ∀ θ : ℝ, 0 < θ → TauCeti.laplaceTransform F θ < 1)
    (t₀ : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) {z : ℝ} (hz : 0 < z) :
    let φ := TauCeti.laplaceTransform F
    let ψ := fun u ↦ (1 - φ u) / φ u
    let φ_E := ∫ ω, Real.exp (-(θ * (TauCeti.Probability.renewalExcess W t₀ ω : ℝ))) ∂P₁
    ∫ s : ℝ≥0, (∫ ω, Real.exp (-z * (cumIntensity Λ (t₀ + s) ω - cumIntensity Λ t₀ ω)) ∂P)
        ∂TauCeti.Probability.nnrealExpMeasure θ =
      1 - (z * (φ_E / φ θ)) / (ψ θ + z) := by
  dsimp only
  let _ := hCox.isProbabilityMeasure
  let _ := hW_indep.isProbabilityMeasure
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
  let φ := TauCeti.laplaceTransform F
  let ψ := fun u ↦ (1 - φ u) / φ u
  let φ_E := ∫ ω, Real.exp (-(θ * (TauCeti.Probability.renewalExcess W t₀ ω : ℝ))) ∂P₁
  let ΔA : ℝ≥0 → Ω → ℝ := fun s ω ↦ cumIntensity Λ (t₀ + s) ω - cumIntensity Λ t₀ ω
  have hΔA_nn : ∀ s ω, 0 ≤ ΔA s ω := fun s ω ↦
    sub_nonneg.mpr (monotone_cumIntensity hΛ_meas hL.le hΛ_nonneg hΛ_le ω le_self_add)
  have hΔA_meas : Measurable (fun p : Ω × ℝ≥0 ↦ ΔA p.2 p.1) :=
    ((measurable_cumIntensity_uncurry hΛ_meas).comp
      (measurable_fst.prodMk (measurable_const.add measurable_snd))).sub
      ((measurable_cumIntensity_uncurry hΛ_meas).comp
        (measurable_fst.prodMk measurable_const))
  have hW_id : ∀ m, IdentDistrib (W m) (W 0) P₁ P₁ := fun m ↦ (hW_law m).identDistrib (hW_law 0)
  have hW0_lt1 : P₁ {ω | W 0 ω = 0} < 1 := by
    have hpre : {ω | W 0 ω = 0} = W 0 ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply (hW_meas 0) (measurableSet_singleton 0), (hW_law 0).map_eq, hF0]
    exact zero_lt_one
  have hpt_Ioo : ∀ (s : ℝ≥0) (u : ℝ), 0 < u → u < 1 →
      ∫ ω, Real.exp (-u * ΔA s ω) ∂P =
        ∫ ω, (1 - u) ^
          (TauCeti.Probability.renewalCountNat (TauCeti.Probability.renewalRestart W t₀) s ω)
          ∂P₁ := by
    intro s u hu0 hu1
    let c_u : ℝ≥0∞ := ENNReal.ofReal (-Real.log (1 - u))
    let f_s : ℝ≥0 → ℝ≥0∞ := (Set.Ioc t₀ (t₀ + s)).indicator fun _ ↦ c_u
    have hf_s : Measurable f_s := measurable_const.indicator measurableSet_Ioc
    have hlog_nn : 0 ≤ -Real.log (1 - u) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
    have hexp_cu : (ENNReal.expNeg c_u : ℝ≥0∞) = ENNReal.ofReal (1 - u) := by
      dsimp only [c_u]; rw [expNeg_ofReal_nn hlog_nn, neg_neg, Real.exp_log (by linarith)]
    have h1_sub_cu : 1 - (ENNReal.expNeg c_u : ℝ≥0∞) = ENNReal.ofReal u := by
      rw [hexp_cu, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]; ring_nf
    have hlap := (Measure.map_eq_iff_laplaceFunctional_eq
      hCox.measurable_left.aemeasurable
      (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas).aemeasurable).mp
      hmap f_s hf_s
    have hlhs : P.laplaceFunctional N f_s = ENNReal.ofReal (∫ ω, Real.exp (-u * ΔA s ω) ∂P) := by
      rw [hCox.laplaceFunctional_eq hf_s]
      have hm_s : Measurable fun ω ↦ ΔA s ω := hΔA_meas.comp (measurable_id.prodMk measurable_const)
      have hint : Integrable (fun ω ↦ Real.exp (-u * ΔA s ω)) P := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp (measurable_const.mul hm_s)).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0.le) (hΔA_nn s ω)
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      refine lintegral_congr fun ω ↦ ?_
      have hpt_ind : (fun x : ℝ≥0 ↦ 1 - (ENNReal.expNeg (f_s x) : ℝ≥0∞)) =
          (Set.Ioc t₀ (t₀ + s)).indicator fun _ ↦ ENNReal.ofReal u := by
        ext x
        by_cases hx : x ∈ Set.Ioc t₀ (t₀ + s) <;> simp [f_s, hx, h1_sub_cu]
      have hm_slice : Measurable fun r ↦ Λ r ω :=
        hΛ_meas.comp (measurable_id.prodMk measurable_const)
      have hioc := withDensity_nnvolume_Ioc_eq hm_slice hL.le (fun r ↦ hΛ_nonneg r ω)
        (fun r ↦ hΛ_le r ω) t₀ (t₀ + s)
      rw [← cumIntensity_sub_eq hΛ_meas hL.le hΛ_nonneg hΛ_le (le_self_add : t₀ ≤ t₀ + s) ω]
        at hioc
      rw [hpt_ind, lintegral_indicator_const measurableSet_Ioc, hioc]
      dsimp only [ΔA]
      rw [← ENNReal.ofReal_mul hu0.le, expNeg_ofReal_nn (mul_nonneg hu0.le (hΔA_nn s ω)), neg_mul]
    have hrhs : P₁.laplaceFunctional (TauCeti.Probability.renewalArrivalMeasure W) f_s =
        ENNReal.ofReal (∫ ω, (1 - u) ^
          (TauCeti.Probability.renewalCountNat
            (TauCeti.Probability.renewalRestart W t₀) s ω) ∂P₁) := by
      rw [Measure.laplaceFunctional_indicator_const _ _ measurableSet_Ioc c_u]
      have hR_meas := TauCeti.Probability.measurable_renewalCountNat
        (TauCeti.Probability.measurable_renewalRestart hW_meas t₀) s
      have hpow_nn : ∀ ω, 0 ≤ (1 - u) ^
          (TauCeti.Probability.renewalCountNat
            (TauCeti.Probability.renewalRestart W t₀) s ω) := fun _ ↦ pow_nonneg (by linarith) _
      have hint : Integrable (fun ω ↦ (1 - u) ^
          (TauCeti.Probability.renewalCountNat
            (TauCeti.Probability.renewalRestart W t₀) s ω)) P₁ := by
        refine (integrable_const (1 : ℝ)).mono'
          ((measurable_const.pow hR_meas).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (hpow_nn ω)]
        exact pow_le_one₀ (by linarith) (by linarith)
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpow_nn)]
      refine lintegral_congr_ae
        ((TauCeti.Probability.ae_tendsto_arrival_atTop hW_indep hW_id hW0_lt1).mono fun ω hω ↦ ?_)
      dsimp only
      have hunion : Set.Iic (t₀ + s) = Set.Iic t₀ ∪ Set.Ioc t₀ (t₀ + s) := by
        ext x
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hx ↦ by
          rcases le_or_gt x t₀ with hle | hgt
          · exact Or.inl hle
          · exact Or.inr ⟨hgt, hx⟩,
          fun hx ↦ by
            rcases hx with hle | ⟨_, hx'⟩
            · exact hle.trans le_self_add
            · exact hx'⟩
      have hdisj : Disjoint (Set.Iic t₀) (Set.Ioc t₀ (t₀ + s)) :=
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁ hx₂.1
      have hmeas_add := measure_union (μ := TauCeti.Probability.renewalArrivalMeasure W ω)
        hdisj measurableSet_Ioc
      rw [← hunion, TauCeti.Probability.renewalArrivalMeasure_Iic,
        TauCeti.Probability.renewalArrivalMeasure_Iic,
        ← TauCeti.Probability.natCast_renewalCountNat hω (t₀ + s),
        ← TauCeti.Probability.natCast_renewalCountNat hω t₀] at hmeas_add
      have hcnt_eq : TauCeti.Probability.renewalArrivalMeasure W ω (Set.Ioc t₀ (t₀ + s)) =
          (TauCeti.Probability.renewalCountNat
            (TauCeti.Probability.renewalRestart W t₀) s ω : ℝ≥0∞) := by
        have hnat_add : TauCeti.Probability.renewalCountNat W (t₀ + s) ω =
            TauCeti.Probability.renewalCountNat W t₀ ω +
              TauCeti.Probability.renewalCountNat
                (TauCeti.Probability.renewalRestart W t₀) s ω := by
          rw [TauCeti.Probability.renewalCountNat_renewalRestart hω t₀ s]
          exact (Nat.add_sub_of_le
            (TauCeti.Probability.monotone_renewalCountNat W ω le_self_add)).symm
        rw [hnat_add, Nat.cast_add] at hmeas_add
        have hsum_fin : (TauCeti.Probability.renewalCountNat W t₀ ω : ℝ≥0∞) +
            (TauCeti.Probability.renewalCountNat
              (TauCeti.Probability.renewalRestart W t₀) s ω : ℝ≥0∞) ≠ ∞ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩
        have hioc_fin :
            TauCeti.Probability.renewalArrivalMeasure W ω (Set.Ioc t₀ (t₀ + s)) ≠ ∞ := by
          intro htop
          rw [htop, add_top] at hmeas_add
          exact hsum_fin hmeas_add
        have htr := congrArg ENNReal.toReal hmeas_add
        rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _),
          ENNReal.toReal_add (ENNReal.natCast_ne_top _) hioc_fin] at htr
        have htr_eq :
            (TauCeti.Probability.renewalArrivalMeasure W ω (Set.Ioc t₀ (t₀ + s))).toReal =
            (TauCeti.Probability.renewalCountNat
              (TauCeti.Probability.renewalRestart W t₀) s ω : ℝ≥0∞).toReal := by linarith
        exact (ENNReal.toReal_eq_toReal_iff' hioc_fin (ENNReal.natCast_ne_top _)).mp htr_eq
      rw [hcnt_eq, ENNReal.expNeg_mul_natCast, ENNReal.coe_pow, hexp_cu,
        ENNReal.ofReal_pow (by linarith)]
    rw [hlhs, hrhs] at hlap
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ pow_nonneg (by linarith) _)).mp hlap
  have hlap_Ioo : ∀ u : ℝ, 0 < u → u < 1 →
      ∫ s : ℝ≥0, (∫ ω, Real.exp (-u * ΔA s ω) ∂P) ∂TauCeti.Probability.nnrealExpMeasure θ =
        1 - (u * (φ_E / φ θ)) / (ψ θ + u) := by
    intro u hu0 hu1
    simp_rw [hpt_Ioo _ u hu0 hu1]
    let R := TauCeti.Probability.renewalRestart W t₀
    have hR_meas : ∀ m, Measurable (R m) :=
      TauCeti.Probability.measurable_renewalRestart hW_meas t₀
    have htelesc : ∀ m : ℕ, 1 - (1 - u) ^ m = u * ∑ k ∈ Finset.range m, (1 - u) ^ k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ← ih]; ring
    have hjoint_meas : Measurable
        (fun p : Ω₁ × ℝ≥0 ↦ (1 - u) ^ (TauCeti.Probability.renewalCountNat R p.2 p.1)) := by
      classical
      have hcnt : Measurable fun p : Ω₁ × ℝ≥0 ↦
          TauCeti.Probability.renewalCountNat R p.2 p.1 := by
        have heq_cnt : (fun p : Ω₁ × ℝ≥0 ↦
            TauCeti.Probability.renewalCountNat R p.2 p.1) =
            fun p : Ω₁ × ℝ≥0 ↦
              if Tendsto (fun n ↦ TauCeti.Probability.arrival R n p.1) atTop atTop then
                ⌊(∑' n : ℕ,
                  if TauCeti.Probability.arrival R (n + 1) p.1 ≤ p.2 then (1 : ℝ≥0∞)
                  else 0).toReal⌋₊
              else 0 := by
          ext p
          simp only [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCount_def]
        rw [heq_cnt]
        have hm_tend : MeasurableSet
            {p : Ω₁ × ℝ≥0 |
              Tendsto (fun n ↦ TauCeti.Probability.arrival R n p.1) atTop atTop} := by
          have hpre_t : {p : Ω₁ × ℝ≥0 |
              Tendsto (fun n ↦ TauCeti.Probability.arrival R n p.1) atTop atTop} =
              Prod.fst ⁻¹'
                {ω : Ω₁ |
                  IsLocallyFiniteMeasure (TauCeti.Probability.renewalArrivalMeasure R ω)} := by
            ext p; simp [TauCeti.Probability.isLocallyFiniteMeasure_renewalArrivalMeasure_iff]
          have hm_lf : MeasurableSet
              {ω : Ω₁ |
                IsLocallyFiniteMeasure (TauCeti.Probability.renewalArrivalMeasure R ω)} := by
            have heq_lf : {ω : Ω₁ |
                IsLocallyFiniteMeasure (TauCeti.Probability.renewalArrivalMeasure R ω)} =
                ⋂ k : ℕ, {ω : Ω₁ |
                  TauCeti.Probability.renewalArrivalMeasure R ω (Set.Iic (k : ℝ≥0)) < ∞} := by
              ext ω
              simp only [TauCeti.Probability.isLocallyFiniteMeasure_renewalArrivalMeasure_iff,
                TauCeti.Probability.tendsto_arrival_atTop_iff, Set.mem_iInter, Set.mem_ofPred_eq,
                TauCeti.Probability.renewalArrivalMeasure_Iic]
              exact ⟨fun h k ↦ h k, fun h s ↦
                (TauCeti.Probability.monotone_renewalCount ω (Nat.le_ceil s)).trans_lt (h ⌈s⌉₊)⟩
            rw [heq_lf]
            refine MeasurableSet.iInter fun k ↦ ?_
            exact (measurableSet_lt (Measure.measurable_coe measurableSet_Iic) measurable_const)
              |>.preimage (TauCeti.Probability.measurable_renewalArrivalMeasure hR_meas)
          rw [hpre_t]
          exact hm_lf.preimage measurable_fst
        refine Measurable.ite hm_tend ?_ measurable_const
        refine Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp ?_)
        refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
        exact measurableSet_le
          ((TauCeti.Probability.measurable_arrival hR_meas (n + 1)).comp measurable_fst)
          measurable_snd
      exact measurable_const.pow hcnt
    have hjoint_int : Integrable
        (fun p : Ω₁ × ℝ≥0 ↦ (1 - u) ^ (TauCeti.Probability.renewalCountNat R p.2 p.1))
        (P₁.prod (TauCeti.Probability.nnrealExpMeasure θ)) := by
      refine (integrable_const (1 : ℝ)).mono' hjoint_meas.aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_one₀ (by linarith) (by linarith)
    rw [← integral_prod_symm _ hjoint_int, integral_prod _ hjoint_int]
    have hinner_ω : ∀ᵐ ω ∂P₁,
        (∫ s : ℝ≥0, (1 - u) ^ (TauCeti.Probability.renewalCountNat R s ω)
          ∂TauCeti.Probability.nnrealExpMeasure θ) =
        1 - u * ∑' k : ℕ,
          (1 - u) ^ k * Real.exp (-(θ * (TauCeti.Probability.arrival R (k + 1) ω : ℝ))) := by
      filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hW_indep hW_id hW0_lt1]
        with ω hω
      have hωR := TauCeti.Probability.tendsto_arrival_renewalRestart hω t₀
      have hpt_sum : ∀ s : ℝ≥0,
          1 - (1 - u) ^ (TauCeti.Probability.renewalCountNat R s ω) =
            u * ∑' k : ℕ,
              (Set.Ici (TauCeti.Probability.arrival R (k + 1) ω)).indicator
                (fun _ ↦ (1 - u) ^ k) s := by
        intro s
        rw [htelesc]
        congr 1
        have hfin_eq : (∑' k : ℕ,
            (Set.Ici (TauCeti.Probability.arrival R (k + 1) ω)).indicator
              (fun _ ↦ (1 - u) ^ k) s) =
            ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat R s ω), (1 - u) ^ k := by
          rw [tsum_eq_sum (s := Finset.range (TauCeti.Probability.renewalCountNat R s ω))]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hle : TauCeti.Probability.arrival R (k + 1) ω ≤ s :=
              (TauCeti.Probability.le_renewalCountNat_iff hωR).mp
                (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
            exact Set.indicator_of_mem hle _
          · intro k hk
            have hnle : ¬ TauCeti.Probability.arrival R (k + 1) ω ≤ s := fun hle ↦
              hk (Finset.mem_range.mpr (Nat.lt_of_succ_le
                ((TauCeti.Probability.le_renewalCountNat_iff hωR).mpr hle)))
            exact Set.indicator_of_notMem hnle _
        exact hfin_eq.symm
      have hint_pow : Integrable
          (fun s : ℝ≥0 ↦ (1 - u) ^ (TauCeti.Probability.renewalCountNat R s ω))
          (TauCeti.Probability.nnrealExpMeasure θ) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((hjoint_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_one₀ (by linarith) (by linarith)
      have h1_sub : 1 - ∫ s : ℝ≥0, (1 - u) ^ (TauCeti.Probability.renewalCountNat R s ω)
          ∂TauCeti.Probability.nnrealExpMeasure θ =
          ∫ s : ℝ≥0, (1 - (1 - u) ^ (TauCeti.Probability.renewalCountNat R s ω))
            ∂TauCeti.Probability.nnrealExpMeasure θ := by
        rw [integral_sub (integrable_const 1) hint_pow, integral_const, probReal_univ, one_smul]
      have hsum_int : ∫ s : ℝ≥0, (1 - (1 - u) ^ (TauCeti.Probability.renewalCountNat R s ω))
          ∂TauCeti.Probability.nnrealExpMeasure θ =
          u * ∑' k : ℕ,
            (1 - u) ^ k * Real.exp (-(θ * (TauCeti.Probability.arrival R (k + 1) ω : ℝ))) := by
        simp_rw [hpt_sum]
        rw [integral_const_mul]
        congr 1
        let Fk : ℕ → ℝ≥0 → ℝ := fun k ↦
          (Set.Ici (TauCeti.Probability.arrival R (k + 1) ω)).indicator fun _ ↦ (1 - u) ^ k
        have hFk_int : ∀ k, Integrable (Fk k) (TauCeti.Probability.nnrealExpMeasure θ) :=
          fun k ↦ (integrable_const ((1 - u) ^ k)).indicator measurableSet_Ici
        have hFk_sum : Summable fun k ↦
            ∫ s : ℝ≥0, ‖Fk k s‖ ∂TauCeti.Probability.nnrealExpMeasure θ := by
          refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_) (summable_geometric_of_lt_one (r := 1 - u) (by linarith) (by linarith))
          calc ∫ s : ℝ≥0, ‖Fk k s‖ ∂TauCeti.Probability.nnrealExpMeasure θ
              ≤ ∫ _ : ℝ≥0, (1 - u) ^ k ∂TauCeti.Probability.nnrealExpMeasure θ := by
                refine integral_mono (hFk_int k).norm (integrable_const _) fun s ↦ ?_
                by_cases hs : TauCeti.Probability.arrival R (k + 1) ω ≤ s
                · simp only [Fk, Set.mem_Ici, hs, Set.indicator_of_mem]
                  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
                · simp only [Fk, Set.mem_Ici, hs, not_false_eq_true, Set.indicator_of_notMem,
                    norm_zero]
                  exact pow_nonneg (by linarith) _
            _ = (1 - u) ^ k := by rw [integral_const, probReal_univ, one_smul]
        rw [← integral_tsum_of_summable_integral_norm hFk_int hFk_sum]
        refine tsum_congr fun k ↦ ?_
        dsimp only [Fk]
        rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
          measureReal_Ici_nnrealExpMeasure hθ, mul_comm]
      linarith
    rw [integral_congr_ae hinner_ω]
    let Gk : ℕ → Ω₁ → ℝ := fun k ω ↦
      (1 - u) ^ k * Real.exp (-(θ * (TauCeti.Probability.arrival R (k + 1) ω : ℝ)))
    have hGk_int : ∀ k, Integrable (Gk k) P₁ := fun k ↦ by
      refine (integrable_const ((1 - u) ^ k)).mono'
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (Measurable.neg (measurable_const.mul (measurable_coe_nnreal_real.comp
            (TauCeti.Probability.measurable_arrival hR_meas (k + 1))))))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hnn : 0 ≤ Gk k ω := mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (pow_nonneg (by linarith) _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _))))
    have hGk_sum : Summable fun k ↦ ∫ ω, ‖Gk k ω‖ ∂P₁ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (summable_geometric_of_lt_one (r := 1 - u) (by linarith) (by linarith))
      calc ∫ ω, ‖Gk k ω‖ ∂P₁ ≤ ∫ _ : Ω₁, (1 - u) ^ k ∂P₁ := by
            refine integral_mono (hGk_int k).norm (integrable_const _) fun ω ↦ ?_
            have hnn : 0 ≤ Gk k ω := mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
            rw [Real.norm_of_nonneg hnn]
            exact mul_le_of_le_one_right (pow_nonneg (by linarith) _)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _))))
        _ = (1 - u) ^ k := by rw [integral_const, probReal_univ, one_smul]
    have htsum_int : Integrable (fun ω ↦ ∑' k, Gk k ω) P₁ := by
      have hae_sum : ∀ ω, Summable fun k ↦ ‖Gk k ω‖ := fun ω ↦ by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (summable_geometric_of_lt_one (r := 1 - u) (by linarith) (by linarith))
        have hnn : 0 ≤ Gk k ω := mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_of_le_one_right (pow_nonneg (by linarith) _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _))))
      refine (integrable_const ((∑' k : ℕ, (1 - u) ^ k : ℝ))).mono'
        (Measurable.aestronglyMeasurable (Measurable.tsum fun k ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            (Measurable.neg (measurable_const.mul (measurable_coe_nnreal_real.comp
              (TauCeti.Probability.measurable_arrival hR_meas (k + 1))))))))
        (ae_of_all _ fun ω ↦ ?_)
      have hnn_sum : 0 ≤ ∑' k, Gk k ω :=
        tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn_sum]
      exact Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (pow_nonneg (by linarith) _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _)))))
        (Summable.of_norm (hae_sum ω))
        (summable_geometric_of_lt_one (r := 1 - u) (by linarith) (by linarith))
    rw [integral_sub (integrable_const 1) (htsum_int.const_mul u), integral_const, probReal_univ,
      one_smul, integral_const_mul, ← integral_tsum_of_summable_integral_norm hGk_int hGk_sum]
    have hind_ue : IndepFun (TauCeti.Probability.renewalUnusedTail W t₀)
        (TauCeti.Probability.renewalExcess W t₀) P₁ :=
      (TauCeti.Probability.indepFun_renewalUnusedTail_renewalCountNat_renewalExcess
        hW_meas hW_indep hW_id hW0_lt1 t₀).comp measurable_id measurable_snd
    have hlaw_u := TauCeti.Probability.hasLaw_renewalUnusedTail hW_meas hW_indep hW_id hW0_lt1 t₀
    rw [(hW_law 0).map_eq] at hlaw_u
    have hW_pi : P₁.map (fun ω j ↦ W j ω) = Measure.infinitePi fun _ : ℕ ↦ F := by
      rw [hW_indep.map_fun_eq_infinitePi_map hW_meas]
      congr 1; funext j; exact (hW_law j).map_eq
    have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-(θ * (x : ℝ))) := by fun_prop
    have hterm : ∀ k : ℕ, ∫ ω, Gk k ω ∂P₁ = φ_E * ((1 - u) * φ θ) ^ k := fun k ↦ by
      dsimp only [Gk, R]
      rw [integral_const_mul]
      have hsplit_arr : ∀ ω : Ω₁,
          Real.exp (-(θ * (TauCeti.Probability.arrival
            (TauCeti.Probability.renewalRestart W t₀) (k + 1) ω : ℝ))) =
          Real.exp (-(θ * (TauCeti.Probability.renewalExcess W t₀ ω : ℝ))) *
            Real.exp (-(θ * (TauCeti.Probability.arrival (fun j (v : ℕ → ℝ≥0) ↦ v j) k
              (TauCeti.Probability.renewalUnusedTail W t₀ ω) : ℝ))) := fun ω ↦ by
        rw [arrival_renewalRestart_succ_eq, NNReal.coe_add, mul_add, neg_add, Real.exp_add]
      simp_rw [hsplit_arr]
      have hm_ak : Measurable (TauCeti.Probability.arrival (fun j (v : ℕ → ℝ≥0) ↦ v j) k) :=
        TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) k
      have hind_k := hind_ue.symm.comp hcont.measurable (hcont.measurable.comp hm_ak)
      have hmul := hind_k.integral_fun_mul_eq_mul_integral
        (hcont.comp_aestronglyMeasurable
          (TauCeti.Probability.measurable_renewalExcess hW_meas t₀).aestronglyMeasurable)
        ((hcont.measurable.comp hm_ak).comp
          (TauCeti.Probability.measurable_renewalUnusedTail hW_meas t₀)).aestronglyMeasurable
      dsimp only [Function.comp_apply] at hmul
      have htail_eq : ∫ ω, Real.exp (-(θ *
          (TauCeti.Probability.arrival (fun j (v : ℕ → ℝ≥0) ↦ v j) k
            (TauCeti.Probability.renewalUnusedTail W t₀ ω) : ℝ))) ∂P₁ = (φ θ) ^ k := by
        have hg_asm : AEStronglyMeasurable
            (fun v : ℕ → ℝ≥0 ↦ Real.exp (-(θ *
              (TauCeti.Probability.arrival (fun j (v' : ℕ → ℝ≥0) ↦ v' j) k v : ℝ))))
            (Measure.infinitePi fun _ : ℕ ↦ F) :=
          (hcont.measurable.comp hm_ak).aestronglyMeasurable
        calc ∫ ω, Real.exp (-(θ *
              (TauCeti.Probability.arrival (fun j (v : ℕ → ℝ≥0) ↦ v j) k
                (TauCeti.Probability.renewalUnusedTail W t₀ ω) : ℝ))) ∂P₁
            = ∫ v : ℕ → ℝ≥0, Real.exp (-(θ *
                (TauCeti.Probability.arrival (fun j (v' : ℕ → ℝ≥0) ↦ v' j) k v : ℝ)))
                ∂(Measure.infinitePi fun _ : ℕ ↦ F) := by
              rw [← hlaw_u.map_eq, integral_map hlaw_u.aemeasurable
                (by rw [hlaw_u.map_eq]; exact hg_asm)]
          _ = ∫ ω, Real.exp (-(θ * (TauCeti.Probability.arrival W k ω : ℝ))) ∂P₁ := by
              rw [← hW_pi, integral_map (measurable_pi_iff.mpr hW_meas).aemeasurable
                (by rw [hW_pi]; exact hg_asm)]
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              have harr_eq : ∀ j : ℕ,
                  TauCeti.Probability.arrival (fun i (v' : ℕ → ℝ≥0) ↦ v' i) j (fun a ↦ W a ω) =
                  TauCeti.Probability.arrival W j ω := fun j ↦ by
                induction j with
                | zero => simp [TauCeti.Probability.arrival_zero]
                | succ j ih =>
                  rw [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_succ, ih]
              simp only [harr_eq k]
          _ = (φ θ) ^ k := integral_exp_neg_mul_arrival hW_meas hW_indep hW_law hθ k
      rw [hmul, htail_eq, mul_pow]
      dsimp only [φ_E]
      ring
    simp_rw [hterm]
    have hr_nn : 0 ≤ (1 - u) * φ θ := mul_nonneg (by linarith) (hφ_pos θ hθ).le
    have hr_lt1 : (1 - u) * φ θ < 1 := by nlinarith [hφ_pos θ hθ, hφ_lt1 θ hθ]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, ← div_eq_mul_inv]
    dsimp only [ψ]
    have hφ_ne : φ θ ≠ 0 := (hφ_pos θ hθ).ne'
    have hden1 : 1 - (1 - u) * φ θ ≠ 0 := by linarith
    have hψ_pos : 0 < (1 - φ θ) / φ θ := div_pos (sub_pos.mpr (hφ_lt1 θ hθ)) (hφ_pos θ hθ)
    have hden2 : (1 - φ θ) / φ θ + u ≠ 0 := by linarith
    congr 1
    rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
    have hsub1 : (1 - φ θ) / φ θ * φ θ = 1 - φ θ := div_mul_cancel₀ _ hφ_ne
    have hsub2 : φ_E / φ θ * φ θ = φ_E := div_mul_cancel₀ _ hφ_ne
    calc u * φ_E * ((1 - φ θ) / φ θ + u)
        = u * (φ_E / φ θ * φ θ) * ((1 - φ θ) / φ θ + u) := by rw [hsub2]
      _ = u * (φ_E / φ θ) * ((1 - φ θ) / φ θ * φ θ + u * φ θ) := by ring
      _ = u * (φ_E / φ θ) * (1 - (1 - u) * φ θ) := by rw [hsub1]; ring
  let Q := P.prod (TauCeti.Probability.nnrealExpMeasure θ)
  let X : Ω × ℝ≥0 → ℝ := fun p ↦ -ΔA p.2 p.1
  have hint_pos : ∀ u : ℝ, 0 < u → Integrable (fun p ↦ Real.exp (u * X p)) Q := fun u hu ↦ by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul hΔA_meas.neg)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr (hΔA_nn p.2 p.1))
  have hana_lhs : AnalyticOnNhd ℝ (mgf X Q) (Set.Ioi 0) :=
    ProbabilityTheory.analyticOnNhd_mgf.mono (isOpen_Ioi.subset_interior_iff.mpr hint_pos)
  have hψ_pos : 0 < ψ θ := div_pos (sub_pos.mpr (hφ_lt1 θ hθ)) (hφ_pos θ hθ)
  have hana_rhs : AnalyticOnNhd ℝ (fun u ↦ 1 - (u * (φ_E / φ θ)) / (ψ θ + u)) (Set.Ioi 0) := by
    refine analyticOnNhd_const.sub
      ((analyticOnNhd_id.mul analyticOnNhd_const).div
        (analyticOnNhd_const.add analyticOnNhd_id) fun u (hu : 0 < u) ↦ ?_)
    linarith
  have hev : mgf X Q =ᶠ[𝓝 (1 / 2 : ℝ)] fun u ↦ 1 - (u * (φ_E / φ θ)) / (ψ θ + u) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
    have hint_u := hint_pos u hu.1
    have hconv : (fun p : Ω × ℝ≥0 ↦ Real.exp (u * X p)) = fun p ↦ Real.exp (-u * ΔA p.2 p.1) := by
      ext p; dsimp only [X]; ring_nf
    rw [mgf, hconv]
    rw [hconv] at hint_u
    rw [integral_prod_symm _ hint_u, hlap_Ioo u hu.1 hu.2]
  have heq_z := hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs isPreconnected_Ioi
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) hev (Set.mem_Ioi.mpr hz)
  have hint_z := hint_pos z hz
  have hconv_z : (fun p : Ω × ℝ≥0 ↦ Real.exp (z * X p)) = fun p ↦ Real.exp (-z * ΔA p.2 p.1) := by
    ext p; dsimp only [X]; ring_nf
  rw [hconv_z] at hint_z
  rw [mgf, hconv_z, integral_prod_symm _ hint_z] at heq_z
  exact heq_z

/-- **Pathwise binary support (`Property 3.1`) and initial-state concentration (`Λ 0 =ᵐ lam`).**
Whenever a renewal process `renewalArrivalMeasure W` (`W_m ~ i.i.d. F`) equals in law a directed
Cox process `IsCoxProcess P N` with bounded nonnegative almost surely right-continuous intensity
`Λ`, the linear drift rate `lam > 0` from `exists_levyKhintchine_of_cox_eq_renewal` satisfies
`Λ 0 =ᵐ[P] fun _ ↦ lam` and `∀ᵐ ω ∂P, ∀ t : ℝ≥0, Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = lam`. -/
theorem ae_binary_and_initial_of_cox_eq_renewal
    {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁}
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {L : ℝ} (hL : 0 < L) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ L)
    (hΛ_rc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (t : ℝ)) (t : ℝ))
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁)
    (hmap : P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W)) :
    ∃ (lam : ℝ) (ν : Measure ℝ≥0),
      0 < lam ∧ TauCeti.IsBernsteinLevyMeasure ν ∧
      F {0} = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ →
        (1 - TauCeti.laplaceTransform F θ) / TauCeti.laplaceTransform F θ =
          (1 / lam) * θ + TauCeti.bernsteinLevyJumpExponent ν θ) ∧
      (∀ᵐ ω ∂P, Λ 0 ω = lam) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = lam) := by
  let _ := hCox.isProbabilityMeasure
  let _ := hW_indep.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hF0 := renewal_atom_zero_eq_zero_of_cox_eq hCox hW_meas hW_indep hW_law hmap
  obtain ⟨lam, ν, hlam, hν, hφ_bounds, hlk_eq, hana0⟩ :=
    exists_levyKhintchine_of_cox_eq_renewal hΛ_meas hL hΛ_nonneg hΛ_le hCox hF0
      hW_meas hW_indep hW_law hmap
  let φ := TauCeti.laplaceTransform F
  let ψ := fun θ ↦ (1 - φ θ) / φ θ
  have hψ_div_lim : Tendsto (fun m : ℕ ↦ ψ ((m : ℝ) + 1) / ((m : ℝ) + 1))
      atTop (𝓝 (1 / lam)) := by
    have heq : (fun m : ℕ ↦ ψ ((m : ℝ) + 1) / ((m : ℝ) + 1)) = fun m : ℕ ↦
        1 / lam + TauCeti.bernsteinLevyJumpExponent ν ((m : ℝ) + 1) / ((m : ℝ) + 1) := by
      ext m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      dsimp only [ψ, φ]
      rw [hlk_eq _ hm_pos.le, add_div, mul_div_cancel_right₀ _ hm_pos.ne']
    rw [heq]
    have h0 : Tendsto (fun m : ℕ ↦
        TauCeti.bernsteinLevyJumpExponent ν ((m : ℝ) + 1) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_bernsteinLevyJumpExponent_div_atTop hν).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0
  have hstieltjes_lim : ∀ (t₀ : ℝ≥0) (c : ℝ), 0 < c →
      Tendsto (fun m : ℕ ↦
        1 - ∫ s : ℝ≥0, (∫ ω, Real.exp (-(c * ((m : ℝ) + 1)) *
            (cumIntensity Λ (t₀ + s) ω - cumIntensity Λ t₀ ω)) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure ((m : ℝ) + 1))
        atTop (𝓝 (∫ ω, (c * Λ (t₀ : ℝ) ω) / (1 + c * Λ (t₀ : ℝ) ω) ∂P)) := by
    intro t₀ c hc
    let ΔA : ℝ≥0 → Ω → ℝ := fun s ω ↦ cumIntensity Λ (t₀ + s) ω - cumIntensity Λ t₀ ω
    have hΔA_nn : ∀ s ω, 0 ≤ ΔA s ω := fun s ω ↦
      sub_nonneg.mpr (monotone_cumIntensity hΛ_meas hL.le hΛ_nonneg hΛ_le ω le_self_add)
    have hΔA_meas : Measurable (fun p : Ω × ℝ≥0 ↦ ΔA p.2 p.1) :=
      ((measurable_cumIntensity_uncurry hΛ_meas).comp
        (measurable_fst.prodMk (measurable_const.add measurable_snd))).sub
        ((measurable_cumIntensity_uncurry hΛ_meas).comp
          (measurable_fst.prodMk measurable_const))
    have hprod_int : ∀ m : ℕ, Integrable
        (fun q : Ω × ℝ ↦
          Real.exp (-(c * ((m : ℝ) + 1)) * ΔA (Real.toNNReal ((1 / ((m : ℝ) + 1)) * q.2)) q.1))
        (P.prod (expMeasure 1)) := fun m ↦ by
      have hθm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm_scale : Measurable fun y : ℝ ↦ Real.toNNReal ((1 / ((m : ℝ) + 1)) * y) :=
        measurable_real_toNNReal.comp (measurable_const.mul measurable_id)
      refine (integrable_const (1 : ℝ)).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          (hΔA_meas.comp (measurable_fst.prodMk (hm_scale.comp measurable_snd)))))
            |>.aestronglyMeasurable)
        (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg hc.le hθm.le)) (hΔA_nn _ _)
    have hrew_m : ∀ m : ℕ,
        (∫ s : ℝ≥0, (∫ ω, Real.exp (-(c * ((m : ℝ) + 1)) * ΔA s ω) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure ((m : ℝ) + 1)) =
        ∫ ω, (∫ y : ℝ, Real.exp (-(c * ((m : ℝ) + 1)) *
            ΔA (Real.toNNReal ((1 / ((m : ℝ) + 1)) * y)) ω) ∂expMeasure 1) ∂P := by
      intro m
      have hθm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθm
      have hm_scale : Measurable fun y : ℝ ↦ Real.toNNReal ((1 / ((m : ℝ) + 1)) * y) :=
        measurable_real_toNNReal.comp (measurable_const.mul measurable_id)
      rw [← map_expMeasure_one_scale_toNNReal hθm,
        integral_map hm_scale.aemeasurable ?_, ← integral_prod_symm _ (hprod_int m),
        integral_prod _ (hprod_int m)]
      have hprod_nn : Integrable
          (fun p : Ω × ℝ≥0 ↦ Real.exp (-(c * ((m : ℝ) + 1)) * ΔA p.2 p.1))
          (P.prod (TauCeti.Probability.nnrealExpMeasure ((m : ℝ) + 1))) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul hΔA_meas)).aestronglyMeasurable)
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg hc.le hθm.le)) (hΔA_nn _ _)
      rw [map_expMeasure_one_scale_toNNReal hθm]
      exact hprod_nn.integral_prod_right.aestronglyMeasurable
    change Tendsto (fun m : ℕ ↦
        1 - ∫ s : ℝ≥0, (∫ ω, Real.exp (-(c * ((m : ℝ) + 1)) * ΔA s ω) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure ((m : ℝ) + 1))
        atTop (𝓝 (∫ ω, (c * Λ (t₀ : ℝ) ω) / (1 + c * Λ (t₀ : ℝ) ω) ∂P))
    simp_rw [hrew_m]
    have hlim_int : Tendsto (fun m : ℕ ↦
        ∫ ω, (∫ y : ℝ, Real.exp (-(c * ((m : ℝ) + 1)) *
          ΔA (Real.toNNReal ((1 / ((m : ℝ) + 1)) * y)) ω) ∂expMeasure 1) ∂P)
        atTop (𝓝 (∫ ω, 1 / (1 + c * Λ (t₀ : ℝ) ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun m ↦ (hprod_int m).integral_prod_left.aestronglyMeasurable)
        (integrable_const 1) (fun m ↦ ae_of_all _ fun ω ↦ ?_) ?_
      · have hnn_int : 0 ≤ ∫ y : ℝ, Real.exp (-(c * ((m : ℝ) + 1)) *
            ΔA (Real.toNNReal ((1 / ((m : ℝ) + 1)) * y)) ω) ∂expMeasure 1 :=
          integral_nonneg fun _ ↦ (Real.exp_pos _).le
        rw [Real.norm_of_nonneg hnn_int]
        calc ∫ y : ℝ, Real.exp (-(c * ((m : ℝ) + 1)) *
              ΔA (Real.toNNReal ((1 / ((m : ℝ) + 1)) * y)) ω) ∂expMeasure 1
            ≤ ∫ _ : ℝ, (1 : ℝ) ∂expMeasure 1 := by
              refine integral_mono ?_ (integrable_const 1) fun y ↦ ?_
              · let θ_m : ℝ := (m : ℝ) + 1
                have hm_scale : Measurable fun y' : ℝ ↦ Real.toNNReal ((1 / θ_m) * y') :=
                  measurable_real_toNNReal.comp (measurable_const.mul measurable_id)
                refine (integrable_const (1 : ℝ)).mono'
                  ((Real.continuous_exp.measurable.comp (measurable_const.mul
                    ((hΔA_meas.comp (measurable_const.prodMk hm_scale))))).aestronglyMeasurable)
                  (ae_of_all _ fun y' ↦ ?_)
                rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
                exact mul_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (mul_nonneg hc.le (by positivity))) (hΔA_nn _ _)
              · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (mul_nonneg hc.le (by positivity))) (hΔA_nn _ _))
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
      · filter_upwards [hΛ_rc] with ω hω_rc
        have hmgf_val : 1 / (1 + c * Λ (t₀ : ℝ) ω) =
            ∫ y : ℝ, Real.exp (-(c * Λ (t₀ : ℝ) ω) * y) ∂expMeasure 1 := by
          have hlt1 : -(c * Λ (t₀ : ℝ) ω) < 1 := by
            have := mul_nonneg hc.le (hΛ_nonneg (t₀ : ℝ) ω); linarith
          have hmgf := TauCeti.Probability.mgf_id_expMeasure zero_lt_one
            (t := -(c * Λ (t₀ : ℝ) ω)) hlt1
          rw [mgf] at hmgf
          simpa [sub_neg_eq_add] using hmgf.symm
        rw [hmgf_val]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun m ↦ ?_)
          (integrable_const 1) (fun m ↦ ae_of_all _ fun y ↦ ?_) ?_
        · let θ_m : ℝ := (m : ℝ) + 1
          have hm_scale : Measurable fun y : ℝ ↦ Real.toNNReal ((1 / θ_m) * y) :=
            measurable_real_toNNReal.comp (measurable_const.mul measurable_id)
          exact (Real.continuous_exp.measurable.comp (measurable_const.mul
            (hΔA_meas.comp (measurable_const.prodMk hm_scale)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (mul_nonneg hc.le (by positivity))) (hΔA_nn _ _)
        · filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
          have hm_slice : Measurable fun s ↦ Λ s ω :=
            hΛ_meas.comp (measurable_id.prodMk measurable_const)
          have hh_pos : ∀ m : ℕ, 0 < (1 / ((m : ℝ) + 1)) * y := fun m ↦
            mul_pos (one_div_pos.mpr (by positivity)) hy
          have hh_lim : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * y) atTop (𝓝 0) := by
            have hinv0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [zero_mul] using hinv0.mul_const y
          have havg := tendsto_avg_Ioc_of_continuousWithinAt hm_slice hL.le
            (fun u ↦ hΛ_nonneg u ω) (fun u ↦ hΛ_le u ω) (hω_rc t₀) hh_pos hh_lim
          have heq_arg : ∀ m : ℕ,
              -(c * ((m : ℝ) + 1)) * ΔA (Real.toNNReal ((1 / ((m : ℝ) + 1)) * y)) ω =
              -(c * y) * ((1 / ((1 / ((m : ℝ) + 1)) * y)) *
                ∫ u in Set.Ioc (t₀ : ℝ) ((t₀ : ℝ) + (1 / ((m : ℝ) + 1)) * y), Λ u ω) := by
            intro m
            let θ_m : ℝ := (m : ℝ) + 1
            have hθm_ne : θ_m ≠ 0 := by positivity
            have hy_ne : y ≠ 0 := hy.ne'
            have hnn_coe : ((Real.toNNReal ((1 / θ_m) * y) : ℝ≥0) : ℝ) = (1 / θ_m) * y :=
              Real.coe_toNNReal _ (hh_pos m).le
            dsimp only [ΔA]
            rw [cumIntensity_sub_eq hΛ_meas hL.le hΛ_nonneg hΛ_le le_self_add ω,
              NNReal.coe_add, hnn_coe]
            change -(c * θ_m) * ∫ u in Set.Ioc (t₀ : ℝ) ((t₀ : ℝ) + 1 / θ_m * y), Λ u ω =
              -(c * y) * (1 / (1 / θ_m * y) *
                ∫ u in Set.Ioc (t₀ : ℝ) ((t₀ : ℝ) + 1 / θ_m * y), Λ u ω)
            field_simp
          simp_rw [heq_arg]
          have hmul_lim : Tendsto
              (fun m : ℕ ↦ -(c * y) *
                ((1 / ((1 / ((m : ℝ) + 1)) * y)) *
                  ∫ u in Set.Ioc (t₀ : ℝ) ((t₀ : ℝ) + (1 / ((m : ℝ) + 1)) * y), Λ u ω))
              atTop (𝓝 (-(c * Λ (t₀ : ℝ) ω) * y)) := by
            simpa [show -(c * y) * Λ (t₀ : ℝ) ω = -(c * Λ (t₀ : ℝ) ω) * y by ring] using
              (tendsto_const_nhds (x := -(c * y))).mul havg
          exact (Real.continuous_exp.continuousAt.tendsto.comp hmul_lim).congr fun _ ↦ rfl
    have h1_sub_eq : 1 - (∫ ω, 1 / (1 + c * Λ (t₀ : ℝ) ω) ∂P) =
        ∫ ω, (c * Λ (t₀ : ℝ) ω) / (1 + c * Λ (t₀ : ℝ) ω) ∂P := by
      have hm_t0 : Measurable (Λ (t₀ : ℝ)) := hΛ_meas.comp (measurable_const.prodMk measurable_id)
      have hint_inv : Integrable (fun ω ↦ 1 / (1 + c * Λ (t₀ : ℝ) ω)) P := by
        refine (integrable_const (1 : ℝ)).mono'
          (measurable_const.div (measurable_const.add (measurable_const.mul hm_t0))
            |>.aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        have hden : 1 ≤ 1 + c * Λ (t₀ : ℝ) ω :=
          le_add_of_nonneg_right (mul_nonneg hc.le (hΛ_nonneg (t₀ : ℝ) ω))
        rw [Real.norm_of_nonneg (div_nonneg zero_le_one (zero_lt_one.trans_le hden).le)]
        exact div_le_one_of_le₀ hden (zero_lt_one.trans_le hden).le
      have h1 : (1 : ℝ) - ∫ ω, 1 / (1 + c * Λ (t₀ : ℝ) ω) ∂P =
          ∫ ω, (1 - 1 / (1 + c * Λ (t₀ : ℝ) ω)) ∂P := by
        rw [integral_sub (integrable_const 1) hint_inv, integral_const, probReal_univ, one_smul]
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hden_ne : 1 + c * Λ (t₀ : ℝ) ω ≠ 0 := by
        have := mul_nonneg hc.le (hΛ_nonneg (t₀ : ℝ) ω); linarith
      field_simp
      ring
    rw [← h1_sub_eq]
    exact tendsto_const_nhds.sub hlim_int
  have hbin_t0 : ∀ t₀ : ℝ≥0, ∀ᵐ ω ∂P, Λ (t₀ : ℝ) ω = 0 ∨ Λ (t₀ : ℝ) ω = lam := by
    intro t₀
    let hm_t0 : Measurable (Λ (t₀ : ℝ)) := hΛ_meas.comp (measurable_const.prodMk measurable_id)
    let ratio_seq : ℕ → ℝ := fun m ↦
      (∫ ω, Real.exp (-(((m : ℝ) + 1) * (TauCeti.Probability.renewalExcess W t₀ ω : ℝ))) ∂P₁) /
        φ ((m : ℝ) + 1)
    have hfactor_lim : ∀ c : ℝ, 0 < c →
        Tendsto (fun m : ℕ ↦ c / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + c))
          atTop (𝓝 ((c * lam) / (1 + c * lam))) := by
      intro c hc
      have hden_ne : 1 / lam + c ≠ 0 := by positivity
      have hlim := (tendsto_const_nhds (x := c)).div
        (hψ_div_lim.add (tendsto_const_nhds (x := c))) hden_ne
      change Tendsto (fun m : ℕ ↦ c / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + c))
        atTop (𝓝 (c / (1 / lam + c))) at hlim
      have halg : c / (1 / lam + c) = (c * lam) / (1 + c * lam) := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have h1c_ne : 1 + c * lam ≠ 0 := by positivity
        field_simp
      rwa [halg] at hlim
    have hseq_eq : ∀ (c : ℝ), 0 < c → ∀ m : ℕ,
        1 - (∫ s : ℝ≥0, (∫ ω, Real.exp (-(c * ((m : ℝ) + 1)) *
            (cumIntensity Λ (t₀ + s) ω - cumIntensity Λ t₀ ω)) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure ((m : ℝ) + 1)) =
        ratio_seq m * (c / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + c)) := by
      intro c hc m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hres := shifted_laplace_resolvent_eq hΛ_meas hL hΛ_nonneg hΛ_le hCox hF0
        hW_meas hW_indep hW_law hmap (fun u hu ↦ (hφ_bounds u hu).1)
        (fun u hu ↦ (hφ_bounds u hu).2) t₀ hm_pos (mul_pos hc hm_pos)
      dsimp only at hres
      rw [hres, sub_sub_cancel]
      dsimp only [ratio_seq, ψ, φ]
      set R_m : ℝ :=
        (∫ ω, Real.exp (-(((m : ℝ) + 1) * (TauCeti.Probability.renewalExcess W t₀ ω : ℝ))) ∂P₁) /
          TauCeti.laplaceTransform F ((m : ℝ) + 1)
      set ψ_m : ℝ := (1 - TauCeti.laplaceTransform F ((m : ℝ) + 1)) /
          TauCeti.laplaceTransform F ((m : ℝ) + 1)
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := hm_pos.ne'
      have hψ_pos : 0 < ψ_m :=
        div_pos (sub_pos.mpr (hφ_bounds _ hm_pos).2) (hφ_bounds _ hm_pos).1
      have hd1 : ψ_m + c * ((m : ℝ) + 1) ≠ 0 := by positivity
      have hd2 : ψ_m / ((m : ℝ) + 1) + c ≠ 0 := by positivity
      field_simp
    let p_val : ℝ := ((1 + lam) / lam) * ∫ ω, Λ (t₀ : ℝ) ω / (1 + Λ (t₀ : ℝ) ω) ∂P
    have hratio_lim : Tendsto ratio_seq atTop (𝓝 p_val) := by
      have h1 := hstieltjes_lim t₀ 1 zero_lt_one
      simp_rw [hseq_eq 1 zero_lt_one, one_mul] at h1
      have hf1 := hfactor_lim 1 zero_lt_one
      simp only [one_mul] at hf1
      have hdiv := h1.div hf1 (div_pos hlam (by positivity)).ne'
      have heq_r : ((fun m : ℕ ↦
          ratio_seq m * (1 / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + 1))) /
            (fun m : ℕ ↦ 1 / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + 1))) = ratio_seq := by
        ext m
        dsimp only [Pi.div_apply]
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hψ_nn : 0 ≤ ψ ((m : ℝ) + 1) := by
          dsimp only [ψ, φ]
          exact div_nonneg (sub_nonneg.mpr (hφ_bounds _ hm_pos).2.le) (hφ_bounds _ hm_pos).1.le
        have hne : (1 / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + 1)) ≠ 0 :=
          one_div_ne_zero (by positivity)
        exact mul_div_cancel_right₀ _ hne
      rw [heq_r] at hdiv
      have hp_eq : (∫ ω, Λ (t₀ : ℝ) ω / (1 + Λ (t₀ : ℝ) ω) ∂P) / (lam / (1 + lam)) = p_val := by
        dsimp only [p_val]; rw [div_div_eq_mul_div]; ring
      rwa [hp_eq] at hdiv
    have hstieltjes_eq : ∀ c : ℝ, 0 < c →
        ∫ ω, Λ (t₀ : ℝ) ω / (1 + c * Λ (t₀ : ℝ) ω) ∂P = p_val * (lam / (1 + c * lam)) := by
      intro c hc
      have hl1 := hstieltjes_lim t₀ c hc
      simp_rw [hseq_eq c hc] at hl1
      have hl2 := hratio_lim.mul (hfactor_lim c hc)
      have heq_lim := tendsto_nhds_unique hl1 hl2
      have hc_mul : ∫ ω, (c * Λ (t₀ : ℝ) ω) / (1 + c * Λ (t₀ : ℝ) ω) ∂P =
          c * ∫ ω, Λ (t₀ : ℝ) ω / (1 + c * Λ (t₀ : ℝ) ω) ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        ring
      rw [hc_mul] at heq_lim
      have hrhs_c : p_val * ((c * lam) / (1 + c * lam)) = c * (p_val * (lam / (1 + c * lam))) := by
        ring
      rw [hrhs_c] at heq_lim
      exact mul_left_cancel₀ hc.ne' heq_lim
    have hmean_eq : ∫ ω, Λ (t₀ : ℝ) ω ∂P = p_val * lam := by
      have hlim_lhs : Tendsto
          (fun m : ℕ ↦ ∫ ω, Λ (t₀ : ℝ) ω / (1 + (1 / ((m : ℝ) + 1)) * Λ (t₀ : ℝ) ω) ∂P)
          atTop (𝓝 (∫ ω, Λ (t₀ : ℝ) ω ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ L) (fun m ↦ ?_)
          (integrable_const L) (fun m ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
        · exact (hm_t0.div (measurable_const.add (measurable_const.mul hm_t0))).aestronglyMeasurable
        · have hden : 1 ≤ 1 + (1 / ((m : ℝ) + 1)) * Λ (t₀ : ℝ) ω :=
            le_add_of_nonneg_right (mul_nonneg (by positivity) (hΛ_nonneg (t₀ : ℝ) ω))
          rw [Real.norm_of_nonneg
            (div_nonneg (hΛ_nonneg (t₀ : ℝ) ω) (zero_lt_one.trans_le hden).le)]
          exact (div_le_self (hΛ_nonneg (t₀ : ℝ) ω) hden).trans (hΛ_le (t₀ : ℝ) ω)
        · have hc0 : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * Λ (t₀ : ℝ) ω) atTop (𝓝 0) := by
            have hinv0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [zero_mul] using hinv0.mul_const (Λ (t₀ : ℝ) ω)
          have hden1 : Tendsto (fun m : ℕ ↦ 1 + (1 / ((m : ℝ) + 1)) * Λ (t₀ : ℝ) ω)
              atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hc0
          have hdiv := (tendsto_const_nhds (x := Λ (t₀ : ℝ) ω)).div hden1 (by norm_num)
          change Tendsto (fun m : ℕ ↦ Λ (t₀ : ℝ) ω / (1 + (1 / ((m : ℝ) + 1)) * Λ (t₀ : ℝ) ω))
            atTop (𝓝 (Λ (t₀ : ℝ) ω / (1 + 0))) at hdiv
          simpa only [add_zero, div_one] using hdiv
      have hlim_rhs : Tendsto
          (fun m : ℕ ↦ p_val * (lam / (1 + (1 / ((m : ℝ) + 1)) * lam)))
          atTop (𝓝 (p_val * lam)) := by
        have hc0 : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * lam) atTop (𝓝 0) := by
          have hinv0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [zero_mul] using hinv0.mul_const lam
        have hden1 : Tendsto (fun m : ℕ ↦ 1 + (1 / ((m : ℝ) + 1)) * lam) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hc0
        have hdiv := (tendsto_const_nhds (x := p_val)).mul
          ((tendsto_const_nhds (x := lam)).div hden1 (by norm_num))
        change Tendsto (fun m : ℕ ↦ p_val * (lam / (1 + (1 / ((m : ℝ) + 1)) * lam)))
          atTop (𝓝 (p_val * (lam / (1 + 0)))) at hdiv
        simpa only [add_zero, div_one] using hdiv
      have hterm_eq : (fun m : ℕ ↦
          ∫ ω, Λ (t₀ : ℝ) ω / (1 + (1 / ((m : ℝ) + 1)) * Λ (t₀ : ℝ) ω) ∂P) =
          fun m : ℕ ↦ p_val * (lam / (1 + (1 / ((m : ℝ) + 1)) * lam)) :=
        funext fun m ↦ hstieltjes_eq _ (one_div_pos.mpr (by positivity))
      rw [hterm_eq] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    let g_bin : Ω → ℝ := fun ω ↦
      (Λ (t₀ : ℝ) ω * (Λ (t₀ : ℝ) ω - lam) ^ 2) /
        ((1 + Λ (t₀ : ℝ) ω) * (1 + 2 * Λ (t₀ : ℝ) ω))
    have hpt_pf : ∀ x : ℝ, 0 ≤ x →
        (x * (x - lam) ^ 2) / ((1 + x) * (1 + 2 * x)) =
          (1 / 2) * x - (1 + lam) ^ 2 * (x / (1 + x)) +
            ((1 + 2 * lam) ^ 2 / 2) * (x / (1 + 2 * x)) := by
      intro x hx
      have hd1 : 1 + x ≠ 0 := by linarith
      have hd2 : 1 + 2 * x ≠ 0 := by linarith
      field_simp
      ring
    have hint_x : Integrable (Λ (t₀ : ℝ)) P := by
      refine (integrable_const L).mono' hm_t0.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hΛ_nonneg (t₀ : ℝ) ω)]
      exact hΛ_le (t₀ : ℝ) ω
    have hint_c : ∀ c : ℝ, 0 < c → Integrable (fun ω ↦ Λ (t₀ : ℝ) ω / (1 + c * Λ (t₀ : ℝ) ω)) P :=
      fun c hc ↦ by
        refine (integrable_const L).mono'
          (hm_t0.div (measurable_const.add (measurable_const.mul hm_t0))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        have hden : 1 ≤ 1 + c * Λ (t₀ : ℝ) ω :=
          le_add_of_nonneg_right (mul_nonneg hc.le (hΛ_nonneg (t₀ : ℝ) ω))
        rw [Real.norm_of_nonneg
          (div_nonneg (hΛ_nonneg (t₀ : ℝ) ω) (zero_lt_one.trans_le hden).le)]
        exact (div_le_self (hΛ_nonneg (t₀ : ℝ) ω) hden).trans (hΛ_le (t₀ : ℝ) ω)
    have hint_g : Integrable g_bin P := by
      have heq_g : g_bin = fun ω ↦
          (1 / 2) * Λ (t₀ : ℝ) ω - (1 + lam) ^ 2 * (Λ (t₀ : ℝ) ω / (1 + Λ (t₀ : ℝ) ω)) +
            ((1 + 2 * lam) ^ 2 / 2) * (Λ (t₀ : ℝ) ω / (1 + 2 * Λ (t₀ : ℝ) ω)) :=
        funext fun ω ↦ hpt_pf _ (hΛ_nonneg (t₀ : ℝ) ω)
      rw [heq_g]
      have hi1 := hint_c 1 zero_lt_one
      simp only [one_mul] at hi1
      exact ((hint_x.const_mul (1 / 2)).sub (hi1.const_mul ((1 + lam) ^ 2))).add
        ((hint_c 2 zero_lt_two).const_mul ((1 + 2 * lam) ^ 2 / 2))
    have hg_int_zero : ∫ ω, g_bin ω ∂P = 0 := by
      have hi1 := hint_c 1 zero_lt_one
      simp only [one_mul] at hi1
      have hs1 := hstieltjes_eq 1 zero_lt_one
      simp only [one_mul] at hs1
      have hs2 := hstieltjes_eq 2 zero_lt_two
      have heq_int : ∫ ω, g_bin ω ∂P =
          ∫ ω, ((1 / 2) * Λ (t₀ : ℝ) ω - (1 + lam) ^ 2 * (Λ (t₀ : ℝ) ω / (1 + Λ (t₀ : ℝ) ω)) +
            ((1 + 2 * lam) ^ 2 / 2) * (Λ (t₀ : ℝ) ω / (1 + 2 * Λ (t₀ : ℝ) ω))) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ hpt_pf _ (hΛ_nonneg (t₀ : ℝ) ω))
      rw [heq_int,
        integral_add (f := fun ω ↦ (1 / 2) * Λ (t₀ : ℝ) ω -
            (1 + lam) ^ 2 * (Λ (t₀ : ℝ) ω / (1 + Λ (t₀ : ℝ) ω)))
          (g := fun ω ↦ ((1 + 2 * lam) ^ 2 / 2) * (Λ (t₀ : ℝ) ω / (1 + 2 * Λ (t₀ : ℝ) ω)))
          ((hint_x.const_mul (1 / 2)).sub (hi1.const_mul ((1 + lam) ^ 2)))
          ((hint_c 2 zero_lt_two).const_mul ((1 + 2 * lam) ^ 2 / 2)),
        integral_sub (f := fun ω ↦ (1 / 2) * Λ (t₀ : ℝ) ω)
          (g := fun ω ↦ (1 + lam) ^ 2 * (Λ (t₀ : ℝ) ω / (1 + Λ (t₀ : ℝ) ω)))
          (hint_x.const_mul (1 / 2)) (hi1.const_mul ((1 + lam) ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hmean_eq, hs1, hs2]
      have hd1 : 1 + lam ≠ 0 := by positivity
      have hd2 : 1 + 2 * lam ≠ 0 := by positivity
      field_simp
      ring
    have hg_nn : ∀ ω, 0 ≤ g_bin ω := fun ω ↦ by
      dsimp only [g_bin]
      have hx := hΛ_nonneg (t₀ : ℝ) ω
      exact div_nonneg (mul_nonneg hx (sq_nonneg _)) (by positivity)
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nn) hint_g).mp hg_int_zero
    filter_upwards [hae_zero] with ω hω
    dsimp only [g_bin] at hω
    have hx := hΛ_nonneg (t₀ : ℝ) ω
    have hden_ne : (1 + Λ (t₀ : ℝ) ω) * (1 + 2 * Λ (t₀ : ℝ) ω) ≠ 0 := by positivity
    have hnum_zero : Λ (t₀ : ℝ) ω * (Λ (t₀ : ℝ) ω - lam) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hω).resolve_right hden_ne
    rcases mul_eq_zero.mp hnum_zero with hz0 | hsq0
    · exact Or.inl hz0
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have h0_lam : ∀ᵐ ω ∂P, Λ 0 ω = lam := by
    have hl1 := hstieltjes_lim 0 1 zero_lt_one
    simp only [NNReal.coe_zero, zero_add, cumIntensity_zero, sub_zero, one_mul] at hl1
    have hl2 : Tendsto (fun m : ℕ ↦
        1 - ∫ s : ℝ≥0, (∫ ω, Real.exp (-((m : ℝ) + 1) * cumIntensity Λ s ω) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure ((m : ℝ) + 1))
        atTop (𝓝 (lam / (1 + lam))) := by
      have heq : (fun m : ℕ ↦
          1 - ∫ s : ℝ≥0, (∫ ω, Real.exp (-((m : ℝ) + 1) * cumIntensity Λ s ω) ∂P)
            ∂TauCeti.Probability.nnrealExpMeasure ((m : ℝ) + 1)) =
          fun m : ℕ ↦ 1 / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + 1) := by
        ext m
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have heval := (hana0 ((m : ℝ) + 1) hm_pos ((m : ℝ) + 1) (by
          have hneg : -((m : ℝ) + 1) / L < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hm_pos) hL
          linarith)).2
        rw [heval]
        dsimp only [ψ, φ]
        set ψ_m : ℝ := (1 - TauCeti.laplaceTransform F ((m : ℝ) + 1)) /
            TauCeti.laplaceTransform F ((m : ℝ) + 1)
        have hm_ne : ((m : ℝ) + 1) ≠ 0 := hm_pos.ne'
        have hψ_pos : 0 < ψ_m :=
          div_pos (sub_pos.mpr (hφ_bounds _ hm_pos).2) (hφ_bounds _ hm_pos).1
        have hd1 : ψ_m + ((m : ℝ) + 1) ≠ 0 := by positivity
        have hd2 : ψ_m / ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [heq]
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div
        (hψ_div_lim.add (tendsto_const_nhds (x := (1 : ℝ))))
        (by positivity : (1 / lam + 1 : ℝ) ≠ 0)
      change Tendsto (fun m : ℕ ↦ 1 / (ψ ((m : ℝ) + 1) / ((m : ℝ) + 1) + 1))
        atTop (𝓝 ((1 : ℝ) / (1 / lam + 1))) at hlim
      have halg : (1 : ℝ) / (1 / lam + 1) = lam / (1 + lam) := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hd : 1 + lam ≠ 0 := by positivity
        field_simp
      rwa [halg] at hlim
    have heq0 := tendsto_nhds_unique hl1 hl2
    have hm0 : Measurable (Λ 0) := hΛ_meas.comp (measurable_const.prodMk measurable_id)
    have hint_gap : Integrable (fun ω ↦ lam / (1 + lam) - Λ 0 ω / (1 + Λ 0 ω)) P := by
      refine (integrable_const (lam / (1 + lam))).sub ?_
      refine (integrable_const L).mono'
        (hm0.div (measurable_const.add hm0)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hden : 1 ≤ 1 + Λ 0 ω := le_add_of_nonneg_right (hΛ_nonneg 0 ω)
      rw [Real.norm_of_nonneg (div_nonneg (hΛ_nonneg 0 ω) (zero_lt_one.trans_le hden).le)]
      exact (div_le_self (hΛ_nonneg 0 ω) hden).trans (hΛ_le 0 ω)
    have hgap_nn : ∀ᵐ ω ∂P, 0 ≤ lam / (1 + lam) - Λ 0 ω / (1 + Λ 0 ω) := by
      filter_upwards [hbin_t0 0] with ω hω
      simp only [NNReal.coe_zero] at hω
      rcases hω with hz0 | hlam0
      · rw [hz0, zero_div, sub_zero]; positivity
      · rw [hlam0, sub_self]
    have hgap_int0 : ∫ ω, (lam / (1 + lam) - Λ 0 ω / (1 + Λ 0 ω)) ∂P = 0 := by
      have hint_r : Integrable (fun ω ↦ Λ 0 ω / (1 + Λ 0 ω)) P := by
        refine (integrable_const L).mono'
          (hm0.div (measurable_const.add hm0)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        have hden : 1 ≤ 1 + Λ 0 ω := le_add_of_nonneg_right (hΛ_nonneg 0 ω)
        rw [Real.norm_of_nonneg (div_nonneg (hΛ_nonneg 0 ω) (zero_lt_one.trans_le hden).le)]
        exact (div_le_self (hΛ_nonneg 0 ω) hden).trans (hΛ_le 0 ω)
      rw [integral_sub (integrable_const _) hint_r, integral_const, probReal_univ, one_smul,
        heq0, sub_self]
    have hae_eq := (integral_eq_zero_iff_of_nonneg_ae hgap_nn hint_gap).mp hgap_int0
    filter_upwards [hae_eq, hbin_t0 0] with ω hω hbinω
    simp only [NNReal.coe_zero] at hbinω
    rcases hbinω with hz0 | hlam0
    · exfalso
      rw [Pi.zero_apply, hz0, zero_div, sub_zero] at hω
      exact (div_pos hlam (by positivity)).ne' hω
    · exact hlam0
  have hbin_all : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = lam := by
    have hrat : ∀ᵐ ω ∂P, ∀ q : {r : ℚ // 0 ≤ r},
        Λ ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : ℝ) ω = 0 ∨
          Λ ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : ℝ) ω = lam :=
      ae_all_iff.mpr fun q ↦ hbin_t0 (Real.toNNReal (q.1 : ℝ))
    filter_upwards [hrat, hΛ_rc] with ω hω_rat hω_rc t
    have hex_q : ∀ m : ℕ,
        ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 1 / ((m : ℝ) + 1) :=
      fun m ↦ exists_rat_btwn (lt_add_of_pos_right (t : ℝ) (one_div_pos.mpr (by positivity)))
    choose q_seq hq_gt hq_lt using hex_q
    have hq_nn : ∀ m : ℕ, 0 ≤ q_seq m := fun m ↦
      Rat.cast_nonneg.mp (t.coe_nonneg.trans (hq_gt m).le)
    have hq_lim : Tendsto (fun m : ℕ ↦ (q_seq m : ℝ)) atTop (𝓝 (t : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun m ↦ (hq_gt m).le) (fun m ↦ (hq_lt m).le)
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hq_nhds : Tendsto (fun m : ℕ ↦ (q_seq m : ℝ)) atTop (𝓝[Set.Ici (t : ℝ)] (t : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
        (Eventually.of_forall fun m ↦ Set.mem_Ici.mpr (hq_gt m).le)
    have hΛ_lim : Tendsto (fun m : ℕ ↦ Λ (q_seq m : ℝ) ω) atTop (𝓝 (Λ (t : ℝ) ω)) :=
      (hω_rc t).tendsto.comp hq_nhds
    have hclosed : IsClosed ({0, lam} : Set ℝ) :=
      isClosed_singleton.union isClosed_singleton
    have hmem_m : ∀ m : ℕ, Λ (q_seq m : ℝ) ω ∈ ({0, lam} : Set ℝ) := by
      intro m
      have hqm := hω_rat ⟨q_seq m, hq_nn m⟩
      have hcast : ((Real.toNNReal (q_seq m : ℝ) : ℝ≥0) : ℝ) = (q_seq m : ℝ) :=
        Real.coe_toNNReal (q_seq m : ℝ) (Rat.cast_nonneg.mpr (hq_nn m))
      rw [hcast] at hqm
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hqm
    have hmem_t := hclosed.mem_of_tendsto hΛ_lim (Eventually.of_forall hmem_m)
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem_t
  exact ⟨lam, ν, hlam, hν, hF0, hlk_eq, h0_lam, hbin_all⟩

end BinaryIntensityNecessity

end Papers.arxiv_2409_18362

end

end
