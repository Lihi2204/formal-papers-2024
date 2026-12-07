module

public import Papers.arxiv_2402_04895.Model

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoProcess
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Process.TimeMeasure

/-!
# Coalition Wealth Stochastic Differential Equation Verification (eq. (2.1))

This module proves that the geometric Brownian motion `wealthProcess` defined in
`Papers.«arxiv-2402.04895».Model` satisfies the controlled forward stochastic differential
equation eq. (2.1) of Section 2 (`arXiv:2402.04895v1`):
`X(s) = x + ∫_{t₀}^s [ν + (μ - ν) ∑_i π_i(r) - ∑_i c_i(r)] X(r) dr +`
`∫_{t₀}^s σ ∑_i π_i(r) X(r) dW(r)`
for every `0 ≤ t₀ ≤ s ≤ T` and every admissible strategy `(π, c) ∈ (L_+^∞(0, T))^{2N}`.

## Main declarations

* `Papers.«arxiv-2402.04895».wealthProcess_satisfies_sde`: stochastic integration-by-parts
  verification of the coalition wealth SDE eq. (2.1).

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 2,
  eq. (2.1)): `wealthProcess_satisfies_sde`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-- Pointwise-bounded core of `wealthProcess_satisfies_sde`, also returning `BrownianIntegrable`
for the diffusion integrand. -/
private lemma wealthProcess_satisfies_sde_aux {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbdd : ∀ i : Fin N, ∀ s ≤ mkt.T, 0 ≤ π i s ∧ π i s ≤ B ∧ 0 ≤ c i s ∧ c i s ≤ B)
    {t₀ s : ℝ≥0} (hts : t₀ ≤ s) (hsT : s ≤ mkt.T) (x : ℝ) :
    ((fun ω ↦ wealthProcess hW mkt π c t₀ x s ω) =ᵐ[P]
      fun ω ↦ x +
        (∫ r in (t₀ : ℝ)..(s : ℝ),
          portfolioDrift mkt π c r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) +
        hW.localItoIntegral
          (fun u ω' ↦ shiftedVolatilityProcess mkt π t₀ u ω' *
            wealthProcess hW mkt π c t₀ x u ω') s ω) ∧
      BrownianIntegrable ℱ P
        (fun u ω' ↦ shiftedVolatilityProcess mkt π t₀ u ω' *
          wealthProcess hW mkt π c t₀ x u ω') := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨_, _, _, _, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm t₀
  have hH_loc := hH_bi.locallyBrownianIntegrable
  let K₀ : ℝ := |mkt.nu| + (mkt.mu - mkt.nu) * ((N : ℝ) * B) + (N : ℝ) * B +
    mkt.sigma * ((N : ℝ) * B)
  have hK₀0 : 0 ≤ K₀ := by
    have := mkt.excessReturn_pos.le
    have := mkt.sigma_pos.le
    positivity
  have hK₀ : ∀ r ≤ mkt.T, |portfolioDrift mkt π c r| ≤ K₀ ∧ |portfolioVolatility mkt π r| ≤ K₀ := by
    intro r hr
    have hsumπ : |∑ i : Fin N, π i r| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, π i r| ≤ ∑ i : Fin N, |π i r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hbdd i r hr).1]; exact (hbdd i r hr).2.1
        _ = (N : ℝ) * B := by simp
    have hsumc : |∑ i : Fin N, c i r| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, c i r| ≤ ∑ i : Fin N, |c i r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hbdd i r hr).2.2.1]; exact (hbdd i r hr).2.2.2
        _ = (N : ℝ) * B := by simp
    refine ⟨?_, ?_⟩
    · rw [portfolioDrift_def]
      calc |mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i r) - ∑ i : Fin N, c i r|
          ≤ |mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i r)| + |∑ i : Fin N, c i r| :=
            abs_sub _ _
        _ ≤ |mkt.nu| + |(mkt.mu - mkt.nu) * (∑ i : Fin N, π i r)| + |∑ i : Fin N, c i r| := by
            gcongr; exact abs_add_le _ _
        _ = |mkt.nu| + (mkt.mu - mkt.nu) * |∑ i : Fin N, π i r| + |∑ i : Fin N, c i r| := by
            rw [abs_mul, abs_of_pos mkt.excessReturn_pos]
        _ ≤ K₀ := by
            dsimp only [K₀]
            nlinarith [mkt.excessReturn_pos, mkt.sigma_pos, mul_nonneg (Nat.cast_nonneg N) hB0]
    · rw [portfolioVolatility_def, abs_mul, abs_of_pos mkt.sigma_pos]
      dsimp only [K₀]
      nlinarith [abs_nonneg mkt.nu, mkt.excessReturn_pos, mkt.sigma_pos,
        mul_nonneg (Nat.cast_nonneg N) hB0]
  let K : ℝ := K₀
  have hK0 : 0 ≤ K := hK₀0
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π t₀
  have hH_bdd : ∀ (u : ℝ≥0) (ω : Ω), |H u ω| ≤ K := fun u _ ↦ by
    dsimp only [H]
    rw [shiftedVolatilityProcess_def]
    split_ifs with h
    · exact (hK₀ u h.2).2
    · simpa using hK₀0
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp H
  let Φ : ℝ≥0 → Ω → ℝ := fun u ω' ↦ Z u ω' * H u ω'
  have hΦ_loc : LocallyBrownianIntegrable ℱ P Φ :=
    hW.locallyBrownianIntegrable_stochasticExp_mul hc hH_loc
  let b : ℝ → ℝ := fun r ↦ shiftedDriftRate mkt π c t₀ r.toNNReal
  let D : ℝ → ℝ := fun r ↦ x * Real.exp (∫ u in (0 : ℝ)..r, b u)
  have hb_bdd (r : ℝ) : |b r| ≤ K₀ := by
    dsimp only [b]
    rw [shiftedDriftRate_def]
    split_ifs with h
    · exact (hK₀ r.toNNReal h.2).1
    · simpa using hK₀0
  have hb_meas : Measurable b :=
    Measurable.ite
      (((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T))).preimage
        continuous_real_toNNReal.measurable)
      ((measurable_portfolioDrift mkt hadm).comp continuous_real_toNNReal.measurable)
      measurable_const
  have hb_int (a c' : ℝ) : IntervalIntegrable b volume a c' :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
      hb_meas.aestronglyMeasurable (.of_forall hb_bdd)
  have hD_cont : Continuous D := by
    have hp_all : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, b u) := by
      rw [continuous_iff_continuousAt]
      intro r
      have hle_r : -(|r| + 1) ≤ |r| + 1 := by linarith [abs_nonneg r]
      have hint_on : IntegrableOn b (uIcc (-(|r| + 1)) (|r| + 1)) volume := by
        rw [Set.uIcc_of_le hle_r]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle_r).mp
          (hb_int (-(|r| + 1)) (|r| + 1))
      have h_ivl := intervalIntegral.continuousOn_primitive_interval hint_on
      rw [Set.uIcc_of_le hle_r] at h_ivl
      have hcat : ContinuousAt (fun x ↦ (∫ u in (0 : ℝ)..(-(|r| + 1)), b u) +
          ∫ t in -(|r| + 1)..x, b t) r :=
        continuousAt_const.add (h_ivl.continuousAt
          (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
            (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])))
      refine hcat.congr (Filter.Eventually.mono
        (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
          (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])) fun y hy ↦ ?_)
      exact intervalIntegral.integral_add_adjacent_intervals
        (hb_int 0 (-(|r| + 1))) (hb_int (-(|r| + 1)) y)
    exact continuous_const.mul (Real.continuous_exp.comp hp_all)
  have hD_ac : AbsolutelyContinuousOnInterval D 0 (s : ℝ) := by
    have hprim :=
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' (hb_int 0 (s : ℝ))
        (left_mem_uIcc (a := (0 : ℝ)) (b := (s : ℝ)))
    have hexp_ac := hprim.comp_of_contDiffAt (φ := fun y ↦ x * Real.exp y)
      fun _ _ ↦ (contDiff_const.mul Real.contDiff_exp).contDiffAt
    simpa only [Function.comp_def, Set.uIcc_of_le s.coe_nonneg] using hexp_ac
  have hD_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) (s : ℝ)), HasDerivAt D (b r * D r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne1 : ∀ᵐ r : ℝ, r ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ r : ℝ, r ≠ (s : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (hb_int 0 (s : ℝ)), hne1, hne2] with
      r hdr hr1 hr2 hr
    have hdr' := hdr (by rw [Set.uIcc_of_le s.coe_nonneg]; exact hr) (0 : ℝ) left_mem_uIcc
    exact ((hdr'.exp).const_mul x).congr_deriv (by dsimp [D]; ring)
  have hD_int_eq : ∀ r ∈ Icc (0 : ℝ) (s : ℝ), D r = x + ∫ u in (0 : ℝ)..r, b u * D u := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD_cont.continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
    have hbD_int : IntegrableOn (fun u ↦ b u * D u) (Icc (0 : ℝ) (s : ℝ)) volume := by
      refine (((intervalIntegrable_iff_integrableOn_Icc_of_le s.coe_nonneg).mp
        (hb_int 0 (s : ℝ))).norm.mul_const (max M 0)).mono'
        (hb_meas.aestronglyMeasurable.mul
          (hD_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM u hu).trans (le_max_left M 0)) (norm_nonneg _)
    have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      s.coe_nonneg hbD_int).mp ⟨hD_ac, hD_deriv⟩
    intro r hr
    simpa [D] using hiff r hr
  have hZ_sde := hW.stochasticExp_eq_one_add_localItoIntegral_indist hc hH_loc
  have hZ_0 : Z 0 =ᵐ[P] 1 := hW.stochasticExp_zero_time_ae_eq hc hH_loc
  have hΦ_bi : BrownianIntegrable ℱ P Φ := by
    have hM := hW.martingale_stochasticExp_of_bdd hc hH_loc.isStronglyPredictable hK0 hH_bdd
    have hM2 := hW.martingale_stochasticExp_of_bdd hc (hH_loc.isStronglyPredictable.const_mul 2)
      (mul_nonneg zero_le_two hK0) (fun u ω ↦ by
        rw [abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left (hH_bdd u ω) zero_le_two)
    have hu_sq_int (u : ℝ≥0) : Integrable (fun ω ↦ Z u ω ^ 2) P := by
      refine ((hM2.1.integrable u).const_mul (Real.exp (K ^ 2 * (u : ℝ)))).mono'
        (((hM.1.stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable.pow 2) ?_
      filter_upwards [((hW.stochasticExp_rpow_indist hc hH_loc 2).ae_eq_eval u)] with ω h
      have hH_meas : Measurable (fun r : ℝ≥0 ↦ H r ω) :=
        ((hH_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω))))
      have hqv : itoQuadVar H u ω ≤ K ^ 2 * (u : ℝ) := by
        rw [itoQuadVar_apply]
        calc ∫ r in Set.Ioc 0 u, (H r ω) ^ 2 ∂nnvolume
            ≤ ∫ _ in Set.Ioc 0 u, K ^ 2 ∂nnvolume :=
              setIntegral_mono_on (g := fun _ : ℝ≥0 ↦ K ^ 2)
                (((integrableOn_const (by simp) :
                    IntegrableOn (fun _ : ℝ≥0 ↦ K ^ 2) (Set.Ioc 0 u) nnvolume)).mono'
                  (hH_meas.pow_const 2).aestronglyMeasurable
                  (.of_forall fun r ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _)]
                    exact sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hH_bdd r ω)))
                (integrableOn_const (by simp)) measurableSet_Ioc
                (fun r _ ↦ sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hH_bdd r ω))
          _ = K ^ 2 * (u : ℝ) := by
              rw [setIntegral_const, Measure.real, nnvolume_apply, NNReal.image_coe_Ioc,
                Real.volume_Ioc, NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal u.coe_nonneg,
                smul_eq_mul, mul_comm]
      have hnonneg : 0 ≤ hW.stochasticExp (fun s ω' ↦ 2 * H s ω') u ω :=
        (hW.stochasticExp_pos _ u ω).le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have heq2 : Z u ω ^ 2 = hW.stochasticExp (fun s ω' ↦ 2 * H s ω') u ω *
          Real.exp (itoQuadVar H u ω) := by
        have h' : hW.stochasticExp (fun s ω' ↦ 2 * H s ω') u ω *
            Real.exp (2 * (2 - 1) / 2 * itoQuadVar H u ω) = Z u ω ^ 2 := by
          simpa only [Pi.pow_apply, Real.rpow_two] using h.symm
        simpa [show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num] using h'.symm
      rw [heq2, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hqv) hnonneg
    refine ⟨hΦ_loc.isStronglyPredictable, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def]
    obtain ⟨Zpred, hZpred, hindZ⟩ :=
      hM.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
        ((hW.ae_continuous_stochasticExp hc hH_loc).mono fun _ hω ↦ hω.isLeftContinuous)
    have hZ_aem : AEStronglyMeasurable (Function.uncurry Z) ((timeMeasure T).prod P) :=
      (hZpred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr
        ((Measure.quasiMeasurePreserving_snd.ae hindZ).mono fun ⟨u, _⟩ h ↦ h u)
    have hae_le : ∀ᵐ u ∂(timeMeasure T), u ≤ T := by
      rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
    have hsq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (Function.uncurry Φ p) ^ 2)
        ((timeMeasure T).prod P) := by
      have hdom_aem : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ K ^ 2 * Function.uncurry Z p ^ 2)
          ((timeMeasure T).prod P) := (hZ_aem.pow 2).const_mul (K ^ 2)
      have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ K ^ 2 * Function.uncurry Z p ^ 2)
          ((timeMeasure T).prod P) := by
        rw [integrable_prod_iff hdom_aem]
        refine ⟨.of_forall fun u ↦ (hu_sq_int u).const_mul (K ^ 2), ?_⟩
        have hdom_int_aem : AEStronglyMeasurable
            (fun u : ℝ≥0 ↦ ∫ ω, ‖K ^ 2 * Function.uncurry Z (u, ω) ^ 2‖ ∂P) (timeMeasure T) :=
          hdom_aem.norm.integral_prod_right'
        refine Integrable.mono' (integrable_const (K ^ 2 * Real.exp (K ^ 2 * (T : ℝ))))
          hdom_int_aem (hae_le.mono fun u hu ↦ ?_)
        have hnorm_eq : (∫ ω, ‖K ^ 2 * Function.uncurry Z (u, ω) ^ 2‖ ∂P) =
            K ^ 2 * ∫ ω, Z u ω ^ 2 ∂P := by
          simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg _)),
            Function.uncurry_apply_pair, integral_const_mul]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]
        exact mul_le_mul_of_nonneg_left ((hM.2.2 u).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (sq_nonneg K)))) (sq_nonneg K)
      refine hdom.mono' (hΦ_loc.isStronglyPredictable.mono ℱ.predictable_le_prod
        |>.aestronglyMeasurable.pow 2) (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _),
        show (Function.uncurry Φ p) ^ 2 = (H p.1 p.2) ^ 2 * (Z p.1 p.2) ^ 2 by
          dsimp [Function.uncurry, Φ]; ring]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hH_bdd p.1 p.2)) (sq_nonneg _)
    exact (memLp_two_iff_integrable_sq
      (hΦ_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr hsq_int
  let D_nn : ℝ≥0 → Ω → ℝ := fun u _ ↦ D u
  have hD_pred : IsStronglyPredictable ℱ D_nn :=
    isStronglyPredictable_of_deterministic ℱ
      (hD_cont.measurable.comp
        (continuous_subtype_val : Continuous (fun u : ℝ≥0 ↦ (u : ℝ))).measurable)
  have hae_Ioc (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂(timeMeasure T).prod P, p.1 ∈ Ioc 0 T := by
    rw [timeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hDΦ_bi : BrownianIntegrable ℱ P (fun u ω' ↦ D_nn u ω' * Φ u ω') := by
    refine ⟨hD_pred.mul hΦ_bi.isStronglyPredictable, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def]
    obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD_cont.continuousOn (s := Icc (0 : ℝ) (T : ℝ)))
    refine ((hΦ_bi.memLp_timeMeasure T).const_mul (max MD 0)).mono
      ((hD_pred.mul hΦ_bi.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
      ((hae_Ioc T).mono fun p hp ↦ ?_)
    have hpT : (p.1 : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨p.1.coe_nonneg, hp.2⟩
    dsimp only [Function.uncurry, Pi.mul_apply, D_nn]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (D p.1), abs_mul (max MD 0),
      abs_of_nonneg (le_max_right MD 0)]
    exact mul_le_mul_of_nonneg_right ((hMD p.1 hpT).trans (le_max_left MD 0)) (abs_nonneg _)
  let M : ℝ≥0 → Ω → ℝ := hW.itoIntegral Φ
  have hZ_M : ∀ u : ℝ≥0, Z u =ᵐ[P] fun ω ↦ 1 + M u ω := fun u ↦ by
    filter_upwards [hZ_sde.ae_eq_eval u,
      (hW.localItoIntegral_eq_itoIntegral_indist hc hΦ_bi).ae_eq_eval u] with ω h1 h2
    simp only [Z, M, Φ, H] at h1 h2 ⊢
    rw [h1, h2]
  let grid (n k : ℕ) : ℝ≥0 := ⟨(k : ℝ) / ((n : ℝ) + 1) * (s : ℝ), by positivity⟩
  have hgrid_zero (n : ℕ) : grid n 0 = 0 := by
    ext
    change ((0 : ℕ) : ℝ) / ((n : ℝ) + 1) * (s : ℝ) = 0
    simp
  have hgrid_top (n : ℕ) : grid n (n + 1) = s := by
    ext
    change ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * (s : ℝ) = (s : ℝ)
    push_cast
    field_simp
  have hgrid_mono (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : grid n k₁ ≤ grid n k₂ := by
    change (k₁ : ℝ) / ((n : ℝ) + 1) * (s : ℝ) ≤ (k₂ : ℝ) / ((n : ℝ) + 1) * (s : ℝ)
    gcongr
  have hgrid_le_s (n k : ℕ) (hk : k ≤ n + 1) : grid n k ≤ s := by
    rw [← hgrid_top n]; exact hgrid_mono n hk
  let D_step (n : ℕ) (u : ℝ≥0) (_ : Ω) : ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      (Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun _ ↦ D (grid n k)) u
  have hD_step_pred (n : ℕ) : IsStronglyPredictable ℱ (D_step n) :=
    isStronglyPredictable_of_deterministic ℱ
      (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
        measurable_const.indicator measurableSet_Ioc)
  have hD_step_bdd (n : ℕ) : ∃ B_D : ℝ, 0 ≤ B_D ∧ ∀ (u : ℝ≥0) (ω : Ω), |D_step n u ω| ≤ B_D := by
    obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD_cont.continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
    refine ⟨max MD 0, le_max_right MD 0, fun u _ ↦ ?_⟩
    dsimp only [D_step]
    by_cases hex : ∃ k ∈ Finset.range (n + 1), u ∈ Set.Ioc (grid n k) (grid n (k + 1))
    · obtain ⟨k, hk, hku⟩ := hex
      rw [Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem hku]
        have hk_mem : (grid n k : ℝ) ∈ Icc (0 : ℝ) (s : ℝ) :=
          ⟨(grid n k).coe_nonneg, NNReal.coe_le_coe.mpr
            (hgrid_le_s n k (Nat.le_of_lt (Finset.mem_range.mp hk)))⟩
        exact (hMD _ hk_mem).trans (le_max_left MD 0)
      · intro j _ hjk
        refine Set.indicator_of_notMem (fun hju ↦ ?_) _
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact (hku.1.trans_le hju.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hlt))
        · exact (hju.1.trans_le hku.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hgt))
      · intro h; exact absurd hk h
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _, abs_zero]
      exact le_max_right MD 0
  have hstep_ito (n : ℕ) :
      hW.itoIntegral (fun u ω' ↦ D_step n u ω' * Φ u ω') s =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          D (grid n k) * (M (grid n (k + 1)) ω - M (grid n k) ω) := by
    have hdecomp : (fun u ω' ↦ D_step n u ω' * Φ u ω') =
        fun u ω' ↦ ∑ k ∈ Finset.range (n + 1),
          D (grid n k) * ((Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u) := by
      ext u ω'
      dsimp only [D_step]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hu : u ∈ Set.Ioc (grid n k) (grid n (k + 1)) <;> simp [hu]
    have hind_eq (k : ℕ) :
        (fun u ω' ↦ (Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u) =
          (fun u ω' ↦ if u ≤ grid n (k + 1) then Φ u ω' else 0) -
            (fun u ω' ↦ if u ≤ grid n k then Φ u ω' else 0) := by
      ext u ω'
      simp only [Pi.sub_apply]
      by_cases h1 : grid n k < u <;> by_cases h2 : u ≤ grid n (k + 1)
      · simp [h1, h2, not_le.mpr h1]
      · simp [h1, h2]
      · simp [h1, h2, not_lt.mp h1]
      · exact absurd ((not_le.mp h2).trans_le ((not_lt.mp h1).trans
          (hgrid_mono n (Nat.le_succ k)))) (lt_irrefl _)
    have hterm_bi (k : ℕ) : BrownianIntegrable ℱ P
        (fun u ω' ↦ D (grid n k) *
          ((Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u)) := by
      have hsub_bi : BrownianIntegrable ℱ P
          (fun u ω' ↦ (Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u) := by
        rw [hind_eq k]
        exact (hΦ_bi.ite_le_const (grid n (k + 1))).sub (hΦ_bi.ite_le_const (grid n k))
      exact hsub_bi.const_mul (D (grid n k))
    have hterm_eval (k : ℕ) (hk : k < n + 1) :
        hW.itoIntegral (fun u ω' ↦ D (grid n k) *
          ((Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u)) s =ᵐ[P]
          fun ω ↦ D (grid n k) * (M (grid n (k + 1)) ω - M (grid n k) ω) := by
      have hind_k : (fun u ω' ↦ D (grid n k) *
          ((Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u)) =
          D (grid n k) • ((fun u ω' ↦ if u ≤ grid n (k + 1) then Φ u ω' else 0) -
            (fun u ω' ↦ if u ≤ grid n k then Φ u ω' else 0)) := by
        ext u ω'
        have h1 := congrFun (congrFun (hind_eq k) u) ω'
        simp only [Pi.smul_apply, smul_eq_mul, h1]
      rw [hind_k]
      have hsub := ((hW.itoIntegral_sub_indist hc (hΦ_bi.ite_le_const (grid n (k + 1)))
        (hΦ_bi.ite_le_const (grid n k))).ae_eq_eval s)
      have hst1 := (hW.itoIntegral_indicator_Iic_indist hc hΦ_bi (grid n (k + 1))).ae_eq_eval s
      have hst2 := (hW.itoIntegral_indicator_Iic_indist hc hΦ_bi (grid n k)).ae_eq_eval s
      have hcm := (hW.itoIntegral_const_mul_indist hc
        ((hΦ_bi.ite_le_const (grid n (k + 1))).sub
          (hΦ_bi.ite_le_const (grid n k))) (D (grid n k))).ae_eq_eval s
      have hle1 : min s (grid n (k + 1)) = grid n (k + 1) :=
        min_eq_right (hgrid_le_s n (k + 1) hk)
      have hle2 : min s (grid n k) = grid n k :=
        min_eq_right (hgrid_le_s n k (Nat.le_of_lt hk))
      filter_upwards [hcm, hsub, hst1, hst2] with ω h1 h2 h3 h4
      refine h1.trans ?_
      rw [h2]
      dsimp only [Pi.sub_apply]
      rw [h3, h4, hle1, hle2]
    have hsum_ind : ∀ m ≤ n + 1,
        hW.itoIntegral (fun u ω' ↦ ∑ k ∈ Finset.range m,
          D (grid n k) *
            ((Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u)) s =ᵐ[P]
          fun ω ↦ ∑ k ∈ Finset.range m,
            D (grid n k) * (M (grid n (k + 1)) ω - M (grid n k) ω) := by
      intro m hm
      induction m with
      | zero =>
        have hz0 : hW.itoIntegral (fun _ _ ↦ (0 : ℝ)) s =ᵐ[P] fun _ ↦ (0 : ℝ) :=
          (hW.itoIntegral_zero_indist hc).ae_eq_eval s
        simpa using hz0
      | succ m ih =>
        have hbi_all (j : ℕ) : BrownianIntegrable ℱ P (fun u ω' ↦ ∑ k ∈ Finset.range j,
            D (grid n k) *
              ((Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u)) := by
          induction j with
          | zero =>
            simpa using (brownianIntegrable_const_iff (P := P)).mpr
              ⟨stronglyMeasurable_const, memLp_const 0⟩
          | succ j ihm =>
            simpa [Finset.sum_range_succ] using ihm.add (hterm_bi j)
        have hadd := (hW.itoIntegral_add_indist hc (hbi_all m) (hterm_bi m)).ae_eq_eval s
        filter_upwards [ih (Nat.le_of_succ_le hm), hterm_eval m hm, hadd] with ω h1 h2 h3
        simp only [Finset.sum_range_succ]
        change hW.itoIntegral ((fun u ω' ↦ ∑ k ∈ Finset.range m,
          D (grid n k) * ((Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun r ↦ Φ r ω') u)) +
          fun u ω' ↦ D (grid n m) *
            ((Set.Ioc (grid n m) (grid n (m + 1))).indicator (fun r ↦ Φ r ω') u)) s ω =
          (∑ k ∈ Finset.range m, D (grid n k) * (M (grid n (k + 1)) ω - M (grid n k) ω)) +
            D (grid n m) * (M (grid n (m + 1)) ω - M (grid n m) ω)
        rw [h3]
        dsimp only [Pi.add_apply]
        rw [h1, h2]
    rw [hdecomp]
    exact hsum_ind (n + 1) le_rfl
  have hL2_ito : Tendsto (fun n ↦ eLpNorm
      (hW.itoIntegral (fun u ω' ↦ D_step n u ω' * Φ u ω') s -
        hW.itoIntegral (fun u ω' ↦ D_nn u ω' * Φ u ω') s) 2 P) atTop (𝓝 0) := by
    have hunif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ∈ Ioc (0 : ℝ≥0) s, ∀ ω : Ω,
        |D_step n u ω - D u| ≤ ε := by
      intro ε hε
      have huc : UniformContinuousOn D (Icc (0 : ℝ) (s : ℝ)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hD_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((s : ℝ) / δ)
      refine ⟨N₀, fun n hn u hu ω ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmesh : (s : ℝ) / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : (s : ℝ) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
        have h2 : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (hn.trans (Nat.le_succ n))
        nlinarith
      let m : ℕ := ⌈((n : ℝ) + 1) * (u : ℝ) / (s : ℝ)⌉₊
      have hs_pos : (0 : ℝ) < (s : ℝ) :=
        lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hu.1) (NNReal.coe_le_coe.mpr hu.2)
      have hx_pos : 0 < ((n : ℝ) + 1) * (u : ℝ) / (s : ℝ) := div_pos (mul_pos hn_pos hu.1) hs_pos
      have hx_le : ((n : ℝ) + 1) * (u : ℝ) / (s : ℝ) ≤ (n : ℝ) + 1 := by
        rw [div_le_iff₀ hs_pos]; nlinarith [NNReal.coe_le_coe.mpr hu.2]
      have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hx_pos
      have hm_le : m ≤ n + 1 := Nat.ceil_le.mpr (by exact_mod_cast hx_le)
      let k : ℕ := m - 1
      have hk_range : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hgrid_coe (j : ℕ) : (grid n j : ℝ) = (j : ℝ) / ((n : ℝ) + 1) * (s : ℝ) := rfl
      have hku_mem : u ∈ Set.Ioc (grid n k) (grid n (k + 1)) := by
        constructor
        · rw [← NNReal.coe_lt_coe, hgrid_coe k, div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
          have hlt : (k : ℝ) < ((n : ℝ) + 1) * (u : ℝ) / (s : ℝ) :=
            Nat.lt_ceil.mp (show k < m by omega)
          have hlt' := (lt_div_iff₀ hs_pos).mp hlt
          linarith
        · rw [← NNReal.coe_le_coe, hkm, hgrid_coe m, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
          have hle : ((n : ℝ) + 1) * (u : ℝ) / (s : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
          have hle' := (div_le_iff₀ hs_pos).mp hle
          linarith
      have hD_step_val : D_step n u ω = D (grid n k) := by
        dsimp only [D_step]
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem (fun hju ↦ ?_) _)
          (fun h ↦ absurd hk_range h)]
        · exact Set.indicator_of_mem hku_mem _
        · rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact (hku_mem.1.trans_le hju.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hlt))
          · exact (hju.1.trans_le hku_mem.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hgt))
      rw [hD_step_val, ← Real.dist_eq]
      refine (hδ_prop (grid n k) ⟨(grid n k).coe_nonneg, NNReal.coe_le_coe.mpr
        (hgrid_le_s n k (by omega))⟩ (u : ℝ) ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr hu.2⟩ ?_).le
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hku_mem.1.le))]
      have hdiff : (u : ℝ) - (grid n k : ℝ) ≤ (grid n (k + 1) : ℝ) - (grid n k : ℝ) :=
        sub_le_sub_right (NNReal.coe_le_coe.mpr hku_mem.2) _
      have hgrid_step : (grid n (k + 1) : ℝ) - (grid n k : ℝ) = (s : ℝ) / ((n : ℝ) + 1) := by
        rw [hgrid_coe (k + 1), hgrid_coe k]; push_cast; ring
      linarith
    have hs_bi (n : ℕ) : BrownianIntegrable ℱ P (fun u ω' ↦ D_step n u ω' * Φ u ω') := by
      obtain ⟨B_D, hBD0, hBD⟩ := hD_step_bdd n
      refine ⟨(hD_step_pred n).mul hΦ_bi.isStronglyPredictable, fun T ↦ ?_⟩
      rw [NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def]
      have hsm : StronglyMeasurable (Function.uncurry fun u ω' ↦ D_step n u ω' * Φ u ω') :=
        ((hD_step_pred n).mul hΦ_bi.isStronglyPredictable).mono ℱ.predictable_le_prod
      have hbase : MemLp (fun p : ℝ≥0 × Ω ↦ B_D * Function.uncurry Φ p) 2
          ((timeMeasure T).prod P) :=
        (hΦ_bi.memLp_timeMeasure T).const_mul B_D
      exact hbase.mono hsm.aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only [Function.uncurry, Pi.mul_apply]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (D_step n p.1 p.2), abs_mul B_D,
          abs_of_nonneg hBD0]
        exact mul_le_mul_of_nonneg_right (hBD p.1 p.2) (abs_nonneg _))
    have hzero_lim : Tendsto (fun n ↦ eLpNorm
        (fun p : ℝ≥0 × Ω ↦ D_step n p.1 p.2 * Φ p.1 p.2 - D_nn p.1 p.2 * Φ p.1 p.2) 2
          ((timeMeasure s).prod P)) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      rcases eq_top_or_lt_top ε with rfl | hε_lt
      · exact ⟨0, fun _ _ ↦ le_top⟩
      · let εr : ℝ := ε.toReal
        have hεr : 0 < εr := ENNReal.toReal_pos hε.ne' hε_lt.ne
        have hφ_norm := (hΦ_bi.memLp_timeMeasure s).eLpNorm_ne_top
        let Cφ : ℝ := (eLpNorm (Function.uncurry Φ) 2 ((timeMeasure s).prod P)).toReal
        obtain ⟨N₀, hN₀⟩ := hunif (εr / (2 * (Cφ + 1))) (by positivity)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        have hle_eLp : eLpNorm (fun p : ℝ≥0 × Ω ↦ D_step n p.1 p.2 * Φ p.1 p.2 -
            D_nn p.1 p.2 * Φ p.1 p.2) 2 ((timeMeasure s).prod P) ≤
            ENNReal.ofReal (εr / (2 * (Cφ + 1))) *
              eLpNorm (Function.uncurry Φ) 2 ((timeMeasure s).prod P) := by
          have hconst_le : eLpNorm ((εr / (2 * (Cφ + 1))) • Function.uncurry Φ) 2
              ((timeMeasure s).prod P) ≤
              ENNReal.ofReal (εr / (2 * (Cφ + 1))) *
                eLpNorm (Function.uncurry Φ) 2 ((timeMeasure s).prod P) := by
            rw [← Real.eNorm_eq_ofReal (by positivity)]
            exact eLpNorm_const_smul_le
          have hdiff_aem : AEStronglyMeasurable
              (fun p : ℝ≥0 × Ω ↦ D_step n p.1 p.2 * Φ p.1 p.2 - D_nn p.1 p.2 * Φ p.1 p.2)
              ((timeMeasure s).prod P) :=
            (((hs_bi n).sub hDΦ_bi).memLp_timeMeasure s).aestronglyMeasurable
          have hmono : eLpNorm (fun p : ℝ≥0 × Ω ↦ D_step n p.1 p.2 * Φ p.1 p.2 -
              D_nn p.1 p.2 * Φ p.1 p.2) 2 ((timeMeasure s).prod P) ≤
              eLpNorm ((εr / (2 * (Cφ + 1))) • Function.uncurry Φ) 2 ((timeMeasure s).prod P) :=
            eLpNorm_mono_ae hdiff_aem ((hae_Ioc s).mono fun p hp ↦ by
              have hsub : D_step n p.1 p.2 * Φ p.1 p.2 - D_nn p.1 p.2 * Φ p.1 p.2 =
                  (D_step n p.1 p.2 - D p.1) * Φ p.1 p.2 := by dsimp [D_nn]; ring
              rw [hsub, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_mul (D_step n p.1 p.2 - D p.1), abs_mul (εr / (2 * (Cφ + 1))),
                abs_of_nonneg (div_nonneg hεr.le (by positivity))]
              exact mul_le_mul_of_nonneg_right (hN₀ n hn p.1 hp p.2) (abs_nonneg _))
          exact hmono.trans hconst_le
        have htoReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_norm) hle_eLp
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
        have hlt : εr / (2 * (Cφ + 1)) * Cφ ≤ εr := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [ENNReal.toReal_nonneg
            (a := eLpNorm (Function.uncurry Φ) 2 ((timeMeasure s).prod P))]
        calc eLpNorm (fun p : ℝ≥0 × Ω ↦ D_step n p.1 p.2 * Φ p.1 p.2 - D_nn p.1 p.2 * Φ p.1 p.2) 2
              ((timeMeasure s).prod P)
            ≤ ENNReal.ofReal εr :=
              (ENNReal.ofReal_le_ofReal (htoReal.trans hlt)).trans'
                (ENNReal.ofReal_toReal (ne_top_of_le_ne_top
                  (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_norm) hle_eLp)).ge
          _ = ε := ENNReal.ofReal_toReal hε_lt.ne
    refine hzero_lim.congr fun n ↦ ?_
    have hdiff_bi : BrownianIntegrable ℱ P
        (fun u ω' ↦ D_step n u ω' * Φ u ω' - D_nn u ω' * Φ u ω') :=
      (hs_bi n).sub hDΦ_bi
    have hsub_ae : hW.itoIntegral (fun u ω' ↦ D_step n u ω' * Φ u ω' - D_nn u ω' * Φ u ω') s =ᵐ[P]
        hW.itoIntegral (fun u ω' ↦ D_step n u ω' * Φ u ω') s -
          hW.itoIntegral (fun u ω' ↦ D_nn u ω' * Φ u ω') s :=
      (hW.itoIntegral_sub_indist hc (hs_bi n) hDΦ_bi).ae_eq_eval s
    rw [← eLpNorm_congr_ae hsub_ae, hW.eLpNorm_itoIntegral_eq hc hdiff_bi]
    rfl
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2_ito).exists_seq_tendsto_ae
  let Z_plus (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      (Set.Ioc (grid n k : ℝ) (grid n (k + 1) : ℝ)).indicator (fun _ ↦ Z (grid n (k + 1)) ω) u
  have hsum1_eq (n : ℕ) (ω : Ω) :
      (∑ k ∈ Finset.range (n + 1), (D (grid n (k + 1)) - D (grid n k)) * Z (grid n (k + 1)) ω) =
        ∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z_plus n u ω := by
    obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD_cont.continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
    have hbD_int : IntervalIntegrable (fun u ↦ b u * D u) volume (0 : ℝ) (s : ℝ) :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀ * max MD 0))
        (hb_meas.aestronglyMeasurable.mul hD_cont.aestronglyMeasurable)
        (by
          change ∀ᵐ u ∂volume.restrict (uIoc (0 : ℝ) (s : ℝ)), ‖b u * D u‖ ≤ K₀ * max MD 0
          rw [ae_restrict_iff' measurableSet_uIoc]
          refine .of_forall fun u hu ↦ ?_
          rw [uIoc_of_le s.coe_nonneg] at hu
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb_bdd u) ((hMD u ⟨hu.1.le, hu.2⟩).trans (le_max_left MD 0))
            (abs_nonneg _) hK₀0)
    have hD_diff (k : ℕ) (hk : k < n + 1) :
        D (grid n (k + 1)) - D (grid n k) =
          ∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ), b u * D u := by
      have hk1_le : (grid n (k + 1) : ℝ) ≤ (s : ℝ) :=
        NNReal.coe_le_coe.mpr (hgrid_le_s n (k + 1) hk)
      have hk_le : (grid n k : ℝ) ≤ (s : ℝ) :=
        NNReal.coe_le_coe.mpr (hgrid_le_s n k (Nat.le_of_lt hk))
      have h1 := hD_int_eq (grid n (k + 1)) ⟨(grid n (k + 1)).coe_nonneg, hk1_le⟩
      have h2 := hD_int_eq (grid n k) ⟨(grid n k).coe_nonneg, hk_le⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hbD_int.mono_set (by
          rw [uIcc_of_le (grid n k).coe_nonneg, uIcc_of_le s.coe_nonneg]
          exact Icc_subset_Icc le_rfl hk_le))
        (hbD_int.mono_set (by
          rw [uIcc_of_le (NNReal.coe_le_coe.mpr (hgrid_mono n (Nat.le_succ k))),
            uIcc_of_le s.coe_nonneg]
          exact Icc_subset_Icc (grid n k).coe_nonneg hk1_le))
      linarith
    have hsplit_sum : ∀ m ≤ n + 1,
        (∑ k ∈ Finset.range m, ∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
          b u * D u * Z (grid n (k + 1)) ω) =
        ∫ u in (0 : ℝ)..(grid n m : ℝ), b u * D u * Z_plus n u ω := by
      intro m hm
      induction m with
      | zero => simp [hgrid_zero n]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
        have h_ivl : (∫ u in (grid n m : ℝ)..(grid n (m + 1) : ℝ),
            b u * D u * Z (grid n (m + 1)) ω) =
            ∫ u in (grid n m : ℝ)..(grid n (m + 1) : ℝ), b u * D u * Z_plus n u ω := by
          have hgm := NNReal.coe_le_coe.mpr (hgrid_mono n (Nat.le_succ m))
          rw [intervalIntegral.integral_of_le hgm, intervalIntegral.integral_of_le hgm]
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          have hZp : Z_plus n u ω = Z (grid n (m + 1)) ω := by
            dsimp only [Z_plus]
            rw [Finset.sum_eq_single m (fun j _ hjm ↦ Set.indicator_of_notMem (fun hju ↦ ?_) _)
              (fun h ↦ absurd (Finset.mem_range.mpr hm) h)]
            · exact Set.indicator_of_mem hu _
            · rcases lt_or_gt_of_ne hjm with hlt | hgt
              · exact (hu.1.trans_le hju.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hlt))
              · exact (hju.1.trans_le hu.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hgt))
          rw [hZp]
        let MZ : ℝ := ∑ k ∈ Finset.range (n + 1), |Z (grid n (k + 1)) ω|
        have hMZ (u : ℝ) : |Z_plus n u ω| ≤ MZ := by
          dsimp only [Z_plus, MZ]
          calc |∑ k ∈ Finset.range (n + 1),
                  (Set.Ioc (grid n k : ℝ) (grid n (k + 1) : ℝ)).indicator
                    (fun _ ↦ Z (grid n (k + 1)) ω) u|
              ≤ ∑ k ∈ Finset.range (n + 1),
                  |(Set.Ioc (grid n k : ℝ) (grid n (k + 1) : ℝ)).indicator
                    (fun _ ↦ Z (grid n (k + 1)) ω) u| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (n + 1), |Z (grid n (k + 1)) ω| :=
                Finset.sum_le_sum fun k _ ↦ by
                  by_cases hku : u ∈ Set.Ioc (grid n k : ℝ) (grid n (k + 1) : ℝ) <;> simp [hku]
        have hZp_meas : Measurable (fun u ↦ Z_plus n u ω) :=
          Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
            measurable_const.indicator measurableSet_Ioc
        have h_all : IntervalIntegrable (fun u ↦ b u * D u * Z_plus n u ω) volume (0 : ℝ) (s : ℝ) :=
          IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀ * max MD 0 * MZ))
            ((hb_meas.mul hD_cont.measurable).mul hZp_meas).aestronglyMeasurable
            (by
              change ∀ᵐ u ∂volume.restrict (uIoc (0 : ℝ) (s : ℝ)),
                ‖b u * D u * Z_plus n u ω‖ ≤ K₀ * max MD 0 * MZ
              rw [ae_restrict_iff' measurableSet_uIoc]
              refine .of_forall fun u hu ↦ ?_
              rw [uIoc_of_le s.coe_nonneg] at hu
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hb_bdd u) ((hMD u ⟨hu.1.le, hu.2⟩).trans
                (le_max_left MD 0)) (abs_nonneg _) hK₀0) (hMZ u) (abs_nonneg _)
                (mul_nonneg hK₀0 (le_max_right MD 0)))
        have hm_le : (grid n m : ℝ) ≤ (s : ℝ) :=
          NNReal.coe_le_coe.mpr (hgrid_le_s n m (Nat.le_of_succ_le hm))
        have hm1_le : (grid n (m + 1) : ℝ) ≤ (s : ℝ) :=
          NNReal.coe_le_coe.mpr (hgrid_le_s n (m + 1) hm)
        rw [h_ivl, intervalIntegral.integral_add_adjacent_intervals
          (h_all.mono_set (by
            rw [uIcc_of_le (grid n m).coe_nonneg, uIcc_of_le s.coe_nonneg]
            exact Icc_subset_Icc le_rfl hm_le))
          (h_all.mono_set (by
            rw [uIcc_of_le (NNReal.coe_le_coe.mpr (hgrid_mono n (Nat.le_succ m))),
              uIcc_of_le s.coe_nonneg]
            exact Icc_subset_Icc (grid n m).coe_nonneg hm1_le))]
    have hfin := hsplit_sum (n + 1) le_rfl
    rw [hgrid_top n] at hfin
    rw [← hfin]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hD_diff k (Finset.mem_range.mp hk), intervalIntegral.integral_mul_const]
  have hsum1_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z_plus n u ω) atTop
        (𝓝 (∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z u.toNNReal ω)) := by
    obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD_cont.continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
    filter_upwards [hW.ae_continuous_stochasticExp hc hH_loc] with ω hZ_cont
    obtain ⟨MZ, hMZ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hZ_cont.comp continuous_real_toNNReal).continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
    rw [intervalIntegral.integral_of_le s.coe_nonneg]
    simp_rw [intervalIntegral.integral_of_le s.coe_nonneg]
    have hdom : IntegrableOn (fun _ : ℝ ↦ K₀ * max MD 0 * max MZ 0) (Ioc (0 : ℝ) (s : ℝ)) volume :=
      integrableOn_const (by simp)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K₀ * max MD 0 * max MZ 0)
      (fun n ↦ (((hb_meas.mul hD_cont.measurable).mul
        (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
          measurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable).restrict)
      hdom (fun n ↦ ?_) ?_
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun u hu ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hZp_le : |Z_plus n u ω| ≤ max MZ 0 := by
        dsimp only [Z_plus]
        by_cases hex : ∃ k ∈ Finset.range (n + 1),
            u ∈ Set.Ioc (grid n k : ℝ) (grid n (k + 1) : ℝ)
        · obtain ⟨k, hk, hku⟩ := hex
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem (fun hju ↦ ?_) _)
            (fun h ↦ absurd hk h)]
          · rw [Set.indicator_of_mem hku]
            have hk_mem : (grid n (k + 1) : ℝ) ∈ Icc (0 : ℝ) (s : ℝ) :=
              ⟨(grid n (k + 1)).coe_nonneg,
                NNReal.coe_le_coe.mpr (hgrid_le_s n (k + 1) (Finset.mem_range.mp hk))⟩
            simpa only [Function.comp_apply, Real.toNNReal_coe, Real.norm_eq_abs] using
              (hMZ _ hk_mem).trans (le_max_left MZ 0)
          · rcases lt_or_gt_of_ne hjk with hlt | hgt
            · exact (hku.1.trans_le hju.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hlt))
            · exact (hju.1.trans_le hku.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hgt))
        · push Not at hex
          rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _, abs_zero]
          exact le_max_right MZ 0
      exact mul_le_mul (mul_le_mul (hb_bdd u) ((hMD u ⟨hu.1.le, hu.2⟩).trans (le_max_left MD 0))
        (abs_nonneg _) hK₀0) hZp_le (abs_nonneg _) (mul_nonneg hK₀0 (le_max_right MD 0))
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun u hu ↦ ?_
      refine tendsto_const_nhds.mul ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous
        ((hZ_cont.comp continuous_real_toNNReal).continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((s : ℝ) / δ)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hu.1 hu.2
      have hmesh : (s : ℝ) / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : (s : ℝ) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
        have h2 : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (hn.trans (Nat.le_succ n))
        nlinarith
      let m : ℕ := ⌈((n : ℝ) + 1) * u / (s : ℝ)⌉₊
      have hx_pos : 0 < ((n : ℝ) + 1) * u / (s : ℝ) := div_pos (mul_pos hn_pos hu.1) hs_pos
      have hx_le : ((n : ℝ) + 1) * u / (s : ℝ) ≤ (n : ℝ) + 1 := by
        rw [div_le_iff₀ hs_pos]; nlinarith [hu.2]
      have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hx_pos
      have hm_le : m ≤ n + 1 := Nat.ceil_le.mpr (by exact_mod_cast hx_le)
      let k : ℕ := m - 1
      have hk_range : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hku_mem : u ∈ Set.Ioc (grid n k : ℝ) (grid n (k + 1) : ℝ) := by
        constructor
        · change (k : ℝ) / ((n : ℝ) + 1) * (s : ℝ) < u
          rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
          have hlt : (k : ℝ) < ((n : ℝ) + 1) * u / (s : ℝ) :=
            Nat.lt_ceil.mp (show k < m by omega)
          have hlt' := (lt_div_iff₀ hs_pos).mp hlt
          linarith
        · change u ≤ ((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * (s : ℝ)
          rw [hkm, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
          have hle : ((n : ℝ) + 1) * u / (s : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
          have hle' := (div_le_iff₀ hs_pos).mp hle
          linarith
      have hZp_val : Z_plus n u ω = Z (grid n (k + 1)) ω := by
        dsimp only [Z_plus]
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem (fun hju ↦ ?_) _)
          (fun h ↦ absurd hk_range h)]
        · exact Set.indicator_of_mem hku_mem _
        · rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact (hku_mem.1.trans_le hju.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hlt))
          · exact (hju.1.trans_le hku_mem.2).not_ge (hgrid_mono n (Nat.succ_le_of_lt hgt))
      rw [hZp_val]
      have hcoe_grid : ((grid n (k + 1) : ℝ)).toNNReal = grid n (k + 1) := by
        simp only [Real.toNNReal_coe]
      rw [← hcoe_grid]
      refine hδ_prop (grid n (k + 1) : ℝ) ⟨(grid n (k + 1)).coe_nonneg,
        NNReal.coe_le_coe.mpr (hgrid_le_s n (k + 1) (by omega))⟩
        u ⟨hu.1.le, hu.2⟩ ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hku_mem.2)]
      have hdiff : (grid n (k + 1) : ℝ) - u ≤ (grid n (k + 1) : ℝ) - (grid n k : ℝ) :=
        sub_le_sub_left hku_mem.1.le _
      have hgrid_step : (grid n (k + 1) : ℝ) - (grid n k : ℝ) = (s : ℝ) / ((n : ℝ) + 1) := by
        change ((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * (s : ℝ) -
          (k : ℝ) / ((n : ℝ) + 1) * (s : ℝ) = (s : ℝ) / ((n : ℝ) + 1)
        push_cast; field_simp; ring
      linarith
  have hloc_eq := (hW.localItoIntegral_eq_itoIntegral_indist hc hDΦ_bi).ae_eq_eval s
  have hZ_grid_ae : ∀ᵐ ω ∂P, ∀ n k, Z (grid n k) ω = 1 + M (grid n k) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hZ_M (grid n k)
  have hbi_out : BrownianIntegrable ℱ P
      (fun u ω' ↦ shiftedVolatilityProcess mkt π t₀ u ω' *
        wealthProcess hW mkt π c t₀ x u ω') := by
    have heq_fn :
        (fun u ω' ↦ shiftedVolatilityProcess mkt π t₀ u ω' * wealthProcess hW mkt π c t₀ x u ω') =
          fun u ω' ↦ D_nn u ω' * Φ u ω' := by
      ext u ω'; dsimp only [D_nn, Φ, D, Z, H]; rw [wealthProcess_def]; ring
    rw [heq_fn]
    exact hDΦ_bi
  refine ⟨?_, hbi_out⟩
  filter_upwards [hZ_0, hZ_M s, hsum1_lim, hψ_ae, hloc_eq, hZ_grid_ae,
    ae_all_iff.mpr fun n ↦ hstep_ito n, hW.ae_continuous_stochasticExp hc hH_loc]
    with ω hZ0 hZs hlim1 hlim2 hloc hZg hst hZ_cont
  have hD0 : D 0 = x := by simp [D]
  have htel (n : ℕ) :
      D (s : ℝ) * Z s ω - D 0 * Z 0 ω =
        (∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z_plus n u ω) +
          hW.itoIntegral (fun u ω' ↦ D_step n u ω' * Φ u ω') s ω := by
    rw [← hsum1_eq n ω, hst n, ← Finset.sum_add_distrib]
    have hterm (k : ℕ) :
        (D (grid n (k + 1)) - D (grid n k)) * Z (grid n (k + 1)) ω +
          D (grid n k) * (M (grid n (k + 1)) ω - M (grid n k) ω) =
        D (grid n (k + 1)) * Z (grid n (k + 1)) ω - D (grid n k) * Z (grid n k) ω := by
      rw [hZg n (k + 1), hZg n k]; ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k ↦ D (grid n k) * Z (grid n k) ω) (n + 1),
      hgrid_top n, hgrid_zero n, NNReal.coe_zero]
  have hlim_sub : Tendsto (fun n ↦
      (∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z_plus (ψ n) u ω) +
        hW.itoIntegral (fun u ω' ↦ D_step (ψ n) u ω' * Φ u ω') s ω) atTop
      (𝓝 ((∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z u.toNNReal ω) +
        hW.itoIntegral (fun u ω' ↦ D_nn u ω' * Φ u ω') s ω)) :=
    (hlim1.comp hψ_mono.tendsto_atTop).add hlim2
  have hlim_const : Tendsto (fun n ↦
      (∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z_plus (ψ n) u ω) +
        hW.itoIntegral (fun u ω' ↦ D_step (ψ n) u ω' * Φ u ω') s ω) atTop
      (𝓝 (D (s : ℝ) * Z s ω - D 0 * Z 0 ω)) := by
    simpa only [← htel] using tendsto_const_nhds
  have hid := tendsto_nhds_unique hlim_const hlim_sub
  rw [hD0, hZ0, Pi.one_apply, mul_one] at hid
  have hdrift_split :
      (∫ u in (0 : ℝ)..(s : ℝ), b u * D u * Z u.toNNReal ω) =
        ∫ u in (t₀ : ℝ)..(s : ℝ),
          portfolioDrift mkt π c u.toNNReal * wealthProcess hW mkt π c t₀ x u.toNNReal ω := by
    obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD_cont.continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
    obtain ⟨MZ, hMZ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hZ_cont.comp continuous_real_toNNReal).continuousOn (s := Icc (0 : ℝ) (s : ℝ)))
    have h_all : IntervalIntegrable (fun u : ℝ ↦ b u * D u * Z u.toNNReal ω)
        volume (0 : ℝ) (s : ℝ) :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀ * max MD 0 * max MZ 0))
        ((hb_meas.mul hD_cont.measurable).mul
          ((hZ_cont.comp continuous_real_toNNReal).measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_uIoc).mono fun u hu ↦ by
          rw [uIoc_of_le s.coe_nonneg] at hu
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hZu_le : |Z u.toNNReal ω| ≤ max MZ 0 := by
            simpa only [Function.comp_apply, Real.norm_eq_abs] using
              (hMZ u ⟨hu.1.le, hu.2⟩).trans (le_max_left MZ 0)
          exact mul_le_mul (mul_le_mul (hb_bdd u) ((hMD u ⟨hu.1.le, hu.2⟩).trans
            (le_max_left MD 0)) (abs_nonneg _) hK₀0) hZu_le (abs_nonneg _)
            (mul_nonneg hK₀0 (le_max_right MD 0)))
    have hzero : (∫ u in (0 : ℝ)..(t₀ : ℝ), b u * D u * Z u.toNNReal ω) = 0 := by
      rw [intervalIntegral.integral_of_le t₀.coe_nonneg]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hle : u.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr hu.2
      dsimp only [b]
      simp [shiftedDriftRate_def, not_lt.mpr hle]
    have h_left : IntervalIntegrable (fun u : ℝ ↦ b u * D u * Z u.toNNReal ω)
        volume (0 : ℝ) (t₀ : ℝ) :=
      h_all.mono_set (by
        rw [uIcc_of_le t₀.coe_nonneg, uIcc_of_le s.coe_nonneg]
        exact Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr hts))
    have h_right : IntervalIntegrable (fun u : ℝ ↦ b u * D u * Z u.toNNReal ω)
        volume (t₀ : ℝ) (s : ℝ) :=
      h_all.mono_set (by
        rw [uIcc_of_le (NNReal.coe_le_coe.mpr hts), uIcc_of_le s.coe_nonneg]
        exact Icc_subset_Icc t₀.coe_nonneg le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h_left h_right,
      hzero, zero_add]
    refine intervalIntegral.integral_congr_ae ?_
    refine .of_forall fun u hu ↦ ?_
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hu
    have hgt : t₀ < u.toNNReal := (Real.lt_toNNReal_iff_coe_lt).mpr hu.1
    have hleT : u.toNNReal ≤ mkt.T :=
      Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (NNReal.coe_le_coe.mpr hsT))
    have hu_nn : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (t₀.coe_nonneg.trans hu.1.le)
    dsimp only [b, D, Z]
    simp only [shiftedDriftRate_def, wealthProcess_def, hgt, hleT, and_self, ↓reduceIte, hu_nn]
    ring
  have hito_eq : hW.itoIntegral (fun u ω' ↦ D_nn u ω' * Φ u ω') s ω =
      hW.localItoIntegral (fun u ω' ↦ shiftedVolatilityProcess mkt π t₀ u ω' *
        wealthProcess hW mkt π c t₀ x u ω') s ω := by
    rw [← hloc]
    congr 1
    ext u ω'
    dsimp only [D_nn, Φ, D, Z, H]
    rw [wealthProcess_def]
    ring
  change D (s : ℝ) * Z s ω = _
  rw [← hdrift_split, ← hito_eq]
  linarith

/-- **Coalition wealth SDE (eq. (2.1))**: for `t₀ ≤ s ≤ T`,
`X = wealthProcess hW mkt π c t₀ x` satisfies
`X(s) = x + ∫_{t₀}^s [ν + (μ - ν) ∑_i π_i(r) - ∑_i c_i(r)] X(r) dr +
∫_{t₀}^s σ ∑_i π_i(r) X(r) dW(r)` almost surely under `P`. -/
theorem wealthProcess_satisfies_sde {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c)
    {t₀ s : ℝ≥0} (hts : t₀ ≤ s) (hsT : s ≤ mkt.T) (x : ℝ) :
    (fun ω ↦ wealthProcess hW mkt π c t₀ x s ω) =ᵐ[P]
      fun ω ↦ x +
        (∫ r in (t₀ : ℝ)..(s : ℝ),
          portfolioDrift mkt π c r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) +
        hW.localItoIntegral
          (fun u ω' ↦ shiftedVolatilityProcess mkt π t₀ u ω' *
            wealthProcess hW mkt π c t₀ x u ω') s ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨π', c', B, hB0, hadm', hbdd', hae⟩ :=
    exists_pointwise_bdd_rep_of_isAdmissibleStrategy hadm
  have hae_sym : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (mkt.T : ℝ))), ∀ i : Fin N,
      π i s.toNNReal = π' i s.toNNReal ∧ c i s.toNNReal = c' i s.toNNReal :=
    hae.mono fun _ h i ↦ ⟨(h i).1.symm, (h i).2.symm⟩
  obtain ⟨hsde', hbi'⟩ :=
    wealthProcess_satisfies_sde_aux hW hc mkt hadm' hB0 hbdd' hts hsT x
  have hind := wealthProcess_indist_of_ae_eq hW hc mkt hadm hadm' hae_sym t₀ x
  let G : ℝ≥0 → Ω → ℝ := fun u ω' ↦
    shiftedVolatilityProcess mkt π t₀ u ω' * wealthProcess hW mkt π c t₀ x u ω'
  have hG_pred : IsStronglyPredictable ℱ G := by
    have hH_pred := isStronglyPredictable_shiftedVolatilityProcess (Ω := Ω) ℱ mkt hadm t₀
    obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
    have hK₀_all : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
        |portfolioDrift mkt π c r.toNNReal| ≤ K₀ ∧
        |portfolioVolatility mkt π r.toNNReal| ≤ K₀ :=
      (ae_restrict_iff' measurableSet_Icc).mp hK₀
    let b : ℝ → ℝ := fun r ↦ shiftedDriftRate mkt π c t₀ r.toNNReal
    have hb_meas : Measurable b :=
      Measurable.ite
        (((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T))).preimage
          continuous_real_toNNReal.measurable)
        ((measurable_portfolioDrift mkt hadm).comp continuous_real_toNNReal.measurable)
        measurable_const
    have hb_int (a₁ a₂ : ℝ) : IntervalIntegrable b volume a₁ a₂ := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
        hb_meas.aestronglyMeasurable (ae_restrict_of_ae (hK₀_all.mono fun r hr ↦ ?_))
      dsimp only [b]
      rw [shiftedDriftRate_def]
      split_ifs with h
      · have hr0 : 0 ≤ r := by
          by_contra hlt
          have h0 : r.toNNReal = 0 := Real.toNNReal_of_nonpos (not_le.mp hlt).le
          exact not_lt.mpr (h0 ▸ (by positivity : (0 : ℝ≥0) ≤ t₀)) h.1
        exact (hr ⟨hr0, (Real.coe_toNNReal r hr0) ▸ NNReal.coe_le_coe.mpr h.2⟩).1
      · simpa using hK₀0
    have hD_cont : Continuous (fun r : ℝ ↦ x * Real.exp (∫ u in (0 : ℝ)..r, b u)) := by
      have hp_all : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, b u) := by
        rw [continuous_iff_continuousAt]
        intro r
        have hle_r : -(|r| + 1) ≤ |r| + 1 := by linarith [abs_nonneg r]
        have hint_on : IntegrableOn b (uIcc (-(|r| + 1)) (|r| + 1)) volume := by
          rw [Set.uIcc_of_le hle_r]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle_r).mp
            (hb_int (-(|r| + 1)) (|r| + 1))
        have h_ivl := intervalIntegral.continuousOn_primitive_interval hint_on
        rw [Set.uIcc_of_le hle_r] at h_ivl
        have hcat : ContinuousAt (fun z ↦ (∫ u in (0 : ℝ)..(-(|r| + 1)), b u) +
            ∫ u in -(|r| + 1)..z, b u) r :=
          continuousAt_const.add (h_ivl.continuousAt
            (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
              (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])))
        refine hcat.congr (Filter.Eventually.mono
          (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
            (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])) fun y _ ↦ ?_)
        exact intervalIntegral.integral_add_adjacent_intervals
          (hb_int 0 (-(|r| + 1))) (hb_int (-(|r| + 1)) y)
      exact continuous_const.mul (Real.continuous_exp.comp hp_all)
    have hD_pred := isStronglyPredictable_of_deterministic ℱ
      (hD_cont.measurable.comp
        (continuous_subtype_val : Continuous (fun u : ℝ≥0 ↦ (u : ℝ))).measurable)
    exact hH_pred.mul (hD_pred.mul (hW.isStronglyPredictable_stochasticExp hH_pred))
  have hae_nn : ∀ᵐ u ∂nnvolume, u ≤ mkt.T → ∀ i : Fin N,
      π' i u = π i u ∧ c' i u = c i u := ae_nnvolume_of_ae_restrict_Icc hae
  have hI_eq := hW.localItoIntegral_congr_indist hc hbi'.locallyBrownianIntegrable hG_pred
    (fun T ↦ by
      filter_upwards [hind] with ω hω
      refine ae_mono Measure.restrict_le_self (hae_nn.mono fun u hu ↦ ?_)
      dsimp only [G]
      rw [hω u]
      have hH_eq : shiftedVolatilityProcess mkt π' t₀ u ω =
          shiftedVolatilityProcess mkt π t₀ u ω := by
        rw [shiftedVolatilityProcess_def, shiftedVolatilityProcess_def]
        split_ifs with h
        · simp only [portfolioVolatility_def]
          rw [Finset.sum_congr rfl fun i _ ↦ (hu h.2 i).1]
        · rfl
      rw [hH_eq])
  have hae_vol : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) → ∀ i : Fin N,
      π i r.toNNReal = π' i r.toNNReal ∧ c i r.toNNReal = c' i r.toNNReal :=
    (ae_restrict_iff' measurableSet_Icc).mp hae_sym
  filter_upwards [hsde', hind, hI_eq.ae_eq_eval s] with ω hω hind_ω hito_ω
  have hdrift_ω :
      (∫ r in (t₀ : ℝ)..(s : ℝ),
        portfolioDrift mkt π c r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) =
      ∫ r in (t₀ : ℝ)..(s : ℝ),
        portfolioDrift mkt π' c' r.toNNReal *
          wealthProcess hW mkt π' c' t₀ x r.toNNReal ω := by
    refine intervalIntegral.integral_congr_ae (hae_vol.mono fun r hr hru ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hru
    have hri := hr ⟨t₀.coe_nonneg.trans hru.1.le, hru.2.trans (NNReal.coe_le_coe.mpr hsT)⟩
    rw [hind_ω r.toNNReal]
    simp only [portfolioDrift_def]
    rw [Finset.sum_congr rfl fun i _ ↦ (hri i).1,
      Finset.sum_congr rfl fun i _ ↦ (hri i).2]
  rw [hind_ω s, hω, ← hdrift_ω, ← hito_ω]

end Papers.arxiv_2402_04895
