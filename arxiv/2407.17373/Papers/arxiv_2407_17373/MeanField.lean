module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.ProductIto
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_17373.Defs

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean-Field McKean--Vlasov CBO Dynamics and Variance Functions

Formalizes the mean-field McKean--Vlasov consensus-based optimization (CBO) SDE system for
nonconvex-nonconcave min-max problems, integral Grönwall inequalities, consensus continuity,
predictability, uniform bounds, and integrability from finite-horizon fourth-moment regularity,
as well as the mean-field variance functions and their continuity.

## Main declarations

- **Grönwall helpers**:
  - `Papers.«arxiv-2407.17373».le_mul_exp_neg_of_sub_le_neg_mul_integral`
  - `Papers.«arxiv-2407.17373».le_mul_exp_of_le_add_mul_setIntegral_Ioc`
- **Mean-field CBO system**:
  - `Papers.«arxiv-2407.17373».mfOuterConsensus`,
    `Papers.«arxiv-2407.17373».mfInnerConsensus`,
    `Papers.«arxiv-2407.17373».IsMeanFieldCBO`
  - `IsMeanFieldCBO.continuous_mfInnerConsensus`, `IsMeanFieldCBO.continuous_mfOuterConsensus`,
    `IsMeanFieldCBO.isStronglyPredictable_mfInner`, `IsMeanFieldCBO.isStronglyPredictable_mfOuter`,
    `IsMeanFieldCBO.norm_mfInnerConsensus_le`, `IsMeanFieldCBO.norm_mfOuterConsensus_le`,
    `IsMeanFieldCBO.brownianIntegrable_diffX`, `IsMeanFieldCBO.brownianIntegrable_diffY`,
    `IsMeanFieldCBO.ae_integrableOn_driftX`, `IsMeanFieldCBO.ae_integrableOn_driftY`
- **Variance functions**:
  - `Papers.«arxiv-2407.17373».varianceX`, `Papers.«arxiv-2407.17373».varianceY`,
    `Papers.«arxiv-2407.17373».variance`
  - `IsMeanFieldCBO.continuous_varianceX`, `IsMeanFieldCBO.continuous_varianceY`,
    `IsMeanFieldCBO.continuous_variance`

## Source correspondence

- `MVeq`, `eqX`, `eqV`, `Ya`, `Xa` (`CBO_for_MinMax_Problems.tex`, lines 415--431):
  `mfOuterConsensus`, `mfInnerConsensus`, `IsMeanFieldCBO`.
- `eq:defi_V_m` (`CBO_for_MinMax_Problems.tex`, lines 435--438):
  `varianceX`, `varianceY`, `variance`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_17373

/-! ### General Integral Grönwall Inequalities -/

section GronwallHelpers

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma timeMeasure_eq_nnvolume_restrict (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [timeMeasure_def, ← nnvolume_def]

private lemma map_coe_nnvolume_Ioc (u v : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (u : ℝ) v) := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
    Measure.restrict_apply hs, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨a, ⟨ha_s, ha_u, ha_v⟩, rfl⟩
    exact ⟨ha_s, NNReal.coe_lt_coe.mpr ha_u, NNReal.coe_le_coe.mpr ha_v⟩
  · rintro ⟨hr_s, hr_u, hr_v⟩
    exact ⟨⟨r, u.coe_nonneg.trans hr_u.le⟩, ⟨hr_s, hr_u, hr_v⟩, rfl⟩

private lemma isFiniteMeasure_nnvolume_Ioc (t : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩

/-- Converts a Lebesgue integral over `Set.Ioc u v` in `ℝ≥0` to a real interval integral. -/
theorem integral_Ioc_eq_intervalIntegral {f : ℝ≥0 → ℝ} {u v : ℝ≥0} (huv : u ≤ v) :
    ∫ s in Set.Ioc u v, f s ∂nnvolume = ∫ r in (u : ℝ)..(v : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv), ← map_coe_nnvolume_Ioc u v,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

/-- Integral-form exponential decay Grönwall inequality: if `g : ℝ → ℝ` is continuous on `[0, T]`
and satisfies `g v - g u ≤ -γ * ∫ s in u..v, g s` for all `0 ≤ u ≤ v ≤ T`, then
`g t ≤ g 0 * Real.exp (-γ * t)` for all `t ∈ [0, T]`. -/
theorem le_mul_exp_neg_of_sub_le_neg_mul_integral {g : ℝ → ℝ} {γ T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hsub : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T → g v - g u ≤ -γ * ∫ s in u..v, g s) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ g 0 * Real.exp (-γ * t) := by
  have hint : IntegrableOn g (Set.Icc 0 T) volume := hg.integrableOn_Icc
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := g) (f' := fun x ↦ -γ * g x)
    (δ := g 0) (K := -γ) (ε := 0) (a := 0) (b := T) hg ?_ le_rfl (fun _ _ ↦ by linarith)
  · intro t ht
    simpa only [gronwallBound_ε0, sub_zero] using hgr t ht
  · intro x hx r hr
    have hmem : Set.Icc 0 T ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
    have hsub_x : Set.uIcc 0 x ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le hx.1]
      exact Set.Icc_subset_Icc_right hx.2.le
    have hderiv : HasDerivWithinAt (fun z ↦ ∫ s in (0 : ℝ)..z, g s) (g x) (Set.Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (hint.mono_set hsub_x).intervalIntegrable
        ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
          (nhdsWithin_le_of_mem hmem))
        ((hg x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem)
    have hslope : Tendsto (fun z ↦ (z - x)⁻¹ * ((∫ s in (0 : ℝ)..z, g s) -
        ∫ s in (0 : ℝ)..x, g s)) (𝓝[>] x) (𝓝 (g x)) := by
      have hsub_ioi : Set.Ioi x ⊆ Set.Ici x \ {x} := fun z hz ↦ ⟨hz.le, hz.ne'⟩
      have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono x hsub_ioi)
      exact hs.congr fun z ↦ by rw [slope_def_field, div_eq_inv_mul]
    have hlim : Tendsto (fun z ↦ -γ * ((z - x)⁻¹ * ((∫ s in (0 : ℝ)..z, g s) -
        ∫ s in (0 : ℝ)..x, g s))) (𝓝[>] x) (𝓝 (-γ * g x)) :=
      hslope.const_mul (-γ)
    have hev : ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (g z - g x) < r := by
      filter_upwards [hlim.eventually (Iio_mem_nhds hr), Ioc_mem_nhdsGT hx.2, self_mem_nhdsWithin]
        with z hz hzx hgt
      have hzx_int : ∫ s in x..z, g s = (∫ s in (0 : ℝ)..z, g s) - ∫ s in (0 : ℝ)..x, g s := by
        have h1 : IntervalIntegrable g volume 0 x :=
          (hint.mono_set hsub_x).intervalIntegrable
        have h2 : IntervalIntegrable g volume x z := by
          refine (hint.mono_set ?_).intervalIntegrable
          rw [Set.uIcc_of_le hzx.1.le]
          exact fun y hy ↦ ⟨hx.1.trans hy.1, hy.2.trans hzx.2⟩
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hpos : 0 < (z - x)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
      have hle : (z - x)⁻¹ * (g z - g x) ≤ -γ * ((z - x)⁻¹ * ((∫ s in (0 : ℝ)..z, g s) -
          ∫ s in (0 : ℝ)..x, g s)) := by
        have h1 := mul_le_mul_of_nonneg_left (hsub x z hx.1 hzx.1.le hzx.2) hpos.le
        rw [hzx_int] at h1
        linarith
      exact hle.trans_lt hz
    exact hev.frequently

/-- Picard-iteration integral Grönwall inequality on `ℝ≥0` for a nonnegative bounded measurable
function: if `0 ≤ φ t ≤ M` and `φ t ≤ c + K * ∫ s in Ioc 0 t, φ s ∂nnvolume` for all `t ≤ T`
with `0 ≤ K`, then `φ t ≤ c * Real.exp (K * t)` for all `t ≤ T`. -/
theorem le_mul_exp_of_le_add_mul_setIntegral_Ioc {φ : ℝ≥0 → ℝ} {T : ℝ≥0} {c K M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ (nnvolume.restrict (Set.Ioc 0 T)))
    (hφ_nn : ∀ t ≤ T, 0 ≤ φ t) (hφ_le : ∀ t ≤ T, φ t ≤ M) (hK : 0 ≤ K)
    (hgr : ∀ t ≤ T, φ t ≤ c + K * ∫ s in Set.Ioc 0 t, φ s ∂nnvolume) :
    ∀ t ≤ T, φ t ≤ c * Real.exp (K * (t : ℝ)) := by
  have hφ_int : ∀ t ≤ T, IntegrableOn φ (Set.Ioc 0 t) nnvolume := fun t ht ↦ by
    have := isFiniteMeasure_nnvolume_Ioc t
    refine Integrable.of_bound
      (hφ_meas.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (hφ_nn s (hs.2.trans ht))]; exact hφ_le s (hs.2.trans ht)
  have hpow_int (j : ℕ) (t : ℝ≥0) :
      K * ∫ s in Set.Ioc 0 t, (K * (s : ℝ)) ^ j / (j.factorial : ℝ) ∂nnvolume =
        (K * (t : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    rw [integral_Ioc_eq_intervalIntegral zero_le, NNReal.coe_zero]
    have hcongr : ∫ r in (0 : ℝ)..(t : ℝ), (K * (r.toNNReal : ℝ)) ^ j / (j.factorial : ℝ) =
        ∫ r in (0 : ℝ)..(t : ℝ), (K ^ j / (j.factorial : ℝ)) * r ^ j :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le t.coe_nonneg] at hr
        rw [Real.coe_toNNReal r hr.1, mul_pow, div_mul_eq_mul_div]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero j),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ]
    field_simp; ring
  have hiter : ∀ n : ℕ, ∀ t ≤ T,
      φ t ≤ c * (∑ j ∈ Finset.range n, (K * (t : ℝ)) ^ j / (j.factorial : ℝ)) +
        M * ((K * (t : ℝ)) ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero => intro t ht; simpa using hφ_le t ht
    | succ n ih =>
      intro t ht
      have hterm (j : ℕ) : IntegrableOn
          (fun s : ℝ≥0 ↦ (K * (s : ℝ)) ^ j / (j.factorial : ℝ)) (Set.Ioc 0 t) nnvolume := by
        have := isFiniteMeasure_nnvolume_Ioc t
        have hc : Continuous (fun s : ℝ≥0 ↦ (K * (s : ℝ)) ^ j / (j.factorial : ℝ)) :=
          ((continuous_const.mul NNReal.continuous_coe).pow j).div_const _
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc.continuousOn (s := Set.Icc 0 t))
        exact Integrable.of_bound hc.aestronglyMeasurable B
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hB s ⟨zero_le, hs.2⟩)
      have hsum_int : IntegrableOn
          (fun s : ℝ≥0 ↦ ∑ j ∈ Finset.range n, (K * (s : ℝ)) ^ j / (j.factorial : ℝ))
          (Set.Ioc 0 t) nnvolume := integrable_finsetSum _ fun j _ ↦ hterm j
      have hdom : IntegrableOn
          (fun s : ℝ≥0 ↦ c * (∑ j ∈ Finset.range n, (K * (s : ℝ)) ^ j / (j.factorial : ℝ)) +
            M * ((K * (s : ℝ)) ^ n / (n.factorial : ℝ))) (Set.Ioc 0 t) nnvolume :=
        (hsum_int.const_mul c).add ((hterm n).const_mul M)
      have hmono := setIntegral_mono_on (hφ_int t ht) hdom measurableSet_Ioc fun s hs ↦
        ih s (hs.2.trans ht)
      rw [integral_add (hsum_int.const_mul c) ((hterm n).const_mul M), integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun j _ ↦ hterm j] at hmono
      have h1 : K * (c * ∑ j ∈ Finset.range n,
          ∫ s in Set.Ioc 0 t, (K * (s : ℝ)) ^ j / (j.factorial : ℝ) ∂nnvolume) =
          c * ∑ j ∈ Finset.range n, (K * (t : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        rw [mul_left_comm, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ hpow_int j t
      have h2 : K * (M * ∫ s in Set.Ioc 0 t, (K * (s : ℝ)) ^ n / (n.factorial : ℝ) ∂nnvolume) =
          M * ((K * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [mul_left_comm, hpow_int n t]
      have h3 : φ t ≤ c + K * (c * ∑ j ∈ Finset.range n,
          ∫ s in Set.Ioc 0 t, (K * (s : ℝ)) ^ j / (j.factorial : ℝ) ∂nnvolume) +
          K * (M * ∫ s in Set.Ioc 0 t, (K * (s : ℝ)) ^ n / (n.factorial : ℝ) ∂nnvolume) := by
        linarith [hgr t ht, mul_le_mul_of_nonneg_left hmono hK]
      rw [h1, h2] at h3
      rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      linarith
  intro t ht
  have hsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (K * (t : ℝ)) ^ j / (j.factorial : ℝ))
      atTop (𝓝 (Real.exp (K * (t : ℝ)))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (K * (t : ℝ))).hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun n ↦ M * ((K * (t : ℝ)) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((Real.summable_pow_div_factorial (K * (t : ℝ))).tendsto_atTop_zero).const_mul M
  exact ge_of_tendsto (by simpa only [add_zero] using (hsum.const_mul c).add hrem)
    (.of_forall fun n ↦ hiter n t ht)

end GronwallHelpers

/-! ### Private Analytic and Probabilistic Helpers -/

section PrivateHelpers

private lemma radialClamp_props {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) :
    let clamp : F → F := fun v ↦ (min (1 : ℝ) (R / ‖v‖)) • v
    Continuous clamp ∧ (∀ v, ‖clamp v‖ ≤ R) ∧ ∀ v, ‖v - clamp v‖ ≤ ‖v‖ ^ 2 / R := by
  refine ⟨continuous_iff_continuousAt.mpr fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hv : v = 0
    · subst hv
      refine continuousAt_id.congr
        (Filter.EventuallyEq.symm (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : F) hR)
          fun w hw ↦ ?_))
      rw [dist_zero_right] at hw
      by_cases hw0 : w = 0
      · simp [hw0]
      · simp [min_eq_left ((one_le_div (norm_pos_iff.mpr hw0)).mpr hw.le)]
    · exact (continuousAt_const.min (continuousAt_const.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hv))).smul continuousAt_id
  · by_cases hv : v = 0
    · simp [hv, hR.le]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hR.le hpos.le))]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq
        (div_mul_cancel₀ R hpos.ne')
  · by_cases hv : ‖v‖ ≤ R
    · by_cases hv0 : v = 0
      · simp [hv0]
      · dsimp only
        rw [min_eq_left ((one_le_div (norm_pos_iff.mpr hv0)).mpr hv), one_smul, sub_self, norm_zero]
        positivity
    · push Not at hv; have hpos : 0 < ‖v‖ := hR.trans hv
      have hlt : R / ‖v‖ ≤ 1 := (div_le_one hpos).mpr hv.le
      dsimp only
      rw [min_eq_right hlt, show v - (R / ‖v‖) • v = (1 - R / ‖v‖) • v by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlt), sub_mul, one_mul,
        div_mul_cancel₀ R hpos.ne']
      exact (show ‖v‖ - R ≤ ‖v‖ by linarith).trans ((le_div_iff₀ hR).mpr (by nlinarith))

/-- Continuity of parameter-dependent Bochner integrals under uniform fourth-moment domination. -/
theorem continuousAt_integral_of_fourthMoment {Prm Ω F : Type*}
    [TopologicalSpace Prm] [FirstCountableTopology Prm]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p₀ : Prm} {U : Set Prm} (hU : U ∈ 𝓝 p₀)
    {g : Prm → Ω → F} {Φ : Prm → Ω → ℝ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg_meas : ∀ p ∈ U, AEStronglyMeasurable (g p) P)
    (hg_cont : ∀ᵐ ω ∂P, ContinuousAt (fun p ↦ g p ω) p₀)
    (hΦ_int : ∀ p ∈ U, Integrable (fun ω ↦ Φ p ω ^ 4) P)
    (hΦ_bdd : ∀ p ∈ U, ∫ ω, Φ p ω ^ 4 ∂P ≤ M)
    (hg_dom : ∀ p ∈ U, ∀ ω, ‖g p ω‖ ≤ C * (1 + Φ p ω ^ 2)) :
    ContinuousAt (fun p ↦ ∫ ω, g p ω ∂P) p₀ := by
  have h1Φ (p : Prm) (hp : p ∈ U) : Integrable (fun ω ↦ 1 + Φ p ω ^ 4) P :=
    (integrable_const (1 : ℝ)).add (hΦ_int p hp)
  have hg_int (p : Prm) (hp : p ∈ U) : Integrable (g p) P :=
    (((integrable_const (2 : ℝ)).add (hΦ_int p hp) : Integrable (fun ω ↦ 2 + Φ p ω ^ 4) P
      ).const_mul C).mono' (hg_meas p hp) (.of_forall fun ω ↦
        (hg_dom p hp ω).trans (mul_le_mul_of_nonneg_left
          (by change 1 + Φ p ω ^ 2 ≤ 2 + Φ p ω ^ 4; nlinarith [sq_nonneg (Φ p ω ^ 2 - 1)]) hC))
  have hg_sq (p : Prm) (hp : p ∈ U) :
      Integrable (fun ω ↦ ‖g p ω‖ ^ 2) P ∧ ∫ ω, ‖g p ω‖ ^ 2 ∂P ≤ 2 * C ^ 2 * (1 + M) := by
    have hpw (ω : Ω) : ‖g p ω‖ ^ 2 ≤ 2 * C ^ 2 * (1 + Φ p ω ^ 4) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hg_dom p hp ω) 2
      nlinarith [sq_nonneg (1 - Φ p ω ^ 2)]
    have hint : Integrable (fun ω ↦ ‖g p ω‖ ^ 2) P := ((h1Φ p hp).const_mul (2 * C ^ 2)).mono'
      ((hg_meas p hp).norm.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω)
    refine ⟨hint, (integral_mono hint ((h1Φ p hp).const_mul _) hpw).trans ?_⟩
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hΦ_int p hp),
      integral_const, probReal_univ, one_smul]
    nlinarith [hΦ_bdd p hp]
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let R : ℝ := (6 * C ^ 2 * (1 + M) + 1) / ε
  have hR_pos : 0 < R := by positivity
  let clamp : F → F := fun v ↦ (min (1 : ℝ) (R / ‖v‖)) • v
  obtain ⟨hclamp_cont, hclamp_le, hclamp_sub⟩ := radialClamp_props (F := F) hR_pos
  have htail (p : Prm) (hp : p ∈ U) : ‖(∫ ω, g p ω ∂P) - ∫ ω, clamp (g p ω) ∂P‖ < ε / 3 := by
    have hcl_int : Integrable (fun ω ↦ clamp (g p ω)) P :=
      Integrable.of_bound (hclamp_cont.comp_aestronglyMeasurable (hg_meas p hp)) R
        (.of_forall fun ω ↦ hclamp_le (g p ω))
    rw [← integral_sub (hg_int p hp) hcl_int]
    calc ‖∫ ω, (g p ω - clamp (g p ω)) ∂P‖
        ≤ ∫ ω, ‖g p ω - clamp (g p ω)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖g p ω‖ ^ 2 / R ∂P := integral_mono ((hg_int p hp).sub hcl_int).norm
          ((hg_sq p hp).1.div_const R) fun ω ↦ hclamp_sub (g p ω)
      _ = (∫ ω, ‖g p ω‖ ^ 2 ∂P) / R := integral_div R _
      _ ≤ (2 * C ^ 2 * (1 + M)) / R := div_le_div_of_nonneg_right (hg_sq p hp).2 hR_pos.le
      _ < ε / 3 := by rw [div_lt_iff₀ hR_pos]; dsimp only [R]; field_simp; linarith
  have hdom_lim : Tendsto (fun p ↦ ∫ ω, clamp (g p ω) ∂P) (𝓝 p₀)
      (𝓝 (∫ ω, clamp (g p₀ ω) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ R)
      (Filter.eventually_of_mem hU fun p hp ↦ hclamp_cont.comp_aestronglyMeasurable (hg_meas p hp))
      (Filter.eventually_of_mem hU fun p _ ↦ .of_forall fun ω ↦ hclamp_le (g p ω))
      (integrable_const R) (hg_cont.mono fun ω hω ↦ (hclamp_cont.continuousAt.comp hω).tendsto)
  filter_upwards [hU, Metric.tendsto_nhds.mp hdom_lim (ε / 3) (by positivity)] with p hp hclose
  rw [dist_eq_norm] at hclose ⊢
  have heq : (∫ ω, g p ω ∂P) - ∫ ω, g p₀ ω ∂P =
      ((∫ ω, g p ω ∂P) - ∫ ω, clamp (g p ω) ∂P) +
      ((∫ ω, clamp (g p ω) ∂P) - ∫ ω, clamp (g p₀ ω) ∂P) -
      ((∫ ω, g p₀ ω ∂P) - ∫ ω, clamp (g p₀ ω) ∂P) := by abel
  rw [heq]
  linarith [norm_sub_le ((∫ ω, g p ω ∂P) - ∫ ω, clamp (g p ω) ∂P +
      ((∫ ω, clamp (g p ω) ∂P) - ∫ ω, clamp (g p₀ ω) ∂P))
      ((∫ ω, g p₀ ω ∂P) - ∫ ω, clamp (g p₀ ω) ∂P),
    norm_add_le ((∫ ω, g p ω ∂P) - ∫ ω, clamp (g p ω) ∂P)
      ((∫ ω, clamp (g p ω) ∂P) - ∫ ω, clamp (g p₀ ω) ∂P),
    htail p hp, htail p₀ (mem_of_mem_nhds hU)]

/-- Cauchy--Schwarz inequality for real-valued `L²` functions on a measure space. -/
theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  set a := ∫ ω, f ω ^ 2 ∂P; set b := ∫ ω, f ω * g ω ∂P; set c := ∫ ω, g ω ^ 2 ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    have h0 : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) P := hf.integrable_sq.const_mul (t ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul (2 * t)
    have h12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) P := h1.sub h2
    rw [show (fun ω ↦ (t * f ω - g ω) ^ 2) = fun ω ↦ (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) +
        g ω ^ 2 by ext ω; ring, integral_add h12 hg.integrable_sq,
      integral_sub h1 h2, integral_const_mul, integral_const_mul] at h0; exact h0
  have hsq : b ^ 2 ≤ a * c := by
    rcases ha.eq_or_lt with ha0 | ha_pos
    · rw [← ha0] at hquad
      have hb0 : b = 0 := by
        by_contra hb
        have h2 : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hb]
        linarith [hquad ((c + 1) / (2 * b))]
      simp [hb0, ← ha0]
    · have h2 : (b / a) ^ 2 * a - 2 * (b / a) * b = -(b ^ 2 / a) := by field_simp [ha_pos.ne']; ring
      have h1 := hquad (b / a); rw [h2] at h1
      exact ((div_le_iff₀ ha_pos).mp (by linarith)).trans_eq (mul_comm c a)
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul ha c)))

/-- Product-space `L²` membership on `(timeMeasure T).prod P` from a uniform-in-time `L²` bound. -/
theorem memLp_prod_of_uniform_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H) (T : ℝ≥0) {C : ℝ}
    (hL2 : ∀ s ≤ T, MemLp (H s) 2 P ∧ ∫ ω, (H s ω) ^ 2 ∂P ≤ C) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  have hm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure T).prod P)
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun a ↦ ‖Function.uncurry H a ^ 2‖ₑ) (hm.pow 2).eNorm]
  refine (le_trans (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (max 0 C)) ?_)
    (by rw [lintegral_const])).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  rw [timeMeasure_eq_nnvolume_restrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨hmem, hle⟩ := hL2 s hs.2
  simp only [Function.uncurry_apply_pair]
  rw [show ∫⁻ ω, ‖(H s ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (H s ω) ^ 2 ∂P) by
    rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))

/-- Product-space integrability on `(timeMeasure T).prod P` from a uniform-in-time `L¹` bound. -/
theorem integrable_prod_of_uniform_L1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H) (T : ℝ≥0) {C : ℝ}
    (hL1 : ∀ s ≤ T, Integrable (H s) P ∧ ∫ ω, |H s ω| ∂P ≤ C) :
    Integrable (Function.uncurry H) ((timeMeasure T).prod P) := by
  have hm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure T).prod P)
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun a ↦ ‖Function.uncurry H a‖ₑ) hm.eNorm]
  refine (le_trans (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (max 0 C)) ?_)
    (by rw [lintegral_const])).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  rw [timeMeasure_eq_nnvolume_restrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨hint, hle⟩ := hL1 s hs.2
  simp only [Function.uncurry_apply_pair]
  rw [show ∫⁻ ω, ‖H s ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, |H s ω| ∂P) by
    rw [ofReal_integral_eq_lintegral_ofReal hint.abs (.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _]
  exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))

/-- Restriction of an independent filtered Brownian family along an injective reindexing map. -/
theorem isFilteredIndepPreBrownian_comp {ι ι' Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {f : ι' → ι} (hf : Function.Injective f) :
    IsFilteredIndepPreBrownian ℱ (fun i ↦ B (f i)) P := by
  refine ⟨hB.1, fun i ↦ hB.2.1 (f i), fun i ↦ hB.2.2.1 (f i), fun s t hst ↦ ?_⟩
  refine ⟨(hB.2.2.2 hst).1.precomp hf, indep_of_indep_of_le_left (hB.2.2.2 hst).2 ?_⟩
  have hm : Measurable (fun (g : ι → ℝ) (i : ι') ↦ g (f i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (f i)
  change MeasurableSpace.comap ((fun (g : ι → ℝ) (i : ι') ↦ g (f i)) ∘
      (fun ω j ↦ B j t ω - B j s ω)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

private lemma norm_sq_eq_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ k : Fin d, (v k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_sum_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = ∑ k : Fin d, u k * v k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

end PrivateHelpers

/-! ### Mean-Field Consensus Points and McKean--Vlasov CBO System -/

section MeanFieldSystem

/-- Time-`t` mean-field outer consensus point `X_{α, β}(Law(X_t), Law(Y_t))`. -/
@[expose] noncomputable def mfOuterConsensus {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : ℝ) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin d) :=
  outerConsensus E α β (P.map (X t)) (P.map (Y t))

lemma mfOuterConsensus_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : ℝ) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    mfOuterConsensus P E α β X Y t =
      outerConsensus E α β (P.map (X t)) (P.map (Y t)) := rfl

@[simp, grind =]
lemma mfOuterConsensus_apply {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : ℝ) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    mfOuterConsensus P E α β X Y t =
      outerConsensus E α β (P.map (X t)) (P.map (Y t)) := rfl

/-- Time-`t` mean-field inner consensus point `Y_β(Law(Y_t), x)` evaluated at `x`. -/
@[expose] noncomputable def mfInnerConsensus {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  innerConsensus E β (P.map (Y t)) x

lemma mfInnerConsensus_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    mfInnerConsensus P E β Y t x = innerConsensus E β (P.map (Y t)) x := rfl

@[simp, grind =]
lemma mfInnerConsensus_apply {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    mfInnerConsensus P E β Y t x = innerConsensus E β (P.map (Y t)) x := rfl

/-- Mean-field McKean--Vlasov consensus-based min-max optimization dynamics `(X, Y)` driven by
independent filtered Brownian motions `B = (B^X, B^Y)` on `(ℱ, P)` with uniform finite-horizon
fourth-moment regularity. -/
structure IsMeanFieldCBO {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam sig α β : ℝ)
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The driving `2d`-dimensional Brownian family `(B^X, B^Y)` is independent and filtered. -/
  isIndepBrownian : IsFilteredIndepPreBrownian ℱ B P
  /-- Each Brownian coordinate has `P`-almost surely continuous sample paths. -/
  ae_continuous_B : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)
  /-- Each coordinate of `X` is strongly predictable with respect to `ℱ`. -/
  isStronglyPredictable_X : ∀ k : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ X t ω k)
  /-- Each coordinate of `Y` is strongly predictable with respect to `ℱ`. -/
  isStronglyPredictable_Y : ∀ k : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ Y t ω k)
  /-- Each coordinate of `X` has `P`-almost surely continuous sample paths. -/
  ae_continuous_X : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω k)
  /-- Each coordinate of `Y` has `P`-almost surely continuous sample paths. -/
  ae_continuous_Y : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω k)
  /-- Standing finite-horizon fourth-moment regularity `sup_{t ≤ T} E[‖X_t‖⁴ + ‖Y_t‖⁴] < ∞`. -/
  fourthMoment_bound : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T,
    MemLp (fun ω ↦ ‖X t ω‖ ^ 2) 2 P ∧ MemLp (fun ω ↦ ‖Y t ω‖ ^ 2) 2 P ∧
      ∫ ω, (‖X t ω‖ ^ 4 + ‖Y t ω‖ ^ 4) ∂P ≤ M
  /-- Coordinatewise mean-field McKean--Vlasov SDE for the outer process `X`. -/
  sde_X : ∀ k : Fin d, ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T,
    X t ω k = X 0 ω k +
      (isIndepBrownian.coord_isFilteredPreBrownianReal (Sum.inl k)).localItoIntegral
        (fun s ω' ↦ sig * (X s ω' k - mfOuterConsensus P E α β X Y s k)) t ω +
      ∫ s in Set.Iic t, (-lam * (X s ω k - mfOuterConsensus P E α β X Y s k)) ∂nnvolume
  /-- Coordinatewise mean-field McKean--Vlasov SDE for the inner process `Y`. -/
  sde_Y : ∀ k : Fin d, ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T,
    Y t ω k = Y 0 ω k +
      (isIndepBrownian.coord_isFilteredPreBrownianReal (Sum.inr k)).localItoIntegral
        (fun s ω' ↦ sig * (Y s ω' k - mfInnerConsensus P E β Y s (X s ω') k)) t ω +
      ∫ s in Set.Iic t, (-lam * (Y s ω k - mfInnerConsensus P E β Y s (X s ω) k)) ∂nnvolume

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ}
  {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma isStronglyPredictable_vec {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : ∀ k : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ Z t ω k)) : IsStronglyPredictable ℱ Z := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).stronglyMeasurable.comp_measurable
    (Measurable.of_eval fun k ↦ (h k).measurable)

private lemma ae_continuous_vec {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω k)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) :=
  (ae_all_iff.mpr h).mono fun _ hω ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi hω)

private lemma integrable_norm_of_pow_four [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable Z)
    (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) : Integrable (fun ω ↦ ‖Z ω‖) P := by
  have hdom : Integrable (fun ω ↦ 1 + ‖Z ω‖ ^ 4) P := (integrable_const (1 : ℝ)).add hZ4
  exact hdom.mono' hZ.norm.aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖Z ω‖ - 1), sq_nonneg (‖Z ω‖ ^ 2 - 1), norm_nonneg (Z ω)])

/-- Strong predictability of the vector-valued outer process `X`. -/
theorem IsMeanFieldCBO.isStronglyPredictable_vec_X
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) : IsStronglyPredictable ℱ X :=
  isStronglyPredictable_vec hMF.isStronglyPredictable_X

/-- Strong predictability of the vector-valued inner process `Y`. -/
theorem IsMeanFieldCBO.isStronglyPredictable_vec_Y
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) : IsStronglyPredictable ℱ Y :=
  isStronglyPredictable_vec hMF.isStronglyPredictable_Y

/-- Measurability of `X t` at each time `t`. -/
theorem IsMeanFieldCBO.measurable_X
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) (t : ℝ≥0) : Measurable (X t) :=
  ((hMF.isStronglyPredictable_vec_X.stronglyAdapted t).mono (ℱ.le t)).measurable

/-- Measurability of `Y t` at each time `t`. -/
theorem IsMeanFieldCBO.measurable_Y
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) (t : ℝ≥0) : Measurable (Y t) :=
  ((hMF.isStronglyPredictable_vec_Y.stronglyAdapted t).mono (ℱ.le t)).measurable

/-- Almost-sure sample-path continuity of the vector-valued outer process `X`. -/
theorem IsMeanFieldCBO.ae_continuous_vec_X
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
  ae_continuous_vec hMF.ae_continuous_X

/-- Almost-sure sample-path continuity of the vector-valued inner process `Y`. -/
theorem IsMeanFieldCBO.ae_continuous_vec_Y
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) :=
  ae_continuous_vec hMF.ae_continuous_Y

/-- Integrability of the fourth norm moment `‖X t‖⁴` at every time `t`. -/
theorem IsMeanFieldCBO.integrable_norm_pow_four_X
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖X t ω‖ ^ 4) P := by
  obtain ⟨_, hM⟩ := hMF.fourthMoment_bound t
  exact (hM t le_rfl).1.integrable_sq.congr (.of_forall fun _ ↦ by ring)

/-- Integrability of the fourth norm moment `‖Y t‖⁴` at every time `t`. -/
theorem IsMeanFieldCBO.integrable_norm_pow_four_Y
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖Y t ω‖ ^ 4) P := by
  obtain ⟨_, hM⟩ := hMF.fourthMoment_bound t
  exact (hM t le_rfl).2.1.integrable_sq.congr (.of_forall fun _ ↦ by ring)

/-- Integrability of `‖X t‖` at every time `t`. -/
theorem IsMeanFieldCBO.integrable_norm_X
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) (t : ℝ≥0) : Integrable (fun ω ↦ ‖X t ω‖) P := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact integrable_norm_of_pow_four (hMF.measurable_X t) (hMF.integrable_norm_pow_four_X t)

/-- Integrability of `‖Y t‖` at every time `t`. -/
theorem IsMeanFieldCBO.integrable_norm_Y
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) (t : ℝ≥0) : Integrable (fun ω ↦ ‖Y t ω‖) P := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact integrable_norm_of_pow_four (hMF.measurable_Y t) (hMF.integrable_norm_pow_four_Y t)

/-- Uniform finite-horizon upper bound on the separate fourth norm moments of `X` and `Y`. -/
theorem IsMeanFieldCBO.exists_fourthMoment_X_Y
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y) (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 4 ∂P ≤ M ∧ ∫ ω, ‖Y t ω‖ ^ 4 ∂P ≤ M := by
  obtain ⟨M, hM⟩ := hMF.fourthMoment_bound T
  refine ⟨max 0 M, le_max_left _ _, fun t ht ↦ ?_⟩
  have hadd := (hM t ht).2.2
  rw [integral_add (hMF.integrable_norm_pow_four_X t) (hMF.integrable_norm_pow_four_Y t)] at hadd
  have hXnn : 0 ≤ ∫ ω, ‖X t ω‖ ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
  have hYnn : 0 ≤ ∫ ω, ‖Y t ω‖ ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
  exact ⟨le_trans (by linarith) (le_max_right 0 M), le_trans (by linarith) (le_max_right 0 M)⟩

private lemma norm_weighted_avg_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsProbabilityMeasure P] {w : Ω → ℝ} {Z : Ω → F} {cLo cHi : ℝ}
    (hcLo : 0 < cLo) (hw_m : AEStronglyMeasurable w P) (hZ_m : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖) P)
    (hw_lo : ∀ ω, cLo ≤ w ω) (hw_hi : ∀ ω, w ω ≤ cHi) :
    ‖(∫ ω, w ω ∂P)⁻¹ • ∫ ω, w ω • Z ω ∂P‖ ≤ (cHi / cLo) * ∫ ω, ‖Z ω‖ ∂P := by
  have hw_nn (ω : Ω) : 0 ≤ w ω := hcLo.le.trans (hw_lo ω)
  have hw_int : Integrable w P :=
    Integrable.of_bound hw_m cHi (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hw_nn ω)]; exact hw_hi ω)
  have hden_ge : cLo ≤ ∫ ω, w ω ∂P := by
    calc cLo = ∫ _ : Ω, cLo ∂P := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, w ω ∂P := integral_mono (integrable_const _) hw_int hw_lo
  have hden_pos : 0 < ∫ ω, w ω ∂P := hcLo.trans_le hden_ge
  have hnum_int : Integrable (fun ω ↦ w ω • Z ω) P :=
    (hZ_int.const_mul cHi).mono' (hw_m.smul hZ_m) (.of_forall fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw_nn ω)]
      exact mul_le_mul_of_nonneg_right (hw_hi ω) (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
  have hnum_le : ‖∫ ω, w ω • Z ω ∂P‖ ≤ cHi * ∫ ω, ‖Z ω‖ ∂P := by
    calc ‖∫ ω, w ω • Z ω ∂P‖
        ≤ ∫ ω, ‖w ω • Z ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, cHi * ‖Z ω‖ ∂P :=
          integral_mono hnum_int.norm (hZ_int.const_mul cHi) fun ω ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hw_nn ω)]
            exact mul_le_mul_of_nonneg_right (hw_hi ω) (norm_nonneg _)
      _ = cHi * ∫ ω, ‖Z ω‖ ∂P := integral_const_mul _ _
  calc (∫ ω, w ω ∂P)⁻¹ * ‖∫ ω, w ω • Z ω ∂P‖
      ≤ cLo⁻¹ * (cHi * ∫ ω, ‖Z ω‖ ∂P) :=
        mul_le_mul (inv_anti₀ hcLo hden_ge) hnum_le (norm_nonneg _) (inv_nonneg.mpr hcLo.le)
    _ = (cHi / cLo) * ∫ ω, ‖Z ω‖ ∂P := by rw [div_eq_inv_mul]; ring

/-- Product-space `L²` membership under domination by `A * (1 + Φ⁴)` with uniform fourth moment. -/
theorem memLp_prod_of_fourthMoment_dom [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) {A M : ℝ} (hA : 0 ≤ A)
    (hpred : IsStronglyPredictable ℱ H)
    (hΦ_int : ∀ s ≤ T, Integrable (fun ω ↦ Φ s ω ^ 4) P)
    (hΦ_bdd : ∀ s ≤ T, ∫ ω, Φ s ω ^ 4 ∂P ≤ M)
    (hdom : ∀ s ≤ T, ∀ ω, (H s ω) ^ 2 ≤ A * (1 + Φ s ω ^ 4)) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  refine memLp_prod_of_uniform_L2 hpred T (C := A * (1 + M)) fun s hs ↦ ?_
  have hmeas : AEStronglyMeasurable (H s) P :=
    ((hpred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  have h1Φ : Integrable (fun ω ↦ 1 + Φ s ω ^ 4) P :=
    (integrable_const (1 : ℝ)).add (hΦ_int s hs)
  have hsq : Integrable (fun ω ↦ (H s ω) ^ 2) P :=
    (h1Φ.const_mul A).mono' (hmeas.pow 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom s hs ω)
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq, ?_⟩
  calc ∫ ω, (H s ω) ^ 2 ∂P
      ≤ ∫ ω, A * (1 + Φ s ω ^ 4) ∂P := integral_mono hsq (h1Φ.const_mul A) (hdom s hs)
    _ = A * (1 + ∫ ω, Φ s ω ^ 4 ∂P) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hΦ_int s hs),
          integral_const, probReal_univ, one_smul]
    _ ≤ A * (1 + M) := mul_le_mul_of_nonneg_left (by linarith [hΦ_bdd s hs]) hA

/-- Product-space integrability under domination by `A * (1 + Φ⁴)` with uniform fourth moment. -/
theorem integrable_prod_of_fourthMoment_dom [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) {A M : ℝ} (hA : 0 ≤ A)
    (hpred : IsStronglyPredictable ℱ H)
    (hΦ_int : ∀ s ≤ T, Integrable (fun ω ↦ Φ s ω ^ 4) P)
    (hΦ_bdd : ∀ s ≤ T, ∫ ω, Φ s ω ^ 4 ∂P ≤ M)
    (hdom : ∀ s ≤ T, ∀ ω, |H s ω| ≤ A * (1 + Φ s ω ^ 4)) :
    Integrable (Function.uncurry H) ((timeMeasure T).prod P) := by
  refine integrable_prod_of_uniform_L1 hpred T (C := A * (1 + M)) fun s hs ↦ ?_
  have hmeas : AEStronglyMeasurable (H s) P :=
    ((hpred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  have h1Φ : Integrable (fun ω ↦ 1 + Φ s ω ^ 4) P :=
    (integrable_const (1 : ℝ)).add (hΦ_int s hs)
  have hint : Integrable (H s) P :=
    (h1Φ.const_mul A).mono' hmeas (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hdom s hs ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, |H s ω| ∂P
      ≤ ∫ ω, A * (1 + Φ s ω ^ 4) ∂P := integral_mono hint.abs (h1Φ.const_mul A) (hdom s hs)
    _ = A * (1 + ∫ ω, Φ s ω ^ 4 ∂P) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hΦ_int s hs),
          integral_const, probReal_univ, one_smul]
    _ ≤ A * (1 + M) := mul_le_mul_of_nonneg_left (by linarith [hΦ_bdd s hs]) hA

private lemma IsMeanFieldCBO.mfInnerConsensus_eq_integral
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    (hE_cont : Continuous (Function.uncurry E)) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    mfInnerConsensus P E β Y t x =
      (∫ ω, cboWeight E (-β) x (Y t ω) ∂P)⁻¹ •
        ∫ ω, cboWeight E (-β) x (Y t ω) • Y t ω ∂P := by
  have hcE : Continuous (fun y ↦ cboWeight E (-β) x y) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hE_cont.comp (continuous_const.prodMk continuous_id)))
  have hcEy : Continuous (fun y ↦ cboWeight E (-β) x y • y) := hcE.smul continuous_id
  rw [mfInnerConsensus_apply, innerConsensus_apply,
    integral_map (hMF.measurable_Y t).aemeasurable hcE.aestronglyMeasurable,
    integral_map (hMF.measurable_Y t).aemeasurable hcEy.aestronglyMeasurable]

private lemma continuousAt_weighted_avg {Prm F : Type*}
    [TopologicalSpace Prm] [FirstCountableTopology Prm] [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p₀ : Prm} {U : Set Prm} (hU : U ∈ 𝓝 p₀)
    {w : Prm → Ω → ℝ} {Z : Prm → Ω → F} {cLo cHi M : ℝ} (hcLo : 0 < cLo) (hM : 0 ≤ M)
    (hw_m : ∀ p ∈ U, AEStronglyMeasurable (w p) P) (hZ_m : ∀ p ∈ U, AEStronglyMeasurable (Z p) P)
    (hw_c : ∀ᵐ ω ∂P, ContinuousAt (fun p ↦ w p ω) p₀)
    (hZ_c : ∀ᵐ ω ∂P, ContinuousAt (fun p ↦ Z p ω) p₀)
    (hZ4_int : ∀ p ∈ U, Integrable (fun ω ↦ ‖Z p ω‖ ^ 4) P)
    (hZ4_bdd : ∀ p ∈ U, ∫ ω, ‖Z p ω‖ ^ 4 ∂P ≤ M)
    (hw_lo : ∀ p ∈ U, ∀ ω, cLo ≤ w p ω) (hw_hi : ∀ p ∈ U, ∀ ω, w p ω ≤ cHi) :
    ContinuousAt (fun p ↦ (∫ ω, w p ω ∂P)⁻¹ • ∫ ω, w p ω • Z p ω ∂P) p₀ := by
  have hp0 : p₀ ∈ U := mem_of_mem_nhds hU
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : P Set.univ = 1 := measure_univ
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀, _⟩ := hne
  have hcHi_nn : 0 ≤ cHi := hcLo.le.trans ((hw_lo p₀ hp0 ω₀).trans (hw_hi p₀ hp0 ω₀))
  have hden := continuousAt_integral_of_fourthMoment (Φ := fun p ω ↦ ‖Z p ω‖) (C := cHi) (M := M)
    hU hcHi_nn hM hw_m hw_c hZ4_int hZ4_bdd fun p hp ω ↦ by
      rw [Real.norm_of_nonneg (hcLo.le.trans (hw_lo p hp ω))]
      exact (hw_hi p hp ω).trans (le_mul_of_one_le_right hcHi_nn (by nlinarith [sq_nonneg ‖Z p ω‖]))
  have hnum := continuousAt_integral_of_fourthMoment (Φ := fun p ω ↦ ‖Z p ω‖) (C := cHi) (M := M)
    hU hcHi_nn hM (fun p hp ↦ (hw_m p hp).smul (hZ_m p hp))
    (by filter_upwards [hw_c, hZ_c] with ω h1 h2; exact h1.smul h2) hZ4_int hZ4_bdd fun p hp ω ↦ by
      change ‖w p ω • Z p ω‖ ≤ cHi * (1 + ‖Z p ω‖ ^ 2)
      rw [norm_smul, Real.norm_of_nonneg (hcLo.le.trans (hw_lo p hp ω))]
      have h1 : ‖Z p ω‖ ≤ 1 + ‖Z p ω‖ ^ 2 := by nlinarith [sq_nonneg (‖Z p ω‖ - 1)]
      exact (mul_le_mul_of_nonneg_right (hw_hi p hp ω) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h1 hcHi_nn)
  have hw0_int : Integrable (w p₀) P := Integrable.of_bound (hw_m p₀ hp0) cHi (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hcLo.le.trans (hw_lo p₀ hp0 ω))]; exact hw_hi p₀ hp0 ω)
  have hden_ge : cLo ≤ ∫ ω, w p₀ ω ∂P := by
    calc cLo = ∫ _ : Ω, cLo ∂P := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, w p₀ ω ∂P := integral_mono (integrable_const _) hw0_int (hw_lo p₀ hp0)
  exact (hden.inv₀ (hcLo.trans_le hden_ge).ne').smul hnum

/-- Joint continuity of the mean-field inner consensus map `(t, x) ↦ mfInnerConsensus P E β Y t x`
under bounded continuous objective `E` and `0 ≤ β`. -/
theorem IsMeanFieldCBO.continuous_mfInnerConsensus
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β) :
    Continuous (Function.uncurry (mfInnerConsensus P E β Y)) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hwt : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cboWeight E (-β) q.1 q.2) := Real.continuous_exp.comp (continuous_const.mul hE_cont)
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  obtain ⟨M, hM_nn, hM⟩ := hMF.exists_fourthMoment_X_Y (t₀ + 1)
  have hU : Set.Iio (t₀ + 1) ×ˢ Set.univ ∈ 𝓝 (t₀, x₀) :=
    IsOpen.mem_nhds (isOpen_Iio.prod isOpen_univ) ⟨lt_add_one t₀, trivial⟩
  exact (continuousAt_weighted_avg (P := P) (w := fun p ω ↦ cboWeight E (-β) p.2 (Y p.1 ω))
    (Z := fun p ω ↦ Y p.1 ω) (cLo := Real.exp (β * cLow)) (cHi := Real.exp (β * cHigh))
    hU (Real.exp_pos _) hM_nn
    (fun p _ ↦
      ((hwt.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable
        (hMF.measurable_Y p.1)).aestronglyMeasurable)
    (fun p _ ↦ (hMF.measurable_Y p.1).aestronglyMeasurable)
    (hMF.ae_continuous_vec_Y.mono fun _ hω ↦
      (hwt.comp (continuous_snd.prodMk (hω.comp continuous_fst))).continuousAt)
    (hMF.ae_continuous_vec_Y.mono fun _ hω ↦ (hω.comp continuous_fst).continuousAt)
    (fun p _ ↦ hMF.integrable_norm_pow_four_Y p.1) (fun p hp ↦ (hM p.1 hp.1.le).2)
    (fun p _ ω ↦ by
      rw [cboWeight_apply, neg_neg]
      exact Real.exp_le_exp.mpr (by nlinarith [hLow p.2 (Y p.1 ω)]))
    (fun p _ ω ↦ by
      rw [cboWeight_apply, neg_neg]
      exact Real.exp_le_exp.mpr (by nlinarith [hHigh p.2 (Y p.1 ω)]))
    ).congr (.of_forall fun p ↦ (hMF.mfInnerConsensus_eq_integral hE_cont p.1 p.2).symm)

/-- Strong predictability of the composed inner consensus process
`(t, ω) ↦ mfInnerConsensus P E β Y t (X t ω) k`. -/
theorem IsMeanFieldCBO.isStronglyPredictable_mfInner
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β) (k : Fin d) :
    IsStronglyPredictable ℱ (fun t ω ↦ mfInnerConsensus P E β Y t (X t ω) k) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact ((EuclideanSpace.proj k).continuous.comp
    (hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ)).stronglyMeasurable.comp_measurable
    (ℱ.measurable_fst_predictable.prodMk hMF.isStronglyPredictable_vec_X.measurable)

/-- Uniform norm bound on the mean-field inner consensus point in terms of `∫ ‖Y t‖ ∂P`. -/
theorem IsMeanFieldCBO.norm_mfInnerConsensus_le
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖mfInnerConsensus P E β Y t x‖ ≤ Real.exp (β * (cHigh - cLow)) * ∫ ω, ‖Y t ω‖ ∂P := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hcE : Continuous (fun y ↦ cboWeight E (-β) x y) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hE_cont.comp (continuous_const.prodMk continuous_id)))
  rw [hMF.mfInnerConsensus_eq_integral hE_cont t x]
  refine (norm_weighted_avg_le (P := P) (w := fun ω ↦ cboWeight E (-β) x (Y t ω))
    (cLo := Real.exp (β * cLow)) (cHi := Real.exp (β * cHigh)) (Real.exp_pos _)
    (hcE.stronglyMeasurable.comp_measurable (hMF.measurable_Y t)).aestronglyMeasurable
    (hMF.measurable_Y t).aestronglyMeasurable (hMF.integrable_norm_Y t)
    (fun ω ↦ by
      rw [cboWeight_apply, neg_neg]
      exact Real.exp_le_exp.mpr (by nlinarith [hLow x (Y t ω)]))
    (fun ω ↦ by
      rw [cboWeight_apply, neg_neg]
      exact Real.exp_le_exp.mpr (by nlinarith [hHigh x (Y t ω)]))
    ).trans_eq ?_
  rw [← Real.exp_sub]; congr 2; ring

private lemma IsMeanFieldCBO.mfOuterConsensus_eq_integral
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β) (t : ℝ≥0) :
    mfOuterConsensus P E α β X Y t =
      (∫ ω, cboWeight E α (X t ω) (mfInnerConsensus P E β Y t (X t ω)) ∂P)⁻¹ •
        ∫ ω, cboWeight E α (X t ω) (mfInnerConsensus P E β Y t (X t ω)) • X t ω ∂P := by
  have hcI : Continuous (fun x ↦ innerConsensus E β (P.map (Y t)) x) :=
    (hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ).comp
      (continuous_const.prodMk continuous_id)
  have hcW : Continuous (fun x ↦ cboWeight E α x (innerConsensus E β (P.map (Y t)) x)) :=
    Real.continuous_exp.comp (continuous_const.mul (hE_cont.comp (continuous_id.prodMk hcI)))
  have hcWx : Continuous (fun x ↦ cboWeight E α x (innerConsensus E β (P.map (Y t)) x) • x) :=
    hcW.smul continuous_id
  rw [mfOuterConsensus_apply, outerConsensus_apply,
    integral_map (hMF.measurable_X t).aemeasurable hcW.aestronglyMeasurable,
    integral_map (hMF.measurable_X t).aemeasurable hcWx.aestronglyMeasurable]; rfl

/-- Continuity of the mean-field outer consensus trajectory `t ↦ mfOuterConsensus P E α β X Y t`
under bounded continuous objective `E` and `0 ≤ α, 0 ≤ β`. -/
theorem IsMeanFieldCBO.continuous_mfOuterConsensus
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Continuous (mfOuterConsensus P E α β X Y) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hcW : Continuous (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
      cboWeight E α p.2 (mfInnerConsensus P E β Y p.1 p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (hE_cont.comp
      (continuous_snd.prodMk (hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ))))
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨M, hM_nn, hM⟩ := hMF.exists_fourthMoment_X_Y (t₀ + 1)
  have hU : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds (lt_add_one t₀)
  exact (continuousAt_weighted_avg (P := P)
    (w := fun t ω ↦ cboWeight E α (X t ω) (mfInnerConsensus P E β Y t (X t ω)))
    (Z := X) (cLo := Real.exp (-α * cHigh)) (cHi := Real.exp (-α * cLow))
    hU (Real.exp_pos _) hM_nn
    (fun t _ ↦
      ((hcW.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable
        (hMF.measurable_X t)).aestronglyMeasurable)
    (fun t _ ↦ (hMF.measurable_X t).aestronglyMeasurable)
    (hMF.ae_continuous_vec_X.mono fun _ hω ↦ (hcW.comp (continuous_id.prodMk hω)).continuousAt)
    (hMF.ae_continuous_vec_X.mono fun _ hω ↦ hω.continuousAt)
    (fun t _ ↦ hMF.integrable_norm_pow_four_X t) (fun t ht ↦ (hM t ht.le).1)
    (fun _ _ _ ↦ le_cboWeight hα (hHigh _ _)) (fun _ _ _ ↦ cboWeight_le hα (hLow _ _))).congr
    (.of_forall fun t ↦ (hMF.mfOuterConsensus_eq_integral hE_cont hLow hHigh hβ t).symm)

/-- Norm bound on the mean-field outer consensus point in terms of `∫ ‖X t‖ ∂P`. -/
theorem IsMeanFieldCBO.norm_mfOuterConsensus_le
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (t : ℝ≥0) :
    ‖mfOuterConsensus P E α β X Y t‖ ≤ Real.exp (α * (cHigh - cLow)) * ∫ ω, ‖X t ω‖ ∂P := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hcI : Continuous (fun x ↦ mfInnerConsensus P E β Y t x) :=
    (hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ).comp
      (continuous_const.prodMk continuous_id)
  have hcW : Continuous (fun x ↦ cboWeight E α x (mfInnerConsensus P E β Y t x)) :=
    Real.continuous_exp.comp (continuous_const.mul (hE_cont.comp (continuous_id.prodMk hcI)))
  rw [hMF.mfOuterConsensus_eq_integral hE_cont hLow hHigh hβ t]
  refine (norm_weighted_avg_le (P := P)
    (w := fun ω ↦ cboWeight E α (X t ω) (mfInnerConsensus P E β Y t (X t ω)))
    (cLo := Real.exp (-α * cHigh)) (cHi := Real.exp (-α * cLow)) (Real.exp_pos _)
    (hcW.stronglyMeasurable.comp_measurable (hMF.measurable_X t)).aestronglyMeasurable
    (hMF.measurable_X t).aestronglyMeasurable (hMF.integrable_norm_X t)
    (fun _ ↦ le_cboWeight hα (hHigh _ _)) (fun _ ↦ cboWeight_le hα (hLow _ _))).trans_eq ?_
  rw [← Real.exp_sub]; congr 2; ring

/-- Strong predictability of the deterministic outer consensus coordinate process. -/
theorem IsMeanFieldCBO.isStronglyPredictable_mfOuter
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (k : Fin d) :
    IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ mfOuterConsensus P E α β X Y t k) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact ((EuclideanSpace.proj k).continuous.comp
    (hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ)).stronglyMeasurable.comp_measurable
    ℱ.measurable_fst_predictable

/-- Uniform norm bound on the outer consensus point over `[0, T]`. -/
theorem IsMeanFieldCBO.exists_bound_mfOuter
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (T : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ T, ‖mfOuterConsensus P E α β X Y s‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ).continuousOn (s := Set.Icc 0 T))
  exact ⟨K, (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le⟩), fun s hs ↦ hK s ⟨zero_le, hs⟩⟩

/-- Uniform norm bound on the inner consensus point over `[0, T] × ℝ^d`. -/
theorem IsMeanFieldCBO.exists_bound_mfInner
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β) (T : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ T, ∀ x, ‖mfInnerConsensus P E β Y s x‖ ≤ K := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  obtain ⟨M, _, hM⟩ := hMF.exists_fourthMoment_X_Y T
  refine ⟨Real.exp (β * (cHigh - cLow)) * (1 + M), by positivity, fun s hs x ↦ ?_⟩
  have h1Y : Integrable (fun ω' ↦ 1 + ‖Y s ω'‖ ^ 4) P :=
    (integrable_const (1 : ℝ)).add (hMF.integrable_norm_pow_four_Y s)
  have hint : ∫ ω', ‖Y s ω'‖ ∂P ≤ 1 + M := by
    have hle := integral_mono (hMF.integrable_norm_Y s) h1Y fun ω' ↦ by
      nlinarith [sq_nonneg (‖Y s ω'‖ - 1), sq_nonneg (‖Y s ω'‖ ^ 2 - 1), norm_nonneg (Y s ω')]
    rw [integral_add (integrable_const (1 : ℝ)) (hMF.integrable_norm_pow_four_Y s),
      integral_const, probReal_univ, one_smul] at hle
    linarith [(hM s hs).2]
  exact (hMF.norm_mfInnerConsensus_le hE_cont hLow hHigh hβ s x).trans
    (mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le)

private lemma sq_mul_coord_sub_le {c K : ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ K) (k : Fin d) :
    (c * (u k - v k)) ^ 2 ≤ 2 * c ^ 2 * (1 + K ^ 2) * (1 + ‖u‖ ^ 4) := by
  have h1 : (u k - v k) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [← sq_abs (u k - v k)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) k) 2
  have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + K) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  have h4 : ‖u‖ ^ 2 ≤ 1 + ‖u‖ ^ 4 := by nlinarith [sq_nonneg (‖u‖ ^ 2 - 1)]
  have hbase : (u k - v k) ^ 2 ≤ 2 * (1 + K ^ 2) * (1 + ‖u‖ ^ 4) := by
    nlinarith [sq_nonneg (‖u‖ - K), sq_nonneg K, pow_nonneg (norm_nonneg u) 4]
  rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hbase (sq_nonneg c)).trans_eq (by ring)

/-- Each coordinate diffusion coefficient of the `X`-SDE lies in `BrownianIntegrable ℱ P`. -/
theorem IsMeanFieldCBO.brownianIntegrable_diffX
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (k : Fin d) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ sig * (X s ω k - mfOuterConsensus P E α β X Y s k)) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ sig * (X s ω k - mfOuterConsensus P E α β X Y s k)) :=
    ((hMF.isStronglyPredictable_X k).sub
      (hMF.isStronglyPredictable_mfOuter hE_cont hLow hHigh hα hβ k)).const_mul sig
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨M, _, hM⟩ := hMF.exists_fourthMoment_X_Y T
  obtain ⟨K, _, hK⟩ := hMF.exists_bound_mfOuter hE_cont hLow hHigh hα hβ T
  exact memLp_prod_of_fourthMoment_dom (Φ := fun s ω ↦ ‖X s ω‖) T (A := 2 * sig ^ 2 * (1 + K ^ 2))
    (M := M) (by positivity) hpred (fun s _ ↦ hMF.integrable_norm_pow_four_X s)
    (fun s hs ↦ (hM s hs).1) fun s hs ω ↦ sq_mul_coord_sub_le (hK s hs) k

/-- Each coordinate diffusion coefficient of the `Y`-SDE lies in `BrownianIntegrable ℱ P`. -/
theorem IsMeanFieldCBO.brownianIntegrable_diffY
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β) (k : Fin d) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ sig * (Y s ω k - mfInnerConsensus P E β Y s (X s ω) k)) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ sig * (Y s ω k - mfInnerConsensus P E β Y s (X s ω) k)) :=
    ((hMF.isStronglyPredictable_Y k).sub
      (hMF.isStronglyPredictable_mfInner hE_cont hLow hHigh hβ k)).const_mul sig
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨M, _, hM⟩ := hMF.exists_fourthMoment_X_Y T
  obtain ⟨K, _, hK⟩ := hMF.exists_bound_mfInner hE_cont hLow hHigh hβ T
  exact memLp_prod_of_fourthMoment_dom (Φ := fun s ω ↦ ‖Y s ω‖) T (A := 2 * sig ^ 2 * (1 + K ^ 2))
    (M := M) (by positivity) hpred (fun s _ ↦ hMF.integrable_norm_pow_four_Y s)
    (fun s hs ↦ (hM s hs).2) fun s hs ω ↦ sq_mul_coord_sub_le (hK s hs (X s ω)) k

/-- Any continuous function `f : ℝ≥0 → ℝ` is `nnvolume`-integrable on `Set.Iic T`. -/
theorem integrableOn_Iic_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Set.Iic T) nnvolume := by
  have := isFiniteMeasure_nnvolume_Ioc T
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Set.Icc 0 T))
  rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hB s ⟨zero_le, hs.2⟩

/-- Pathwise `nnvolume`-integrability on `Iic T` of each coordinate drift of the `X`-SDE. -/
theorem IsMeanFieldCBO.ae_integrableOn_driftX
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (k : Fin d) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ -lam * (X s ω k - mfOuterConsensus P E α β X Y s k)) (Set.Iic T) nnvolume := by
  have hcM : Continuous (fun s ↦ mfOuterConsensus P E α β X Y s k) :=
    (EuclideanSpace.proj k).continuous.comp
      (hMF.continuous_mfOuterConsensus hE_cont hLow hHigh hα hβ)
  filter_upwards [hMF.ae_continuous_X k] with ω hω
  exact integrableOn_Iic_of_continuous (continuous_const.mul (hω.sub hcM)) T

/-- Pathwise `nnvolume`-integrability on `Iic T` of each coordinate drift of the `Y`-SDE. -/
theorem IsMeanFieldCBO.ae_integrableOn_driftY
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh) (hβ : 0 ≤ β)
    (k : Fin d) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ -lam * (Y s ω k - mfInnerConsensus P E β Y s (X s ω) k))
      (Set.Iic T) nnvolume := by
  have hcI : Continuous (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
      mfInnerConsensus P E β Y p.1 p.2 k) :=
    (EuclideanSpace.proj k).continuous.comp
      (hMF.continuous_mfInnerConsensus hE_cont hLow hHigh hβ)
  filter_upwards [hMF.ae_continuous_Y k, hMF.ae_continuous_vec_X] with ω hYω hXω
  exact integrableOn_Iic_of_continuous
    (continuous_const.mul (hYω.sub (hcI.comp (continuous_id.prodMk hXω)))) T

end MeanFieldSystem

/-! ### Variance Functions -/

section Variance

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Outer mean-field variance `V^X(t) = E[‖X_t - x*‖²]`. -/
@[expose] noncomputable def varianceX (P : Measure Ω) (xStar : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : ℝ := ∫ ω, ‖X t ω - xStar‖ ^ 2 ∂P

lemma varianceX_def (P : Measure Ω) (xStar : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    varianceX P xStar X t = ∫ ω, ‖X t ω - xStar‖ ^ 2 ∂P := rfl

@[simp, grind =]
lemma varianceX_apply (P : Measure Ω) (xStar : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    varianceX P xStar X t = ∫ ω, ‖X t ω - xStar‖ ^ 2 ∂P := rfl

/-- The outer variance function `varianceX` is everywhere nonnegative. -/
theorem varianceX_nonneg (P : Measure Ω) (xStar : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : 0 ≤ varianceX P xStar X t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Inner mean-field variance `V^Y(t) = E[‖Y_t - y*‖²]`. -/
@[expose] noncomputable def varianceY (P : Measure Ω) (yStar : EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : ℝ := ∫ ω, ‖Y t ω - yStar‖ ^ 2 ∂P

lemma varianceY_def (P : Measure Ω) (yStar : EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    varianceY P yStar Y t = ∫ ω, ‖Y t ω - yStar‖ ^ 2 ∂P := rfl

@[simp, grind =]
lemma varianceY_apply (P : Measure Ω) (yStar : EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    varianceY P yStar Y t = ∫ ω, ‖Y t ω - yStar‖ ^ 2 ∂P := rfl

/-- The inner variance function `varianceY` is everywhere nonnegative. -/
theorem varianceY_nonneg (P : Measure Ω) (yStar : EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : 0 ≤ varianceY P yStar Y t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Cumulative mean-field variance `V(t) = V^X(t) + V^Y(t)`. -/
@[expose] noncomputable def variance (P : Measure Ω) (xStar yStar : EuclideanSpace ℝ (Fin d))
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : ℝ :=
  varianceX P xStar X t + varianceY P yStar Y t

lemma variance_def (P : Measure Ω) (xStar yStar : EuclideanSpace ℝ (Fin d))
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    variance P xStar yStar X Y t = varianceX P xStar X t + varianceY P yStar Y t := rfl

@[simp, grind =]
lemma variance_apply (P : Measure Ω) (xStar yStar : EuclideanSpace ℝ (Fin d))
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    variance P xStar yStar X Y t = varianceX P xStar X t + varianceY P yStar Y t := rfl

/-- The cumulative variance function `variance` is everywhere nonnegative. -/
theorem variance_nonneg (P : Measure Ω) (xStar yStar : EuclideanSpace ℝ (Fin d))
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : 0 ≤ variance P xStar yStar X Y t :=
  add_nonneg (varianceX_nonneg P xStar X t) (varianceY_nonneg P yStar Y t)

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma norm_sub_sq_le_sq {K : ℝ} {u v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ K) :
    ‖u - v‖ ^ 2 ≤ 2 * (1 + K ^ 2) * (1 + ‖u‖ ^ 2) := by
  have h1 : ‖u - v‖ ^ 2 ≤ (‖u‖ + K) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  nlinarith [sq_nonneg (‖u‖ - K), sq_nonneg K, sq_nonneg ‖u‖]

/-- Uniform fourth-moment integrability and bound for the `X`-marginal over `[0, T]`. -/
theorem IsMeanFieldCBO.exists_fourthMoment_X (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    (T : ℝ≥0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T,
      Integrable (fun ω ↦ ‖X s ω‖ ^ 4) P ∧ ∫ ω, ‖X s ω‖ ^ 4 ∂P ≤ M := by
  obtain ⟨M, hM_nn, hM⟩ := hMF.exists_fourthMoment_X_Y T
  exact ⟨M, hM_nn, fun s hs ↦ ⟨hMF.integrable_norm_pow_four_X s, (hM s hs).1⟩⟩

/-- Uniform fourth-moment integrability and bound for the `Y`-marginal over `[0, T]`. -/
theorem IsMeanFieldCBO.exists_fourthMoment_Y (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    (T : ℝ≥0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T,
      Integrable (fun ω ↦ ‖Y s ω‖ ^ 4) P ∧ ∫ ω, ‖Y s ω‖ ^ 4 ∂P ≤ M := by
  obtain ⟨M, hM_nn, hM⟩ := hMF.exists_fourthMoment_X_Y T
  exact ⟨M, hM_nn, fun s hs ↦ ⟨hMF.integrable_norm_pow_four_Y s, (hM s hs).2⟩⟩

private lemma continuous_integral_norm_sub_sq [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (zStar : EuclideanSpace ℝ (Fin d))
    (hZ_m : ∀ t, Measurable (Z t)) (hZ_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hZ4 : ∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T,
      Integrable (fun ω ↦ ‖Z t ω‖ ^ 4) P ∧ ∫ ω, ‖Z t ω‖ ^ 4 ∂P ≤ M) :
    Continuous (fun t ↦ ∫ ω, ‖Z t ω - zStar‖ ^ 2 ∂P) := by
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨M, hM_nn, hM⟩ := hZ4 (t₀ + 1)
  have hU : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds (lt_add_one t₀)
  exact continuousAt_integral_of_fourthMoment (Φ := fun t ω ↦ ‖Z t ω‖)
    (C := 2 * (1 + ‖zStar‖ ^ 2)) (M := M) hU (by positivity) hM_nn
    (fun t _ ↦ (((hZ_m t).sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
    (hZ_c.mono fun _ hω ↦ (((hω.sub continuous_const).norm).pow 2).continuousAt)
    (fun t ht ↦ (hM t ht.le).1) (fun t ht ↦ (hM t ht.le).2) fun t _ ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_le_sq le_rfl

/-- Continuity of the outer mean-field variance `t ↦ varianceX P xStar X t`. -/
theorem IsMeanFieldCBO.continuous_varianceX (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    (xStar : EuclideanSpace ℝ (Fin d)) : Continuous (varianceX P xStar X) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact continuous_integral_norm_sub_sq xStar hMF.measurable_X hMF.ae_continuous_vec_X
    hMF.exists_fourthMoment_X

/-- Continuity of the inner mean-field variance `t ↦ varianceY P yStar Y t`. -/
theorem IsMeanFieldCBO.continuous_varianceY (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    (yStar : EuclideanSpace ℝ (Fin d)) : Continuous (varianceY P yStar Y) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact continuous_integral_norm_sub_sq yStar hMF.measurable_Y hMF.ae_continuous_vec_Y
    hMF.exists_fourthMoment_Y

/-- Continuity of the cumulative mean-field variance `t ↦ variance P xStar yStar X Y t`. -/
theorem IsMeanFieldCBO.continuous_variance (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    (xStar yStar : EuclideanSpace ℝ (Fin d)) : Continuous (variance P xStar yStar X Y) :=
  (hMF.continuous_varianceX xStar).add (hMF.continuous_varianceY yStar)

end Variance

end Papers.arxiv_2407_17373

end
