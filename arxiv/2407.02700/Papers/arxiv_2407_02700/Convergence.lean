module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Nilton Rojas, Espinoza J. B.,
   Luis Huamanchumo, "A simple algorithm for output range analysis for deep neural networks",
   arXiv:2407.02700 (v1), https://arxiv.org/abs/2407.02700. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2407_02700.SimulatedAnnealing

/-!
# Unconditional Range Convergence, Running Extrema, and Benchmark Applications

This module establishes the unconditional convergence theory for constrained simulated annealing and
specializes Algorithm 1's running extrema to neural networks and benchmark test functions:

1. **Unconditional convergence in probability (Corollary 1)**: `tendstoInMeasure_saProcessLaw`
   showing that for any continuous objective `F` on a nondegenerate hypercube `BoxState l u` and
   any positive cooling schedule $T_i \to 0$ (including both logarithmic cooling and geometric
   cooling `tendstoInMeasure_saProcessLaw_geom`), `F (ω i)` converges in probability to
   `boxMinVal F`.
2. **Running extrema and almost-sure convergence**: `runningMin` and `runningMax` tracking the best
   objective values along Algorithm 1's sample paths, together with almost-sure convergence
   `ae_tendsto_runningMin` and `ae_tendsto_runningMax`.
3. **Neural-network and benchmark instantiations**: `ae_tendsto_runningMin_resNet`,
   `ae_tendsto_runningMax_resNet`, `ae_tendsto_runningMin_feedforward`,
   `ae_tendsto_runningMin_doubleWell`, `ae_tendsto_runningMin_ackley`,
   `ae_tendsto_runningMin_dropWave`, and `ae_tendsto_runningMin_multiGlobalMin`.

## Main declarations

* `Papers.«arxiv-2407.02700».tendstoInMeasure_saProcessLaw`,
  `Papers.«arxiv-2407.02700».tendstoInMeasure_saProcessLaw_geom`.
* `Papers.«arxiv-2407.02700».runningMin`, `Papers.«arxiv-2407.02700».runningMax`,
  `Papers.«arxiv-2407.02700».tendstoInMeasure_runningMin`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMin`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMax`.
* `Papers.«arxiv-2407.02700».ae_tendsto_runningMin_resNet`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMax_resNet`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMin_feedforward`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMin_doubleWell`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMin_ackley`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMin_dropWave`,
  `Papers.«arxiv-2407.02700».ae_tendsto_runningMin_multiGlobalMin`.

## Source correspondence

* `arXiv:2407.02700v1` (`main__1_.tex`):
  * Section `\label{SA}`: Corollary `\label{Corollary}` (`tendstoInMeasure_saProcessLaw`,
    `tendstoInMeasure_saProcessLaw_geom`) and minimization/maximization duality
    (`boxMaxVal_eq_neg_boxMinVal_neg`, `ae_tendsto_runningMax`).
  * Section `\label{Derivation}` and Algorithm `\label{alg:algorithm}`: `runningMin`,
    `runningMax`, `tendstoInMeasure_runningMin`, `ae_tendsto_runningMin`.
  * Section `\label{Experimentacion}`: `ae_tendsto_runningMin_ackley` (`\eqref{AckleyFunction}`),
    `ae_tendsto_runningMin_dropWave` (`\eqref{DropWaveFunction}`),
    `ae_tendsto_runningMin_multiGlobalMin` (`\eqref{MultipleGlobalMinimaFunction}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2407_02700

/-! ### 1. Unconditional Convergence in Probability and Running Extrema -/

section ConvergenceInProbabilityAndRunningExtrema

private lemma saKernel_staircase_step {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℝ} (hT : 0 < T)
    {ε r δ : ℝ} (hr : ε / 2 ≤ r) (hδ : 0 < δ) {p : ℝ} (hp_pos : 0 < p)
    (hp_le : ∀ x : BoxState l u,
      ENNReal.ofReal p ≤
        reflectedGaussianMeasure hlu σ x {y | F y - boxMinVal F < ε / 2})
    (μ : Measure (BoxState l u)) [IsProbabilityMeasure μ] :
    let fmin := boxMinVal F
    (saKernel F σ T ∘ₘ μ).real {x | r + δ ≤ F x - fmin} ≤
      (1 - p) * μ.real {x | r ≤ F x - fmin} + Real.exp (-δ / T) := by
  intro fmin
  let A : Set (BoxState l u) := {y | F y - fmin < ε / 2}
  let Sr : Set (BoxState l u) := {x | r ≤ F x - fmin}
  let Srd : Set (BoxState l u) := {x | r + δ ≤ F x - fmin}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt (hF.measurable.sub measurable_const) measurable_const
  have hSr_meas : MeasurableSet Sr :=
    measurableSet_le measurable_const (hF.measurable.sub measurable_const)
  have hSrd_meas : MeasurableSet Srd :=
    measurableSet_le measurable_const (hF.measurable.sub measurable_const)
  have hp1 : p ≤ 1 := by
    obtain ⟨x⟩ := nonempty_boxState fun j ↦ (hlu j).le
    have h1 : ENNReal.ofReal p ≤ 1 := (hp_le x).trans prob_le_one
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rwa [ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_one] at htr
  have : IsMarkovKernel (saKernel F σ T) := isMarkovKernel_saKernel hF.measurable hlu hσ T
  have h_in : ∀ x ∈ Sr, saKernel F σ T x Srd ≤ ENNReal.ofReal (1 - p) := fun x hx ↦ by
    have hA_disj : Disjoint A Srd := by
      rw [Set.disjoint_left]
      intro y hyA hyS
      change F y - fmin < ε / 2 at hyA
      change r + δ ≤ F y - fmin at hyS
      linarith
    have hA_acc : ENNReal.ofReal p ≤ saKernel F σ T x A := by
      rw [saKernel_apply' hF.measurable hlu hσ hT x hA_meas]
      refine le_trans ?_ le_self_add
      calc ENNReal.ofReal p
        _ ≤ reflectedGaussianMeasure hlu σ x A := hp_le x
        _ = ∫⁻ y in A, foldedGaussianDensity l u σ x y ∂(volumeBox l u) := by
            rw [reflectedGaussianMeasure_eq_withDensity hlu hσ x, withDensity_apply _ hA_meas]
        _ = ∫⁻ y in A, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
              ∂(volumeBox l u) := by
            refine setLIntegral_congr_fun hA_meas fun y hy ↦ ?_
            have hx_val : r ≤ F x - fmin := hx
            have hy_val : F y - fmin < ε / 2 := hy
            have hfyx : F y ≤ F x := by linarith
            rw [acceptProb_eq_one_of_le F T hfyx, ENNReal.ofReal_one, one_mul]
    calc saKernel F σ T x Srd
      _ ≤ saKernel F σ T x Aᶜ := measure_mono hA_disj.subset_compl_left
      _ = 1 - saKernel F σ T x A := by
          rw [measure_compl hA_meas (measure_ne_top _ _), measure_univ]
      _ ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left hA_acc 1
      _ = ENNReal.ofReal (1 - p) := by rw [ENNReal.ofReal_sub 1 hp_pos.le, ENNReal.ofReal_one]
  have h_out : ∀ x ∉ Sr, saKernel F σ T x Srd ≤ ENNReal.ofReal (Real.exp (-δ / T)) := fun x hx ↦ by
    have hx_lt : F x - fmin < r := not_le.mp hx
    have hx_not_Srd : x ∉ Srd := by
      intro hxS
      change r + δ ≤ F x - fmin at hxS
      linarith
    rw [saKernel_apply' hF.measurable hlu hσ hT x hSrd_meas, indicator_of_notMem hx_not_Srd,
      zero_mul, add_zero]
    calc ∫⁻ y in Srd, ENNReal.ofReal (acceptProb F T x y) * foldedGaussianDensity l u σ x y
          ∂(volumeBox l u)
      _ ≤ ∫⁻ y in Srd, ENNReal.ofReal (Real.exp (-δ / T)) * foldedGaussianDensity l u σ x y
            ∂(volumeBox l u) := by
          refine setLIntegral_mono_ae
            (measurable_const.mul (measurable_foldedGaussianDensity l u σ x)).aemeasurable
            (ae_of_all _ fun y hy ↦ ?_)
          have hy_ge : r + δ ≤ F y - fmin := hy
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by
            rw [acceptProb_def]
            refine Real.exp_le_exp.mpr ?_
            have hxy : F x - F y ≤ -δ := by linarith
            calc (1 / T) * min 0 (F x - F y)
              _ ≤ (1 / T) * (-δ) := mul_le_mul_of_nonneg_left (min_le_of_right_le hxy)
                  (one_div_nonneg.mpr hT.le)
              _ = -δ / T := by ring)) le_rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-δ / T)) * foldedGaussianDensity l u σ x y
            ∂(volumeBox l u) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (-δ / T)) * ∫⁻ y, foldedGaussianDensity l u σ x y
            ∂(volumeBox l u) :=
          lintegral_const_mul _ (measurable_foldedGaussianDensity l u σ x)
      _ = ENNReal.ofReal (Real.exp (-δ / T)) := by
          rw [lintegral_foldedGaussianDensity_eq_one hlu hσ x, mul_one]
  have henn : (saKernel F σ T ∘ₘ μ) Srd ≤
      ENNReal.ofReal (1 - p) * μ Sr + ENNReal.ofReal (Real.exp (-δ / T)) := by
    rw [Measure.bind_apply hSrd_meas (saKernel F σ T).aemeasurable]
    have hsplit : (∫⁻ x, saKernel F σ T x Srd ∂μ) =
        (∫⁻ x in Sr, saKernel F σ T x Srd ∂μ) + (∫⁻ x in Srᶜ, saKernel F σ T x Srd ∂μ) :=
      (lintegral_add_compl _ hSr_meas).symm
    rw [hsplit]
    refine add_le_add ?_ ?_
    · calc ∫⁻ x in Sr, saKernel F σ T x Srd ∂μ
        _ ≤ ∫⁻ _ in Sr, ENNReal.ofReal (1 - p) ∂μ :=
            setLIntegral_mono_ae (by fun_prop) (ae_of_all _ h_in)
        _ = ENNReal.ofReal (1 - p) * μ Sr := setLIntegral_const _ _
    · calc ∫⁻ x in Srᶜ, saKernel F σ T x Srd ∂μ
        _ ≤ ∫⁻ _ in Srᶜ, ENNReal.ofReal (Real.exp (-δ / T)) ∂μ :=
            setLIntegral_mono_ae (by fun_prop) (ae_of_all _ h_out)
        _ = ENNReal.ofReal (Real.exp (-δ / T)) * μ Srᶜ := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp (-δ / T)) * 1 := mul_le_mul' le_rfl prob_le_one
        _ = ENNReal.ofReal (Real.exp (-δ / T)) := mul_one _
  have hfin : ENNReal.ofReal (1 - p) * μ Sr + ENNReal.ofReal (Real.exp (-δ / T)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Sr), ENNReal.ofReal_ne_top⟩
  have htr := ENNReal.toReal_mono hfin henn
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Sr))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def, ← measureReal_def] at htr

/-- **Corollary 1 (`\ref{Corollary}`) — Unconditional Convergence in Probability**: for any
continuous objective `F : BoxState l u → ℝ` on a nondegenerate hypercube, any positive proposal
variance `σ ≠ 0`, any initial probability distribution `μ₀`, and **any** positive temperature
schedule `T : ℕ → ℝ` converging to `0` (`∀ i, 0 < T i` and `Tendsto T atTop (𝓝 0)`), the
objective values along the simulated annealing trajectory converge in probability to `boxMinVal F`.
-/
theorem tendstoInMeasure_saProcessLaw {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    TendstoInMeasure (saProcessLaw μ₀ F hF.measurable hlu hσ T)
      (fun i ω ↦ F (ω i)) atTop (fun _ ↦ boxMinVal F) := by
  have hle : ∀ j, l j ≤ u j := fun j ↦ (hlu j).le
  have : Nonempty (BoxState l u) := nonempty_boxState hle
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let fmin := boxMinVal F
  have hm_eq : ∀ i : ℕ,
      (saProcessLaw μ₀ F hF.measurable hlu hσ T).real
          {ω | ε ≤ dist (F (ω i)) fmin} =
        (saMarginal μ₀ F σ T i).real {x | ε ≤ F x - fmin} := fun i ↦ by
    have hset : {ω : ℕ → BoxState l u | ε ≤ dist (F (ω i)) fmin} =
        (fun ω ↦ ω i) ⁻¹' {x : BoxState l u | ε ≤ F x - fmin} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (boxMinVal_le hF (ω i))), fmin]
    have hmeas_S : MeasurableSet {x : BoxState l u | ε ≤ F x - fmin} :=
      measurableSet_le measurable_const (hF.measurable.sub measurable_const)
    rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply i) hmeas_S,
      saProcessLaw_map_eval μ₀ F hF.measurable hlu hσ T i, ← measureReal_def]
  rw [show (fun i ↦ (saProcessLaw μ₀ F hF.measurable hlu hσ T).real
      {ω | ε ≤ dist (F (ω i)) (boxMinVal F)}) =
    fun i ↦ (saMarginal μ₀ F σ T i).real {x | ε ≤ F x - fmin} from funext hm_eq]
  refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  let A : Set (BoxState l u) := {y | F y - fmin < ε / 2}
  have hA_open : IsOpen A := isOpen_lt (hF.sub continuous_const) continuous_const
  obtain ⟨xmin, hxmin⟩ := exists_eq_boxMinVal hle hF
  have hA_ne : A.Nonempty := ⟨xmin, by change F xmin - fmin < ε / 2; rw [hxmin, sub_self]; linarith⟩
  have hvolA_pos : 0 < volumeBox l u A := volumeBox_pos_of_isOpen_nonempty hlu hA_open hA_ne
  have hvolA_ne_top : volumeBox l u A ≠ ⊤ := measure_ne_top (volumeBox l u) A
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_le_foldedGaussianDensity hlu hσ
  let p : ℝ := c₀ * (volumeBox l u A).toReal
  have hp_pos : 0 < p := mul_pos hc₀_pos (ENNReal.toReal_pos hvolA_pos.ne' hvolA_ne_top)
  have hp_le : ∀ x : BoxState l u,
      ENNReal.ofReal p ≤ reflectedGaussianMeasure hlu σ x A := fun x ↦ by
    rw [reflectedGaussianMeasure_eq_withDensity hlu hσ x, withDensity_apply _ hA_open.measurableSet]
    calc ENNReal.ofReal p
      _ = ENNReal.ofReal c₀ * volumeBox l u A := by
          dsimp [p]
          rw [ENNReal.ofReal_mul hc₀_pos.le, ENNReal.ofReal_toReal hvolA_ne_top]
      _ = ∫⁻ _ in A, ENNReal.ofReal c₀ ∂(volumeBox l u) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in A, foldedGaussianDensity l u σ x y ∂(volumeBox l u) :=
          setLIntegral_mono_ae (measurable_foldedGaussianDensity l u σ x).aemeasurable
            (ae_of_all _ fun y _ ↦ hc₀_le x y)
  have hp1 : p ≤ 1 := by
    obtain ⟨x₀⟩ := nonempty_boxState hle
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top ((hp_le x₀).trans prob_le_one)
    rwa [ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_one] at htr
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p_lt1 : 1 - p < 1 := sub_lt_self 1 hp_pos
  obtain ⟨K₀, hK₀⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h1p_nn h1p_lt1).eventually
      (Iio_mem_nhds (half_pos hη))).exists_forall_of_atTop
  let K : ℕ := max K₀ 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K₀ 1)
  have hK_pow : (1 - p) ^ K < η / 2 := hK₀ K (le_max_left K₀ 1)
  let δ : ℝ := ε / (2 * (K : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hexp_lim : Tendsto (fun m : ℕ ↦ Real.exp (-δ / T m)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ (T m)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT_lim
          (Eventually.of_forall hT_pos))
    have hneg : Tendsto (fun m : ℕ ↦ (-δ) * (T m)⁻¹) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_iff_pos.mpr hδ_pos)).mpr hinv
    have hlim := Real.tendsto_exp_atBot.comp hneg
    exact hlim.congr fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [neg_div, neg_mul, div_eq_mul_inv]
  obtain ⟨N, hN⟩ := (hexp_lim.eventually (Iio_mem_nhds (by positivity :
    0 < η / (2 * (K : ℝ))))).exists_forall_of_atTop
  refine ⟨N + K, fun m hm ↦ ?_⟩
  let n : ℕ := m - K
  have hn_ge : N ≤ n := by omega
  have hm_eq_nk : m = n + K := by omega
  have hstair : ∀ k : ℕ,
      (saMarginal μ₀ F σ T (n + k)).real {x | ε / 2 + (k : ℝ) * δ ≤ F x - fmin} ≤
        (1 - p) ^ k + ∑ j ∈ Finset.range k, Real.exp (-δ / T (n + j)) := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
      have : IsProbabilityMeasure (saMarginal μ₀ F σ T n) :=
        isProbabilityMeasure_saMarginal μ₀ F hF.measurable hlu hσ T n
      calc (saMarginal μ₀ F σ T n).real {x | ε / 2 + 0 * δ ≤ F x - fmin}
        _ ≤ (saMarginal μ₀ F σ T n).real Set.univ :=
            MeasureTheory.measureReal_mono (subset_univ _)
        _ = 1 := probReal_univ
    | succ k ih =>
      have : IsProbabilityMeasure (saMarginal μ₀ F σ T (n + k)) :=
        isProbabilityMeasure_saMarginal μ₀ F hF.measurable hlu hσ T (n + k)
      have hstep := saKernel_staircase_step hlu hF hσ (hT_pos (n + k))
        (by linarith [show (0 : ℝ) ≤ (k : ℝ) * δ by positivity] : ε / 2 ≤ ε / 2 + (k : ℝ) * δ)
        hδ_pos hp_pos hp_le (saMarginal μ₀ F σ T (n + k))
      have hset_eq :
          {x : BoxState l u | ε / 2 + ((k + 1 : ℕ) : ℝ) * δ ≤ F x - fmin} =
            {x : BoxState l u | (ε / 2 + (k : ℝ) * δ) + δ ≤ F x - fmin} := by
        ext x
        push_cast
        simp only [mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [show n + (k + 1) = (n + k) + 1 by omega, saMarginal_succ, hset_eq]
      calc (saKernel F σ (T (n + k)) ∘ₘ saMarginal μ₀ F σ T (n + k)).real
            {x | (ε / 2 + (k : ℝ) * δ) + δ ≤ F x - fmin}
        _ ≤ (1 - p) * (saMarginal μ₀ F σ T (n + k)).real {x | ε / 2 + (k : ℝ) * δ ≤ F x - fmin} +
              Real.exp (-δ / T (n + k)) := hstep
        _ ≤ (1 - p) * ((1 - p) ^ k + ∑ j ∈ Finset.range k, Real.exp (-δ / T (n + j))) +
              Real.exp (-δ / T (n + k)) :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih h1p_nn) _
        _ ≤ (1 - p) ^ (k + 1) + ∑ j ∈ Finset.range k, Real.exp (-δ / T (n + j)) +
              Real.exp (-δ / T (n + k)) := by
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, Real.exp (-δ / T (n + j)) :=
              Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
            rw [pow_succ']
            nlinarith [mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 by linarith) hsum_nn]
        _ = (1 - p) ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), Real.exp (-δ / T (n + j)) := by
            rw [Finset.sum_range_succ, add_assoc]
  have hrK : ε / 2 + (K : ℝ) * δ = ε := by
    dsimp only [δ]
    have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp [hKr]
    ring
  have hsum_lt : ∑ j ∈ Finset.range K, Real.exp (-δ / T (n + j)) < η / 2 := by
    calc ∑ j ∈ Finset.range K, Real.exp (-δ / T (n + j))
      _ < ∑ _j ∈ Finset.range K, (η / (2 * (K : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK_pos.ne')
            fun j _ ↦ hN (n + j) (by omega)
      _ = (K : ℝ) * (η / (2 * (K : ℝ))) := by simp
      _ = η / 2 := by
          have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
          field_simp [hKr]
  have hfinal := hstair K
  rw [← hm_eq_nk, hrK] at hfinal
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Corollary 1 specialized to geometric cooling schedules $T_i = T_0 \delta^i$ ($T_0 > 0$,
$0 < \delta < 1$): even though total variation convergence to `boltzmannTarget` fails
(`exists_geomCooling_not_tendsto_tvDist_saMarginal`), `F (ω i)` still converges in probability to
`boxMinVal F`. -/
theorem tendstoInMeasure_saProcessLaw_geom {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T₀ δ : ℝ} (hT₀ : 0 < T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let T : ℕ → ℝ := fun i ↦ T₀ * δ ^ i
    TendstoInMeasure (saProcessLaw μ₀ F hF.measurable hlu hσ T)
      (fun i ω ↦ F (ω i)) atTop (fun _ ↦ boxMinVal F) :=
  tendstoInMeasure_saProcessLaw hlu hF hσ μ₀ (fun i ↦ mul_pos hT₀ (pow_pos hδ0 i))
    (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).const_mul T₀)

/-- Running minimum recorded along a trajectory `ω : ℕ → α` of an objective `F : α → ℝ`. -/
noncomputable def runningMin {α : Type*} (F : α → ℝ) (ω : ℕ → α) : ℕ → ℝ
  | 0 => F (ω 0)
  | n + 1 => min (runningMin F ω n) (F (ω (n + 1)))

/-- Initial value of `runningMin F ω` equals `F (ω 0)`. -/
@[simp, grind =]
theorem runningMin_zero {α : Type*} (F : α → ℝ) (ω : ℕ → α) :
    runningMin F ω 0 = F (ω 0) :=
  rfl

/-- Recursive step of `runningMin F ω`. -/
@[simp, grind =]
theorem runningMin_succ {α : Type*} (F : α → ℝ) (ω : ℕ → α) (n : ℕ) :
    runningMin F ω (n + 1) = min (runningMin F ω n) (F (ω (n + 1))) :=
  rfl

/-- `runningMin F ω` is monotone nonincreasing (`Antitone`) in the iteration index. -/
theorem runningMin_antitone {α : Type*} (F : α → ℝ) (ω : ℕ → α) : Antitone (runningMin F ω) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_left _ _

/-- At every iteration `n`, `runningMin F ω n ≤ F (ω n)`. -/
theorem runningMin_le_eval {α : Type*} (F : α → ℝ) (ω : ℕ → α) (n : ℕ) :
    runningMin F ω n ≤ F (ω n) := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_right _ _

/-- For any continuous `F : BoxState l u → ℝ`, `boxMinVal F ≤ runningMin F ω n` everywhere. -/
theorem boxMinVal_le_runningMin {d : ℕ} {l u : Fin d → ℝ} {F : BoxState l u → ℝ}
    (hF : Continuous F) (ω : ℕ → BoxState l u) (n : ℕ) :
    boxMinVal F ≤ runningMin F ω n := by
  induction n with
  | zero => exact boxMinVal_le hF (ω 0)
  | succ n ih => exact le_min ih (boxMinVal_le hF (ω (n + 1)))

/-- Measurability of the time-`n` running minimum `ω ↦ runningMin F ω n` when `F` is measurable. -/
theorem measurable_runningMin {α : Type*} [MeasurableSpace α] {F : α → ℝ} (hF : Measurable F)
    (n : ℕ) : Measurable (fun ω ↦ runningMin F ω n) := by
  induction n with
  | zero => exact hF.comp (measurable_pi_apply 0)
  | succ n ih => exact ih.min (hF.comp (measurable_pi_apply (n + 1)))

/-- Running maximum recorded along a trajectory `ω : ℕ → α` of an objective `F : α → ℝ`. -/
noncomputable def runningMax {α : Type*} (F : α → ℝ) (ω : ℕ → α) : ℕ → ℝ
  | 0 => F (ω 0)
  | n + 1 => max (runningMax F ω n) (F (ω (n + 1)))

/-- Initial value of `runningMax F ω` equals `F (ω 0)`. -/
@[simp, grind =]
theorem runningMax_zero {α : Type*} (F : α → ℝ) (ω : ℕ → α) :
    runningMax F ω 0 = F (ω 0) :=
  rfl

/-- Recursive step of `runningMax F ω`. -/
@[simp, grind =]
theorem runningMax_succ {α : Type*} (F : α → ℝ) (ω : ℕ → α) (n : ℕ) :
    runningMax F ω (n + 1) = max (runningMax F ω n) (F (ω (n + 1))) :=
  rfl

/-- Duality identity `runningMax F ω n = -runningMin (-F) ω n`. -/
theorem runningMax_eq_neg_runningMin_neg {α : Type*} (F : α → ℝ) (ω : ℕ → α) (n : ℕ) :
    runningMax F ω n = -runningMin (fun x ↦ -F x) ω n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [runningMax_succ, runningMin_succ, ih]
    rcases le_total (runningMin (fun x ↦ -F x) ω n) (-F (ω (n + 1))) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith), neg_neg]

/-- Measurability of the time-`n` running maximum `ω ↦ runningMax F ω n` when `F` is measurable. -/
theorem measurable_runningMax {α : Type*} [MeasurableSpace α] {F : α → ℝ} (hF : Measurable F)
    (n : ℕ) : Measurable (fun ω ↦ runningMax F ω n) := by
  induction n with
  | zero => exact hF.comp (measurable_pi_apply 0)
  | succ n ih => exact ih.max (hF.comp (measurable_pi_apply (n + 1)))

/-- Convergence in probability of the running minimum `runningMin F ω n` to `boxMinVal F`. -/
theorem tendstoInMeasure_runningMin {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    TendstoInMeasure (saProcessLaw μ₀ F hF.measurable hlu hσ T)
      (fun i ω ↦ runningMin F ω i) atTop (fun _ ↦ boxMinVal F) := by
  have hmem := tendstoInMeasure_saProcessLaw hlu hF hσ μ₀ hT_pos hT_lim
  intro ε hε
  have htop : Tendsto (fun i : ℕ ↦ (saProcessLaw μ₀ F hF.measurable hlu hσ T)
      {ω | ε ≤ edist (F (ω i)) (boxMinVal F)}) atTop (𝓝 0) :=
    hmem ε hε
  have hle : ∀ i : ℕ,
      (saProcessLaw μ₀ F hF.measurable hlu hσ T)
          {ω | ε ≤ edist (runningMin F ω i) (boxMinVal F)} ≤
        (saProcessLaw μ₀ F hF.measurable hlu hσ T)
          {ω | ε ≤ edist (F (ω i)) (boxMinVal F)} := fun i ↦ by
    refine measure_mono fun ω hω ↦ ?_
    have h1 : boxMinVal F ≤ runningMin F ω i := boxMinVal_le_runningMin hF ω i
    have h2 : runningMin F ω i ≤ F (ω i) := runningMin_le_eval F ω i
    have hed : edist (runningMin F ω i) (boxMinVal F) ≤ edist (F (ω i)) (boxMinVal F) := by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right h2 _)
    exact hω.trans hed
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ ↦ zero_le) hle

/-- **Almost-sure convergence of Algorithm 1's running minimum**: because `runningMin F ω` is
monotone nonincreasing and converges in probability to `boxMinVal F`, it converges almost surely to
`boxMinVal F` under `saProcessLaw`. -/
theorem ae_tendsto_runningMin {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    ∀ᵐ ω ∂(saProcessLaw μ₀ F hF.measurable hlu hσ T),
      Tendsto (fun n ↦ runningMin F ω n) atTop (𝓝 (boxMinVal F)) := by
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_runningMin hlu hF hσ μ₀ hT_pos hT_lim).exists_seq_tendsto_ae
  refine hns_ae.mono fun ω hω ↦ ?_
  have h_anti : Antitone (runningMin F ω) := runningMin_antitone F ω
  have h_bdd : BddBelow (Set.range (runningMin F ω)) :=
    ⟨boxMinVal F, by rintro _ ⟨n, rfl⟩; exact boxMinVal_le_runningMin hF ω n⟩
  have h_full : Tendsto (fun n ↦ runningMin F ω n) atTop (𝓝 (⨅ n, runningMin F ω n)) :=
    tendsto_atTop_ciInf h_anti h_bdd
  have h_eq : (⨅ n, runningMin F ω n) = boxMinVal F :=
    tendsto_nhds_unique (h_full.comp hns_mono.tendsto_atTop) hω
  rwa [← h_eq]

/-- Minimization–maximization duality `boxMaxVal F = -boxMinVal (-F)` on `BoxState l u`. -/
theorem boxMaxVal_eq_neg_boxMinVal_neg {d : ℕ} {l u : Fin d → ℝ} (F : BoxState l u → ℝ) :
    boxMaxVal F = -boxMinVal (fun x ↦ -F x) := by
  rw [boxMaxVal_def, boxMinVal_def]
  have himg : (fun x ↦ -F x) '' Set.univ = -(F '' Set.univ) := by
    ext y
    constructor <;> rintro ⟨x, _, hx⟩ <;> exact ⟨x, mem_univ x, by linarith⟩
  rw [himg, Real.sInf_neg, neg_neg]

/-- **Almost-sure convergence of Algorithm 1's running maximum** (applying the minimization chain to
`-F`): `runningMax F ω n` converges almost surely to `boxMaxVal F` under `saProcessLaw` for `-F`.
-/
theorem ae_tendsto_runningMax {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {F : BoxState l u → ℝ} (hF : Continuous F) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    ∀ᵐ ω ∂(saProcessLaw μ₀ (fun x ↦ -F x) hF.neg.measurable hlu hσ T),
      Tendsto (fun n ↦ runningMax F ω n) atTop (𝓝 (boxMaxVal F)) := by
  have hmin := ae_tendsto_runningMin hlu hF.neg hσ μ₀ hT_pos hT_lim
  refine hmin.mono fun ω hω ↦ ?_
  have hfun : (fun n ↦ runningMax F ω n) = fun n ↦ -runningMin (fun x ↦ -F x) ω n :=
    funext (runningMax_eq_neg_runningMin_neg F ω)
  rw [hfun, boxMaxVal_eq_neg_boxMinVal_neg F]
  exact hω.neg

end ConvergenceInProbabilityAndRunningExtrema

/-! ### 2. Applications to Residual Networks, Feedforward Networks, and Benchmark Surfaces -/

section ResNetAndBenchmarkApplications

/-- Almost-sure convergence of Algorithm 1's running minimum to the exact output lower bound
`sInf ((net.eval σact) '' boxSet l u)` for any `ResNet` with continuous activation `σact`. -/
theorem ae_tendsto_runningMin_resNet {d width depth : ℕ} (net : ResNet d width depth)
    {σact : ℝ → ℝ} (hσact : Continuous σact) {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    ∀ᵐ ω ∂(saProcessLaw μ₀ (net.evalOnBox σact)
        (net.continuous_evalOnBox hσact l u).measurable hlu hσ T),
      Tendsto (fun n ↦ runningMin (net.evalOnBox σact) ω n) atTop
        (𝓝 (sInf ((net.eval σact) '' boxSet l u))) := by
  rw [← boxMinVal_comp_val (net.eval σact)]
  exact ae_tendsto_runningMin hlu (net.continuous_evalOnBox hσact l u) hσ μ₀ hT_pos hT_lim

/-- Almost-sure convergence of Algorithm 1's running maximum (running on `-F`) to the exact output
upper bound `sSup ((net.eval σact) '' boxSet l u)` for any `ResNet` with continuous activation
`σact`. -/
theorem ae_tendsto_runningMax_resNet {d width depth : ℕ} (net : ResNet d width depth)
    {σact : ℝ → ℝ} (hσact : Continuous σact) {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    ∀ᵐ ω ∂(saProcessLaw μ₀ (fun x ↦ -(net.evalOnBox σact x))
        (net.continuous_evalOnBox hσact l u).neg.measurable hlu hσ T),
      Tendsto (fun n ↦ runningMax (net.evalOnBox σact) ω n) atTop
        (𝓝 (sSup ((net.eval σact) '' boxSet l u))) := by
  rw [← boxMaxVal_comp_val (net.eval σact)]
  exact ae_tendsto_runningMax hlu (net.continuous_evalOnBox hσact l u) hσ μ₀ hT_pos hT_lim

/-- Almost-sure convergence of Algorithm 1's running minimum to the exact output lower bound for
any scalar-output `FeedforwardLayer` with continuous activation `σact`. -/
theorem ae_tendsto_runningMin_feedforward {d : ℕ} (net : FeedforwardLayer d 1)
    {σact : ℝ → ℝ} (hσact : Continuous σact) {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (μ₀ : Measure (BoxState l u)) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    let F : BoxState l u → ℝ := fun x ↦ feedforwardEval σact net x.1 0
    have hF : Continuous F :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_feedforwardEval hσact net)).comp continuous_subtype_val
    ∀ᵐ ω ∂(saProcessLaw μ₀ F hF.measurable hlu hσ T),
      Tendsto (fun n ↦ runningMin F ω n) atTop
        (𝓝 (sInf ((fun x ↦ feedforwardEval σact net x 0) '' boxSet l u))) := by
  intro F hF
  rw [← boxMinVal_comp_val (fun x ↦ feedforwardEval σact net x 0)]
  exact ae_tendsto_runningMin hlu hF hσ μ₀ hT_pos hT_lim

/-- Instantiation on `doubleWellReLUResNet` over `[0, 1]`: Algorithm 1's running minimum converges
almost surely to the true global minimum `0` (escaping the suboptimal local minimum `1` at `x = 1`).
-/
theorem ae_tendsto_runningMin_doubleWell {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    let l : Fin 1 → ℝ := fun _ ↦ 0
    let u : Fin 1 → ℝ := fun _ ↦ 1
    let F : BoxState l u → ℝ := doubleWellReLUResNet.evalOnBox relu
    ∀ᵐ ω ∂(saProcessLaw μ₀ F
        (doubleWellReLUResNet.continuous_evalOnBox continuous_relu l u).measurable
        (fun _ ↦ zero_lt_one) hσ T),
      Tendsto (fun n ↦ runningMin F ω n) atTop (𝓝 0) := by
  intro l u F
  have hgm := doubleWellReLUResNet_globalMin
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boxSet l u :=
    (isGlobalMinOn_iff _ _ _).mp hgm.1 |>.1
  have hrange := (isRangeEstimate_iff _ _ _ _).mp isRangeEstimate_doubleWellReLUResNet
  have hF_cont : Continuous F := doubleWellReLUResNet.continuous_evalOnBox continuous_relu l u
  have : Nonempty (BoxState l u) := ⟨⟨0, h0_mem⟩⟩
  have hbox : boxMinVal F = 0 := by
    refine le_antisymm ((boxMinVal_le hF_cont ⟨0, h0_mem⟩).trans_eq hgm.2) ?_
    rw [boxMinVal_def]
    refine le_csInf (Set.univ_nonempty.image F) ?_
    rintro y ⟨x, _, rfl⟩
    rw [show F x = doubleWellReLUResNet.eval relu x.1 from ResNet.evalOnBox_def _ _ _]
    exact (hrange.1 x.1 x.2).1
  have hres := ae_tendsto_runningMin (fun _ ↦ zero_lt_one) hF_cont hσ μ₀ hT_pos hT_lim
  rwa [hbox] at hres

/-- Instantiation on the 2D Ackley benchmark `ackleyFn` over `[-4, 4]^2`: Algorithm 1's running
minimum converges almost surely to `0`. -/
theorem ae_tendsto_runningMin_ackley {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState (fun _ : Fin 2 ↦ (-4 : ℝ)) (fun _ ↦ 4))) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    let l : Fin 2 → ℝ := fun _ ↦ -4
    let u : Fin 2 → ℝ := fun _ ↦ 4
    let F : BoxState l u → ℝ := fun x ↦ ackleyFn x.1
    ∀ᵐ ω ∂(saProcessLaw μ₀ F (continuous_ackleyFn.comp continuous_subtype_val).measurable
        (fun _ ↦ by norm_num) hσ T),
      Tendsto (fun n ↦ runningMin F ω n) atTop (𝓝 0) := by
  intro l u F
  have hF_cont : Continuous F := continuous_ackleyFn.comp continuous_subtype_val
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ boxSet l u :=
    ((isGlobalMinOn_iff _ _ _).mp isGlobalMinOn_ackleyFn_zero).1
  have : Nonempty (BoxState l u) := ⟨⟨0, h0_mem⟩⟩
  have hbox : boxMinVal F = 0 := by
    refine le_antisymm ((boxMinVal_le hF_cont ⟨0, h0_mem⟩).trans_eq ackleyFn_zero) ?_
    rw [boxMinVal_def]
    refine le_csInf (Set.univ_nonempty.image F) ?_
    rintro y ⟨x, _, rfl⟩
    exact ackleyFn_nonneg x.1
  have hres := ae_tendsto_runningMin (fun _ ↦ by norm_num) hF_cont hσ μ₀ hT_pos hT_lim
  rwa [hbox] at hres

/-- Instantiation on the 2D Drop-Wave benchmark `dropWaveFn` over `[-5.12, 5.12]^2`: Algorithm 1's
running minimum converges almost surely to `-1`. -/
theorem ae_tendsto_runningMin_dropWave {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState (fun _ : Fin 2 ↦ (-5.12 : ℝ)) (fun _ ↦ 5.12)))
    [IsProbabilityMeasure μ₀] {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i)
    (hT_lim : Tendsto T atTop (𝓝 0)) :
    let l : Fin 2 → ℝ := fun _ ↦ -5.12
    let u : Fin 2 → ℝ := fun _ ↦ 5.12
    let F : BoxState l u → ℝ := fun x ↦ dropWaveFn x.1
    ∀ᵐ ω ∂(saProcessLaw μ₀ F (continuous_dropWaveFn.comp continuous_subtype_val).measurable
        (fun _ ↦ by norm_num) hσ T),
      Tendsto (fun n ↦ runningMin F ω n) atTop (𝓝 (-1)) := by
  intro l u F
  have hF_cont : Continuous F := continuous_dropWaveFn.comp continuous_subtype_val
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ boxSet l u :=
    ((isGlobalMinOn_iff _ _ _).mp isGlobalMinOn_dropWaveFn_zero).1
  have : Nonempty (BoxState l u) := ⟨⟨0, h0_mem⟩⟩
  have hbox : boxMinVal F = -1 := by
    refine le_antisymm ((boxMinVal_le hF_cont ⟨0, h0_mem⟩).trans_eq dropWaveFn_zero) ?_
    rw [boxMinVal_def]
    refine le_csInf (Set.univ_nonempty.image F) ?_
    rintro y ⟨x, _, rfl⟩
    exact dropWaveFn_ge_neg_one x.1
  have hres := ae_tendsto_runningMin (fun _ ↦ by norm_num) hF_cont hσ μ₀ hT_pos hT_lim
  rwa [hbox] at hres

/-- Instantiation on the 3D multiple-global-minima benchmark `multiGlobalMinFn` over `[-3, 3]^3`:
Algorithm 1's running minimum converges almost surely to `0`. -/
theorem ae_tendsto_runningMin_multiGlobalMin {σ : ℝ≥0} (hσ : σ ≠ 0)
    (μ₀ : Measure (BoxState (fun _ : Fin 3 ↦ (-3 : ℝ)) (fun _ ↦ 3))) [IsProbabilityMeasure μ₀]
    {T : ℕ → ℝ} (hT_pos : ∀ i, 0 < T i) (hT_lim : Tendsto T atTop (𝓝 0)) :
    let l : Fin 3 → ℝ := fun _ ↦ -3
    let u : Fin 3 → ℝ := fun _ ↦ 3
    let F : BoxState l u → ℝ := fun x ↦ multiGlobalMinFn x.1
    ∀ᵐ ω ∂(saProcessLaw μ₀ F (continuous_multiGlobalMinFn.comp continuous_subtype_val).measurable
        (fun _ ↦ by norm_num) hσ T),
      Tendsto (fun n ↦ runningMin F ω n) atTop (𝓝 0) := by
  intro l u F
  have hF_cont : Continuous F := continuous_multiGlobalMinFn.comp continuous_subtype_val
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ 1)
  have hx₁ : x₁ ∈ GlobalMinSet multiGlobalMinFn (boxSet l u) :=
    (mem_globalMinSet_multiGlobalMinFn_iff x₁).mpr fun _ ↦ Or.inl rfl
  have hx₁_mem : x₁ ∈ boxSet l u :=
    ((isGlobalMinOn_iff _ _ _).mp ((mem_globalMinSet_iff _ _ _).mp hx₁)).1
  have hx₁_val : multiGlobalMinFn x₁ = 0 :=
    (multiGlobalMinFn_eq_zero_iff x₁).mpr fun _ ↦ Or.inl rfl
  have : Nonempty (BoxState l u) := ⟨⟨x₁, hx₁_mem⟩⟩
  have hbox : boxMinVal F = 0 := by
    refine le_antisymm ((boxMinVal_le hF_cont ⟨x₁, hx₁_mem⟩).trans_eq hx₁_val) ?_
    rw [boxMinVal_def]
    refine le_csInf (Set.univ_nonempty.image F) ?_
    rintro y ⟨x, _, rfl⟩
    exact multiGlobalMinFn_nonneg x.1
  have hres := ae_tendsto_runningMin (fun _ ↦ by norm_num) hF_cont hσ μ₀ hT_pos hT_lim
  rwa [hbox] at hres

end ResNetAndBenchmarkApplications

end Papers.arxiv_2407_02700
