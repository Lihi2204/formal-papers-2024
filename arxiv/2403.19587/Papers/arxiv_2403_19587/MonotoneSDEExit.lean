module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.MonotoneSDEDiscrete

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Continuous-Time `L²` and Exit-Probability Bounds for Dissipative Lipschitz SDEs

Continuous-time `L²` dissipativity moment bounds and non-explosive pathwise exit-probability
estimates (`exitBound`, `badEvent`) for globally Lipschitz, `b`-dissipative additive-noise SDEs
`dX_t = ψ(X_t) dt + B dW_t` via Euler-Maruyama convergence and dyadic density.

## Main declarations

* `Papers.arxiv_2403_19587.l2_bound_of_lipschitz`,
  `Papers.arxiv_2403_19587.exitBound`,
  `Papers.arxiv_2403_19587.exitBound_def`,
  `Papers.arxiv_2403_19587.exitBound_nonneg`,
  `Papers.arxiv_2403_19587.tendsto_exitBound`,
  `Papers.arxiv_2403_19587.badEvent`,
  `Papers.arxiv_2403_19587.badEvent_def`,
  `Papers.arxiv_2403_19587.measurableSet_badEvent`,
  `Papers.arxiv_2403_19587.exit_prob_le_of_lipschitz`.

## Source correspondence

* `tIPLA_arxiv.tex` (`arXiv:2403.19587`):
  * Section 3.2 (line 241): non-explosion and `L²` moment control for Lipschitz approximations.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

section LipschitzFlowBounds

variable {Ω : Type*} [MeasurableSpace Ω] {D M : ℕ}

private lemma euler_l2_error_tendsto_zero {T : ℝ} (hT : 0 < T)
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) (B : Matrix (Fin D) (Fin M) ℝ)
    (hW : IsStandardBrownianVec W P) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let X : ℝ → Ω → EuclideanSpace ℝ (Fin D) :=
      fun s ω ↦ pathwiseFlow ψ (fun r ↦ Matrix.toEuclideanLin B (W r ω)) (ξ ω) s
    Tendsto (fun n : ℕ ↦ ∫ ω, ‖X t ω - randEuler (T / ((n : ℝ) + 1)) ψ B W ξ t ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  intro X
  have hq2 : (1 : ℝ) ≤ 2 := by norm_num
  have hξ_norm : MemLp (fun ω ↦ ‖ξ ω‖) (ENNReal.ofReal 2) P := by
    simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hξ.norm
  have hψ_lip : ∀ x y, ‖ψ x - ψ y‖ ≤ (K' : ℝ) * ‖x - y‖ := fun x y ↦ by
    simpa [dist_eq_norm] using hψ.dist_le_mul x y
  have hψ_growth : ∀ x, ‖ψ x‖ ≤ ‖ψ 0‖ + (K' : ℝ) * ‖x‖ := fun x ↦ by
    have h1 := norm_add_le (ψ 0) (ψ x - ψ 0)
    have h2 := hψ_lip x 0
    simp only [add_sub_cancel, sub_zero] at h1 h2; linarith
  have hX_meas : Measurable (Function.uncurry X) :=
    measurable_uncurry_pathwiseFlow_brownian hξ_meas hψ B hW
  have hbw : ∀ ω, Continuous (fun r ↦ Matrix.toEuclideanLin B (W r ω)) := fun ω ↦
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
  have hX_proc : IsAdditiveNoiseProcess T ξ ψ id B W X :=
    isAdditiveNoiseProcess_iff.mpr
      ⟨fun ω ↦ (solvesAdditiveIntegralEqOn_iff.mp
          (solvesAdditiveIntegralEqOn_pathwiseFlow T hψ (hbw ω) (ξ ω))).1,
        fun s hs ω ↦ by
          simpa [X, hW.init_zero ω] using (solvesAdditiveIntegralEqOn_iff.mp
            (solvesAdditiveIntegralEqOn_pathwiseFlow T hψ (hbw ω) (ξ ω))).2 s hs⟩
  let B_T : ℝ := ((∫ ω, ‖ξ ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) + ‖ψ 0‖ * T +
    √(max 1 ((2 : ℝ) - 1)) * √(Matrix.trace (Bᵀ * B)) * √T) * Real.exp ((K' : ℝ) * T)
  let C_pre : ℝ := Real.exp ((K' : ℝ) * t) * (K' : ℝ) * t
  let coeff₁ : ℝ := ‖ψ 0‖ + (K' : ℝ) * B_T
  let coeff₂ : ℝ := √(max 1 ((2 : ℝ) - 1)) * √(Matrix.trace (Bᵀ * B))
  have hB_T_nn : 0 ≤ B_T := by
    dsimp [B_T]
    have h1 : 0 ≤ (∫ ω, ‖ξ ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    positivity
  have hC_nn : 0 ≤ C_pre := by dsimp [C_pre]; exact mul_nonneg (by positivity) ht.1
  have hc1_nn : 0 ≤ coeff₁ := by dsimp [coeff₁]; positivity
  have hc2_nn : 0 ≤ coeff₂ := by dsimp [coeff₂]; positivity
  let bound : ℕ → ℝ := fun n ↦
    (C_pre * ((T / ((n : ℝ) + 1)) * coeff₁ + coeff₂ * √(T / ((n : ℝ) + 1)))) ^ 2
  have h_pt : ∀ n : ℕ, ∫ ω, ‖X t ω - randEuler (T / ((n : ℝ) + 1)) ψ B W ξ t ω‖ ^ 2 ∂P ≤
      bound n := fun n ↦ by
    set h : ℝ := T / ((n : ℝ) + 1)
    have hh : 0 < h := by positivity
    have hhT : h ≤ T := div_le_self hT.le (by linarith)
    have hY_proc : IsAdditiveNoiseProcess T ξ ψ (eulerGridFloor h) B W (randEuler h ψ B W ξ) :=
      isAdditiveNoiseProcess_randEuler hh ψ B hW.init_zero hW.continuous_path ξ
    have hY_meas : Measurable (Function.uncurry (randEuler h ψ B W ξ)) :=
      measurable_uncurry_randEuler hψ.continuous.measurable B hW.continuous_path hW.measurable_eval
        hξ_meas
    have hXY : IsAdditiveNoiseEuler T h ξ ψ B W X (randEuler h ψ B W ξ) :=
      ⟨hh, hhT, hX_proc, hY_proc⟩
    have h_gron := (bddAbove_and_sSup_rpow_integral_norm_le_of_isAdditiveNoiseProcess hT.le
      (norm_nonneg _) K'.coe_nonneg hq2 hξ_norm hψ.continuous.measurable hψ_growth
      (measurable_eulerGridFloor h) (fun s hs ↦ eulerGridFloor_mem_Icc h hs.1) hW hY_proc
      hY_meas).2
    have h_err := rpow_integral_norm_sub_le_of_isAdditiveNoiseEuler K'.coe_nonneg hq2 hξ_norm
      hψ_lip hW hXY hX_meas hY_meas ht
    have h_le_bound : (∫ ω, ‖X t ω - randEuler h ψ B W ξ t ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤
        C_pre * (h * coeff₁ + coeff₂ * √h) := by
      refine h_err.trans ?_
      dsimp only [C_pre, coeff₁, coeff₂]
      gcongr
    have h_nn : 0 ≤ (∫ ω, ‖X t ω - randEuler h ψ B W ξ t ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    have hsq := pow_le_pow_left₀ h_nn h_le_bound 2
    have h_lhs : ((∫ ω, ‖X t ω - randEuler h ψ B W ξ t ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))) ^ 2 =
        ∫ ω, ‖X t ω - randEuler h ψ B W ξ t ω‖ ^ 2 ∂P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _),
        show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      simp
    dsimp only [bound, h]
    exact h_lhs ▸ hsq
  have h_h0 : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_tend : Tendsto bound atTop (𝓝 0) := by
    have h0 : (C_pre * (0 * coeff₁ + coeff₂ * √0)) ^ 2 = 0 := by simp
    rw [← h0]
    exact (((h_h0.mul_const coeff₁).add ((h_h0.sqrt).const_mul coeff₂)).const_mul C_pre).pow 2
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h_pt h_tend

/-- Sharp `L²` dissipativity moment bound for `pathwiseFlow ψ (B W) (ξ ω) t` when `ψ` is globally
Lipschitz and `b`-dissipative around `z₀`. -/
theorem l2_bound_of_lipschitz
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ)
    (hξ : MemLp ξ 2 P) (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (hdissip : ∀ u, ⟪ψ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) {t : ℝ} (ht : 0 ≤ t) :
    let X : ℝ → Ω → EuclideanSpace ℝ (Fin D) :=
      fun s ω ↦ pathwiseFlow ψ (fun r ↦ Matrix.toEuclideanLin B (W r ω)) (ξ ω) s
    MemLp (fun ω ↦ X t ω - z₀) 2 P ∧
      ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤
        Real.exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
          (2 * b + Matrix.trace (Bᵀ * B)) * ((1 - Real.exp (-α * t)) / α) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  intro X
  have hX_sol : SolvesAdditiveSDE ξ ψ B W P X := solvesAdditiveSDE_pathwiseFlow hξ_meas hψ B hW
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hmem : MemLp (fun ω ↦ X 0 ω - z₀) 2 P := by
      have heq : (fun ω ↦ X 0 ω - z₀) = fun ω ↦ ξ ω + (-z₀) := by
        ext ω i; simp [X, sub_eq_add_neg]
      rw [heq]; exact hξ.add (memLp_const (-z₀))
    refine ⟨hmem, ?_⟩
    simp [X]
  · have hb_nn : 0 ≤ b := by
      have hz := hdissip z₀; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, inner_zero_right, zero_add] at hz; exact hz
    have htr_nn : 0 ≤ Matrix.trace (Bᵀ * B) := trace_transpose_mul_self_nonneg B
    let C₀ : ℝ := 2 * b + Matrix.trace (Bᵀ * B)
    let rhs : ℝ := Real.exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
      C₀ * ((1 - Real.exp (-α * t)) / α)
    have h_eul0 := euler_l2_error_tendsto_zero ht_pos hξ_meas hξ hψ B hW ⟨ht_pos.le, le_rfl⟩
    let h : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 1)
    let Y_n : ℕ → Ω → EuclideanSpace ℝ (Fin D) := fun n ω ↦ randEuler (h n) ψ B W ξ t ω
    have hY_eq : ∀ n ω, Y_n n ω =
        eulerGridState (h n) ψ B (fun s ↦ W s ω) (ξ ω) (n + 1) := fun n ω ↦ by
      have hmul : ((n + 1 : ℕ) : ℝ) * h n = t := by
        dsimp [h]; push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      simp only [Y_n, randEuler_def, eulerProcess_apply]
      conv_lhs => rw [← hmul]
      exact eulerProcessPath_nat_mul (by dsimp [h]; positivity) ψ B _ _ (n + 1)
    have h_h_tend : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_h_tend.eventually
      (Iio_mem_nhds (show (0 : ℝ) < min (1 / α) (α / (4 * ((K' : ℝ) ^ 2 + 1))) by positivity)))
    have h_disc_step : ∀ n ≥ N₀,
        MemLp (fun ω ↦ Y_n n ω - z₀) 2 P ∧
        ∫ ω, ‖Y_n n ω - z₀‖ ^ 2 ∂P ≤
          (1 - (α - 2 * (K' : ℝ) ^ 2 * h n) * h n) ^ (n + 1) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
          ((C₀ + 2 * h n * ‖ψ z₀‖ ^ 2) / (α - 2 * (K' : ℝ) ^ 2 * h n)) *
            (1 - (1 - (α - 2 * (K' : ℝ) ^ 2 * h n) * h n) ^ (n + 1)) := fun n hn ↦ by
      have hh : 0 < h n := by dsimp [h]; positivity
      have hh_lt := hN₀ n hn
      have hαh : α * h n ≤ 1 := by
        have := (lt_min_iff.mp hh_lt).1
        exact (le_div_iff₀' hα).mp this.le
      have hKh : 2 * (K' : ℝ) ^ 2 * h n ≤ α / 2 := by
        have hlt := (lt_min_iff.mp hh_lt).2
        have h1 : h n * ((K' : ℝ) ^ 2 + 1) ≤ α / 4 := by
          have := mul_le_mul_of_nonneg_right hlt.le (show 0 ≤ 4 * ((K' : ℝ) ^ 2 + 1) by positivity)
          have heq : α / (4 * ((K' : ℝ) ^ 2 + 1)) * (4 * ((K' : ℝ) ^ 2 + 1)) = α := by
            field_simp [show (K' : ℝ) ^ 2 + 1 ≠ 0 by positivity]
          linarith
        nlinarith [sq_nonneg (K' : ℝ)]
      have hdisc := discrete_euler_l2_and_exit hξ_meas hξ hξW hψ hα hh hαh hKh hdissip B hW (n + 1)
      refine ⟨?_, ?_⟩
      · simpa only [← hY_eq n] using hdisc.1 (n + 1) le_rfl
      · simpa only [← hY_eq n, show 2 * b + 2 * h n * ‖ψ z₀‖ ^ 2 + Matrix.trace (Bᵀ * B) =
          C₀ + 2 * h n * ‖ψ z₀‖ ^ 2 by dsimp [C₀]; ring] using hdisc.2.1 (n + 1) le_rfl
    have hbw : ∀ ω, Continuous (fun r ↦ Matrix.toEuclideanLin B (W r ω)) := fun ω ↦
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
    have hX_proc : IsAdditiveNoiseProcess t ξ ψ id B W X :=
      isAdditiveNoiseProcess_iff.mpr
        ⟨fun ω ↦ (solvesAdditiveIntegralEqOn_iff.mp
            (solvesAdditiveIntegralEqOn_pathwiseFlow t hψ (hbw ω) (ξ ω))).1,
          fun s hs ω ↦ by
            simpa [X, hW.init_zero ω] using (solvesAdditiveIntegralEqOn_iff.mp
              (solvesAdditiveIntegralEqOn_pathwiseFlow t hψ (hbw ω) (ξ ω))).2 s hs⟩
    have hX_meas : Measurable (Function.uncurry X) :=
      measurable_uncurry_pathwiseFlow_brownian hξ_meas hψ B hW
    have hX_norm_mem : MemLp (fun ω ↦ ‖X t ω‖) (ENNReal.ofReal 2) P :=
      memLp_norm_of_isAdditiveNoiseProcess ht_pos.le (norm_nonneg (ψ 0)) K'.coe_nonneg (by norm_num)
        (by simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hξ.norm)
        hψ.continuous.measurable
        (fun x ↦ by
          have h1 := norm_add_le (ψ 0) (ψ x - ψ 0)
          rw [add_sub_cancel] at h1
          have h2 : ‖ψ x - ψ 0‖ ≤ (K' : ℝ) * ‖x‖ := by simpa [dist_eq_norm] using hψ.dist_le_mul x 0
          linarith)
        measurable_id (fun s hs ↦ ⟨hs.1, le_rfl⟩) hW hX_proc hX_meas ⟨ht_pos.le, le_rfl⟩
    have hX_mem2 : MemLp (X t) 2 P := by
      refine (memLp_norm_iff (hX_sol.measurable_eval t).aestronglyMeasurable).mp ?_
      simpa only [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] using hX_norm_mem
    have hX_mem : MemLp (fun ω ↦ X t ω - z₀) 2 P := by
      have heq : (fun ω ↦ X t ω - z₀) = fun ω ↦ X t ω + (-z₀) := by
        ext ω i; simp [sub_eq_add_neg]
      rw [heq]; exact hX_mem2.add (memLp_const (-z₀))
    have hX_sq_int : Integrable (fun ω ↦ ‖X t ω - z₀‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hX_mem.aestronglyMeasurable).mp hX_mem
    refine ⟨hX_mem, ?_⟩
    let err : ℕ → ℝ := fun n ↦ ∫ ω, ‖X t ω - Y_n n ω‖ ^ 2 ∂P
    let bound_n : ℕ → ℝ := fun n ↦
      (1 - (α - 2 * (K' : ℝ) ^ 2 * h n) * h n) ^ (n + 1) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
      ((C₀ + 2 * h n * ‖ψ z₀‖ ^ 2) / (α - 2 * (K' : ℝ) ^ 2 * h n)) *
        (1 - (1 - (α - 2 * (K' : ℝ) ^ 2 * h n) * h n) ^ (n + 1))
    let g : ℕ → ℝ := fun m ↦ -(α - 2 * (K' : ℝ) ^ 2 * (t / (m : ℝ))) * (t / (m : ℝ))
    have hg_tend : Tendsto (fun m : ℕ ↦ (m : ℝ) * g m) atTop (𝓝 (-α * t)) := by
      have h_eq : ∀ᶠ m : ℕ in atTop,
          (m : ℝ) * g m = -(α - 2 * (K' : ℝ) ^ 2 * (t / (m : ℝ))) * t := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [g]; field_simp [hm0]
      refine Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
      have h0 : Tendsto (fun m : ℕ ↦ t / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (((tendsto_const_nhds (x := α)).sub
        (h0.const_mul (2 * (K' : ℝ) ^ 2))).neg).mul_const t
    have hexp_tend : Tendsto (fun n : ℕ ↦ (1 - (α - 2 * (K' : ℝ) ^ 2 * h n) * h n) ^ (n + 1))
        atTop (𝓝 (Real.exp (-α * t))) := by
      have h1 := (Real.tendsto_one_add_pow_exp_of_tendsto hg_tend).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_def, g, h]; push_cast; ring_nf
    have h_bound_tend : Tendsto bound_n atTop (𝓝 rhs) := by
      have hβ_t : Tendsto (fun n : ℕ ↦ α - 2 * (K' : ℝ) ^ 2 * h n) atTop (𝓝 α) := by
        simpa using (tendsto_const_nhds (x := α)).sub (h_h_tend.const_mul (2 * (K' : ℝ) ^ 2))
      have hC_t : Tendsto (fun n : ℕ ↦ C₀ + 2 * h n * ‖ψ z₀‖ ^ 2) atTop (𝓝 C₀) := by
        simpa using (tendsto_const_nhds (x := C₀)).add ((h_h_tend.const_mul 2).mul_const _)
      have hrhs_eq : Real.exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
          C₀ / α * (1 - Real.exp (-α * t)) = rhs := by
        dsimp [rhs]; ring
      rw [← hrhs_eq]
      exact (hexp_tend.mul_const _).add
        ((hC_t.div hβ_t hα.ne').mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend))
    have h_eps : ∀ k : ℕ,
        ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤ (1 + 1 / ((k : ℝ) + 1)) * rhs := fun k ↦ by
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have h_at : ∀ n ≥ N₀, ε * ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤
          (1 + ε) * err n + ε * (1 + ε) * bound_n n := fun n hn ↦ by
        obtain ⟨hY_mem, hY_bd⟩ := h_disc_step n hn
        have hY_sq_int : Integrable (fun ω ↦ ‖Y_n n ω - z₀‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm hY_mem.aestronglyMeasurable).mp hY_mem
        have h_diff_mem : MemLp (fun ω ↦ X t ω - Y_n n ω) 2 P := by
          have heq : (fun ω ↦ X t ω - Y_n n ω) =
              fun ω ↦ (X t ω - z₀) + (-1 : ℝ) • (Y_n n ω - z₀) := by
            ext ω i; simp [sub_eq_add_neg]; ring
          rw [heq]; exact hX_mem.add (hY_mem.const_smul (-1 : ℝ))
        have h_diff_int : Integrable (fun ω ↦ ‖X t ω - Y_n n ω‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm h_diff_mem.aestronglyMeasurable).mp h_diff_mem
        have h_pt : ∀ ω, ε * ‖X t ω - z₀‖ ^ 2 ≤
            (1 + ε) * ‖X t ω - Y_n n ω‖ ^ 2 + ε * (1 + ε) * ‖Y_n n ω - z₀‖ ^ 2 := fun ω ↦ by
          have htri : ‖X t ω - z₀‖ ≤ ‖X t ω - Y_n n ω‖ + ‖Y_n n ω - z₀‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (X t ω - Y_n n ω) (Y_n n ω - z₀)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖X t ω - Y_n n ω‖ - ε * ‖Y_n n ω - z₀‖)]
        have h_rhs_int : Integrable (fun ω ↦
            (1 + ε) * ‖X t ω - Y_n n ω‖ ^ 2 + ε * (1 + ε) * ‖Y_n n ω - z₀‖ ^ 2) P :=
          (h_diff_int.const_mul (1 + ε)).add (hY_sq_int.const_mul (ε * (1 + ε)))
        have h_int := integral_mono (hX_sq_int.const_mul ε) h_rhs_int h_pt
        rw [integral_const_mul, integral_add (h_diff_int.const_mul _) (hY_sq_int.const_mul _),
          integral_const_mul, integral_const_mul] at h_int
        have h_mul := mul_le_mul_of_nonneg_left hY_bd (by positivity : 0 ≤ ε * (1 + ε))
        dsimp [err]; linarith
      have h_rhs_tend : Tendsto (fun n : ℕ ↦ (1 + ε) * err n + ε * (1 + ε) * bound_n n)
          atTop (𝓝 (ε * (1 + ε) * rhs)) := by
        simpa using (h_eul0.const_mul (1 + ε)).add (h_bound_tend.const_mul (ε * (1 + ε)))
      have h_lim : ε * ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤ ε * (1 + ε) * rhs :=
        ge_of_tendsto h_rhs_tend (eventually_atTop.mpr ⟨N₀, h_at⟩)
      exact le_of_mul_le_mul_left (h_lim.trans_eq (by ring)) hε
    have h_k_tend : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) * rhs) atTop (𝓝 rhs) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul_const rhs)
    exact ge_of_tendsto h_k_tend (.of_forall h_eps)

/-- Uniform exit-probability upper bound `exitBound T b tr mξ c` vanishing as `c → ∞`. -/
def exitBound (T b tr mξ c : ℝ) : ℝ :=
  4 / c ^ 2 * (mξ + tr * T) + 64 / c ^ 4 * (tr * T * (mξ + 2 * T * (2 * b + tr)))

/-- Definitional formula for `exitBound`. -/
theorem exitBound_def (T b tr mξ c : ℝ) :
    exitBound T b tr mξ c =
      4 / c ^ 2 * (mξ + tr * T) + 64 / c ^ 4 * (tr * T * (mξ + 2 * T * (2 * b + tr))) := rfl

/-- Nonnegativity of `exitBound` for nonnegative parameters. -/
theorem exitBound_nonneg {T b tr mξ c : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (htr : 0 ≤ tr)
    (hmξ : 0 ≤ mξ) : 0 ≤ exitBound T b tr mξ c := by
  dsimp [exitBound]; positivity

/-- `exitBound T b tr mξ c → 0` as `c → ∞`. -/
theorem tendsto_exitBound (T b tr mξ : ℝ) :
    Tendsto (exitBound T b tr mξ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun c : ℝ ↦ c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc2 : Tendsto (fun c : ℝ ↦ 4 / c ^ 2 * (mξ + tr * T)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (((h0.pow 2).const_mul 4).mul_const (mξ + tr * T))
  have hc4 : Tendsto (fun c : ℝ ↦ 64 / c ^ 4 * (tr * T * (mξ + 2 * T * (2 * b + tr))))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (((h0.pow 4).const_mul 64).mul_const (tr * T * (mξ + 2 * T * (2 * b + tr))))
  change Tendsto (fun c : ℝ ↦ 4 / c ^ 2 * (mξ + tr * T) +
      64 / c ^ 4 * (tr * T * (mξ + 2 * T * (2 * b + tr)))) atTop (𝓝 0)
  simpa using hc2.add hc4

/-- Exit event `{ω | ∃ t ∈ [0, T], r < ‖X t ω - z₀‖}` where the process exits open ball
`ball z₀ r` on `[0, T]`. -/
def badEvent (T r : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) : Set Ω :=
  {ω | ∃ t ∈ Icc 0 T, r < ‖X t ω - z₀‖}

omit [MeasurableSpace Ω] in
/-- Definitional formula for `badEvent`. -/
theorem badEvent_def (T r : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) :
    badEvent T r X z₀ = {ω | ∃ t ∈ Icc 0 T, r < ‖X t ω - z₀‖} := rfl

private def dyadicBad (T r : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) (m : ℕ) : Set Ω :=
  {ω | ∃ j : Fin (2 ^ m + 1), r < ‖X ((j : ℝ) / (2 : ℝ) ^ m * T) ω - z₀‖}

omit [MeasurableSpace Ω] in
private lemma dyadicBad_mono (T r : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) : Monotone (dyadicBad T r X z₀) := by
  refine monotone_nat_of_le_succ fun m ω ⟨j, hj⟩ ↦ ?_
  let j' : Fin (2 ^ (m + 1) + 1) := ⟨2 * j.1, by have := Nat.lt_succ_iff.mp j.2; omega⟩
  refine ⟨j', ?_⟩
  have heq : (j' : ℝ) / (2 : ℝ) ^ (m + 1) * T = (j : ℝ) / (2 : ℝ) ^ m * T := by
    simp only [j', Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
  rwa [heq]

omit [MeasurableSpace Ω] in
private lemma badEvent_eq_iUnion_dyadicBad {T : ℝ} (hT : 0 < T) (r : ℝ)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (z₀ : EuclideanSpace ℝ (Fin D)) :
    badEvent T r X z₀ = ⋃ m : ℕ, dyadicBad T r X z₀ m := by
  ext ω; refine ⟨fun ⟨t, ht, hrt⟩ ↦ ?_, fun hω ↦ ?_⟩
  · let u : ℕ → ℝ := fun m ↦ (⌊(t / T) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m * T
    have hu_tend : Tendsto u atTop (𝓝 t) := by
      have h_dist : ∀ m : ℕ, ‖u m - t‖ ≤ T / (2 : ℝ) ^ m := fun m ↦ by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hnn : 0 ≤ (t / T) * (2 : ℝ) ^ m := mul_nonneg (div_nonneg ht.1 hT.le) hpos2.le
        have h1 : (⌊(t / T) * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ (t / T) * (2 : ℝ) ^ m := Nat.floor_le hnn
        have h2 : (t / T) * (2 : ℝ) ^ m < (⌊(t / T) * (2 : ℝ) ^ m⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hsub_le : u m ≤ t := by
          dsimp [u]
          calc (⌊(t / T) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m * T
              ≤ ((t / T) * (2 : ℝ) ^ m) / (2 : ℝ) ^ m * T := by gcongr
            _ = t := by field_simp [hpos2.ne', hT.ne']
        have hlt_add : t < u m + T / (2 : ℝ) ^ m := by
          dsimp [u]
          calc t = ((t / T) * (2 : ℝ) ^ m) / (2 : ℝ) ^ m * T := by
                  field_simp [hpos2.ne', hT.ne']
            _ < ((⌊(t / T) * (2 : ℝ) ^ m⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m * T := by gcongr
            _ = (⌊(t / T) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m * T + T / (2 : ℝ) ^ m := by ring
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsub_le)]
        linarith
      rw [Metric.tendsto_atTop]; intro ε hε
      have h_div : Tendsto (fun m : ℕ ↦ T / (2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (h_div.eventually (Iio_mem_nhds hε))
      exact ⟨M, fun m hm ↦ (h_dist m).trans_lt (hM m hm)⟩
    have h_cont_norm : Continuous (fun s ↦ ‖X s ω - z₀‖) := ((hX_cont ω).sub continuous_const).norm
    have h_ev := ((h_cont_norm.tendsto t).comp hu_tend).eventually (lt_mem_nhds hrt)
    obtain ⟨m, hm⟩ := h_ev.exists
    have hm_le : ⌊(t / T) * (2 : ℝ) ^ m⌋₊ ≤ 2 ^ m :=
      Nat.floor_le_of_le (by
        have h1 : t / T ≤ 1 := (div_le_one hT).mpr ht.2
        exact_mod_cast mul_le_of_le_one_left (by positivity) h1)
    exact mem_iUnion.mpr ⟨m, ⟨⌊(t / T) * (2 : ℝ) ^ m⌋₊, Nat.lt_succ_of_le hm_le⟩, hm⟩
  · obtain ⟨m, j, hj⟩ := mem_iUnion.mp hω
    have h0 : 0 ≤ (j : ℝ) / (2 : ℝ) ^ m * T := by positivity
    have h1 : (j : ℝ) / (2 : ℝ) ^ m * T ≤ T := by
      have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_succ_iff.mp j.2
      exact mul_le_of_le_one_left hT.le ((div_le_one (by positivity)).mpr hj_le)
    exact ⟨(j : ℝ) / (2 : ℝ) ^ m * T, ⟨h0, h1⟩, hj⟩

/-- Measurability of the continuous-path exit event `badEvent T r X z₀` (`0 < T`). -/
theorem measurableSet_badEvent {T : ℝ} (hT : 0 < T) (r : ℝ)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_meas : ∀ t, Measurable (X t)) (z₀ : EuclideanSpace ℝ (Fin D)) :
    MeasurableSet (badEvent T r X z₀) := by
  rw [badEvent_eq_iUnion_dyadicBad hT r hX_cont z₀]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have heq : dyadicBad T r X z₀ m =
      ⋃ j : Fin (2 ^ m + 1), {ω | r < ‖X ((j : ℝ) / (2 : ℝ) ^ m * T) ω - z₀‖} := by
    ext ω; simp [dyadicBad]
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦
    measurableSet_lt measurable_const ((hX_meas _).sub measurable_const).norm

/-- Uniform exit-probability bound `P (badEvent T (c + 1) X z₀) ≤ ofReal (exitBound ...)` for
`pathwiseFlow` under Lipschitz and `b`-dissipative drift `ψ`. -/
theorem exit_prob_le_of_lipschitz {T : ℝ} (hT : 0 < T)
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) {z₀ : EuclideanSpace ℝ (Fin D)} {α b c : ℝ} (hα : 0 < α)
    (hc : 0 < c) (hbc : 16 * T * b ≤ c ^ 2)
    (hdissip : ∀ u, ⟪ψ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) :
    let X : ℝ → Ω → EuclideanSpace ℝ (Fin D) :=
      fun s ω ↦ pathwiseFlow ψ (fun r ↦ Matrix.toEuclideanLin B (W r ω)) (ξ ω) s
    P (badEvent T (c + 1) X z₀) ≤
      ENNReal.ofReal (exitBound T b (Matrix.trace (Bᵀ * B)) (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P) c) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  intro X
  have hX_sol : SolvesAdditiveSDE ξ ψ B W P X := solvesAdditiveSDE_pathwiseFlow hξ_meas hψ B hW
  have hbw : ∀ ω, Continuous (fun r ↦ Matrix.toEuclideanLin B (W r ω)) := fun ω ↦
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    continuous_pathwiseFlow ψ (hbw ω) (ξ ω)
  have hX_proc : IsAdditiveNoiseProcess T ξ ψ id B W X :=
    isAdditiveNoiseProcess_iff.mpr
      ⟨fun ω ↦ (solvesAdditiveIntegralEqOn_iff.mp
          (solvesAdditiveIntegralEqOn_pathwiseFlow T hψ (hbw ω) (ξ ω))).1,
        fun s hs ω ↦ by
          simpa [X, hW.init_zero ω] using (solvesAdditiveIntegralEqOn_iff.mp
            (solvesAdditiveIntegralEqOn_pathwiseFlow T hψ (hbw ω) (ξ ω))).2 s hs⟩
  have hX_meas_u : Measurable (Function.uncurry X) :=
    measurable_uncurry_pathwiseFlow_brownian hξ_meas hψ B hW
  have hξ_norm : MemLp (fun ω ↦ ‖ξ ω‖) (ENNReal.ofReal 2) P := by
    simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hξ.norm
  have hψ_growth : ∀ x, ‖ψ x‖ ≤ ‖ψ 0‖ + (K' : ℝ) * ‖x‖ := fun x ↦ by
    have h1 := norm_add_le (ψ 0) (ψ x - ψ 0)
    rw [add_sub_cancel] at h1
    have h2 : ‖ψ x - ψ 0‖ ≤ (K' : ℝ) * ‖x‖ := by simpa [dist_eq_norm] using hψ.dist_le_mul x 0
    linarith
  have hb_nn : 0 ≤ b := by
    have hz := hdissip z₀; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, inner_zero_right, zero_add] at hz; exact hz
  have htr_nn : 0 ≤ Matrix.trace (Bᵀ * B) := trace_transpose_mul_self_nonneg B
  let eb : ℝ := exitBound T b (Matrix.trace (Bᵀ * B)) (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P) c
  rw [badEvent_eq_iUnion_dyadicBad hT (c + 1) hX_cont z₀,
    (dyadicBad_mono T (c + 1) X z₀).measure_iUnion]
  refine iSup_le fun m ↦ ?_
  have h_real_le : P.real (dyadicBad T (c + 1) X z₀ m) ≤ eb := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set M_dy : ℕ := 2 ^ m
    have hM_pos : 0 < M_dy := by positivity
    let t_pt : Fin (M_dy + 1) → ℝ := fun j ↦ (j : ℝ) / (M_dy : ℝ) * T
    have ht_mem : ∀ j : Fin (M_dy + 1), t_pt j ∈ Icc 0 T := fun j ↦ ⟨by positivity, by
      have hj_le : (j : ℝ) ≤ (M_dy : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
      exact mul_le_of_le_one_left hT.le ((div_le_one (by positivity)).mpr hj_le)⟩
    let h_q : ℕ → ℝ := fun q ↦ T / ((M_dy * (q + 1) : ℕ) : ℝ)
    have h_q_tend : Tendsto h_q atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hmul : Tendsto (fun q : ℕ ↦ M_dy * (q + 1)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun q hq ↦ by
          have h1 : q + 1 ≤ M_dy * (q + 1) := Nat.le_mul_of_pos_left (q + 1) hM_pos
          omega⟩
      exact tendsto_natCast_atTop_atTop.comp hmul
    have h_err_sum : Tendsto (fun q : ℕ ↦ ∑ j : Fin (M_dy + 1),
        ∫ ω, ‖X (t_pt j) ω - randEuler (h_q q) ψ B W ξ (t_pt j) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      have heach : ∀ j : Fin (M_dy + 1), Tendsto (fun q : ℕ ↦
          ∫ ω, ‖X (t_pt j) ω - randEuler (h_q q) ψ B W ξ (t_pt j) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
        intro j
        have ht0 := euler_l2_error_tendsto_zero hT hξ_meas hξ hψ B hW (ht_mem j)
        have hind : Tendsto (fun q ↦ M_dy * (q + 1) - 1) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun q hq ↦ by
            have h1 : q + 1 ≤ M_dy * (q + 1) := Nat.le_mul_of_pos_left (q + 1) hM_pos
            omega⟩
        refine (ht0.comp hind).congr fun q ↦ ?_
        have hpos : 1 ≤ M_dy * (q + 1) := Nat.succ_le_of_lt (Nat.mul_pos hM_pos (Nat.succ_pos q))
        have hcast : ((M_dy * (q + 1) - 1 : ℕ) : ℝ) + 1 = ((M_dy * (q + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub hpos, Nat.cast_one]; ring
        dsimp only [Function.comp_def, h_q, X]
        rw [hcast, Nat.cast_mul]
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ heach j
    let coeff_h : ℝ := 64 / c ^ 4 * (Matrix.trace (Bᵀ * B) * T * (4 * T * ‖ψ z₀‖ ^ 2))
    have h_coeff_tend : Tendsto (fun q : ℕ ↦ coeff_h * h_q q) atTop (𝓝 0) := by
      simpa using h_q_tend.const_mul coeff_h
    have h_psi_tend : Tendsto (fun q : ℕ ↦ T * (2 * h_q q * ‖ψ z₀‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((h_q_tend.const_mul 2).mul_const (‖ψ z₀‖ ^ 2)).const_mul T
    obtain ⟨q₁, hq1⟩ := eventually_atTop.mp (h_q_tend.eventually
      (Iio_mem_nhds (show (0 : ℝ) < min (1 / α) (α / (4 * ((K' : ℝ) ^ 2 + 1))) by positivity)))
    obtain ⟨q₂, hq2⟩ := eventually_atTop.mp
      (h_psi_tend.eventually (Iic_mem_nhds (show (0 : ℝ) < c ^ 2 / 8 by positivity)))
    obtain ⟨q₃, hq3⟩ := eventually_atTop.mp
      (h_coeff_tend.eventually (Iic_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))
    obtain ⟨q₄, hq4⟩ := eventually_atTop.mp
      (h_err_sum.eventually (Iic_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))
    let q : ℕ := max (max q₁ q₂) (max q₃ q₄)
    have hq_1 := hq1 q (le_trans (le_max_left _ _) (le_max_left _ _))
    have hq_2 := hq2 q (le_trans (le_max_right _ _) (le_max_left _ _))
    have hq_3 := hq3 q (le_trans (le_max_left _ _) (le_max_right _ _))
    have hq_4 := hq4 q (le_trans (le_max_right _ _) (le_max_right _ _))
    set N : ℕ := M_dy * (q + 1)
    set h : ℝ := h_q q
    have hh : 0 < h := by dsimp [h, h_q]; positivity
    have hNh : (N : ℝ) * h = T := by
      dsimp [N, h, h_q]; field_simp [show ((M_dy * (q + 1) : ℕ) : ℝ) ≠ 0 by positivity]
    have hαh : α * h ≤ 1 := (le_div_iff₀' hα).mp (lt_min_iff.mp hq_1).1.le
    have hKh : 2 * (K' : ℝ) ^ 2 * h ≤ α / 2 := by
      have hlt := (lt_min_iff.mp hq_1).2
      have h1 : h * ((K' : ℝ) ^ 2 + 1) ≤ α / 4 := by
        have := mul_le_mul_of_nonneg_right hlt.le (show 0 ≤ 4 * ((K' : ℝ) ^ 2 + 1) by positivity)
        have heq : α / (4 * ((K' : ℝ) ^ 2 + 1)) * (4 * ((K' : ℝ) ^ 2 + 1)) = α := by
          field_simp [show (K' : ℝ) ^ 2 + 1 ≠ 0 by positivity]
        linarith
      nlinarith [sq_nonneg (K' : ℝ)]
    have hAc : (N : ℝ) * h * (2 * b + 2 * h * ‖ψ z₀‖ ^ 2) ≤ c ^ 2 / 4 := by
      rw [hNh]; linarith
    have hdisc := (discrete_euler_l2_and_exit hξ_meas hξ hξW hψ hα hh hαh hKh hdissip B hW N).2.2.2
      hc hAc
    rw [hNh] at hdisc
    let Y_grid : ℕ → Ω → EuclideanSpace ℝ (Fin D) :=
      fun k ω ↦ eulerGridState h ψ B (fun s ↦ W s ω) (ξ ω) k
    have hsub_ev : dyadicBad T (c + 1) X z₀ m ⊆
        {ω | ∃ k ≤ N, c ^ 2 ≤ ‖Y_grid k ω - z₀‖ ^ 2} ∪
          ⋃ j : Fin (M_dy + 1),
            {ω | 1 ≤ ‖X (t_pt j) ω - randEuler h ψ B W ξ (t_pt j) ω‖ ^ 2} := by
      intro ω ⟨j, hj⟩
      have hjk_le : j.1 * (q + 1) ≤ N := Nat.mul_le_mul_right (q + 1) (Nat.lt_succ_iff.mp j.2)
      have ht_eq : t_pt j = ((j.1 * (q + 1) : ℕ) : ℝ) * h := by
        dsimp [t_pt, h, h_q]; push_cast
        field_simp [show (M_dy : ℝ) ≠ 0 by positivity, show (q : ℝ) + 1 ≠ 0 by positivity]
      have hY_at : randEuler h ψ B W ξ (t_pt j) ω = Y_grid (j.1 * (q + 1)) ω := by
        simp only [randEuler_def, eulerProcess_apply, ht_eq]
        exact eulerProcessPath_nat_mul hh ψ B _ _ (j.1 * (q + 1))
      by_cases herr : 1 ≤ ‖X (t_pt j) ω - randEuler h ψ B W ξ (t_pt j) ω‖ ^ 2
      · exact Or.inr (mem_iUnion.mpr ⟨j, herr⟩)
      · push Not at herr
        have hlt1 : ‖X (t_pt j) ω - Y_grid (j.1 * (q + 1)) ω‖ < 1 := by
          rw [← hY_at]
          exact (sq_lt_one_iff₀ (norm_nonneg _)).mp herr
        have htri : ‖X (t_pt j) ω - z₀‖ ≤
            ‖X (t_pt j) ω - Y_grid (j.1 * (q + 1)) ω‖ + ‖Y_grid (j.1 * (q + 1)) ω - z₀‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (X (t_pt j) ω - Y_grid (j.1 * (q + 1)) ω) (Y_grid (j.1 * (q + 1)) ω - z₀)
        have hj' : c + 1 < ‖X (t_pt j) ω - z₀‖ := by simpa [t_pt, M_dy] using hj
        have hc_lt : c < ‖Y_grid (j.1 * (q + 1)) ω - z₀‖ := by linarith
        exact Or.inl ⟨j.1 * (q + 1), hjk_le, pow_le_pow_left₀ hc.le hc_lt.le 2⟩
    have h_err_markov : ∀ j : Fin (M_dy + 1),
        P.real {ω | 1 ≤ ‖X (t_pt j) ω - randEuler h ψ B W ξ (t_pt j) ω‖ ^ 2} ≤
          ∫ ω, ‖X (t_pt j) ω - randEuler h ψ B W ξ (t_pt j) ω‖ ^ 2 ∂P := fun j ↦ by
      have hX_norm_j : MemLp (fun ω ↦ ‖X (t_pt j) ω‖) (ENNReal.ofReal 2) P :=
        memLp_norm_of_isAdditiveNoiseProcess hT.le (norm_nonneg (ψ 0)) K'.coe_nonneg (by norm_num)
          hξ_norm hψ.continuous.measurable hψ_growth measurable_id (fun s hs ↦ ⟨hs.1, le_rfl⟩)
          hW hX_proc hX_meas_u (ht_mem j)
      have hXj : MemLp (X (t_pt j)) 2 P := by
        refine (memLp_norm_iff (hX_sol.measurable_eval (t_pt j)).aestronglyMeasurable).mp ?_
        simpa only [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] using hX_norm_j
      have hY_proc : IsAdditiveNoiseProcess T ξ ψ (eulerGridFloor h) B W (randEuler h ψ B W ξ) :=
        isAdditiveNoiseProcess_randEuler hh ψ B hW.init_zero hW.continuous_path ξ
      have hY_meas : Measurable (Function.uncurry (randEuler h ψ B W ξ)) :=
        measurable_uncurry_randEuler hψ.continuous.measurable B hW.continuous_path
          hW.measurable_eval hξ_meas
      have hY_norm_j : MemLp (fun ω ↦ ‖randEuler h ψ B W ξ (t_pt j) ω‖) (ENNReal.ofReal 2) P :=
        memLp_norm_of_isAdditiveNoiseProcess hT.le (norm_nonneg (ψ 0)) K'.coe_nonneg (by norm_num)
          hξ_norm hψ.continuous.measurable hψ_growth (measurable_eulerGridFloor h)
          (fun s hs ↦ eulerGridFloor_mem_Icc h hs.1) hW hY_proc hY_meas (ht_mem j)
      have hY_m : Measurable (randEuler h ψ B W ξ (t_pt j)) :=
        hY_meas.comp (measurable_const.prodMk measurable_id)
      have hYj : MemLp (randEuler h ψ B W ξ (t_pt j)) 2 P := by
        refine (memLp_norm_iff hY_m.aestronglyMeasurable).mp ?_
        simpa only [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] using hY_norm_j
      have h_diff := hXj.sub hYj
      have hint := (memLp_two_iff_integrable_sq_norm h_diff.aestronglyMeasurable).mp h_diff
      simpa using mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint 1
    have h_union_err : P.real (⋃ j : Fin (M_dy + 1),
          {ω | 1 ≤ ‖X (t_pt j) ω - randEuler h ψ B W ξ (t_pt j) ω‖ ^ 2}) ≤ δ / 2 := by
      have h1 := measureReal_iUnion_fintype_le (μ := P)
        (fun j : Fin (M_dy + 1) ↦ {ω | 1 ≤ ‖X (t_pt j) ω - randEuler h ψ B W ξ (t_pt j) ω‖ ^ 2})
      exact h1.trans ((Finset.sum_le_sum fun j _ ↦ h_err_markov j).trans hq_4)
    have h_tot := (measureReal_mono (μ := P) hsub_ev).trans (measureReal_union_le _ _)
    have h_disc_split :
        4 / c ^ 2 * (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + Matrix.trace (Bᵀ * B) * T) +
        64 / c ^ 4 * (Matrix.trace (Bᵀ * B) * T *
          (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P + 2 * T * (2 * b + 2 * h * ‖ψ z₀‖ ^ 2 + Matrix.trace (Bᵀ * B)))) =
        eb + coeff_h * h := by
      dsimp [eb, exitBound, coeff_h]; ring
    linarith
  calc P (dyadicBad T (c + 1) X z₀ m)
      = ENNReal.ofReal (P.real (dyadicBad T (c + 1) X z₀ m)) :=
          (ofReal_measureReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal eb := ENNReal.ofReal_le_ofReal h_real_le

end LipschitzFlowBounds

end Papers.arxiv_2403_19587

end
end
