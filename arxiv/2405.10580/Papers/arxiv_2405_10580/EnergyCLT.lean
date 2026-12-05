module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_10580.Specificity
public import Papers.arxiv_2405_10580.EnergyMeasures

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Gaussian Central Limit Theorem for Multi-Trial Energy Consumption

This module formalizes Section 6.3 and Appendix A.3 of Eugenia Franco and Juan J. L. Velázquez,
"A stochastic version of the Hopfield-Ninio kinetic proofreading model" (`arXiv:2405.10580`,
DOI `10.1137/24m1664861`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Main declarations:
* `Papers.arxiv_2405_10580.atpGenFun`, `Papers.arxiv_2405_10580.atpGenFunPole`,
  `Papers.arxiv_2405_10580.charFun_singleTrialAtpMeasure_eq_atpGenFun`,
  `Papers.arxiv_2405_10580.atpGenFun_eq_div_one_add`,
  `Papers.arxiv_2405_10580.atpGenFun_eq_pole_formula`,
  `Papers.arxiv_2405_10580.atpGenFun_at_pole`,
  `Papers.arxiv_2405_10580.atpGenFun_pole_literal_counterexample`: generating function `G(z)`
  and closed forms.
* `Papers.arxiv_2405_10580.tendsto_atpGenFun_remainder_pow`:
  remainder asymptotics `(1 + (z_N / z_0)^N τ (1 - z_N))^(M_N) → 1`.
* `Papers.arxiv_2405_10580.multiTrialAtpProbMeasure`,
  `Papers.arxiv_2405_10580.tendsto_atp_critical_tau_mul_atTop`,
  `Papers.arxiv_2405_10580.tendsto_charFun_multiTrialAtp_gaussian`,
  `Papers.arxiv_2405_10580.tendsto_multiTrialAtpProbMeasure_gaussian`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_multiTrialAtp_gaussian`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_sum_iIndepFun_atp_gaussian`,
  `exists_multiTrialAtp_gaussian_witness`: Gaussian CLT for standardized multi-trial ATP
  consumption.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal MeasureTheory

/-! ### Private measure, exponential, and critical-time asymptotic helpers -/

private lemma integral_finset_sum_smul_dirac {α ι F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (p : ι → α) (f : α → F) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (p i)) =
      ∑ i ∈ s, w i • f (p i) := by
  rw [integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi)]
  · exact fun i _ ↦
      (integrable_dirac (f := f) (a := p i) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma tendsto_one_add_pow_exp_of_tendsto_mul {M : ℕ → ℕ} {g : ℕ → ℂ} {a : ℂ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hg : Tendsto (fun N : ℕ ↦ (M N : ℂ) * g N) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ (1 + g N) ^ M N) atTop (𝓝 (Complex.exp a)) := by
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (M N : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hM)
    have hmul : Tendsto (fun N : ℕ ↦ (M N : ℂ)⁻¹ * ((M N : ℂ) * g N)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hinv.mul hg
    refine hmul.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with N hMN
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hMN.ne')]
  have hg_half : ∀ᶠ N in atTop, ‖g N‖ ≤ 1 / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hg0) (1 / 2) (by norm_num)] with N hN
    simpa [dist_zero_right] using hN.le
  have hdiff : Tendsto
      (fun N : ℕ ↦ (M N : ℂ) * Complex.log (1 + g N) - (M N : ℂ) * g N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hg.norm.mul hg0.norm)
    filter_upwards [hg_half] with N hN
    have hlt1 : ‖g N‖ < 1 := lt_of_le_of_lt hN (by norm_num)
    have hinv2 : (1 - ‖g N‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (sub_pos.mpr hlt1) two_pos]; linarith
    have hle : ‖Complex.log (1 + g N) - g N‖ ≤ ‖g N‖ ^ 2 :=
      (Complex.norm_log_one_add_sub_self_le hlt1).trans <|
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2 (sq_nonneg _))
          zero_le_two).trans_eq (by ring)
    rw [← mul_sub, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans_eq (by ring)
  have hlog : Tendsto (fun N : ℕ ↦ (M N : ℂ) * Complex.log (1 + g N)) atTop (𝓝 a) := by
    simpa using hg.add hdiff
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hg_half] with N hN
  have hne : 1 + g N ≠ 0 := fun h0 ↦ by
    have heq := eq_neg_of_add_eq_zero_right h0; rw [heq, norm_neg, norm_one] at hN; linarith
  dsimp only [Function.comp_apply]
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

private lemma norm_exp_I_mul_sub_quadratic_le {r : ℝ} (hr : |r| ≤ 1) :
    ‖Complex.exp ((r : ℂ) * Complex.I) -
      (1 + (r : ℂ) * Complex.I - (r : ℂ) ^ 2 / 2)‖ ≤ |r| ^ 3 := by
  let w : ℂ := (r : ℂ) * Complex.I
  have hw : ‖w‖ ≤ 1 := by simpa [w, Complex.norm_real, Complex.norm_I] using hr
  have hbd := Complex.exp_bound hw (by decide : 0 < 3)
  have hsum : ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ) =
      1 + (r : ℂ) * Complex.I - (r : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat, w, mul_pow, Complex.I_sq]
    ring
  rw [hsum, show ‖w‖ = |r| by simp [w, Complex.norm_real, Complex.norm_I]] at hbd
  refine hbd.trans (mul_le_of_le_one_right (pow_nonneg (abs_nonneg r) 3) ?_)
  norm_num [Nat.factorial]

private lemma norm_atp_clt_denom_error_le {τ θ : ℝ} (hτ : 0 ≤ τ)
    (hθ : |θ| ≤ 1) (hu : |τ * θ| ≤ 1) :
    ‖Complex.exp (((τ * θ : ℝ) : ℂ) * Complex.I) *
        (1 + (τ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))) -
      (1 + (((τ * θ : ℝ) : ℂ) ^ 2 + (τ : ℂ) * (θ : ℂ) ^ 2) / 2)‖ ≤
      (1 / 2 : ℝ) * |τ * θ| * (τ * θ ^ 2) + (1 / 2 : ℝ) * |τ * θ| ^ 3 +
        (1 / 4 : ℝ) * |τ * θ| ^ 2 * (τ * θ ^ 2) + 3 * (τ * |θ| ^ 3) + 2 * |τ * θ| ^ 3 := by
  let u : ℝ := τ * θ
  let Rθ := Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I - (θ : ℂ) ^ 2 / 2)
  let Ru := Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)
  let A : ℂ := 1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2
  let C : ℂ := 1 - (u : ℂ) * Complex.I + (τ : ℂ) * (θ : ℂ) ^ 2 / 2
  have hA_le : ‖A‖ ≤ 3 := by
    have h1 : ‖(u : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one]; exact hu
    have h2 : ‖(u : ℂ) ^ 2 / 2‖ ≤ 1 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
      nlinarith [sq_nonneg |u|, abs_nonneg u]
    have h12 : ‖1 + (u : ℂ) * Complex.I‖ ≤ 2 :=
      (norm_add_le _ _).trans (by linarith [norm_one (α := ℂ)])
    exact (norm_sub_le _ _).trans (by linarith)
  have hF_le : ‖1 + (τ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ 2 := by
    have h1e : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
      rw [norm_sub_rev, mul_comm]
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    calc ‖1 + (τ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ 1 + τ * ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ :=
          (norm_add_le _ _).trans (by rw [norm_one, norm_mul, Complex.norm_of_nonneg hτ])
      _ ≤ 1 + τ * |θ| := by gcongr
      _ ≤ 2 := by linarith [show τ * |θ| ≤ 1 by simpa [u, abs_mul, abs_of_nonneg hτ] using hu]
  have hdiff_eq : Complex.exp ((u : ℂ) * Complex.I) *
        (1 + (τ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))) -
        (1 + ((u : ℂ) ^ 2 + (τ : ℂ) * (θ : ℂ) ^ 2) / 2) =
      (u : ℂ) * Complex.I * ((τ : ℂ) * (θ : ℂ) ^ 2 / 2) +
        ((u : ℂ) ^ 2 / 2) * ((u : ℂ) * Complex.I) -
        ((u : ℂ) ^ 2 / 2) * ((τ : ℂ) * (θ : ℂ) ^ 2 / 2) - A * ((τ : ℂ) * Rθ) +
        Ru * (1 + (τ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))) := by
    have h1 : Complex.exp ((u : ℂ) * Complex.I) = A + Ru := by dsimp only [A, Ru]; ring
    have h2 : 1 + (τ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I)) = C - (τ : ℂ) * Rθ := by
      dsimp only [C, Rθ]; rw [show (u : ℂ) = (τ : ℂ) * (θ : ℂ) by push_cast [u]; rfl]; ring
    rw [h1, h2]; dsimp only [A, C]; ring_nf; rw [Complex.I_sq]; ring
  have ht1 : ‖(u : ℂ) * Complex.I * ((τ : ℂ) * (θ : ℂ) ^ 2 / 2)‖ =
      (1 / 2 : ℝ) * |u| * (τ * θ ^ 2) := by
    simp only [norm_mul, Complex.norm_I, mul_one, norm_div, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.norm_of_nonneg hτ, show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
  have ht2 : ‖((u : ℂ) ^ 2 / 2) * ((u : ℂ) * Complex.I)‖ = (1 / 2 : ℝ) * |u| ^ 3 := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
  have ht3 : ‖((u : ℂ) ^ 2 / 2) * ((τ : ℂ) * (θ : ℂ) ^ 2 / 2)‖ =
      (1 / 4 : ℝ) * |u| ^ 2 * (τ * θ ^ 2) := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hτ, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
  have ht4 : ‖A * ((τ : ℂ) * Rθ)‖ ≤ 3 * (τ * |θ| ^ 3) := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hτ]
    exact mul_le_mul hA_le (mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_quadratic_le hθ) hτ)
      (by positivity) (by norm_num)
  have ht5 : ‖Ru * (1 + (τ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤ 2 * |u| ^ 3 :=
    (norm_mul _ _).trans_le <| (mul_le_mul (norm_exp_I_mul_sub_quadratic_le hu) hF_le
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have htri (a b c d e : ℂ) : ‖a + b - c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
    linarith [norm_add_le (a + b - c - d) e, norm_sub_le (a + b - c) d,
      norm_sub_le (a + b) c, norm_add_le a b]
  rw [hdiff_eq]
  exact (htri _ _ _ _ _).trans (by linarith [ht1, ht2, ht3, ht4, ht5])

private lemma tendsto_criticalTime_div_self {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) :
    Tendsto (fun N : ℕ ↦ criticalTime (M N) N / N) atTop (𝓝 0) := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N :=
    (hM.eventually_gt_atTop 1).mono fun _ h ↦ by exact_mod_cast h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hM)) ?_ ?_
  · filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
    exact div_nonneg (criticalTime_pos hMN hN).le (Nat.cast_nonneg N)
  · filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdiv := div_le_div_of_nonneg_right (criticalTime_le_div_log hMN hN) hNpos.le
    rwa [div_right_comm, div_self hNpos.ne', one_div] at hdiv

private lemma tendsto_atp_critical_denom {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ 1 + x * criticalTime (M N) N / N) atTop (𝓝 1) := by
  simpa [mul_div_assoc] using
    (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_criticalTime_div_self hM).const_mul x)

private lemma tendsto_atp_critical_factor {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ 1 + x * (1 + criticalTime (M N) N) / N) atTop (𝓝 1) := by
  have hsum : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ + criticalTime (M N) N / N) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
        (tendsto_criticalTime_div_self hM)
  have hrat : Tendsto (fun N : ℕ ↦ (1 + criticalTime (M N) N) / N) atTop (𝓝 0) :=
    hsum.congr fun N ↦ by rw [← one_div, ← add_div]
  simpa [mul_div_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).add (hrat.const_mul x)

private lemma eventually_atp_critical_pos {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) :
    ∀ᶠ N in atTop, 1 < M N ∧ 1 ≤ N ∧ 0 < criticalTime (M N) N ∧
      0 < criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N) ∧
      0 < 1 + x * criticalTime (M N) N / N := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N :=
    (hM.eventually_gt_atTop 1).mono fun _ h ↦ by exact_mod_cast h
  filter_upwards [hMgt, eventually_ge_atTop 1,
    (tendsto_atp_critical_factor hM x).eventually (Ioi_mem_nhds zero_lt_one),
    (tendsto_atp_critical_denom hM x).eventually (Ioi_mem_nhds zero_lt_one)] with
      N hMN hN h1 h2
  have hτc : 0 < criticalTime (M N) N := criticalTime_pos hMN hN
  exact ⟨hMN, hN, hτc, mul_pos hτc h1, h2⟩

private lemma tendsto_mul_atp_critical_prob {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
      (M N : ℝ) * (τ / (1 + τ)) ^ N) atTop (𝓝 (Real.exp x)) := by
  let u : ℕ → ℝ := fun N ↦ (x / N) / (1 + x * criticalTime (M N) N / N)
  have hNu : Tendsto (fun N : ℕ ↦ (N : ℂ) * (u N : ℂ)) atTop (𝓝 (x : ℂ)) := by
    have hdiv : Tendsto (fun N ↦ x / (1 + x * criticalTime (M N) N / N)) atTop (𝓝 x) := by
      have h := (tendsto_const_nhds (x := x)).div (tendsto_atp_critical_denom hM x) one_ne_zero
      rw [div_one] at h; exact h
    have hdivR : Tendsto (fun N : ℕ ↦ (N : ℝ) * u N) atTop (𝓝 x) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      dsimp only [u]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hdivR
  have hpowR : Tendsto (fun N : ℕ ↦ (1 + u N) ^ N) atTop (𝓝 (Real.exp x)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      (Complex.tendsto_one_add_pow_exp_of_tendsto hNu)
    refine (hre.congr fun N ↦ ?_).trans_eq (by rw [← Complex.ofReal_exp, Complex.ofReal_re])
    change ((1 + (u N : ℂ)) ^ N).re = (1 + u N) ^ N; norm_cast
  refine hpowR.congr' ?_
  filter_upwards [eventually_atp_critical_pos hM x] with N ⟨hMN, hN, _, _, hden_pos⟩
  dsimp only
  let τc := criticalTime (M N) N
  let τ := τc * (1 + x * (1 + τc) / N)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1τ : 1 + τ = (1 + τc) * (1 + x * τc / N) := by dsimp only [τ]; field_simp [hN']; ring
  have hu1 : 1 + u N = (1 + x * (1 + τc) / N) / (1 + x * τc / N) := by
    dsimp only [u]; rw [one_add_div hden_pos.ne']; congr 1; ring
  have hcrit : (M N : ℝ) * (τc / (1 + τc)) ^ N = 1 := by
    simpa [singleTrialProb_def] using mul_singleTrialProb_criticalTime_eq_one hMN hN
  rw [show τ / (1 + τ) = (τc / (1 + τc)) * (1 + u N) by rw [hu1, h1τ, div_mul_div_comm],
    mul_pow, ← mul_assoc, hcrit, one_mul]

private lemma tendsto_log_div_sqrt_atTop {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) :
    Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / √(M N : ℝ)) atTop (𝓝 0) := by
  have hlim :=
    (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  exact (hlim.comp hM).congr fun N ↦ by dsimp only [Function.comp_apply]; rw [Real.sqrt_eq_rpow]

/-! ### Section 6.3 & Appendix A.3: Generating Function and Remainder Asymptotics -/

/-- Probability generating function `G(z) = ∑_{k=0}^N z^k m_k(∞)` of the single-trial ATP
consumption probabilities (`App A.3`). -/
noncomputable def atpGenFun (τ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), z ^ k * (atpStepProb τ N k : ℂ)

/-- Definitional unfolding of `atpGenFun`. -/
theorem atpGenFun_def (τ : ℝ) (N : ℕ) (z : ℂ) :
    atpGenFun τ N z = ∑ k ∈ Finset.range (N + 1), z ^ k * (atpStepProb τ N k : ℂ) := rfl

/-- Characteristic function of `(singleTrialAtpMeasure τ N).map Nat.cast` expressed as the
generating function evaluated on the unit circle `exp (i θ)` for `0 ≤ τ`. -/
theorem charFun_singleTrialAtpMeasure_eq_atpGenFun {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) (θ : ℝ) :
    charFun ((singleTrialAtpMeasure τ N).map (Nat.cast : ℕ → ℝ)) θ =
      atpGenFun τ N (Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    singleTrialAtpMeasure_def,
    integral_finset_sum_smul_dirac _ _ (fun k _ ↦ atpStepProb_nonneg hτ N k), atpGenFun_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.real_smul, ← Complex.exp_nat_mul, mul_comm (atpStepProb τ N k : ℂ)]
  congr 2; push_cast; ring

/-- Pole `z_0 = 1 + τ⁻¹` (`\eqref{z0}`) of the rational representation of `atpGenFun`. -/
noncomputable def atpGenFunPole (τ : ℝ) : ℝ := 1 + τ⁻¹

/-- Definitional unfolding of `atpGenFunPole`. -/
theorem atpGenFunPole_def (τ : ℝ) : atpGenFunPole τ = 1 + τ⁻¹ := rfl

/-- For `τ > 0`, the pole `z_0 = 1 + τ⁻¹` satisfies `1 < z_0`. -/
theorem one_lt_atpGenFunPole {τ : ℝ} (hτ : 0 < τ) : 1 < atpGenFunPole τ := by
  rw [atpGenFunPole_def]; linarith [inv_pos.mpr hτ]

/-- For `τ > 0`, `z_0⁻¹ = τ / (1 + τ)`. -/
theorem inv_atpGenFunPole {τ : ℝ} (hτ : 0 < τ) : (atpGenFunPole τ)⁻¹ = τ / (1 + τ) := by
  have h1τ : 1 + τ ≠ 0 := by linarith
  rw [atpGenFunPole_def]; field_simp [hτ.ne', h1τ]; ring

/-- Closed-form rational expression for `G(z)` when `0 ≤ τ` and `1 + τ (1 - z) ≠ 0`
(`\eqref{G almost final}`). -/
theorem atpGenFun_eq_div_one_add {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) {z : ℂ}
    (hz : 1 + (τ : ℂ) * (1 - z) ≠ 0) :
    atpGenFun τ N z =
      (1 + (z * (τ : ℂ) / (1 + (τ : ℂ))) ^ N * (τ : ℂ) * (1 - z)) /
        (1 + (τ : ℂ) * (1 - z)) := by
  have h1τc : (1 + (τ : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + τ ≠ 0)
  let a : ℂ := z * (τ : ℂ) / (1 + (τ : ℂ))
  have ha1 : 1 - a = (1 + (τ : ℂ) * (1 - z)) / (1 + (τ : ℂ)) := by
    dsimp only [a]; field_simp [h1τc]; ring
  have ha_ne : a ≠ 1 := fun ha ↦ hz <| by
    have h0 : (1 + (τ : ℂ) * (1 - z)) / (1 + (τ : ℂ)) = 0 := by rw [← ha1, ha, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right h1τc
  have hsum : atpGenFun τ N z = a ^ N + (1 + (τ : ℂ))⁻¹ * ∑ k ∈ Finset.range N, a ^ k := by
    rw [atpGenFun_def, Finset.sum_range_succ, atpStepProb_self]
    have hhead : ∑ k ∈ Finset.range N, z ^ k * (atpStepProb τ N k : ℂ) =
        (1 + (τ : ℂ))⁻¹ * ∑ k ∈ Finset.range N, a ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [atpStepProb_of_lt _ (Finset.mem_range.mp hk)]
      dsimp only [a]; push_cast; simp only [div_pow, mul_pow]; ring
    rw [hhead, show z ^ N * (((τ / (1 + τ)) ^ N : ℝ) : ℂ) = a ^ N by
      dsimp only [a]; push_cast; simp only [div_pow, mul_pow]; ring, add_comm]
  rw [hsum, geom_sum_eq ha_ne,
    show (a ^ N - 1) / (a - 1) = (1 - a ^ N) / (1 - a) by
      rw [← neg_sub 1 (a ^ N), ← neg_sub 1 a, neg_div_neg_eq], ha1]
  field_simp [h1τc, hz]; ring

/-- **Lemma**: for `τ > 0` and `z ≠ z_0`,
`G(z) = ((z_0 - 1) / (z_0 - z)) * (1 + (z / z_0)^N τ (1 - z))`. -/
theorem atpGenFun_eq_pole_formula {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {z : ℂ}
    (hz : z ≠ (atpGenFunPole τ : ℂ)) :
    atpGenFun τ N z =
      (((atpGenFunPole τ : ℂ) - 1) / ((atpGenFunPole τ : ℂ) - z)) *
        (1 + (z / (atpGenFunPole τ : ℂ)) ^ N * (τ : ℂ) * (1 - z)) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hz0_ne : (atpGenFunPole τ : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hden_eq : 1 + (τ : ℂ) * (1 - z) = (τ : ℂ) * ((atpGenFunPole τ : ℂ) - z) := by
    rw [atpGenFunPole_def]; push_cast; field_simp [hτc]; ring
  have hden_ne : 1 + (τ : ℂ) * (1 - z) ≠ 0 := by rw [hden_eq]; exact mul_ne_zero hτc hz0_ne
  have ha_eq : z * (τ : ℂ) / (1 + (τ : ℂ)) = z / (atpGenFunPole τ : ℂ) := by
    have hinv : (atpGenFunPole τ : ℂ) = (1 + (τ : ℂ)) / (τ : ℂ) := by
      rw [atpGenFunPole_def]; push_cast; field_simp [hτc]; ring
    rw [hinv, div_div_eq_mul_div]
  have hz0_sub : (atpGenFunPole τ : ℂ) - 1 = (τ : ℂ)⁻¹ := by
    rw [atpGenFunPole_def]; push_cast; ring
  rw [atpGenFun_eq_div_one_add hτ.le N hden_ne, ha_eq, hden_eq, hz0_sub]
  field_simp [hτc, hz0_ne]

/-- Value of `atpGenFun` at the removable singularity `z = z_0 = 1 + τ⁻¹` for `τ > 0`:
`G(z_0) = 1 + N / (1 + τ)`. -/
theorem atpGenFun_at_pole {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    atpGenFun τ N (atpGenFunPole τ : ℂ) = 1 + (N : ℂ) / (1 + (τ : ℂ)) := by
  have hprod : (atpGenFunPole τ : ℂ) * ((τ : ℂ) / (1 + (τ : ℂ))) = 1 := by
    rw [← show ((atpGenFunPole τ : ℂ))⁻¹ = (τ : ℂ) / (1 + (τ : ℂ)) by
        exact_mod_cast inv_atpGenFunPole hτ]
    exact mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (one_lt_atpGenFunPole hτ)).ne')
  rw [atpGenFun_def, Finset.sum_range_succ, atpStepProb_self]
  have hhead : ∑ k ∈ Finset.range N, (atpGenFunPole τ : ℂ) ^ k * (atpStepProb τ N k : ℂ) =
      (N : ℂ) / (1 + (τ : ℂ)) := by
    have hterm : ∀ k ∈ Finset.range N,
        (atpGenFunPole τ : ℂ) ^ k * (atpStepProb τ N k : ℂ) = (1 + (τ : ℂ))⁻¹ := fun k hk ↦ by
      rw [atpStepProb_of_lt _ (Finset.mem_range.mp hk)]
      push_cast; rw [mul_left_comm, ← mul_pow, hprod, one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_eq_mul_inv]
  rw [hhead, show (atpGenFunPole τ : ℂ) ^ N * (((τ / (1 + τ)) ^ N : ℝ) : ℂ) = 1 by
    push_cast; rw [← mul_pow, hprod, one_pow], add_comm]

/-- Literal counterexample at the removable singularity `z = z_0` of `\label{lem:expression for G}`
(`main.tex` line 1814): at `τ = 1`, `N = 1`, and `z = atpGenFunPole 1 = 2`,
`atpGenFun 1 1 2 = 3 / 2 ≠ 0`, whereas the literal right-hand side `(z_0 - 1)/(z_0 - z) * ...`
divides by zero and evaluates to `0` (`G(z_0) = 1 + N / (1 + τ) ≠ 0` for every `τ > 0`, `N`). -/
theorem atpGenFun_pole_literal_counterexample :
    (0 : ℝ) < 1 ∧
      atpGenFun 1 1 (atpGenFunPole 1 : ℂ) = 3 / 2 ∧
      (((atpGenFunPole 1 : ℂ) - 1) /
        ((atpGenFunPole 1 : ℂ) - (atpGenFunPole 1 : ℂ))) *
        (1 + ((atpGenFunPole 1 : ℂ) / (atpGenFunPole 1 : ℂ)) ^ 1 * (1 : ℂ) *
          (1 - (atpGenFunPole 1 : ℂ))) = 0 ∧
      atpGenFun 1 1 (atpGenFunPole 1 : ℂ) ≠
        (((atpGenFunPole 1 : ℂ) - 1) /
          ((atpGenFunPole 1 : ℂ) - (atpGenFunPole 1 : ℂ))) *
          (1 + ((atpGenFunPole 1 : ℂ) / (atpGenFunPole 1 : ℂ)) ^ 1 * (1 : ℂ) *
            (1 - (atpGenFunPole 1 : ℂ))) := by
  have hG : atpGenFun 1 1 (atpGenFunPole 1 : ℂ) = 3 / 2 := by
    rw [atpGenFun_at_pole zero_lt_one 1]; norm_num
  have hrhs : (((atpGenFunPole 1 : ℂ) - 1) /
      ((atpGenFunPole 1 : ℂ) - (atpGenFunPole 1 : ℂ))) *
      (1 + ((atpGenFunPole 1 : ℂ) / (atpGenFunPole 1 : ℂ)) ^ 1 * (1 : ℂ) *
        (1 - (atpGenFunPole 1 : ℂ))) = 0 := by simp
  refine ⟨zero_lt_one, hG, hrhs, ?_⟩
  rw [hG, hrhs]; norm_num

/-- **Lemma**: assuming `M_N → ∞`, `τ = τ_c (1 + x (1 + τ_c) / N)`,
and `‖z_N - 1‖ ≤ log(M_N) / (N √M_N)`, the remainder factor satisfies
`(1 + (z_N / z_0)^N τ (1 - z_N))^(M_N) → 1` as `N → ∞`. -/
theorem tendsto_atpGenFun_remainder_pow {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) {z : ℕ → ℂ}
    (hz : ∀ᶠ N in atTop, ‖z N - 1‖ ≤ Real.log (M N : ℝ) / ((N : ℝ) * √(M N : ℝ))) :
    Tendsto (fun N : ℕ ↦
      let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
      (1 + (z N / (atpGenFunPole τ : ℂ)) ^ N * (τ : ℂ) * (1 - z N)) ^ M N)
      atTop (𝓝 1) := by
  let τfn : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
  let w : ℕ → ℂ := fun N ↦ (z N / (atpGenFunPole (τfn N) : ℂ)) ^ N * (τfn N : ℂ) * (1 - z N)
  have hw_norm : Tendsto (fun N : ℕ ↦ (M N : ℝ) * ‖w N‖) atTop (𝓝 0) := by
    have hfac_le : ∀ᶠ N in atTop, 1 + x * (1 + criticalTime (M N) N) / N ≤ 2 :=
      ((tendsto_atp_critical_factor hM x).eventually
        (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le
    have hbd_lim : Tendsto (fun N : ℕ ↦
        Real.exp (Real.log (M N : ℝ) / √(M N : ℝ)) *
          ((M N : ℝ) * (τfn N / (1 + τfn N)) ^ N) * (2 / √(M N : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ Real.exp (Real.log (M N : ℝ) / √(M N : ℝ))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          Real.continuous_exp.continuousAt.tendsto.comp (tendsto_log_div_sqrt_atTop hM)
      simpa using (h1.mul (tendsto_mul_atp_critical_prob hM x)).mul
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp hM))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hbd_lim
    filter_upwards [eventually_atp_critical_pos hM x, hz, hfac_le] with N
        ⟨hMN, hN, hτc, hτ, _⟩ hzN hfac2
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlog_pos : 0 < Real.log (M N : ℝ) := Real.log_pos (by exact_mod_cast hMN)
    have hτ' : 0 < τfn N := hτ
    have hz0_pos : 0 < atpGenFunPole (τfn N) := zero_lt_one.trans (one_lt_atpGenFunPole hτ')
    have hz_bd : ‖z N‖ ^ N ≤ Real.exp (Real.log (M N : ℝ) / √(M N : ℝ)) := by
      have h1 : ‖z N‖ ≤ 1 + Real.log (M N : ℝ) / ((N : ℝ) * √(M N : ℝ)) := by
        have := norm_add_le (1 : ℂ) (z N - 1)
        rw [show (1 : ℂ) + (z N - 1) = z N by ring, norm_one] at this; linarith
      have h2 : ‖z N‖ ≤ Real.exp (Real.log (M N : ℝ) / ((N : ℝ) * √(M N : ℝ))) :=
        h1.trans (by linarith [Real.add_one_le_exp (Real.log (M N : ℝ) / ((N : ℝ) * √(M N : ℝ)))])
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 N
      rw [← Real.exp_nat_mul] at h3
      exact h3.trans_eq (congrArg Real.exp (by field_simp [hNpos.ne']))
    have hτ_bd : τfn N * ‖1 - z N‖ ≤ 2 / √(M N : ℝ) := by
      have hτ_le : τfn N ≤ 2 * (N : ℝ) / Real.log (M N : ℝ) :=
        (mul_le_mul_of_nonneg_left hfac2 hτc.le).trans <|
          (mul_le_mul_of_nonneg_right (criticalTime_le_div_log hMN hN)
            (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
      exact (mul_le_mul hτ_le (by simpa [norm_sub_rev] using hzN) (norm_nonneg _)
        (div_nonneg (by positivity) hlog_pos.le)).trans_eq
        (by field_simp [hNpos.ne', hlog_pos.ne'])
    dsimp only [w]
    rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_of_nonneg hτ'.le,
      Complex.norm_of_nonneg hz0_pos.le, div_eq_mul_inv, mul_pow, inv_atpGenFunPole hτ']
    calc (M N : ℝ) * (‖z N‖ ^ N * (τfn N / (1 + τfn N)) ^ N * τfn N * ‖1 - z N‖)
        = ‖z N‖ ^ N * ((M N : ℝ) * (τfn N / (1 + τfn N)) ^ N) * (τfn N * ‖1 - z N‖) := by ring
      _ ≤ Real.exp (Real.log (M N : ℝ) / √(M N : ℝ)) *
            ((M N : ℝ) * (τfn N / (1 + τfn N)) ^ N) * (2 / √(M N : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hz_bd (by positivity)) hτ_bd
            (by positivity) (by positivity)
  have hlim := tendsto_one_add_pow_exp_of_tendsto_mul hM <|
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [norm_mul, Complex.norm_natCast] using hw_norm)
  rwa [Complex.exp_zero] at hlim

/-! ### Section 6.3 & Appendix A.3: Multi-Trial Probability Measure & Gaussian CLT -/

/-- Safe totalized `ProbabilityMeasure ℕ` version of `multiTrialAtpMeasure τ N M`, defaulting
to `Measure.dirac 0` when `τ < 0`. -/
noncomputable def multiTrialAtpProbMeasure (τ : ℝ) (N M : ℕ) : ProbabilityMeasure ℕ :=
  if hτ : 0 ≤ τ then
    have := isProbabilityMeasure_multiTrialAtpMeasure hτ N M
    ⟨multiTrialAtpMeasure τ N M, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Underlying measure of `multiTrialAtpProbMeasure τ N M` whenever `0 ≤ τ`. -/
@[simp]
theorem coe_multiTrialAtpProbMeasure {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) :
    (multiTrialAtpProbMeasure τ N M : Measure ℕ) = multiTrialAtpMeasure τ N M := by
  simp [multiTrialAtpProbMeasure, hτ]

/-- Divergence of `τ N * M N` to `+∞` under `M_N → ∞` and `τ = τ_c (1 + x (1 + τ_c) / N)`. -/
theorem tendsto_atp_critical_tau_mul_atTop {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
      criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N) * M N)
      atTop atTop := by
  have hfac_ge : ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤ 1 + x * (1 + criticalTime (M N) N) / N :=
    ((tendsto_atp_critical_factor hM x).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h ↦ h.le
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) (Real.tendsto_sqrt_atTop.comp hM))
  filter_upwards [eventually_atp_critical_pos hM x, eventually_ge_atTop 2, hfac_ge] with N
      ⟨hMN, _, hτc, _, _⟩ hN2 hfac
  have hMpos : (0 : ℝ) < M N := Nat.cast_pos.mpr (by omega)
  have hrpow : (M N : ℝ) ^ ((N : ℝ)⁻¹) ≤ √(M N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hMN.le)
      (by rw [← one_div]; gcongr; exact_mod_cast hN2)
  have hτc_ge : (√(M N : ℝ))⁻¹ ≤ criticalTime (M N) N := by
    have hsub_pos : 0 < (M N : ℝ) ^ ((N : ℝ)⁻¹) - 1 := by rwa [criticalTime_def, inv_pos] at hτc
    rw [criticalTime_def]; exact inv_anti₀ hsub_pos (by linarith)
  have hprod_ge : √(M N : ℝ) ≤ criticalTime (M N) N * M N :=
    (le_of_eq (by field_simp [(Real.sqrt_pos.mpr hMpos).ne']; exact Real.sq_sqrt hMpos.le)).trans
      (mul_le_mul_of_nonneg_right hτc_ge hMpos.le)
  calc (1 / 2 : ℝ) * √(M N : ℝ) ≤ (1 / 2 : ℝ) * (criticalTime (M N) N * M N) := by gcongr
    _ = criticalTime (M N) N * (1 / 2 : ℝ) * M N := by ring
    _ ≤ criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N) * M N := by gcongr

private lemma charFun_multiTrialAtp_std {τ : ℝ} (hτ : 0 ≤ τ) {σ : ℝ} (hσ : 0 < σ) (N M : ℕ)
    (t : ℝ) :
    charFun ((multiTrialAtpMeasure τ N M).map (fun k : ℕ ↦ ((k : ℝ) - τ * M) / σ)) t =
      (Complex.exp (-(τ * (t / σ) : ℂ) * Complex.I) *
        atpGenFun τ N (Complex.exp (((t / σ : ℝ) : ℂ) * Complex.I))) ^ M := by
  let castHom : ℕ →+ ℝ :=
    { toFun := Nat.cast, map_zero' := by simp, map_add' := fun a b ↦ by push_cast; rfl }
  have hcast_meas : Measurable (castHom : ℕ → ℝ) := measurable_of_countable _
  have hconv : (multiTrialAtpMeasure τ N M).map (castHom : ℕ → ℝ) =
      ((singleTrialAtpMeasure τ N).map (castHom : ℕ → ℝ)).convolutionPower M := by
    simpa [multiTrialAtpMeasure_def, castHom] using
      Measure.map_convolutionPower (singleTrialAtpMeasure τ N) castHom hcast_meas M
  have hcomp : (fun k : ℕ ↦ ((k : ℝ) - τ * M) / σ) =
      ((fun y : ℝ ↦ y + -(τ * M / σ)) ∘ (fun y : ℝ ↦ σ⁻¹ * y)) ∘ (castHom : ℕ → ℝ) := by
    ext k; simp only [Function.comp_apply, castHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    field_simp [hσ.ne']; ring
  have : IsProbabilityMeasure (singleTrialAtpMeasure τ N) :=
    isProbabilityMeasure_singleTrialAtpMeasure hτ N
  have : IsFiniteMeasure ((singleTrialAtpMeasure τ N).map (castHom : ℕ → ℝ)) := inferInstance
  rw [hcomp, ← Measure.map_map ((measurable_add_const _).comp (measurable_const_mul _)) hcast_meas,
    ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
    charFun_map_add_const, charFun_map_mul, hconv, Measure.charFun_convolutionPower,
    show σ⁻¹ * t = t / σ by rw [div_eq_inv_mul]]
  rw [show (castHom : ℕ → ℝ) = Nat.cast from rfl, charFun_singleTrialAtpMeasure_eq_atpGenFun hτ,
    show Complex.exp (↑(inner ℝ (-(τ * ↑M / σ)) t) * Complex.I) =
      (Complex.exp (-(τ * (t / σ) : ℂ) * Complex.I)) ^ M by
      rw [← Complex.exp_nat_mul]; congr 1; simp [inner]; ring,
    mul_comm, ← mul_pow]

/-- Pointwise convergence of the characteristic functions of the standardized multi-trial ATP
measures to `charFun (gaussianReal 0 1) t` when `M_N → ∞`. -/
theorem tendsto_charFun_multiTrialAtp_gaussian {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x t : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
      let σ : ℝ := √(τ * (1 + τ) * M N)
      charFun ((multiTrialAtpMeasure τ N (M N)).map
        (fun k : ℕ ↦ ((k : ℝ) - τ * M N) / σ)) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
  let σ : ℕ → ℝ := fun N ↦ √(τ N * (1 + τ N) * M N)
  let θ : ℕ → ℝ := fun N ↦ t / σ N
  let u : ℕ → ℝ := fun N ↦ τ N * θ N
  have hvar_top : Tendsto (fun N : ℕ ↦ τ N * (1 + τ N) * M N) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_atp_critical_pos hM x).mono fun N ⟨_, _, _, hτ, _⟩ ↦ by
        have hτ' : 0 < τ N := hτ
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hτ'.le (by linarith))
          (Nat.cast_nonneg _))
      (tendsto_atp_critical_tau_mul_atTop hM x)
  have hσ_top : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp hvar_top
  have hθ0 : Tendsto θ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hσ_top
  have hu_le : ∀ᶠ N in atTop, |u N| ≤ |t| / √(M N : ℝ) := by
    filter_upwards [eventually_atp_critical_pos hM x, hσ_top.eventually_gt_atTop 0] with N
        ⟨_, _, _, hτ, _⟩ hσ
    have hτ' : 0 < τ N := hτ
    have hτ_le : τ N ≤ √(τ N * (1 + τ N)) :=
      (Real.sqrt_sq hτ'.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have hσ_eq : σ N = √(τ N * (1 + τ N)) * √(M N : ℝ) := Real.sqrt_mul (by positivity) _
    dsimp only [u, θ]
    rw [abs_mul, abs_of_pos hτ', abs_div, abs_of_pos hσ, hσ_eq,
      show τ N * (|t| / (√(τ N * (1 + τ N)) * √(M N : ℝ))) =
        (τ N / √(τ N * (1 + τ N))) * (|t| / √(M N : ℝ)) by ring]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hτ_le)
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by simpa [Real.norm_eq_abs] using hu_le)
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hM))
  have hrem_num : Tendsto (fun N : ℕ ↦
      (1 + (Complex.exp ((θ N : ℂ) * Complex.I) / (atpGenFunPole (τ N) : ℂ)) ^ N *
        (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I))) ^ M N) atTop (𝓝 1) := by
    let w : ℕ → ℂ := fun N ↦
      (Complex.exp ((θ N : ℂ) * Complex.I) / (atpGenFunPole (τ N) : ℂ)) ^ N *
        (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I))
    have hw_norm : Tendsto (fun N : ℕ ↦ (M N : ℝ) * ‖w N‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (by simpa using (tendsto_mul_atp_critical_prob hM x).mul hu0.abs)
      filter_upwards [eventually_atp_critical_pos hM x] with N ⟨_, _, _, hτ, _⟩
      have hτ' : 0 < τ N := hτ
      have hz0_pos : 0 < atpGenFunPole (τ N) := zero_lt_one.trans (one_lt_atpGenFunPole hτ')
      have hsub : ‖1 - Complex.exp ((θ N : ℂ) * Complex.I)‖ ≤ |θ N| := by
        rw [norm_sub_rev, mul_comm]
        simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ N)
      dsimp only [w, u]
      rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_of_nonneg hz0_pos.le, div_eq_mul_inv, one_mul, inv_atpGenFunPole hτ',
        Complex.norm_of_nonneg hτ'.le, abs_mul, abs_of_pos hτ']
      calc (M N : ℝ) * ((τ N / (1 + τ N)) ^ N * τ N * ‖1 - Complex.exp ((θ N : ℂ) * Complex.I)‖)
          ≤ (M N : ℝ) * ((τ N / (1 + τ N)) ^ N * τ N * |θ N|) := by gcongr
        _ = (M N : ℝ) * (τ N / (1 + τ N)) ^ N * (τ N * |θ N|) := by ring
    have hw : Tendsto (fun N : ℕ ↦ (M N : ℂ) * w N) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa [norm_mul, Complex.norm_natCast] using hw_norm)
    simpa using tendsto_one_add_pow_exp_of_tendsto_mul hM hw
  let B : ℕ → ℂ := fun N ↦
    Complex.exp ((u N : ℂ) * Complex.I) *
      (1 + (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I)))
  have hB_pow : Tendsto (fun N : ℕ ↦ B N ^ M N) atTop (𝓝 (Complex.exp ((t : ℂ) ^ 2 / 2))) := by
    let E : ℕ → ℂ := fun N ↦ B N - (1 + ((u N : ℂ) ^ 2 + (τ N : ℂ) * (θ N : ℂ) ^ 2) / 2)
    have hE_lim : Tendsto (fun N : ℕ ↦ (M N : ℂ) * E N) atTop (𝓝 0) := by
      have hM_u3 : Tendsto (fun N : ℕ ↦ (M N : ℝ) * |u N| ^ 3) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
          ((tendsto_const_nhds (x := |t| ^ 3)).div_atTop (Real.tendsto_sqrt_atTop.comp hM))
        filter_upwards [hM.eventually_gt_atTop 0, hu_le] with N hMpos huN
        have hsqrt_pos : 0 < √(M N : ℝ) := Real.sqrt_pos.mpr hMpos
        calc (M N : ℝ) * |u N| ^ 3 ≤ (M N : ℝ) * (|t| / √(M N : ℝ)) ^ 3 := by gcongr
          _ = |t| ^ 3 / √(M N : ℝ) := by
              rw [div_pow, show √(M N : ℝ) ^ 3 = √(M N : ℝ) ^ 2 * √(M N : ℝ) by ring,
                Real.sq_sqrt hMpos.le]; field_simp [hsqrt_pos.ne']
      have hM_τθ3 : Tendsto (fun N : ℕ ↦ (M N : ℝ) * τ N * |θ N| ^ 3) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := |t| ^ 3)).div_atTop hσ_top)
        · filter_upwards [eventually_atp_critical_pos hM x] with N ⟨_, _, _, hτ, _⟩
          have hτ' : 0 < τ N := hτ; positivity
        · filter_upwards [eventually_atp_critical_pos hM x, hσ_top.eventually_gt_atTop 0] with N
              ⟨hMN, _, _, hτ, _⟩ hσ
          have hτ' : 0 < τ N := hτ
          have hMpos : (0 : ℝ) < M N := Nat.cast_pos.mpr (by omega)
          dsimp only [θ]
          rw [abs_div, abs_of_pos hσ, div_pow, show σ N ^ 3 = σ N ^ 2 * σ N by ring,
            show σ N ^ 2 = τ N * (1 + τ N) * M N from Real.sq_sqrt (by positivity),
            show (M N : ℝ) * τ N * (|t| ^ 3 / (τ N * (1 + τ N) * M N * σ N)) =
              (|t| ^ 3 / σ N) * (1 + τ N)⁻¹ by
              field_simp [hτ'.ne', hMpos.ne', hσ.ne', (by linarith : 1 + τ N ≠ 0)]]
          exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      have hM_τθ2 : ∀ᶠ N in atTop, (M N : ℝ) * τ N * θ N ^ 2 ≤ t ^ 2 := by
        filter_upwards [eventually_atp_critical_pos hM x] with N ⟨hMN, _, _, hτ, _⟩
        have hτ' : 0 < τ N := hτ
        have hMpos : (0 : ℝ) < M N := Nat.cast_pos.mpr (by omega)
        dsimp only [θ, σ]; rw [div_pow, Real.sq_sqrt (by positivity),
          show (M N : ℝ) * τ N * (t ^ 2 / (τ N * (1 + τ N) * M N)) = t ^ 2 / (1 + τ N) by
            field_simp [hτ'.ne', hMpos.ne', (by linarith : 1 + τ N ≠ 0)]]
        exact div_le_self (sq_nonneg t) (by linarith)
      have hbd_lim : Tendsto (fun N : ℕ ↦
          (1 / 2 : ℝ) * |u N| * t ^ 2 + (1 / 2 : ℝ) * ((M N : ℝ) * |u N| ^ 3) +
            (1 / 4 : ℝ) * |u N| ^ 2 * t ^ 2 + 3 * ((M N : ℝ) * τ N * |θ N| ^ 3) +
            2 * ((M N : ℝ) * |u N| ^ 3)) atTop (𝓝 0) := by
        simpa using ((((((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hu0.abs).mul_const (t ^ 2)).add
          (hM_u3.const_mul (1 / 2 : ℝ))).add
          (((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (hu0.abs.pow 2)).mul_const (t ^ 2))).add
          (hM_τθ3.const_mul 3)).add (hM_u3.const_mul 2)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_lim
      have hθ1 : ∀ᶠ N in atTop, |θ N| ≤ 1 :=
        (Metric.tendsto_nhds.mp hθ0 1 one_pos).mono fun _ h ↦ by simpa [Real.dist_eq] using h.le
      have hu1 : ∀ᶠ N in atTop, |u N| ≤ 1 :=
        (Metric.tendsto_nhds.mp hu0 1 one_pos).mono fun _ h ↦ by simpa [Real.dist_eq] using h.le
      filter_upwards [eventually_atp_critical_pos hM x, hθ1, hu1, hM_τθ2] with N
          ⟨_, _, _, hτ, _⟩ hθN huN hτθ2
      have hbd_E := norm_atp_clt_denom_error_le (show 0 < τ N from hτ).le hθN huN
      rw [norm_mul, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left hbd_E (Nat.cast_nonneg _)).trans ?_
      rw [show (M N : ℝ) * ((1 / 2 : ℝ) * |u N| * (τ N * θ N ^ 2) + (1 / 2 : ℝ) * |u N| ^ 3 +
            (1 / 4 : ℝ) * |u N| ^ 2 * (τ N * θ N ^ 2) + 3 * (τ N * |θ N| ^ 3) + 2 * |u N| ^ 3) =
          (1 / 2 : ℝ) * |u N| * ((M N : ℝ) * τ N * θ N ^ 2) +
            (1 / 2 : ℝ) * ((M N : ℝ) * |u N| ^ 3) +
            (1 / 4 : ℝ) * |u N| ^ 2 * ((M N : ℝ) * τ N * θ N ^ 2) +
            3 * ((M N : ℝ) * τ N * |θ N| ^ 3) + 2 * ((M N : ℝ) * |u N| ^ 3) by ring]
      gcongr
    have hMB : Tendsto (fun N : ℕ ↦ (M N : ℂ) * (B N - 1)) atTop (𝓝 ((t : ℂ) ^ 2 / 2)) := by
      have hsum : Tendsto (fun N : ℕ ↦ (t : ℂ) ^ 2 / 2 + (M N : ℂ) * E N) atTop
          (𝓝 ((t : ℂ) ^ 2 / 2)) := by
        simpa using (tendsto_const_nhds (x := (t : ℂ) ^ 2 / 2)).add hE_lim
      refine hsum.congr' ?_
      filter_upwards [eventually_atp_critical_pos hM x] with N ⟨hMN, _, _, hτ, _⟩
      have hτ' : 0 < τ N := hτ
      have hMpos : (0 : ℝ) < M N := Nat.cast_pos.mpr (by omega)
      have hquadR : (M N : ℝ) * (u N ^ 2 + τ N * θ N ^ 2) / 2 = t ^ 2 / 2 := by
        have hσsq : σ N ^ 2 = τ N * (1 + τ N) * M N := Real.sq_sqrt (by positivity)
        dsimp only [u, θ]
        rw [show (M N : ℝ) * ((τ N * (t / σ N)) ^ 2 + τ N * (t / σ N) ^ 2) / 2 =
          (τ N * (1 + τ N) * M N) * t ^ 2 / σ N ^ 2 / 2 by ring,
          hσsq, mul_div_cancel_left₀ _ (by positivity)]
      have hquad : (M N : ℂ) * (((u N : ℂ) ^ 2 + (τ N : ℂ) * (θ N : ℂ) ^ 2) / 2) =
          (t : ℂ) ^ 2 / 2 := by exact_mod_cast (by simpa [mul_div_assoc] using hquadR)
      dsimp only [E]; rw [← hquad]; ring
    simpa using tendsto_one_add_pow_exp_of_tendsto_mul hM hMB
  have hchar_lim : Tendsto (fun N : ℕ ↦
        (1 + (Complex.exp ((θ N : ℂ) * Complex.I) / (atpGenFunPole (τ N) : ℂ)) ^ N *
          (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I))) ^ M N / B N ^ M N)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
    have hdiv := hrem_num.div hB_pow (Complex.exp_ne_zero _)
    rw [one_div, ← Complex.exp_neg] at hdiv
    exact hdiv.trans_eq (by rw [charFun_gaussianReal]; simp)
  refine hchar_lim.congr' ?_
  filter_upwards [eventually_atp_critical_pos hM x, hσ_top.eventually_gt_atTop 0] with N
      ⟨_, _, _, hτ, _⟩ hσ
  dsimp only
  have hτ' : 0 < τ N := hτ
  have hτc : (τ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ'.ne'
  have hz_ne : Complex.exp ((θ N : ℂ) * Complex.I) ≠ (atpGenFunPole (τ N) : ℂ) := fun heq ↦ by
    have hnorm := congrArg norm heq
    rw [Complex.norm_exp_ofReal_mul_I,
      Complex.norm_of_nonneg (zero_lt_one.trans (one_lt_atpGenFunPole hτ')).le] at hnorm
    linarith [one_lt_atpGenFunPole hτ']
  have hden_ne : 1 + (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I)) ≠ 0 := by
    rw [show 1 + (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I)) =
        (τ N : ℂ) * ((atpGenFunPole (τ N) : ℂ) - Complex.exp ((θ N : ℂ) * Complex.I)) by
      rw [atpGenFunPole_def]; push_cast; field_simp [hτc]; ring]
    exact mul_ne_zero hτc (sub_ne_zero.mpr hz_ne.symm)
  have ha_eq : Complex.exp ((θ N : ℂ) * Complex.I) * (τ N : ℂ) / (1 + (τ N : ℂ)) =
      Complex.exp ((θ N : ℂ) * Complex.I) / (atpGenFunPole (τ N) : ℂ) := by
    rw [show (atpGenFunPole (τ N) : ℂ) = (1 + (τ N : ℂ)) / (τ N : ℂ) by
      rw [atpGenFunPole_def]; push_cast; field_simp [hτc]; ring, div_div_eq_mul_div]
  have hAlg : (1 + (Complex.exp ((θ N : ℂ) * Complex.I) / (atpGenFunPole (τ N) : ℂ)) ^ N *
        (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I))) / B N =
      Complex.exp (-(τ N * (t / σ N) : ℂ) * Complex.I) *
        ((1 + (Complex.exp ((θ N : ℂ) * Complex.I) / (atpGenFunPole (τ N) : ℂ)) ^ N *
            (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I))) /
          (1 + (τ N : ℂ) * (1 - Complex.exp ((θ N : ℂ) * Complex.I)))) := by
    have hexp : Complex.exp (-(τ N * (t / σ N) : ℂ) * Complex.I) =
        (Complex.exp ((u N : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; dsimp only [u, θ]; push_cast; ring
    dsimp only [B]; rw [hexp]; field_simp [Complex.exp_ne_zero _, hden_ne]
  rw [← div_pow, hAlg, ← ha_eq, ← atpGenFun_eq_div_one_add hτ'.le N hden_ne,
    ← charFun_multiTrialAtp_std hτ'.le hσ]

/-- **Theorem (`\label{thm:gaussian ATP}`, probability-measure form)**: for `M_N → ∞` and
`τ = τ_c (1 + x (1 + τ_c) / N)`, the standardized multi-trial ATP distribution converges weakly to
`gaussianReal 0 1`. -/
theorem tendsto_multiTrialAtpProbMeasure_gaussian {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
      (multiTrialAtpProbMeasure τ N (M N)).map
        (fun k : ℕ ↦ ((k : ℝ) - τ * M N) / √(τ * (1 + τ) * M N)))
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  refine (tendsto_charFun_multiTrialAtp_gaussian hM x t).congr' ?_
  filter_upwards [eventually_atp_critical_pos hM x] with N ⟨_, _, _, hτ, _⟩
  simp [coe_multiTrialAtpProbMeasure hτ.le]

/-- **Theorem (`\label{thm:gaussian ATP}`, random-variable convergence in distribution)**:
if `E N` eventually has law `multiTrialAtpMeasure (τ N) N (M N)` where
`τ N = τ_c (1 + x (1 + τ_c) / N)` and `M_N → ∞`, and `Z` has law `gaussianReal 0 1`, then
`(E N - τ N * M N) / √(τ N * (1 + τ N) * M N)` converges in distribution to `Z`. -/
theorem tendstoInDistribution_multiTrialAtp_gaussian
    {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ)
    {E : (N : ℕ) → Ω N → ℕ} {Z : Ω' → ℝ}
    (hE_meas : ∀ N, AEMeasurable (E N) (P N))
    (hE : ∀ᶠ N in atTop,
      HasLaw (E N)
        (multiTrialAtpMeasure
          (criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)) N (M N))
        (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun N ω ↦
        let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
        ((E N ω : ℝ) - τ * M N) / √(τ * (1 + τ) * M N))
      atTop Z P P' where
  forall_aemeasurable N :=
    (measurable_of_countable (fun k : ℕ ↦
      let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
      ((k : ℝ) - τ * M N) / √(τ * (1 + τ) * M N))).comp_aemeasurable (hE_meas N)
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    rw [show (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨gaussianReal 0 1, inferInstance⟩
      from ProbabilityMeasure.toMeasure_injective (by simpa using hZ.map_eq)]
    refine (tendsto_multiTrialAtpProbMeasure_gaussian hM x).congr' ?_
    filter_upwards [eventually_atp_critical_pos hM x, hE] with N ⟨_, _, _, hτ, _⟩ hEN
    apply ProbabilityMeasure.toMeasure_injective
    let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
    let std : ℕ → ℝ := fun k ↦ ((k : ℝ) - τ * M N) / √(τ * (1 + τ) * M N)
    change ((multiTrialAtpProbMeasure τ N (M N)).map std : Measure ℝ) =
      (P N).map (fun ω ↦ std (E N ω))
    rw [ProbabilityMeasure.toMeasure_map, coe_multiTrialAtpProbMeasure hτ.le, ← hEN.map_eq,
      AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable (hE_meas N)]
    rfl

/-- **Theorem** for sums of i.i.d. single-trial ATP consumptions
(`\eqref{random variable ATP consumption}`): if `K N : Fin (M N) → Ω N → ℕ` are eventually
i.i.d. with law `singleTrialAtpMeasure (τ N) N`, then
`((∑ i, K N i) - τ N * M N) / √(τ N * (1 + τ N) * M N)` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_sum_iIndepFun_atp_gaussian
    {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ)
    {K : (N : ℕ) → Fin (M N) → Ω N → ℕ} {Z : Ω' → ℝ}
    (hK_meas : ∀ N i, AEMeasurable (K N i) (P N))
    (hindep : ∀ᶠ N in atTop, iIndepFun (K N) (P N))
    (hK : ∀ᶠ N in atTop, ∀ i,
      HasLaw (K N i)
        (singleTrialAtpMeasure
          (criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)) N)
        (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun N ω ↦
        let τ : ℝ := criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
        ((∑ i, K N i ω : ℝ) - τ * M N) / √(τ * (1 + τ) * M N))
      atTop Z P P' := by
  have hE_meas : ∀ N, AEMeasurable (fun ω ↦ ∑ i, K N i ω) (P N) := fun N ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hK_meas N i
  have hE : ∀ᶠ N in atTop, HasLaw (fun ω ↦ ∑ i, K N i ω)
      (multiTrialAtpMeasure (criticalTime (M N) N *
        (1 + x * (1 + criticalTime (M N) N) / N)) N (M N)) (P N) := by
    filter_upwards [hindep, hK] with N hindepN hKN
    rw [show (fun ω ↦ ∑ i, K N i ω) = ∑ i, K N i from by ext ω; simp]
    exact hasLaw_sum_of_iIndepFun_singleTrialAtpMeasure hindepN hKN
  simpa only [Nat.cast_sum] using
    tendstoInDistribution_multiTrialAtp_gaussian hM x hE_meas hE hZ

/-- Unconditional joint-hypothesis non-vacuity witness for
`tendsto_multiTrialAtpProbMeasure_gaussian` and `tendstoInDistribution_sum_iIndepFun_atp_gaussian`:
taking `M N = 3 ^ N` and `x = 1`, we have `M N → ∞`, `criticalTime (M N) N = 1 / 2`,
`τ N = (1 / 2) * (1 + 3 / (2 * N)) > 0`, and `(M N : ℝ) * (τ_c * 1) ^ N = (3 / 2 : ℝ) ^ N → ∞`. -/
theorem exists_multiTrialAtp_gaussian_witness :
    ∃ (M : ℕ → ℕ) (b x : ℝ),
      0 < b ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      (∀ N : ℕ, 1 ≤ N → criticalTime (M N) N = (Real.exp b - 1)⁻¹) ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ) * (criticalTime (M N) N * x) ^ N) atTop atTop ∧
      (∀ N : ℕ, 1 ≤ N →
        0 < criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)) ∧
      (∃ (Ω : ℕ → Type) (_m : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
         (_ : ∀ N, IsProbabilityMeasure (P N))
         (K : (N : ℕ) → Fin (M N) → Ω N → ℕ)
         (Ω' : Type) (_m' : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
         (Z : Ω' → ℝ),
        (∀ N i, AEMeasurable (K N i) (P N)) ∧
        (∀ᶠ N in atTop, iIndepFun (K N) (P N)) ∧
        (∀ᶠ N in atTop, ∀ i,
          HasLaw (K N i)
            (singleTrialAtpMeasure
              (criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)) N)
            (P N)) ∧
        HasLaw Z (gaussianReal 0 1) P') := by
  let M : ℕ → ℕ := fun N ↦ 3 ^ N
  let b : ℝ := Real.log 3
  let x : ℝ := 1
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop := by
    simpa [M] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  have hτc : ∀ N : ℕ, 1 ≤ N → criticalTime (M N) N = (Real.exp b - 1)⁻¹ := by
    intro N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    rw [criticalTime_def, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hpow : (((3 ^ N : ℕ) : ℝ)) ^ ((N : ℝ)⁻¹) = (3 : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        mul_inv_cancel₀ hNne, Real.rpow_one]
    dsimp only [M]
    rw [hpow]
  have hτc_half : ∀ N : ℕ, 1 ≤ N → criticalTime (M N) N = (1 / 2 : ℝ) := by
    intro N hN
    rw [hτc N hN, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hpow_top :
      Tendsto (fun N : ℕ ↦ (M N : ℝ) * (criticalTime (M N) N * x) ^ N) atTop atTop := by
    have h32 : Tendsto (fun N : ℕ ↦ (3 / 2 : ℝ) ^ N) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
    refine h32.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hτc_half N hN]
    simp only [M, x, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  have hτ_pos : ∀ N : ℕ, 1 ≤ N →
      0 < criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N) := by
    intro N hN
    rw [hτc_half N hN]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + x * (1 + criticalTime (M N) N) / N)
  let Ω : ℕ → Type := fun N ↦ Fin (M N) → ℕ
  let m : ∀ N, MeasurableSpace (Ω N) := fun _ ↦ inferInstance
  let P : (N : ℕ) → Measure (Ω N) := fun N ↦
    if h : 1 ≤ N then
      have := isProbabilityMeasure_singleTrialAtpMeasure (hτ_pos N h).le N
      Measure.pi (fun _ : Fin (M N) ↦ singleTrialAtpMeasure (τ N) N)
    else
      Measure.pi (fun _ : Fin (M N) ↦ singleTrialAtpMeasure 0 N)
  have hP : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ by
    dsimp only [P]
    split_ifs with h
    · have := isProbabilityMeasure_singleTrialAtpMeasure (hτ_pos N h).le N
      infer_instance
    · have := isProbabilityMeasure_singleTrialAtpMeasure le_rfl N
      infer_instance
  let K : (N : ℕ) → Fin (M N) → Ω N → ℕ := fun _ i ω ↦ ω i
  have hK_meas : ∀ N i, AEMeasurable (K N i) (P N) := fun N i ↦
    (measurable_pi_apply i).aemeasurable
  have hindep : ∀ᶠ N in atTop, iIndepFun (K N) (P N) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [P, K]
    simp only [hN, ↓reduceDIte]
    have := isProbabilityMeasure_singleTrialAtpMeasure (hτ_pos N hN).le N
    exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hK_law : ∀ᶠ N in atTop, ∀ i, HasLaw (K N i) (singleTrialAtpMeasure (τ N) N) (P N) := by
    filter_upwards [eventually_ge_atTop 1] with N hN i
    dsimp only [P, K]
    simp only [hN, ↓reduceDIte]
    have := isProbabilityMeasure_singleTrialAtpMeasure (hτ_pos N hN).le N
    refine ⟨measurable_pi_apply i |>.aemeasurable, ?_⟩
    exact (measurePreserving_eval (fun _ : Fin (M N) ↦ singleTrialAtpMeasure (τ N) N) i).map_eq
  let P' : Measure ℝ := gaussianReal 0 1
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) P' := ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨M, b, x, hb, hM, hτc, hpow_top, hτ_pos,
    ⟨Ω, m, P, hP, K, ℝ, inferInstance, P', hP', id, hK_meas, hindep, hK_law, hZ⟩⟩

end Papers.arxiv_2405_10580
