module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import PaperLib.NumberTheory.LSeries.DirichletGRH
public import Papers.arxiv_2403_00115.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Quantitative Quadratic Non-Residues under GRH (§4.2)

Unconditional formalization under standard Lean axioms of the analytic number theory bound
underlying the randomized `coRP` algorithm for `SqSLP` (Gaillard–Jindal ISSAC 2023, cited in
Section 4.2 of *PosSLP and Sum of Squares*, `arXiv:2403.00115`):

- Uses `PaperLib.NumberTheory.LSeries.DirichletGeneralizedRiemannHypothesis` for complex
  Dirichlet `L`-functions (`DirichletCharacter.LFunction`).
- `norm_weightedPsi_le_of_grh`: explicit GRH bound
  `‖∑_{1 ≤ n < N} (1 - n / N) χ(n) Λ(n)‖ ≤ 50000 * N^(3/4) * (1 + log q)`
  for every nonprincipal Dirichlet character `χ` mod `q`, proved via `TauCeti`'s truncated Perron
  formula, Cauchy's rectangle theorem, and Borel–Carathéodory on `logDeriv (LFunction χ)`.
- `exists_many_odd_nonresidue_of_grh`: for every non-square integer `M` with `|M| ≤ 2^(2^s)`,
  an inverse-polynomial fraction (`≥ 1 / (100 * (s + 25))`) of integers `r < 2^(4 s + 100)` satisfy
  `jacobiSym M (2 * r + 1) = -1`.
-/

public section

namespace Papers.arxiv_2403_00115

open ArithmeticFunction Complex Filter Finset MeasureTheory PaperLib.NumberTheory.LSeries Real
open scoped LSeries.notation Topology

/-! ### Section 1: Generalized Riemann Hypothesis for Dirichlet `L`-Functions -/

private theorem LFunction_ne_zero_of_half_lt_re_of_grh
    (hGRH : DirichletGeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (_hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 :=
  hGRH.ne_zero χ hs

/-! ### Section 2: Lower Bound at `Re(s) = 3` and Borel–Carathéodory Bound -/

private theorem hasSum_telescope_half :
    HasSum (fun n : ℕ => if n < 2 then (0 : ℝ) else (1 / 2 : ℝ) * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹))
      (1 / 2 : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ k : ℕ, 2 ≤ k →
        ∑ n ∈ Finset.range k,
          (if n < 2 then (0 : ℝ) else (1 / 2 : ℝ) * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹)) =
        (1 / 2 : ℝ) * (1 - ((k - 1 : ℕ) : ℝ)⁻¹) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rw [Finset.sum_range_succ]
        by_cases hk2 : k = 1
        · subst hk2; norm_num
        · have hk_ge : 2 ≤ k := by omega
          rw [ih hk_ge, ite_eq_right (by omega : ¬ k < 2)]
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub]
          ring
    have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (1 - ((k - 1 : ℕ) : ℝ)⁻¹)) atTop
        (𝓝 ((1 / 2 : ℝ) * (1 - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      have h1 : Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
      exact tendsto_inv_atTop_zero.comp h1
    rw [sub_zero, mul_one] at htend
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact (hsum k hk).symm
  · intro n
    split_ifs with hn
    · exact le_rfl
    · refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
      exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))

private theorem half_le_norm_LFunction_three {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) : (1 / 2 : ℝ) ≤ ‖χ.LFunction ((3 : ℂ) + (t : ℂ) * I)‖ := by
  set z₀ : ℂ := (3 : ℂ) + (t : ℂ) * I
  have hz₀_re : z₀.re = 3 := by simp [z₀]
  have h1lt : 1 < z₀.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ h1lt]
  have hsum_L : LSeriesSummable (↗χ) z₀ := χ.LSeriesSummable_of_one_lt_re h1lt
  let g : ℕ → ℂ := fun n => if n < 2 then 0 else LSeries.term (↗χ) z₀ n
  have hterm0 : LSeries.term (↗χ) z₀ 0 = 0 := by simp [LSeries.term]
  have hL_eq : LSeries (↗χ) z₀ = 1 + ∑' n : ℕ, g n := by
    have hsn : Summable fun n => ‖LSeries.term (↗χ) z₀ n‖ := hsum_L.norm
    have htail : Summable g := by
      refine hsn.of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop 2] with n hn
      dsimp only [g]
      rw [ite_eq_right (by omega)]
    have hfg : ∀ n : ℕ, LSeries.term (↗χ) z₀ n = (if n = 1 then (1 : ℂ) else 0) + g n := by
      intro n
      by_cases h0 : n = 0
      · subst h0; simp [g, hterm0]
      · by_cases h1 : n = 1
        · subst h1; simp [g]
        · have hgn : g n = LSeries.term (↗χ) z₀ n := by
            dsimp only [g]; exact ite_eq_right (by omega)
          rw [hgn, ite_eq_right h1, zero_add]
    have hsum1 : HasSum (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) (1 : ℂ) := hasSum_ite_eq 1 1
    have htot := hsum1.add htail.hasSum
    rw [LSeries, ← htot.tsum_eq]
    exact tsum_congr hfg
  have hbd : ∀ n, ‖g n‖ ≤
      if n < 2 then (0 : ℝ) else (1 / 2 : ℝ) * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    intro n
    dsimp only [g]
    split_ifs with hn
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right (by omega), hz₀_re]
      have hχ1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = (((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ := by
        have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          have : (n - 1 : ℕ) + 1 = n := by omega
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
          linarith
        field_simp [hn_pos.ne', hn1_pos.ne']
        linarith
      rw [hdiff, show ((n : ℝ) ^ (3 : ℝ)) = (n : ℝ) ^ (3 : ℕ) by norm_cast]
      have hcube : 2 * (((n - 1 : ℕ) : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (3 : ℕ) := by
        have hnat : 2 * ((n - 1) * n) ≤ n ^ 3 := by
          have hge : 2 ≤ n := by omega
          have hle : n - 1 ≤ n := Nat.sub_le n 1
          calc 2 * ((n - 1) * n) ≤ n * (n * n) :=
                Nat.mul_le_mul hge (Nat.mul_le_mul_right n hle)
            _ = n ^ 3 := by ring
        exact_mod_cast hnat
      calc ‖χ n‖ / (n : ℝ) ^ (3 : ℕ)
          ≤ 1 / (n : ℝ) ^ (3 : ℕ) := by gcongr
        _ ≤ 1 / (2 * (((n - 1 : ℕ) : ℝ) * (n : ℝ))) := by gcongr
        _ = 1 / 2 * (((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ := by ring
  have htail_le : ‖∑' n : ℕ, g n‖ ≤ 1 / 2 := by
    have hsumm : Summable fun n => ‖g n‖ :=
      hasSum_telescope_half.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
    exact (norm_tsum_le_tsum_norm hsumm).trans
      ((hsumm.tsum_le_tsum hbd hasSum_telescope_half.summable).trans_eq
        hasSum_telescope_half.tsum_eq)
  rw [hL_eq]
  have h1 : ‖(1 : ℂ)‖ - ‖∑' n : ℕ, g n‖ ≤ ‖1 + ∑' n : ℕ, g n‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, g n))
    simpa [sub_neg_eq_add] using this
  rw [norm_one] at h1
  linarith

/-- Uniform GRH bound on `‖logDeriv (χ.LFunction) (σ + t * I)‖` for `σ ∈ [3/4, 2]` and `t ∈ ℝ`. -/
private theorem norm_logDeriv_LFunction_le_of_grh (hGRH : DirichletGeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ t : ℝ}
    (hσ_lo : 3 / 4 ≤ σ) (hσ_hi : σ ≤ 2) :
    ‖logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      1200 * Real.log (4 * (q : ℝ) * (|t| + 6)) := by
  set z₀ : ℂ := (3 : ℂ) + (t : ℂ) * I
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I
  set r : ℝ := 19 / 8
  set M : ℝ := 4 * (q : ℝ) * (|t| + 6)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
  have hM_ge : 24 ≤ M := by
    dsimp only [M]
    have : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have hB : DifferentiableOn ℂ χ.LFunction (Metric.ball z₀ r) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hre_ball : ∀ w ∈ Metric.ball z₀ r, (5 / 8 : ℝ) < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre_diff : |w.re - 3| ≤ ‖w - z₀‖ := by
      have h1 : (w - z₀).re = w.re - 3 := by simp [z₀]
      rw [← h1]; exact Complex.abs_re_le_norm (w - z₀)
    have h2 := (abs_lt.mp (lt_of_le_of_lt hre_diff hw)).1
    dsimp only [r] at h2
    linarith
  have hB0 : ∀ w ∈ Metric.ball z₀ r, χ.LFunction w ≠ 0 := fun w hw =>
    LFunction_ne_zero_of_half_lt_re_of_grh hGRH hχ (by linarith [hre_ball w hw])
  have hM_bd : ∀ w ∈ Metric.ball z₀ r, ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction z₀‖ := by
    intro w hw
    have hw_re : (5 / 8 : ℝ) < w.re := hre_ball w hw
    have hw_norm : ‖w‖ ≤ |t| + 6 := by
      have hdist : ‖w - z₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      have hz₀_norm : ‖z₀‖ ≤ 3 + |t| := by
        calc ‖(3 : ℂ) + (t : ℂ) * I‖
            ≤ ‖(3 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = 3 + |t| := by simp
      calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r + (3 + |t|) := by linarith
        _ ≤ |t| + 6 := by dsimp only [r]; linarith
    have hL_up := DirichletCharacter.norm_LFunction_le_level_mul_norm_div_re χ hχ
      (by linarith : 0 < w.re)
    have hL_z₀ := half_le_norm_LFunction_three χ t
    have hdiv : (q : ℝ) * ‖w‖ / w.re ≤ 2 * (q : ℝ) * (|t| + 6) := by
      rw [div_le_iff₀ (by linarith : 0 < w.re)]
      have h1 : (q : ℝ) * ‖w‖ ≤ (q : ℝ) * (|t| + 6) := by
        exact mul_le_mul_of_nonneg_left hw_norm (by positivity)
      have h2 : (5 / 8 : ℝ) * (2 * (q : ℝ) * (|t| + 6)) ≤ w.re * (2 * (q : ℝ) * (|t| + 6)) :=
        mul_le_mul_of_nonneg_right hw_re.le (by positivity)
      nlinarith
    have h3 : 2 * (q : ℝ) * (|t| + 6) ≤ M * ‖χ.LFunction z₀‖ := by
      dsimp only [M]
      have : 0 ≤ (q : ℝ) * (|t| + 6) := by positivity
      nlinarith
    exact hL_up.trans (hdiv.trans h3)
  have hz_dist : ‖z - z₀‖ = 3 - σ := by
    have hsub : z - z₀ = (((σ - 3 : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [z, z₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hz_lt : ‖z - z₀‖ < r := by rw [hz_dist]; dsimp only [r]; linarith
  have hbc := Complex.norm_logDeriv_le_of_forall_mem_ball_norm_le_mul hB hB0 hM_bd hz_lt
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hcoef : 4 * (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 ≤ 1200 := by
    rw [hz_dist]
    have hden : (1 / 8 : ℝ) ≤ r - (3 - σ) := by dsimp only [r]; linarith
    have hden_pos : 0 < (r - (3 - σ)) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hden_sq : (1 / 64 : ℝ) ≤ (r - (3 - σ)) ^ 2 := by nlinarith
    have hnum : 4 * (r + (3 - σ)) ≤ 37 / 2 := by dsimp only [r]; linarith
    calc 4 * (r + (3 - σ)) ≤ 37 / 2 := hnum
      _ ≤ 1200 * (1 / 64 : ℝ) := by norm_num
      _ ≤ 1200 * (r - (3 - σ)) ^ 2 := mul_le_mul_of_nonneg_left hden_sq (by norm_num)
  exact hbc.trans (mul_le_mul_of_nonneg_right hcoef hlog_nn)

/-! ### Section 3: Explicit Perron Bound for Weighted `ψ(N, χ)` under GRH -/

private theorem intervalIntegral_one_add_sq_inv_le (T : ℝ) :
    ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
  rw [integral_inv_one_add_sq, Real.arctan_neg, sub_neg_eq_add]
  have hlt := Real.arctan_lt_pi_div_two T
  linarith

private theorem intervalIntegral_sqrt_div_one_add_sq_le (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, Real.sqrt (|t| + 6) / (1 + t ^ 2) ≤ 20 := by
  -- Bound `√(|t| + 6) ≤ √|t| + 3`, splitting `[-T, T]` into `[-T, -1]`, `[-1, 1]`, `[1, T]`.
  have hpt : ∀ t : ℝ, Real.sqrt (|t| + 6) / (1 + t ^ 2) ≤
      3 * (1 + t ^ 2)⁻¹ + Real.sqrt |t| / (1 + t ^ 2) := by
    intro t
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hsq : Real.sqrt (|t| + 6) ≤ 3 + Real.sqrt |t| := by
      have h1 : |t| + 6 ≤ (3 + Real.sqrt |t|) ^ 2 := by
        have h2 : (Real.sqrt |t|) ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
        have h3 : 0 ≤ Real.sqrt |t| := Real.sqrt_nonneg _
        nlinarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    calc Real.sqrt (|t| + 6) / (1 + t ^ 2)
        ≤ (3 + Real.sqrt |t|) / (1 + t ^ 2) := div_le_div_of_nonneg_right hsq hden.le
      _ = 3 * (1 + t ^ 2)⁻¹ + Real.sqrt |t| / (1 + t ^ 2) := by rw [add_div, div_eq_mul_inv]
  have hcont1 : Continuous fun t : ℝ => Real.sqrt (|t| + 6) / (1 + t ^ 2) :=
    (Real.continuous_sqrt.comp (continuous_abs.add continuous_const)).div
      (continuous_const.add (continuous_pow 2)) (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
  have hcont2 : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
    (continuous_const.add (continuous_pow 2)).inv₀
      (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
  have hcont3 : Continuous fun t : ℝ => Real.sqrt |t| / (1 + t ^ 2) :=
    (Real.continuous_sqrt.comp continuous_abs).div
      (continuous_const.add (continuous_pow 2)) (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
  have hle1 : ∫ t in (-T)..T, Real.sqrt (|t| + 6) / (1 + t ^ 2) ≤
      3 * (∫ t in (-T)..T, (1 + t ^ 2)⁻¹) + ∫ t in (-T)..T, Real.sqrt |t| / (1 + t ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hcont1.intervalIntegrable (μ := MeasureTheory.volume) (-T) T)
      (((hcont2.const_mul 3).add hcont3).intervalIntegrable (μ := MeasureTheory.volume) (-T) T)
      (fun t _ => hpt t)
    dsimp only [Pi.add_apply] at h1
    rw [intervalIntegral.integral_add
        ((hcont2.const_mul 3).intervalIntegrable (μ := MeasureTheory.volume) (-T) T)
        (hcont3.intervalIntegrable (μ := MeasureTheory.volume) (-T) T),
      intervalIntegral.integral_const_mul] at h1
    exact h1
  have hmid : ∫ t in (-1 : ℝ)..1, Real.sqrt |t| / (1 + t ^ 2) ≤ 2 := by
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hcont3.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
      fun t ht => show Real.sqrt |t| / (1 + t ^ 2) ≤ (1 : ℝ) by
        rw [div_le_one (by positivity)]
        have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
        have hsq : Real.sqrt |t| ≤ 1 := (Real.sqrt_le_sqrt habs).trans (by norm_num)
        nlinarith [sq_nonneg t]
    have hle' : ∫ t in (-1 : ℝ)..1, Real.sqrt |t| / (1 + t ^ 2) ≤ 1 + 1 := by simpa using hle
    linarith only [hle']
  have hright : ∫ t in (1 : ℝ)..T, Real.sqrt |t| / (1 + t ^ 2) ≤ 2 := by
    have hcont_rpow : ContinuousOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.uIcc 1 T) := by
      refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
      rw [Set.uIcc_of_le hT] at ht; linarith [ht.1]
    have hle := intervalIntegral.integral_mono_on hT
      (hcont3.intervalIntegrable (μ := MeasureTheory.volume) 1 T)
      (hcont_rpow.intervalIntegrable (μ := MeasureTheory.volume))
      fun t ht => show Real.sqrt |t| / (1 + t ^ 2) ≤ t ^ (-3 / 2 : ℝ) by
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
        rw [abs_of_pos ht_pos, Real.sqrt_eq_rpow]
        calc t ^ (1 / 2 : ℝ) / (1 + t ^ 2)
            ≤ t ^ (1 / 2 : ℝ) / t ^ 2 := by gcongr; linarith
          _ = t ^ (1 / 2 : ℝ) / t ^ (2 : ℝ) := by norm_cast
          _ = t ^ ((1 / 2 : ℝ) - 2) := (Real.rpow_sub ht_pos _ _).symm
          _ = t ^ (-3 / 2 : ℝ) := by norm_num
    have hint : ∫ t in (1 : ℝ)..T, t ^ (-3 / 2 : ℝ) = 2 - 2 * T ^ (-1 / 2 : ℝ) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hT]; simp⟩)]
      have h1 : (-3 / 2 : ℝ) + 1 = -1 / 2 := by norm_num
      rw [h1, Real.one_rpow]
      ring
    rw [hint] at hle
    have hpos : 0 ≤ T ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hleft : ∫ t in (-T)..(-1 : ℝ), Real.sqrt |t| / (1 + t ^ 2) ≤ 2 := by
    have hsym : ∫ t in (-T)..(-1 : ℝ), Real.sqrt |t| / (1 + t ^ 2) =
        ∫ t in (1 : ℝ)..T, Real.sqrt |t| / (1 + t ^ 2) := by
      have h1 := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := T)
        (f := fun t : ℝ => Real.sqrt |t| / (1 + t ^ 2))
      simpa [abs_neg, neg_sq] using h1.symm
    rw [hsym]
    exact hright
  have hsplit1 : ∫ t in (-T)..T, Real.sqrt |t| / (1 + t ^ 2) =
      (∫ t in (-T)..(-1 : ℝ), Real.sqrt |t| / (1 + t ^ 2)) +
      (∫ t in (-1 : ℝ)..1, Real.sqrt |t| / (1 + t ^ 2)) +
      (∫ t in (1 : ℝ)..T, Real.sqrt |t| / (1 + t ^ 2)) := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont3.intervalIntegrable (-T) (-1)) (hcont3.intervalIntegrable (-1) 1),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont3.intervalIntegrable (-T) 1) (hcont3.intervalIntegrable 1 T)]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h1 := intervalIntegral_one_add_sq_inv_le T
  linarith

/-- **Explicit weighted Perron bound under GRH**: for any nonprincipal Dirichlet character `χ` of
level `q ≥ 1` and any integer `N ≥ 1`,
`‖∑_{1 ≤ n < N} (1 - n / N) χ(n) Λ(n)‖ ≤ 50000 * N^(3/4) * (1 + log q)`. -/
theorem norm_weightedPsi_le_of_grh (hGRH : DirichletGeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Ico 1 N, ((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * χ n * (Λ n : ℂ)‖ ≤
      50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℂ := fun n => χ n * (Λ n : ℂ)
  let g : ℕ → ℂ := fun n => (n : ℂ) * f n
  have hf_eq : f = ↗χ * ↗Λ := by ext n; simp [f]
  have hf_sum : LSeriesSummable f (2 : ℂ) := by
    rw [hf_eq]; exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  have hterm_g : ∀ (t : ℝ) (n : ℕ),
      LSeries.term g ((3 : ℂ) + (t : ℂ) * I) n = LSeries.term f ((2 : ℂ) + (t : ℂ) * I) n := by
    intro t n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, g]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hpow : (n : ℂ) ^ ((3 : ℂ) + (t : ℂ) * I) =
          (n : ℂ) * (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) := by
        rw [show (3 : ℂ) + (t : ℂ) * I = 1 + ((2 : ℂ) + (t : ℂ) * I) by ring,
          Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
      rw [hpow, mul_div_mul_left _ _ hn_ne]
  have hg_sum : LSeriesSummable g (3 : ℂ) := by
    have h0 : LSeries.term g (3 : ℂ) = LSeries.term f (2 : ℂ) := funext fun n => by
      simpa using hterm_g 0 n
    rw [LSeriesSummable, h0]
    exact hf_sum
  have hL_g : ∀ t : ℝ, LSeries g ((3 : ℂ) + (t : ℂ) * I) = LSeries f ((2 : ℂ) + (t : ℂ) * I) := by
    intro t; exact tsum_congr (hterm_g t)
  -- Perron limit from `TauCeti.tendsto_truncatedPerron_LSeries_natCast` at `c = 2` and `c = 3`.
  let F : ℂ → ℂ := fun s => -logDeriv χ.LFunction s * ((N : ℂ) ^ s / (s * (s + 1)))
  have hT1 := TauCeti.tendsto_truncatedPerron_LSeries_natCast (N := N) (by omega)
    (c := 2) (by norm_num) hf_sum
  have hT2 := (TauCeti.tendsto_truncatedPerron_LSeries_natCast (N := N) (by omega)
    (c := 3) (by norm_num) hg_sum).const_mul ((N : ℂ)⁻¹)
  have hTdiff := hT1.sub hT2
  have hlim_eq : ((∑ n ∈ Finset.Ico 1 N, f n) + f N / 2) -
      (N : ℂ)⁻¹ * ((∑ n ∈ Finset.Ico 1 N, g n) + g N / 2) =
      ∑ n ∈ Finset.Ico 1 N, ((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * χ n * (Λ n : ℂ) := by
    rw [mul_add, Finset.mul_sum]
    have hlast : (N : ℂ)⁻¹ * (g N / 2) = f N / 2 := by
      dsimp only [g]; field_simp [hN_ne]
    rw [hlast, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f, g, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast]
    field_simp [hN_ne]
  rw [hlim_eq] at hTdiff
  -- Identify the difference of the two truncated Perron integrals with `∫_{-T}^T F(2 + it) dt`.
  have hF_diff : ∀ T : ℝ,
      (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, LSeries f ((2 : ℂ) + t * I) *
          TauCeti.perronIntegrand N 2 t) -
      (N : ℂ)⁻¹ * (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, LSeries g ((3 : ℂ) + t * I) *
          TauCeti.perronIntegrand N 3 t) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I) := by
    intro T
    have hF_diff_pt : ∀ t : ℝ,
        LSeries f ((2 : ℂ) + t * I) * TauCeti.perronIntegrand N 2 t -
        (N : ℂ)⁻¹ * (LSeries g ((3 : ℂ) + t * I) * TauCeti.perronIntegrand N 3 t) =
        F ((2 : ℂ) + (t : ℂ) * I) := by
      intro t
      have hre : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
      have hL_eq : LSeries f ((2 : ℂ) + (t : ℂ) * I) =
          -logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I) := by
        rw [hf_eq, DirichletCharacter.logDeriv_LFunction_eq_neg_LSeries χ hre, neg_neg]
      rw [hL_g t, hL_eq]
      dsimp only [F]
      rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def]
      set s : ℂ := (2 : ℂ) + (t : ℂ) * I
      have hs0 : s ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [s] at this
      have hs1 : s + 1 ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [s] at this; norm_num at this
      have hs3 : ((3 : ℂ) + (t : ℂ) * I) = s + 1 := by simp [s]; ring
      have hpow : (N : ℂ) ^ (s + 1) = (N : ℂ) ^ s * (N : ℂ) := by
        rw [Complex.cpow_add _ _ hN_ne, Complex.cpow_one]
      have hNcast : ((N : ℝ) : ℂ) = (N : ℂ) := by simp
      rw [hNcast, show ((2 : ℝ) : ℂ) = 2 by norm_num, show ((3 : ℝ) : ℂ) = 3 by norm_num,
        show (2 : ℂ) + (t : ℂ) * I = s from rfl, hs3, hpow]
      field_simp [hs0, hs1, hN_ne]
      ring
    have hcont_f : Continuous fun t : ℝ => LSeries f ((2 : ℂ) + t * I) *
        TauCeti.perronIntegrand N 2 t := by
      have hL_cont : Continuous fun t : ℝ => LSeries f ((2 : ℂ) + t * I) := by
        have heq : (fun t : ℝ => LSeries f ((2 : ℂ) + t * I)) =
            fun t : ℝ => -logDeriv χ.LFunction ((2 : ℂ) + t * I) := by
          ext t
          rw [hf_eq, DirichletCharacter.logDeriv_LFunction_eq_neg_LSeries χ (by simp), neg_neg]
        rw [heq]
        refine Continuous.neg ?_
        have hdiff_L : Differentiable ℂ χ.LFunction :=
          DirichletCharacter.differentiable_LFunction hχ
        have hL_ne : ∀ t : ℝ, χ.LFunction ((2 : ℂ) + t * I) ≠ 0 := fun t =>
          LFunction_ne_zero_of_half_lt_re_of_grh hGRH hχ (by simp; norm_num)
        have hcd : Continuous (deriv χ.LFunction) :=
          (hdiff_L.contDiff (n := 2)).continuous_deriv (by norm_num)
        have hline : Continuous fun t : ℝ => (2 : ℂ) + (t : ℂ) * I :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (hcd.comp hline).div (hdiff_L.continuous.comp hline) hL_ne
      have hp_cont : Continuous fun t : ℝ => TauCeti.perronIntegrand N 2 t := by
        have heq : (fun t : ℝ => TauCeti.perronIntegrand N 2 t) =
            fun t : ℝ => (N : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) := by
          ext t; simp [TauCeti.perronIntegrand_def]
        rw [heq]
        have hline : Continuous fun t : ℝ => (2 : ℂ) + (t : ℂ) * I :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        refine (Continuous.cpow continuous_const hline (fun _ => Or.inl (by simp [hN_pos]))).div
          hline ?_
        intro t h0; have := congrArg Complex.re h0; simp at this
      exact hL_cont.mul hp_cont
    have hcont_g : Continuous fun t : ℝ => (N : ℂ)⁻¹ *
        (LSeries g ((3 : ℂ) + t * I) * TauCeti.perronIntegrand N 3 t) := by
      have heq : (fun t : ℝ => (N : ℂ)⁻¹ *
          (LSeries g ((3 : ℂ) + t * I) * TauCeti.perronIntegrand N 3 t)) =
          fun t : ℝ => LSeries f ((2 : ℂ) + t * I) *
            ((N : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((3 : ℂ) + (t : ℂ) * I)) := by
        ext t
        rw [hL_g t, TauCeti.perronIntegrand_def]
        have hpow : (N : ℂ) ^ ((3 : ℂ) + (t : ℂ) * I) =
            (N : ℂ) * (N : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) := by
          rw [show (3 : ℂ) + (t : ℂ) * I = 1 + ((2 : ℂ) + (t : ℂ) * I) by ring,
            Complex.cpow_add _ _ hN_ne, Complex.cpow_one]
        simp only [Complex.ofReal_natCast, Complex.ofReal_ofNat]
        rw [hpow]; field_simp [hN_ne]
      rw [heq]
      have hL_cont : Continuous fun t : ℝ => LSeries f ((2 : ℂ) + t * I) := by
        have heq2 : (fun t : ℝ => LSeries f ((2 : ℂ) + t * I)) =
            fun t : ℝ => -logDeriv χ.LFunction ((2 : ℂ) + t * I) := by
          ext t
          rw [hf_eq, DirichletCharacter.logDeriv_LFunction_eq_neg_LSeries χ (by simp), neg_neg]
        rw [heq2]
        refine Continuous.neg ?_
        have hdiff_L : Differentiable ℂ χ.LFunction :=
          DirichletCharacter.differentiable_LFunction hχ
        have hL_ne : ∀ t : ℝ, χ.LFunction ((2 : ℂ) + t * I) ≠ 0 := fun t =>
          LFunction_ne_zero_of_half_lt_re_of_grh hGRH hχ (by simp; norm_num)
        have hcd : Continuous (deriv χ.LFunction) :=
          (hdiff_L.contDiff (n := 2)).continuous_deriv (by norm_num)
        have hline : Continuous fun t : ℝ => (2 : ℂ) + (t : ℂ) * I :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (hcd.comp hline).div (hdiff_L.continuous.comp hline) hL_ne
      have hline2 : Continuous fun t : ℝ => (2 : ℂ) + (t : ℂ) * I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hline3 : Continuous fun t : ℝ => (3 : ℂ) + (t : ℂ) * I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine hL_cont.mul
        ((Continuous.cpow continuous_const hline2 (fun _ => Or.inl (by simp [hN_pos]))).div
          hline3 fun t h0 => ?_)
      have := congrArg Complex.re h0; simp at this
    rw [mul_left_comm (N : ℂ)⁻¹, ← mul_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hcont_f.intervalIntegrable _ _)
        (hcont_g.intervalIntegrable _ _)]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => hF_diff_pt t
  -- Shift the contour from `Re = 2` to `Re = 3/4` for each `T ≥ 1`.
  have hF_diffOn : ∀ T : ℝ, 1 ≤ T →
      DifferentiableOn ℂ F (Set.uIcc (3 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T) T) := by
    intro T _ s hs
    have hs_re : 3 / 4 ≤ s.re := by
      have h := hs.1; rw [Set.uIcc_of_le (by norm_num)] at h; exact h.1
    have hL_diff : DifferentiableAt ℂ χ.LFunction s :=
      (DirichletCharacter.differentiable_LFunction hχ) s
    have hL_ne : χ.LFunction s ≠ 0 :=
      LFunction_ne_zero_of_half_lt_re_of_grh hGRH hχ (by linarith)
    have hlogD : DifferentiableAt ℂ (logDeriv χ.LFunction) s := by
      have hcd : Differentiable ℂ (deriv χ.LFunction) :=
        (DirichletCharacter.differentiable_LFunction hχ).deriv
      exact (hcd s).div hL_diff hL_ne
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ w) s :=
      (differentiableAt_const (N : ℂ)).cpow differentiableAt_id (Or.inl (by simp [hN_pos]))
    have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; norm_num at hs_re
    have hs1 : s + 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hden : DifferentiableAt ℂ (fun w : ℂ => w * (w + 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
    exact (hlogD.neg.mul (hpow.div hden (mul_ne_zero hs0 hs1))).differentiableWithinAt
  have hbound_T : ∀ T : ℝ, 1 ≤ T →
      ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) +
        (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2 := by
    intro T hT
    set z1 : ℂ := (3 / 4 : ℂ) + (-T : ℂ) * I
    set z2 : ℂ := (2 : ℂ) + (T : ℂ) * I
    have hz1_re : z1.re = 3 / 4 := by simp [z1]
    have hz1_im : z1.im = -T := by simp [z1]
    have hz2_re : z2.re = 2 := by simp [z2]
    have hz2_im : z2.im = T := by simp [z2]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z1 z2
      (by simpa [hz1_re, hz1_im, hz2_re, hz2_im] using hF_diffOn T hT)
    simp only [hz1_re, hz1_im, hz2_re, hz2_im, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat] at hrect
    have hright_eq : ∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I) =
        (∫ t in (-T)..T, F ((3 / 4 : ℂ) + (t : ℂ) * I)) +
        I⁻¹ * ((∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (-T : ℂ) * I))) := by
      have hI : I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
      linear_combination hrect
    -- Pointwise bound on the left vertical edge `σ = 3 / 4`.
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    have hleft_norm : ‖∫ t in (-T)..T, F ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
        1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
          (Real.log (4 * (q : ℝ)) * Real.pi + 2 * 20) := by
      have hpt : ∀ t ∈ Set.uIoc (-T) T,
          ‖F ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
            1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
              (Real.log (4 * (q : ℝ)) * (1 + t ^ 2)⁻¹ +
                2 * (Real.sqrt (|t| + 6) / (1 + t ^ 2))) := by
        intro t _
        dsimp only [F]
        rw [norm_mul, norm_neg, norm_div, norm_mul]
        have hld := norm_logDeriv_LFunction_le_of_grh hGRH hχ (σ := 3 / 4) (t := t)
          le_rfl (by norm_num)
        simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hld
        have hpow : ‖(N : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I)‖ = (N : ℝ) ^ (3 / 4 : ℝ) := by
          rw [show (N : ℂ) = ((N : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
          simp
        have hden : (1 / 2 : ℝ) * (1 + t ^ 2) ≤
            ‖(3 / 4 : ℂ) + (t : ℂ) * I‖ * ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖ := by
          have h1 : ‖(3 / 4 : ℂ) + (t : ℂ) * I‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          have h2 : ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 = (7 / 4 : ℝ) ^ 2 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          have hsq : ((1 / 2 : ℝ) * (1 + t ^ 2)) ^ 2 ≤
              (‖(3 / 4 : ℂ) + (t : ℂ) * I‖ * ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖) ^ 2 := by
            calc ((1 / 2 : ℝ) * (1 + t ^ 2)) ^ 2
                ≤ ((3 / 4 : ℝ) ^ 2 + t ^ 2) * ((7 / 4 : ℝ) ^ 2 + t ^ 2) := by
                  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
              _ = ‖(3 / 4 : ℂ) + (t : ℂ) * I‖ ^ 2 * ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 := by
                  rw [h1, h2]
              _ = (‖(3 / 4 : ℂ) + (t : ℂ) * I‖ * ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖) ^ 2 := by
                  rw [mul_pow]
          exact le_of_sq_le_sq hsq (by positivity)
        have hlog_split : Real.log (4 * (q : ℝ) * (|t| + 6)) ≤
            Real.log (4 * (q : ℝ)) + 2 * Real.sqrt (|t| + 6) := by
          rw [Real.log_mul (by positivity) (by positivity)]
          have hsqrt : Real.log (|t| + 6) ≤ 2 * Real.sqrt (|t| + 6) := by
            have hu : 0 < Real.sqrt (|t| + 6) := Real.sqrt_pos.mpr (by positivity)
            have hsq : |t| + 6 = (Real.sqrt (|t| + 6)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            nth_rw 1 [hsq]
            rw [Real.log_pow, Nat.cast_ofNat]
            have hle := Real.log_le_sub_one_of_pos hu
            linarith
          linarith
        have hfrac : (N : ℝ) ^ (3 / 4 : ℝ) /
            (‖(3 / 4 : ℂ) + (t : ℂ) * I‖ * ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖) ≤
            2 * (N : ℝ) ^ (3 / 4 : ℝ) / (1 + t ^ 2) := by
          have hden_pos : 0 < ‖(3 / 4 : ℂ) + (t : ℂ) * I‖ *
              ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖ := lt_of_lt_of_le (by positivity) hden
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          have hN_nn : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
          nlinarith
        rw [hpow]
        have h1 : ‖logDeriv χ.LFunction ((3 / 4 : ℂ) + (t : ℂ) * I)‖ *
            ((N : ℝ) ^ (3 / 4 : ℝ) /
              (‖(3 / 4 : ℂ) + (t : ℂ) * I‖ * ‖((3 / 4 : ℂ) + (t : ℂ) * I) + 1‖)) ≤
            (1200 * (Real.log (4 * (q : ℝ)) + 2 * Real.sqrt (|t| + 6))) *
              (2 * (N : ℝ) ^ (3 / 4 : ℝ) / (1 + t ^ 2)) := by
          refine mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_split (by norm_num)))
            hfrac (by positivity) (by
              have : 0 ≤ Real.log (4 * (q : ℝ)) := Real.log_nonneg (by linarith)
              positivity)
        refine h1.trans_eq ?_
        field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
      have hcont_rhs : Continuous fun t : ℝ =>
          1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
            (Real.log (4 * (q : ℝ)) * (1 + t ^ 2)⁻¹ +
              2 * (Real.sqrt (|t| + 6) / (1 + t ^ 2))) :=
        continuous_const.mul ((continuous_const.mul
          ((continuous_const.add (continuous_pow 2)).inv₀
            (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'))).add
          (continuous_const.mul ((Real.continuous_sqrt.comp
            (continuous_abs.add continuous_const)).div
            (continuous_const.add (continuous_pow 2))
            (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'))))
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall fun t ht => hpt t (by rwa [Set.uIoc_of_le (by linarith)]))
        (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) (-T) T)
      have hcont_inv : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
        (continuous_const.add (continuous_pow 2)).inv₀
          (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
      have hcont_sq : Continuous fun t : ℝ => Real.sqrt (|t| + 6) / (1 + t ^ 2) :=
        (Real.continuous_sqrt.comp (continuous_abs.add continuous_const)).div
          (continuous_const.add (continuous_pow 2))
          (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((hcont_inv.const_mul _).intervalIntegrable (μ := MeasureTheory.volume) (-T) T)
          ((hcont_sq.const_mul _).intervalIntegrable (μ := MeasureTheory.volume) (-T) T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnorm_le
      have hI1 := intervalIntegral_one_add_sq_inv_le T
      have hI2 := intervalIntegral_sqrt_div_one_add_sq_le T hT
      have hlog4q_nn : 0 ≤ Real.log (4 * (q : ℝ)) := Real.log_nonneg (by linarith)
      exact hnorm_le.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hI1 hlog4q_nn)
          (mul_le_mul_of_nonneg_left hI2 (by norm_num)))
        (by positivity))
    -- Pointwise bound on top/bottom horizontal edges `im = ±T`, `σ ∈ [3/4, 2]`.
    have hhoriz_norm : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (sgn : ℂ) * I)‖ ≤
          (5 / 4 : ℝ) * (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2) := by
      intro sgn hsgn
      have hpt : ∀ σ ∈ Set.uIoc (3 / 4 : ℝ) 2,
          ‖F ((σ : ℂ) + (sgn : ℂ) * I)‖ ≤
            1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2 := by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num)] at hσ
        dsimp only [F]
        rw [norm_mul, norm_neg, norm_div, norm_mul]
        have hld := norm_logDeriv_LFunction_le_of_grh (t := sgn) hGRH hχ hσ.1.le hσ.2
        rw [hsgn] at hld
        have hpow : ‖(N : ℂ) ^ ((σ : ℂ) + (sgn : ℂ) * I)‖ ≤ (N : ℝ) ^ (2 : ℕ) := by
          rw [show (N : ℂ) = ((N : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_cast; exact hσ.2)
        have hden : T ^ 2 ≤ ‖(σ : ℂ) + (sgn : ℂ) * I‖ * ‖((σ : ℂ) + (sgn : ℂ) * I) + 1‖ := by
          have h1 : T ≤ ‖(σ : ℂ) + (sgn : ℂ) * I‖ := by
            rw [← hsgn]
            have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℂ) * I)
            simpa using this
          have h2 : T ≤ ‖((σ : ℂ) + (sgn : ℂ) * I) + 1‖ := by
            rw [← hsgn]
            have := Complex.abs_im_le_norm (((σ : ℂ) + (sgn : ℂ) * I) + 1)
            simpa using this
          rw [sq]; exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
        have hfrac : ‖(N : ℂ) ^ ((σ : ℂ) + (sgn : ℂ) * I)‖ /
            (‖(σ : ℂ) + (sgn : ℂ) * I‖ * ‖((σ : ℂ) + (sgn : ℂ) * I) + 1‖) ≤
            (N : ℝ) ^ (2 : ℕ) / T ^ 2 :=
          div_le_div₀ (by positivity) hpow (by positivity) hden
        have hlog_nn : 0 ≤ Real.log (4 * (q : ℝ) * (T + 6)) := Real.log_nonneg (by nlinarith)
        calc ‖logDeriv χ.LFunction ((σ : ℂ) + (sgn : ℂ) * I)‖ *
              (‖(N : ℂ) ^ ((σ : ℂ) + (sgn : ℂ) * I)‖ /
                (‖(σ : ℂ) + (sgn : ℂ) * I‖ * ‖((σ : ℂ) + (sgn : ℂ) * I) + 1‖))
            ≤ (1200 * Real.log (4 * (q : ℝ) * (T + 6))) * ((N : ℝ) ^ (2 : ℕ) / T ^ 2) :=
              mul_le_mul hld hfrac (by positivity) (by positivity)
          _ = 1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2 := by ring
      have hres := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [show |(2 : ℝ) - 3 / 4| = 5 / 4 by norm_num] at hres
      linarith
    have htop := hhoriz_norm T (abs_of_pos (by linarith))
    have hbot := hhoriz_norm (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
    simp only [Complex.ofReal_neg] at hbot
    -- Divide by `2 * π` and bound constants cleanly.
    rw [hright_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(∫ t in (-T)..T, F ((3 / 4 : ℂ) + (t : ℂ) * I)) +
        I⁻¹ * ((∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (-T : ℂ) * I)))‖ ≤
        ‖∫ t in (-T)..T, F ((3 / 4 : ℂ) + (t : ℂ) * I)‖ +
        (‖∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (T : ℂ) * I)‖ +
          ‖∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (-T : ℂ) * I)‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
      exact norm_sub_le _ _
    have h2pi_ge : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2pi_inv : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have hlog4 : Real.log (4 * (q : ℝ)) ≤ 2 + Real.log (q : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_two_lt_d9]
      linarith
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have hlog4q_nn : 0 ≤ Real.log (4 * (q : ℝ)) := Real.log_nonneg (by linarith)
    have hmain_part : (2 * Real.pi)⁻¹ * (1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
        (Real.log (4 * (q : ℝ)) * Real.pi + 2 * 20)) ≤
        50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := by
      have hinner : Real.log (4 * (q : ℝ)) * Real.pi + 2 * 20 ≤ 50 * (1 + Real.log q) := by
        have hpi : Real.pi < 4 := Real.pi_lt_four
        nlinarith
      have h1 : 1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
          (Real.log (4 * (q : ℝ)) * Real.pi + 2 * 20) ≤
          1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) * (50 * (1 + Real.log q)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      calc (2 * Real.pi)⁻¹ * (1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
              (Real.log (4 * (q : ℝ)) * Real.pi + 2 * 20))
          ≤ (1 / 6 : ℝ) * (1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) * (50 * (1 + Real.log q))) :=
            mul_le_mul h2pi_inv h1 (by positivity) (by norm_num)
        _ = 20000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := by ring
        _ ≤ 50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := by
            have : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := by positivity
            linarith
    have hhoriz_part : (2 * Real.pi)⁻¹ *
        ((5 / 4 : ℝ) * (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2) +
          (5 / 4 : ℝ) * (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2)) ≤
        (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2 := by
      have hnn : 0 ≤ 1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2 := by
        have : 0 ≤ Real.log (4 * (q : ℝ) * (T + 6)) := Real.log_nonneg (by nlinarith)
        positivity
      calc (2 * Real.pi)⁻¹ *
            ((5 / 4 : ℝ) * (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2) +
              (5 / 4 : ℝ) * (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2))
          = ((2 * Real.pi)⁻¹ * (5 / 2 : ℝ)) *
              (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2) := by ring
        _ ≤ 1 * (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ hnn
            nlinarith
        _ = (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2 := one_mul _
    calc (2 * Real.pi)⁻¹ * ‖(∫ t in (-T)..T, F ((3 / 4 : ℂ) + (t : ℂ) * I)) +
            I⁻¹ * ((∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (T : ℂ) * I)) -
              (∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (-T : ℂ) * I)))‖
        ≤ (2 * Real.pi)⁻¹ * (‖∫ t in (-T)..T, F ((3 / 4 : ℂ) + (t : ℂ) * I)‖ +
            (‖∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (T : ℂ) * I)‖ +
              ‖∫ σ in (3 / 4 : ℝ)..2, F ((σ : ℂ) + (-T : ℂ) * I)‖)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * (1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
            (Real.log (4 * (q : ℝ)) * Real.pi + 2 * 20) +
            ((5 / 4 : ℝ) *
                (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2) +
              (5 / 4 : ℝ) *
                (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add hleft_norm (add_le_add htop hbot)) (by positivity)
      _ = (2 * Real.pi)⁻¹ * (1200 * 2 * (N : ℝ) ^ (3 / 4 : ℝ) *
            (Real.log (4 * (q : ℝ)) * Real.pi + 2 * 20)) +
          (2 * Real.pi)⁻¹ *
            ((5 / 4 : ℝ) *
                (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2) +
              (5 / 4 : ℝ) *
                (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ) / T ^ 2)) :=
          mul_add _ _ _
      _ ≤ 50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) +
          (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2 :=
          add_le_add hmain_part hhoriz_part
  -- Let `T → ∞`: the horizontal error term `O(log T / T^2)` vanishes.
  have hT_norm : Tendsto (fun T : ℝ => ‖((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)‖) atTop
      (𝓝 ‖∑ n ∈ Finset.Ico 1 N, ((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * χ n * (Λ n : ℂ)‖) := by
    refine hTdiff.norm.congr fun T => ?_
    simp only [Complex.ofReal_ofNat]
    rw [hF_diff T]
  have herr_tend : Tendsto (fun T : ℝ =>
      50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) +
        (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2) atTop
      (𝓝 (50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) + 0)) := by
    refine tendsto_const_nhds.add ?_
    refine squeeze_zero' (f := fun T : ℝ =>
        (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2)
      (g := fun T : ℝ => (1200 * (4 * (q : ℝ) * 7) * (N : ℝ) ^ (2 : ℕ)) * T⁻¹) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
      have : 0 ≤ Real.log (4 * (q : ℝ) * (T + 6)) := Real.log_nonneg (by nlinarith)
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
      have hlog : Real.log (4 * (q : ℝ) * (T + 6)) ≤ 4 * (q : ℝ) * (T + 6) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hT6 : T + 6 ≤ 7 * T := by linarith
      have hnum : Real.log (4 * (q : ℝ) * (T + 6)) ≤ (4 * (q : ℝ) * 7) * T := by
        calc Real.log (4 * (q : ℝ) * (T + 6))
            ≤ 4 * (q : ℝ) * (T + 6) := hlog
          _ ≤ 4 * (q : ℝ) * (7 * T) := mul_le_mul_of_nonneg_left hT6 (by positivity)
          _ = (4 * (q : ℝ) * 7) * T := by ring
      calc (1200 * Real.log (4 * (q : ℝ) * (T + 6)) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2
          ≤ (1200 * ((4 * (q : ℝ) * 7) * T) * (N : ℝ) ^ (2 : ℕ)) / T ^ 2 := by gcongr
        _ = (1200 * (4 * (q : ℝ) * 7) * (N : ℝ) ^ (2 : ℕ)) * T⁻¹ := by
            field_simp [show T ≠ 0 by linarith]
    · simpa using (tendsto_inv_atTop_zero.const_mul (1200 * (4 * (q : ℝ) * 7) * (N : ℝ) ^ (2 : ℕ)))
  rw [add_zero] at herr_tend
  exact le_of_tendsto_of_tendsto hT_norm herr_tend
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT; exact hbound_T T hT)

/-! ### Section 4: Abundant Odd Quadratic Non-Residues for Non-Squares under GRH -/

private theorem int_exists_sq_mul_squarefree :
    ∀ (k : ℕ) (M : ℤ), M.natAbs = k → M ≠ 0 →
      ∃ u d : ℤ, M = u ^ 2 * d ∧ Squarefree d ∧ d ≠ 0 ∧ d.natAbs ≤ M.natAbs := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M hk hM0
    by_cases hsf : Squarefree M
    · exact ⟨1, M, by ring, hsf, hM0, le_rfl⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨x, ⟨q, hMq⟩, hx_nu⟩ := hsf
      have hx0 : x ≠ 0 := by rintro rfl; rw [zero_mul, zero_mul] at hMq; exact hM0 hMq
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hMq; exact hM0 hMq
      have hx_ne1 : x.natAbs ≠ 1 := fun h => hx_nu (Int.isUnit_iff_natAbs_eq.mpr h)
      have hx_ge2 : 2 ≤ x.natAbs := by
        have := Int.natAbs_pos.mpr hx0
        omega
      have hMabs : M.natAbs = x.natAbs * x.natAbs * q.natAbs := by
        rw [hMq, Int.natAbs_mul, Int.natAbs_mul]
      have hq_lt : q.natAbs < k := by
        have hq_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
        have hx4 : 4 ≤ x.natAbs * x.natAbs := by nlinarith only [hx_ge2]
        have : 4 * q.natAbs ≤ M.natAbs := by
          rw [hMabs]; exact Nat.mul_le_mul_right q.natAbs hx4
        omega
      obtain ⟨u', d, hq_eq, hd_sf, hd0, hd_le⟩ := ih q.natAbs hq_lt q rfl hq0
      refine ⟨x * u', d, ?_, hd_sf, hd0, hd_le.trans (by omega)⟩
      rw [hMq, hq_eq]; ring

private theorem two_pow_card_primeFactors_le {m : ℕ} (hm : 0 < m) :
    2 ^ m.primeFactors.card ≤ m := by
  have hle : ∏ p ∈ m.primeFactors, 2 ≤ ∏ p ∈ m.primeFactors, p := by
    gcongr with p hp; exact (Nat.prime_of_mem_primeFactors hp).two_le
  rw [Finset.prod_const] at hle
  exact hle.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

/-- Auxiliary lower bound `∑_{1 ≤ n < N} (1 - n / N) Λ(n) ≥ (15 / 100) * N` for `N = 2^(4s+100)`,
extracted to avoid unfolding large powers during elaboration. -/
private theorem weightedPsi_two_pow_ge (s N : ℕ) (hN : N = 2 ^ (4 * s + 100)) :
    (15 / 100 : ℝ) * (N : ℝ) ≤
      ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * Λ n := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ (4 * s + 99) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.one_le_two_pow
  have h2K : 2 * K = N := by
    rw [hK, hN, ← pow_succ', show 4 * s + 99 + 1 = 4 * s + 100 by omega]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ (4 * s + 100) := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat]
  have hK_cast : (K : ℝ) = (2 : ℝ) ^ (4 * s + 99) := by
    rw [hK, Nat.cast_pow, Nat.cast_ofNat]
  have hlogN_le : Real.log (N : ℝ) ≤ (4 * s + 100 : ℕ) := by
    rw [hN_cast, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
  have hlin_pow : (4 * s + 100 : ℝ) ≤ (2 : ℝ) ^ (2 * s + 7) := by
    have hs_pow : s + 1 ≤ 2 ^ (2 * s) :=
      le_trans (Nat.lt_two_pow_self (n := s))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 2 * s))
    have hnat : 4 * s + 100 ≤ 2 ^ (2 * s + 7) := by
      rw [pow_add, show 2 ^ 7 = 128 by norm_num]
      calc 4 * s + 100 ≤ 128 * (s + 1) := by omega
        _ ≤ 128 * 2 ^ (2 * s) := Nat.mul_le_mul_left 128 hs_pow
        _ = 2 ^ (2 * s) * 128 := mul_comm _ _
    exact_mod_cast hnat
  have hsum_le : (1 / 2 : ℝ) * Chebyshev.theta (K : ℝ) ≤
      ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * Λ n := by
    rw [Chebyshev.theta, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun n hn _ => ?_))
    · rw [Nat.floor_natCast, Finset.mem_filter, Finset.mem_Ioc] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
      have hpN : (p : ℝ) / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hN_pos]
        have h2p : 2 * p ≤ N := by omega
        have h2p' : (2 : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2p
        linarith only [h2p']
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      exact mul_le_mul_of_nonneg_right (by linarith only [hpN]) hlog_nn
    · rw [Nat.floor_natCast, Finset.mem_filter, Finset.mem_Ioc] at hp
      rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hn
      have h1 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hn.2.le)
      exact mul_nonneg (by linarith only [h1]) ArithmeticFunction.vonMangoldt_nonneg
  have htheta := Chebyshev.theta_ge K
  have hlogK_le : Real.log (K : ℝ) ≤ (4 * s + 100 : ℝ) := by
    have hK_le_N : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K ≤ N)
    exact (Real.log_le_log hK_pos hK_le_N).trans (by exact_mod_cast hlogN_le)
  have hlogK1 : Real.log ((K : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * s + 8) := by
    have hK1_le : (K : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ N)
    calc Real.log ((K : ℝ) + 1) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hK1_le
      _ ≤ (4 * s + 100 : ℝ) := by exact_mod_cast hlogN_le
      _ ≤ (2 : ℝ) ^ (2 * s + 7) := hlin_pow
      _ ≤ (2 : ℝ) ^ (2 * s + 8) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  have hsqrtK : Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ (2 * s + 50) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : ((2 : ℝ) ^ (2 * s + 50)) ^ 2 = (N : ℝ) := by
      rw [← pow_mul, show (2 * s + 50) * 2 = 4 * s + 100 by omega, hN_cast]
    rw [hsq]
    exact_mod_cast (by omega : K ≤ N)
  have herr_K : Real.log ((K : ℝ) + 1) + 2 * Real.sqrt (K : ℝ) * Real.log (K : ℝ) ≤
      (9 / 100 : ℝ) * (K : ℝ) := by
    have hterm2 : 2 * Real.sqrt (K : ℝ) * Real.log (K : ℝ) ≤ (2 : ℝ) ^ (4 * s + 58) := by
      calc 2 * Real.sqrt (K : ℝ) * Real.log (K : ℝ)
          ≤ 2 * (2 : ℝ) ^ (2 * s + 50) * (2 : ℝ) ^ (2 * s + 7) := by
            have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_natCast_nonneg K
            have hlog_bd : Real.log (K : ℝ) ≤ (2 : ℝ) ^ (2 * s + 7) := hlogK_le.trans hlin_pow
            nlinarith only [hsqrtK, hlog_bd, hlog_nn, Real.sqrt_nonneg (K : ℝ)]
        _ = (2 : ℝ) ^ (4 * s + 58) := by
            rw [mul_assoc, ← pow_add, ← pow_succ']
            exact congrArg ((2 : ℝ) ^ ·) (by omega)
    have hterm1 : Real.log ((K : ℝ) + 1) ≤ (2 : ℝ) ^ (4 * s + 58) :=
      hlogK1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hK_big : 2 * (2 : ℝ) ^ (4 * s + 58) ≤ (9 / 100 : ℝ) * (K : ℝ) := by
      have hK_eq : (K : ℝ) = (2 : ℝ) ^ (41 : ℕ) * (2 : ℝ) ^ (4 * s + 58) := by
        rw [hK_cast, ← pow_add, show 41 + (4 * s + 58) = 4 * s + 99 by omega]
      rw [hK_eq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h28 : (2 : ℝ) ^ (8 : ℕ) ≤ (2 : ℝ) ^ (41 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by decide)
      linarith only [h28, show (2 : ℝ) ^ (8 : ℕ) = 256 by norm_num]
    linarith only [hterm1, hterm2, hK_big]
  have htheta_ge : (6 / 10 : ℝ) * (K : ℝ) ≤ Chebyshev.theta (K : ℝ) := by
    nlinarith only [htheta, herr_K, hlog2_gt, hK_pos]
  have hKN : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast h2K.symm
  linarith only [hsum_le, htheta_ge, hKN]

/-- Under GRH, for any non-square integer `M` with `|M| ≤ 2 ^ (2 ^ s)`, at least a
`1 / (100 * (s + 25))` fraction of the `N = 2 ^ (4 * s + 100)` indices `r < N` yield an odd
modulus `2 * r + 1` with Jacobi symbol `(M / (2 * r + 1)) = -1`. -/
theorem exists_many_odd_nonresidue_of_grh (hGRH : DirichletGeneralizedRiemannHypothesis)
    {M : ℤ} {s : ℕ} (hnsq : ¬ IsSquareInt M) (hM : M.natAbs ≤ 2 ^ (2 ^ s)) :
    2 ^ (4 * s + 100) ≤ 100 * (s + 25) *
      ((Finset.range (2 ^ (4 * s + 100))).filter fun r =>
        jacobiSym M (2 * r + 1) = -1).card := by
  classical
  have hM0 : M ≠ 0 := by rintro rfl; exact hnsq ⟨0, by norm_num⟩
  obtain ⟨u, d, hMud, hd_sf, hd0, hd_le⟩ := int_exists_sq_mul_squarefree M.natAbs M rfl hM0
  have hd1 : d ≠ 1 := by
    rintro rfl; exact hnsq ⟨u, by rw [hMud, mul_one]⟩
  set D : ℤ := TauCeti.Multiquadratic.fundamentalDiscriminant d
  have hD : Int.IsFundamentalDiscr D :=
    TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant hd_sf
  have hD0 : D ≠ 0 := TauCeti.Multiquadratic.fundamentalDiscriminant_ne_zero hd0
  obtain ⟨c, hc12, hcd⟩ := TauCeti.Multiquadratic.exists_sq_mul_eq_fundamentalDiscriminant d
  have hD1 : D ≠ 1 := by
    intro h1
    rw [show TauCeti.Multiquadratic.fundamentalDiscriminant d = D from rfl, h1] at hcd
    rcases hc12 with rfl | rfl
    · exact hd1 (by linarith)
    · omega
  set q : ℕ := D.natAbs
  have : NeZero q := ⟨Int.natAbs_ne_zero.mpr hD0⟩
  have hq_le : q ≤ 2 ^ (2 ^ s + 2) := by
    have hDabs : q = c.natAbs ^ 2 * d.natAbs := by
      dsimp only [q, D]
      rw [← hcd, Int.natAbs_mul, Int.natAbs_pow]
    have hc_le : c.natAbs ^ 2 ≤ 4 := by rcases hc12 with rfl | rfl <;> norm_num
    calc q = c.natAbs ^ 2 * d.natAbs := hDabs
      _ ≤ 4 * M.natAbs := Nat.mul_le_mul hc_le hd_le
      _ ≤ 4 * 2 ^ (2 ^ s) := Nat.mul_le_mul_left 4 hM
      _ = 2 ^ (2 ^ s + 2) := by rw [pow_add]; ring
  set χ₀ := TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD
  set χ : DirichletCharacter ℂ q :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  have hχ_ne : χ ≠ 1 :=
    mt (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff hD).mp hD1
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 2 ^ (4 * s + 100) := ⟨_, rfl⟩
  rw [← hN_eq]
  have hN1 : 1 ≤ N := by rw [hN_eq]; exact Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ (4 * s + 100) := by
    rw [hN_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hlogN_le : Real.log (N : ℝ) ≤ (4 * s + 100 : ℕ) := by
    rw [hN_cast, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
  have hlin_pow : (4 * s + 100 : ℝ) ≤ (2 : ℝ) ^ (2 * s + 7) := by
    have hs_pow : s + 1 ≤ 2 ^ (2 * s) :=
      le_trans (Nat.lt_two_pow_self (n := s))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 2 * s))
    have hnat : 4 * s + 100 ≤ 2 ^ (2 * s + 7) := by
      rw [pow_add, show 2 ^ 7 = 128 by norm_num]
      calc 4 * s + 100 ≤ 128 * (s + 1) := by omega
        _ ≤ 128 * 2 ^ (2 * s) := Nat.mul_le_mul_left 128 hs_pow
        _ = 2 ^ (2 * s) * 128 := mul_comm _ _
    exact_mod_cast hnat
  -- GRH upper bound on `S₂ = ∑_{1 ≤ n < N} (1 - n / N) χ₀(n) Λ(n)`.
  set S₁ : ℝ := ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * Λ n
  set S₂ : ℝ := ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * (χ₀ n : ℝ) * Λ n
  have hS2_le : S₂ ≤ (1 / 100 : ℝ) * (N : ℝ) := by
    have hgrh := norm_weightedPsi_le_of_grh hGRH hχ_ne hN1
    have hre : (∑ n ∈ Finset.Ico 1 N,
        ((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * χ n * (Λ n : ℂ)).re = S₂ := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hχn : χ n = ((χ₀ n : ℤ) : ℂ) :=
        TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply (R := ℂ) hD (n : ZMod q)
      rw [hχn, show ((χ₀ n : ℤ) : ℂ) = (((χ₀ n : ℤ) : ℝ) : ℂ) by simp, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hS2_norm : S₂ ≤ 50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := by
      calc S₂ = (∑ n ∈ Finset.Ico 1 N,
              ((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * χ n * (Λ n : ℂ)).re := hre.symm
        _ ≤ ‖∑ n ∈ Finset.Ico 1 N,
              ((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * χ n * (Λ n : ℂ)‖ := Complex.re_le_norm _
        _ ≤ 50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := hgrh
    have hlogq : 1 + Real.log (q : ℝ) ≤ 4 * (2 : ℝ) ^ s := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      have hq_r : (q : ℝ) ≤ (2 : ℝ) ^ (2 ^ s + 2) := by exact_mod_cast hq_le
      have h1 : Real.log (q : ℝ) ≤ (2 ^ s + 2 : ℕ) := by
        calc Real.log (q : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 ^ s + 2)) := Real.log_le_log hq_pos hq_r
          _ = ((2 ^ s + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
          _ ≤ (2 ^ s + 2 : ℕ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
      have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      push_cast at h1
      linarith
    have hN34 : (N : ℝ) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 * s + 75) := by
      rw [hN_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show ((4 * s + 100 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 * s + 75 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    have hN_split : (N : ℝ) = (2 : ℝ) ^ (25 : ℕ) * ((2 : ℝ) ^ (3 * s + 75) * (2 : ℝ) ^ s) := by
      rw [hN_cast, ← pow_add, ← pow_add]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
    calc S₂ ≤ 50000 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) := hS2_norm
      _ ≤ 50000 * (2 : ℝ) ^ (3 * s + 75) * (4 * (2 : ℝ) ^ s) := by
          rw [hN34]; gcongr
      _ = 200000 * ((2 : ℝ) ^ (3 * s + 75) * (2 : ℝ) ^ s) := by ring
      _ ≤ ((1 / 100 : ℝ) * (2 : ℝ) ^ (25 : ℕ)) *
            ((2 : ℝ) ^ (3 * s + 75) * (2 : ℝ) ^ s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          norm_num
      _ = (1 / 100 : ℝ) * (N : ℝ) := by rw [hN_split]; ring
  -- Lower bound `S₁ ≥ (15 / 100) * N` from Chebyshev's bound on `θ (N / 2)`.
  have hS1_ge : (15 / 100 : ℝ) * (N : ℝ) ≤ S₁ := weightedPsi_two_pow_ge s N hN_eq
  -- Upper bound `S₁ - S₂ = ∑_{1 ≤ n < N} (1 - n / N) (1 - χ₀(n)) Λ(n)`.
  have hχ₀_le : ∀ n : ℕ, |(χ₀ n : ℝ)| ≤ 1 := by
    intro n
    have h1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
    have hχn : χ n = (((χ₀ n : ℤ) : ℝ) : ℂ) := by
      have hcast : χ n = ((χ₀ n : ℤ) : ℂ) :=
        TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply (R := ℂ) hD (n : ZMod q)
      rw [hcast, Complex.ofReal_intCast]
    rwa [hχn, Complex.norm_real, Real.norm_eq_abs] at h1
  let term : ℕ → ℝ := fun n => (1 - (n : ℝ) / (N : ℝ)) * (1 - (χ₀ n : ℝ)) * Λ n
  have hterm_nn : ∀ n ∈ Finset.Ico 1 N, 0 ≤ term n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have h1 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hn.2.le)
    have h2 : (χ₀ n : ℝ) ≤ 1 := (le_abs_self _).trans (hχ₀_le n)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) ArithmeticFunction.vonMangoldt_nonneg
  have hterm_le_2Λ : ∀ n ∈ Finset.Ico 1 N, term n ≤ 2 * Λ n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have h1 : 1 - (n : ℝ) / (N : ℝ) ≤ 1 := by
      have : 0 ≤ (n : ℝ) / (N : ℝ) := by positivity
      linarith
    have h2 : 1 - (χ₀ n : ℝ) ≤ 2 := by linarith [(neg_le_of_abs_le (hχ₀_le n))]
    have h1nn : 0 ≤ 1 - (n : ℝ) / (N : ℝ) := by
      have : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hn.2.le)
      linarith
    have h2nn : 0 ≤ 1 - (χ₀ n : ℝ) := by linarith [(le_abs_self _).trans (hχ₀_le n)]
    have hprod : (1 - (n : ℝ) / (N : ℝ)) * (1 - (χ₀ n : ℝ)) ≤ 1 * 2 :=
      mul_le_mul h1 h2 h2nn (by norm_num)
    dsimp only [term]
    nlinarith only [hprod, ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  have hdiff_eq : S₁ - S₂ = ∑ n ∈ Finset.Ico 1 N, term n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [term]; ring
  set Tnp := (Finset.Ico 1 N).filter fun n => ¬ n.Prime
  set Tbad := (Finset.Ico 1 N).filter fun n => n.Prime ∧ n ∣ 2 * M.natAbs
  set Tgood := (Finset.Ico 1 N).filter fun n =>
    n.Prime ∧ ¬ n ∣ 2 * M.natAbs ∧ jacobiSym M n = -1
  have hterm_zero_else : ∀ n ∈ Finset.Ico 1 N,
      n ∉ Tnp → n ∉ Tbad → n ∉ Tgood → term n = 0 := by
    intro n hn hnp hbad hgood
    have hp : n.Prime := by
      by_contra h
      exact hnp (Finset.mem_filter.mpr ⟨hn, h⟩)
    have hndvd : ¬ n ∣ 2 * M.natAbs := fun hd => hbad (Finset.mem_filter.mpr ⟨hn, hp, hd⟩)
    have hne2 : n ≠ 2 := fun h2 => hndvd (by rw [h2]; exact dvd_mul_right 2 _)
    have hodd : Odd n := hp.eq_two_or_odd'.resolve_left hne2
    have hndvdM : ¬ n ∣ M.natAbs := fun hd => hndvd (dvd_mul_of_dvd_right hd 2)
    have hMabs : M.natAbs = u.natAbs ^ 2 * d.natAbs := by
      rw [hMud, Int.natAbs_mul, Int.natAbs_pow]
    have hndvdu : ¬ n ∣ u.natAbs := fun hd =>
      hndvdM (by rw [hMabs]; exact dvd_mul_of_dvd_left (dvd_pow hd (by norm_num)) _)
    have hndvdc : ¬ n ∣ c.natAbs := by
      rcases hc12 with rfl | rfl
      · simpa using hp.not_dvd_one
      · intro hd
        have hle := Nat.le_of_dvd (by norm_num) hd
        have hge := hp.two_le
        omega
    have hgcdu : Int.gcd u n = 1 := by
      rw [Int.gcd_eq_natAbs, Nat.gcd_comm]
      exact hp.coprime_iff_not_dvd.mpr hndvdu
    have hgcdc : Int.gcd c n = 1 := by
      rw [Int.gcd_eq_natAbs, Nat.gcd_comm]
      exact hp.coprime_iff_not_dvd.mpr hndvdc
    have hgcdM : Int.gcd M n = 1 := by
      rw [Int.gcd_eq_natAbs, Nat.gcd_comm]
      exact hp.coprime_iff_not_dvd.mpr hndvdM
    have hjac_eq : jacobiSym D n = jacobiSym M n := by
      dsimp only [D]
      rw [← hcd, hMud, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.sq_one' hgcdc, jacobiSym.sq_one' hgcdu, one_mul]
    have hχ₀_val : χ₀ n = jacobiSym M n := by
      have h1 := TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD hodd
      rw [← hjac_eq]
      simpa [χ₀] using h1
    have hjac_ne_neg1 : jacobiSym M n ≠ -1 := fun h =>
      hgood (Finset.mem_filter.mpr ⟨hn, hp, hndvd, h⟩)
    have hjac_eq1 : jacobiSym M n = 1 :=
      (jacobiSym.eq_one_or_neg_one hgcdM).resolve_right hjac_ne_neg1
    dsimp only [term]
    rw [hχ₀_val, hjac_eq1]
    simp
  have hsum_split : ∑ n ∈ Finset.Ico 1 N, term n ≤
      (∑ n ∈ Tnp, term n) + (∑ n ∈ Tbad, term n) + (∑ n ∈ Tgood, term n) := by
    have h1 : ∑ n ∈ Finset.Ico 1 N, term n ≤ ∑ n ∈ (Tnp ∪ Tbad) ∪ Tgood, term n := by
      refine le_of_eq (Finset.sum_subset ?_ ?_).symm
      · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_ <;> exact Finset.filter_subset _ _
      · intro n hn hnot
        simp only [Finset.mem_union, not_or] at hnot
        exact hterm_zero_else n hn hnot.1.1 hnot.1.2 hnot.2
    have hnn_all : ∀ n ∈ (Tnp ∪ Tbad) ∪ Tgood, 0 ≤ term n := by
      intro n hn
      have hmem : n ∈ Finset.Ico 1 N := by
        rcases Finset.mem_union.mp hn with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h3).1
      exact hterm_nn n hmem
    have hdisj1 : Disjoint Tnp Tbad := Finset.disjoint_left.mpr fun n h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    have hdisj2 : Disjoint (Tnp ∪ Tbad) Tgood := Finset.disjoint_left.mpr fun n h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · exact (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2).2.1
      · exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1').2.2
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1] at h1
    exact h1
  -- Bound non-prime sum `∑_{n ∈ Tnp} term n ≤ (1 / 100) * N`.
  have hTnp_le : ∑ n ∈ Tnp, term n ≤ (1 / 100 : ℝ) * (N : ℝ) := by
    have hsub : Tnp ⊆ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter fun n => ¬ n.Prime := by
      intro n hn
      rw [Nat.floor_natCast, Finset.mem_filter, Finset.mem_Ioc]
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    have h1 : ∑ n ∈ Tnp, term n ≤ 2 * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
      calc ∑ n ∈ Tnp, term n ≤ ∑ n ∈ Tnp, 2 * Λ n :=
            Finset.sum_le_sum fun n hn => hterm_le_2Λ n (Finset.mem_filter.mp hn).1
        _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter fun n => ¬ n.Prime, 2 * Λ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
              mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
    have h2 : Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) ≤
        2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
      Chebyshev.psi_sub_theta_le (by exact_mod_cast hN1)
    have hsqrtN : Real.sqrt (N : ℝ) = (2 : ℝ) ^ (2 * s + 50) := by
      rw [show (N : ℝ) = ((2 : ℝ) ^ (2 * s + 50)) ^ 2 by
        rw [← pow_mul, show (2 * s + 50) * 2 = 4 * s + 100 by omega, hN_cast],
        Real.sqrt_sq (by positivity)]
    have hN_split : (N : ℝ) = (2 : ℝ) ^ (41 : ℕ) * (2 : ℝ) ^ (4 * s + 59) := by
      rw [hN_cast, ← pow_add, show 41 + (4 * s + 59) = 4 * s + 100 by omega]
    calc ∑ n ∈ Tnp, term n ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by linarith only [h1, h2]
      _ ≤ 4 * (2 : ℝ) ^ (2 * s + 50) * (2 : ℝ) ^ (2 * s + 7) := by
          rw [hsqrtN]
          have : Real.log (N : ℝ) ≤ (2 : ℝ) ^ (2 * s + 7) :=
            (by exact_mod_cast hlogN_le : Real.log (N : ℝ) ≤ (4 * s + 100 : ℝ)).trans hlin_pow
          gcongr
      _ = (2 : ℝ) ^ (4 * s + 59) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, mul_assoc, ← pow_add, ← pow_add]
          exact congrArg ((2 : ℝ) ^ ·) (by omega)
      _ ≤ (1 / 100 : ℝ) * (N : ℝ) := by
          rw [hN_split, ← mul_assoc]
          refine le_mul_of_one_le_left (by positivity) ?_
          have h28 : (2 : ℝ) ^ (8 : ℕ) ≤ (2 : ℝ) ^ (41 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by decide)
          linarith only [h28, show (2 : ℝ) ^ (8 : ℕ) = 256 by norm_num]
  -- Bound bad-prime sum `∑_{n ∈ Tbad} term n ≤ (1 / 100) * N`.
  have hTbad_le : ∑ n ∈ Tbad, term n ≤ (1 / 100 : ℝ) * (N : ℝ) := by
    have hcard_bad : Tbad.card ≤ 2 * 2 ^ s := by
      have hsub : Tbad ⊆ insert 2 M.natAbs.primeFactors := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp.2.1.dvd_mul.mp hp.2.2 with h2 | hMdiv
        · have hp2 : p = 2 := by
            have := Nat.le_of_dvd (by norm_num) h2
            have := hp.2.1.two_le
            omega
          exact Finset.mem_insert.mpr (Or.inl hp2)
        · exact Finset.mem_insert.mpr (Or.inr
            (Nat.mem_primeFactors.mpr ⟨hp.2.1, hMdiv, Int.natAbs_ne_zero.mpr hM0⟩))
      have hpf : M.natAbs.primeFactors.card ≤ 2 ^ s := by
        have h1 := (two_pow_card_primeFactors_le (Int.natAbs_pos.mpr hM0)).trans hM
        by_contra hgt
        push Not at hgt
        have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hgt
        omega
      calc Tbad.card ≤ (insert 2 M.natAbs.primeFactors).card := Finset.card_le_card hsub
        _ ≤ M.natAbs.primeFactors.card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 ^ s + 1 := by omega
        _ ≤ 2 * 2 ^ s := by have := Nat.one_le_two_pow (n := s); omega
    have h1 : ∑ n ∈ Tbad, term n ≤ (Tbad.card : ℝ) * (2 * Real.log (N : ℝ)) := by
      calc ∑ n ∈ Tbad, term n ≤ ∑ n ∈ Tbad, (2 * Real.log (N : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hmem := (Finset.mem_filter.mp hn).1
            have h2Λ := hterm_le_2Λ n hmem
            have hΛ : Λ n ≤ Real.log (N : ℝ) := by
              rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2.1]
              exact Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hn).2.1.pos)
                (by exact_mod_cast (Finset.mem_Ico.mp hmem).2.le)
            linarith only [h2Λ, hΛ]
        _ = (Tbad.card : ℝ) * (2 * Real.log (N : ℝ)) := by simp [nsmul_eq_mul]
    have hN_split : (N : ℝ) = (2 : ℝ) ^ (91 : ℕ) * (2 : ℝ) ^ (4 * s + 9) := by
      rw [hN_cast, ← pow_add, show 91 + (4 * s + 9) = 4 * s + 100 by omega]
    calc ∑ n ∈ Tbad, term n ≤ (Tbad.card : ℝ) * (2 * Real.log (N : ℝ)) := h1
      _ ≤ (2 * (2 : ℝ) ^ s) * (2 * (2 : ℝ) ^ (2 * s + 7)) := by
          have hcb : (Tbad.card : ℝ) ≤ 2 * (2 : ℝ) ^ s := by exact_mod_cast hcard_bad
          have hln : Real.log (N : ℝ) ≤ (2 : ℝ) ^ (2 * s + 7) :=
            (by exact_mod_cast hlogN_le : Real.log (N : ℝ) ≤ (4 * s + 100 : ℝ)).trans hlin_pow
          have hln_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
          gcongr
      _ = (2 : ℝ) ^ (3 * s + 9) := by
          rw [show (2 * (2 : ℝ) ^ s) * (2 * (2 : ℝ) ^ (2 * s + 7)) =
            (2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s + 7) by ring,
            ← pow_add, ← pow_add]
          exact congrArg ((2 : ℝ) ^ ·) (by omega)
      _ ≤ (2 : ℝ) ^ (4 * s + 9) := by
          exact_mod_cast
            Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 3 * s + 9 ≤ 4 * s + 9)
      _ ≤ (1 / 100 : ℝ) * (N : ℝ) := by
          rw [hN_split, ← mul_assoc]
          refine le_mul_of_one_le_left (by positivity) ?_
          have h28 : (2 : ℝ) ^ (8 : ℕ) ≤ (2 : ℝ) ^ (91 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by decide)
          linarith only [h28, show (2 : ℝ) ^ (8 : ℕ) = 256 by norm_num]
  -- Bound good-prime sum by `2 * (4 * (s + 25)) * Tgood.card`.
  have hTgood_le : ∑ n ∈ Tgood, term n ≤ (8 * (s + 25) : ℝ) * (Tgood.card : ℝ) := by
    calc ∑ n ∈ Tgood, term n ≤ ∑ n ∈ Tgood, (2 * Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem := (Finset.mem_filter.mp hn).1
          have h2Λ := hterm_le_2Λ n hmem
          have hΛ : Λ n ≤ Real.log (N : ℝ) := by
            rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2.1]
            exact Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hn).2.1.pos)
              (by exact_mod_cast (Finset.mem_Ico.mp hmem).2.le)
          linarith only [h2Λ, hΛ]
      _ = (Tgood.card : ℝ) * (2 * Real.log (N : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (Tgood.card : ℝ) * (2 * (4 * (s + 25) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hln : Real.log (N : ℝ) ≤ (4 * s + 100 : ℝ) := by exact_mod_cast hlogN_le
          linarith only [hln]
      _ = (8 * (s + 25) : ℝ) * (Tgood.card : ℝ) := by ring
  -- Combine into `N ≤ 100 * (s + 25) * Tgood.card`.
  have hcard_ge : N ≤ 100 * (s + 25) * Tgood.card := by
    have hreal : (N : ℝ) ≤ (100 * (s + 25) * Tgood.card : ℕ) := by
      push_cast
      have h1 : (12 / 100 : ℝ) * (N : ℝ) ≤ (8 * ((s : ℝ) + 25)) * (Tgood.card : ℝ) := by
        linarith only [hS1_ge, hS2_le, hdiff_eq, hsum_split, hTnp_le, hTbad_le, hTgood_le]
      have hsc_nn : (0 : ℝ) ≤ ((s : ℝ) + 25) * (Tgood.card : ℝ) := by positivity
      linarith only [h1, hsc_nn]
    exact_mod_cast hreal
  -- Inject `Tgood` into `(Finset.range N).filter (fun r => jacobiSym M (2 * r + 1) = -1)`
  -- via `p ↦ p / 2`.
  have hinj : Tgood.card ≤
      ((Finset.range N).filter fun r => jacobiSym M (2 * r + 1) = -1).card := by
    refine Finset.card_le_card_of_injOn (fun p => p / 2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp
      have hne2 : p ≠ 2 := fun h2 => hp.2.2.1 (by rw [h2]; exact dvd_mul_right 2 _)
      have hodd : Odd p := hp.2.1.eq_two_or_odd'.resolve_left hne2
      have h2p : 2 * (p / 2) + 1 = p := by
        obtain ⟨k, rfl⟩ := hodd; omega
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      dsimp only
      exact ⟨by omega, by rw [h2p]; exact hp.2.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hne2₁ : p₁ ≠ 2 := fun h2 => hp₁.2.2.1 (by rw [h2]; exact dvd_mul_right 2 _)
      have hne2₂ : p₂ ≠ 2 := fun h2 => hp₂.2.2.1 (by rw [h2]; exact dvd_mul_right 2 _)
      obtain ⟨k₁, rfl⟩ := hp₁.2.1.eq_two_or_odd'.resolve_left hne2₁
      obtain ⟨k₂, rfl⟩ := hp₂.2.1.eq_two_or_odd'.resolve_left hne2₂
      dsimp only at heq
      omega
  exact hcard_ge.trans (Nat.mul_le_mul_left _ hinj)

end Papers.arxiv_2403_00115
