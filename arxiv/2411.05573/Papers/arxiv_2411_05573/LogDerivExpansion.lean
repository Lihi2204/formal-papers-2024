module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_05573.Arithmetic
public import Papers.arxiv_2411_05573.Z1Function
public import TauCeti.NumberTheory.LSeries.Convergence

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import PaperLib.NumberTheory.LSeries.Conditional
import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Logarithmic Derivative Expansion of `Z₁`

This module establishes the erratum counterexample and repaired forms of the Dirichlet-series
expansion of `(Z₁'/Z₁)(s)` for `Re s > 1`:
1. Counterexample showing the single Dirichlet series `∑_{n=1}^∞ a(n, f(s)) / n^s` fails to
   converge at points `1 < Re s`, `100 ≤ Im s`.
2. Unconditional half-plane lower bounds on `Re f(s)` and `Re (ζ'/ζ + f)(s)`, and upper bounds on
   `‖f'(s) / (ζ'/ζ + f)(s)‖`.
3. Finite geometric truncation and iterated expansion of `logDeriv Z1 s` (conditionally under
   `RiemannHypothesis` and unconditionally via `RiemannZeta.riemannHypothesis`), plus the
   single-series expansion under standard Lean axioms on the valid absolute-convergence region
   `(-logDeriv riemannZeta (s.re : ℂ)).re < ‖fAux s‖` (and on `2 ≤ s.re`).

## Main declarations

- **Erratum counterexample for the single Dirichlet series**:
  - `Papers.arxiv_2411_05573.exists_not_LSeriesConverges_dirichletCoeff_fAux`: there exists
    `s : ℂ` with `1 < s.re` and `100 ≤ s.im` such that `∑_{n=1}^∞ a(n, f(s)) / n^s` fails to
    converge ordinarily (`¬ TauCeti.LSeriesConverges (dirichletCoeff (fAux s)) s`).
  - `Papers.arxiv_2411_05573.exists_not_LSeriesSummable_dirichletCoeff_fAux`: corollary showing
    failure of absolute convergence (`¬ LSeriesSummable (dirichletCoeff (fAux s)) s`).
- **Repaired logarithmic derivative expansions**:
  - `Papers.arxiv_2411_05573.logDeriv_Z1_finite_truncation_of_rh` and
    `Papers.arxiv_2411_05573.logDeriv_Z1_finite_truncation`: exact finite geometric truncation
    of `logDeriv Z1 s` to order `K : ℕ` with explicit remainder and sub-logarithmic ratio bound
    (conditionally under `RiemannHypothesis` and unconditionally via
    `RiemannZeta.riemannHypothesis`).
  - `Papers.arxiv_2411_05573.logDeriv_Z1_iterated_expansion_of_rh` and
    `Papers.arxiv_2411_05573.logDeriv_Z1_iterated_expansion`: iterated series expansion of
    `logDeriv Z1 s` up to `O(1 / (s.im * log s.im))` for `1 < s.re` and `T₀ ≤ s.im` (conditionally
    under `RiemannHypothesis` and unconditionally via `RiemannZeta.riemannHypothesis`).
  - `Papers.arxiv_2411_05573.logDeriv_Z1_single_series_eq`,
    `Papers.arxiv_2411_05573.logDeriv_Z1_single_series`, and
    `Papers.arxiv_2411_05573.logDeriv_Z1_single_series_of_two_le_re`: unconditional single-series
    expansion on the valid absolute-convergence region `(-logDeriv riemannZeta (s.re : ℂ)).re <
    ‖fAux s‖` (in particular for `2 ≤ s.re`).

## Source correspondence

- `main.tex`: `\label{lem:Dirichletlogderiv}` and
  `\eqref{eq:logderivZ1}`.

## Formalization Notes

In `main.tex`, Lemma `\label{lem:Dirichletlogderiv}` (lines
278–300, proof lines 319–367) asserts that the single Dirichlet series `∑_{n=1}^∞ a(n, s) / n^s`
represents `(Z₁'/Z₁)(s)` up to `O(1 / (t log t))` for all `Re s > 1` and `t ≥ 100`.
Even ordinary convergence fails at some `s` with `1 < Re s` and `100 ≤ Im s`
(`Papers.arxiv_2411_05573.exists_not_LSeriesConverges_dirichletCoeff_fAux`) because
`f(s) + (ζ'/ζ)(w)` vanishes at a point `w₀` with `Re s < Re w₀`. Repairs are given by
`Papers.arxiv_2411_05573.logDeriv_Z1_single_series` (sharp absolute-convergence condition
`(-logDeriv riemannZeta (s.re : ℂ)).re < ‖fAux s‖`),
`Papers.arxiv_2411_05573.logDeriv_Z1_iterated_expansion_of_rh` (replacing `100` by `T₀ ≥ 100`
under `RiemannHypothesis` and keeping the iterated sum over `k`), and its unconditional
headline `Papers.arxiv_2411_05573.logDeriv_Z1_iterated_expansion` (via
`RiemannZeta.riemannHypothesis`; see also `logDeriv_Z1_finite_truncation_of_rh` and
`logDeriv_Z1_finite_truncation`).
-/

public section

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Real Set Topology
open PaperLib
open scoped ArithmeticFunction BigOperators

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Erratum Counterexample for the Single Dirichlet Series -/

private lemma analyticAt_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ riemannZeta s :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) s hs

private lemma analyticOnNhd_logDeriv_riemannZeta_re_gt_one :
    AnalyticOnNhd ℂ (logDeriv riemannZeta) {w : ℂ | 1 < w.re} := by
  intro w hw
  have hw1 : w ≠ 1 := fun h ↦ by
    simp only [Set.mem_ofPred_eq, h, Complex.one_re, lt_self_iff_false] at hw
  exact (analyticAt_riemannZeta_of_ne_one hw1).deriv.div
    (analyticAt_riemannZeta_of_ne_one hw1) (riemannZeta_ne_zero_of_one_lt_re hw)

private lemma neg_logDeriv_riemannZeta_ofReal_re_le_of_le {σ₁ σ₂ : ℝ} (h1 : 1 < σ₁)
    (hle : σ₁ ≤ σ₂) :
    (-logDeriv riemannZeta (σ₂ : ℂ)).re ≤ (-logDeriv riemannZeta (σ₁ : ℂ)).re := by
  rw [neg_logDeriv_riemannZeta_ofReal_re (h1.trans_le hle), neg_logDeriv_riemannZeta_ofReal_re h1]
  have hsum : ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ ↦ Λ n / (n : ℝ) ^ σ := fun σ hσ ↦
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm.congr
      fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]
  refine (hsum σ₂ (h1.trans_le hle)).tsum_le_tsum (fun n ↦ ?_) (hsum σ₁ h1)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_pos_of_pos (by linarith) σ₁)
      (Real.rpow_le_rpow_of_exponent_le hn1 hle)

private lemma neg_logDeriv_riemannZeta_ofReal_re_le_two_pow {σ : ℝ} (hσ : 2 ≤ σ) :
    (-logDeriv riemannZeta (σ : ℂ)).re ≤
      (2 : ℝ) ^ (-(σ - 2)) * (-logDeriv riemannZeta (2 : ℂ)).re := by
  have hsum : ∀ x : ℝ, 1 < x → Summable fun n : ℕ ↦ Λ n / (n : ℝ) ^ x := fun x hx ↦
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (x : ℂ)) (by simpa using hx)).norm.congr
      fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]
  rw [neg_logDeriv_riemannZeta_ofReal_re (by linarith),
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    neg_logDeriv_riemannZeta_ofReal_re (by norm_num : (1 : ℝ) < 2), ← tsum_mul_left]
  refine (hsum σ (by linarith)).tsum_le_tsum (fun n ↦ ?_) ((hsum 2 (by norm_num)).mul_left _)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hpow : (n : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (σ - 2) ≤ (n : ℝ) ^ σ := by
    calc (n : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (σ - 2)
        ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (σ - 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow zero_le_two hn2 (by linarith)) (by positivity)
      _ = (n : ℝ) ^ σ := by
          rw [← Real.rpow_add (by linarith), add_sub_cancel]
  rw [Real.rpow_neg zero_le_two, inv_mul_eq_div, div_div]
  exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
    (by positivity) hpow

private lemma not_exists_zero_of_deriv_eq_mul {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) {g q : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (hq : AnalyticOnNhd ℂ q U) (heq : ∀ w ∈ U, deriv g w = g w * q w) {w₁ : ℂ} (hw₁ : w₁ ∈ U)
    (hgw₁ : g w₁ ≠ 0) {w₀ : ℂ} (hw₀ : w₀ ∈ U) : g w₀ ≠ 0 := by
  intro hg0
  have hord_ne_top : analyticOrderAt g w₀ ≠ ⊤ := by
    intro htop
    have hev0 : g =ᶠ[𝓝 w₀] 0 := analyticOrderAt_eq_top.mp htop
    exact hgw₁ (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hw₀ hev0 hw₁)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
  obtain ⟨u, hu_an, hu0, hgu⟩ := (hg w₀ hw₀).analyticOrderAt_eq_natCast.mp hm.symm
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hne
    · have hval := hgu.self_of_nhds
      simp [hg0] at hval
      exact absurd hval.symm hu0
    · exact Nat.pos_of_ne_zero hne
  have hderiv_ev : ∀ᶠ z in 𝓝 w₀,
      (z - w₀) ^ (m - 1) * ((m : ℂ) * u z + (z - w₀) * deriv u z) =
        (z - w₀) ^ (m - 1) * ((z - w₀) * u z * q z) := by
    filter_upwards [hU_open.mem_nhds hw₀, hgu.eventually_nhds, hu_an.eventually_analyticAt] with
      z hzU hgz hu_z
    have hpow_split : (z - w₀) ^ m = (z - w₀) ^ (m - 1) * (z - w₀) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
    have hdg : deriv g z = (m : ℂ) * (z - w₀) ^ (m - 1) * u z + (z - w₀) ^ m * deriv u z := by
      rw [Filter.EventuallyEq.deriv_eq hgz]
      have hp : HasDerivAt (fun w : ℂ ↦ (w - w₀) ^ m) ((m : ℂ) * (z - w₀) ^ (m - 1)) z := by
        simpa using ((hasDerivAt_id' z).sub_const w₀).fun_pow m
      simpa [smul_eq_mul] using (hp.fun_mul hu_z.differentiableAt.hasDerivAt).deriv
    have hgz0 : g z = (z - w₀) ^ m * u z := by simpa [smul_eq_mul] using hgz.self_of_nhds
    have h1 := heq z hzU
    rw [hdg, hgz0, hpow_split] at h1
    linear_combination h1
  have hcancel : ∀ᶠ z in 𝓝[≠] w₀,
      (m : ℂ) * u z + (z - w₀) * deriv u z = (z - w₀) * u z * q z := by
    filter_upwards [nhdsWithin_le_nhds hderiv_ev, self_mem_nhdsWithin] with z hz hne
    exact mul_left_cancel₀ (pow_ne_zero (m - 1) (sub_ne_zero.mpr hne)) hz
  have hlhs : Tendsto (fun z : ℂ ↦ (m : ℂ) * u z + (z - w₀) * deriv u z)
      (𝓝[≠] w₀) (𝓝 ((m : ℂ) * u w₀)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (m : ℂ) * u z + (z - w₀) * deriv u z) w₀ :=
      (continuousAt_const.mul hu_an.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul hu_an.deriv.continuousAt)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun z : ℂ ↦ (z - w₀) * u z * q z) (𝓝[≠] w₀) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (z - w₀) * u z * q z) w₀ :=
      ((continuousAt_id.sub continuousAt_const).mul hu_an.continuousAt).mul
        (hq w₀ hw₀).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : (m : ℂ) * u w₀ = 0 :=
    tendsto_nhds_unique hlhs (hrhs.congr' (hcancel.mono fun _ hz ↦ hz.symm))
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') hu0 hzero

/-- **Erratum counterexample (ordinary convergence failure)**: there exists `s : ℂ` satisfying
`1 < s.re` and `100 ≤ s.im` for which the single Dirichlet series
`∑_{n=1}^∞ dirichletCoeff (fAux s) n / n ^ s` fails to converge even ordinarily. -/
theorem exists_not_LSeriesConverges_dirichletCoeff_fAux :
    ∃ s : ℂ, 1 < s.re ∧ 100 ≤ s.im ∧ ¬ TauCeti.LSeriesConverges (dirichletCoeff (fAux s)) s := by
  set K : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C₁, hC₁⟩ := hK_comp.exists_norm_logDeriv_riemannZeta_add_inv_sub_one_le
    fun w hw ↦ hw.1.1
  set M : ℝ := max C₁ 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hK_bd : ∀ w ∈ K, w ≠ 1 → ‖logDeriv riemannZeta w + (w - 1)⁻¹‖ ≤ M := fun w hw hw1 ↦
    (hC₁ w hw hw1).trans (le_max_left _ _)
  obtain ⟨Cf, hCf_pos, hf_asymp⟩ := exists_norm_fAux_sub_half_log_le
  set t₀ : ℝ := max (max 100 (4 * Cf)) (2 * Real.pi * Real.exp (2 * (32 * M + 10)))
  have ht₀_100 : 100 ≤ t₀ := (le_max_left 100 (4 * Cf)).trans (le_max_left _ _)
  have ht₀_Cf : 4 * Cf ≤ t₀ := (le_max_right 100 (4 * Cf)).trans (le_max_left _ _)
  have ht₀_exp : 2 * Real.pi * Real.exp (2 * (32 * M + 10)) ≤ t₀ := le_max_right _ _
  set L : ℝ := (1 / 2 : ℝ) * Real.log (t₀ / (2 * Real.pi))
  have hL_ge : 32 * M + 10 ≤ L := by
    have hdiv : Real.exp (2 * (32 * M + 10)) ≤ t₀ / (2 * Real.pi) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hlog := (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hdiv)
    dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  set σ : ℝ := 1 + 1 / (8 * L)
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show 0 < 1 / (8 * L) by positivity]
  have hσ_le2 : σ ≤ 2 := by
    have : 1 / (8 * L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    dsimp only [σ]; linarith
  set s₀ : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
  refine ⟨s₀, by simpa [s₀] using hσ_gt1, by simpa [s₀] using ht₀_100, fun hconv ↦ ?_⟩
  set F : ℂ := fAux s₀
  have hF_dist : ‖F - (L : ℂ)‖ ≤ 1 / 4 := by
    have h1 := hf_asymp s₀
      (by rw [show s₀.re = σ by simp [s₀], abs_of_pos (by linarith)]; exact hσ_le2)
      (by rw [show s₀.im = t₀ by simp [s₀], abs_of_pos (by linarith)]; linarith)
    rw [show s₀.im = t₀ by simp [s₀], abs_of_pos (by linarith)] at h1
    exact h1.trans <| (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hF_re_ge : (3 / 4 : ℝ) * L ≤ F.re := by
    have h1 : |F.re - L| ≤ 1 / 4 := by
      simpa [sub_re, ofReal_re] using (Complex.abs_re_le_norm (F - (L : ℂ))).trans hF_dist
    linarith [(abs_le.mp h1).1]
  have hF_norm_ge : (3 / 4 : ℝ) * L ≤ ‖F‖ := hF_re_ge.trans (Complex.re_le_norm F)
  have hF_norm_le : ‖F‖ ≤ (5 / 4 : ℝ) * L := by
    have h1 := norm_sub_norm_le F (L : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hL_pos.le] at h1
    linarith
  have hF_ne : F ≠ 0 := norm_pos_iff.mp (by linarith)
  have hFinv_re : (12 / 25 : ℝ) / L ≤ (F⁻¹).re := by
    rw [Complex.inv_re, ← Complex.sq_norm]
    have hsq : ‖F‖ ^ 2 ≤ ((5 / 4 : ℝ) * L) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg F) hF_norm_le 2
    calc (12 / 25 : ℝ) / L = ((3 / 4 : ℝ) * L) / ((5 / 4 : ℝ) * L) ^ 2 := by
          field_simp [hL_pos.ne']; ring
      _ ≤ F.re / ‖F‖ ^ 2 :=
          div_le_div₀ (by linarith) hF_re_ge (sq_pos_of_pos (by linarith)) hsq
  have hFinv_norm : ‖F⁻¹‖ ≤ (4 / 3 : ℝ) / L := by
    rw [norm_inv]
    calc ‖F‖⁻¹ ≤ ((3 / 4 : ℝ) * L)⁻¹ := inv_anti₀ (by positivity) hF_norm_ge
      _ = (4 / 3 : ℝ) / L := by field_simp [hL_pos.ne']
  set w₀ : ℂ := 1 + F⁻¹
  set r : ℝ := 1 / (4 * L)
  have hr_pos : 0 < r := by positivity
  have hcb_props : ∀ w ∈ closedBall w₀ r, σ < w.re ∧ w ∈ K ∧ w ≠ 1 := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre_diff : |w.re - w₀.re| ≤ r := by
      simpa [sub_re] using (Complex.abs_re_le_norm (w - w₀)).trans hw
    have him_diff : |w.im - w₀.im| ≤ r := by
      simpa [sub_im] using (Complex.abs_im_le_norm (w - w₀)).trans hw
    have hw₀_re : w₀.re = 1 + (F⁻¹).re := by simp [w₀]
    have hw₀_re_le : w₀.re ≤ 1 + (4 / 3 : ℝ) / L := by
      rw [hw₀_re]; linarith [Complex.re_le_norm F⁻¹]
    have hw₀_im_abs : |w₀.im| ≤ (4 / 3 : ℝ) / L := by
      simpa [w₀] using (Complex.abs_im_le_norm F⁻¹).trans hFinv_norm
    have hre_gt_σ : σ < w.re := by
      have hlo := (abs_le.mp hre_diff).1
      have hgap : (1 / 8 : ℝ) / L < (12 / 25 : ℝ) / L - (1 / 4 : ℝ) / L := by
        have hpos_inv : 0 < 1 / L := one_div_pos.mpr hL_pos
        linarith [(by ring : (12 / 25 : ℝ) / L - (1 / 4 : ℝ) / L = (23 / 100 : ℝ) * (1 / L)),
          (by ring : (1 / 8 : ℝ) / L = (1 / 8 : ℝ) * (1 / L))]
      have hr_eq : r = (1 / 4 : ℝ) / L := by dsimp only [r]; ring
      have hσ_eq : σ = 1 + (1 / 8 : ℝ) / L := by dsimp only [σ]; ring
      linarith
    have hw_re_le2 : w.re ≤ 2 := by
      have hhi := (abs_le.mp hre_diff).2
      have hsmall : (4 / 3 : ℝ) / L + r ≤ 1 := by
        rw [show (4 / 3 : ℝ) / L + r = (19 / 12 : ℝ) / L by dsimp only [r]; ring]
        exact (div_le_one hL_pos).mpr (by linarith)
      linarith
    have hw_im_abs : |w.im| ≤ 1 := by
      have hsmall : (4 / 3 : ℝ) / L + r ≤ 1 := by
        rw [show (4 / 3 : ℝ) / L + r = (19 / 12 : ℝ) / L by dsimp only [r]; ring]
        exact (div_le_one hL_pos).mpr (by linarith)
      have htri : |w.im| ≤ |w.im - w₀.im| + |w₀.im| := by
        simpa [sub_add_cancel] using abs_add_le (w.im - w₀.im) w₀.im
      linarith
    refine ⟨hre_gt_σ, ⟨⟨by linarith, hw_re_le2⟩, abs_le.mp hw_im_abs⟩, fun h1 ↦ ?_⟩
    rw [h1, one_re] at hre_gt_σ; linarith
  set g : ℂ → ℂ := fun w ↦ F + logDeriv riemannZeta w
  have hg_an : AnalyticOnNhd ℂ g {w : ℂ | σ < w.re} := fun w hw ↦
    analyticAt_const.add (analyticOnNhd_logDeriv_riemannZeta_re_gt_one w (hσ_gt1.trans hw))
  have hex_zero : ∃ z₀ ∈ closedBall w₀ r, g z₀ = 0 := by
    by_contra hno
    push Not at hno
    have hdiff_inv : DiffContOnCl ℂ (fun w ↦ (g w)⁻¹) (ball w₀ r) := by
      refine (DifferentiableOn.diffContOnCl fun w hw ↦ ?_)
      rw [closure_ball w₀ hr_pos.ne'] at hw
      exact ((hg_an w (hcb_props w hw).1).differentiableAt.inv (hno w hw)).differentiableWithinAt
    have hfront : ∀ w ∈ frontier (ball w₀ r), ‖(g w)⁻¹‖ ≤ (2 * M)⁻¹ := fun w hw ↦ by
      have hsph : w ∈ sphere w₀ r := frontier_ball_subset_sphere hw
      have hcb := hcb_props w (sphere_subset_closedBall hsph)
      have hw_dist : ‖w - w₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hsph
      have hw1_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hcb.2.2
      have hw1_le : ‖w - 1‖ ≤ 2 / L := by
        calc ‖w - 1‖ = ‖(w - w₀) + F⁻¹‖ := by congr 1; dsimp [w₀]; ring
          _ ≤ ‖w - w₀‖ + ‖F⁻¹‖ := norm_add_le _ _
          _ ≤ r + (4 / 3 : ℝ) / L := by rw [hw_dist]; linarith
          _ = (19 / 12 : ℝ) / L := by dsimp only [r]; ring
          _ ≤ 2 / L := div_le_div_of_nonneg_right (by norm_num) hL_pos.le
      have hmain_ge : (3 / 32 : ℝ) * L ≤ ‖F - (w - 1)⁻¹‖ := by
        have halg : F - (w - 1)⁻¹ = F * (w - w₀) / (w - 1) := by
          dsimp only [w₀]; field_simp [hF_ne, hw1_ne]; ring
        rw [halg, norm_div, norm_mul, hw_dist]
        calc (3 / 32 : ℝ) * L = ((3 / 4 : ℝ) * L * r) / (2 / L) := by
              dsimp only [r]; field_simp [hL_pos.ne']; ring
          _ ≤ (‖F‖ * r) / ‖w - 1‖ := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hF_norm_ge hr_pos.le)
              (norm_pos_iff.mpr hw1_ne) hw1_le
      have hg_ge : 2 * M ≤ ‖g w‖ := by
        have htri := norm_sub_norm_le (F - (w - 1)⁻¹) (-(logDeriv riemannZeta w + (w - 1)⁻¹))
        rw [norm_neg, show F - (w - 1)⁻¹ - -(logDeriv riemannZeta w + (w - 1)⁻¹) = g w by
          dsimp only [g]; ring] at htri
        linarith [hK_bd w hcb.2.1 hcb.2.2]
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hg_ge
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_inv hfront
      (subset_closure (mem_ball_self hr_pos))
    have hgw₀_le : ‖g w₀‖ ≤ M := by
      have hcb₀ := hcb_props w₀ (mem_closedBall_self hr_pos.le)
      have hrew : g w₀ = logDeriv riemannZeta w₀ + (w₀ - 1)⁻¹ := by
        dsimp only [g, w₀]; rw [add_sub_cancel_left, inv_inv, add_comm]
      rw [hrew]; exact hK_bd w₀ hcb₀.2.1 hcb₀.2.2
    have hgw₀_pos : 0 < ‖g w₀‖ := norm_pos_iff.mpr (hno w₀ (mem_closedBall_self hr_pos.le))
    rw [norm_inv] at hmax
    have h2M_le : 2 * M ≤ ‖g w₀‖ := (inv_le_inv₀ hgw₀_pos (by positivity)).mp hmax
    linarith
  obtain ⟨z₀, hz₀_cb, hgz₀⟩ := hex_zero
  have habsc : TauCeti.LSeries.abscissaOfConv (dirichletCoeff F) ≤ (σ : EReal) := by
    simpa [s₀] using hconv.abscissaOfConv_le
  have hord_an : AnalyticOnNhd ℂ (LSeries.orderedSum (dirichletCoeff F)) {w : ℂ | σ < w.re} :=
    (LSeries.analyticOnNhd_orderedSum (dirichletCoeff F)).mono fun w hw ↦
      habsc.trans_lt (by exact_mod_cast hw)
  set q : ℂ → ℂ := fun w ↦ LSeries.orderedSum (dirichletCoeff F) w - logDeriv riemannZeta w
  have hq_an : AnalyticOnNhd ℂ q {w : ℂ | σ < w.re} := fun w hw ↦
    (hord_an w hw).sub (analyticOnNhd_logDeriv_riemannZeta_re_gt_one w (hσ_gt1.trans hw))
  set B₂ : ℝ := (-logDeriv riemannZeta (2 : ℂ)).re
  have hB₂_nn : 0 ≤ B₂ := by
    dsimp only [B₂]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      neg_logDeriv_riemannZeta_ofReal_re (by norm_num : (1 : ℝ) < 2)]
    exact tsum_nonneg fun n ↦
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  set σ₁ : ℝ := max (σ + 1) (2 + Real.log ((B₂ + 1) / ‖F‖) / Real.log 2 + 1)
  have hσ₁_gt : σ < σ₁ := by
    linarith [le_max_left (σ + 1) (2 + Real.log ((B₂ + 1) / ‖F‖) / Real.log 2 + 1)]
  have hbig_lt : ∀ w : ℂ, σ₁ < w.re → (-logDeriv riemannZeta (w.re : ℂ)).re < ‖F‖ := fun w hw ↦ by
    have hw2 : 2 ≤ w.re := by
      have h1 : σ + 1 ≤ σ₁ := le_max_left _ _; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_gt : Real.log ((B₂ + 1) / ‖F‖) < (w.re - 2) * Real.log 2 := by
      have h1 : 2 + Real.log ((B₂ + 1) / ‖F‖) / Real.log 2 + 1 ≤ σ₁ := le_max_right _ _
      have h2 : Real.log ((B₂ + 1) / ‖F‖) / Real.log 2 < w.re - 2 := by linarith
      exact (div_lt_iff₀ hlog2_pos).mp h2
    have hpow_gt : (B₂ + 1) / ‖F‖ < (2 : ℝ) ^ (w.re - 2) := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      exact (Real.exp_log (by positivity)).symm.trans_lt (Real.exp_lt_exp.mpr hexp_gt)
    have hinv_lt : (2 : ℝ) ^ (-(w.re - 2)) < ‖F‖ / (B₂ + 1) := by
      rw [Real.rpow_neg zero_le_two]
      calc ((2 : ℝ) ^ (w.re - 2))⁻¹ < ((B₂ + 1) / ‖F‖)⁻¹ :=
            inv_strictAnti₀ (by positivity) hpow_gt
        _ = ‖F‖ / (B₂ + 1) := inv_div _ _
    calc (-logDeriv riemannZeta (w.re : ℂ)).re
        ≤ (2 : ℝ) ^ (-(w.re - 2)) * B₂ := neg_logDeriv_riemannZeta_ofReal_re_le_two_pow hw2
      _ ≤ (2 : ℝ) ^ (-(w.re - 2)) * (B₂ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two _)
      _ < (‖F‖ / (B₂ + 1)) * (B₂ + 1) :=
          mul_lt_mul_of_pos_right hinv_lt (by positivity)
      _ = ‖F‖ := div_mul_cancel₀ _ (by positivity)
  have hde_big : ∀ w : ℂ, σ₁ < w.re → deriv g w = g w * q w := fun w hw ↦ by
    have hw_gt1 : 1 < w.re := by linarith
    have hlt := hbig_lt w hw
    have hnorm_lt : ‖logDeriv riemannZeta w‖ < ‖F‖ :=
      (norm_logDeriv_riemannZeta_le_neg_re hw_gt1).trans_lt hlt
    have hg_ne : g w ≠ 0 := by
      intro h0
      have h1 : F = -logDeriv riemannZeta w := eq_neg_of_add_eq_zero_left h0
      rw [h1, norm_neg] at hnorm_lt
      exact lt_irrefl _ hnorm_lt
    have hord_eq : LSeries.orderedSum (dirichletCoeff F) w =
        logDeriv riemannZeta w + deriv (logDeriv riemannZeta) w / g w := by
      rw [(LSeriesSummable_dirichletCoeff hw_gt1 hlt).orderedSum_eq_LSeries,
        LSeries_dirichletCoeff hw_gt1 hlt, deriv_deriv_riemannZeta_add_mul_div hw_gt1 hnorm_lt]
    have hdg : deriv g w = deriv (logDeriv riemannZeta) w := by
      change deriv (fun z ↦ F + logDeriv riemannZeta z) w = _
      exact deriv_const_add F
    dsimp only [q]
    rw [hord_eq, add_sub_cancel_left, hdg, mul_div_cancel₀ _ hg_ne]
  have hde_all : ∀ w ∈ {z : ℂ | σ < z.re}, deriv g w = g w * q w := by
    set w₁ : ℂ := ((σ₁ + 1 : ℝ) : ℂ)
    have hev : deriv g =ᶠ[𝓝 w₁] fun w ↦ g w * q w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp [w₁] : σ₁ < w₁.re)] with w hw
      exact hde_big w hw
    exact fun w hw ↦ hg_an.deriv.eqOn_of_preconnected_of_eventuallyEq
      (hg_an.mul hq_an) (convex_halfSpace_re_gt σ).isPreconnected
      (by simp [w₁]; linarith) hev hw
  set w₁ : ℂ := ((σ₁ + 1 : ℝ) : ℂ)
  have hgw₁ : g w₁ ≠ 0 := by
    have hlt := (norm_logDeriv_riemannZeta_le_neg_re (by simp [w₁]; linarith)).trans_lt
      (hbig_lt w₁ (by simp [w₁]))
    intro h0
    have h1 : F = -logDeriv riemannZeta w₁ := eq_neg_of_add_eq_zero_left h0
    rw [h1, norm_neg] at hlt
    exact lt_irrefl _ hlt
  exact not_exists_zero_of_deriv_eq_mul (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt σ).isPreconnected hg_an hq_an hde_all
    (by simp [w₁]; linarith) hgw₁ (hcb_props z₀ hz₀_cb).1 hgz₀

/-- **Erratum counterexample (absolute convergence failure)**: there exists `s : ℂ` satisfying
`1 < s.re` and `100 ≤ s.im` for which `dirichletCoeff (fAux s)` is not `LSeriesSummable` at `s`. -/
theorem exists_not_LSeriesSummable_dirichletCoeff_fAux :
    ∃ s : ℂ, 1 < s.re ∧ 100 ≤ s.im ∧ ¬ LSeriesSummable (dirichletCoeff (fAux s)) s := by
  obtain ⟨s, hre, him, hnot⟩ := exists_not_LSeriesConverges_dirichletCoeff_fAux
  exact ⟨s, hre, him, fun hsum ↦ hnot hsum.LSeriesConverges⟩

/-! ### Section 2: Unconditional Half-Plane Bounds on `fAux` and `logDeriv riemannZeta + fAux` -/

private lemma Gammaℝ_ne_zero_of_im_ne_zero' {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hs (by rw [hn]; simp)

private lemma analyticAt_digamma_of_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ Complex.digamma z :=
  (TauCeti.analyticOnNhd_logGamma.deriv z hz).congr <| by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw; exact TauCeti.deriv_logGamma hw

private lemma abs_arg_le_three_pi_div_four {z : ℂ} (hre : -z.re ≤ |z.im|) (him : z.im ≠ 0) :
    |z.arg| ≤ Real.pi - Real.pi / 4 := by
  have hz0 : z ≠ 0 := fun h ↦ him (by simp [h])
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rcases le_or_gt 0 z.re with hre0 | hre0
  · exact (Complex.abs_arg_le_pi_div_two_iff.mpr hre0).trans (by linarith [Real.pi_pos])
  · have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq : (-z.re) ^ 2 ≤ (Real.sqrt 2 / 2 * ‖z‖) ^ 2 := by
      have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
      rw [mul_pow, h2, hnorm_sq]
      nlinarith [sq_abs z.im, abs_nonneg z.im]
    have hle_norm : -z.re ≤ Real.cos (Real.pi / 4) * ‖z‖ := by
      rw [Real.cos_pi_div_four]
      have h1 : 0 ≤ -z.re := by linarith
      have h2 : 0 ≤ Real.sqrt 2 / 2 * ‖z‖ := by positivity
      nlinarith [sq_nonneg ((-z.re) - Real.sqrt 2 / 2 * ‖z‖)]
    have hcos_le : Real.cos (Real.pi - Real.pi / 4) ≤ Real.cos |z.arg| := by
      rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hz0, le_div_iff₀ hnorm_pos]; linarith
    by_contra hgt
    push Not at hgt
    linarith [Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hgt]

private lemma norm_digamma_sub_log_le_of_quarter {z : ℂ} (hre : -z.re ≤ |z.im|)
    (him : z.im ≠ 0) :
    ‖Complex.digamma z - Complex.log z‖ ≤ 60 / ‖z‖ := by
  have h1 := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos]) (abs_arg_le_three_pi_div_four hre him)
  refine h1.trans (div_le_div_of_nonneg_right ?_ (norm_nonneg z))
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1sub : (1 / 4 : ℝ) ≤ 1 - Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; linarith
  have hinv : 4 / (1 - Real.cos (Real.pi / 4)) ^ 2 ≤ 64 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith
  have h1sub' : (1 / 4 : ℝ) ^ 2 ≤ (1 - Real.cos (Real.pi / 4)) ^ 2 := by nlinarith
  -- Tighten slightly: √2 ≤ 1.42 gives 1 - cos(π/4) ≥ 0.29, 4 / 0.29^2 < 48 < 59
  have hsqrt' : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h29 : (29 / 100 : ℝ) ≤ 1 - Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; linarith
  have hinv' : 4 / (1 - Real.cos (Real.pi / 4)) ^ 2 ≤ 59 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith
  linarith

private lemma norm_deriv_digamma_le_of_re_pos {z : ℂ} (hre : 0 < z.re) (him : 4 ≤ z.im) :
    ‖deriv Complex.digamma z‖ ≤ 321 / z.im := by
  set r : ℝ := z.im / 4
  have hr_pos : 0 < r := by positivity
  set g : ℂ → ℂ := fun w ↦ Complex.digamma w - Complex.log w
  have hslit_cl : ∀ w ∈ closedBall z r, w ∈ slitPlane := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    have him_diff : |w.im - z.im| ≤ r := by
      simpa [sub_im] using (Complex.abs_im_le_norm (w - z)).trans hw
    exact Complex.mem_slitPlane_iff.mpr
      (Or.inr (ne_of_gt (by dsimp only [r] at him_diff; linarith [(abs_le.mp him_diff).1])))
  have hdiff : DiffContOnCl ℂ g (ball z r) := DifferentiableOn.diffContOnCl fun w hw ↦ by
    have hsl := hslit_cl w (closure_ball z hr_pos.ne' ▸ hw)
    exact ((analyticAt_digamma_of_slitPlane hsl).differentiableAt.sub
      (Complex.differentiableAt_log hsl)).differentiableWithinAt
  have hsphere : ∀ w ∈ sphere z r, ‖g w‖ ≤ 80 / z.im := fun w hw ↦ by
    rw [mem_sphere_iff_norm] at hw
    have hre_diff : |w.re - z.re| ≤ r := by
      simpa [sub_re] using (Complex.abs_re_le_norm (w - z)).trans hw.le
    have him_diff : |w.im - z.im| ≤ r := by
      simpa [sub_im] using (Complex.abs_im_le_norm (w - z)).trans hw.le
    dsimp only [r] at hre_diff him_diff
    have hw_im_ge : (3 / 4 : ℝ) * z.im ≤ w.im := by linarith [(abs_le.mp him_diff).1]
    have hw_norm_ge : (3 / 4 : ℝ) * z.im ≤ ‖w‖ := by
      have h1 := Complex.abs_im_le_norm w
      rw [abs_of_pos (by linarith)] at h1; linarith
    have hre_cond : -w.re ≤ |w.im| := by
      rw [abs_of_pos (by linarith)]
      linarith [(abs_le.mp hre_diff).1]
    exact (norm_digamma_sub_log_le_of_quarter hre_cond (by linarith)).trans <|
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hw_norm_ge).trans_eq (by ring)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff hsphere
  have hdg_le : ‖deriv g z‖ ≤ 320 / z.im := by
    refine hcauchy.trans ?_
    rw [show 80 / z.im / r = 320 / z.im ^ 2 by
      dsimp only [r]; field_simp [show z.im ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
  have hz_slit := hslit_cl z (mem_closedBall_self hr_pos.le)
  have hdg_eq : deriv g z = deriv Complex.digamma z - z⁻¹ :=
    ((analyticAt_digamma_of_slitPlane hz_slit).differentiableAt.hasDerivAt.fun_sub
      (Complex.hasDerivAt_log hz_slit)).deriv
  have hinv_le : ‖z⁻¹‖ ≤ 1 / z.im := by
    rw [norm_inv, one_div]
    exact inv_anti₀ (by linarith)
      (by simpa [abs_of_pos (by linarith : 0 < z.im)] using Complex.abs_im_le_norm z)
  rw [show deriv Complex.digamma z = deriv g z + z⁻¹ by rw [hdg_eq]; ring]
  exact (norm_add_le _ _).trans ((add_le_add hdg_le hinv_le).trans_eq (by ring))

private lemma norm_sin_ge_quarter_exp_im {z : ℂ} (hz : 1 ≤ z.im) :
    (1 / 4 : ℝ) * Real.exp z.im ≤ ‖Complex.sin z‖ := by
  have hn1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have hn2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hratio : Real.exp (-z.im) ≤ (1 / 2) * Real.exp z.im := by
    have h2 : (2 : ℝ) ≤ Real.exp (2 * z.im) :=
      (by linarith : (2 : ℝ) ≤ 2 * z.im + 1).trans (Real.add_one_le_exp (2 * z.im))
    linarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-z.im)).le,
      show Real.exp (2 * z.im) * Real.exp (-z.im) = Real.exp z.im by
        rw [← Real.exp_add]; ring_nf]
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hsub := norm_sub_norm_le (Complex.exp (-z * I)) (Complex.exp (z * I))
  rw [hn1, hn2] at hsub
  linarith

private lemma norm_cot_le_three_of_im_ge' {z : ℂ} (hz : 1 ≤ z.im) : ‖Complex.cot z‖ ≤ 3 := by
  have hn1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have hn2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hcos : ‖Complex.cos z‖ ≤ Real.exp z.im := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have hle : Real.exp (-z.im) ≤ Real.exp z.im := Real.exp_le_exp.mpr (by linarith)
    linarith [norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I)), hn1, hn2]
  have hratio : Real.exp (-z.im) ≤ (1 / 3) * Real.exp z.im := by
    have h3 : (3 : ℝ) ≤ Real.exp (2 * z.im) :=
      (by linarith : (3 : ℝ) ≤ 2 * z.im + 1).trans (Real.add_one_le_exp (2 * z.im))
    linarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-z.im)).le,
      show Real.exp (2 * z.im) * Real.exp (-z.im) = Real.exp z.im by
        rw [← Real.exp_add]; ring_nf]
  have hsin' : (1 / 3 : ℝ) * Real.exp z.im ≤ ‖Complex.sin z‖ := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hsub := norm_sub_norm_le (Complex.exp (-z * I)) (Complex.exp (z * I))
    rw [hn1, hn2] at hsub
    linarith
  rw [Complex.cot, norm_div]
  exact (div_le_div₀ (Real.exp_pos _).le hcos (by positivity) hsin').trans_eq
    (by field_simp [(Real.exp_pos z.im).ne'])

private lemma fAux_eq_digamma_add_cot {s : ℂ} (him : 0 < s.im) :
    fAux s = (1 / 4 : ℂ) * Complex.digamma ((1 + s) / 2) +
      (1 / 4 : ℂ) * Complex.digamma (s / 2) +
      ((Real.pi : ℂ) / 4) * Complex.cot ((Real.pi : ℂ) * ((1 + s) / 2)) -
      (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) := by
  have hGs := Gammaℝ_ne_zero_of_im_ne_zero' him.ne'
  have hG1s := Gammaℝ_ne_zero_of_im_ne_zero' (s := 1 - s) (by simp; linarith)
  have hrefl : Complex.digamma ((1 - s) / 2) = Complex.digamma ((1 + s) / 2) +
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((1 + s) / 2)) := by
    rw [show (1 - s) / 2 = 1 - (1 + s) / 2 by ring]
    exact Complex.digamma_one_sub fun n hn ↦ by
      have := congrArg Complex.im hn; simp at this; linarith
  rw [fAux_def, logDeriv_chi_eq_digamma hGs hG1s, hrefl]; ring

private lemma exists_norm_deriv_fAux_le_of_re_pos :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 < s.re → 10 ≤ s.im → ‖deriv fAux s‖ ≤ C / s.im := by
  refine ⟨161 + 2 * Real.pi ^ 2, by positivity, fun s hre him ↦ ?_⟩
  have hfev : fAux =ᶠ[𝓝 s] fun z : ℂ ↦
      (1 / 4 : ℂ) * Complex.digamma ((1 + z) / 2) +
        (1 / 4 : ℂ) * Complex.digamma (z / 2) +
        ((Real.pi : ℂ) / 4) * Complex.cot ((Real.pi : ℂ) * ((1 + z) / 2)) -
        (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by linarith : (0 : ℝ) < s.im)] with z hz
    exact fAux_eq_digamma_add_cot hz
  have hs1 : (1 + s) / 2 ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hs2 : s / 2 ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hd1 : HasDerivAt (fun z : ℂ ↦ Complex.digamma ((1 + z) / 2))
      (deriv Complex.digamma ((1 + s) / 2) * (1 / 2 : ℂ)) s :=
    (analyticAt_digamma_of_slitPlane hs1).differentiableAt.hasDerivAt.comp s
      (by simpa using ((hasDerivAt_id' s).const_add (1 : ℂ)).div_const 2)
  have hd2 : HasDerivAt (fun z : ℂ ↦ Complex.digamma (z / 2))
      (deriv Complex.digamma (s / 2) * (1 / 2 : ℂ)) s :=
    (analyticAt_digamma_of_slitPlane hs2).differentiableAt.hasDerivAt.comp s
      (by simpa using (hasDerivAt_id' s).div_const 2)
  set w : ℂ := (Real.pi : ℂ) * ((1 + s) / 2)
  have hw_im : w.im = Real.pi * s.im / 2 := by
    simp [w, Complex.mul_im]; ring
  have hw_im_ge : 1 ≤ w.im := by rw [hw_im]; nlinarith [Real.pi_gt_three]
  have hsin_ge := norm_sin_ge_quarter_exp_im hw_im_ge
  have hsin_ne : Complex.sin w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsin_ge)
  have hdcot_at : HasDerivAt Complex.cot (-(Complex.sin w ^ 2)⁻¹) w := by
    have h1 := (Complex.hasDerivAt_cos w).fun_div (Complex.hasDerivAt_sin w) hsin_ne
    refine h1.congr_deriv ?_
    have hsc := Complex.sin_sq_add_cos_sq w
    field_simp [hsin_ne]
    linear_combination -hsc
  have hdcot : HasDerivAt (fun z : ℂ ↦ Complex.cot ((Real.pi : ℂ) * ((1 + z) / 2)))
      (-(Complex.sin w ^ 2)⁻¹ * ((Real.pi : ℂ) / 2)) s := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * ((1 + z) / 2)) ((Real.pi : ℂ) / 2) s := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id' s).const_add (1 : ℂ)).div_const 2).const_mul (Real.pi : ℂ)
    exact hdcot_at.comp s hlin
  have hderiv_eq : deriv fAux s =
      (1 / 8 : ℂ) * deriv Complex.digamma ((1 + s) / 2) +
        (1 / 8 : ℂ) * deriv Complex.digamma (s / 2) -
        ((Real.pi : ℂ) ^ 2 / 8) * (Complex.sin w ^ 2)⁻¹ := by
    rw [hfev.deriv_eq,
      ((((hd1.const_mul (1 / 4 : ℂ)).fun_add (hd2.const_mul (1 / 4 : ℂ))).fun_add
        (hdcot.const_mul ((Real.pi : ℂ) / 4))).sub_const _).deriv]
    ring
  have hbd1 : ‖(1 / 8 : ℂ) * deriv Complex.digamma ((1 + s) / 2)‖ ≤ (321 / 4 : ℝ) / s.im := by
    rw [norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
    have h := norm_deriv_digamma_le_of_re_pos (z := (1 + s) / 2)
      (by simp; linarith) (by simp; linarith)
    simp only [div_ofNat_im, add_im, one_im, zero_add] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  have hbd2 : ‖(1 / 8 : ℂ) * deriv Complex.digamma (s / 2)‖ ≤ (321 / 4 : ℝ) / s.im := by
    rw [norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
    have h := norm_deriv_digamma_le_of_re_pos (z := s / 2) (by simp; linarith) (by simp; linarith)
    simp only [div_ofNat_im] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  have hbd3 : ‖((Real.pi : ℂ) ^ 2 / 8) * (Complex.sin w ^ 2)⁻¹‖ ≤ (2 * Real.pi ^ 2) / s.im := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show ‖(8 : ℂ)‖ = 8 by norm_num, norm_inv, norm_pow]
    have hsin_sq : (1 / 16 : ℝ) * Real.exp (2 * w.im) ≤ ‖Complex.sin w‖ ^ 2 := by
      calc (1 / 16 : ℝ) * Real.exp (2 * w.im)
          = ((1 / 4 : ℝ) * Real.exp w.im) ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ ≤ ‖Complex.sin w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hsin_ge 2
    have hexp_ge : s.im ≤ Real.exp (2 * w.im) := by
      have h1 : s.im ≤ 2 * w.im + 1 := by rw [hw_im]; nlinarith [Real.pi_gt_three]
      exact h1.trans (Real.add_one_le_exp _)
    have hinv_le : (‖Complex.sin w‖ ^ 2)⁻¹ ≤ 16 / s.im := by
      calc (‖Complex.sin w‖ ^ 2)⁻¹ ≤ ((1 / 16 : ℝ) * Real.exp (2 * w.im))⁻¹ :=
            inv_anti₀ (by positivity) hsin_sq
        _ = 16 / Real.exp (2 * w.im) := by field_simp [(Real.exp_pos _).ne']
        _ ≤ 16 / s.im := div_le_div_of_nonneg_left (by norm_num) (by linarith) hexp_ge
    exact (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq (by ring)
  rw [hderiv_eq]
  calc ‖(1 / 8 : ℂ) * deriv Complex.digamma ((1 + s) / 2) +
          (1 / 8 : ℂ) * deriv Complex.digamma (s / 2) -
          ((Real.pi : ℂ) ^ 2 / 8) * (Complex.sin w ^ 2)⁻¹‖
      ≤ ‖(1 / 8 : ℂ) * deriv Complex.digamma ((1 + s) / 2) +
          (1 / 8 : ℂ) * deriv Complex.digamma (s / 2)‖ +
          ‖((Real.pi : ℂ) ^ 2 / 8) * (Complex.sin w ^ 2)⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖(1 / 8 : ℂ) * deriv Complex.digamma ((1 + s) / 2)‖ +
          ‖(1 / 8 : ℂ) * deriv Complex.digamma (s / 2)‖ +
          ‖((Real.pi : ℂ) ^ 2 / 8) * (Complex.sin w ^ 2)⁻¹‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (321 / 4 : ℝ) / s.im + (321 / 4 : ℝ) / s.im + (2 * Real.pi ^ 2) / s.im := by linarith
    _ ≤ (161 + 2 * Real.pi ^ 2) / s.im := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)

private lemma exists_re_fAux_ge_quarter_log :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ s : ℂ, 0 < s.re → T₀ ≤ s.im →
      (1 / 4 : ℝ) * Real.log s.im ≤ (fAux s).re := by
  refine ⟨Real.exp 20, by
    have h1 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
            pow_le_pow_left₀ zero_le_two (by linarith [Real.exp_one_gt_d9]) 20
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num], fun s hre him ↦ ?_⟩
  have ht100 : 100 ≤ s.im := by
    have h1 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
            pow_le_pow_left₀ zero_le_two (by linarith [Real.exp_one_gt_d9]) 20
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  have ht0 : 0 < s.im := by linarith
  have hlog_ge20 : 20 ≤ Real.log s.im :=
    (Real.log_exp 20).symm.trans_le (Real.log_le_log (Real.exp_pos 20) him)
  have hdig_ge : ∀ z : ℂ, 0 < z.re → s.im / 2 ≤ z.im →
      Real.log (s.im / 2) - 10 / s.im ≤ (Complex.digamma z).re := fun z hzr hzi ↦ by
    have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 2) (by positivity)
      (by linarith [Real.pi_pos]) (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
                                      exact Complex.abs_arg_le_pi_div_two_iff.mpr hzr.le)
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hbd
    have hnorm : s.im / 2 ≤ ‖z‖ := by
      have h1 := Complex.abs_im_le_norm z; rw [abs_of_pos (by linarith)] at h1; linarith
    have hre_diff : |(Complex.digamma z).re - (Complex.log z).re| ≤ 10 / s.im := by
      simpa [sub_re] using (Complex.abs_re_le_norm (Complex.digamma z - Complex.log z)).trans <|
        hbd.trans ((div_le_div_of_nonneg_left (by norm_num) (by linarith) hnorm).trans_eq
          (by ring : (1 + 4) / (s.im / 2) = 10 / s.im))
    linarith [(abs_le.mp hre_diff).1,
      (by rw [Complex.log_re]; exact Real.log_le_log (by linarith) hnorm :
        Real.log (s.im / 2) ≤ (Complex.log z).re)]
  have hd1 := hdig_ge ((1 + s) / 2) (by simp; linarith) (by simp)
  have hd2 := hdig_ge (s / 2) (by simp; linarith) (by simp)
  have hcot_re : -3 ≤ (Complex.cot ((Real.pi : ℂ) * ((1 + s) / 2))).re := by
    have hcot := norm_cot_le_three_of_im_ge' (z := (Real.pi : ℂ) * ((1 + s) / 2)) (by
      simp only [mul_im, ofReal_re, ofReal_im, div_ofNat_im, add_im, one_im, zero_add,
        zero_mul, add_zero]; nlinarith [Real.pi_gt_three])
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hcot)).1]
  have hf_re : (fAux s).re =
      (1 / 4 : ℝ) * (Complex.digamma ((1 + s) / 2)).re +
        (1 / 4 : ℝ) * (Complex.digamma (s / 2)).re +
        (Real.pi / 4) * (Complex.cot ((Real.pi : ℂ) * ((1 + s) / 2))).re -
        (1 / 2 : ℝ) * Real.log Real.pi := by
    have h := congrArg Complex.re (fAux_eq_digamma_add_cot ht0)
    simpa only [sub_re, add_re, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, ofReal_re] using h
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_pi : Real.log Real.pi ≤ 2 := by
    have h4 : Real.pi ≤ Real.exp 2 := by
      have : (4 : ℝ) ≤ (Real.exp 1) ^ 2 :=
        (by norm_num : (4 : ℝ) ≤ (2.71 : ℝ) ^ 2).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2)
      rw [← Real.exp_nat_mul] at this; norm_num at this; linarith [Real.pi_lt_four]
    exact (Real.log_le_log Real.pi_pos h4).trans_eq (Real.log_exp 2)
  have hlog_half : Real.log s.im - 1 ≤ Real.log (s.im / 2) := by
    rw [Real.log_div ht0.ne' two_ne_zero]; linarith
  have h5 : 5 / s.im ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht0 (by norm_num)]; linarith
  have hcot4 : -3 ≤ (Real.pi / 4) * (Complex.cot ((Real.pi : ℂ) * ((1 + s) / 2))).re := by
    nlinarith [Real.pi_lt_four, Real.pi_pos, hcot_re]
  have h1 : Real.log s.im - 1 - 10 / s.im ≤ (Complex.digamma ((1 + s) / 2)).re := by linarith
  have h2 : Real.log s.im - 1 - 10 / s.im ≤ (Complex.digamma (s / 2)).re := by linarith
  have h3 : (1 / 4 : ℝ) * (10 / s.im) + (1 / 4 : ℝ) * (10 / s.im) = 5 / s.im := by ring
  calc (1 / 4 : ℝ) * Real.log s.im
      ≤ (1 / 2 : ℝ) * Real.log s.im - 5 := by linarith
    _ ≤ (1 / 2 : ℝ) * (Real.log s.im - 1) - 1 / 2 - 3 - (1 / 2 : ℝ) * Real.log Real.pi := by
        linarith
    _ ≤ (1 / 4 : ℝ) * (Complex.digamma ((1 + s) / 2)).re +
          (1 / 4 : ℝ) * (Complex.digamma (s / 2)).re +
          (Real.pi / 4) * (Complex.cot ((Real.pi : ℂ) * ((1 + s) / 2))).re -
          (1 / 2 : ℝ) * Real.log Real.pi := by linarith
    _ = (fAux s).re := hf_re.symm

private lemma zetaZeroCount_window_ge {t : ℝ} (ht : Real.exp 10 ≤ t) :
    9 * Real.log t ≤ (Complex.zetaZeroCount (t + 200) : ℝ) -
      (Complex.zetaZeroCount (t - 200) : ℝ) := by
  have he10 : (3000 : ℝ) ≤ Real.exp 10 := by
    calc (3000 : ℝ) ≤ (2.5 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have ht3000 : 3000 ≤ t := he10.trans ht
  have hlog_ge10 : 10 ≤ Real.log t :=
    (Real.log_exp 10).symm.trans_le (Real.log_le_log (Real.exp_pos 10) ht)
  have hb1 := Complex.abs_zetaZeroCount_sub_main_le (T := t + 200) (by linarith)
  have hb2 := Complex.abs_zetaZeroCount_sub_main_le (T := t - 200) (by linarith)
  set A : ℝ := 2 * Real.pi * Real.exp 1
  have hA_pos : 0 < A := by positivity
  have hA_le : A ≤ 24 := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    dsimp only [A]; nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hmain_ge : 25 * Real.log t ≤
      Complex.riemannVonMangoldtMain (t + 200) - Complex.riemannVonMangoldtMain (t - 200) := by
    rw [Complex.riemannVonMangoldtMain_eq, Complex.riemannVonMangoldtMain_eq]
    have hlog_mono : Real.log ((t - 200) / A) ≤ Real.log ((t + 200) / A) :=
      Real.log_le_log (div_pos (by linarith) hA_pos)
        (div_le_div_of_nonneg_right (by linarith) hA_pos.le)
    have hdiff_ge : (200 / Real.pi) * Real.log ((t - 200) / A) ≤
        ((t + 200) / (2 * Real.pi)) * Real.log ((t + 200) / A) -
          ((t - 200) / (2 * Real.pi)) * Real.log ((t - 200) / A) := by
      have h1 : 0 ≤ ((t + 200) / (2 * Real.pi)) *
          (Real.log ((t + 200) / A) - Real.log ((t - 200) / A)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hlog_mono)
      linarith [show ((t + 200) / (2 * Real.pi)) * Real.log ((t + 200) / A) -
          ((t - 200) / (2 * Real.pi)) * Real.log ((t - 200) / A) =
          (200 / Real.pi) * Real.log ((t - 200) / A) +
            ((t + 200) / (2 * Real.pi)) * (Real.log ((t + 200) / A) - Real.log ((t - 200) / A)) by
        field_simp [Real.pi_ne_zero]; ring]
    have hsqrt_le : Real.sqrt t ≤ (t - 200) / A := by
      rw [le_div_iff₀ hA_pos]
      have hA2 : A ^ 2 ≤ 576 := by nlinarith
      have hsq : (Real.sqrt t * A) ^ 2 ≤ (t - 200) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith [sq_nonneg A]
      nlinarith [Real.sqrt_nonneg t]
    have hlog_half : (1 / 2 : ℝ) * Real.log t ≤ Real.log ((t - 200) / A) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
      rwa [Real.log_sqrt (by linarith), div_eq_inv_mul, ← one_div] at h
    have h50 : (50 : ℝ) ≤ 200 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    have hprod : 25 * Real.log t ≤ (200 / Real.pi) * Real.log ((t - 200) / A) := by
      calc 25 * Real.log t = 50 * ((1 / 2 : ℝ) * Real.log t) := by ring
        _ ≤ (200 / Real.pi) * Real.log ((t - 200) / A) :=
            mul_le_mul h50 hlog_half (by positivity) (by positivity)
    linarith
  have hlog_hi : Real.log (t + 200) ≤ Real.log t + 1 := by
    have h1 : Real.log (t + 200) ≤ Real.log (2 * t) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    linarith [Real.log_two_lt_d9]
  have hlog_lo : Real.log (t - 200) ≤ Real.log t :=
    Real.log_le_log (by linarith) (by linarith)
  linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).2]

private lemma exists_re_logDeriv_riemannZeta_add_fAux_ge :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im →
      c * Real.log s.im ≤ (logDeriv riemannZeta s + fAux s).re := by
  obtain ⟨Tf, hTf_100, hf_ge⟩ := exists_re_fAux_ge_quarter_log
  set M₂ : ℝ := max 0 (-logDeriv riemannZeta (2 : ℂ)).re
  set T₀ : ℝ := max (max Tf (Real.exp 10)) (Real.exp (8 * M₂ + 400000))
  refine ⟨T₀, hTf_100.trans ((le_max_left _ _).trans (le_max_left _ _)),
    1 / 40000, by norm_num, fun s hs him ↦ ?_⟩
  have him_Tf : Tf ≤ s.im := ((le_max_left _ _).trans (le_max_left _ _)).trans him
  have him_e10 : Real.exp 10 ≤ s.im := ((le_max_right _ _).trans (le_max_left _ _)).trans him
  have him_big : Real.exp (8 * M₂ + 400000) ≤ s.im := (le_max_right _ _).trans him
  have hlog_big : 8 * M₂ + 400000 ≤ Real.log s.im :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) him_big)
  have ht100 : 100 ≤ s.im := hTf_100.trans him_Tf
  have ht0 : 0 < s.im := by linarith
  by_cases hs2 : 2 ≤ s.re
  · have hld_le : ‖logDeriv riemannZeta s‖ ≤ M₂ := by
      have h1 := norm_logDeriv_riemannZeta_le_neg_re hs
      have h2 := neg_logDeriv_riemannZeta_ofReal_re_le_of_le (by norm_num : (1 : ℝ) < 2) hs2
      exact (h1.trans (by simpa using h2)).trans (le_max_right 0 _)
    have hre_ld : -M₂ ≤ (logDeriv riemannZeta s).re :=
      by linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hld_le)).1]
    have hre_f := hf_ge s (by linarith) him_Tf
    rw [add_re]
    linarith [show 0 ≤ M₂ from le_max_left _ _]
  · push Not at hs2
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im] at ht0; exact lt_irrefl 0 ht0
    have hGs := Gammaℝ_ne_zero_of_im_ne_zero' ht0.ne'
    have hG1s := Gammaℝ_ne_zero_of_im_ne_zero' (s := 1 - s) (by simp; linarith)
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
    have hξ : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
      Complex.zetaEntireCompletion_ne_zero_of_one_le_re hs.le
    have hid := congrArg Complex.re (Z1_div_riemannZeta_sub_logDeriv_xi hGs hG1s hs1 hζ)
    have hZ1_div : Z1 s / riemannZeta s = logDeriv riemannZeta s + fAux s := by
      rw [Z1_eq_add_fAux, add_div, mul_div_cancel_right₀ _ hζ, ← logDeriv_apply]
    rw [hZ1_div, sub_re] at hid
    -- Step 1: Bound the elementary remainder in `hid` by `100 / s.im`
    have herr_le : |(-s⁻¹ - (s - 1)⁻¹ +
        (1 / 4 : ℂ) * (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2))).re| ≤
        100 / s.im := by
      have hs_inv : ‖s⁻¹‖ ≤ 1 / s.im := by
        rw [norm_inv, one_div]
        exact inv_anti₀ ht0 (by simpa [abs_of_pos ht0] using Complex.abs_im_le_norm s)
      have hs1_inv : ‖(s - 1)⁻¹‖ ≤ 1 / s.im := by
        rw [norm_inv, one_div]
        exact inv_anti₀ ht0 (by simpa [abs_of_pos ht0] using Complex.abs_im_le_norm (s - 1))
      have hd1 := norm_digamma_sub_log_le_of_quarter (z := (1 - s) / 2)
        (by rw [show ((1 - s) / 2).re = (1 - s.re) / 2 by simp,
                show ((1 - s) / 2).im = -(s.im / 2) by simp; ring,
                abs_neg, abs_of_pos (by linarith)]; linarith)
        (by simp; linarith)
      have hd2 := norm_digamma_sub_log_le_of_quarter (z := s / 2)
        (by rw [show (s / 2).re = s.re / 2 by simp, show (s / 2).im = s.im / 2 by simp,
                abs_of_pos (by linarith)]; linarith)
        (by simp; linarith)
      have hn1 : s.im / 2 ≤ ‖(1 - s) / 2‖ := by
        have h := Complex.abs_im_le_norm ((1 - s) / 2)
        rw [show ((1 - s) / 2).im = -(s.im / 2) by simp; ring, abs_neg,
          abs_of_pos (by linarith)] at h; exact h
      have hn2 : s.im / 2 ≤ ‖s / 2‖ := by
        have h := Complex.abs_im_le_norm (s / 2)
        rw [show (s / 2).im = s.im / 2 by simp, abs_of_pos (by linarith)] at h; exact h
      have hd1' : ‖Complex.digamma ((1 - s) / 2) - Complex.log ((1 - s) / 2)‖ ≤ 120 / s.im :=
        hd1.trans ((div_le_div_of_nonneg_left (by norm_num) (by linarith) hn1).trans_eq (by ring))
      have hd2' : ‖Complex.digamma (s / 2) - Complex.log (s / 2)‖ ≤ 120 / s.im :=
        hd2.trans ((div_le_div_of_nonneg_left (by norm_num) (by linarith) hn2).trans_eq (by ring))
      have hlog_re : |(Complex.log ((1 - s) / 2)).re - (Complex.log (s / 2)).re| ≤ 2 / s.im := by
        rw [Complex.log_re, Complex.log_re, ← Real.log_div (by linarith) (by linarith),
          norm_div, norm_div, div_div_div_cancel_right₀ (by norm_num : ‖(2 : ℂ)‖ ≠ 0)]
        have hs_ge : s.im ≤ ‖s‖ := by simpa [abs_of_pos ht0] using Complex.abs_im_le_norm s
        have h1s_ge : s.im ≤ ‖1 - s‖ := by
          have h := Complex.abs_im_le_norm (1 - s)
          rw [show (1 - s).im = -s.im by simp, abs_neg, abs_of_pos ht0] at h; exact h
        have hdiff_n : |‖1 - s‖ - ‖s‖| ≤ 1 := by
          have h1 : ‖1 - s‖ - ‖s‖ ≤ 1 := by
            have := norm_sub_le (1 : ℂ) s; rw [norm_one] at this; linarith
          have h2 : ‖s‖ - ‖1 - s‖ ≤ 1 := by
            have := norm_sub_le (1 : ℂ) (1 - s); rw [sub_sub_cancel, norm_one] at this; linarith
          exact abs_le.mpr ⟨by linarith, h1⟩
        rcases le_total ‖s‖ ‖1 - s‖ with hle | hle
        · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hle))]
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (by linarith : 0 < ‖1 - s‖) (by linarith : 0 < ‖s‖))
          rw [div_sub_one (by linarith)] at h1
          exact h1.trans <| (div_le_div₀ zero_le_one (abs_le.mp hdiff_n).2 ht0 hs_ge).trans
            (div_le_div_of_nonneg_right (by norm_num) ht0.le)
        · rw [show Real.log (‖1 - s‖ / ‖s‖) = -Real.log (‖s‖ / ‖1 - s‖) by
                rw [← Real.log_inv, inv_div],
              abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hle))]
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (by linarith : 0 < ‖s‖) (by linarith : 0 < ‖1 - s‖))
          rw [div_sub_one (by linarith)] at h1
          have hsub : ‖s‖ - ‖1 - s‖ ≤ 1 := by linarith [(abs_le.mp hdiff_n).1]
          exact h1.trans <| (div_le_div₀ zero_le_one hsub ht0 h1s_ge).trans
            (div_le_div_of_nonneg_right (by norm_num) ht0.le)
      have hdig_re : |((1 / 4 : ℂ) *
          (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2))).re| ≤
          61 / s.im := by
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), sub_re]
        have h1 :
            |(Complex.digamma ((1 - s) / 2)).re - (Complex.log ((1 - s) / 2)).re| ≤
              120 / s.im := by
          simpa [sub_re] using (Complex.abs_re_le_norm _).trans hd1'
        have h2 : |(Complex.digamma (s / 2)).re - (Complex.log (s / 2)).re| ≤ 120 / s.im := by
          simpa [sub_re] using (Complex.abs_re_le_norm _).trans hd2'
        have htri : |(Complex.digamma ((1 - s) / 2)).re - (Complex.digamma (s / 2)).re| ≤
            242 / s.im := by
          have ha := abs_add_le
            (((Complex.digamma ((1 - s) / 2)).re - (Complex.log ((1 - s) / 2)).re) -
              ((Complex.digamma (s / 2)).re - (Complex.log (s / 2)).re))
            ((Complex.log ((1 - s) / 2)).re - (Complex.log (s / 2)).re)
          have hb := abs_sub ((Complex.digamma ((1 - s) / 2)).re - (Complex.log ((1 - s) / 2)).re)
            ((Complex.digamma (s / 2)).re - (Complex.log (s / 2)).re)
          have hrew : (Complex.digamma ((1 - s) / 2)).re - (Complex.digamma (s / 2)).re =
              (((Complex.digamma ((1 - s) / 2)).re - (Complex.log ((1 - s) / 2)).re) -
                ((Complex.digamma (s / 2)).re - (Complex.log (s / 2)).re)) +
              ((Complex.log ((1 - s) / 2)).re - (Complex.log (s / 2)).re) := by ring
          rw [hrew]
          calc |(((Complex.digamma ((1 - s) / 2)).re - (Complex.log ((1 - s) / 2)).re) -
                  ((Complex.digamma (s / 2)).re - (Complex.log (s / 2)).re)) +
                ((Complex.log ((1 - s) / 2)).re - (Complex.log (s / 2)).re)|
              ≤ |((Complex.digamma ((1 - s) / 2)).re - (Complex.log ((1 - s) / 2)).re) -
                  ((Complex.digamma (s / 2)).re - (Complex.log (s / 2)).re)| +
                |(Complex.log ((1 - s) / 2)).re - (Complex.log (s / 2)).re| := ha
            _ ≤ 120 / s.im + 120 / s.im + 2 / s.im := by linarith
            _ = 242 / s.im := by ring
        calc (1 / 4 : ℝ) * |(Complex.digamma ((1 - s) / 2)).re - (Complex.digamma (s / 2)).re|
            ≤ (1 / 4 : ℝ) * (242 / s.im) := by gcongr
          _ ≤ 61 / s.im := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) ht0.le
      rw [add_re, sub_re, neg_re]
      have htri := abs_add_le (-(s⁻¹).re - ((s - 1)⁻¹).re)
        (((1 / 4 : ℂ) * (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2))).re)
      have htri2 := abs_sub (-(s⁻¹).re) ((s - 1)⁻¹).re
      rw [abs_neg] at htri2
      have h1 := (Complex.abs_re_le_norm s⁻¹).trans hs_inv
      have h2 := (Complex.abs_re_le_norm (s - 1)⁻¹).trans hs1_inv
      calc |-(s⁻¹).re - ((s - 1)⁻¹).re +
              ((1 / 4 : ℂ) * (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2))).re|
          ≤ |-(s⁻¹).re - ((s - 1)⁻¹).re| +
            |((1 / 4 : ℂ) * (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2))).re| := htri
        _ ≤ 1 / s.im + 1 / s.im + 61 / s.im := by linarith
        _ ≤ 100 / s.im := by
            rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (by norm_num) ht0.le
    -- Step 2: Unconditional lower bound on `(logDeriv ξ s).re` via `zetaZeroOneSubConj` & Backlund
    set a : Complex.ZetaZeroIdx → ℝ := fun i ↦
      ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹).re
    have ha_sum : Summable a := Complex.reCLM.summable (Complex.summable_zetaZero_pair hξ)
    have ha_nn : ∀ i : Complex.ZetaZeroIdx, 0 ≤ a i := fun i ↦ by
      have hst := Complex.zetaZeroVal_mem_criticalStrip i
      dsimp only [a]; rw [add_re, Complex.inv_re, Complex.inv_re]
      exact add_nonneg (div_nonneg (by simp; linarith [hst.2]) (Complex.normSq_nonneg _))
        (div_nonneg (by simp; linarith [hst.1]) (Complex.normSq_nonneg _))
    have hxi_eq : (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re =
        (1 / 4 : ℝ) * ∑' i : Complex.ZetaZeroIdx, (a i + a (Complex.zetaZeroOneSubConj i)) := by
      have h1 : (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re =
          (1 / 2 : ℝ) * ∑' i : Complex.ZetaZeroIdx, a i := by
        rw [Complex.logDeriv_zetaEntireCompletion_eq_half_tsum hξ,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        congr 1; simpa [a, Complex.reCLM_apply] using Complex.reCLM.map_tsum
          (Complex.summable_zetaZero_pair hξ)
      have hsum_sym : Summable (fun i ↦ a (Complex.zetaZeroOneSubConj i)) :=
        ha_sum.comp_injective Complex.zetaZeroOneSubConj.injective
      have h2 : ∑' i : Complex.ZetaZeroIdx, a (Complex.zetaZeroOneSubConj i) =
          ∑' i : Complex.ZetaZeroIdx, a i :=
        Equiv.tsum_eq Complex.zetaZeroOneSubConj a
      rw [h1, ha_sum.tsum_add hsum_sym, h2]; ring
    set Fhi : Finset Complex.ZetaZeroIdx :=
      (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (s.im + 200)).toFinset
    set Flo : Finset Complex.ZetaZeroIdx :=
      (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (s.im - 200)).toFinset
    have hsub : Flo ⊆ Fhi := fun i hi ↦ by
      simp only [Flo, Fhi, Finite.mem_toFinset, mem_ofPred_eq, mem_Ioo] at hi ⊢
      exact ⟨hi.1, by linarith [hi.2]⟩
    have hterm_ge : ∀ i ∈ Fhi \ Flo,
        (1 / 40004 : ℝ) ≤ a i + a (Complex.zetaZeroOneSubConj i) := fun i hi ↦ by
      rw [Finset.mem_sdiff] at hi
      have hhi : 0 < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im < s.im + 200 := by
        simpa [Fhi, Finite.mem_toFinset, mem_ofPred_eq, mem_Ioo] using hi.1
      have hlo : s.im - 200 ≤ (Complex.zetaZeroVal i).im := by
        by_contra hlt; push Not at hlt
        exact hi.2 ((Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (s.im - 200)).mem_toFinset.mpr
          ⟨hhi.1, hlt⟩)
      have hst := Complex.zetaZeroVal_mem_criticalStrip i
      set β : ℝ := (Complex.zetaZeroVal i).re
      set γ : ℝ := (Complex.zetaZeroVal i).im
      have hγ_diff : (s.im - γ) ^ 2 ≤ 40000 := by nlinarith
      have hnsq1 : Complex.normSq (s - Complex.zetaZeroVal i) ≤ 40004 := by
        rw [Complex.normSq_apply, sub_re, sub_im]
        simp_rw [← sq]
        change (s.re - β) ^ 2 + (s.im - γ) ^ 2 ≤ 40004
        nlinarith [hst.1, hst.2]
      have hnsq2 : Complex.normSq (s - Complex.zetaZeroVal (Complex.zetaZeroOneSubConj i)) ≤
          40004 := by
        rw [Complex.zetaZeroVal_zetaZeroOneSubConj, Complex.normSq_apply]
        have hre2 : (s - (1 - conj (Complex.zetaZeroVal i))).re = s.re - (1 - β) := by
          simp [β]
        have him2 : (s - (1 - conj (Complex.zetaZeroVal i))).im = s.im - γ := by simp [γ]
        rw [hre2, him2]; nlinarith [hst.1, hst.2]
      have hpos1 : 0 < Complex.normSq (s - Complex.zetaZeroVal i) :=
        Complex.normSq_pos.mpr fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this; linarith [hst.2]
      have hpos2 : 0 < Complex.normSq (s - Complex.zetaZeroVal (Complex.zetaZeroOneSubConj i)) :=
        Complex.normSq_pos.mpr fun h0 ↦ by
          have := congrArg Complex.re h0
          rw [Complex.zetaZeroVal_zetaZeroOneSubConj] at this; simp at this; linarith [hst.1]
      have ha1 : (s.re - β) / 40004 ≤ a i := by
        dsimp only [a]; rw [add_re, Complex.inv_re, Complex.inv_re]
        have h2 : 0 ≤ (s - (1 - Complex.zetaZeroVal i)).re /
            Complex.normSq (s - (1 - Complex.zetaZeroVal i)) :=
          div_nonneg (by simp; linarith [hst.1]) (Complex.normSq_nonneg _)
        have h1 : (s.re - β) / 40004 ≤ (s - Complex.zetaZeroVal i).re /
            Complex.normSq (s - Complex.zetaZeroVal i) := by
          rw [sub_re]; exact div_le_div_of_nonneg_left (by linarith [hst.2]) hpos1 hnsq1
        linarith
      have ha2 : (s.re - (1 - β)) / 40004 ≤ a (Complex.zetaZeroOneSubConj i) := by
        dsimp only [a]; rw [add_re, Complex.inv_re, Complex.inv_re]
        have hst2 := Complex.zetaZeroVal_mem_criticalStrip (Complex.zetaZeroOneSubConj i)
        have h2 : 0 ≤ (s - (1 - Complex.zetaZeroVal (Complex.zetaZeroOneSubConj i))).re /
            Complex.normSq (s - (1 - Complex.zetaZeroVal (Complex.zetaZeroOneSubConj i))) :=
          div_nonneg (by simp; linarith [hst2.1]) (Complex.normSq_nonneg _)
        have h1 : (s.re - (1 - β)) / 40004 ≤
            (s - Complex.zetaZeroVal (Complex.zetaZeroOneSubConj i)).re /
              Complex.normSq (s - Complex.zetaZeroVal (Complex.zetaZeroOneSubConj i)) := by
          rw [show (s - Complex.zetaZeroVal (Complex.zetaZeroOneSubConj i)).re = s.re - (1 - β) by
            rw [Complex.zetaZeroVal_zetaZeroOneSubConj]; simp [β]]
          exact div_le_div_of_nonneg_left (by linarith [hst.1]) hpos2 hnsq2
        linarith
      linarith [show (1 / 40004 : ℝ) ≤ (s.re - β) / 40004 + (s.re - (1 - β)) / 40004 by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)]
    have hsum_pair : Summable (fun i ↦ a i + a (Complex.zetaZeroOneSubConj i)) :=
      ha_sum.add (ha_sum.comp_injective Complex.zetaZeroOneSubConj.injective)
    have hcard_eq : ((Fhi \ Flo).card : ℝ) =
        (Complex.zetaZeroCount (s.im + 200) : ℝ) - (Complex.zetaZeroCount (s.im - 200) : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
        Complex.zetaZeroCount_eq_card, Complex.zetaZeroCount_eq_card]
    have hxi_ge : (9 / 160016 : ℝ) * Real.log s.im ≤
        (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re := by
      rw [hxi_eq]
      have hts := hsum_pair.sum_le_tsum (Fhi \ Flo) fun i _ ↦
        add_nonneg (ha_nn i) (ha_nn (Complex.zetaZeroOneSubConj i))
      have hfin : ((Fhi \ Flo).card : ℝ) * (1 / 40004 : ℝ) ≤
          ∑ i ∈ Fhi \ Flo, (a i + a (Complex.zetaZeroOneSubConj i)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm_ge
      have hwin := zetaZeroCount_window_ge him_e10
      rw [← hcard_eq] at hwin
      have h1 :
          (9 / 160016 : ℝ) * Real.log s.im = (1 / 4 : ℝ) * (9 * Real.log s.im * (1 / 40004)) := by
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hwin (by norm_num)).trans (hfin.trans hts)) (by norm_num)
    have h100_le : 100 / s.im ≤ (1 / 160016 : ℝ) * Real.log s.im := by
      have h1 : 100 / s.im ≤ 1 := (div_le_one ht0).mpr ht100
      linarith [show (0 : ℝ) ≤ M₂ from le_max_left _ _]
    have hlog_pos : 0 < Real.log s.im := Real.log_pos (by linarith)
    linarith [(abs_le.mp herr_le).1, hlog_pos]

private lemma exists_norm_deriv_fAux_div_le :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im →
      Z1 s ≠ 0 ∧ ‖deriv fAux s / (logDeriv riemannZeta s + fAux s)‖ ≤
        C / (s.im * Real.log s.im) := by
  obtain ⟨T₁, hT₁, c, hc, hre_ge⟩ := exists_re_logDeriv_riemannZeta_add_fAux_ge
  obtain ⟨Cf, hCf, hdf⟩ := exists_norm_deriv_fAux_le_of_re_pos
  refine ⟨T₁, hT₁, Cf / c, div_pos hCf hc, fun s hs him ↦ ?_⟩
  have ht100 : 100 ≤ s.im := hT₁.trans him
  have hlog_pos : 0 < Real.log s.im := Real.log_pos (by linarith)
  have hden_ge : c * Real.log s.im ≤ ‖logDeriv riemannZeta s + fAux s‖ :=
    (hre_ge s hs him).trans (Complex.re_le_norm _)
  have hden_pos : 0 < ‖logDeriv riemannZeta s + fAux s‖ := lt_of_lt_of_le (by positivity) hden_ge
  have hden_ne : logDeriv riemannZeta s + fAux s ≠ 0 := norm_pos_iff.mp hden_pos
  have hZ1_ne : Z1 s ≠ 0 := by
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
    intro h0
    apply hden_ne
    rw [Z1_eq_add_fAux] at h0
    have := congrArg (· / riemannZeta s) h0
    simpa [add_div, mul_div_cancel_right₀ _ hζ, ← logDeriv_apply] using this
  refine ⟨hZ1_ne, ?_⟩
  rw [norm_div]
  calc ‖deriv fAux s‖ / ‖logDeriv riemannZeta s + fAux s‖
      ≤ (Cf / s.im) / (c * Real.log s.im) :=
        div_le_div₀ (by positivity) (hdf s (by linarith) (by linarith)) (by positivity) hden_ge
    _ = (Cf / c) / (s.im * Real.log s.im) := by
        field_simp [hc.ne', (by linarith : s.im ≠ 0), hlog_pos.ne']

/-! ### Section 3: Finite Truncation, Iterated RH Expansion, and Valid Single-Series Expansions -/

/-- Exact finite geometric truncation of `logDeriv Z1 s` to order `K : ℕ` with sub-logarithmic
ratio bound under `RiemannHypothesis`. -/
theorem logDeriv_Z1_finite_truncation_of_rh (hRH : RiemannHypothesis) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ T₀ C_f C_r : ℝ, 100 ≤ T₀ ∧ 0 < C_f ∧ 0 < C_r ∧
      ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → ∀ K : ℕ,
        Z1 s ≠ 0 ∧
        ‖logDeriv riemannZeta s‖ < ‖fAux s‖ ∧
        (1 / 4 : ℝ) * Real.log s.im ≤ ‖fAux s‖ ∧
        ‖-logDeriv riemannZeta s / fAux s‖ ≤ min (1 / 2 : ℝ) (C_r / (Real.log s.im) ^ (1 - α)) ∧
        logDeriv Z1 s =
          (-LSeries (fun n ↦ (Λ n : ℂ)) s +
            ∑ k ∈ Finset.Icc 1 K, (fAux s ^ k)⁻¹ * LSeries (fun n ↦ (aCoeff k n : ℂ)) s) +
          (-logDeriv riemannZeta s / fAux s) ^ K *
            (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)) +
          deriv fAux s / (logDeriv riemannZeta s + fAux s) ∧
        ‖(-logDeriv riemannZeta s / fAux s) ^ K *
            (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤
          (C_r / (Real.log s.im) ^ (1 - α)) ^ (K + 1) ∧
        ‖deriv fAux s / (logDeriv riemannZeta s + fAux s)‖ ≤ C_f / (s.im * Real.log s.im) := by
  obtain ⟨α₁, hα₁0, hα₁1, C₁, hC₁, hbd_ld⟩ :=
    hRH.exists_norm_logDeriv_riemannZeta_le_log_rpow (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨α₂, hα₂0, hα₂1, C₂, hC₂, hbd_dld⟩ :=
    hRH.exists_norm_deriv_logDeriv_riemannZeta_le_log_rpow (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨Tf, hTf100, hf_ge⟩ := exists_re_fAux_ge_quarter_log
  obtain ⟨T₁, hT₁100, Cf, hCf, hdf⟩ := exists_norm_deriv_fAux_div_le
  set α : ℝ := max α₁ α₂
  have hα0 : 0 < α := lt_of_lt_of_le hα₁0 (le_max_left _ _)
  have hα1 : α < 1 := max_lt hα₁1 hα₂1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set C_r : ℝ := max (4 * C₁) (8 * C₂)
  have hCr_pos : 0 < C_r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set T₀ : ℝ := max (max Tf T₁) (Real.exp (max 3 ((2 * C_r) ^ (1 / (1 - α)))))
  have hT₀_ge : 100 ≤ T₀ := hTf100.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨α, hα0, hα1, T₀, Cf, C_r, hT₀_ge, hCf, hCr_pos, fun s hs him K ↦ ?_⟩
  have ht100 : 100 ≤ s.im := hT₀_ge.trans him
  have ht4 : 4 ≤ s.im := by linarith
  have ht_pos : 0 < s.im := by linarith
  have him_Tf : Tf ≤ s.im := ((le_max_left _ _).trans (le_max_left _ _)).trans him
  have him_T₁ : T₁ ≤ s.im := ((le_max_right _ _).trans (le_max_left _ _)).trans him
  have him_exp : Real.exp (max 3 ((2 * C_r) ^ (1 / (1 - α)))) ≤ s.im :=
    (le_max_right _ _).trans him
  have hlog_ge : max 3 ((2 * C_r) ^ (1 / (1 - α))) ≤ Real.log s.im :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) him_exp)
  have hlog3 : 3 ≤ Real.log s.im := (le_max_left _ _).trans hlog_ge
  have hlog1 : 1 ≤ Real.log s.im := by linarith
  have hlog_pos : 0 < Real.log s.im := by linarith
  have hpow_1α : 2 * C_r ≤ (Real.log s.im) ^ (1 - α) := by
    have h1 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlog_ge) h1α.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one] at h1
    exact h1
  have hCr_half : C_r / (Real.log s.im) ^ (1 - α) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) two_pos]; linarith
  have hf_norm_ge : (1 / 4 : ℝ) * Real.log s.im ≤ ‖fAux s‖ :=
    (hf_ge s (by linarith) him_Tf).trans (Complex.re_le_norm _)
  have hf_pos : 0 < ‖fAux s‖ := lt_of_lt_of_le (by positivity) hf_norm_ge
  have hf_ne : fAux s ≠ 0 := norm_pos_iff.mp hf_pos
  have hld_bd : ‖logDeriv riemannZeta s‖ ≤ C₁ * (Real.log s.im) ^ α :=
    (hbd_ld s (by linarith) ht4).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)) hC₁.le)
  have hdld_bd : ‖deriv (logDeriv riemannZeta) s‖ ≤ C₂ * (Real.log s.im) ^ α :=
    (hbd_dld s (by linarith) ht4).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _))
        hC₂.le)
  have hlog_split : (Real.log s.im) ^ α / Real.log s.im = ((Real.log s.im) ^ (1 - α))⁻¹ := by
    have hmul : (Real.log s.im) ^ α * (Real.log s.im) ^ (1 - α) = Real.log s.im := by
      rw [← Real.rpow_add hlog_pos]; ring_nf; exact Real.rpow_one _
    field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hlog_pos (1 - α)).ne']
    linarith [hmul]
  have hq_le : ‖-logDeriv riemannZeta s / fAux s‖ ≤ C_r / (Real.log s.im) ^ (1 - α) := by
    rw [norm_div, norm_neg]
    calc ‖logDeriv riemannZeta s‖ / ‖fAux s‖
        ≤ (C₁ * (Real.log s.im) ^ α) / ((1 / 4 : ℝ) * Real.log s.im) :=
          div_le_div₀ (by positivity) hld_bd (by positivity) hf_norm_ge
      _ = (4 * C₁) * ((Real.log s.im) ^ α / Real.log s.im) := by ring
      _ = (4 * C₁) / (Real.log s.im) ^ (1 - α) := by rw [hlog_split, div_eq_mul_inv]
      _ ≤ C_r / (Real.log s.im) ^ (1 - α) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlog_pos.le _)
  have hq_half : ‖-logDeriv riemannZeta s / fAux s‖ ≤ 1 / 2 := hq_le.trans hCr_half
  have hld_lt : ‖logDeriv riemannZeta s‖ < ‖fAux s‖ := by
    have hdiv : ‖logDeriv riemannZeta s‖ / ‖fAux s‖ ≤ 1 / 2 := by
      simpa [norm_div, norm_neg] using hq_half
    have hlt1 : ‖logDeriv riemannZeta s‖ / ‖fAux s‖ < 1 := by linarith
    exact (div_lt_one hf_pos).mp hlt1
  have hden_ge : (1 / 8 : ℝ) * Real.log s.im ≤ ‖fAux s + logDeriv riemannZeta s‖ := by
    have h1 : ‖fAux s‖ - ‖logDeriv riemannZeta s‖ ≤ ‖fAux s + logDeriv riemannZeta s‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (fAux s) (-logDeriv riemannZeta s)
    have h2 : ‖logDeriv riemannZeta s‖ ≤ (1 / 2 : ℝ) * ‖fAux s‖ := by
      have := (div_le_iff₀ hf_pos).mp (by simpa [norm_div, norm_neg] using hq_half)
      linarith
    linarith
  have hdld_div_bd :
      ‖deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)‖ ≤
        C_r / (Real.log s.im) ^ (1 - α) := by
    rw [norm_div]
    calc ‖deriv (logDeriv riemannZeta) s‖ / ‖fAux s + logDeriv riemannZeta s‖
        ≤ (C₂ * (Real.log s.im) ^ α) / ((1 / 8 : ℝ) * Real.log s.im) :=
          div_le_div₀ (by positivity) hdld_bd (by positivity) hden_ge
      _ = (8 * C₂) * ((Real.log s.im) ^ α / Real.log s.im) := by ring
      _ = (8 * C₂) / (Real.log s.im) ^ (1 - α) := by rw [hlog_split, div_eq_mul_inv]
      _ ≤ C_r / (Real.log s.im) ^ (1 - α) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlog_pos.le _)
  obtain ⟨hZ1_ne, hdf_bd⟩ := hdf s hs him_T₁
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hGs : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero' ht_pos.ne'
  have hG1s : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero' (s := 1 - s) (by simp; linarith)
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  set q : ℂ := -logDeriv riemannZeta s / fAux s
  have h1q_ne : 1 - q ≠ 0 := fun h0 ↦ by
    have hq1 : q = 1 := sub_eq_zero.mp h0 |>.symm
    have : (1 : ℝ) ≤ 1 / 2 := by simpa [hq1] using hq_half
    linarith
  have hgeom : (1 - q)⁻¹ = (∑ j ∈ Finset.range K, q ^ j) + q ^ K / (1 - q) := by
    have hmul : (1 - q) * ((∑ j ∈ Finset.range K, q ^ j) + q ^ K / (1 - q)) = 1 := by
      rw [mul_add, show (1 - q) * (∑ j ∈ Finset.range K, q ^ j) =
        -((∑ j ∈ Finset.range K, q ^ j) * (q - 1)) by ring, geom_sum_mul,
        mul_div_cancel₀ _ h1q_ne]
      ring
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hsum_ne : fAux s + logDeriv riemannZeta s ≠ 0 := by
    intro h0
    have := hden_ge
    rw [h0, norm_zero] at this
    linarith
  have halg : (fAux s + logDeriv riemannZeta s)⁻¹ = (fAux s)⁻¹ * (1 - q)⁻¹ := by
    dsimp only [q]
    field_simp [hf_ne, hsum_ne, h1q_ne]
    ring
  have hseries :
      deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s) =
        ∑ k ∈ Finset.Icc 1 K, (fAux s ^ k)⁻¹ * LSeries (fun n ↦ (aCoeff k n : ℂ)) s +
          q ^ K * (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)) := by
    have hsum_bij :
        ∑ j ∈ Finset.range K,
            (deriv (logDeriv riemannZeta) s * (fAux s)⁻¹) * q ^ j =
          ∑ k ∈ Finset.Icc 1 K, (fAux s ^ k)⁻¹ * LSeries (fun n ↦ (aCoeff k n : ℂ)) s := by
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun j _ ↦ ?_)
      rw [LSeries_aCoeff (by omega : 1 ≤ j + 1) hs, Nat.add_sub_cancel]
      dsimp only [q]
      rw [div_pow, pow_succ']
      ring
    calc deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)
        = (deriv (logDeriv riemannZeta) s * (fAux s)⁻¹) * (1 - q)⁻¹ := by
          rw [div_eq_mul_inv, halg]; ring
      _ = (deriv (logDeriv riemannZeta) s * (fAux s)⁻¹) *
            ((∑ j ∈ Finset.range K, q ^ j) + q ^ K / (1 - q)) := by rw [hgeom]
      _ = ∑ j ∈ Finset.range K, (deriv (logDeriv riemannZeta) s * (fAux s)⁻¹) * q ^ j +
            q ^ K * ((deriv (logDeriv riemannZeta) s * (fAux s)⁻¹) * (1 - q)⁻¹) := by
          rw [mul_add, Finset.mul_sum]; ring
      _ = ∑ k ∈ Finset.Icc 1 K, (fAux s ^ k)⁻¹ * LSeries (fun n ↦ (aCoeff k n : ℂ)) s +
            q ^ K * (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)) := by
          rw [hsum_bij, mul_assoc (deriv (logDeriv riemannZeta) s), ← halg, div_eq_mul_inv]
  have hid : logDeriv Z1 s =
      (-LSeries (fun n ↦ (Λ n : ℂ)) s +
        ∑ k ∈ Finset.Icc 1 K, (fAux s ^ k)⁻¹ * LSeries (fun n ↦ (aCoeff k n : ℂ)) s) +
      q ^ K * (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)) +
      deriv fAux s / (logDeriv riemannZeta s + fAux s) := by
    have hLΛ : LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div,
        ← logDeriv_apply]
    rw [logDeriv_Z1_eq hs1 hGs hG1s hζ_ne hZ1_ne, hLΛ, neg_neg]
    conv_lhs => rw [deriv_deriv_riemannZeta_add_mul_div hs hld_lt, hseries]
    ring
  have hrem_bd :
      ‖q ^ K * (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤
        (C_r / (Real.log s.im) ^ (1 - α)) ^ (K + 1) := by
    rw [norm_mul, norm_pow, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq_le K) hdld_div_bd (norm_nonneg _)
      (by positivity)
  exact ⟨hZ1_ne, hld_lt, hf_norm_ge, le_min hq_half hq_le, hid, hrem_bd, hdf_bd⟩

/-- Finite geometric truncation of `logDeriv Z1 s` to order `K : ℕ` with sub-logarithmic ratio
bound, proved unconditionally via `RiemannZeta.riemannHypothesis`. -/
theorem logDeriv_Z1_finite_truncation :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ T₀ C_f C_r : ℝ, 100 ≤ T₀ ∧ 0 < C_f ∧ 0 < C_r ∧
      ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → ∀ K : ℕ,
        Z1 s ≠ 0 ∧
        ‖logDeriv riemannZeta s‖ < ‖fAux s‖ ∧
        (1 / 4 : ℝ) * Real.log s.im ≤ ‖fAux s‖ ∧
        ‖-logDeriv riemannZeta s / fAux s‖ ≤
          min (1 / 2 : ℝ) (C_r / (Real.log s.im) ^ (1 - α)) ∧
        logDeriv Z1 s =
          (-LSeries (fun n ↦ (Λ n : ℂ)) s +
            ∑ k ∈ Finset.Icc 1 K,
              (fAux s ^ k)⁻¹ * LSeries (fun n ↦ (aCoeff k n : ℂ)) s) +
          (-logDeriv riemannZeta s / fAux s) ^ K *
            (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)) +
          deriv fAux s / (logDeriv riemannZeta s + fAux s) ∧
        ‖(-logDeriv riemannZeta s / fAux s) ^ K *
            (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤
          (C_r / (Real.log s.im) ^ (1 - α)) ^ (K + 1) ∧
        ‖deriv fAux s / (logDeriv riemannZeta s + fAux s)‖ ≤ C_f / (s.im * Real.log s.im) :=
  logDeriv_Z1_finite_truncation_of_rh RiemannZeta.riemannHypothesis

/-- Under `RiemannHypothesis`, `(Z₁'/Z₁)(s)` expands as an iterated series
`-L(Λ, s) + ∑' k, f(s)^{-(k+1)} L(a_{k+1}, s)` up to `O(1 / (s.im * log s.im))` for `1 < s.re`
and `T₀ ≤ s.im`. -/
theorem logDeriv_Z1_iterated_expansion_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ C : ℝ, 100 ≤ T₀ ∧ 0 < C ∧ ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im →
      Z1 s ≠ 0 ∧
      Summable (fun k : ℕ ↦ (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s) ∧
      ‖logDeriv Z1 s - (-LSeries (fun n ↦ (Λ n : ℂ)) s +
        ∑' k : ℕ, (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s)‖ ≤
        C / (s.im * Real.log s.im) := by
  obtain ⟨α, _, _, T₀, C_f, C_r, hT₀, hCf, _, htrunc⟩ :=
    logDeriv_Z1_finite_truncation_of_rh hRH
  refine ⟨T₀, C_f, hT₀, hCf, fun s hs him ↦ ?_⟩
  obtain ⟨hZ1_ne, hld_lt, _, _, _, _, hdf_bd⟩ := htrunc s hs him 0
  have ht_pos : 0 < s.im := by linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hGs : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero' ht_pos.ne'
  have hG1s : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero' (s := 1 - s) (by simp; linarith)
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have heq : logDeriv Z1 s - (-LSeries (fun n ↦ (Λ n : ℂ)) s +
      ∑' k : ℕ, (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s) =
      deriv fAux s / (logDeriv riemannZeta s + fAux s) := by
    rw [logDeriv_Z1_eq hs1 hGs hG1s hζ_ne hZ1_ne,
      deriv_deriv_riemannZeta_add_mul_div_eq_tsum_LSeries hs hld_lt]
    ring
  refine ⟨hZ1_ne, summable_inv_pow_mul_LSeries_aCoeff hs hld_lt, ?_⟩
  rw [heq]
  exact hdf_bd

/-- Unconditional iterated series expansion of `(Z₁'/Z₁)(s)` as
`-L(Λ, s) + ∑' k, f(s)^{-(k+1)} L(a_{k+1}, s)` up to `O(1 / (s.im * log s.im))` for `1 < s.re`
and `T₀ ≤ s.im` (via `RiemannZeta.riemannHypothesis`). -/
theorem logDeriv_Z1_iterated_expansion :
    ∃ T₀ C : ℝ, 100 ≤ T₀ ∧ 0 < C ∧ ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im →
      Z1 s ≠ 0 ∧
      Summable (fun k : ℕ ↦
        (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s) ∧
      ‖logDeriv Z1 s - (-LSeries (fun n ↦ (Λ n : ℂ)) s +
        ∑' k : ℕ, (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s)‖ ≤
        C / (s.im * Real.log s.im) :=
  logDeriv_Z1_iterated_expansion_of_rh RiemannZeta.riemannHypothesis

/-- Unconditional single-series expansion identity on the valid absolute-convergence region
`1 < s.re`, `s.im ≠ 0`, and `(-logDeriv riemannZeta (s.re : ℂ)).re < ‖fAux s‖`. -/
theorem logDeriv_Z1_single_series_eq {s : ℂ} (hs : 1 < s.re) (him : s.im ≠ 0)
    (hdom : (-logDeriv riemannZeta (s.re : ℂ)).re < ‖fAux s‖) :
    Z1 s ≠ 0 ∧ LSeriesSummable (dirichletCoeff (fAux s)) s ∧
    logDeriv Z1 s = LSeries (dirichletCoeff (fAux s)) s +
      deriv fAux s / (logDeriv riemannZeta s + fAux s) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hGs : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero' him
  have hG1s : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_im_ne_zero' (s := 1 - s) (by simp [him])
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hld_lt : ‖logDeriv riemannZeta s‖ < ‖fAux s‖ :=
    (norm_logDeriv_riemannZeta_le_neg_re hs).trans_lt hdom
  have hden_ne : logDeriv riemannZeta s + fAux s ≠ 0 := by
    intro h0
    have heq : fAux s = -logDeriv riemannZeta s := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg] at hld_lt
    exact lt_irrefl _ hld_lt
  have hZ1_ne : Z1 s ≠ 0 := by
    intro h0
    apply hden_ne
    rw [Z1_eq_add_fAux] at h0
    have := congrArg (· / riemannZeta s) h0
    simpa [add_div, mul_div_cancel_right₀ _ hζ_ne, ← logDeriv_apply] using this
  refine ⟨hZ1_ne, LSeriesSummable_dirichletCoeff hs hdom, ?_⟩
  rw [logDeriv_Z1_eq hs1 hGs hG1s hζ_ne hZ1_ne, LSeries_dirichletCoeff hs hdom]

/-- Unconditional single-series expansion of `logDeriv Z1 s` up to `O(1 / (s.im * log s.im))`
on the valid absolute-convergence region `(-logDeriv riemannZeta (s.re : ℂ)).re < ‖fAux s‖`. -/
theorem logDeriv_Z1_single_series :
    ∃ T₀ C : ℝ, 100 ≤ T₀ ∧ 0 < C ∧ ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im →
      (-logDeriv riemannZeta (s.re : ℂ)).re < ‖fAux s‖ →
      Z1 s ≠ 0 ∧ LSeriesSummable (dirichletCoeff (fAux s)) s ∧
      ‖logDeriv Z1 s - LSeries (dirichletCoeff (fAux s)) s‖ ≤ C / (s.im * Real.log s.im) := by
  obtain ⟨T₀, hT₀, C, hC, hdf⟩ := exists_norm_deriv_fAux_div_le
  refine ⟨T₀, C, hT₀, hC, fun s hs him hdom ↦ ?_⟩
  have ht_pos : 0 < s.im := by linarith
  obtain ⟨hZ1_ne, hsum, heq⟩ := logDeriv_Z1_single_series_eq hs ht_pos.ne' hdom
  refine ⟨hZ1_ne, hsum, ?_⟩
  rw [show logDeriv Z1 s - LSeries (dirichletCoeff (fAux s)) s =
    deriv fAux s / (logDeriv riemannZeta s + fAux s) by rw [heq]; ring]
  exact (hdf s hs him).2

/-- On `2 ≤ s.re` and sufficiently large `s.im ≥ T₀`, the single-series expansion of
`logDeriv Z1 s` converges absolutely and holds unconditionally up to `O(1 / (s.im * log s.im))`. -/
theorem logDeriv_Z1_single_series_of_two_le_re :
    ∃ T₀ C : ℝ, 100 ≤ T₀ ∧ 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re → T₀ ≤ s.im →
      Z1 s ≠ 0 ∧ LSeriesSummable (dirichletCoeff (fAux s)) s ∧
      ‖logDeriv Z1 s - LSeries (dirichletCoeff (fAux s)) s‖ ≤ C / (s.im * Real.log s.im) := by
  obtain ⟨T₁, C, hT₁, hC, hsing⟩ := logDeriv_Z1_single_series
  obtain ⟨Tf, hTf, hf_ge⟩ := exists_re_fAux_ge_quarter_log
  set M₂ : ℝ := max 0 (-logDeriv riemannZeta (2 : ℂ)).re
  set T₀ : ℝ := max (max T₁ Tf) (Real.exp (4 * (M₂ + 1)))
  have hT₀ : 100 ≤ T₀ := hT₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨T₀, C, hT₀, hC, fun s hs2 him ↦ ?_⟩
  have him_T₁ : T₁ ≤ s.im := ((le_max_left _ _).trans (le_max_left _ _)).trans him
  have him_Tf : Tf ≤ s.im := ((le_max_right _ _).trans (le_max_left _ _)).trans him
  have hlog_ge : 4 * (M₂ + 1) ≤ Real.log s.im :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans him))
  have hdom : (-logDeriv riemannZeta (s.re : ℂ)).re < ‖fAux s‖ := by
    have hre1 : (-logDeriv riemannZeta (s.re : ℂ)).re ≤ M₂ :=
      (neg_logDeriv_riemannZeta_ofReal_re_le_of_le (by norm_num) hs2).trans (le_max_right 0 _)
    have hf : M₂ + 1 ≤ ‖fAux s‖ := by
      calc M₂ + 1 ≤ (1 / 4 : ℝ) * Real.log s.im := by linarith
        _ ≤ (fAux s).re := hf_ge s (by linarith) him_Tf
        _ ≤ ‖fAux s‖ := Complex.re_le_norm _
    linarith
  exact hsing s (by linarith) him_T₁ hdom

end Papers.arxiv_2411_05573
