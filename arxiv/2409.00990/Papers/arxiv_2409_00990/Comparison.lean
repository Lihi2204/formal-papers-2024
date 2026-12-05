module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siying Li, Ming Mei, Kaijun Zhang, Guojing
   Zhang, "Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
   semiconductors with sonic boundary", arXiv:2409.00990, https://arxiv.org/abs/2409.00990.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00990.HolderRegularity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Degenerate Elliptic Comparison Principle and Uniqueness

This module proves the degenerate elliptic comparison principle on arbitrary subintervals
`[a, d] ⊆ [0, 1]` (`\eqref{eq41}`–`\eqref{eq53}`) and deduces uniqueness of interior subsonic
weak solutions `(ρ, E)` for the one-dimensional isothermal Euler–Poisson system with sonic
boundary conditions from Section 2 of Siying Li, Ming Mei, Kaijun Zhang, and Guojing Zhang,
`arXiv:2409.00990v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.00990».degenerate_elliptic_comparison`: for any `a < d`, `τ > 0`, and
  continuous sub/supersolution pair `u, w : ℝ → ℝ` satisfying `1 / 2 ≤ u`, `1 / 2 ≤ w`,
  `u a ≤ w a`, `u d ≤ w d`, and the degenerate elliptic inequality
  `u'' - f(u) + (1 / (τ f(u)))' ≥ w'' - f(w) + (1 / (τ f(w)))'` in the weak `H¹₀(a, d)` sense,
  it follows that `u ≤ w` everywhere on `[a, d]`.
* `Papers.«arxiv-2409.00990».eqOn_of_isInteriorSubsonicSolution`: uniqueness of interior subsonic
  weak solutions `ρ₁ = ρ₂` on `[0, 1]`.
* `Papers.«arxiv-2409.00990».eq_of_isSonicSubsonicPair`: uniqueness of sonic-subsonic pairs
  `(ρ₁, E₁) = (ρ₂, E₂)`.

## Source correspondence

* Section 2, Comparison Principle (`\eqref{eq41}`–`\eqref{eq53}`):
  `degenerate_elliptic_comparison`, `eqOn_of_isInteriorSubsonicSolution`,
  `eq_of_isSonicSubsonicPair`.
-/

public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_00990

private theorem two_ne_top' : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

local instance instIsFiniteMeasureIooComparison {a d : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private def fracTestDeriv (h t : ℝ) : ℝ := h / (max t 0 + h) ^ 2

private theorem continuous_fracTestDeriv {h : ℝ} (hh : 0 < h) :
    Continuous (fracTestDeriv h) :=
  continuous_const.div (((continuous_id.max continuous_const).add continuous_const).pow 2)
    fun t ↦ pow_ne_zero 2 (by linarith [le_max_right t (0 : ℝ)])

private def fracTest (h t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, fracTestDeriv h s

private theorem hasDerivAt_fracTest {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivAt (fracTest h) (fracTestDeriv h t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_fracTestDeriv hh).intervalIntegrable _ _)
    ((continuous_fracTestDeriv hh).stronglyMeasurableAtFilter _ _)
    (continuous_fracTestDeriv hh).continuousAt

private theorem contDiff_fracTest {h : ℝ} (hh : 0 < h) : ContDiff ℝ 1 (fracTest h) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_fracTest hh t).differentiableAt, by
    simpa only [funext fun t ↦ (hasDerivAt_fracTest hh t).deriv] using continuous_fracTestDeriv hh⟩

private theorem fracTest_zero (h : ℝ) : fracTest h 0 = 0 := intervalIntegral.integral_same

private theorem nnnorm_deriv_fracTest_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖deriv (fracTest h) t‖₊ ≤ (1 / h).toNNReal := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_fracTest hh t).deriv, fracTestDeriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hden : h ^ 2 ≤ (max t 0 + h) ^ 2 :=
    pow_le_pow_left₀ hh.le (by linarith [le_max_right t (0 : ℝ)]) 2
  calc h / (max t 0 + h) ^ 2 ≤ h / h ^ 2 := div_le_div_of_nonneg_left hh.le (sq_pos_of_pos hh) hden
    _ = 1 / h := by field_simp

private theorem fracTest_eq_of_nonneg {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    fracTest h t = t / (t + h) := by
  let g : ℝ → ℝ := fun s ↦ s / (s + h)
  have hg : ∀ s ∈ uIcc 0 t, HasDerivAt g (fracTestDeriv h s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hpos : 0 < s + h := by linarith [hs.1]
    have hd : HasDerivAt g ((1 * (s + h) - s * 1) / (s + h) ^ 2) s :=
      (hasDerivAt_id s).div ((hasDerivAt_id s).add_const h) hpos.ne'
    have hsimp : (1 * (s + h) - s * 1) / (s + h) ^ 2 = fracTestDeriv h s := by
      dsimp [fracTestDeriv]; rw [max_eq_left hs.1]; ring
    rwa [hsimp] at hd
  have hdiff : g t - g 0 = ∫ s in (0 : ℝ)..t, fracTestDeriv h s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      ((continuous_fracTestDeriv hh).intervalIntegrable 0 t)).symm
  dsimp [g] at hdiff
  rw [zero_div, sub_zero] at hdiff
  exact hdiff.symm

private def logTestDeriv (h t : ℝ) : ℝ := 1 / (max t 0 + h)

private theorem continuous_logTestDeriv {h : ℝ} (hh : 0 < h) :
    Continuous (logTestDeriv h) :=
  continuous_const.div ((continuous_id.max continuous_const).add continuous_const)
    fun t ↦ by linarith [le_max_right t (0 : ℝ)]

private def logTest (h t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, logTestDeriv h s

private theorem hasDerivAt_logTest {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivAt (logTest h) (logTestDeriv h t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_logTestDeriv hh).intervalIntegrable _ _)
    ((continuous_logTestDeriv hh).stronglyMeasurableAtFilter _ _)
    (continuous_logTestDeriv hh).continuousAt

private theorem contDiff_logTest {h : ℝ} (hh : 0 < h) : ContDiff ℝ 1 (logTest h) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_logTest hh t).differentiableAt, by
    simpa only [funext fun t ↦ (hasDerivAt_logTest hh t).deriv] using continuous_logTestDeriv hh⟩

private theorem logTest_zero (h : ℝ) : logTest h 0 = 0 := intervalIntegral.integral_same

private theorem nnnorm_deriv_logTest_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖deriv (logTest h) t‖₊ ≤ (1 / h).toNNReal := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_logTest hh t).deriv, logTestDeriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left zero_le_one hh (by linarith [le_max_right t (0 : ℝ)])

private theorem logTest_eq_of_nonneg {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    logTest h t = Real.log (1 + t / h) := by
  let g : ℝ → ℝ := fun s ↦ Real.log (1 + s / h)
  have hg : ∀ s ∈ uIcc 0 t, HasDerivAt g (logTestDeriv h s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hs0 : 0 ≤ s := hs.1
    have hpos : 0 < 1 + s / h := by positivity
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x / h) (1 / h) s := by
      simpa only [zero_add, id_eq] using ((hasDerivAt_id s).div_const h).const_add 1
    have hd := (Real.hasDerivAt_log hpos.ne').comp s hlin
    have hsimp : (1 + s / h)⁻¹ * (1 / h) = logTestDeriv h s := by
      dsimp [logTestDeriv]
      rw [max_eq_left hs0]
      field_simp
      ring
    rwa [hsimp] at hd
  have hdiff : g t - g 0 = ∫ s in (0 : ℝ)..t, logTestDeriv h s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      ((continuous_logTestDeriv hh).intervalIntegrable 0 t)).symm
  dsimp [g] at hdiff
  rw [zero_div, add_zero, Real.log_one, sub_zero] at hdiff
  exact hdiff.symm

private theorem integral_abs_gradient_le_sqrt_mul_norm {a d : ℝ} (had : a < d)
    (L : TauCeti.W1p volume ⟨Ioo a d, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a d, |TauCeti.W1p.gradient L x| ≤ Real.sqrt (d - a) * ‖TauCeti.W1p.gradient L‖ := by
  have hint_lg : Integrable (fun x ↦ |TauCeti.W1p.gradient L x|) (volume.restrict (Ioo a d)) :=
    ((Lp.memLp (TauCeti.W1p.gradient L)).integrable Fact.out).norm
  have hsq : (∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) ^ 2 ≤
      (d - a) * ‖TauCeti.W1p.gradient L‖ ^ 2 := by
    have hnonneg_var : ∀ c : ℝ,
        0 ≤ ∫ x in Ioo a d, (|TauCeti.W1p.gradient L x| - c) ^ 2 := fun _ ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hint_sq : Integrable (fun x ↦ (TauCeti.W1p.gradient L x) ^ 2)
        (volume.restrict (Ioo a d)) :=
      ((Lp.memLp (TauCeti.W1p.gradient L)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient L))).congr
        (Eventually.of_forall fun x ↦ (sq (TauCeti.W1p.gradient L x)).symm)
    have hnorm_sq : ‖TauCeti.W1p.gradient L‖ ^ 2 =
        ∫ x in Ioo a d, (TauCeti.W1p.gradient L x) ^ 2 := by
      have h0 : (∫ x in Ioo a d, ‖TauCeti.W1p.gradient L x‖ ^ 2) =
          ‖TauCeti.W1p.gradient L‖ ^ 2 :=
        TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq L
      have h1 : (∫ x in Ioo a d, ‖TauCeti.W1p.gradient L x‖ ^ 2) =
          ∫ x in Ioo a d, (TauCeti.W1p.gradient L x) ^ 2 := by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change ‖TauCeti.W1p.gradient L x‖ ^ 2 = (TauCeti.W1p.gradient L x) ^ 2
        rw [Real.norm_eq_abs, sq_abs]
      exact h0.symm.trans h1
    set c_opt := (∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) / (d - a)
    have h1 : Integrable (fun x ↦ 2 * c_opt * |TauCeti.W1p.gradient L x|)
        (volume.restrict (Ioo a d)) := hint_lg.const_mul _
    have h2 : Integrable (fun _ : ℝ ↦ c_opt ^ 2) (volume.restrict (Ioo a d)) := integrable_const _
    have hda : 0 < d - a := sub_pos.2 had
    have hexp : ∫ x in Ioo a d, (|TauCeti.W1p.gradient L x| - c_opt) ^ 2 =
        (∫ x in Ioo a d, (TauCeti.W1p.gradient L x) ^ 2) -
          2 * c_opt * (∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) +
          (d - a) * c_opt ^ 2 := by
      calc ∫ x in Ioo a d, (|TauCeti.W1p.gradient L x| - c_opt) ^ 2
          = ∫ x in Ioo a d, ((TauCeti.W1p.gradient L x) ^ 2 -
              2 * c_opt * |TauCeti.W1p.gradient L x| + c_opt ^ 2) := by
              refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              dsimp only
              rw [sub_sq, sq_abs]
              ring
        _ = (∫ x in Ioo a d, (TauCeti.W1p.gradient L x) ^ 2 -
              2 * c_opt * |TauCeti.W1p.gradient L x|) +
            ∫ _ in Ioo a d, c_opt ^ 2 := integral_add (hint_sq.sub h1) h2
        _ = (∫ x in Ioo a d, (TauCeti.W1p.gradient L x) ^ 2) -
            (∫ x in Ioo a d, 2 * c_opt * |TauCeti.W1p.gradient L x|) +
            ∫ _ in Ioo a d, c_opt ^ 2 := by rw [integral_sub hint_sq h1]
        _ = (∫ x in Ioo a d, (TauCeti.W1p.gradient L x) ^ 2) -
            2 * c_opt * (∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) +
            (d - a) * c_opt ^ 2 := by
            rw [MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Ioo, ENNReal.toReal_ofReal hda.le, mul_comm (d - a) (c_opt ^ 2)]
    have hnonneg0 := hexp ▸ hnonneg_var c_opt
    have halg : 2 * c_opt * (∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) -
        (d - a) * c_opt ^ 2 =
        (∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) ^ 2 / (d - a) := by
      dsimp [c_opt]; field_simp; ring
    have hdiv : (∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) ^ 2 / (d - a) ≤
        ‖TauCeti.W1p.gradient L‖ ^ 2 := by
      rw [hnorm_sq]; linarith
    exact (div_le_iff₀ hda).1 hdiv |>.trans_eq (by ring)
  calc ∫ x in Ioo a d, |TauCeti.W1p.gradient L x|
      ≤ Real.sqrt ((∫ x in Ioo a d, |TauCeti.W1p.gradient L x|) ^ 2) :=
        le_abs_self _ |>.trans_eq (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((d - a) * ‖TauCeti.W1p.gradient L‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d - a) * ‖TauCeti.W1p.gradient L‖ := by
        rw [Real.sqrt_mul (sub_pos.2 had).le, Real.sqrt_sq (norm_nonneg _)]

private theorem pointwise_drift_bound_step {τ h C₀ M₀ du df : ℝ} {gL : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hdu : 0 < du) (hdf : 0 ≤ df) (hC₀ : 0 ≤ C₀)
    (h46 : df ^ 2 / du ≤ M₀) :
    (h / τ) * (df / (du + h)) * |gL| ≤
      if C₀ ^ 2 * du < M₀ then h * C₀ / τ * |gL| + h / 2 * gL ^ 2 + M₀ / (2 * τ ^ 2)
      else h * C₀ / τ * |gL| + h / 2 * gL ^ 2 := by
  set q : ℝ := df / (du + h)
  have hq0 : 0 ≤ q := div_nonneg hdf (by linarith)
  split_ifs with hE
  · have h1 : h * du ≤ (du + h) ^ 2 := by
      have hsq : 0 ≤ (du - h) ^ 2 := sq_nonneg _
      linarith [show (du + h) ^ 2 - (du - h) ^ 2 = 4 * h * du by ring,
        show 0 ≤ 3 * h * du by positivity]
    have hq_sq : h * q ^ 2 ≤ M₀ := by
      have hpos_sum : 0 < du + h := by linarith
      calc h * q ^ 2 = df ^ 2 * (h / (du + h) ^ 2) := by
            dsimp [q]; rw [div_pow]; ring
        _ ≤ df ^ 2 * (1 / du) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [div_le_div_iff₀ (sq_pos_of_pos hpos_sum) hdu]
            linarith
        _ = df ^ 2 / du := by ring
        _ ≤ M₀ := h46
    have hyoung : h / τ * q * |gL| ≤ h / 2 * gL ^ 2 + h / (2 * τ ^ 2) * q ^ 2 := by
      have hsq : 0 ≤ (1 / τ * q - |gL|) ^ 2 := sq_nonneg _
      have hexp : 2 * (1 / τ * q) * |gL| ≤ gL ^ 2 + (1 / τ * q) ^ 2 := by
        rw [← sq_abs gL]; linarith [sub_sq (1 / τ * q) |gL|]
      have hmul := mul_le_mul_of_nonneg_left hexp (div_nonneg hh.le zero_le_two)
      calc h / τ * q * |gL| = (h / 2) * (2 * (1 / τ * q) * |gL|) := by ring
        _ ≤ (h / 2) * (gL ^ 2 + (1 / τ * q) ^ 2) := hmul
        _ = h / 2 * gL ^ 2 + h / (2 * τ ^ 2) * q ^ 2 := by ring
    have hq_tau : h / (2 * τ ^ 2) * q ^ 2 ≤ M₀ / (2 * τ ^ 2) := by
      calc h / (2 * τ ^ 2) * q ^ 2 = 1 / (2 * τ ^ 2) * (h * q ^ 2) := by ring
        _ ≤ 1 / (2 * τ ^ 2) * M₀ := mul_le_mul_of_nonneg_left hq_sq (by positivity)
        _ = M₀ / (2 * τ ^ 2) := by ring
    have h0 : 0 ≤ h * C₀ / τ * |gL| := by positivity
    linarith
  · have hM_le : M₀ ≤ C₀ ^ 2 * du := not_lt.mp hE
    have hq_sq : q ^ 2 ≤ C₀ ^ 2 := by
      have h1 : df ^ 2 ≤ M₀ * du := (div_le_iff₀ hdu).1 h46
      have h2 : df ^ 2 ≤ C₀ ^ 2 * du ^ 2 :=
        h1.trans (by calc M₀ * du ≤ (C₀ ^ 2 * du) * du := mul_le_mul_of_nonneg_right hM_le hdu.le
          _ = C₀ ^ 2 * du ^ 2 := by ring)
      have h3 : du ^ 2 ≤ (du + h) ^ 2 := pow_le_pow_left₀ hdu.le (by linarith) 2
      have hden_ne : (du + h) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      calc q ^ 2 = df ^ 2 / (du + h) ^ 2 := by dsimp [q]; rw [div_pow]
        _ ≤ (C₀ ^ 2 * du ^ 2) / (du + h) ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ (C₀ ^ 2 * (du + h) ^ 2) / (du + h) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (sq_nonneg _)
        _ = C₀ ^ 2 := by rw [mul_div_cancel_right₀ _ hden_ne]
    have hq_le : q ≤ C₀ := by
      by_contra hgt
      have hlt : C₀ < q := not_le.mp hgt
      have hsq_lt : C₀ ^ 2 < q ^ 2 := sq_lt_sq' (by linarith) hlt
      linarith
    have hmul : h / τ * q * |gL| ≤ h * C₀ / τ * |gL| := by
      have h1 : h / τ * q ≤ h * C₀ / τ :=
        (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h2 : 0 ≤ h / 2 * gL ^ 2 := by positivity
    linarith

private theorem comparison_fdiff_tendsto {a d : ℝ} {u w : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a d)) (hw_cont : ContinuousOn w (Set.Icc a d))
    (hu_half : ∀ x ∈ Set.Icc a d, 1 / 2 ≤ u x) (hw_half : ∀ x ∈ Set.Icc a d, 1 / 2 ≤ w x)
    (ha_le : u a ≤ w a) (hd_le : u d ≤ w d)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a d) (hx₀_gt : w x₀ < u x₀) :
    let fdiff : ℝ → ℝ :=
      fun x ↦ if w x < u x then potentialInv (u x) - potentialInv (w x) else 0
    let g_dom : ℕ → ℝ → ℝ := fun n x ↦
      (potentialInv (u x) - potentialInv (w x)) *
        (max (u x - w x) 0 / (max (u x - w x) 0 + 1 / ((n : ℝ) + 1)))
    (∃ y₀ ∈ Set.Ioo a d, w y₀ < u y₀) ∧
    (0 < ∫ x in Set.Ioo a d, fdiff x) ∧
    Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioo a d, g_dom n x) atTop
      (𝓝 (∫ x in Set.Ioo a d, fdiff x)) := by
  intro fdiff g_dom
  have hcont_ind : ContinuousOn (fun x ↦ potentialInv (u x) - potentialInv (w x)) (Icc a d) :=
    (continuous_potentialInv.comp_continuousOn hu_cont).sub
      (continuous_potentialInv.comp_continuousOn hw_cont)
  have hsub_open : IsOpen {x ∈ Ioo a d | w x < u x} := by
    have hdiff_cont : ContinuousOn (fun x ↦ u x - w x) (Ioo a d) :=
      (hu_cont.sub hw_cont).mono Ioo_subset_Icc_self
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hnhds : {x | w x < u x} ∈ 𝓝[Ioo a d] y := by
      have hopen : ∀ᶠ x in 𝓝[Ioo a d] y, 0 < u x - w x :=
        (hdiff_cont y hy.1).eventually (isOpen_Ioi.mem_nhds (sub_pos.2 hy.2))
      filter_upwards [hopen] with x hx using sub_pos.1 hx
    rw [nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds hy.1)] at hnhds
    exact inter_mem (isOpen_Ioo.mem_nhds hy.1) hnhds
  have hne : ({x ∈ Ioo a d | w x < u x}).Nonempty := by
    by_cases hx₀_a : x₀ = a
    · exact False.elim (not_lt.2 ha_le (hx₀_a ▸ hx₀_gt))
    · by_cases hx₀_d : x₀ = d
      · exact False.elim (not_lt.2 hd_le (hx₀_d ▸ hx₀_gt))
      · exact ⟨x₀, ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_a),
          lt_of_le_of_ne hx₀.2 hx₀_d⟩, hx₀_gt⟩
  have hfdiff_nonneg : ∀ x ∈ Icc a d, 0 ≤ fdiff x := by
    intro x _
    dsimp [fdiff]
    split_ifs with h
    · exact sub_nonneg.2 (monotone_potentialInv h.le)
    · exact le_rfl
  have hfdiff_meas : AEStronglyMeasurable fdiff (volume.restrict (Ioo a d)) := by
    have heq : fdiff =ᵐ[volume.restrict (Ioo a d)]
        {x ∈ Ioo a d | w x < u x}.indicator (fun x ↦ potentialInv (u x) - potentialInv (w x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp [fdiff]
      by_cases h : w x < u x
      · have hm : x ∈ {x ∈ Ioo a d | w x < u x} := ⟨hx, h⟩
        rw [ite_eq_left_iff.2 fun hn ↦ (hn h).elim, indicator_of_mem hm]
      · have hm : x ∉ {x ∈ Ioo a d | w x < u x} := fun h' ↦ h h'.2
        rw [ite_eq_right_iff.2 fun h' ↦ (h h').elim, indicator_of_notMem hm]
    refine AEStronglyMeasurable.congr ?_ heq.symm
    exact ((hcont_ind.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).indicator hsub_open.measurableSet
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ind
  have hfdiff_int : IntegrableOn fdiff (Ioo a d) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ Mf) (Ioo a d) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hfdiff_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp [fdiff]
    split_ifs
    · exact hMf x (Ioo_subset_Icc_self hx)
    · simpa using (norm_nonneg _).trans (hMf x (Ioo_subset_Icc_self hx))
  have hc_pos_int : 0 < ∫ x in Ioo a d, fdiff x := by
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_pos : 0 < potentialInv (u y₀) - potentialInv (w y₀) :=
      sub_pos.2 (strictMonoOn_potentialInv (hw_half y₀ (Ioo_subset_Icc_self hy₀.1))
        (hu_half y₀ (Ioo_subset_Icc_self hy₀.1)) hy₀.2)
    have hcont_at : ContinuousAt (fun x ↦ potentialInv (u x) - potentialInv (w x)) y₀ :=
      (hcont_ind y₀ (Ioo_subset_Icc_self hy₀.1)).continuousAt (Icc_mem_nhds hy₀.1.1 hy₀.1.2)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hsub_open.mem_nhds hy₀)
        (hcont_at.eventually (Ici_mem_nhds (by linarith :
          (potentialInv (u y₀) - potentialInv (w y₀)) / 2 <
            potentialInv (u y₀) - potentialInv (w y₀)))))
    let s₀ := Metric.ball y₀ r
    have hs₀_sub : s₀ ⊆ Ioo a d := fun x hx ↦ (hr_sub hx).1.1
    have hball_int : (potentialInv (u y₀) - potentialInv (w y₀)) / 2 *
        (volume s₀).toReal ≤ ∫ x in s₀, fdiff x := by
      have hconst_s₀ : IntegrableOn
          (fun _ : ℝ ↦ (potentialInv (u y₀) - potentialInv (w y₀)) / 2) s₀ :=
        integrableOn_const (hs := ((measure_mono hs₀_sub).trans_lt measure_Ioo_lt_top).ne)
      calc (potentialInv (u y₀) - potentialInv (w y₀)) / 2 * (volume s₀).toReal
          = ∫ _ in s₀, ((potentialInv (u y₀) - potentialInv (w y₀)) / 2 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ x in s₀, fdiff x := by
              refine setIntegral_mono_on hconst_s₀ (hfdiff_int.mono_set hs₀_sub)
                Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
              dsimp [fdiff]
              rw [ite_eq_left_iff.2 fun hn ↦ (hn (hr_sub hx).1.2).elim]
              exact (hr_sub hx).2
    have hs₀_vol : 0 < (volume s₀).toReal := by
      have hs₀_ne : (volume s₀) ≠ 0 :=
        Metric.isOpen_ball.measure_ne_zero volume ⟨y₀, Metric.mem_ball_self hr_pos⟩
      have hs₀_lt : volume s₀ < ⊤ := (measure_mono hs₀_sub).trans_lt measure_Ioo_lt_top
      exact ENNReal.toReal_pos hs₀_ne hs₀_lt.ne
    have hmono : ∫ x in s₀, fdiff x ≤ ∫ x in Ioo a d, fdiff x :=
      setIntegral_mono_set hfdiff_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
          hfdiff_nonneg x (Ioo_subset_Icc_self hx))
        (Eventually.of_forall hs₀_sub)
    exact lt_of_lt_of_le (mul_pos (by linarith) hs₀_vol) (hball_int.trans hmono)
  have hg_tendsto : Tendsto (fun n : ℕ ↦ ∫ x in Ioo a d, g_dom n x) atTop
      (𝓝 (∫ x in Ioo a d, fdiff x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |potentialInv (u x) - potentialInv (w x)|) (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
    · refine ((hcont_ind.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul ?_
      have hc : ContinuousOn
          (fun x ↦ max (u x - w x) 0 / (max (u x - w x) 0 + 1 / ((n : ℝ) + 1))) (Ioo a d) := by
        have hvp : ContinuousOn (fun x ↦ max (u x - w x) 0) (Ioo a d) :=
          ((hu_cont.sub hw_cont).mono Ioo_subset_Icc_self).sup continuousOn_const
        refine hvp.div (hvp.add continuousOn_const) fun x _ ↦ ?_
        have : 0 ≤ max (u x - w x) 0 := le_max_right _ _
        positivity
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · have hconst : IntegrableOn (fun _ : ℝ ↦ Mf) (Ioo a d) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine hconst.mono'
        ((hcont_ind.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_abs]
      exact hMf x (Ioo_subset_Icc_self hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      dsimp [g_dom]
      rw [abs_mul]
      have hfrac : |max (u x - w x) 0 / (max (u x - w x) 0 + 1 / ((n : ℝ) + 1))| ≤ 1 := by
        have h0 : 0 ≤ max (u x - w x) 0 := le_max_right _ _
        have hpos : 0 < max (u x - w x) 0 + 1 / ((n : ℝ) + 1) := by positivity
        rw [abs_of_nonneg (div_nonneg h0 hpos.le), div_le_one hpos]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact mul_le_of_le_one_right (abs_nonneg _) hfrac
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      dsimp [g_dom, fdiff]
      by_cases hwu : w x < u x
      · rw [ite_eq_left_iff.2 fun hn ↦ (hn hwu).elim]
        have hpos : 0 < u x - w x := sub_pos.2 hwu
        have hmax : max (u x - w x) 0 = u x - w x := max_eq_left hpos.le
        simp only [hmax]
        have h1 : Tendsto (fun n : ℕ ↦ (u x - w x) / (u x - w x + 1 / ((n : ℝ) + 1))) atTop
            (𝓝 ((u x - w x) / (u x - w x + 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
            (by linarith)
        rw [add_zero, div_self hpos.ne'] at h1
        simpa only [mul_one] using tendsto_const_nhds.mul h1
      · rw [ite_eq_right_iff.2 fun hn ↦ (hwu hn).elim]
        have hmax : max (u x - w x) 0 = 0 := max_eq_right (sub_nonpos.2 (not_lt.mp hwu))
        simp [hmax]
  exact ⟨⟨hne.some, hne.some_mem.1, hne.some_mem.2⟩, hc_pos_int, hg_tendsto⟩

private theorem comparison_log_grad_bound {a d τ : ℝ} (had : a < d) (hτ : 0 < τ)
    {u w : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc a d))
    (hw_cont : ContinuousOn w (Set.Icc a d))
    (V : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo a d, isOpen_Ioo⟩ 2)
    (Vp : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo a d, isOpen_Ioo⟩ 2)
    (hVp_0 : TauCeti.W1p.intervalRepresentativeL had Vp ⟨a, left_mem_Icc.2 had.le⟩ = 0)
    (hVp_1 : TauCeti.W1p.intervalRepresentativeL had Vp ⟨d, right_mem_Icc.2 had.le⟩ = 0)
    (hVp_val_ae : (TauCeti.W1p.value Vp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ max (u x - w x) 0)
    (hVp_grad_ae : (TauCeti.W1p.gradient Vp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ {y | w y < u y}.indicator (TauCeti.W1p.gradient V) x)
    (hineq : ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo a d, isOpen_Ioo⟩ 2,
      φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo a d, isOpen_Ioo⟩ 2 →
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a d), 0 ≤ TauCeti.W1p.value φ x) →
      (∫ x in Set.Ioo a d,
        (TauCeti.W1p.gradient V x +
          (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x)))) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Set.Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
        TauCeti.W1p.value φ x) ≤ 0)
    {M₀ C₀ c_target h : ℝ} (hM₀_pos : 0 < M₀) (hh : 0 < h) (hC₀_pos : 0 < C₀)
    (hc_target_pos : 0 < c_target)
    {E_set : Set ℝ} (hE_sub : E_set ⊆ Ioo a d) (hE_meas : MeasurableSet E_set)
    (hE_mem : ∀ x ∈ Ioo a d, w x < u x → (C₀ ^ 2 * (u x - w x) < M₀ ↔ x ∈ E_set))
    (hbound_46 : ∀ x ∈ Ioo a d, w x < u x →
      (potentialInv (u x) - potentialInv (w x)) ^ 2 / (u x - w x) ≤ M₀)
    (hN_bound : M₀ / τ ^ 2 * (volume E_set).toReal ≤ c_target)
    (hcn : c_target ≤ ∫ x in Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
      (max (u x - w x) 0 / (max (u x - w x) 0 + h))) :
    let L_h : TauCeti.W1p volume ⟨Ioo a d, isOpen_Ioo⟩ 2 :=
      TauCeti.W1p.contDiffComp two_ne_top' (contDiff_logTest hh) (nnnorm_deriv_logTest_le hh)
        (logTest_zero h) Vp
    ‖TauCeti.W1p.gradient L_h‖ ≤ 2 * C₀ / τ * Real.sqrt (d - a) := by
  let Φ_h : TauCeti.W1p volume ⟨Ioo a d, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.contDiffComp two_ne_top' (contDiff_fracTest hh) (nnnorm_deriv_fracTest_le hh)
      (fracTest_zero h) Vp
  let L_h : TauCeti.W1p volume ⟨Ioo a d, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.contDiffComp two_ne_top' (contDiff_logTest hh) (nnnorm_deriv_logTest_le hh)
      (logTest_zero h) Vp
  let phiMap : C(Icc a d, ℝ) :=
    ⟨fun t ↦ fracTest h (TauCeti.W1p.intervalRepresentativeL had Vp t),
      (contDiff_fracTest hh).continuous.comp
        (TauCeti.W1p.intervalRepresentativeL had Vp).continuous⟩
  have hΦ_rep : TauCeti.W1p.intervalRepresentativeL had Φ_h = phiMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff had Φ_h phiMap).2
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae two_ne_top' (contDiff_fracTest hh)
      (nnnorm_deriv_fracTest_le hh) (fracTest_zero h) Vp,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL had Vp] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hΦ0 : Φ_h ∈ TauCeti.w1p0Submodule volume ⟨Ioo a d, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero two_ne_top' had,
      TauCeti.W1p.intervalTraceL_apply, hΦ_rep]
    apply Prod.ext
    · change fracTest h (TauCeti.W1p.intervalRepresentativeL had Vp
          ⟨a, left_mem_Icc.2 had.le⟩) = 0
      rw [hVp_0, fracTest_zero]
    · change fracTest h (TauCeti.W1p.intervalRepresentativeL had Vp
          ⟨d, right_mem_Icc.2 had.le⟩) = 0
      rw [hVp_1, fracTest_zero]
  have hΦ_val_ae : (TauCeti.W1p.value Φ_h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ max (u x - w x) 0 / (max (u x - w x) 0 + h) := by
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae two_ne_top' (contDiff_fracTest hh)
      (nnnorm_deriv_fracTest_le hh) (fracTest_zero h) Vp, hVp_val_ae] with x hx hVp
    rw [hx, hVp, fracTest_eq_of_nonneg hh (le_max_right _ _)]
  have hΦ_nonneg : ∀ᵐ x ∂volume.restrict (Ioo a d), 0 ≤ TauCeti.W1p.value Φ_h x := by
    filter_upwards [hΦ_val_ae] with x hx
    rw [hx]
    exact div_nonneg (le_max_right _ _) (by linarith [le_max_right (u x - w x) (0 : ℝ)])
  have hL_grad_ae : (TauCeti.W1p.gradient L_h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ (1 / (max (u x - w x) 0 + h)) * TauCeti.W1p.gradient Vp x := by
    filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae two_ne_top' (contDiff_logTest hh)
      (nnnorm_deriv_logTest_le hh) (logTest_zero h) Vp, hVp_val_ae] with x hx hVp
    rw [hx, hVp, (hasDerivAt_logTest hh _).deriv, logTestDeriv,
      max_eq_left (le_max_right _ _), smul_eq_mul]
  have hΦ_grad_ae : (TauCeti.W1p.gradient Φ_h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ h / (max (u x - w x) 0 + h) * TauCeti.W1p.gradient L_h x := by
    filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae two_ne_top' (contDiff_fracTest hh)
      (nnnorm_deriv_fracTest_le hh) (fracTest_zero h) Vp, hVp_val_ae, hL_grad_ae]
      with x hx hVp hLg
    rw [hx, hVp, (hasDerivAt_fracTest hh _).deriv, fracTestDeriv, hLg,
      max_eq_left (le_max_right _ _), smul_eq_mul, ← mul_assoc]
    congr 1
    set s := max (u x - w x) 0 + h
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, sq, mul_inv]
    ring
  have htest := hineq Φ_h hΦ0 hΦ_nonneg
  have hint_VPhi : (∫ x in Ioo a d, TauCeti.W1p.gradient V x * TauCeti.W1p.gradient Φ_h x) =
      h * ∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hΦ_grad_ae, hL_grad_ae, hVp_grad_ae] with x hΦg hLg hVpg
    rw [hΦg]
    by_cases hwu : w x < u x
    · have hm : x ∈ {y | w y < u y} := hwu
      have hVpg' : TauCeti.W1p.gradient Vp x = TauCeti.W1p.gradient V x := by
        rw [hVpg, indicator_of_mem hm]
      rw [hLg, hVpg']
      ring
    · have hm : x ∉ {y | w y < u y} := hwu
      have hVpg' : TauCeti.W1p.gradient Vp x = 0 := by rw [hVpg, indicator_of_notMem hm]
      rw [hLg, hVpg']
      ring
  have hint_reac : (∫ x in Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
      TauCeti.W1p.value Φ_h x) =
      ∫ x in Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
        (max (u x - w x) 0 / (max (u x - w x) 0 + h)) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hΦ_val_ae] with x hx
    rw [hx]
  have hint_drift_integrable : Integrable
      (fun x ↦ (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
        TauCeti.W1p.gradient Φ_h x) (volume.restrict (Ioo a d)) := by
    have h1 : Integrable (fun x ↦ TauCeti.W1p.gradient Φ_h x) (volume.restrict (Ioo a d)) :=
      (Lp.memLp (TauCeti.W1p.gradient Φ_h)).integrable Fact.out
    refine (h1.norm.const_mul (2 / τ)).mono' ?_ ?_
    · have hc : ContinuousOn
          (fun x ↦ 1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) (Ioo a d) := by
        have hcu : ContinuousOn (fun x ↦ τ * potentialInv (u x)) (Ioo a d) :=
          continuousOn_const.mul ((continuous_potentialInv.comp_continuousOn hu_cont).mono
            Ioo_subset_Icc_self)
        have hcw : ContinuousOn (fun x ↦ τ * potentialInv (w x)) (Ioo a d) :=
          continuousOn_const.mul ((continuous_potentialInv.comp_continuousOn hw_cont).mono
            Ioo_subset_Icc_self)
        refine (continuousOn_const.div hcu fun x _ ↦ ?_).sub
          (continuousOn_const.div hcw fun x _ ↦ ?_)
        · have : 1 ≤ potentialInv (u x) := one_le_potentialInv _; positivity
        · have : 1 ≤ potentialInv (w x) := one_le_potentialInv _; positivity
      exact (hc.aestronglyMeasurable measurableSet_Ioo).mul (Lp.aestronglyMeasurable _)
    · filter_upwards with x
      have hu1 : 1 ≤ potentialInv (u x) := one_le_potentialInv _
      have hw1 : 1 ≤ potentialInv (w x) := one_le_potentialInv _
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have ha : |1 / (τ * potentialInv (u x))| ≤ 1 / τ := by
        rw [abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
      have hb : |1 / (τ * potentialInv (w x))| ≤ 1 / τ := by
        rw [abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
      calc |1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))|
          ≤ |1 / (τ * potentialInv (u x))| + |1 / (τ * potentialInv (w x))| := abs_sub _ _
        _ ≤ 1 / τ + 1 / τ := add_le_add ha hb
        _ = 2 / τ := by ring
  have hint_VPhi_integrable : Integrable
      (fun x ↦ TauCeti.W1p.gradient V x * TauCeti.W1p.gradient Φ_h x)
      (volume.restrict (Ioo a d)) :=
    ((Lp.memLp (TauCeti.W1p.gradient V)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient Φ_h)))
  have hsplit_ineq : (∫ x in Ioo a d, TauCeti.W1p.gradient V x * TauCeti.W1p.gradient Φ_h x) +
      (∫ x in Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
        TauCeti.W1p.value Φ_h x) ≤
      -∫ x in Ioo a d, (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
        TauCeti.W1p.gradient Φ_h x := by
    have hadd := integral_add hint_VPhi_integrable hint_drift_integrable
    have hcongr : (∫ x in Ioo a d,
        (TauCeti.W1p.gradient V x +
          (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x)))) *
          TauCeti.W1p.gradient Φ_h x) =
        (∫ x in Ioo a d, TauCeti.W1p.gradient V x * TauCeti.W1p.gradient Φ_h x) +
        (∫ x in Ioo a d,
          (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
            TauCeti.W1p.gradient Φ_h x) := by
      rw [← hadd]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    linarith [hcongr]
  have hpointwise_drift : ∀ᵐ x ∂volume.restrict (Ioo a d),
      -(1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
        TauCeti.W1p.gradient Φ_h x ≤
      h * C₀ / τ * |TauCeti.W1p.gradient L_h x| +
        h / 2 * (TauCeti.W1p.gradient L_h x) ^ 2 +
        E_set.indicator (fun _ ↦ M₀ / (2 * τ ^ 2)) x := by
    filter_upwards [hΦ_grad_ae, hL_grad_ae, hVp_grad_ae, ae_restrict_mem measurableSet_Ioo]
      with x hΦg hLg hVpg hmem
    by_cases hwu : w x < u x
    · have hΦg' : TauCeti.W1p.gradient Φ_h x =
          h / ((u x - w x) + h) * TauCeti.W1p.gradient L_h x := by
        rw [hΦg, max_eq_left (sub_pos.2 hwu).le]
      have hdiff_eq : -(1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) =
          (potentialInv (u x) - potentialInv (w x)) /
            (τ * potentialInv (u x) * potentialInv (w x)) := by
        have hu1 : 0 < potentialInv (u x) := zero_lt_one.trans_le (one_le_potentialInv _)
        have hw1 : 0 < potentialInv (w x) := zero_lt_one.trans_le (one_le_potentialInv _)
        field_simp
        ring
      have hfu_pos : 0 ≤ potentialInv (u x) - potentialInv (w x) :=
        sub_nonneg.2 (monotone_potentialInv hwu.le)
      have hden : τ ≤ τ * potentialInv (u x) * potentialInv (w x) := by
        have : 1 ≤ potentialInv (u x) * potentialInv (w x) :=
          one_le_mul_of_one_le_of_one_le (one_le_potentialInv _) (one_le_potentialInv _)
        nlinarith
      have hleft_le : -(1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
          TauCeti.W1p.gradient Φ_h x ≤
          (h / τ) * ((potentialInv (u x) - potentialInv (w x)) / ((u x - w x) + h)) *
            |TauCeti.W1p.gradient L_h x| := by
        rw [hdiff_eq, hΦg']
        have hpos_coef : 0 ≤ (potentialInv (u x) - potentialInv (w x)) /
            (τ * potentialInv (u x) * potentialInv (w x)) * (h / (u x - w x + h)) := by
          have : 0 < u x - w x + h := by linarith [sub_pos.2 hwu]
          have : 0 < τ * potentialInv (u x) * potentialInv (w x) := by
            have := one_le_potentialInv (u x); have := one_le_potentialInv (w x); positivity
          positivity
        calc (potentialInv (u x) - potentialInv (w x)) /
              (τ * potentialInv (u x) * potentialInv (w x)) *
              (h / (u x - w x + h) * TauCeti.W1p.gradient L_h x)
            = ((potentialInv (u x) - potentialInv (w x)) /
                (τ * potentialInv (u x) * potentialInv (w x)) * (h / (u x - w x + h))) *
                TauCeti.W1p.gradient L_h x := by ring
          _ ≤ ((potentialInv (u x) - potentialInv (w x)) /
                (τ * potentialInv (u x) * potentialInv (w x)) * (h / (u x - w x + h))) *
                |TauCeti.W1p.gradient L_h x| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hpos_coef
          _ ≤ (h / τ * ((potentialInv (u x) - potentialInv (w x)) / (u x - w x + h))) *
                |TauCeti.W1p.gradient L_h x| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hdiv_le : (potentialInv (u x) - potentialInv (w x)) /
                  (τ * potentialInv (u x) * potentialInv (w x)) ≤
                  (potentialInv (u x) - potentialInv (w x)) / τ :=
                div_le_div_of_nonneg_left hfu_pos hτ hden
              have hnonneg2 : 0 ≤ h / (u x - w x + h) :=
                div_nonneg hh.le (by linarith [sub_pos.2 hwu])
              calc (potentialInv (u x) - potentialInv (w x)) /
                    (τ * potentialInv (u x) * potentialInv (w x)) * (h / (u x - w x + h))
                  ≤ (potentialInv (u x) - potentialInv (w x)) / τ * (h / (u x - w x + h)) :=
                    mul_le_mul_of_nonneg_right hdiv_le hnonneg2
                _ = h / τ * ((potentialInv (u x) - potentialInv (w x)) / (u x - w x + h)) := by
                    ring
      have hstep := pointwise_drift_bound_step (gL := TauCeti.W1p.gradient L_h x)
        hτ hh (sub_pos.2 hwu) hfu_pos hC₀_pos.le (hbound_46 x hmem hwu)
      by_cases hxE : x ∈ E_set
      · have hcond : C₀ ^ 2 * (u x - w x) < M₀ := (hE_mem x hmem hwu).2 hxE
        rw [ite_eq_left_iff.2 fun hn ↦ (hn hcond).elim] at hstep
        rw [indicator_of_mem hxE]
        exact hleft_le.trans hstep
      · have hcond : ¬ C₀ ^ 2 * (u x - w x) < M₀ := fun hlt ↦ hxE ((hE_mem x hmem hwu).1 hlt)
        rw [ite_eq_right_iff.2 fun h ↦ (hcond h).elim] at hstep
        rw [indicator_of_notMem hxE, add_zero]
        exact hleft_le.trans hstep
    · have hVpg' : TauCeti.W1p.gradient Vp x = 0 := by rw [hVpg, indicator_of_notMem hwu]
      have hLg' : TauCeti.W1p.gradient L_h x = 0 := by rw [hLg, hVpg', mul_zero]
      have hΦg' : TauCeti.W1p.gradient Φ_h x = 0 := by rw [hΦg, hLg', mul_zero]
      rw [hΦg', hLg', mul_zero, abs_zero, mul_zero, sq, mul_zero, mul_zero, zero_add, zero_add]
      exact indicator_nonneg (fun _ _ ↦ div_nonneg hM₀_pos.le (by positivity)) _
  have hint_1 : Integrable (fun x ↦ h * C₀ / τ * |TauCeti.W1p.gradient L_h x|)
      (volume.restrict (Ioo a d)) :=
    ((Lp.memLp (TauCeti.W1p.gradient L_h)).integrable Fact.out).norm.const_mul _
  have hint_2_sq : Integrable (fun x ↦ (TauCeti.W1p.gradient L_h x) ^ 2)
      (volume.restrict (Ioo a d)) :=
    ((Lp.memLp (TauCeti.W1p.gradient L_h)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient L_h))).congr
      (Eventually.of_forall fun x ↦ (sq (TauCeti.W1p.gradient L_h x)).symm)
  have hint_2 : Integrable (fun x ↦ h / 2 * (TauCeti.W1p.gradient L_h x) ^ 2)
      (volume.restrict (Ioo a d)) :=
    hint_2_sq.const_mul (h / 2)
  have hconst_3 : IntegrableOn (fun _ : ℝ ↦ M₀ / (2 * τ ^ 2)) (Ioo a d) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_3 : Integrable (E_set.indicator (fun _ ↦ M₀ / (2 * τ ^ 2)))
      (volume.restrict (Ioo a d)) :=
    hconst_3.indicator hE_meas
  have hint_neg_drift : -∫ x in Ioo a d,
      (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
        TauCeti.W1p.gradient Φ_h x ≤
      h * C₀ / τ * (∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|) +
      h / 2 * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) +
      M₀ / (2 * τ ^ 2) * (volume E_set).toReal := by
    have hmono := MeasureTheory.integral_mono_ae hint_drift_integrable.neg
      ((hint_1.add hint_2).add hint_3) (by
        filter_upwards [hpointwise_drift] with x hx
        simpa only [Pi.neg_apply, Pi.add_apply, neg_mul] using hx)
    have hadd12 : Integrable
        (fun x ↦ h * C₀ / τ * |TauCeti.W1p.gradient L_h x| +
          h / 2 * (TauCeti.W1p.gradient L_h x) ^ 2) (volume.restrict (Ioo a d)) :=
      hint_1.add hint_2
    dsimp only [Pi.neg_apply, Pi.add_apply] at hmono
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_add hadd12 hint_3,
      MeasureTheory.integral_add hint_1 hint_2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, setIntegral_indicator hE_meas,
      inter_eq_self_of_subset_right hE_sub, setIntegral_const, smul_eq_mul, Measure.real] at hmono
    calc -∫ x in Ioo a d,
          (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
            TauCeti.W1p.gradient Φ_h x
        ≤ h * C₀ / τ * (∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|) +
            h / 2 * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) +
            (volume E_set).toReal * (M₀ / (2 * τ ^ 2)) := hmono
      _ = h * C₀ / τ * (∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|) +
            h / 2 * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) +
            M₀ / (2 * τ ^ 2) * (volume E_set).toReal := by ring
  have hE_half : M₀ / (2 * τ ^ 2) * (volume E_set).toReal ≤ c_target / 2 := by
    have : M₀ / (2 * τ ^ 2) * (volume E_set).toReal =
        (M₀ / τ ^ 2 * (volume E_set).toReal) / 2 := by ring
    linarith
  have hL2_main : h * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) ≤
      2 * h * C₀ / τ * (∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|) := by
    have h2 : h * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) +
        (∫ x in Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
          (max (u x - w x) 0 / (max (u x - w x) 0 + h))) ≤
        -∫ x in Ioo a d, (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x))) *
          TauCeti.W1p.gradient Φ_h x := by
      rw [← hint_VPhi, ← hint_reac]; exact hsplit_ineq
    have hhalf : h * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) -
        h / 2 * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) ≤
        h * C₀ / τ * (∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|) := by
      linarith [hc_target_pos, hcn, h2, hint_neg_drift, hE_half]
    calc h * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2)
        = 2 * (h * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2) -
            h / 2 * (∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2)) := by ring
      _ ≤ 2 * (h * C₀ / τ * (∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|)) :=
          mul_le_mul_of_nonneg_left hhalf zero_le_two
      _ = 2 * h * C₀ / τ * (∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|) := by ring
  have hL2_div : ∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2 ≤
      2 * C₀ / τ * ∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x| := by
    have hmul : h * ∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2 ≤
        h * (2 * C₀ / τ * ∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x|) :=
      hL2_main.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hh
  have hCS := integral_abs_gradient_le_sqrt_mul_norm had L_h
  have hnorm_sq' : ‖TauCeti.W1p.gradient L_h‖ ^ 2 ≤
      (2 * C₀ / τ * Real.sqrt (d - a)) * ‖TauCeti.W1p.gradient L_h‖ := by
    have h1 : ‖TauCeti.W1p.gradient L_h‖ ^ 2 =
        ∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2 := by
      have h0 : (∫ x in Ioo a d, ‖TauCeti.W1p.gradient L_h x‖ ^ 2) =
          ‖TauCeti.W1p.gradient L_h‖ ^ 2 :=
        TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq L_h
      have hcon : (∫ x in Ioo a d, ‖TauCeti.W1p.gradient L_h x‖ ^ 2) =
          ∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2 := by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change ‖TauCeti.W1p.gradient L_h x‖ ^ 2 = (TauCeti.W1p.gradient L_h x) ^ 2
        rw [Real.norm_eq_abs, sq_abs]
      exact h0.symm.trans hcon
    rw [h1]
    calc ∫ x in Ioo a d, (TauCeti.W1p.gradient L_h x) ^ 2
        ≤ 2 * C₀ / τ * ∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x| := hL2_div
      _ ≤ 2 * C₀ / τ * (Real.sqrt (d - a) * ‖TauCeti.W1p.gradient L_h‖) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = (2 * C₀ / τ * Real.sqrt (d - a)) * ‖TauCeti.W1p.gradient L_h‖ := by ring
  dsimp only
  by_cases h0 : ‖TauCeti.W1p.gradient L_h‖ = 0
  · rw [show ‖TauCeti.W1p.gradient L_h‖ = 0 from h0]
    positivity
  · have hpos : 0 < ‖TauCeti.W1p.gradient L_h‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [sq] at hnorm_sq'
    exact le_of_mul_le_mul_right hnorm_sq' hpos

/-- **Degenerate elliptic comparison principle on `[a, d]`**:
for `a < d`, `τ > 0`, and `u, w : ℝ → ℝ` with `1 / 2 ≤ u` and `1 / 2 ≤ w` on `[a, d]`, if
`u a ≤ w a` and `u d ≤ w d` and `V := u - w` satisfies the weak degenerate elliptic differential
inequality `V'' - (f(u) - f(w)) + (1 / (τ f(u)) - 1 / (τ f(w)))' ≥ 0` on `(a, d)` against every
nonnegative test function `φ ∈ H¹₀(a, d)`, then `u x ≤ w x` for all `x ∈ [a, d]`. -/
theorem degenerate_elliptic_comparison {a d τ : ℝ} (had : a < d) (hτ : 0 < τ)
    {u w : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a d)) (hw_cont : ContinuousOn w (Set.Icc a d))
    (hu_half : ∀ x ∈ Set.Icc a d, 1 / 2 ≤ u x) (hw_half : ∀ x ∈ Set.Icc a d, 1 / 2 ≤ w x)
    (ha_le : u a ≤ w a) (hd_le : u d ≤ w d)
    (V : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo a d, isOpen_Ioo⟩ 2)
    (hVrep : ∀ x (hx : x ∈ Set.Icc a d),
      u x - w x = TauCeti.W1p.intervalRepresentativeL had V ⟨x, hx⟩)
    (hineq : ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo a d, isOpen_Ioo⟩ 2,
      φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo a d, isOpen_Ioo⟩ 2 →
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a d), 0 ≤ TauCeti.W1p.value φ x) →
      (∫ x in Set.Ioo a d,
        (TauCeti.W1p.gradient V x +
          (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x)))) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Set.Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
        TauCeti.W1p.value φ x) ≤ 0) :
    ∀ x ∈ Set.Icc a d, u x ≤ w x := by
  classical
  -- Step 1: Compactness gives `M ≥ 1` with `u ≤ potentialF M` on `[a, d]`.
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_potentialInv.comp_continuousOn hu_cont)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_potentialInv.comp_continuousOn hw_cont)
  set M : ℝ := max 1 (max Mu Mw)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hu_le_FM : ∀ x ∈ Icc a d, u x ≤ potentialF M := by
    intro x hx
    rw [← potentialInv_le_iff hM1]
    exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hMu x hx)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  -- Step 2: Construct `Vp = (V)⁺ ∈ H¹₀(a, d)`.
  let Vp : TauCeti.W1p volume ⟨Ioo a d, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.posPart two_ne_top' V
  let vpMap : C(Icc a d, ℝ) :=
    ⟨fun t ↦ max (u t.1 - w t.1) 0,
      ((hu_cont.sub hw_cont).sup continuousOn_const).domRestrict⟩
  have hVp_rep : TauCeti.W1p.intervalRepresentativeL had Vp = vpMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff had Vp vpMap).2
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL had V,
      Lp.coeFn_posPart (TauCeti.W1p.value V), ae_restrict_mem measurableSet_Ioo]
      with x hx hpos hmem
    have hxicc : x ∈ Icc a d := Ioo_subset_Icc_self hmem
    rw [TauCeti.W1p.value_posPart, hpos, hx, projIcc_of_mem had.le hxicc, ← hVrep x hxicc]
    rfl
  have hVp0 : Vp ∈ TauCeti.w1p0Submodule volume ⟨Ioo a d, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero two_ne_top' had,
      TauCeti.W1p.intervalTraceL_apply, hVp_rep]
    apply Prod.ext
    · change max (u a - w a) 0 = 0
      exact max_eq_right (sub_nonpos.2 ha_le)
    · change max (u d - w d) 0 = 0
      exact max_eq_right (sub_nonpos.2 hd_le)
  have hVp_trace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule had hVp0
  rw [TauCeti.W1p.intervalTraceL_apply] at hVp_trace
  have hVp_0 : TauCeti.W1p.intervalRepresentativeL had Vp ⟨a, left_mem_Icc.2 had.le⟩ = 0 :=
    congrArg Prod.fst hVp_trace
  have hVp_1 : TauCeti.W1p.intervalRepresentativeL had Vp ⟨d, right_mem_Icc.2 had.le⟩ = 0 :=
    congrArg Prod.snd hVp_trace
  have hVp_val_ae : (TauCeti.W1p.value Vp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ max (u x - w x) 0 := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL had Vp,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, hVp_rep, projIcc_of_mem had.le (Ioo_subset_Icc_self hmem)]
    rfl
  have hV_val_ae : (TauCeti.W1p.value V : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ u x - w x := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL had V,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, projIcc_of_mem had.le (Ioo_subset_Icc_self hmem), ← hVrep x (Ioo_subset_Icc_self hmem)]
  have hVp_grad_ae : (TauCeti.W1p.gradient Vp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a d)]
      fun x ↦ {y | w y < u y}.indicator (TauCeti.W1p.gradient V) x := by
    filter_upwards [TauCeti.W1p.gradient_posPart_ae two_ne_top' V, hV_val_ae] with x hx hVx
    rw [hx]
    by_cases hgt : 0 < u x - w x
    · have h1 : x ∈ {y | 0 < TauCeti.W1p.value V y} := by
        change 0 < TauCeti.W1p.value V x; rwa [hVx]
      have h2 : x ∈ {y | w y < u y} := sub_pos.1 hgt
      rw [indicator_of_mem h1, indicator_of_mem h2]
    · have h1 : x ∉ {y | 0 < TauCeti.W1p.value V y} := by
        change ¬ (0 < TauCeti.W1p.value V x); rwa [hVx]
      have h2 : x ∉ {y | w y < u y} := fun h ↦ hgt (sub_pos.2 h)
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  -- Step 3: Suppose for contradiction that `u ≤ w` fails somewhere on `[a, d]`.
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, hx₀_gt⟩ := hnot
  obtain ⟨⟨y₀, hy₀, hy₀_gt⟩, hc_pos_int, hg_tendsto⟩ :=
    comparison_fdiff_tendsto hu_cont hw_cont hu_half hw_half ha_le hd_le hx₀ hx₀_gt
  -- Step 4: Set `M₀ = 2 * M³ / (M + 1)` (`\eqref{eq46}`) and fix `C₀`.
  set M₀ : ℝ := 2 * M ^ 3 / (M + 1)
  have hM₀_pos : 0 < M₀ := by positivity
  have hbound_46 : ∀ x ∈ Ioo a d, w x < u x →
      (potentialInv (u x) - potentialInv (w x)) ^ 2 / (u x - w x) ≤ M₀ := by
    intro x hx hwu
    have hxicc : x ∈ Icc a d := Ioo_subset_Icc_self hx
    have hsq := potentialInv_sub_sq_le (hw_half x hxicc) hwu.le hM1 (hu_le_FM x hxicc)
    exact (div_le_iff₀ (sub_pos.2 hwu)).2 (by linarith)
  set c_target : ℝ :=
    (∫ x in Ioo a d, if w x < u x then potentialInv (u x) - potentialInv (w x) else 0) / 2
  have hc_target_pos : 0 < c_target := by positivity
  let E_set : ℝ → Set ℝ := fun C ↦ {x ∈ Ioo a d | w x < u x ∧ C ^ 2 * (u x - w x) < M₀}
  have hE_meas : ∀ C : ℝ, MeasurableSet (E_set C) := by
    intro C
    have h1 : IsOpen {x ∈ Ioo a d | w x < u x ∧ C ^ 2 * (u x - w x) < M₀} := by
      have hdiff_cont : ContinuousOn (fun x ↦ u x - w x) (Ioo a d) :=
        (hu_cont.sub hw_cont).mono Ioo_subset_Icc_self
      rw [isOpen_iff_mem_nhds]
      intro y hy
      have hy' : 0 < u y - w y ∧ C ^ 2 * (u y - w y) < M₀ := ⟨sub_pos.2 hy.2.1, hy.2.2⟩
      have h1_nhds : ∀ᶠ x in 𝓝[Ioo a d] y, 0 < u x - w x :=
        (hdiff_cont y hy.1).eventually (isOpen_Ioi.mem_nhds hy'.1)
      have h2_nhds : ∀ᶠ x in 𝓝[Ioo a d] y, C ^ 2 * (u x - w x) < M₀ :=
        ((continuous_const.mul continuous_id).continuousAt.comp_continuousWithinAt
          (hdiff_cont y hy.1)).eventually (isOpen_Iio.mem_nhds hy'.2)
      have hcomb : {x | w x < u x ∧ C ^ 2 * (u x - w x) < M₀} ∈ 𝓝[Ioo a d] y := by
        filter_upwards [h1_nhds, h2_nhds] with x hx1 hx2 using ⟨sub_pos.1 hx1, hx2⟩
      rw [nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds hy.1)] at hcomb
      exact inter_mem (isOpen_Ioo.mem_nhds hy.1) hcomb
    exact h1.measurableSet
  have hE_anti : Antitone (fun n : ℕ ↦ E_set ((n : ℝ) + 1)) := by
    intro m n hmn x hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    have hpow : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by gcongr) 2
    have hpos : 0 ≤ u x - w x := (sub_pos.2 hx.2.1).le
    have hmul : ((m : ℝ) + 1) ^ 2 * (u x - w x) ≤ ((n : ℝ) + 1) ^ 2 * (u x - w x) :=
      mul_le_mul_of_nonneg_right hpow hpos
    exact lt_of_le_of_lt hmul hx.2.2
  have hE_inter : ⋂ n : ℕ, E_set ((n : ℝ) + 1) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hwu : w x < u x
    · obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (M₀ / (u x - w x)))
      refine ⟨n, fun hx ↦ ?_⟩
      have hlt : M₀ / (u x - w x) < ((n : ℝ) + 1) ^ 2 := by
        have hsq : Real.sqrt (M₀ / (u x - w x)) < (n : ℝ) + 1 := by linarith
        have hsq2 : Real.sqrt (M₀ / (u x - w x)) ^ 2 < ((n : ℝ) + 1) ^ 2 :=
          pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num)
        rwa [Real.sq_sqrt (div_nonneg hM₀_pos.le (sub_pos.2 hwu).le)] at hsq2
      have hmul := (div_lt_iff₀ (sub_pos.2 hwu)).1 hlt
      linarith [hx.2.2]
    · exact ⟨0, fun hx ↦ hwu hx.2.1⟩
  have hE_fin : ∀ n : ℕ, volume (E_set ((n : ℝ) + 1)) ≠ ⊤ := fun n ↦
    ((measure_mono (fun _ (hx : _ ∈ E_set _) ↦ hx.1)).trans_lt measure_Ioo_lt_top).ne
  have hE_tendsto : Tendsto (fun n : ℕ ↦ volume (E_set ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hE_meas _).nullMeasurableSet) hE_anti ⟨0, hE_fin 0⟩
    rw [hE_inter, measure_empty] at hlim
    exact hlim
  have hE_tendsto_real : Tendsto (fun n : ℕ ↦ (volume (E_set ((n : ℝ) + 1))).toReal)
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_iff hE_fin ENNReal.zero_ne_top).2 hE_tendsto
  obtain ⟨N, hN⟩ := ((hE_tendsto_real.const_mul (M₀ / τ ^ 2)).eventually
    (Iic_mem_nhds (by simpa only [mul_zero] using hc_target_pos))).exists
  set C₀ : ℝ := (N : ℝ) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  -- Step 5–7: Combine the dominated-convergence tail and uniform `L²` gradient bound for `L_{h_n}`.
  have hge_c : ∀ᶠ n : ℕ in atTop,
      c_target ≤ ∫ x in Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
        (max (u x - w x) 0 / (max (u x - w x) 0 + 1 / ((n : ℝ) + 1))) :=
    hg_tendsto.eventually
      (Ici_mem_nhds (by
        change c_target < ∫ x in Ioo a d,
          if w x < u x then potentialInv (u x) - potentialInv (w x) else 0
        dsimp [c_target]; linarith))
  have hVp_y₀ : 0 < u y₀ - w y₀ := sub_pos.2 hy₀_gt
  set C_bd : ℝ := 2 * C₀ / τ * (d - a)
  have hL_ptwise : ∀ n : ℕ,
      c_target ≤ ∫ x in Ioo a d, (potentialInv (u x) - potentialInv (w x)) *
        (max (u x - w x) 0 / (max (u x - w x) 0 + 1 / ((n : ℝ) + 1))) →
      Real.log (1 + (u y₀ - w y₀) * ((n : ℝ) + 1)) ≤ C_bd := by
    intro n hcn
    set h : ℝ := 1 / ((n : ℝ) + 1)
    have hh : 0 < h := by positivity
    let L_h : TauCeti.W1p volume ⟨Ioo a d, isOpen_Ioo⟩ 2 :=
      TauCeti.W1p.contDiffComp two_ne_top' (contDiff_logTest hh) (nnnorm_deriv_logTest_le hh)
        (logTest_zero h) Vp
    let lMap : C(Icc a d, ℝ) :=
      ⟨fun t ↦ logTest h (TauCeti.W1p.intervalRepresentativeL had Vp t),
        (contDiff_logTest hh).continuous.comp
          (TauCeti.W1p.intervalRepresentativeL had Vp).continuous⟩
    have hL_rep : TauCeti.W1p.intervalRepresentativeL had L_h = lMap := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff had L_h lMap).2
      filter_upwards [TauCeti.W1p.value_contDiffComp_ae two_ne_top' (contDiff_logTest hh)
        (nnnorm_deriv_logTest_le hh) (logTest_zero h) Vp,
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL had Vp] with x hx1 hx2
      rw [hx1, hx2]; rfl
    have hL_a : TauCeti.W1p.intervalRepresentativeL had L_h ⟨a, left_mem_Icc.2 had.le⟩ = 0 := by
      rw [hL_rep]
      change logTest h (TauCeti.W1p.intervalRepresentativeL had Vp ⟨a, left_mem_Icc.2 had.le⟩) = 0
      rw [hVp_0, logTest_zero]
    have hL_y₀ : TauCeti.W1p.intervalRepresentativeL had L_h
        ⟨y₀, Ioo_subset_Icc_self hy₀⟩ = Real.log (1 + (u y₀ - w y₀) * ((n : ℝ) + 1)) := by
      rw [hL_rep]
      change logTest h
          (TauCeti.W1p.intervalRepresentativeL had Vp ⟨y₀, Ioo_subset_Icc_self hy₀⟩) = _
      rw [hVp_rep]
      change logTest h (max (u y₀ - w y₀) 0) = _
      rw [max_eq_left hVp_y₀.le, logTest_eq_of_nonneg hh hVp_y₀.le]
      congr 1
      dsimp [h]
      rw [div_div_eq_mul_div, div_one]
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub had L_h
      ⟨a, left_mem_Icc.2 had.le⟩ ⟨y₀, Ioo_subset_Icc_self hy₀⟩
    rw [hL_a, hL_y₀, sub_zero] at hftc
    have hy₀_a : a ≤ y₀ := hy₀.1.le
    have hy₀_d : y₀ ≤ d := hy₀.2.le
    have hint_grad : IntegrableOn (fun x ↦ |TauCeti.W1p.gradient L_h x|) (Ioo a d) :=
      ((Lp.memLp (TauCeti.W1p.gradient L_h)).integrable Fact.out).norm
    have hCS_int := integral_abs_gradient_le_sqrt_mul_norm had L_h
    have hgrad_bd := comparison_log_grad_bound had hτ hu_cont hw_cont V Vp hVp_0 hVp_1
      hVp_val_ae hVp_grad_ae hineq hM₀_pos hh hC₀_pos hc_target_pos
      (fun _ (hx : _ ∈ E_set C₀) ↦ hx.1) (hE_meas C₀)
      (fun x hx hwu ↦ ⟨fun hlt ↦ ⟨hx, hwu, hlt⟩, fun h ↦ h.2.2⟩)
      hbound_46 hN hcn
    calc Real.log (1 + (u y₀ - w y₀) * ((n : ℝ) + 1))
        = ∫ x in a..y₀, TauCeti.W1p.gradient L_h x := hftc.symm
      _ ≤ |∫ x in a..y₀, TauCeti.W1p.gradient L_h x| := le_abs_self _
      _ ≤ ∫ x in a..y₀, |TauCeti.W1p.gradient L_h x| :=
            intervalIntegral.abs_integral_le_integral_abs hy₀_a
      _ = ∫ x in Ioc a y₀, |TauCeti.W1p.gradient L_h x| := intervalIntegral.integral_of_le hy₀_a
      _ = ∫ x in Ioo a y₀, |TauCeti.W1p.gradient L_h x| := integral_Ioc_eq_integral_Ioo
      _ ≤ ∫ x in Ioo a d, |TauCeti.W1p.gradient L_h x| :=
            setIntegral_mono_set hint_grad
              (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall (Ioo_subset_Ioo_right hy₀_d))
      _ ≤ Real.sqrt (d - a) * ‖TauCeti.W1p.gradient L_h‖ := hCS_int
      _ ≤ Real.sqrt (d - a) * (2 * C₀ / τ * Real.sqrt (d - a)) :=
            mul_le_mul_of_nonneg_left hgrad_bd (Real.sqrt_nonneg _)
      _ = C_bd := by
            dsimp [C_bd]
            rw [← mul_assoc, mul_comm (Real.sqrt (d - a)) (2 * C₀ / τ), mul_assoc,
              Real.mul_self_sqrt (sub_pos.2 had).le]
  have hlog_unbounded : Tendsto (fun n : ℕ ↦ Real.log (1 + (u y₀ - w y₀) * ((n : ℝ) + 1)))
      atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    exact tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hVp_y₀)
  obtain ⟨n₀, hn₀_c, hn₀_big⟩ :=
    (hge_c.and (hlog_unbounded.eventually (eventually_gt_atTop C_bd))).exists
  linarith [hL_ptwise n₀ hn₀_c]

private theorem transformed_weak_sub_eq {τ : ℝ} (hτ : 0 < τ) {b u₁ u₂ : ℝ → ℝ}
    (hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hu₁_cont : ContinuousOn u₁ (Icc (0 : ℝ) 1)) (hu₂_cont : ContinuousOn u₂ (Icc (0 : ℝ) 1))
    {W₁ W₂ φ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hweak₁ : (∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient W₁ x + 1 / (τ * potentialInv (u₁ x))) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Ioo (0 : ℝ) 1, (potentialInv (u₁ x) - b x) * TauCeti.W1p.value φ x) = 0)
    (hweak₂ : (∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient W₂ x + 1 / (τ * potentialInv (u₂ x))) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Ioo (0 : ℝ) 1, (potentialInv (u₂ x) - b x) * TauCeti.W1p.value φ x) = 0) :
    (∫ x in Ioo (0 : ℝ) 1,
      (TauCeti.W1p.gradient (W₁ - W₂) x +
        (1 / (τ * potentialInv (u₁ x)) - 1 / (τ * potentialInv (u₂ x)))) *
        TauCeti.W1p.gradient φ x) +
    (∫ x in Ioo (0 : ℝ) 1,
      (potentialInv (u₁ x) - potentialInv (u₂ x)) * TauCeti.W1p.value φ x) = 0 := by
  have hint_grad : ∀ (W : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
      (u : ℝ → ℝ), ContinuousOn u (Icc (0 : ℝ) 1) →
      Integrable (fun x ↦
        (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (u x))) *
          TauCeti.W1p.gradient φ x) (volume.restrict (Ioo 0 1)) := by
    intro W u hu_cont
    have h1 : Integrable (fun x ↦ TauCeti.W1p.gradient W x * TauCeti.W1p.gradient φ x)
        (volume.restrict (Ioo 0 1)) :=
      (Lp.memLp (TauCeti.W1p.gradient W)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient φ))
    have h2 : Integrable (fun x ↦ 1 / (τ * potentialInv (u x)) * TauCeti.W1p.gradient φ x)
        (volume.restrict (Ioo 0 1)) := by
      have hφg := (Lp.memLp (TauCeti.W1p.gradient φ)).integrable Fact.out
      refine (hφg.norm.const_mul (1 / τ)).mono' ?_ ?_
      · have hc : ContinuousOn (fun x ↦ 1 / (τ * potentialInv (u x))) (Ioo 0 1) := by
          refine continuousOn_const.div (continuousOn_const.mul
            ((continuous_potentialInv.comp_continuousOn hu_cont).mono
              Ioo_subset_Icc_self)) fun x _ ↦ ?_
          have : 1 ≤ potentialInv (u x) := one_le_potentialInv _
          positivity
        exact (hc.aestronglyMeasurable measurableSet_Ioo).mul (Lp.aestronglyMeasurable _)
      · filter_upwards with x
        have : 1 ≤ potentialInv (u x) := one_le_potentialInv _
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)) (abs_nonneg _)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hint_val : ∀ u : ℝ → ℝ, ContinuousOn u (Icc (0 : ℝ) 1) →
      Integrable (fun x ↦ (potentialInv (u x) - b x) * TauCeti.W1p.value φ x)
        (volume.restrict (Ioo 0 1)) := by
    intro u hu_cont
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_potentialInv.comp_continuousOn hu_cont)
    have hmu : MemLp (fun x ↦ potentialInv (u x)) 2 (volume.restrict (Ioo 0 1)) := by
      refine (memLp_const Mu).mono ?_ ?_
      · exact ((continuous_potentialInv.comp_continuousOn hu_cont).mono
          Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hMu x (Ioo_subset_Icc_self hx)).trans (le_abs_self Mu)
    exact (hmu.sub hb2).integrable_mul (Lp.memLp (TauCeti.W1p.value φ))
  have hsub_grad_ae : (TauCeti.W1p.gradient (W₁ - W₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      ⇑(TauCeti.W1p.gradient W₁) - ⇑(TauCeti.W1p.gradient W₂) := by
    rw [TauCeti.W1p.gradient_sub W₁ W₂]
    exact Lp.coeFn_sub _ _
  have hsub_grad : (∫ x in Ioo (0 : ℝ) 1,
      (TauCeti.W1p.gradient (W₁ - W₂) x +
        (1 / (τ * potentialInv (u₁ x)) - 1 / (τ * potentialInv (u₂ x)))) *
        TauCeti.W1p.gradient φ x) =
      (∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient W₁ x + 1 / (τ * potentialInv (u₁ x))) *
          TauCeti.W1p.gradient φ x) -
      (∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient W₂ x + 1 / (τ * potentialInv (u₂ x))) *
          TauCeti.W1p.gradient φ x) := by
    rw [← integral_sub (hint_grad W₁ u₁ hu₁_cont) (hint_grad W₂ u₂ hu₂_cont)]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hsub_grad_ae] with x hxg
    rw [hxg]
    dsimp
    ring
  have hsub_val : (∫ x in Ioo (0 : ℝ) 1,
      (potentialInv (u₁ x) - potentialInv (u₂ x)) * TauCeti.W1p.value φ x) =
      (∫ x in Ioo (0 : ℝ) 1, (potentialInv (u₁ x) - b x) * TauCeti.W1p.value φ x) -
      (∫ x in Ioo (0 : ℝ) 1, (potentialInv (u₂ x) - b x) * TauCeti.W1p.value φ x) := by
    rw [← integral_sub (hint_val u₁ hu₁_cont) (hint_val u₂ hu₂_cont)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsub_grad, hsub_val]
  linarith

/-- **Uniqueness of interior subsonic solutions**: for any `τ > 0` and subsonic doping profile
`b ∈ L^∞(0, 1)` (`1 < dopingLower b`), any two interior subsonic weak solutions `ρ₁, ρ₂` coincide
everywhere on `[0, 1]`. -/
theorem eqOn_of_isInteriorSubsonicSolution {τ : ℝ} (hτ : 0 < τ) {b ρ₁ ρ₂ : ℝ → ℝ}
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol₁ : IsInteriorSubsonicSolution τ b ρ₁)
    (hsol₂ : IsInteriorSubsonicSolution τ b ρ₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Icc (0 : ℝ) 1) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  have hw₁ : IsTransformedWeakSolution τ b (transformedPotential ρ₁) :=
    hsol₁.isTransformedWeakSolution
  have hw₂ : IsTransformedWeakSolution τ b (transformedPotential ρ₂) :=
    hsol₂.isTransformedWeakSolution
  have hw₁_cont : ContinuousOn (transformedPotential ρ₁) (Icc (0 : ℝ) 1) := hw₁.continuousOn
  have hw₂_cont : ContinuousOn (transformedPotential ρ₂) (Icc (0 : ℝ) 1) := hw₂.continuousOn
  obtain ⟨hw₁_half, hw₁_0, hw₁_1, W₁, _, hW₁_rep, hweak₁⟩ :=
    (isTransformedWeakSolution_def τ b (transformedPotential ρ₁)).mp hw₁
  obtain ⟨hw₂_half, hw₂_0, hw₂_1, W₂, _, hW₂_rep, hweak₂⟩ :=
    (isTransformedWeakSolution_def τ b (transformedPotential ρ₂)).mp hw₂
  have hcomp₁₂ : ∀ x ∈ Icc (0 : ℝ) 1, transformedPotential ρ₁ x ≤ transformedPotential ρ₂ x := by
    refine degenerate_elliptic_comparison zero_lt_one hτ hw₁_cont hw₂_cont hw₁_half hw₂_half
      (by rw [hw₁_0, hw₂_0]) (by rw [hw₁_1, hw₂_1]) (W₁ - W₂) ?_ ?_
    · intro x hx
      rw [map_sub, ContinuousMap.sub_apply, ← hW₁_rep x hx, ← hW₂_rep x hx]
      ring
    · intro φ hφ0 _
      exact (transformed_weak_sub_eq hτ hb2 hw₁_cont hw₂_cont (hweak₁ φ hφ0) (hweak₂ φ hφ0)).le
  have hcomp₂₁ : ∀ x ∈ Icc (0 : ℝ) 1, transformedPotential ρ₂ x ≤ transformedPotential ρ₁ x := by
    refine degenerate_elliptic_comparison zero_lt_one hτ hw₂_cont hw₁_cont hw₂_half hw₁_half
      (by rw [hw₁_0, hw₂_0]) (by rw [hw₁_1, hw₂_1]) (W₂ - W₁) ?_ ?_
    · intro x hx
      rw [map_sub, ContinuousMap.sub_apply, ← hW₂_rep x hx, ← hW₁_rep x hx]
      ring
    · intro φ hφ0 _
      exact (transformed_weak_sub_eq hτ hb2 hw₂_cont hw₁_cont (hweak₂ φ hφ0) (hweak₁ φ hφ0)).le
  intro x hx
  have hw_eq : transformedPotential ρ₁ x = transformedPotential ρ₂ x :=
    le_antisymm (hcomp₁₂ x hx) (hcomp₂₁ x hx)
  obtain ⟨hρ₁_ge, _⟩ := (isInteriorSubsonicSolution_def τ b ρ₁).mp hsol₁
  obtain ⟨hρ₂_ge, _⟩ := (isInteriorSubsonicSolution_def τ b ρ₂).mp hsol₂
  have hF_eq : potentialF (ρ₁ x) = potentialF (ρ₂ x) := by
    simpa only [transformedPotential_apply] using hw_eq
  have := congrArg potentialInv hF_eq
  simpa only [potentialInv_potentialF (hρ₁_ge x hx), potentialInv_potentialF (hρ₂_ge x hx)]
    using this

/-- **Uniqueness of sonic-subsonic solution pairs `(ρ, E)`**: for `τ > 0` and `b ∈ L^∞(0, 1)`, any
two pairs `(ρ₁, E₁)` and `(ρ₂, E₂)` satisfy `ρ₁ = ρ₂` on `[0, 1]` and `E₁ = E₂` in `H¹(0, 1)`. -/
theorem eq_of_isSonicSubsonicPair {τ : ℝ} (hτ : 0 < τ) {b ρ₁ ρ₂ : ℝ → ℝ}
    {E₁ E₂ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h₁ : IsSonicSubsonicPair τ b ρ₁ E₁) (h₂ : IsSonicSubsonicPair τ b ρ₂ E₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Icc (0 : ℝ) 1) ∧ E₁ = E₂ := by
  have hsol₁ : IsInteriorSubsonicSolution τ b ρ₁ := h₁.isInteriorSubsonicSolution
  have hsol₂ : IsInteriorSubsonicSolution τ b ρ₂ := h₂.isInteriorSubsonicSolution
  have hρ_eq : Set.EqOn ρ₁ ρ₂ (Icc (0 : ℝ) 1) :=
    eqOn_of_isInteriorSubsonicSolution hτ hb hsol₁ hsol₂
  refine ⟨hρ_eq, ?_⟩
  obtain ⟨_, _, _, _, S₁, _, hS₁rep, hE₁val⟩ := (isSonicSubsonicPair_def τ b ρ₁ E₁).mp h₁
  obtain ⟨_, _, _, _, S₂, _, hS₂rep, hE₂val⟩ := (isSonicSubsonicPair_def τ b ρ₂ E₂).mp h₂
  have hS_eq : S₁ = S₂ := by
    apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
    ext ⟨x, hx⟩
    rw [← hS₁rep x hx, ← hS₂rep x hx, hρ_eq hx]
  subst hS_eq
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  filter_upwards [hE₁val, hE₂val, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
  rw [hx1, hx2, hρ_eq (Ioo_subset_Icc_self hmem)]

end Papers.arxiv_2409_00990
