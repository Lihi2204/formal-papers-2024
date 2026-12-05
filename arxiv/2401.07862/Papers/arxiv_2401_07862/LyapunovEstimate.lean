module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.LyapunovTargetSystem
public import Papers.arxiv_2401_07862.NeuralOperatorApprox

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lyapunov Derivative Estimate

Formalizes the weighted $L^2_c([0, 1])$ time derivative `hasDerivWithinAt_weightedL2Sq01`,
spatial integration by parts `integral_exp_mul_wx_eq`, regularity and $L^2([0, 1])$ estimate for
`lyapunovTau`, and Section 5 Lemma 3 (`lyapunov_vdot_bound` and `lyapunov_vdot_bound_of_pointwise`)
of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`).

## Main declarations

- `Papers.arxiv_2401_07862.hasDerivWithinAt_weightedL2Sq01`
- `Papers.arxiv_2401_07862.integral_exp_mul_wx_eq`
- `Papers.arxiv_2401_07862.continuousOn_lyapunovTau`
- `Papers.arxiv_2401_07862.l2Norm01_lyapunovTau_le`
- `Papers.arxiv_2401_07862.lyapunov_vdot_bound`
- `Papers.arxiv_2401_07862.lyapunov_vdot_bound_of_pointwise`

## Source correspondence

- `\label{eq-tau-exact}` (line 221), `\label{eq-tau-approx}` (line 436),
  `\label{eq:beta_t_l2_bound}` (line 674): `continuousOn_lyapunovTau`, `l2Norm01_lyapunovTau_le`.
- `\label{eq:I_3_def}` (line 657): `integral_exp_mul_wx_eq`.
- `\label{lemma:V_bound}` (lines 608–724): `lyapunov_vdot_bound`,
  `lyapunov_vdot_bound_of_pointwise`.

## Formalization notes

- Lemma 3 (`\label{lemma:V_bound}`, line 608) omits time-differentiability/accuracy of $\hat{k}_t$
  in its statement while using `\label{eq:kt_weak_bound}` at line 665; `lyapunov_vdot_bound` makes
  this hypothesis explicit. See `Papers/arxiv_2401_07862/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 4. Section 5 Lemma 3: Lyapunov Derivative Estimate -/

section LyapunovDerivativeEstimate

/-- Time derivative of the exponentially weighted squared $L^2([0, 1])$ norm `weightedL2Sq01 c`
along a trajectory $w$ with measurable locally bounded time derivative $w_t$. -/
theorem hasDerivWithinAt_weightedL2Sq01 (c : ℝ) {w wt : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hw_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Ici (0 : ℝ)) t)
    (_hwt_meas : ∀ t ≥ 0, AEStronglyMeasurable (fun x ↦ wt x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hwt_bdd : ∀ T > 0, ∃ Wt : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |wt x t| ≤ Wt)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun s ↦ weightedL2Sq01 c (fun x ↦ w x s))
      (2 * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t₀ * wt x t₀) (Ici (0 : ℝ)) t₀ := by
  let F : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (c * x) * (w x s) ^ 2
  let Ft : ℝ → ℝ → ℝ := fun s x ↦ 2 * (Real.exp (c * x) * w x s * wt x s)
  have hdom := hasDerivWithinAt_setIntegral_Icc_Ici (F := F) (Ft := Ft) (a := 0) (b := 1) ht₀
    (fun s hs ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((intervalIntegral.continuousOn_slice_left hw hs).pow 2)).integrableOn_Icc)
    (fun x hx s hs ↦ by
      have hsq : HasDerivWithinAt (fun τ ↦ (w x τ) ^ 2) (2 * w x s * wt x s) (Ici (0 : ℝ)) s :=
        (((hw_dt x hx s hs).mul (hw_dt x hx s hs)).congr (fun τ _ ↦ sq (w x τ))
          (sq (w x s))).congr_deriv (by ring)
      exact (hsq.const_mul (Real.exp (c * x))).congr_deriv (by dsimp [Ft]; ring))
    (fun T hT ↦ by
      obtain ⟨Bw, hBw0, hBw⟩ := exists_nonneg_bound_on_rect hw T; obtain ⟨Wt, hWt⟩ := hwt_bdd T hT
      refine ⟨2 * (Real.exp |c| * Bw * max Wt 0), fun x hx s hs ↦ ?_⟩
      dsimp [Ft]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (c * x) ≤ Real.exp |c| := Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul, abs_of_nonneg hx.1]; exact mul_le_of_le_one_right (abs_nonneg c) hx.2))
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hexp (hBw x hx s hs) (abs_nonneg _)
        (Real.exp_pos _).le) ((hWt x hx s hs).trans (le_max_left _ _)) (abs_nonneg _)
        (mul_nonneg (Real.exp_pos _).le hBw0)) (by norm_num))
  have hfun : (fun s ↦ weightedL2Sq01 c (fun x ↦ w x s)) = fun s ↦ ∫ x in Icc 0 1, F s x :=
    funext fun s ↦ by rw [weightedL2Sq01_apply, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc]
  have hval : ∫ x in Icc 0 1, Ft t₀ x =
      2 * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t₀ * wt x t₀ := by
    dsimp [Ft]; rw [MeasureTheory.integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
  rw [← hfun, hval] at hdom; exact hdom

/-- Spatial integration-by-parts identity (`\label{eq:I_3_def}`, line 657): if $w(1) = 0$, then
$\int_0^1 e^{c x} w(x) w_x(x)\,dx = -\frac{1}{2} w(0)^2 - \frac{c}{2}\|w\|_c^2$. -/
theorem integral_exp_mul_wx_eq (c : ℝ) {w wx : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hwx : ContinuousOn wx (Icc (0 : ℝ) 1))
    (hdw : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (wx x) (Icc (0 : ℝ) 1) x)
    (hw1 : w 1 = 0) :
    ∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x * wx x =
      -(1 / 2 : ℝ) * (w 0) ^ 2 - (c / 2) * weightedL2Sq01 c w := by
  let G : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (c * x) * (w x) ^ 2
  let G' : ℝ → ℝ := fun x ↦ (c / 2) * (Real.exp (c * x) * (w x) ^ 2) + Real.exp (c * x) * w x * wx x
  have hexp_c : ContinuousOn (fun x ↦ Real.exp (c * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hG_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x := fun x hx ↦ by
    have hde : HasDerivAt (fun y ↦ Real.exp (c * y)) (Real.exp (c * x) * c) x := by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)
    have hdw := (hdw x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hsq : HasDerivAt (fun y ↦ (w y) ^ 2) (2 * w x * wx x) x :=
      ((hdw.mul hdw).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ sq (w y))).congr_deriv
        (by ring)
    exact ((hde.const_mul (1 / 2 : ℝ)).mul hsq).congr_deriv (by dsimp [G']; ring)
  have hint1 : IntervalIntegrable (fun x ↦ Real.exp (c * x) * (w x) ^ 2) volume 0 1 :=
    (hexp_c.mul (hw.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun x ↦ Real.exp (c * x) * w x * wx x) volume 0 1 :=
    ((hexp_c.mul hw).mul hwx).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((continuousOn_const.mul hexp_c).mul (hw.pow 2)) hG_d ((hint1.const_mul (c / 2)).add hint2)
  change ∫ x in (0 : ℝ)..1, (c / 2) * (Real.exp (c * x) * (w x) ^ 2) +
      Real.exp (c * x) * w x * wx x = G 1 - G 0 at hftc
  rw [intervalIntegral.integral_add (hint1.const_mul (c / 2)) hint2,
    intervalIntegral.integral_const_mul, ← weightedL2Sq01_apply] at hftc
  linarith [show G 1 = 0 by simp [G, hw1],
    show G 0 = (1 / 2 : ℝ) * (w 0) ^ 2 by simp [G]]

/-- Spatial continuity of `lyapunovTau γ c khat w` on `[0, 1]` when `khat` and `w` are
continuous on `[0, 1]`. -/
theorem continuousOn_lyapunovTau {γ c : ℝ} {khat w : ℝ → ℝ}
    (hkhat : ContinuousOn khat (Icc (0 : ℝ) 1)) (hw : ContinuousOn w (Icc (0 : ℝ) 1)) :
    ContinuousOn (lyapunovTau γ c khat w) (Icc (0 : ℝ) 1) := by
  rw [lyapunovTau_def]
  have hexpw : ContinuousOn (fun y ↦ Real.exp (c * y) * w y) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw
  exact (continuousOn_const.mul (hexpw.sub (continuousOn_adjConv01 hkhat hexpw))).mul
    continuousOn_const

/-- Spatial $L^2([0, 1])$ bound on `lyapunovTau γ c khat w` (`\label{eq:beta_t_l2_bound}`,
line 674): when `|khat| ≤ kbar` on `[0, 1]`,
`‖τ‖_{L²} ≤ (γ / 2) * (exp (c / 2) / (1 + ‖w‖_c²)) * (w(0)² + ‖w‖_c²) * (1 + kbar)`. -/
theorem l2Norm01_lyapunovTau_le {γ c kbar : ℝ} (hγ : 0 < γ) (_hc : 0 < c) (hkbar : 0 ≤ kbar)
    {khat w : ℝ → ℝ} (hkhat : ContinuousOn khat (Icc (0 : ℝ) 1))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hk_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |khat x| ≤ kbar) :
    l2Norm01 (lyapunovTau γ c khat w) ≤
      (γ / 2) * (Real.exp (c / 2) / (1 + weightedL2Sq01 c w)) *
        ((w 0) ^ 2 + weightedL2Sq01 c w) * (1 + kbar) := by
  set Wc : ℝ := weightedL2Sq01 c w; have hWc_nn := weightedL2Sq01_nonneg c w
  let f : ℝ → ℝ := fun x ↦ Real.exp (c * x) * w x
  have hf_c : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw
  have hf_sq_le : l2Sq01 f ≤ Real.exp c * Wc := by
    rw [l2Sq01_apply, show Real.exp c * Wc =
      ∫ x in (0 : ℝ)..1, Real.exp c * (Real.exp (c * x) * (w x) ^ 2) by
        rw [intervalIntegral.integral_const_mul, ← weightedL2Sq01_apply]]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hf_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hw.pow 2)).const_mul (Real.exp c)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦
      (show f x ^ 2 = Real.exp (c * x) * (Real.exp (c * x) * (w x) ^ 2) by
        dsimp [f]; ring).trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (by nlinarith [hx.2])) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hf_norm : l2Norm01 f ≤ Real.exp (c / 2) * Real.sqrt Wc := by
    have hexp : Real.exp c = (Real.exp (c / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp] at hf_sq_le; rw [l2Norm01_def]
    exact (Real.sqrt_le_sqrt hf_sq_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le])
  let g : ℝ → ℝ := fun x ↦ f x - adjConv01 khat f x
  have hg_norm : l2Norm01 g ≤ (1 + kbar) * (Real.exp (c / 2) * Real.sqrt Wc) := by
    have htri := l2Norm01_add_le_of_continuousOn hf_c (continuousOn_adjConv01 hkhat hf_c).neg
    have hneg : l2Norm01 (-adjConv01 khat f) = l2Norm01 (adjConv01 khat f) := by
      simp [l2Norm01_apply]
    have hadj := l2Norm01_adjConv01_le_l2Norm01_mul_l2Norm01_of_continuousOn hkhat hf_c
    have hkl2 := l2Norm01_le_of_bdd hkbar (hkhat.aestronglyMeasurable measurableSet_Icc) hk_bdd
    have h1 : l2Norm01 g ≤ (1 + kbar) * l2Norm01 f := by
      rw [show g = f + (-adjConv01 khat f) from funext fun _ ↦ sub_eq_add_neg _ _]
      nlinarith [l2Norm01_nonneg f]
    exact h1.trans (mul_le_mul_of_nonneg_left hf_norm (by linarith))
  set a : ℝ := (γ / (1 + Wc)) * w 0
  have hτ_l2 : l2Norm01 (lyapunovTau γ c khat w) = |a| * l2Norm01 g := by
    rw [show lyapunovTau γ c khat w = fun x ↦ a * g x from funext fun x ↦ by
        rw [lyapunovTau_apply]; dsimp [a, g, f, Wc]; ring, l2Norm01_apply, l2Norm01_apply,
      show (∫ x in (0 : ℝ)..1, (a * g x) ^ 2) = a ^ 2 * ∫ x in (0 : ℝ)..1, (g x) ^ 2 by
        simp_rw [mul_pow]; exact intervalIntegral.integral_const_mul (a ^ 2) _,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  have hamgm : |w 0| * Real.sqrt Wc ≤ (1 / 2 : ℝ) * ((w 0) ^ 2 + Wc) := by
    linarith [sq_nonneg (|w 0| - Real.sqrt Wc), sq_abs (w 0), Real.sq_sqrt hWc_nn]
  rw [hτ_l2, show |a| = (γ / (1 + Wc)) * |w 0| by
    dsimp [a]; rw [abs_mul, abs_of_pos (div_pos hγ (by linarith))]]
  calc (γ / (1 + Wc)) * |w 0| * l2Norm01 g
      ≤ (γ / (1 + Wc)) * |w 0| * ((1 + kbar) * (Real.exp (c / 2) * Real.sqrt Wc)) :=
        mul_le_mul_of_nonneg_left hg_norm (by positivity)
    _ ≤ (γ / (1 + Wc)) * Real.exp (c / 2) * (1 + kbar) * ((1 / 2 : ℝ) * ((w 0) ^ 2 + Wc)) := by
        linear_combination (γ / (1 + Wc)) * Real.exp (c / 2) * (1 + kbar) * hamgm
    _ = (γ / 2) * (Real.exp (c / 2) / (1 + Wc)) * ((w 0) ^ 2 + Wc) * (1 + kbar) := by ring

private lemma hexpw_l1_le (c : ℝ) (hc : 0 < c) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w x| ≤
      Real.exp (c / 2) * Real.sqrt (weightedL2Sq01 c w) := by
  let f1 : ℝ → ℝ := fun x ↦ Real.exp (c * x / 2)
  let f2 : ℝ → ℝ := fun x ↦ Real.exp (c * x / 2) * |w x|
  have hf1_c : ContinuousOn f1 (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).continuousOn
  have hf2_c : ContinuousOn f2 (Icc (0 : ℝ) 1) := hf1_c.mul hw.abs
  have hrew : (∫ x in (0 : ℝ)..1, Real.exp (c * x) * |w x|) = ∫ x in (0 : ℝ)..1, f1 x * f2 x :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp [f1, f2]; rw [← mul_assoc, ← Real.exp_add, show c * x / 2 + c * x / 2 = c * x by ring]
  have hcs := abs_integral_mul_le_l2Norm01 ((hf1_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hf2_c.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hf1_c.mul hf2_c).intervalIntegrable_of_Icc zero_le_one)
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, f1 x * f2 x := intervalIntegral.integral_nonneg zero_le_one
    fun x _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hl1 : l2Norm01 f1 ≤ Real.exp (c / 2) :=
    l2Norm01_le_of_bdd (Real.exp_pos _).le (hf1_c.aestronglyMeasurable measurableSet_Icc)
      fun x hx ↦ by
        dsimp [f1]; rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [hx.2, hc])
  have hl2 : l2Norm01 f2 = Real.sqrt (weightedL2Sq01 c w) := by
    rw [l2Norm01_apply, weightedL2Sq01_apply]; congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [f2]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul,
      show (2 : ℕ) * (c * x / 2) = c * x by push_cast; ring]
  rw [hrew, ← abs_of_nonneg hnn]
  exact hcs.trans (by rw [hl2]; exact mul_le_mul_of_nonneg_right hl1 (Real.sqrt_nonneg _))

private lemma lyapunov_vdot_I1_le {B c ε : ℝ} (hc : 0 < c) (hB : 0 ≤ B) {w δf : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hδ_c : ContinuousOn δf (Icc (0 : ℝ) 1))
    (hδ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |δf x| ≤ ε * deltaBar B) :
    ∫ x in (0 : ℝ)..1, (Real.exp (c * x) * w x) * (w 0 * δf x) ≤
      (w 0) ^ 2 / 4 + ε ^ 2 * (deltaBar B) ^ 2 * Real.exp c * weightedL2Sq01 c w := by
  set Wc := weightedL2Sq01 c w; have hWc_nn := weightedL2Sq01_nonneg c w
  have hexpw_l1 := hexpw_l1_le c hc hw
  have hD : 0 ≤ deltaBar B := by rw [deltaBar_def]; linarith
  have hεD : 0 ≤ |ε| * deltaBar B := by positivity
  have habs_int : |∫ x in (0 : ℝ)..1, (Real.exp (c * x) * w x) * (w 0 * δf x)| ≤
      |w 0| * (|ε| * deltaBar B * (Real.exp (c / 2) * Real.sqrt Wc)) := by
    rw [show (∫ x in (0 : ℝ)..1, (Real.exp (c * x) * w x) * (w 0 * δf x)) =
        w 0 * ∫ x in (0 : ℝ)..1, (Real.exp (c * x) * w x) * δf x by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hexpw_c : ContinuousOn (fun x ↦ Real.exp (c * x) * w x) (Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun x ↦ (Real.exp (c * x) * w x) * δf x) zero_le_one
    rw [Real.norm_eq_abs] at hnorm
    have hmono : (∫ x in (0 : ℝ)..1, ‖(Real.exp (c * x) * w x) * δf x‖) ≤
        ∫ x in (0 : ℝ)..1, (|ε| * deltaBar B) * (Real.exp (c * x) * |w x|) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hexpw_c.mul hδ_c).norm.intervalIntegrable_of_Icc zero_le_one)
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          hw.abs).const_mul (|ε| * deltaBar B)).intervalIntegrable_of_Icc zero_le_one)
        fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left ((hδ_bdd x hx).trans (mul_le_mul_of_nonneg_right
        (le_abs_self ε) hD)) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact (hnorm.trans hmono).trans (mul_le_mul_of_nonneg_left hexpw_l1 hεD)
  set b : ℝ := |ε| * deltaBar B * (Real.exp (c / 2) * Real.sqrt Wc)
  have hb2 : b ^ 2 = ε ^ 2 * (deltaBar B) ^ 2 * Real.exp c * Wc := by
    dsimp [b, Wc]; rw [mul_pow, mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul,
      show (2 : ℕ) * (c / 2) = c by push_cast; ring, Real.sq_sqrt hWc_nn]; ring
  linarith [le_abs_self (∫ x in (0 : ℝ)..1, (Real.exp (c * x) * w x) * (w 0 * δf x)),
    sq_nonneg (|w 0| / 2 - b), sq_abs (w 0)]

private lemma lyapunov_vdot_I2_le {B c ε γ : ℝ} (hB : 0 < B) (hc : 0 < c) (hε0 : 0 ≤ ε)
    (hγ0 : 0 < γ) {khat w βhat βhat_t khat_t : ℝ → ℝ}
    (hk_s : ContinuousOn khat (Icc (0 : ℝ) 1)) (hw_s : ContinuousOn w (Icc (0 : ℝ) 1))
    (hβhat_s : ContinuousOn βhat (Icc (0 : ℝ) 1))
    (hk_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |khat y| ≤ kbar1 B)
    (hl_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |invApproxKernelOp khat y| ≤ lbar1 B)
    (hβhat_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |βhat y| ≤ B)
    (hβt_m : AEStronglyMeasurable βhat_t (volume.restrict (Icc (0 : ℝ) 1)))
    (hβt_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat_t x| ≤ |lyapunovTau γ c khat w x|)
    (hkt_m : AEStronglyMeasurable khat_t (volume.restrict (Icc (0 : ℝ) 1)))
    (hkt_sq : IntervalIntegrable (fun y ↦ khat_t y ^ 2) volume 0 1)
    (hkt_acc : l2Norm01 khat_t ≤ l2Norm01 (kernelDerivOp βhat βhat_t) + ε) :
    let expw : ℝ → ℝ := fun x ↦ Real.exp (c * x) * w x
    let Ωf : ℝ → ℝ := fun x ↦ halfLineConv khat_t (backsteppingOp w (invApproxKernelOp khat)) x
    let Wc : ℝ := weightedL2Sq01 c w;
    -(∫ x in (0 : ℝ)..1, expw x * Ωf x) ≤
      γ * Real.exp c * ((w 0) ^ 2 / 2) * omegaBar B + γ * Real.exp c * (Wc / 2) * omegaBar B +
        ε * Real.exp (c / 2) * Wc * (1 + lbar1 B) := by
  intro expw Ωf Wc
  have hWc_nn := weightedL2Sq01_nonneg c w; have h1Wc : 0 < 1 + Wc := by linarith
  have hom_nn := (omegaBar_pos hB.le).le; have hl1_nn := (lbar1_pos hB.le).le
  have hτ_c := continuousOn_lyapunovTau (γ := γ) (c := c) hk_s hw_s
  have hτ_l2 := l2Norm01_lyapunovTau_le hγ0 hc (kbar1_pos hB.le).le hk_s hw_s hk_bdd
  obtain ⟨Cτ, hCτ⟩ := isCompact_Icc.exists_bound_of_continuousOn hτ_c
  have hβt_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd hβt_m fun x hx ↦
    (hβt_bdd x hx).trans ((Real.norm_eq_abs _).symm.trans_le (hCτ x hx))
  have hβt_l2 : l2Norm01 βhat_t ≤ l2Norm01 (lyapunovTau γ c khat w) := by
    rw [l2Norm01_apply, l2Norm01_apply]
    refine Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on zero_le_one hβt_sq
      ((hτ_c.pow 2).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦ ?_)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hβt_bdd x hx) 2
  have hkd_l2 : l2Norm01 (kernelDerivOp βhat βhat_t) ≤ l2Norm01 βhat_t * kernelDerivFactor B := by
    rw [kernelDerivFactor_def]
    exact l2Norm01_kernelDerivOp_le_of_sq hB.le hβhat_s hβhat_bdd hβt_m hβt_sq
  have hkt_l2 : l2Norm01 khat_t ≤ (γ / 2) * (Real.exp (c / 2) / (1 + Wc)) *
      ((w 0) ^ 2 + Wc) * (kernelDerivFactor B * (1 + kbar1 B)) + ε := by
    linarith [hkt_acc, hkd_l2, mul_le_mul_of_nonneg_right (hβt_l2.trans hτ_l2)
      (kernelDerivFactor_pos hB.le).le]
  have hu_back_c := continuousOn_backsteppingOp hw_s (continuousOn_invApproxKernelOp hk_s)
  have hu_back_m : AEStronglyMeasurable (backsteppingOp w (invApproxKernelOp khat))
      (volume.restrict (Icc 0 1)) := hu_back_c.aestronglyMeasurable measurableSet_Icc
  have hw_l2 : l2Norm01 w ≤ Real.sqrt Wc :=
    (l2Norm01_def w).symm ▸ Real.sqrt_le_sqrt (l2Sq01_le_weightedL2Sq01_of_continuousOn hc.le hw_s)
  set CΩ : ℝ := ((γ / 2) * (Real.exp (c / 2) / (1 + Wc)) * ((w 0) ^ 2 + Wc) * omegaBar B +
    ε * (1 + lbar1 B)) * Real.sqrt Wc
  have hCΩ_nn : 0 ≤ CΩ := by dsimp [CΩ]; positivity
  have hΩ_le : ∀ x ∈ Icc (0 : ℝ) 1, |Ωf x| ≤ CΩ := fun x hx ↦ by
    have hraw := (abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hkt_m hu_back_m hkt_sq
      ((hu_back_c.pow 2).intervalIntegrable_of_Icc zero_le_one) hx).trans
      (mul_le_mul_of_nonneg_left (l2Norm01_backsteppingOp_le_of_continuousOn
        hl1_nn hw_s (continuousOn_invApproxKernelOp hk_s) hl_bdd) (l2Norm01_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left hw_l2 (by linarith : 0 ≤ 1 + lbar1 B)
    have h1 := mul_le_mul hkt_l2 h2
      (mul_nonneg (by linarith) (l2Norm01_nonneg _))
      (by have := (kernelDerivFactor_pos hB.le).le; have := (kbar1_pos hB.le).le; positivity)
    exact hraw.trans (h1.trans_eq (by dsimp [CΩ]; rw [omegaBar_def]; ring))
  have hexpw_c : ContinuousOn expw (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_s
  obtain ⟨Cew, hCew⟩ := isCompact_Icc.exists_bound_of_continuousOn hexpw_c
  have hint_Ω : IntervalIntegrable (fun x ↦ expw x * Ωf x) volume 0 1 :=
    intervalIntegrable_of_aestronglyMeasurable_bdd
      ((hexpw_c.aestronglyMeasurable measurableSet_Icc).mul
        (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hkt_m hu_back_m))
      (C := max Cew 0 * CΩ) fun x hx ↦ by
        rw [abs_mul]; exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le
          ((hCew x hx).trans (le_max_left _ _))) (hΩ_le x hx) (abs_nonneg _) (le_max_right _ _)
  have habs_I2 : |∫ x in (0 : ℝ)..1, expw x * Ωf x| ≤ CΩ * (Real.exp (c / 2) * Real.sqrt Wc) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun x ↦ expw x * Ωf x) zero_le_one
    rw [Real.norm_eq_abs] at hnorm
    have hmono : (∫ x in (0 : ℝ)..1, ‖expw x * Ωf x‖) ≤
        ∫ x in (0 : ℝ)..1, CΩ * (Real.exp (c * x) * |w x|) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_Ω.norm
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          hw_s.abs).const_mul CΩ).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦ ?_
      change ‖Real.exp (c * x) * w x * Ωf x‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hΩ_le x hx)
        (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_eq (mul_comm _ _)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact (hnorm.trans hmono).trans (mul_le_mul_of_nonneg_left (hexpw_l1_le c hc hw_s) hCΩ_nn)
  have hprod_eq : CΩ * (Real.exp (c / 2) * Real.sqrt Wc) =
      (Wc / (1 + Wc)) * (γ * Real.exp c * ((w 0) ^ 2 / 2) * omegaBar B +
        γ * Real.exp c * (Wc / 2) * omegaBar B) +
        ε * Real.exp (c / 2) * Wc * (1 + lbar1 B) := by
    dsimp [CΩ]
    have hexp2 : Real.exp (c / 2) * Real.exp (c / 2) = Real.exp c := by
      rw [← Real.exp_add, show c / 2 + c / 2 = c by ring]
    linear_combination ((γ / 2) * (1 / (1 + Wc)) * ((w 0) ^ 2 + Wc) * omegaBar B) *
        (Real.sqrt Wc * Real.sqrt Wc * hexp2 + Real.exp c * Real.mul_self_sqrt hWc_nn) +
      ε * Real.exp (c / 2) * (1 + lbar1 B) * Real.mul_self_sqrt hWc_nn
  have hterm_nn : 0 ≤ γ * Real.exp c * ((w 0) ^ 2 / 2) * omegaBar B +
      γ * Real.exp c * (Wc / 2) * omegaBar B := by positivity
  linarith [neg_le_abs (∫ x in (0 : ℝ)..1, expw x * Ωf x),
    mul_le_mul_of_nonneg_right ((div_le_one h1Wc).mpr (by linarith) : Wc / (1 + Wc) ≤ 1) hterm_nn]

/-- **Section 5 Lemma 3 (`\label{lemma:V_bound}`, lines 608–724)**: under the projected parameter
update law `\label{eq-update-betahat-approx}`, kernel accuracy $\varepsilon \in [0, \varepsilon_0)$,
adaptation gain $\gamma \in (0, \gamma_0)$, and time-derivative $L^2$ accuracy
`\label{eq:kt_weak_bound}`, the parameter estimate stays in $[-B, B]$
and the Lyapunov functional $V$ has a nonpositive relative time derivative satisfying
`\label{eq-bound-Vdot}` on $[0, \infty)$. Allowing $\varepsilon = 0$ covers the exact adaptive
backstepping design simultaneously. -/
theorem lyapunov_vdot_bound {B c ε γ : ℝ} {u ux ut khat khat_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hB : 0 < B) (hc : 0 < c) (hε0 : 0 ≤ ε) (hε : ε < lyapunovEps0 B c)
    (hγ0 : 0 < γ) (hγ : γ < lyapunovGamma0 B c)
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x)
    (hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hkhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ khat x s) (khat_t x t) (Ici (0 : ℝ)) t)
    (hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hkhat_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t)
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat0_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B)
    (hβhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ βhat x s)
        (projOp B (lyapunovTau γ c (fun y ↦ khat y t)
          (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x) (βhat x t))
        (Ici (0 : ℝ)) t)
    (hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (hkt_acc : ∀ t ≥ 0,
      l2Norm01 (fun y ↦ khat_t y t) ≤
        l2Norm01 (kernelDerivOp (fun y ↦ βhat y t)
          (fun x ↦ projOp B (lyapunovTau γ c (fun y ↦ khat y t)
            (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x) (βhat x t))) + ε) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    let V : ℝ → ℝ := fun t ↦ lyapunovFunctional γ c (fun x ↦ w x t) β (fun x ↦ βhat x t)
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
    (∃ V' : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t) ∧
      (∀ t ≥ 0, V' t ≤
        -(c / 4) * (weightedL2Sq01 c (fun x ↦ w x t) / (1 + weightedL2Sq01 c (fun x ↦ w x t))) -
        (1 / 8 : ℝ) * ((w 0 t) ^ 2 / (1 + weightedL2Sq01 c (fun x ↦ w x t))))) := by
  intro w V
  have hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B := fun x hx t ht ↦
    abs_le_of_hasDerivWithinAt_projOp hB (hβhat0_bdd x hx) (hβhat_dt x hx) t ht
  obtain ⟨hw_c, hwx_c, hw1, hw0, hw_dx, hw_dt, hpde_w⟩ := backstepping_transformed_pde
    hu hux hut hkhat hβ hβhat hu_dx hu_dt hkhat_dt hkhat_t_meas hkhat_t_bdd hpde
  have hbc_w : ∀ t ≥ 0, w 1 t = 0 ∧ w 0 t = u 0 t := fun t ht ↦
    ⟨(hw1 t).trans (sub_eq_zero.mpr (hbc t ht)), hw0 t⟩
  let wx := lyapunovTransformedWx u ux khat
  let wt := lyapunovTransformedWt u ut khat khat_t
  let τ : ℝ → ℝ → ℝ := fun x t ↦ lyapunovTau γ c (fun y ↦ khat y t) (fun y ↦ w y t) x
  let βhat_t : ℝ → ℝ → ℝ := fun x t ↦ projOp B (τ x t) (βhat x t)
  have hwt_meas := aestronglyMeasurable_lyapunovTransformedWt hu hut hkhat hkhat_t_meas
  have hwt_bdd := exists_bound_lyapunovTransformedWt hu hut hkhat hkhat_t_bdd
  have hτ_c : ∀ t ≥ 0, ContinuousOn (fun x ↦ τ x t) (Icc (0 : ℝ) 1) := fun t ht ↦
    continuousOn_lyapunovTau (intervalIntegral.continuousOn_slice_left hkhat ht)
      (intervalIntegral.continuousOn_slice_left hw_c ht)
  have hβt_m : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ βhat_t x t) (volume.restrict (Icc (0 : ℝ) 1)) := fun t ht ↦
    aestronglyMeasurable_projOp B ((hτ_c t ht).aestronglyMeasurable measurableSet_Icc)
      ((intervalIntegral.continuousOn_slice_left hβhat ht).aestronglyMeasurable measurableSet_Icc)
  have hβt_bdd : ∀ T > 0, ∃ Bt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt := fun T _ ↦ by
    obtain ⟨Bw, hBw0, hBw⟩ := exists_nonneg_bound_on_rect hw_c T
    obtain ⟨Bk, hBk0, hBk⟩ := exists_nonneg_bound_on_rect hkhat T
    refine ⟨γ * (Real.exp c * Bw + Bk * (Real.exp c * Bw)) * Bw, fun x hx t ht ↦ ?_⟩
    refine (abs_projOp_le B _ _).trans ?_; dsimp [τ]; rw [lyapunovTau_apply, abs_mul, abs_mul]
    have hWc_nn := weightedL2Sq01_nonneg c (fun y ↦ w y t)
    have hfac : |γ / (1 + weightedL2Sq01 c (fun y ↦ w y t))| ≤ γ := by
      rw [abs_of_pos (div_pos hγ0 (by linarith))]; exact div_le_self hγ0.le (by linarith)
    have hexpw : ∀ y ∈ Icc (0 : ℝ) 1, |Real.exp (c * y) * w y t| ≤ Real.exp c * Bw := fun y hy ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hy.2])) (hBw y hy t ht)
        (abs_nonneg _) (Real.exp_pos _).le
    have hadj : |adjConv01 (fun y ↦ khat y t) (fun y ↦ Real.exp (c * y) * w y t) x| ≤
        Bk * (Real.exp c * Bw) := by
      rw [adjConv01_apply, ← Real.norm_eq_abs]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1)
        (C := Bk * (Real.exp c * Bw)) fun y hy ↦ by
          rw [uIoc_of_le hx.2] at hy; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hBk (y - x) ⟨sub_nonneg.mpr hy.1.le, (sub_le_self y hx.1).trans hy.2⟩
            t ht) (hexpw y ⟨hx.1.trans hy.1.le, hy.2⟩) (abs_nonneg _) hBk0
      rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at hb
      exact hb.trans (mul_le_of_le_one_right (mul_nonneg hBk0 (by positivity)) (sub_le_self 1 hx.1))
    exact mul_le_mul (mul_le_mul hfac ((abs_sub _ _).trans (add_le_add (hexpw x hx) hadj))
      (abs_nonneg _) hγ0.le) (hBw 0 ⟨le_rfl, zero_le_one⟩ t ht) (abs_nonneg _) (by positivity)
  have hd_param : ∀ t₀ ≥ 0, HasDerivWithinAt (fun s ↦ l2Sq01 (fun x ↦ β x - βhat x s))
      (-2 * ∫ x in (0 : ℝ)..1, (β x - βhat x t₀) * βhat_t x t₀) (Ici (0 : ℝ)) t₀ := fun t₀ ht₀ ↦ by
    let F : ℝ → ℝ → ℝ := fun s x ↦ (β x - βhat x s) ^ 2
    let Ft : ℝ → ℝ → ℝ := fun s x ↦ (-2 : ℝ) * ((β x - βhat x s) * βhat_t x s)
    have hdom := hasDerivWithinAt_setIntegral_Icc_Ici (F := F) (Ft := Ft) (a := 0) (b := 1) ht₀
      (fun s hs ↦ ((hβ.sub
        (intervalIntegral.continuousOn_slice_left hβhat hs)).pow 2).integrableOn_Icc)
      (fun x hx s hs ↦ by
        have hd_sub := (hβhat_dt x hx s hs).const_sub (β x)
        exact ((hd_sub.mul hd_sub).congr (fun τ _ ↦ sq (β x - βhat x τ))
          (sq (β x - βhat x s))).congr_deriv (by dsimp [Ft, βhat_t, τ, w]; ring))
      (fun T hT ↦ by
        obtain ⟨Bt, hBt⟩ := hβt_bdd T hT; refine ⟨4 * B * max Bt 0, fun x hx s hs ↦ ?_⟩
        dsimp [Ft]; rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_mul]
        have hdiff : |β x - βhat x s| ≤ 2 * B := by
          linarith [abs_sub (β x) (βhat x s), hβ_bdd x hx, hβhat_bdd x hx s hs.1]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hdiff ((hBt x hx s hs).trans
          (le_max_left _ _)) (abs_nonneg _) (by positivity)) (by norm_num)).trans_eq (by ring))
    have hfun : (fun s ↦ l2Sq01 (fun x ↦ β x - βhat x s)) = fun s ↦ ∫ x in Icc 0 1, F s x :=
      funext fun s ↦ by rw [l2Sq01_apply, intervalIntegral.integral_of_le zero_le_one,
        integral_Icc_eq_integral_Ioc]
    have hval : ∫ x in Icc 0 1, Ft t₀ x =
        -2 * ∫ x in (0 : ℝ)..1, (β x - βhat x t₀) * βhat_t x t₀ := by
      dsimp [Ft]; rw [MeasureTheory.integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    rw [← hfun, hval] at hdom; exact hdom
  let V' : ℝ → ℝ := fun t ↦ (1 / (1 + weightedL2Sq01 c (fun x ↦ w x t))) *
      (∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * wt x t) +
      (1 / γ) * ∫ x in (0 : ℝ)..1, -(β x - βhat x t) * βhat_t x t
  refine ⟨hβhat_bdd, V', fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hWc_pos : 0 < 1 + weightedL2Sq01 c (fun x ↦ w x t) :=
      by linarith [weightedL2Sq01_nonneg c (fun x ↦ w x t)]
    have hd_log : HasDerivWithinAt
        (fun s ↦ (1 / 2 : ℝ) * Real.log (1 + weightedL2Sq01 c (fun x ↦ w x s)))
        ((1 / (1 + weightedL2Sq01 c (fun x ↦ w x t))) *
          (∫ x in (0 : ℝ)..1, Real.exp (c * x) * w x t * wt x t)) (Ici (0 : ℝ)) t :=
      (((Real.hasDerivAt_log hWc_pos.ne').comp_hasDerivWithinAt t
        ((hasDerivWithinAt_weightedL2Sq01 c hw_c hw_dt hwt_meas hwt_bdd ht).const_add 1)).const_mul
        (1 / 2 : ℝ)).congr_deriv (by dsimp [w, wt]; field_simp [hWc_pos.ne'])
    have hd_p : HasDerivWithinAt (fun s ↦ (1 / (2 * γ)) * l2Sq01 (fun x ↦ β x - βhat x s))
        ((1 / γ) * ∫ x in (0 : ℝ)..1, -(β x - βhat x t) * βhat_t x t) (Ici (0 : ℝ)) t :=
      ((hd_param t ht).const_mul (1 / (2 * γ))).congr_deriv
        (by simp_rw [neg_mul, intervalIntegral.integral_neg]; field_simp [hγ0.ne'])
    refine (hd_log.add hd_p).congr (fun s _ ↦ ?_) ?_
    all_goals dsimp [V]; rw [lyapunovFunctional_apply]
  · set Wc : ℝ := weightedL2Sq01 c (fun x ↦ w x t)
    have hWc_nn := weightedL2Sq01_nonneg c (fun x ↦ w x t); have h1Wc : 0 < 1 + Wc := by linarith
    have hε1 : ε ≤ 1 := hε.le.trans (by rw [lyapunovEps0_def]; exact min_le_left 1 _)
    have hw_s := intervalIntegral.continuousOn_slice_left hw_c ht
    have hwx_s := intervalIntegral.continuousOn_slice_left hwx_c ht
    have hk_s := intervalIntegral.continuousOn_slice_left hkhat ht
    have hβhat_s := intervalIntegral.continuousOn_slice_left hβhat ht
    have hk_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |khat y t| ≤ kbar1 B := fun y hy ↦ by
      rw [kbar1_def]; linarith [abs_exactKernelOp_le_exp hB.le (fun z hz ↦ hβhat_bdd z hz t ht) hy,
        abs_sub_abs_le_abs_sub (khat y t) (exactKernelOp (fun z ↦ βhat z t) y),
        (abs_sub_comm (khat y t) _).trans_le (hk_acc y hy t ht)]
    have hl_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |invApproxKernelOp (fun z ↦ khat z t) y| ≤ lbar1 B :=
      fun y hy ↦ by
        have hle_k : B * Real.exp B + ε ≤ kbar1 B := by rw [kbar1_def]; linarith
        refine (invApproxKernelOp_abs_le hB.le hε0 (fun z hz ↦ hβhat_bdd z hz t ht)
          (fun z hz ↦ by rw [abs_sub_comm]; exact hk_acc z hz t ht) hy).trans ?_
        rw [lbar1_def]; exact mul_le_mul hle_k (Real.exp_le_exp.mpr hle_k)
          (Real.exp_pos _).le (kbar1_pos hB.le).le
    let δf : ℝ → ℝ := fun x ↦ -(exactKernelOp (fun y ↦ βhat y t) x - khat x t) +
      halfLineConv (fun y ↦ βhat y t) (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x
    let Ωf : ℝ → ℝ := fun x ↦ halfLineConv (fun y ↦ khat_t y t)
      (backsteppingOp (fun y ↦ w y t) (invApproxKernelOp (fun y ↦ khat y t))) x
    let Af : ℝ → ℝ := fun x ↦ backsteppingOp (fun y ↦ β y - βhat y t) (fun y ↦ khat y t) x * w 0 t
    have hδ_c : ContinuousOn δf (Icc (0 : ℝ) 1) :=
      ((continuousOn_exactKernelOp hβhat_s).sub hk_s).neg.add
        (continuousOn_halfLineConv hβhat_s ((continuousOn_exactKernelOp hβhat_s).sub hk_s))
    have hA_c : ContinuousOn Af (Icc (0 : ℝ) 1) :=
      (continuousOn_backsteppingOp (hβ.sub hβhat_s) hk_s).mul continuousOn_const
    have hδ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |δf x| ≤ ε * deltaBar B := fun x hx ↦ by
      have hc_le := abs_halfLineConv_le_mul hB.le hε0
        (fun y hy ↦ hβhat_bdd y hy t ht) (fun y hy ↦ hk_acc y hy t ht) hx
      have htri := abs_add_le (-(exactKernelOp (fun y ↦ βhat y t) x - khat x t))
        (halfLineConv (fun y ↦ βhat y t) (fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t) x)
      rw [abs_neg] at htri; rw [deltaBar_def]; linarith [hk_acc x hx t ht]
    obtain ⟨Kt, hKt⟩ := hkhat_t_bdd (t + 1) (by linarith)
    obtain ⟨Bt1, hBt1⟩ := hβt_bdd (t + 1) (by linarith)
    have hkt_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd (hkhat_t_meas t ht)
      fun y hy ↦ hKt y hy t ⟨ht, by linarith⟩
    have hu_back_c : ContinuousOn
        (backsteppingOp (fun y ↦ w y t) (invApproxKernelOp (fun y ↦ khat y t))) (Icc (0 : ℝ) 1) :=
      continuousOn_backsteppingOp hw_s (continuousOn_invApproxKernelOp hk_s)
    have hu_back_m := hu_back_c.aestronglyMeasurable (μ := volume) measurableSet_Icc
    have hΩ_bdd_raw : ∀ x ∈ Icc (0 : ℝ) 1,
        |Ωf x| ≤ l2Norm01 (fun y ↦ khat_t y t) * ((1 + lbar1 B) * l2Norm01 (fun y ↦ w y t)) :=
      fun x hx ↦ (abs_halfLineConv_le_l2Norm01_mul_l2Norm01 (hkhat_t_meas t ht)
        hu_back_m hkt_sq ((hu_back_c.pow 2).intervalIntegrable_of_Icc zero_le_one) hx).trans
        (mul_le_mul_of_nonneg_left (l2Norm01_backsteppingOp_le_of_continuousOn
          (lbar1_pos hB.le).le hw_s (continuousOn_invApproxKernelOp hk_s) hl_bdd)
          (l2Norm01_nonneg _))
    let expw : ℝ → ℝ := fun x ↦ Real.exp (c * x) * w x t
    have hexpw_c : ContinuousOn expw (Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_s
    have hint_wx : IntervalIntegrable (fun x ↦ expw x * wx x t) volume 0 1 :=
      (hexpw_c.mul hwx_s).intervalIntegrable_of_Icc zero_le_one
    have hint_A : IntervalIntegrable (fun x ↦ expw x * Af x) volume 0 1 :=
      (hexpw_c.mul hA_c).intervalIntegrable_of_Icc zero_le_one
    have hint_δ : IntervalIntegrable (fun x ↦ expw x * (w 0 t * δf x)) volume 0 1 :=
      (hexpw_c.mul (continuousOn_const.mul hδ_c)).intervalIntegrable_of_Icc zero_le_one
    obtain ⟨Cew, hCew⟩ := isCompact_Icc.exists_bound_of_continuousOn hexpw_c
    have hint_Ω : IntervalIntegrable (fun x ↦ expw x * Ωf x) volume 0 1 :=
      intervalIntegrable_of_aestronglyMeasurable_bdd ((hexpw_c.aestronglyMeasurable
        measurableSet_Icc).mul (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable
          (hkhat_t_meas t ht) hu_back_m))
        (C := max Cew 0 * (l2Norm01 (fun y ↦ khat_t y t) *
          ((1 + lbar1 B) * l2Norm01 (fun y ↦ w y t)))) fun x hx ↦ by
          rw [abs_mul]; exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le
            ((hCew x hx).trans (le_max_left _ _))) (hΩ_bdd_raw x hx) (abs_nonneg _)
            (le_max_right _ _)
    have hwt_split : ∫ x in (0 : ℝ)..1, expw x * wt x t =
        (∫ x in (0 : ℝ)..1, expw x * wx x t) + (∫ x in (0 : ℝ)..1, expw x * Af x) -
        (∫ x in (0 : ℝ)..1, expw x * Ωf x) + (∫ x in (0 : ℝ)..1, expw x * (w 0 t * δf x)) := by
      have hcongr : ∫ x in (0 : ℝ)..1, expw x * wt x t = ∫ x in (0 : ℝ)..1,
          ((expw x * wx x t + expw x * Af x - expw x * Ωf x) + expw x * (w 0 t * δf x)) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [uIcc_of_le zero_le_one] at hx
        have hp := hpde_w x hx t ht; dsimp [w, wt, wx, Af, Ωf, δf] at hp ⊢; rw [hp]; ring
      rw [hcongr, intervalIntegral.integral_add _ hint_δ,
        intervalIntegral.integral_sub _ hint_Ω, intervalIntegral.integral_add hint_wx hint_A]
      exacts [hint_wx.add hint_A, (hint_wx.add hint_A).sub hint_Ω]
    have hcancel : (1 / (1 + Wc)) * (∫ x in (0 : ℝ)..1, expw x * Af x) +
        (1 / γ) * (∫ x in (0 : ℝ)..1, -(β x - βhat x t) * βhat_t x t) ≤ 0 := by
      have htilde_c := hβ.sub hβhat_s
      obtain ⟨Ctb, hCtb⟩ := isCompact_Icc.exists_bound_of_continuousOn htilde_c
      have hint_proj : IntervalIntegrable (fun x ↦ -(β x - βhat x t) * βhat_t x t) volume 0 1 :=
        intervalIntegrable_of_aestronglyMeasurable_bdd
          ((htilde_c.neg.aestronglyMeasurable measurableSet_Icc).mul (hβt_m t ht))
          (C := max Ctb 0 * max Bt1 0) fun x hx ↦ by
            rw [abs_mul, abs_neg]
            exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((hCtb x hx).trans
              (le_max_left _ _))) ((hBt1 x hx t ⟨ht, by linarith⟩).trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _)
      have hproj_int_le : ∫ x in (0 : ℝ)..1, -(β x - βhat x t) * βhat_t x t ≤
          ∫ x in (0 : ℝ)..1, -(β x - βhat x t) * τ x t :=
        (intervalIntegral.integral_mono_on zero_le_one hint_proj ((htilde_c.neg.mul
          (hτ_c t ht)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦ neg_sub_mul_projOp_le
          (hβ_bdd x hx)).trans_eq (intervalIntegral.integral_congr fun _ _ ↦ rfl)
      have hfub := integral_mul_halfLineConv_eq_adjConv01 hexpw_c hk_s htilde_c
      have htau_eq : (1 / γ) * (∫ x in (0 : ℝ)..1, -(β x - βhat x t) * τ x t) =
          -((1 / (1 + Wc)) * ∫ x in (0 : ℝ)..1, expw x * Af x) := by
        have hsub1 := intervalIntegral.integral_sub (μ := volume)
          ((hexpw_c.mul htilde_c).intervalIntegrable_of_Icc zero_le_one)
          (((continuousOn_adjConv01 hk_s hexpw_c).mul htilde_c).intervalIntegrable_of_Icc
            zero_le_one)
        have hsub2 := intervalIntegral.integral_sub (μ := volume)
          ((hexpw_c.mul htilde_c).intervalIntegrable_of_Icc zero_le_one) ((hexpw_c.mul
            (continuousOn_halfLineConv hk_s htilde_c)).intervalIntegrable_of_Icc zero_le_one)
        have h1 : (∫ x in (0 : ℝ)..1, -(β x - βhat x t) * τ x t) = -(γ / (1 + Wc) * w 0 t) *
            ((∫ x in (0 : ℝ)..1, expw x * (β x - βhat x t)) -
              ∫ x in (0 : ℝ)..1, adjConv01 (fun y ↦ khat y t) expw x * (β x - βhat x t)) := by
          rw [show (∫ x in (0 : ℝ)..1, -(β x - βhat x t) * τ x t) =
            ∫ x in (0 : ℝ)..1, -(γ / (1 + Wc) * w 0 t) * (expw x * (β x - βhat x t) -
              adjConv01 (fun y ↦ khat y t) expw x * (β x - βhat x t)) from
            intervalIntegral.integral_congr fun x _ ↦ by
              dsimp [τ, expw, Wc]; rw [lyapunovTau_apply]; ring,
            intervalIntegral.integral_const_mul]
          exact congrArg (-(γ / (1 + Wc) * w 0 t) * ·) hsub1
        have h2 : (∫ x in (0 : ℝ)..1, expw x * Af x) = w 0 t *
            ((∫ x in (0 : ℝ)..1, expw x * (β x - βhat x t)) - ∫ x in (0 : ℝ)..1, expw x *
              halfLineConv (fun y ↦ khat y t) (fun y ↦ β y - βhat y t) x) := by
          rw [show (∫ x in (0 : ℝ)..1, expw x * Af x) =
            ∫ x in (0 : ℝ)..1, w 0 t * (expw x * (β x - βhat x t) -
              expw x * halfLineConv (fun y ↦ khat y t) (fun y ↦ β y - βhat y t) x) from
            intervalIntegral.integral_congr fun x _ ↦ by
              dsimp [Af]; rw [backsteppingOp_apply]; ring, intervalIntegral.integral_const_mul]
          exact congrArg (w 0 t * ·) hsub2
        change ∫ x in (0 : ℝ)..1, expw x * halfLineConv (fun y ↦ khat y t)
              (fun y ↦ β y - βhat y t) x =
            ∫ y in (0 : ℝ)..1, adjConv01 (fun x ↦ khat x t) expw y * (β y - βhat y t) at hfub
        rw [h1, h2, hfub]; field_simp [hγ0.ne', h1Wc.ne']
      linarith [mul_le_mul_of_nonneg_left hproj_int_le (by positivity : (0 : ℝ) ≤ 1 / γ)]
    have hI3 := integral_exp_mul_wx_eq c hw_s hwx_s (fun x hx ↦ hw_dx x hx t ht) (hbc_w t ht).1
    have hI1 := lyapunov_vdot_I1_le hc hB.le hw_s hδ_c hδ_bdd
    have hI2 := lyapunov_vdot_I2_le hB hc hε0 hγ0 hk_s hw_s hβhat_s hk_bdd hl_bdd
      (fun y hy ↦ hβhat_bdd y hy t ht) (hβt_m t ht) (fun x _ ↦ abs_projOp_le B _ _)
      (hkhat_t_meas t ht) hkt_sq (hkt_acc t ht)
    have heps_lt := eps_poly_lt_div_eight hB hc hε0 hε; have hom_pos := omegaBar_pos hB.le
    have hγ_prod : γ * Real.exp c * (omegaBar B / 2) < min c 1 / 8 := by
      have hγ' := (lt_div_iff₀ (by positivity : 0 < 4 * omegaBar B)).mp
        (by rwa [lyapunovGamma0_def] at hγ)
      linarith [mul_lt_mul_of_pos_right hγ' (Real.exp_pos c),
        show min c 1 * Real.exp (-c) * Real.exp c = min c 1 by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]]
    have hγ_c := hγ_prod.trans_le (div_le_div_of_nonneg_right (min_le_left c 1) (by norm_num))
    have hγ_1 := hγ_prod.trans_le (div_le_div_of_nonneg_right (min_le_right c 1) (by norm_num))
    have hV_sum : V' t ≤ (1 / (1 + Wc)) * ((∫ x in (0 : ℝ)..1, expw x * wx x t) -
        (∫ x in (0 : ℝ)..1, expw x * Ωf x) + (∫ x in (0 : ℝ)..1, expw x * (w 0 t * δf x))) := by
      dsimp [V', expw]; rw [hwt_split]; linarith [hcancel]
    have hnum_le : (∫ x in (0 : ℝ)..1, expw x * wx x t) -
        (∫ x in (0 : ℝ)..1, expw x * Ωf x) + (∫ x in (0 : ℝ)..1, expw x * (w 0 t * δf x)) ≤
        -(c / 4) * Wc - (1 / 8 : ℝ) * (w 0 t) ^ 2 := by
      dsimp [expw, Ωf, Wc] at hI1 hI2 ⊢; rw [hI3]; nlinarith [sq_nonneg (w 0 t), hWc_nn, hI1, hI2]
    exact (hV_sum.trans (mul_le_mul_of_nonneg_left hnum_le (by positivity))).trans_eq (by ring)

/-- Pointwise time-derivative accuracy specialization of `lyapunov_vdot_bound`: if
$|\mathcal{K}_1(\hat{\beta}, \hat{\beta}_t)(x) - \hat{k}_t(x, t)| \le \varepsilon$ on
$[0, 1] \times [0, \infty)$, then `hkt_acc` holds automatically. -/
theorem lyapunov_vdot_bound_of_pointwise {B c ε γ : ℝ}
    {u ux ut khat khat_t βhat : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hB : 0 < B) (hc : 0 < c) (hε0 : 0 ≤ ε) (hε : ε < lyapunovEps0 B c)
    (hγ0 : 0 < γ) (hγ : γ < lyapunovGamma0 B c)
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hux : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hkhat : ContinuousOn (Function.uncurry khat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβ : ContinuousOn β (Icc (0 : ℝ) 1))
    (hβhat : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x)
    (hu_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t)
    (hkhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ khat x s) (khat_t x t) (Ici (0 : ℝ)) t)
    (hkhat_t_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ khat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hkhat_t_bdd : ∀ T > 0, ∃ Kt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |khat_t x t| ≤ Kt)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t)
    (hbc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t)
    (hβ_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B)
    (hβhat0_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B)
    (hβhat_dt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ βhat x s)
        (projOp B (lyapunovTau γ c (fun y ↦ khat y t)
          (fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y) x) (βhat x t))
        (Ici (0 : ℝ)) t)
    (hk_acc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (hkt_pt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |kernelDerivOp (fun y ↦ βhat y t)
        (fun z ↦ projOp B (lyapunovTau γ c (fun y ↦ khat y t)
          (fun y ↦ backsteppingOp (fun q ↦ u q t) (fun q ↦ khat q t) y) z) (βhat z t)) x -
        khat_t x t| ≤ ε) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x
    let V : ℝ → ℝ := fun t ↦ lyapunovFunctional γ c (fun x ↦ w x t) β (fun x ↦ βhat x t)
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
    (∃ V' : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t) ∧
      (∀ t ≥ 0, V' t ≤
        -(c / 4) * (weightedL2Sq01 c (fun x ↦ w x t) / (1 + weightedL2Sq01 c (fun x ↦ w x t))) -
        (1 / 8 : ℝ) * ((w 0 t) ^ 2 / (1 + weightedL2Sq01 c (fun x ↦ w x t))))) := by
  refine lyapunov_vdot_bound hB hc hε0 hε hγ0 hγ hu hux hut hkhat hβ hβhat hu_dx hu_dt
    hkhat_dt hkhat_t_meas hkhat_t_bdd hpde hbc hβ_bdd hβhat0_bdd hβhat_dt hk_acc fun t ht ↦ ?_
  let w_t : ℝ → ℝ := fun y ↦ backsteppingOp (fun z ↦ u z t) (fun z ↦ khat z t) y
  let τ_t : ℝ → ℝ := fun x ↦ lyapunovTau γ c (fun y ↦ khat y t) w_t x
  let βhat_t : ℝ → ℝ := fun x ↦ projOp B (τ_t x) (βhat x t)
  let kd_t : ℝ → ℝ := kernelDerivOp (fun y ↦ βhat y t) βhat_t
  let err_t : ℝ → ℝ := fun x ↦ khat_t x t - kd_t x
  have hk_s := intervalIntegral.continuousOn_slice_left hkhat ht
  have hw_s := continuousOn_backsteppingOp (intervalIntegral.continuousOn_slice_left hu ht) hk_s
  have hβhat_s := intervalIntegral.continuousOn_slice_left hβhat ht
  have hβt_m : AEStronglyMeasurable βhat_t (volume.restrict (Icc 0 1)) :=
    aestronglyMeasurable_projOp B ((continuousOn_lyapunovTau hk_s hw_s).aestronglyMeasurable
      measurableSet_Icc) (hβhat_s.aestronglyMeasurable measurableSet_Icc)
  have hkd_m : AEStronglyMeasurable kd_t (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hk0_m := (continuousOn_exactKernelOp hβhat_s).aestronglyMeasurable
      (μ := volume) measurableSet_Icc
    have hc_m := aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hβt_m hk0_m
    dsimp [kd_t]; rw [kernelDerivOp_def]
    exact (hβt_m.neg.add (hc_m.const_mul 2)).sub
      (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hc_m hk0_m)
  have herr_m := (hkhat_t_meas t ht).sub hkd_m
  have herr_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |err_t x| ≤ ε := fun x hx ↦ by
    dsimp [err_t, kd_t, βhat_t, τ_t, w_t]; rw [abs_sub_comm]; exact hkt_pt x hx t ht
  obtain ⟨Kt, hKt⟩ := hkhat_t_bdd (t + 1) (by linarith)
  have hkt_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd (hkhat_t_meas t ht)
    fun x hx ↦ hKt x hx t ⟨ht, by linarith⟩
  have herr_sq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd herr_m herr_bdd
  have hkd_sq : IntervalIntegrable (fun x ↦ (kd_t x) ^ 2) volume 0 1 := by
    have hneg_sq := herr_sq.congr fun x _ ↦ (neg_sq (err_t x)).symm
    exact ((hkt_sq.add ((intervalIntegrable_mul_of_sq (hkhat_t_meas t ht) herr_m.neg hkt_sq
      hneg_sq).const_mul 2)).add hneg_sq).congr fun x _ ↦ by dsimp [err_t]; ring
  have hadd := l2Norm01_add_le_of_sq hkd_m herr_m hkd_sq herr_sq
  rw [show kd_t + ((fun x ↦ khat_t x t) - kd_t) = fun y ↦ khat_t y t from
    funext fun _ ↦ by dsimp; ring] at hadd
  exact hadd.trans (add_le_add_right (l2Norm01_le_of_bdd hε0 herr_m herr_bdd) (l2Norm01 kd_t))

end LyapunovDerivativeEstimate

end Papers.arxiv_2401_07862
