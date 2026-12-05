module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lambert $W$ Bounds and Extended Gevrey Defining Sequences

This module formalizes Subsections 2.2 and 2.3 of Teofanov, Tomić, and Tutić,
*Band-limited wavelets beyond Gevrey regularity* (`arXiv:2402.16426`):

1. **Lambert $W$ inequalities** (Subsection 2.2, `(W1)`–`(W3)`, equation (3)):
   - Upper and lower bounds $\ln x - \ln(\ln x) \le W(x) \le \ln x - \frac{1}{2}\ln(\ln x)$ for
     $x \ge e$ (`lambertW_sharp_bounds`), the identity $W(x \ln x) = \ln x$ for $x > 1$
     (`lambertW_mul_log_eq_log`), and asymptotic equivalences (`lambertW_isEquivalent_log`,
     `lambertW_const_mul_isEquivalent`).
2. **Defining sequences** $M_p^{\tau,\sigma} = p^{\tau p^\sigma}$ ($M_0^{\tau,\sigma} = 1$,
   $\tau > 0$, $\sigma \ge 1$; Subsection 2.3):
   - Logarithmic convexity `(M.1)` (`extendedGevreyM_logConvex`),
   - Extended moderate growth `\widetilde{(M.2)'}` (`extendedGevreyM_moderate_growth_prime`),
   - Extended stability under addition of indices `\widetilde{(M.2)}`
     (`extendedGevreyM_moderate_growth`),
   - Ratio bound (4) (`extendedGevreyM_ratio_le`) and non-quasianalyticity `(M.3)'`
     (`summable_extendedGevreyM_ratio`),
   - Komatsu condition analysis (`SatisfiesM1`, `SatisfiesM2`, `SatisfiesM2Prime`,
     `SatisfiesM3Prime`, `extendedGevreyM_stirling_bounds`,
     `summable_extendedGevreyM_ratio_sigma_one_iff`, `extendedGevreyM_not_M2`,
     `extendedGevreyM_M2prime_of_lt_two`, `extendedGevreyM_not_M2prime_of_two_le`),
   - Superexponential and exponential absorption lemmas
     (`exists_const_mul_rpow_le_extendedGevreyM`, `exists_const_mul_extendedGevreyM_le`,
     `exists_const_mul_extendedGevreyM_half_le`, `exists_const_mul_pow_le_extendedGevreyM`).

## Main declarations

* `Papers.arxiv_2402_16426.lambertW_sharp_bounds`,
  `Papers.arxiv_2402_16426.lambertW_mul_log_eq_log`,
  `Papers.arxiv_2402_16426.lambertW_isEquivalent_log`,
  `Papers.arxiv_2402_16426.lambertW_const_mul_isEquivalent`.
* `Papers.arxiv_2402_16426.extendedGevreyM`,
  `Papers.arxiv_2402_16426.extendedGevreyM_logConvex`,
  `Papers.arxiv_2402_16426.extendedGevreyM_moderate_growth_prime`,
  `Papers.arxiv_2402_16426.extendedGevreyM_moderate_growth`,
  `Papers.arxiv_2402_16426.extendedGevreyM_ratio_le`,
  `Papers.arxiv_2402_16426.summable_extendedGevreyM_ratio`.
* `Papers.arxiv_2402_16426.extendedGevreyM_not_M2`,
  `Papers.arxiv_2402_16426.extendedGevreyM_M2prime_of_lt_two`,
  `Papers.arxiv_2402_16426.extendedGevreyM_not_M2prime_of_two_le`.
-/

public section

noncomputable section

open Real Filter Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2402_16426

/-! ### 1. Lambert $W$ Inequalities (Subsection 2.2) -/

private lemma sqrt_le_sub_half_log {y : ℝ} (hy : 1 ≤ y) :
    Real.sqrt y ≤ y - (1 / 2 : ℝ) * Real.log y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  set u : ℝ := Real.sqrt y
  have hu1 : 1 ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hy
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have husq : u ^ 2 = y := Real.sq_sqrt hy0.le
  have hlog : Real.log y = 2 * Real.log u := by
    rw [← husq, Real.log_pow]
    ring
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hsq_ge : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
  rw [hlog, ← husq]
  nlinarith

/-- Sharp two-sided bounds on the principal Lambert $W$ branch (Subsection 2.2, `(W3)`, eq. (3)):
for all $x \ge e$,
$$\ln x - \ln(\ln x) \le W(x) \le \ln x - \frac{1}{2}\ln(\ln x).$$ -/
theorem lambertW_sharp_bounds {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Real.log x - Real.log (Real.log x) ≤ Real.lambertW x ∧
      Real.lambertW x ≤ Real.log x - (1 / 2 : ℝ) * Real.log (Real.log x) := by
  refine ⟨Real.log_sub_log_log_le_lambertW hx, ?_⟩
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  set y : ℝ := Real.log x
  have hy : 1 ≤ y := by
    simpa [y, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hypos : 0 < y := zero_lt_one.trans_le hy
  set w : ℝ := y - (1 / 2 : ℝ) * Real.log y
  have hw_ge : -1 ≤ w := by
    have hly : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hypos
    dsimp only [w]
    linarith
  have hx_ge : -Real.exp (-1) ≤ x := by linarith [Real.exp_pos (-1)]
  rw [Real.lambertW_le_iff hx_ge hw_ge]
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have hexp_w : Real.exp w = x / Real.sqrt y := by
    dsimp only [w, y]
    rw [Real.exp_sub, Real.exp_log hxpos, mul_comm (1 / 2 : ℝ) (Real.log (Real.log x)),
      Real.exp_mul, Real.exp_log hypos, ← Real.sqrt_eq_rpow]
  rw [hexp_w]
  have hle_sqrt : Real.sqrt y ≤ w := sqrt_le_sub_half_log hy
  have hmul : Real.sqrt y * (x / Real.sqrt y) ≤ w * (x / Real.sqrt y) :=
    mul_le_mul_of_nonneg_right hle_sqrt (by positivity)
  have hcancel : Real.sqrt y * (x / Real.sqrt y) = x := mul_div_cancel₀ x hsy.ne'
  linarith

/-- Consequence of `(W2)` (Subsection 2.2): $W(x \ln x) = \ln x$ for all $x > 1$. -/
theorem lambertW_mul_log_eq_log {x : ℝ} (hx : 1 < x) :
    Real.lambertW (x * Real.log x) = Real.log x := by
  have hx' : Real.exp (-1) ≤ x := by
    refine le_trans ?_ hx.le
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  exact Real.lambertW_mulLog hx'

/-- Asymptotic equivalence $W(x) \sim \ln x$ as $x \to \infty$ (Subsection 2.2). -/
theorem lambertW_isEquivalent_log : Real.lambertW ~[atTop] Real.log :=
  Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (Real.log_pos hx).ne') |>.mpr Real.tendsto_lambertW_div_log_atTop

/-- Scaling invariance $W(Cx) \sim W(x)$ as $x \to \infty$ for any $C > 0$ (Subsection 2.2). -/
theorem lambertW_const_mul_isEquivalent {C : ℝ} (hC : 0 < C) :
    (fun x : ℝ ↦ Real.lambertW (C * x)) ~[atTop] Real.lambertW := by
  have h1 : (fun x : ℝ ↦ Real.lambertW (C * x)) ~[atTop] (fun x : ℝ ↦ Real.log (C * x)) :=
    lambertW_isEquivalent_log.comp_tendsto (Tendsto.const_mul_atTop hC tendsto_id)
  have h2 : (fun x : ℝ ↦ Real.log (C * x)) ~[atTop] Real.log := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (Real.log_pos hx).ne')]
    have heq : (fun x : ℝ ↦ Real.log (C * x) / Real.log x) =ᶠ[atTop]
        fun x : ℝ ↦ Real.log C / Real.log x + 1 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      rw [Real.log_mul hC.ne' hx0.ne', add_div, div_self hlog0]
    have hlim : Tendsto (fun x : ℝ ↦ Real.log C / Real.log x + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    exact hlim.congr' heq.symm
  exact (h1.trans h2).trans lambertW_isEquivalent_log.symm

/-! ### 2. Extended Gevrey Defining Sequences $M_p^{\tau,\sigma}$ (Subsection 2.3) -/

/-- The extended Gevrey defining sequence $M_p^{\tau,\sigma} = p^{\tau p^\sigma}$ for
$p \in \mathbb{N}$ ($p \ge 1$) and $M_0^{\tau,\sigma} = 1$, with $\tau > 0$ and $\sigma \ge 1$. -/
@[expose] def extendedGevreyM (τ σ : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 1 else (p : ℝ) ^ (τ * (p : ℝ) ^ σ)

/-- Definitional unfolding of `extendedGevreyM`. -/
theorem extendedGevreyM_def (τ σ : ℝ) (p : ℕ) :
    extendedGevreyM τ σ p = if p = 0 then 1 else (p : ℝ) ^ (τ * (p : ℝ) ^ σ) := rfl

@[simp]
theorem extendedGevreyM_zero (τ σ : ℝ) : extendedGevreyM τ σ 0 = 1 := rfl

@[simp]
theorem extendedGevreyM_one (τ σ : ℝ) : extendedGevreyM τ σ 1 = 1 := by
  simp [extendedGevreyM]

theorem extendedGevreyM_of_ne_zero (τ σ : ℝ) {p : ℕ} (hp : p ≠ 0) :
    extendedGevreyM τ σ p = (p : ℝ) ^ (τ * (p : ℝ) ^ σ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

theorem extendedGevreyM_pos (τ σ : ℝ) (p : ℕ) : 0 < extendedGevreyM τ σ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [extendedGevreyM_of_ne_zero τ σ hp.ne']
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _

theorem one_le_extendedGevreyM {τ σ : ℝ} (hτ : 0 ≤ τ) (p : ℕ) :
    1 ≤ extendedGevreyM τ σ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [extendedGevreyM_of_ne_zero τ σ hp.ne']
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact Real.one_le_rpow hp1 (mul_nonneg hτ (Real.rpow_nonneg (Nat.cast_nonneg p) _))

theorem log_extendedGevreyM (τ σ : ℝ) (p : ℕ) :
    Real.log (extendedGevreyM τ σ p) = τ * (p : ℝ) ^ σ * Real.log (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [extendedGevreyM_of_ne_zero τ σ hp.ne', Real.log_rpow (Nat.cast_pos.mpr hp)]

private lemma convexOn_rpow_mul_log {σ : ℝ} (hσ : 1 ≤ σ) :
    ConvexOn ℝ (Ici (1 : ℝ)) (fun x : ℝ ↦ x ^ σ * Real.log x) := by
  have hconv : Convex ℝ (Ici (1 : ℝ)) := convex_Ici 1
  have hd1 : ∀ x ∈ interior (Ici (1 : ℝ)),
      HasDerivAt (fun t : ℝ ↦ t ^ σ * Real.log t) (x ^ (σ - 1) * (σ * Real.log x + 1)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ σ) (σ * x ^ (σ - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    convert h1.mul h2 using 1
    have hxx : x ^ σ * x⁻¹ = x ^ (σ - 1) := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv]
    rw [hxx]
    ring
  have hmono : MonotoneOn (deriv (fun t : ℝ ↦ t ^ σ * Real.log t)) (interior (Ici (1 : ℝ))) := by
    intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hxi : x ∈ interior (Ici (1 : ℝ)) := by rwa [interior_Ici]
    have hyi : y ∈ interior (Ici (1 : ℝ)) := by rwa [interior_Ici]
    rw [(hd1 x hxi).deriv, (hd1 y hyi).deriv]
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hfac1 : 0 ≤ σ * Real.log x + 1 := by positivity
    have hfac_le : σ * Real.log x + 1 ≤ σ * Real.log y + 1 := by nlinarith
    have hpow_le : x ^ (σ - 1) ≤ y ^ (σ - 1) :=
      Real.rpow_le_rpow hx0.le hxy (sub_nonneg.mpr hσ)
    exact mul_le_mul hpow_le hfac_le hfac1 (Real.rpow_nonneg hy0.le _)
  refine hmono.convexOn_of_deriv hconv ?_
    (fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt)
  refine ContinuousOn.mul (fun t ht ↦
    (Real.continuousAt_rpow_const t σ
      (Or.inl (by linarith [show (1 : ℝ) ≤ t from ht] : t ≠ 0))).continuousWithinAt) ?_
  exact Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx).ne'

/-- Condition `(M.1)` (logarithmic convexity) for $M_p^{\tau,\sigma}$ (Subsection 2.3):
$(M_p^{\tau,\sigma})^2 \le M_{p-1}^{\tau,\sigma} M_{p+1}^{\tau,\sigma}$ for all $p \ge 1$. -/
theorem extendedGevreyM_logConvex {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) {p : ℕ} (hp : 1 ≤ p) :
    (extendedGevreyM τ σ p) ^ 2 ≤ extendedGevreyM τ σ (p - 1) * extendedGevreyM τ σ (p + 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp only [Nat.sub_self, extendedGevreyM_zero, extendedGevreyM_one, one_pow, one_mul]
    exact one_le_extendedGevreyM hτ.le 2
  · have hpos_lhs : 0 < (extendedGevreyM τ σ p) ^ 2 := sq_pos_of_pos (extendedGevreyM_pos τ σ p)
    have hpos_rhs : 0 < extendedGevreyM τ σ (p - 1) * extendedGevreyM τ σ (p + 1) :=
      mul_pos (extendedGevreyM_pos τ σ (p - 1)) (extendedGevreyM_pos τ σ (p + 1))
    rw [← Real.log_le_log_iff hpos_lhs hpos_rhs, Real.log_pow,
      Real.log_mul (extendedGevreyM_pos τ σ (p - 1)).ne' (extendedGevreyM_pos τ σ (p + 1)).ne',
      log_extendedGevreyM, log_extendedGevreyM, log_extendedGevreyM]
    have hconv := (convexOn_rpow_mul_log hσ).2
      (show (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_sub_one_of_lt hp2)
      (show (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ p + 1))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hmid : (1 / 2 : ℝ) * ((p - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((p + 1 : ℕ) : ℝ) = (p : ℝ) := by
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simp [Nat.cast_sub hp]
      have hp2' : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
      rw [hp1, hp2']; ring
    rw [hmid] at hconv
    have h2 : 2 * ((p : ℝ) ^ σ * Real.log (p : ℝ)) ≤
        ((p - 1 : ℕ) : ℝ) ^ σ * Real.log ((p - 1 : ℕ) : ℝ) +
          ((p + 1 : ℕ) : ℝ) ^ σ * Real.log ((p + 1 : ℕ) : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 hτ.le
    norm_num at hmul ⊢
    linarith

private lemma rpow_succ_sub_rpow_eq_deriv {σ : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    ∃ c ∈ Set.Ioo (p : ℝ) ((p + 1 : ℕ) : ℝ),
      ((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ = σ * c ^ (σ - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ σ)
    (fun t : ℝ ↦ σ * t ^ (σ - 1))
    (show (p : ℝ) < ((p + 1 : ℕ) : ℝ) by push_cast; linarith)
    (fun t ht ↦ (Real.continuousAt_rpow_const t σ
      (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
  have hden : ((p + 1 : ℕ) : ℝ) - (p : ℝ) = 1 := by push_cast; ring
  have h1 := hmv.symm
  rw [hden, div_one] at h1
  exact ⟨c, hc, h1⟩

private lemma rpow_succ_sub_rpow_le {σ : ℝ} (hσ : 1 ≤ σ) {p : ℕ} (hp : 1 ≤ p) :
    ((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ ≤ σ * (2 : ℝ) ^ (σ - 1) * (p : ℝ) ^ (σ - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp1_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨c, hc, hslope⟩ := rpow_succ_sub_rpow_eq_deriv (σ := σ) hp
  have hc_le : c ≤ 2 * (p : ℝ) := by
    have h1 : c ≤ ((p + 1 : ℕ) : ℝ) := hc.2.le
    have h2 : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
    linarith
  have hpow_c : c ^ (σ - 1) ≤ (2 * (p : ℝ)) ^ (σ - 1) :=
    Real.rpow_le_rpow (by linarith [hc.1]) hc_le (sub_nonneg.mpr hσ)
  rw [Real.mul_rpow (by positivity) hp_pos.le] at hpow_c
  rw [hslope]
  nlinarith [(zero_lt_one.trans_le hσ).le]

/-- Condition `\widetilde{(M.2)'}` (Subsection 2.3): there exists $C > 0$ such that
$M_{p+1}^{\tau,\sigma} \le C^{p^\sigma} M_p^{\tau,\sigma}$ for all $p \in \mathbb{N}_0$. -/
theorem extendedGevreyM_moderate_growth_prime {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) :
    ∃ C > 0, ∀ p : ℕ,
      extendedGevreyM τ σ (p + 1) ≤ C ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p := by
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ
  set K : ℝ := τ * (1 + σ * (2 : ℝ) ^ (σ - 1))
  refine ⟨Real.exp K, Real.exp_pos K, fun p ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Real.zero_rpow hσ0.ne']
  · have hpos_l : 0 < extendedGevreyM τ σ (p + 1) := extendedGevreyM_pos τ σ (p + 1)
    have hpos_r : 0 < (Real.exp K) ^ ((p : ℝ) ^ σ) * extendedGevreyM τ σ p :=
      mul_pos (Real.rpow_pos_of_pos (Real.exp_pos K) _) (extendedGevreyM_pos τ σ p)
    rw [← Real.log_le_log_iff hpos_l hpos_r,
      Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos K) _).ne' (extendedGevreyM_pos τ σ p).ne',
      Real.log_rpow (Real.exp_pos K), Real.log_exp, log_extendedGevreyM, log_extendedGevreyM]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hp1_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ) ≤ 1 := by
      have hdiv : ((p + 1 : ℕ) : ℝ) / (p : ℝ) ≤ Real.exp 1 := by
        have hle2 : ((p + 1 : ℕ) : ℝ) / (p : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hp_pos]
          have : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
          linarith
        linarith [Real.add_one_le_exp 1]
      rw [← Real.log_div hp1_pos.ne' hp_pos.ne']
      calc
        Real.log (((p + 1 : ℕ) : ℝ) / (p : ℝ)) ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (div_pos hp1_pos hp_pos) hdiv
        _ = 1 := Real.log_exp 1
    have hlog_ub : Real.log ((p + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      have h1 : Real.log ((p + 1 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hp1_pos
      have h2 : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
      linarith
    have hdiff_pow : ((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ ≤
        σ * (2 : ℝ) ^ (σ - 1) * (p : ℝ) ^ (σ - 1) :=
      rpow_succ_sub_rpow_le hσ hp
    have hterm1 : τ * (p : ℝ) ^ σ * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) ≤
        τ * (p : ℝ) ^ σ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlog_step (mul_nonneg hτ.le (Real.rpow_nonneg hp_pos.le σ))
    have hterm2 : τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) ≤
        τ * (σ * (2 : ℝ) ^ (σ - 1)) * (p : ℝ) ^ σ := by
      have h1 : (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) ≤
          (σ * (2 : ℝ) ^ (σ - 1) * (p : ℝ) ^ (σ - 1)) * (p : ℝ) :=
        mul_le_mul hdiff_pow hlog_ub (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p + 1)))
          (by positivity)
      have h2 : (p : ℝ) ^ (σ - 1) * (p : ℝ) = (p : ℝ) ^ σ := by
        rw [← Real.rpow_add_one hp_pos.ne', sub_add_cancel]
      calc
        τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ)
            = τ * ((((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ)) := by ring
        _ ≤ τ * ((σ * (2 : ℝ) ^ (σ - 1) * (p : ℝ) ^ (σ - 1)) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hτ.le
        _ = τ * (σ * (2 : ℝ) ^ (σ - 1)) * ((p : ℝ) ^ (σ - 1) * (p : ℝ)) := by ring
        _ = τ * (σ * (2 : ℝ) ^ (σ - 1)) * (p : ℝ) ^ σ := by rw [h2]
    have hsplit : τ * ((p + 1 : ℕ) : ℝ) ^ σ * Real.log ((p + 1 : ℕ) : ℝ) -
        τ * (p : ℝ) ^ σ * Real.log (p : ℝ) =
        τ * (p : ℝ) ^ σ * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) +
          τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) := by ring
    dsimp only [K]
    linarith

/-- Condition `\widetilde{(M.2)}` (Subsection 2.3): there exists $C > 0$ such that
$M_{p+q}^{\tau,\sigma} \le C^{p^\sigma + q^\sigma} M_p^{2^{\sigma-1}\tau,\sigma}
M_q^{2^{\sigma-1}\tau,\sigma}$ for all $p, q \in \mathbb{N}_0$. -/
theorem extendedGevreyM_moderate_growth {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) :
    ∃ C > 0, ∀ p q : ℕ,
      extendedGevreyM τ σ (p + q) ≤
        C ^ ((p : ℝ) ^ σ + (q : ℝ) ^ σ) *
          extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ p *
          extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ q := by
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (σ - 1) := Real.one_le_rpow one_le_two (sub_nonneg.mpr hσ)
  set K : ℝ := (2 : ℝ) ^ (σ - 1) * τ * (Real.log 2 + 1)
  have hK : 0 < K := by positivity
  refine ⟨Real.exp K, Real.exp_pos K, fun p q ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [zero_add, CharP.cast_eq_zero, Real.zero_rpow hσ0.ne', extendedGevreyM_zero,
      mul_one]
    have hleM : extendedGevreyM τ σ q ≤ extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      · rw [extendedGevreyM_of_ne_zero _ _ hq.ne', extendedGevreyM_of_ne_zero _ _ hq.ne']
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        exact Real.rpow_le_rpow_of_exponent_le hq1
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hτ.le h2pow)
            (Real.rpow_nonneg (Nat.cast_nonneg q) σ))
    have hC1 : (1 : ℝ) ≤ (Real.exp K) ^ ((q : ℝ) ^ σ) :=
      Real.one_le_rpow (Real.one_le_exp hK.le) (Real.rpow_nonneg (Nat.cast_nonneg q) σ)
    calc
      extendedGevreyM τ σ q = 1 * extendedGevreyM τ σ q := (one_mul _).symm
      _ ≤ (Real.exp K) ^ ((q : ℝ) ^ σ) * extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ q :=
          mul_le_mul hC1 hleM (extendedGevreyM_pos τ σ q).le (by positivity)
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [add_zero, CharP.cast_eq_zero, Real.zero_rpow hσ0.ne', extendedGevreyM_zero,
        mul_one]
      have hleM : extendedGevreyM τ σ p ≤ extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ p := by
        rw [extendedGevreyM_of_ne_zero _ _ hp.ne', extendedGevreyM_of_ne_zero _ _ hp.ne']
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        exact Real.rpow_le_rpow_of_exponent_le hp1
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hτ.le h2pow)
            (Real.rpow_nonneg (Nat.cast_nonneg p) σ))
      have hC1 : (1 : ℝ) ≤ (Real.exp K) ^ ((p : ℝ) ^ σ) :=
        Real.one_le_rpow (Real.one_le_exp hK.le) (Real.rpow_nonneg (Nat.cast_nonneg p) σ)
      calc
        extendedGevreyM τ σ p = 1 * extendedGevreyM τ σ p := (one_mul _).symm
        _ ≤ (Real.exp K) ^ ((p : ℝ) ^ σ) * extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ p :=
            mul_le_mul hC1 hleM (extendedGevreyM_pos τ σ p).le (by positivity)
    · have hpos_l : 0 < extendedGevreyM τ σ (p + q) := extendedGevreyM_pos τ σ (p + q)
      have hpos_r : 0 < (Real.exp K) ^ ((p : ℝ) ^ σ + (q : ℝ) ^ σ) *
          extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ p *
          extendedGevreyM ((2 : ℝ) ^ (σ - 1) * τ) σ q := by
        refine mul_pos (mul_pos (Real.rpow_pos_of_pos (Real.exp_pos K) _)
          (extendedGevreyM_pos _ _ p)) (extendedGevreyM_pos _ _ q)
      rw [← Real.log_le_log_iff hpos_l hpos_r,
        Real.log_mul (mul_pos (Real.rpow_pos_of_pos (Real.exp_pos K) _)
          (extendedGevreyM_pos _ _ p)).ne' (extendedGevreyM_pos _ _ q).ne',
        Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos K) _).ne' (extendedGevreyM_pos _ _ p).ne',
        Real.log_rpow (Real.exp_pos K), Real.log_exp,
        log_extendedGevreyM, log_extendedGevreyM, log_extendedGevreyM]
      have hconv_rpow : (((p + q : ℕ) : ℝ)) ^ σ ≤
          (2 : ℝ) ^ (σ - 1) * ((p : ℝ) ^ σ + (q : ℝ) ^ σ) := by
        have hmono : MonotoneOn (deriv (fun t : ℝ ↦ t ^ σ)) (interior (Ici (0 : ℝ))) := by
          intro x hx y hy hxy
          rw [interior_Ici] at hx hy
          rw [(Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv,
            (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hσ)) hσ0.le
        have hconv_fn : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ σ) :=
          hmono.convexOn_of_deriv (convex_Ici 0)
            (fun t _ ↦ (Real.continuousAt_rpow_const t σ (Or.inr hσ0.le)).continuousWithinAt)
            (fun t ht ↦ by
              rw [interior_Ici] at ht
              exact (Real.hasDerivAt_rpow_const
                (Or.inl ht.ne')).differentiableAt.differentiableWithinAt)
        have hc := hconv_fn.2 (show (0 : ℝ) ≤ (p : ℝ) by positivity)
          (show (0 : ℝ) ≤ (q : ℝ) by positivity) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at hc
        have havg : ((1 / 2 : ℝ) * (p : ℝ) + (1 / 2 : ℝ) * (q : ℝ)) ^ σ =
            ((2 : ℝ) ^ (-σ)) * ((p + q : ℕ) : ℝ) ^ σ := by
          have hrew : (1 / 2 : ℝ) * (p : ℝ) + (1 / 2 : ℝ) * (q : ℝ) =
              (2 : ℝ)⁻¹ * ((p + q : ℕ) : ℝ) := by push_cast; ring
          rw [hrew, Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg zero_le_two,
            Real.inv_rpow zero_le_two]
        rw [havg] at hc
        have hmul := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg zero_le_two σ)
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
          at hmul
        have h2eq : (2 : ℝ) ^ σ * ((1 / 2 : ℝ) * (p : ℝ) ^ σ + (1 / 2 : ℝ) * (q : ℝ) ^ σ) =
            (2 : ℝ) ^ (σ - 1) * ((p : ℝ) ^ σ + (q : ℝ) ^ σ) := by
          rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
        linarith
      set m : ℕ := max p q
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hpq_le : ((p + q : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        have hpm : p ≤ m := le_max_left p q
        have hqm : q ≤ m := le_max_right p q
        exact_mod_cast (show p + q ≤ 2 * m by omega)
      have hlog_pq : Real.log ((p + q : ℕ) : ℝ) ≤ Real.log 2 + Real.log (m : ℝ) := by
        calc
          Real.log ((p + q : ℕ) : ℝ) ≤ Real.log (2 * (m : ℝ)) :=
            Real.log_le_log (by positivity) hpq_le
          _ = Real.log 2 + Real.log (m : ℝ) := Real.log_mul two_ne_zero hm_pos.ne'
      have hlog_m_bound : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
          (a : ℝ) ^ σ * Real.log ((max a b : ℕ) : ℝ) ≤
            (b : ℝ) ^ σ + (a : ℝ) ^ σ * Real.log (a : ℝ) := by
        intro a b ha hb
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]
          have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
          have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
          have hlog_div : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
            rw [← Real.log_div hb0.ne' ha0.ne']
            linarith [Real.log_le_sub_one_of_pos (div_pos hb0 ha0)]
          have ha_pow : (a : ℝ) ^ σ * ((b : ℝ) / (a : ℝ)) = (a : ℝ) ^ (σ - 1) * (b : ℝ) := by
            have h1 : (a : ℝ) ^ σ = (a : ℝ) ^ (σ - 1) * (a : ℝ) := by
              rw [← Real.rpow_add_one ha0.ne', sub_add_cancel]
            rw [h1]
            field_simp [ha0.ne']
          have ha_le_b : (a : ℝ) ^ (σ - 1) ≤ (b : ℝ) ^ (σ - 1) :=
            Real.rpow_le_rpow ha0.le (by exact_mod_cast hab) (sub_nonneg.mpr hσ)
          have hb_pow : (b : ℝ) ^ (σ - 1) * (b : ℝ) = (b : ℝ) ^ σ := by
            rw [← Real.rpow_add_one hb0.ne', sub_add_cancel]
          have hprod : (a : ℝ) ^ σ * (Real.log (b : ℝ) - Real.log (a : ℝ)) ≤ (b : ℝ) ^ σ := by
            calc
              (a : ℝ) ^ σ * (Real.log (b : ℝ) - Real.log (a : ℝ))
                  ≤ (a : ℝ) ^ σ * ((b : ℝ) / (a : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlog_div (Real.rpow_nonneg ha0.le σ)
              _ = (a : ℝ) ^ (σ - 1) * (b : ℝ) := ha_pow
              _ ≤ (b : ℝ) ^ (σ - 1) * (b : ℝ) :=
                    mul_le_mul_of_nonneg_right ha_le_b hb0.le
              _ = (b : ℝ) ^ σ := hb_pow
          linarith
        · rw [max_eq_left hba]
          linarith [Real.rpow_nonneg (Nat.cast_nonneg b) σ]
      have hp_bound := hlog_m_bound p q hp hq
      have hq_bound := hlog_m_bound q p hq hp
      rw [max_comm] at hq_bound
      have hmain : (((p + q : ℕ) : ℝ)) ^ σ * Real.log ((p + q : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (σ - 1) * ((p : ℝ) ^ σ + (q : ℝ) ^ σ) * (Real.log 2 + Real.log (m : ℝ)) :=
        mul_le_mul hconv_rpow hlog_pq (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p + q)))
          (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hmain hτ.le
      dsimp only [K, m] at hmul hp_bound hq_bound ⊢
      have hpos_2τ : 0 ≤ (2 : ℝ) ^ (σ - 1) * τ := by positivity
      have hpq_log_sum : ((p : ℝ) ^ σ + (q : ℝ) ^ σ) * Real.log ((max p q : ℕ) : ℝ) ≤
          (p : ℝ) ^ σ + (q : ℝ) ^ σ +
            ((p : ℝ) ^ σ * Real.log (p : ℝ) + (q : ℝ) ^ σ * Real.log (q : ℝ)) := by
        linarith
      have hscaled := mul_le_mul_of_nonneg_left hpq_log_sum hpos_2τ
      linarith

/-- Ratio bound (4) (`NizOcena`, Subsection 2.3): for $\tau > 0$, $\sigma > 1$, and $p \ge 1$,
$$\frac{M_{p-1}^{\tau,\sigma}}{M_p^{\tau,\sigma}} \le \frac{1}{(2p)^{\tau (p-1)^{\sigma-1}}}.$$ -/
theorem extendedGevreyM_ratio_le {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) {p : ℕ} (hp : 1 ≤ p) :
    extendedGevreyM τ σ (p - 1) / extendedGevreyM τ σ p ≤
      1 / ((2 * (p : ℝ)) ^ (τ * ((p - 1 : ℕ) : ℝ) ^ (σ - 1))) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp [Real.zero_rpow hσ1.ne']
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp2)
    have hpos_l : 0 < extendedGevreyM τ σ (p - 1) / extendedGevreyM τ σ p :=
      div_pos (extendedGevreyM_pos τ σ (p - 1)) (extendedGevreyM_pos τ σ p)
    have hpos_r : 0 < 1 / ((2 * (p : ℝ)) ^ (τ * ((p - 1 : ℕ) : ℝ) ^ (σ - 1))) :=
      div_pos zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    rw [← Real.log_le_log_iff hpos_l hpos_r,
      Real.log_div (extendedGevreyM_pos τ σ (p - 1)).ne' (extendedGevreyM_pos τ σ p).ne',
      one_div, Real.log_inv, Real.log_rpow (by positivity),
      Real.log_mul two_ne_zero hp_pos.ne', log_extendedGevreyM, log_extendedGevreyM]
    have hlog_step : ((p - 1 : ℕ) : ℝ) * (Real.log ((p - 1 : ℕ) : ℝ) - Real.log (p : ℝ)) ≤
        -Real.log 2 := by
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simp [Nat.cast_sub hp]
      have hratio_ge1 : (1 : ℝ) ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [one_le_div hpm1_pos, hp1]; linarith
      have hbern : (2 : ℝ) ≤ ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ (p - 1) := by
        have hstep : (p : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 + 1 / ((p - 1 : ℕ) : ℝ) := by
          rw [one_add_div hpm1_pos.ne', hp1]; ring
        have h1 : 1 + ((p - 1 : ℕ) : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) ≤
            (1 + 1 / ((p - 1 : ℕ) : ℝ)) ^ (p - 1) :=
          one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ) by positivity])
            (p - 1)
        have hmul : ((p - 1 : ℕ) : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) = 1 :=
          mul_one_div_cancel hpm1_pos.ne'
        rw [hstep]
        linarith
      have hlog_pos : 0 < ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ (p - 1) := by positivity
      have hlog2 := Real.log_le_log zero_lt_two hbern
      rw [Real.log_pow, Real.log_div hp_pos.ne' hpm1_pos.ne'] at hlog2
      linarith
    have hdiff_pow : ((p - 1 : ℕ) : ℝ) ^ (σ - 1) ≤ (p : ℝ) ^ σ - ((p - 1 : ℕ) : ℝ) ^ σ := by
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ σ)
        (fun t : ℝ ↦ σ * t ^ (σ - 1))
        (show ((p - 1 : ℕ) : ℝ) < (p : ℝ) by exact_mod_cast Nat.sub_lt hp zero_lt_one)
        (fun t ht ↦ (Real.continuousAt_rpow_const t σ
          (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
      have hden : (p : ℝ) - ((p - 1 : ℕ) : ℝ) = 1 := by
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simp [Nat.cast_sub hp]
        rw [hp1]; ring
      have hslope : (p : ℝ) ^ σ - ((p - 1 : ℕ) : ℝ) ^ σ = σ * c ^ (σ - 1) := by
        have h1 := hmv.symm
        rw [hden, div_one] at h1
        exact h1
      have hc_ge : ((p - 1 : ℕ) : ℝ) ^ (σ - 1) ≤ c ^ (σ - 1) :=
        Real.rpow_le_rpow hpm1_pos.le hc.1.le hσ1.le
      rw [hslope]
      nlinarith [Real.rpow_nonneg hpm1_pos.le (σ - 1)]
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
    have hpow_split : ((p - 1 : ℕ) : ℝ) ^ σ =
        ((p - 1 : ℕ) : ℝ) ^ (σ - 1) * ((p - 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add_one hpm1_pos.ne', sub_add_cancel]
    have h1 : τ * ((p - 1 : ℕ) : ℝ) ^ σ * (Real.log ((p - 1 : ℕ) : ℝ) - Real.log (p : ℝ)) ≤
        -τ * ((p - 1 : ℕ) : ℝ) ^ (σ - 1) * Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog_step
        (mul_nonneg hτ.le (Real.rpow_nonneg hpm1_pos.le (σ - 1)))
      calc
        τ * ((p - 1 : ℕ) : ℝ) ^ σ * (Real.log ((p - 1 : ℕ) : ℝ) - Real.log (p : ℝ))
            = (τ * ((p - 1 : ℕ) : ℝ) ^ (σ - 1)) *
                (((p - 1 : ℕ) : ℝ) * (Real.log ((p - 1 : ℕ) : ℝ) - Real.log (p : ℝ))) := by
              rw [hpow_split]; ring
        _ ≤ (τ * ((p - 1 : ℕ) : ℝ) ^ (σ - 1)) * (-Real.log 2) := hm
        _ = -τ * ((p - 1 : ℕ) : ℝ) ^ (σ - 1) * Real.log 2 := by ring
    have h2 : -τ * (((p : ℝ) ^ σ - ((p - 1 : ℕ) : ℝ) ^ σ) * Real.log (p : ℝ)) ≤
        -τ * (((p - 1 : ℕ) : ℝ) ^ (σ - 1) * Real.log (p : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hdiff_pow hlogp_nonneg
      nlinarith
    linarith

/-- Non-quasianalyticity condition `(M.3)'` (Subsection 2.3): for $\tau > 0$ and $\sigma > 1$,
$\sum_{p=1}^{\infty} \frac{M_{p-1}^{\tau,\sigma}}{M_p^{\tau,\sigma}} < \infty$. -/
theorem summable_extendedGevreyM_ratio {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    Summable (fun p : ℕ ↦ extendedGevreyM τ σ p / extendedGevreyM τ σ (p + 1)) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hsum_sq : Summable (fun p : ℕ ↦ 1 / (((p : ℝ) + 1) ^ (2 : ℕ))) := by
    have h1 := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 1).mpr h1
  have htend : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (σ - 1)) atTop atTop :=
    (tendsto_rpow_atTop hσ1).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (2 / τ)
  rw [← summable_nat_add_iff (N + 1)]
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (extendedGevreyM_pos τ σ (k + (N + 1))).le
      (extendedGevreyM_pos τ σ (k + (N + 1) + 1)).le)
    (fun k ↦ ?_) ((summable_nat_add_iff (N + 1)).mpr hsum_sq)
  set p : ℕ := k + (N + 1)
  have hpow_ge : 2 ≤ τ * (p : ℝ) ^ (σ - 1) := by
    have h2 := mul_le_mul_of_nonneg_left (hN p (by omega)) hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at h2
  have hratio := extendedGevreyM_ratio_le hτ hσ (show 1 ≤ p + 1 by omega)
  simp only [Nat.add_sub_cancel] at hratio
  have hp1_ge : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hbase : (p : ℝ) + 1 ≤ 2 * ((p + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpow2 : ((p : ℝ) + 1) ^ (2 : ℕ) ≤
      (2 * ((p + 1 : ℕ) : ℝ)) ^ (τ * (p : ℝ) ^ (σ - 1)) := by
    calc
      ((p : ℝ) + 1) ^ (2 : ℕ) = ((p : ℝ) + 1) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ ((p : ℝ) + 1) ^ (τ * (p : ℝ) ^ (σ - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hp1_ge hpow_ge
      _ ≤ (2 * ((p + 1 : ℕ) : ℝ)) ^ (τ * (p : ℝ) ^ (σ - 1)) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hinv : 1 / ((2 * ((p + 1 : ℕ) : ℝ)) ^ (τ * (p : ℝ) ^ (σ - 1))) ≤
      1 / (((p : ℝ) + 1) ^ (2 : ℕ)) :=
    one_div_le_one_div_of_le (by positivity) hpow2
  exact hratio.trans hinv

/-- Komatsu condition `(M.1)` (logarithmic convexity) on a defining sequence `M : ℕ → ℝ`. -/
@[expose] def SatisfiesM1 (M : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → M p ^ 2 ≤ M (p - 1) * M (p + 1)

/-- Definitional unfolding of `SatisfiesM1`. -/
theorem satisfiesM1_def (M : ℕ → ℝ) :
    SatisfiesM1 M = ∀ p : ℕ, 1 ≤ p → M p ^ 2 ≤ M (p - 1) * M (p + 1) := rfl

/-- Komatsu condition `(M.2)` (stability under ultradifferential operators) on `M : ℕ → ℝ`. -/
@[expose] def SatisfiesM2 (M : ℕ → ℝ) : Prop :=
  ∃ A > 0, ∃ C > 0, ∀ p q : ℕ, M (p + q) ≤ A * C ^ (p + q) * M p * M q

/-- Definitional unfolding of `SatisfiesM2`. -/
theorem satisfiesM2_def (M : ℕ → ℝ) :
    SatisfiesM2 M = ∃ A > 0, ∃ C > 0, ∀ p q : ℕ, M (p + q) ≤ A * C ^ (p + q) * M p * M q := rfl

/-- Komatsu condition `(M.2)'` (moderate growth / stability under derivation) on `M : ℕ → ℝ`. -/
@[expose] def SatisfiesM2Prime (M : ℕ → ℝ) : Prop :=
  ∃ A > 0, ∃ C > 0, ∀ p : ℕ, M (p + 1) ≤ A * C ^ p * M p

/-- Definitional unfolding of `SatisfiesM2Prime`. -/
theorem satisfiesM2Prime_def (M : ℕ → ℝ) :
    SatisfiesM2Prime M = ∃ A > 0, ∃ C > 0, ∀ p : ℕ, M (p + 1) ≤ A * C ^ p * M p := rfl

/-- Komatsu non-quasianalyticity condition `(M.3)'` on `M : ℕ → ℝ`. -/
@[expose] def SatisfiesM3Prime (M : ℕ → ℝ) : Prop :=
  Summable (fun p : ℕ ↦ M p / M (p + 1))

/-- Definitional unfolding of `SatisfiesM3Prime`. -/
theorem satisfiesM3Prime_def (M : ℕ → ℝ) :
    SatisfiesM3Prime M = Summable (fun p : ℕ ↦ M p / M (p + 1)) := rfl

private lemma nat_pow_le_exp_mul_factorial (p : ℕ) :
    (p : ℝ) ^ p ≤ Real.exp p * (p.factorial : ℝ) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hratio : ((n + 1 : ℕ) : ℝ) ^ n ≤ Real.exp 1 * (n : ℝ) ^ n := by
        have h1 : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
          have hstep : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
            push_cast; field_simp [hn0.ne']
          have hexp : (1 + 1 / (n : ℝ)) ≤ Real.exp (1 / (n : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (n : ℝ))]
          have hpow : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hexp n
          have heq : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp [hn0.ne']
          linarith [hstep ▸ hpow]
        have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hn0.le n)
        rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hn0.ne')] at hmul
      have hexp_eq : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (n : ℝ) := by
        push_cast; rw [add_comm, Real.exp_add]
      calc
        ((n + 1 : ℕ) : ℝ) ^ (n + 1)
            = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := by rw [pow_succ']
        _ ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp 1 * (n : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp 1 * (Real.exp n * (n.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ih (Real.exp_pos 1).le) (by positivity)
        _ = Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
            rw [hexp_eq, Nat.factorial_succ]; push_cast; ring

/-- Comparison between $M_p^{\tau, 1} = p^{\tau p}$ and the Gevrey sequence $p!^\tau$
(Subsection 2.3): for $\tau \ge 0$ and all $p \in \mathbb{N}$,
$$p!^\tau \le M_p^{\tau, 1} \le (e^\tau)^p p!^\tau.$$ -/
theorem extendedGevreyM_stirling_bounds {τ : ℝ} (hτ : 0 ≤ τ) (p : ℕ) :
    (p.factorial : ℝ) ^ τ ≤ extendedGevreyM τ 1 p ∧
      extendedGevreyM τ 1 p ≤ (Real.exp τ) ^ p * (p.factorial : ℝ) ^ τ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [extendedGevreyM_of_ne_zero τ 1 hp.ne']
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hpow_eq : (p : ℝ) ^ (τ * (p : ℝ) ^ (1 : ℝ)) = ((p : ℝ) ^ p) ^ τ := by
      rw [Real.rpow_one, mul_comm, Real.rpow_mul hp0.le, Real.rpow_natCast]
    rw [hpow_eq]
    have hfact_le : (p.factorial : ℝ) ≤ (p : ℝ) ^ p := by
      have hn : p.factorial ≤ p ^ p := Nat.factorial_le_pow p
      exact_mod_cast hn
    have hleft : (p.factorial : ℝ) ^ τ ≤ ((p : ℝ) ^ p) ^ τ :=
      Real.rpow_le_rpow (by positivity) hfact_le hτ
    have hright : ((p : ℝ) ^ p) ^ τ ≤ (Real.exp τ) ^ p * (p.factorial : ℝ) ^ τ := by
      calc
        ((p : ℝ) ^ p) ^ τ ≤ (Real.exp p * (p.factorial : ℝ)) ^ τ :=
          Real.rpow_le_rpow (by positivity) (nat_pow_le_exp_mul_factorial p) hτ
        _ = (Real.exp p) ^ τ * (p.factorial : ℝ) ^ τ :=
          Real.mul_rpow (Real.exp_pos _).le (by positivity)
        _ = (Real.exp τ) ^ p * (p.factorial : ℝ) ^ τ := by
          rw [← Real.exp_mul, mul_comm (p : ℝ) τ, Real.exp_mul, Real.rpow_natCast]
    exact ⟨hleft, hright⟩

/-- When $\sigma = 1$, `(M.3)'` holds for $M_p^{\tau, 1}$ if and only if $\tau > 1$
(Subsection 2.3). -/
theorem summable_extendedGevreyM_ratio_sigma_one_iff {τ : ℝ} (hτ : 0 < τ) :
    SatisfiesM3Prime (extendedGevreyM τ 1) ↔ 1 < τ := by
  rw [satisfiesM3Prime_def]
  have hterm_le : ∀ p : ℕ, 1 ≤ p →
      extendedGevreyM τ 1 p / extendedGevreyM τ 1 (p + 1) ≤
        1 / ((p + 1 : ℕ) : ℝ) ^ τ := by
    intro p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hp1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    rw [extendedGevreyM_of_ne_zero τ 1 (by omega), extendedGevreyM_of_ne_zero τ 1 (by omega)]
    simp only [Real.rpow_one]
    have hsplit : ((p + 1 : ℕ) : ℝ) ^ (τ * ((p + 1 : ℕ) : ℝ)) =
        ((p + 1 : ℕ) : ℝ) ^ (τ * (p : ℝ)) * ((p + 1 : ℕ) : ℝ) ^ τ := by
      rw [← Real.rpow_add hp1]; congr 1; push_cast; ring
    have hbase : (p : ℝ) ^ (τ * (p : ℝ)) ≤ ((p + 1 : ℕ) : ℝ) ^ (τ * (p : ℝ)) :=
      Real.rpow_le_rpow hp0.le (by exact_mod_cast Nat.le_succ p) (by positivity)
    rw [hsplit, div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hp1 _) (Real.rpow_pos_of_pos hp1 _))
      (Real.rpow_pos_of_pos hp1 _), one_mul]
    exact mul_le_mul_of_nonneg_right hbase (Real.rpow_pos_of_pos hp1 _).le
  have hterm_ge : ∀ p : ℕ, 1 ≤ p →
      (Real.exp (-τ)) / ((p + 1 : ℕ) : ℝ) ^ τ ≤
        extendedGevreyM τ 1 p / extendedGevreyM τ 1 (p + 1) := by
    intro p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hp1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    rw [extendedGevreyM_of_ne_zero τ 1 (by omega), extendedGevreyM_of_ne_zero τ 1 (by omega)]
    simp only [Real.rpow_one]
    have hpow_le : (((p + 1 : ℕ) : ℝ) / (p : ℝ)) ^ p ≤ Real.exp 1 := by
      have hstep : ((p + 1 : ℕ) : ℝ) / (p : ℝ) = 1 + 1 / (p : ℝ) := by
        push_cast; field_simp [hp0.ne']
      have hexp : 1 + 1 / (p : ℝ) ≤ Real.exp (1 / (p : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (p : ℝ))]
      have h2 := pow_le_pow_left₀ (by positivity) hexp p
      have heq : (Real.exp (1 / (p : ℝ))) ^ p = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp [hp0.ne']
      linarith [hstep ▸ h2]
    have hratio_ge : Real.exp (-1) ≤ ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ (p : ℝ) := by
      rw [Real.rpow_natCast, Real.exp_neg, ← inv_div ((p + 1 : ℕ) : ℝ) (p : ℝ), inv_pow]
      exact inv_anti₀ (by positivity) hpow_le
    have htau_ge : Real.exp (-τ) ≤ ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ (τ * (p : ℝ)) := by
      have h1 : (Real.exp (-1)) ^ τ ≤ (((p : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ (p : ℝ)) ^ τ :=
        Real.rpow_le_rpow (Real.exp_pos _).le hratio_ge hτ.le
      rw [← Real.exp_mul, ← Real.rpow_mul (by positivity)] at h1
      simpa only [neg_one_mul, mul_comm (p : ℝ) τ] using h1
    have hsplit : ((p + 1 : ℕ) : ℝ) ^ (τ * ((p + 1 : ℕ) : ℝ)) =
        ((p + 1 : ℕ) : ℝ) ^ (τ * (p : ℝ)) * ((p + 1 : ℕ) : ℝ) ^ τ := by
      rw [← Real.rpow_add hp1]; congr 1; push_cast; ring
    rw [hsplit, div_mul_eq_div_div, ← Real.div_rpow hp0.le hp1.le]
    exact div_le_div_of_nonneg_right htau_ge (Real.rpow_nonneg hp1.le τ)
  constructor
  · intro hsum
    by_contra! hτ1
    have hdiv_ge : Summable (fun p : ℕ ↦ (Real.exp (-τ)) / ((p + 1 : ℕ) : ℝ) ^ τ) → False := by
      intro hs
      have hs1 : Summable (fun p : ℕ ↦ 1 / ((p + 1 : ℕ) : ℝ) ^ τ) := by
        have := hs.mul_left (Real.exp τ)
        refine this.congr fun p ↦ ?_
        rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hs0 : Summable (fun p : ℕ ↦ 1 / (p : ℝ) ^ τ) := by
        rw [← summable_nat_add_iff 1]
        exact hs1.congr fun p ↦ by push_cast; rfl
      have hs_rpow : Summable (fun p : ℕ ↦ ((p : ℝ) ^ τ)⁻¹) := by
        simpa only [one_div] using hs0
      rw [Real.summable_nat_rpow_inv] at hs_rpow
      linarith
    apply hdiv_ge
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ hterm_ge (p + 1) (by omega))
      ((summable_nat_add_iff 1).mpr hsum)
  · intro hτ1
    rw [← summable_nat_add_iff 1]
    have hs_rpow : Summable (fun p : ℕ ↦ ((p : ℝ) ^ τ)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hτ1
    have hs2 : Summable (fun p : ℕ ↦ 1 / (((p + 1 : ℕ) + 1 : ℕ) : ℝ) ^ τ) := by
      have hs_shift := (summable_nat_add_iff 2).mpr hs_rpow
      refine hs_shift.congr fun p ↦ ?_
      simp only [one_div]
    refine Summable.of_nonneg_of_le
      (fun p ↦ div_nonneg (extendedGevreyM_pos τ 1 (p + 1)).le
        (extendedGevreyM_pos τ 1 (p + 2)).le)
      (fun p ↦ by simpa [Nat.add_assoc] using hterm_le (p + 1) (by omega)) hs2

/-- Failure of `(M.2)` for $M_p^{\tau,\sigma}$ (Subsection 2.3 Remark): for every $\tau > 0$
and $\sigma > 1$, $M_p^{\tau,\sigma}$ does not satisfy `(M.2)`. -/
theorem extendedGevreyM_not_M2 {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ¬ SatisfiesM2 (extendedGevreyM τ σ) := by
  rintro ⟨A, hA, C, hC, hM2⟩
  have h2pow : (2 : ℝ) < (2 : ℝ) ^ σ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hσ
  have hc_pos : 0 < τ * ((2 : ℝ) ^ σ - 2) := mul_pos hτ (sub_pos.mpr h2pow)
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have htend_log : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (σ - 1) * Real.log (p : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop hσ1).atTop_mul_atTop₀ Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop
  set R : ℝ := (max 0 (Real.log A) + 2 * max 0 (Real.log C) + 1) / (τ * ((2 : ℝ) ^ σ - 2))
  obtain ⟨p, hp⟩ := (htend_log.eventually (Ici_mem_atTop (max R 1))).exists
  have hp_ge1 : 1 ≤ p := by
    by_contra! hp0
    have hp_zero : p = 0 := by omega
    subst hp_zero
    simp only [CharP.cast_eq_zero, Real.zero_rpow hσ1.ne', Real.log_zero, mul_zero] at hp
    linarith [le_max_right R (1 : ℝ)]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_ge1
  have h2p_ne : p + p ≠ 0 := by omega
  have hbound := hM2 p p
  have hpos_l : 0 < extendedGevreyM τ σ (p + p) := extendedGevreyM_pos τ σ (p + p)
  have hpos_r : 0 < A * C ^ (p + p) * extendedGevreyM τ σ p * extendedGevreyM τ σ p :=
    mul_pos (mul_pos (mul_pos hA (pow_pos hC (p + p))) (extendedGevreyM_pos τ σ p))
      (extendedGevreyM_pos τ σ p)
  rw [← Real.log_le_log_iff hpos_l hpos_r,
    Real.log_mul (mul_pos (mul_pos hA (pow_pos hC _)) (extendedGevreyM_pos τ σ p)).ne'
      (extendedGevreyM_pos τ σ p).ne',
    Real.log_mul (mul_pos hA (pow_pos hC _)).ne' (extendedGevreyM_pos τ σ p).ne',
    Real.log_mul hA.ne' (pow_pos hC _).ne', Real.log_pow,
    log_extendedGevreyM, log_extendedGevreyM] at hbound
  have h2p_eq : ((p + p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
  have hlog2p : Real.log (p : ℝ) ≤ Real.log ((p + p : ℕ) : ℝ) :=
    Real.log_le_log hp_pos (by exact_mod_cast (by omega : p ≤ p + p))
  have h2p_pow : (((p + p : ℕ) : ℝ)) ^ σ = (2 : ℝ) ^ σ * (p : ℝ) ^ σ := by
    rw [h2p_eq, Real.mul_rpow zero_le_two hp_pos.le]
  have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_ge1)
  have hlhs_ge : τ * (2 : ℝ) ^ σ * (p : ℝ) ^ σ * Real.log (p : ℝ) ≤
      τ * ((p + p : ℕ) : ℝ) ^ σ * Real.log ((p + p : ℕ) : ℝ) := by
    rw [h2p_pow]
    have hcoeff : 0 ≤ τ * (2 : ℝ) ^ σ * (p : ℝ) ^ σ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog2p hcoeff
    linarith
  have hp_pow_split : (p : ℝ) ^ σ = (p : ℝ) * (p : ℝ) ^ (σ - 1) := by
    conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
    rw [Real.rpow_add hp_pos, Real.rpow_one]
  have hgap : τ * ((2 : ℝ) ^ σ - 2) * ((p : ℝ) ^ (σ - 1) * Real.log (p : ℝ)) ≥
      max 0 (Real.log A) + 2 * max 0 (Real.log C) + 1 := by
    have h1 : R ≤ (p : ℝ) ^ (σ - 1) * Real.log (p : ℝ) := (le_max_left R 1).trans hp
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at h2
  have hp1_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge1
  have hmul_p :
      τ * ((2 : ℝ) ^ σ - 2) * ((p : ℝ) ^ σ * Real.log (p : ℝ)) ≥
        (p : ℝ) * (max 0 (Real.log A) + 2 * max 0 (Real.log C) + 1) := by
    have htmp : τ * ((2 : ℝ) ^ σ - 2) * ((p : ℝ) ^ σ * Real.log (p : ℝ)) =
        (p : ℝ) * (τ * ((2 : ℝ) ^ σ - 2) * ((p : ℝ) ^ (σ - 1) * Real.log (p : ℝ))) := by
      rw [hp_pow_split]; ring
    rw [htmp]
    exact mul_le_mul_of_nonneg_left hgap hp_pos.le
  have hrhs_le : Real.log A + ((p + p : ℕ) : ℝ) * Real.log C ≤
      (p : ℝ) * (max 0 (Real.log A) + 2 * max 0 (Real.log C)) := by
    have hA' : Real.log A ≤ (p : ℝ) * max 0 (Real.log A) := by
      calc
        Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
        _ = 1 * max 0 (Real.log A) := (one_mul _).symm
        _ ≤ (p : ℝ) * max 0 (Real.log A) :=
            mul_le_mul_of_nonneg_right hp1_ge (le_max_left 0 _)
    have hC' : ((p + p : ℕ) : ℝ) * Real.log C ≤ (p : ℝ) * (2 * max 0 (Real.log C)) := by
      rw [h2p_eq]
      calc
        2 * (p : ℝ) * Real.log C ≤ 2 * (p : ℝ) * max 0 (Real.log C) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ = (p : ℝ) * (2 * max 0 (Real.log C)) := by ring
    linarith
  linarith

/-- For $1 \le \sigma < 2$ and $\tau > 0$, $M_p^{\tau,\sigma}$ **satisfies** `(M.2)'`
(correcting the remark after Subsection 2.3 in `main.tex:376-378`). -/
theorem extendedGevreyM_M2prime_of_lt_two {τ σ : ℝ} (hτ : 0 < τ) (hσ1 : 1 ≤ σ) (hσ2 : σ < 2) :
    SatisfiesM2Prime (extendedGevreyM τ σ) := by
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ1
  have h2s : 0 < 2 - σ := sub_pos.mpr hσ2
  set K : ℝ := τ + τ * σ * (2 : ℝ) ^ (σ - 1) * (2 / (2 - σ))
  have hK : 0 ≤ K := by positivity
  refine ⟨1, zero_lt_one, Real.exp K, Real.exp_pos K, fun p ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hpos_l : 0 < extendedGevreyM τ σ (p + 1) := extendedGevreyM_pos τ σ (p + 1)
    have hpos_r : 0 < 1 * (Real.exp K) ^ p * extendedGevreyM τ σ p :=
      mul_pos (mul_pos zero_lt_one (pow_pos (Real.exp_pos K) p)) (extendedGevreyM_pos τ σ p)
    rw [← Real.log_le_log_iff hpos_l hpos_r, one_mul,
      Real.log_mul (pow_pos (Real.exp_pos K) p).ne' (extendedGevreyM_pos τ σ p).ne',
      Real.log_pow, Real.log_exp, log_extendedGevreyM, log_extendedGevreyM]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hp1_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hp1_le : ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
      push_cast; linarith
    have hlog_step : Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ) ≤ 1 / (p : ℝ) := by
      rw [← Real.log_div hp1_pos.ne' hp_pos.ne']
      have h1 : Real.log (((p + 1 : ℕ) : ℝ) / (p : ℝ)) ≤
          ((p + 1 : ℕ) : ℝ) / (p : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp1_pos hp_pos)
      have h2 : ((p + 1 : ℕ) : ℝ) / (p : ℝ) - 1 = 1 / (p : ℝ) := by
        push_cast; field_simp [hp_pos.ne']; ring
      linarith
    have hpow_le_p : (p : ℝ) ^ (σ - 1) ≤ (p : ℝ) := by
      have : (p : ℝ) ^ (σ - 1) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_ge (by linarith)
      simpa only [Real.rpow_one] using this
    have hterm1 : τ * (p : ℝ) ^ σ * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) ≤
        τ * (p : ℝ) := by
      have hp_split : (p : ℝ) ^ σ = (p : ℝ) ^ (σ - 1) * (p : ℝ) := by
        rw [← Real.rpow_add_one hp_pos.ne', sub_add_cancel]
      have h1 := mul_le_mul_of_nonneg_left hlog_step
        (mul_nonneg hτ.le (Real.rpow_nonneg hp_pos.le σ))
      have h2 : τ * (p : ℝ) ^ σ * (1 / (p : ℝ)) = τ * (p : ℝ) ^ (σ - 1) := by
        rw [hp_split]; field_simp [hp_pos.ne']
      nlinarith
    have hdiff_pow : ((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ ≤
        σ * (2 : ℝ) ^ (σ - 1) * (p : ℝ) ^ (σ - 1) := by
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ σ)
        (fun t : ℝ ↦ σ * t ^ (σ - 1))
        (show (p : ℝ) < ((p + 1 : ℕ) : ℝ) by push_cast; linarith)
        (fun t ht ↦ (Real.continuousAt_rpow_const t σ
          (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
      have hslope : (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) / (((p + 1 : ℕ) : ℝ) - (p : ℝ)) =
          σ * c ^ (σ - 1) := hmv.symm
      have hden : ((p + 1 : ℕ) : ℝ) - (p : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one] at hslope
      have hpow_c : c ^ (σ - 1) ≤ (2 * (p : ℝ)) ^ (σ - 1) :=
        Real.rpow_le_rpow (by linarith [hc.1]) (hc.2.le.trans hp1_le) (sub_nonneg.mpr hσ1)
      rw [Real.mul_rpow (by positivity) hp_pos.le] at hpow_c
      rw [hslope]; nlinarith
    have hlog_rpow_le : Real.log ((p + 1 : ℕ) : ℝ) ≤
        ((p + 1 : ℕ) : ℝ) ^ (2 - σ) / (2 - σ) := by
      have h1 : (2 - σ) * Real.log ((p + 1 : ℕ) : ℝ) =
          Real.log (((p + 1 : ℕ) : ℝ) ^ (2 - σ)) :=
        (Real.log_rpow hp1_pos (2 - σ)).symm
      have h2 : Real.log (((p + 1 : ℕ) : ℝ) ^ (2 - σ)) ≤ ((p + 1 : ℕ) : ℝ) ^ (2 - σ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp1_pos (2 - σ))]
      exact (le_div_iff₀ h2s).mpr (by linarith)
    have hprod_p : (p : ℝ) ^ (σ - 1) * Real.log ((p + 1 : ℕ) : ℝ) ≤
        (2 / (2 - σ)) * (p : ℝ) := by
      have h1 : (p : ℝ) ^ (σ - 1) ≤ ((p + 1 : ℕ) : ℝ) ^ (σ - 1) :=
        Real.rpow_le_rpow hp_pos.le (by exact_mod_cast Nat.le_succ p) (sub_nonneg.mpr hσ1)
      have h2 : (p : ℝ) ^ (σ - 1) * Real.log ((p + 1 : ℕ) : ℝ) ≤
          ((p + 1 : ℕ) : ℝ) ^ (σ - 1) * (((p + 1 : ℕ) : ℝ) ^ (2 - σ) / (2 - σ)) :=
        mul_le_mul h1 hlog_rpow_le
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p + 1))) (by positivity)
      have h3 : ((p + 1 : ℕ) : ℝ) ^ (σ - 1) * ((p + 1 : ℕ) : ℝ) ^ (2 - σ) =
          ((p + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_add hp1_pos]
        simpa only [Real.rpow_one] using
          congrArg (((p + 1 : ℕ) : ℝ) ^ ·) (by ring : σ - 1 + (2 - σ) = 1)
      calc
        (p : ℝ) ^ (σ - 1) * Real.log ((p + 1 : ℕ) : ℝ)
            ≤ ((p + 1 : ℕ) : ℝ) / (2 - σ) := by
              rw [mul_div_assoc', h3] at h2; exact h2
        _ ≤ (2 * (p : ℝ)) / (2 - σ) := div_le_div_of_nonneg_right hp1_le h2s.le
        _ = (2 / (2 - σ)) * (p : ℝ) := by ring
    have hterm2 : τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) ≤
        τ * σ * (2 : ℝ) ^ (σ - 1) * (2 / (2 - σ)) * (p : ℝ) := by
      have h1 : (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) ≤
          (σ * (2 : ℝ) ^ (σ - 1) * (p : ℝ) ^ (σ - 1)) * Real.log ((p + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hdiff_pow
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p + 1)))
      have h2 := mul_le_mul_of_nonneg_left hprod_p
        (show 0 ≤ τ * σ * (2 : ℝ) ^ (σ - 1) by positivity)
      have h3 : τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) ≤
          τ * σ * (2 : ℝ) ^ (σ - 1) * ((p : ℝ) ^ (σ - 1) * Real.log ((p + 1 : ℕ) : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left h1 hτ.le
        linarith
      linarith
    have hsplit : τ * ((p + 1 : ℕ) : ℝ) ^ σ * Real.log ((p + 1 : ℕ) : ℝ) -
        τ * (p : ℝ) ^ σ * Real.log (p : ℝ) =
        τ * (p : ℝ) ^ σ * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) +
          τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) := by ring
    dsimp only [K]
    linarith

/-- For $\sigma \ge 2$ and $\tau > 0$, $M_p^{\tau,\sigma}$ fails to satisfy `(M.2)'`
(Subsection 2.3 Remark). -/
theorem extendedGevreyM_not_M2prime_of_two_le {τ σ : ℝ} (hτ : 0 < τ) (hσ : 2 ≤ σ) :
    ¬ SatisfiesM2Prime (extendedGevreyM τ σ) := by
  rintro ⟨A, hA, C, hC, hM2p⟩
  have hσ1 : 0 < σ - 1 := by linarith
  set B : ℝ := (max 0 (Real.log A) + max 0 (Real.log C) + 1) / τ
  obtain ⟨p, hp⟩ := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually
    (Ici_mem_atTop (max B 1))).exists
  have hp_ge1 : 1 ≤ p := by
    by_contra! hp0
    have hpz : p = 0 := by omega
    subst hpz
    simp only [Function.comp_apply, CharP.cast_eq_zero, Real.log_zero] at hp
    linarith [le_max_right B (1 : ℝ)]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_ge1
  have hbound := hM2p p
  have hpos_l : 0 < extendedGevreyM τ σ (p + 1) := extendedGevreyM_pos τ σ (p + 1)
  have hpos_r : 0 < A * C ^ p * extendedGevreyM τ σ p :=
    mul_pos (mul_pos hA (pow_pos hC p)) (extendedGevreyM_pos τ σ p)
  rw [← Real.log_le_log_iff hpos_l hpos_r,
    Real.log_mul (mul_pos hA (pow_pos hC p)).ne' (extendedGevreyM_pos τ σ p).ne',
    Real.log_mul hA.ne' (pow_pos hC p).ne', Real.log_pow,
    log_extendedGevreyM, log_extendedGevreyM] at hbound
  have hp1_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge1
  have hdiff_pow : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ := by
    obtain ⟨c, hc, hslope⟩ := rpow_succ_sub_rpow_eq_deriv (σ := σ) hp_ge1
    have hpc : (p : ℝ) ^ (1 : ℝ) ≤ c ^ (σ - 1) := by
      calc
        (p : ℝ) ^ (1 : ℝ) ≤ (p : ℝ) ^ (σ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hp1_ge (by linarith)
        _ ≤ c ^ (σ - 1) := Real.rpow_le_rpow hp_pos.le hc.1.le hσ1.le
    rw [Real.rpow_one] at hpc
    rw [hslope]
    nlinarith
  have hlog_mono : Real.log (p : ℝ) ≤ Real.log ((p + 1 : ℕ) : ℝ) :=
    Real.log_le_log hp_pos (by exact_mod_cast Nat.le_succ p)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1_ge
  have hstep1 : τ * (p : ℝ) * Real.log (p : ℝ) ≤
      τ * ((p + 1 : ℕ) : ℝ) ^ σ * Real.log ((p + 1 : ℕ) : ℝ) -
        τ * (p : ℝ) ^ σ * Real.log (p : ℝ) := by
    calc
      τ * (p : ℝ) * Real.log (p : ℝ)
          ≤ τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log (p : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiff_pow hτ.le) hlogp_nn
            linarith
      _ ≤ τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) := by
            have hsub : 0 ≤ ((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ := by linarith
            exact mul_le_mul_of_nonneg_left hlog_mono (mul_nonneg hτ.le hsub)
      _ ≤ τ * (p : ℝ) ^ σ * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) +
            τ * (((p + 1 : ℕ) : ℝ) ^ σ - (p : ℝ) ^ σ) * Real.log ((p + 1 : ℕ) : ℝ) := by
            have h1 : 0 ≤ τ * (p : ℝ) ^ σ * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) :=
              mul_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg hp_pos.le σ))
                (sub_nonneg.mpr hlog_mono)
            linarith
      _ = τ * ((p + 1 : ℕ) : ℝ) ^ σ * Real.log ((p + 1 : ℕ) : ℝ) -
            τ * (p : ℝ) ^ σ * Real.log (p : ℝ) := by ring
  have hgap : (p : ℝ) * (max 0 (Real.log A) + max 0 (Real.log C) + 1) ≤
      τ * (p : ℝ) * Real.log (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left ((le_max_left B 1).trans hp) hτ.le
    rw [mul_div_cancel₀ _ hτ.ne'] at h1
    have h2 : (p : ℝ) * (max 0 (Real.log A) + max 0 (Real.log C) + 1) ≤
        (p : ℝ) * (τ * Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hp_pos.le
    linarith
  have hrhs_le : Real.log A + (p : ℝ) * Real.log C ≤
      (p : ℝ) * (max 0 (Real.log A) + max 0 (Real.log C)) := by
    have hA' : Real.log A ≤ (p : ℝ) * max 0 (Real.log A) := by
      calc
        Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
        _ = 1 * max 0 (Real.log A) := (one_mul _).symm
        _ ≤ (p : ℝ) * max 0 (Real.log A) := mul_le_mul_of_nonneg_right hp1_ge (le_max_left 0 _)
    have hC' : (p : ℝ) * Real.log C ≤ (p : ℝ) * max 0 (Real.log C) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hp_pos.le
    linarith
  linarith

theorem extendedGevreyM_mul (τ₁ τ₂ σ : ℝ) (p : ℕ) :
    extendedGevreyM τ₁ σ p * extendedGevreyM τ₂ σ p = extendedGevreyM (τ₁ + τ₂) σ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [extendedGevreyM_of_ne_zero _ _ hp.ne', extendedGevreyM_of_ne_zero _ _ hp.ne',
      extendedGevreyM_of_ne_zero _ _ hp.ne', ← Real.rpow_add (Nat.cast_pos.mpr hp)]
    congr 1; ring

theorem extendedGevreyM_mono_tau {τ₁ τ₂ σ : ℝ} (hτ : τ₁ ≤ τ₂) (p : ℕ) :
    extendedGevreyM τ₁ σ p ≤ extendedGevreyM τ₂ σ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [extendedGevreyM_of_ne_zero _ _ hp.ne', extendedGevreyM_of_ne_zero _ _ hp.ne']
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact Real.rpow_le_rpow_of_exponent_le hp1
      (mul_le_mul_of_nonneg_right hτ (Real.rpow_nonneg (Nat.cast_nonneg p) σ))

/-- Absorption of superexponential powers $C^{p^\sigma}$ into $M_p^{\tau,\sigma}$
(used in Subsection 2.5 and Section 3). -/
theorem exists_const_mul_rpow_le_extendedGevreyM {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K > 0, ∀ p : ℕ, C ^ ((p : ℝ) ^ σ) ≤ K * extendedGevreyM τ σ p := by
  rcases le_or_gt C 1 with hC1 | hC1
  · refine ⟨1, zero_lt_one, fun p ↦ ?_⟩
    rw [one_mul]
    exact (Real.rpow_le_one hC hC1 (Real.rpow_nonneg (Nat.cast_nonneg p) σ)).trans
      (one_le_extendedGevreyM hτ.le p)
  · obtain ⟨p₀, hp₀⟩ := exists_nat_ge (max 1 (C ^ (1 / τ)))
    have hp₀_ge1 : (1 : ℝ) ≤ (p₀ : ℝ) := (le_max_left 1 _).trans hp₀
    have hp₀_pos : 0 < p₀ := Nat.cast_pos.mp (zero_lt_one.trans_le hp₀_ge1)
    have hp₀_C : C ≤ (p₀ : ℝ) ^ τ := by
      have h1 : C ^ (1 / τ) ≤ (p₀ : ℝ) := (le_max_right 1 _).trans hp₀
      calc
        C = (C ^ (1 / τ)) ^ τ := by
              rw [← Real.rpow_mul hC, one_div_mul_cancel hτ.ne', Real.rpow_one]
        _ ≤ (p₀ : ℝ) ^ τ := Real.rpow_le_rpow (by positivity) h1 hτ.le
    set K : ℝ := C ^ ((p₀ : ℝ) ^ σ)
    have hK1 : 1 ≤ K := Real.one_le_rpow hC1.le (by positivity)
    refine ⟨K, zero_lt_one.trans_le hK1, fun p ↦ ?_⟩
    rcases le_or_gt p₀ p with hp | hp
    · have hp_ne : p ≠ 0 := by omega
      have hp_le : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hC_p : C ≤ (p : ℝ) ^ τ :=
        hp₀_C.trans (Real.rpow_le_rpow (by positivity) hp_le hτ.le)
      have h1 : C ^ ((p : ℝ) ^ σ) ≤ ((p : ℝ) ^ τ) ^ ((p : ℝ) ^ σ) :=
        Real.rpow_le_rpow hC hC_p (Real.rpow_nonneg (Nat.cast_nonneg p) σ)
      have h2 : ((p : ℝ) ^ τ) ^ ((p : ℝ) ^ σ) = extendedGevreyM τ σ p := by
        rw [extendedGevreyM_of_ne_zero τ σ hp_ne, ← Real.rpow_mul (Nat.cast_nonneg p)]
      calc
        C ^ ((p : ℝ) ^ σ) ≤ extendedGevreyM τ σ p := h2 ▸ h1
        _ ≤ K * extendedGevreyM τ σ p :=
            le_mul_of_one_le_left (extendedGevreyM_pos τ σ p).le hK1
    · have hp_lt : (p : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp.le
      have hexp : (p : ℝ) ^ σ ≤ (p₀ : ℝ) ^ σ :=
        Real.rpow_le_rpow (Nat.cast_nonneg p) hp_lt hσ.le
      have h1 : C ^ ((p : ℝ) ^ σ) ≤ K := Real.rpow_le_rpow_of_exponent_le hC1.le hexp
      exact h1.trans (le_mul_of_one_le_right (zero_lt_one.trans_le hK1).le
        (one_le_extendedGevreyM hτ.le p))

/-- Absorption of $C^{p^\sigma}$ when stepping from $\tau_1$ to any larger $\tau_2 > \tau_1$. -/
theorem exists_const_mul_extendedGevreyM_le {τ₁ τ₂ σ : ℝ} (hτ : τ₁ < τ₂) (hσ : 0 < σ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K > 0, ∀ p : ℕ,
      C ^ ((p : ℝ) ^ σ) * extendedGevreyM τ₁ σ p ≤ K * extendedGevreyM τ₂ σ p := by
  obtain ⟨K, hK, hbound⟩ := exists_const_mul_rpow_le_extendedGevreyM (sub_pos.mpr hτ) hσ hC
  refine ⟨K, hK, fun p ↦ ?_⟩
  calc
    C ^ ((p : ℝ) ^ σ) * extendedGevreyM τ₁ σ p
        ≤ (K * extendedGevreyM (τ₂ - τ₁) σ p) * extendedGevreyM τ₁ σ p :=
          mul_le_mul_of_nonneg_right (hbound p) (extendedGevreyM_pos τ₁ σ p).le
    _ = K * (extendedGevreyM (τ₂ - τ₁) σ p * extendedGevreyM τ₁ σ p) := by ring
    _ = K * extendedGevreyM τ₂ σ p := by rw [extendedGevreyM_mul, sub_add_cancel]

/-- Absorption of $C^{p^\sigma} M_p^{\tau/2, \sigma} \le K M_p^{\tau, \sigma}$. -/
theorem exists_const_mul_extendedGevreyM_half_le {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K > 0, ∀ p : ℕ,
      C ^ ((p : ℝ) ^ σ) * extendedGevreyM (τ / 2) σ p ≤ K * extendedGevreyM τ σ p :=
  exists_const_mul_extendedGevreyM_le (half_lt_self hτ) hσ hC

/-- Absorption of exponential powers $C^p \le K M_p^{\tau,\sigma}$ for $\sigma \ge 1$. -/
theorem exists_const_mul_pow_le_extendedGevreyM {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) (C : ℝ) :
    ∃ K > 0, ∀ p : ℕ, C ^ p ≤ K * extendedGevreyM τ σ p := by
  have hσ0 : 0 < σ := zero_lt_one.trans_le hσ
  obtain ⟨K, hK, hbound⟩ := exists_const_mul_rpow_le_extendedGevreyM hτ hσ0
    (show 0 ≤ max 1 |C| by positivity)
  refine ⟨K, hK, fun p ↦ ?_⟩
  have h1 : C ^ p ≤ (max 1 |C|) ^ p := by
    calc
      C ^ p ≤ |C ^ p| := le_abs_self _
      _ = |C| ^ p := abs_pow C p
      _ ≤ (max 1 |C|) ^ p := pow_le_pow_left₀ (abs_nonneg C) (le_max_right 1 |C|) p
  have h2 : (max 1 |C|) ^ p ≤ (max 1 |C|) ^ ((p : ℝ) ^ σ) := by
    rw [← Real.rpow_natCast (max 1 |C|) p]
    refine Real.rpow_le_rpow_of_exponent_le (le_max_left 1 |C|) ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [Real.zero_rpow hσ0.ne']
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp1 hσ
  exact (h1.trans h2).trans (hbound p)

end Papers.arxiv_2402_16426
