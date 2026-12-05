module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.CanonicalSolutions

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Birkhoff-Type Base Solution on `[c, d]` via Volterra–Fredholm Contraction

This module constructs the basic normalized Birkhoff-type solution `birkhoffBaseY` and its
spatial derivative `birkhoffBaseY'` on a compact interval $[c, d]$ for $\mathrm{Im}(\rho a) \ge 0$
and $|\rho| \ge \rho_{\min}$ as a fixed point of the Volterra–Fredholm integral contraction on
$C([c, d], \mathbb{C})$, proves uniform $O(1 / \|\rho\|)$ asymptotics, and verifies that it solves
the Carathéodory ODE $-y'' + q(x) y = \rho^2 a^2 y$, supporting V. A. Yurko, *"Global Solution
of the Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `birkhoffRhoMin`, `birkhoffUpperDomain`, `birkhoffUpperOpenDomain`: threshold radius and closed
  and open upper-half-plane spectral domains for $\mathrm{Im}(\rho a) \ge 0$.
* `birkhoffFactorUMap`, `birkhoffFactorU`, `birkhoffBaseY`, `birkhoffBaseY'`: Volterra–Fredholm
  fixed-point normalized factor $u(\rho, x)$, base Birkhoff solution
  $y(\rho, x) = e^{i \rho a (x - c)} u(\rho, x)$, and its spatial derivative $y'(\rho, x)$.
* `birkhoffBase_asymptotics`: uniform $O(1 / \|\rho\|)$ asymptotic bounds for `birkhoffBaseY` and
  `birkhoffBaseY'` on $[c, d]$.
* `birkhoffBase_isIntervalODESol`: proof that `(birkhoffBaseY, birkhoffBaseY')` satisfies
  `IsIntervalODESol q a (ρ ^ 2) c d`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 147–162: Birkhoff-type
  base solution construction on an interval $[c, d]$ in $\mathrm{Im}(\rho a) \ge 0$ with
  $[1] = 1 + O(1 / \rho)$ asymptotics.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Interval NNReal

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Volterra–Fredholm Contraction and Birkhoff Base Solution on `[c, d]` -/

/-- Threshold spectral radius `ρ* = 2 (∫_c^d ‖q(t)‖ dt) / ‖a‖ + 1 > 0` ensuring that the
Volterra–Fredholm integral operator for the Birkhoff fundamental solution is a `1/4`-contraction. -/
@[expose]
def birkhoffRhoMin (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) : ℝ :=
  2 * (∫ t in c..d, ‖q t‖) / ‖a‖ + 1

theorem birkhoffRhoMin_def (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) :
    birkhoffRhoMin q a c d = 2 * (∫ t in c..d, ‖q t‖) / ‖a‖ + 1 := rfl

/-- Lower bound `1 ≤ birkhoffRhoMin q a c d` for `c ≤ d`. -/
theorem birkhoffRhoMin_ge_one (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d) :
    1 ≤ birkhoffRhoMin q a c d := by
  rw [birkhoffRhoMin_def]
  have hint : 0 ≤ ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
  have hdiv : 0 ≤ 2 * (∫ t in c..d, ‖q t‖) / ‖a‖ := by positivity
  linarith

/-- Strict positivity `0 < birkhoffRhoMin q a c d` for `c ≤ d`. -/
theorem birkhoffRhoMin_pos (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d) :
    0 < birkhoffRhoMin q a c d :=
  lt_of_lt_of_le zero_lt_one (birkhoffRhoMin_ge_one q a hcd)

@[simp]
theorem birkhoffRhoMin_neg (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) :
    birkhoffRhoMin q (-a) c d = birkhoffRhoMin q a c d := by
  simp [birkhoffRhoMin_def]

@[simp]
theorem birkhoffRhoMin_rev (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) :
    birkhoffRhoMin (fun s ↦ q (c + d - s)) a c d = birkhoffRhoMin q a c d := by
  rw [birkhoffRhoMin_def, birkhoffRhoMin_def]
  congr 3
  simpa using intervalIntegral.integral_comp_sub_left (fun t ↦ ‖q t‖) (c + d) (a := c) (b := d)

/-- Closed upper-half-plane domain `{ρ ∈ ℂ | 0 ≤ Im(ρ a) ∧ birkhoffRhoMin q a c d ≤ ‖ρ‖}`. -/
@[expose]
def birkhoffUpperDomain (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 ≤ (ρ * a).im ∧ birkhoffRhoMin q a c d ≤ ‖ρ‖}

/-- Open upper-half-plane domain `{ρ ∈ ℂ | 0 < Im(ρ a) ∧ birkhoffRhoMin q a c d < ‖ρ‖}`. -/
@[expose]
def birkhoffUpperOpenDomain (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < (ρ * a).im ∧ birkhoffRhoMin q a c d < ‖ρ‖}

/-- Openness of `birkhoffUpperOpenDomain q a c d`. -/
theorem isOpen_birkhoffUpperOpenDomain (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) :
    IsOpen (birkhoffUpperOpenDomain q a c d) :=
  (isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_id.mul continuous_const))).inter
    (isOpen_lt continuous_const continuous_norm)

/-- Inclusion of `birkhoffUpperOpenDomain` into `birkhoffUpperDomain`. -/
theorem birkhoffUpperOpenDomain_subset (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) :
    birkhoffUpperOpenDomain q a c d ⊆ birkhoffUpperDomain q a c d :=
  fun _ h ↦ ⟨h.1.le, h.2.le⟩

/-- Parameter non-vanishing and `1/4`-contraction bound on `birkhoffUpperDomain q a c d`. -/
theorem birkhoff_param_bounds {q : ℝ → ℂ} {a ρ : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (ha : a ≠ 0) (hρ : ρ ∈ birkhoffUpperDomain q a c d) :
    ρ ≠ 0 ∧ 2 * Complex.I * ρ * a ≠ 0 ∧
      (∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖ ≤ 1 / 4 := by
  have hρ_ge : birkhoffRhoMin q a c d ≤ ‖ρ‖ := hρ.2
  have hρ_ge_one : 1 ≤ ‖ρ‖ := (birkhoffRhoMin_ge_one q a hcd).trans hρ_ge
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hfac_ne : 2 * Complex.I * ρ * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hρ_ne) ha
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hint_nonneg : 0 ≤ ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
  have hnorm_fac : ‖2 * Complex.I * ρ * a‖ = 2 * ‖ρ‖ * ‖a‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hmul_ge : 4 * (∫ t in c..d, ‖q t‖) ≤ ‖2 * Complex.I * ρ * a‖ := by
    rw [hnorm_fac]
    have h1 : 2 * (∫ t in c..d, ‖q t‖) + ‖a‖ ≤ ‖ρ‖ * ‖a‖ := by
      have := mul_le_mul_of_nonneg_right hρ_ge ha_pos.le
      rw [birkhoffRhoMin_def, add_mul, div_mul_cancel₀ _ ha_pos.ne', one_mul] at this
      exact this
    linarith
  refine ⟨hρ_ne, hfac_ne, ?_⟩
  rw [div_le_div_iff₀ (norm_pos_iff.mpr hfac_ne) zero_lt_four]
  linarith

private lemma re_two_I_mul_mul_ofReal (a ρ : ℂ) (u : ℝ) :
    (2 * Complex.I * ρ * a * (u : ℂ)).re = -2 * (ρ * a).im * u := by
  have h1 : 2 * Complex.I * ρ * a * (u : ℂ) = 2 * (Complex.I * (ρ * a)) * (u : ℂ) := by ring
  rw [h1]
  simp [Complex.mul_re]
  ring

private lemma norm_cexp_two_I_mul_le_one {a ρ : ℂ} {t x : ℝ}
    (him : 0 ≤ (ρ * a).im) (htx : x ≤ t) :
    ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, re_two_I_mul_mul_ofReal]
  have hsub : 0 ≤ t - x := sub_nonneg.mpr htx
  nlinarith

/-- Lipschitz bound `‖exp z₁ - exp z₂‖ ≤ ‖z₁ - z₂‖` on the closed left half-plane `Re z ≤ 0`. -/
theorem norm_cexp_sub_cexp_le_of_re_nonpos {z₁ z₂ : ℂ}
    (hz₁ : z₁.re ≤ 0) (hz₂ : z₂.re ≤ 0) :
    ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ ‖z₁ - z₂‖ := by
  let γ : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) * z₂ + (s : ℂ) * z₁
  let f : ℝ → ℂ := fun s ↦ Complex.exp (γ s)
  have hf_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt f ((z₁ - z₂) * f s) (Icc (0 : ℝ) 1) s := by
    intro s _
    have hγ : HasDerivAt γ (z₁ - z₂) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) s :=
        ((hasDerivAt_id s).const_sub (1 : ℝ)).ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
      exact ((h1.mul_const z₂).add (h2.mul_const z₁)).congr_deriv (by push_cast; ring)
    exact ((Complex.hasDerivAt_exp (γ s)).comp s hγ).hasDerivWithinAt.congr_deriv
      (by dsimp only [f]; ring)
  have hf_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖(z₁ - z₂) * f s‖ ≤ ‖z₁ - z₂‖ := by
    intro s hs
    rw [norm_mul, Complex.norm_exp]
    have hre : (γ s).re = (1 - s) * z₂.re + s * z₁.re := by simp [γ, Complex.mul_re]
    have hle0 : (γ s).re ≤ 0 := by rw [hre]; nlinarith [hs.1, hs.2]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hle0)
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf_deriv hf_bound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hf1 : f 1 = Complex.exp z₁ := by simp [f, γ]
  have hf0 : f 0 = Complex.exp z₂ := by simp [f, γ]
  rw [hf1, hf0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
  exact hmv

private noncomputable def birkhoffOpFun (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (ρ : ℂ) (u : C(Icc c d, ℂ)) (x : ℝ) : ℂ :=
  let uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
  1 + (2 * Complex.I * ρ * a)⁻¹ *
    ((∫ t in c..x, q t * uExt t) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * uExt t)

private lemma birkhoffOpFun_eq_split {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ρ : ℂ) (u : C(Icc c d, ℂ))
    {x : ℝ} (hx : x ∈ Icc c d) :
    let uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
    birkhoffOpFun q a hcd ρ u x =
      1 + (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * uExt t) +
          Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)) *
            ((∫ t in c..d, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t) -
              ∫ t in c..x, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t)) := by
  dsimp only [birkhoffOpFun]
  set uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
  have hu_cont : Continuous uExt := u.continuous.comp continuous_projIcc
  have hexp_cont : Continuous (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hf_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t) volume c d :=
    (hq.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn hu_cont.continuousOn
  have h_adj := intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx.2))
    (hf_int.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl))
  have hpull :
      (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * uExt t) =
      Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)) *
        ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) =
        Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)) *
          Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hpull]
  have h_adj' :
      (∫ t in c..x, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t) +
        (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t) =
      ∫ t in c..d, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t := h_adj
  dsimp only [uExt] at h_adj' ⊢
  rw [← h_adj']
  ring

private lemma birkhoffOpFun_continuousOn {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ρ : ℂ) (u : C(Icc c d, ℂ)) :
    ContinuousOn (birkhoffOpFun q a hcd ρ u) (Icc c d) := by
  have heq : EqOn (birkhoffOpFun q a hcd ρ u) (fun x : ℝ ↦
      1 + (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * u (Set.projIcc c d hcd t)) +
          Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)) *
            ((∫ t in c..d, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t *
                u (Set.projIcc c d hcd t)) -
              ∫ t in c..x, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t *
                u (Set.projIcc c d hcd t)))) (Icc c d) :=
    fun _ hx ↦ birkhoffOpFun_eq_split hcd hq ρ u hx
  refine ContinuousOn.congr ?_ heq
  set uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
  have hu_cont : Continuous uExt := u.continuous.comp continuous_projIcc
  have hexp_cont : Continuous (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have h1_int : IntervalIntegrable (fun t ↦ q t * uExt t) volume c d :=
    hq.mul_continuousOn hu_cont.continuousOn
  have h2_int : IntervalIntegrable
      (fun t ↦ Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t) volume c d :=
    (hq.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn hu_cont.continuousOn
  have hp1 : ContinuousOn (fun x ↦ ∫ t in c..x, q t * uExt t) (Icc c d) := by
    have := intervalIntegral.continuousOn_primitive_interval' h1_int left_mem_uIcc
    rwa [uIcc_of_le hcd] at this
  have hp2 : ContinuousOn
      (fun x ↦ ∫ t in c..x, Complex.exp (2 * Complex.I * ρ * a * (t : ℂ)) * q t * uExt t)
      (Icc c d) := by
    have := intervalIntegral.continuousOn_primitive_interval' h2_int left_mem_uIcc
    rwa [uIcc_of_le hcd] at this
  have hexp_neg : ContinuousOn (fun x : ℝ ↦ Complex.exp (-2 * Complex.I * ρ * a * (x : ℂ)))
      (Icc c d) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  exact continuousOn_const.add
    (continuousOn_const.mul (hp1.add (hexp_neg.mul (continuousOn_const.sub hp2))))

private noncomputable def birkhoffOp (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ρ : ℂ) (u : C(Icc c d, ℂ)) : C(Icc c d, ℂ) where
  toFun x := birkhoffOpFun q a hcd ρ u x.1
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp (birkhoffOpFun_continuousOn hcd hq ρ u)

private lemma birkhoffOp_dist_le {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) (u v : C(Icc c d, ℂ)) :
    dist (birkhoffOp q a hcd hq ρ u) (birkhoffOp q a hcd hq ρ v) ≤ (1 / 4 : ℝ) * dist u v := by
  have : Nonempty (Icc c d) := ⟨⟨c, left_mem_Icc.mpr hcd⟩⟩
  rw [ContinuousMap.dist_le (by positivity)]
  intro ⟨x, hx⟩
  rw [dist_eq_norm]
  obtain ⟨_, _, hq_bound⟩ := birkhoff_param_bounds hcd ha hρ
  set uExt : ℝ → ℂ := fun t ↦ u (Set.projIcc c d hcd t)
  set vExt : ℝ → ℂ := fun t ↦ v (Set.projIcc c d hcd t)
  have hu_cont : Continuous uExt := u.continuous.comp continuous_projIcc
  have hv_cont : Continuous vExt := v.continuous.comp continuous_projIcc
  have hsub_cx : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have hsub_xd : Icc x d ⊆ Icc c d := Icc_subset_Icc hx.1 le_rfl
  have hq_cx : IntervalIntegrable q volume c x :=
    hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub_cx)
  have hq_xd : IntervalIntegrable q volume x d :=
    hq.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact hsub_xd)
  have hexp_cont : Continuous
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hdiff : birkhoffOp q a hcd hq ρ u ⟨x, hx⟩ - birkhoffOp q a hcd hq ρ v ⟨x, hx⟩ =
      (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * (uExt t - vExt t)) +
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            (uExt t - vExt t)) := by
    simp only [birkhoffOp, ContinuousMap.coe_mk, birkhoffOpFun]
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    congr 1
    have hsub1 : (∫ t in c..x, q t * (uExt t - vExt t)) =
        (∫ t in c..x, q t * uExt t) - ∫ t in c..x, q t * vExt t := by
      rw [← intervalIntegral.integral_sub (hq_cx.mul_continuousOn hu_cont.continuousOn)
        (hq_cx.mul_continuousOn hv_cont.continuousOn)]
      refine intervalIntegral.integral_congr fun t _ ↦ by dsimp only [uExt, vExt]; ring
    have hsub2 :
        (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          (uExt t - vExt t)) =
        (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * uExt t) -
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t * vExt t := by
      rw [← intervalIntegral.integral_sub
        ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn hu_cont.continuousOn)
        ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn hv_cont.continuousOn)]
      refine intervalIntegral.integral_congr fun t _ ↦ by dsimp only [uExt, vExt]; ring
    rw [hsub1, hsub2]
    ring
  have h1 : ‖∫ t in c..x, q t * (uExt t - vExt t)‖ ≤ (∫ t in c..x, ‖q t‖) * dist u v := by
    calc
      ‖∫ t in c..x, q t * (uExt t - vExt t)‖
        ≤ ∫ t in c..x, ‖q t * (uExt t - vExt t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ t in c..x, ‖q t‖ * dist u v :=
          intervalIntegral.integral_mono_on hx.1
            (hq_cx.mul_continuousOn (hu_cont.sub hv_cont).continuousOn).norm
            (hq_cx.norm.mul_const _) fun t _ ↦ by
              rw [norm_mul, ← dist_eq_norm]
              exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (norm_nonneg _)
      _ = (∫ t in c..x, ‖q t‖) * dist u v := intervalIntegral.integral_mul_const _ _
  have h2 : ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
      (uExt t - vExt t)‖ ≤ (∫ t in x..d, ‖q t‖) * dist u v := by
    calc
      ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          (uExt t - vExt t)‖
        ≤ ∫ t in x..d, ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            (uExt t - vExt t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.2
      _ ≤ ∫ t in x..d, ‖q t‖ * dist u v :=
          intervalIntegral.integral_mono_on hx.2
            ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn
              (hu_cont.sub hv_cont).continuousOn).norm
            (hq_xd.norm.mul_const _) fun t ht ↦ by
              rw [norm_mul, norm_mul, ← dist_eq_norm]
              have hexp1 := norm_cexp_two_I_mul_le_one hρ.1 ht.1
              have hd := ContinuousMap.dist_apply_le_dist (f := u) (g := v) (Set.projIcc c d hcd t)
              calc
                ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ *
                    dist (uExt t) (vExt t)
                  ≤ 1 * ‖q t‖ * dist u v := by gcongr
                _ = ‖q t‖ * dist u v := by rw [one_mul]
      _ = (∫ t in x..d, ‖q t‖) * dist u v := intervalIntegral.integral_mul_const _ _
  have h_adj : (∫ t in c..x, ‖q t‖) + (∫ t in x..d, ‖q t‖) = ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd.norm
  have hadj_mul : (∫ t in c..x, ‖q t‖) * dist u v + (∫ t in x..d, ‖q t‖) * dist u v =
      (∫ t in c..d, ‖q t‖) * dist u v := by rw [← add_mul, h_adj]
  have hsum_le : ‖(∫ t in c..x, q t * (uExt t - vExt t)) +
      ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
        (uExt t - vExt t)‖ ≤ (∫ t in c..d, ‖q t‖) * dist u v := by
    have htri := norm_add_le (∫ t in c..x, q t * (uExt t - vExt t))
      (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
        (uExt t - vExt t))
    linarith
  rw [hdiff, norm_mul, norm_inv]
  calc
    ‖2 * Complex.I * ρ * a‖⁻¹ *
        ‖(∫ t in c..x, q t * (uExt t - vExt t)) +
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            (uExt t - vExt t)‖
      ≤ ‖2 * Complex.I * ρ * a‖⁻¹ * ((∫ t in c..d, ‖q t‖) * dist u v) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (norm_nonneg _))
    _ = ((∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖) * dist u v := by
          rw [div_eq_inv_mul]; ring
    _ ≤ (1 / 4 : ℝ) * dist u v := mul_le_mul_of_nonneg_right hq_bound dist_nonneg

private lemma birkhoffOp_contracting {q : ℝ → ℂ} {a : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) {ρ : ℂ}
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) :
    ContractingWith (1 / 4 : ℝ≥0) (birkhoffOp q a hcd hq ρ) :=
  ⟨by norm_num, LipschitzWith.of_dist_le_mul (birkhoffOp_dist_le hcd hq ha hρ)⟩

/-- Continuous map `u(ρ, ·) ∈ C([c, d], ℂ)` solving the Volterra–Fredholm fixed-point equation on
`birkhoffUpperDomain q a c d`. -/
noncomputable def birkhoffFactorUMap (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (ρ : ℂ) : C(Icc c d, ℂ) :=
  @dite _ (a ≠ 0 ∧ ρ ∈ birkhoffUpperDomain q a c d) (Classical.propDecidable _)
    (fun h ↦ (birkhoffOp_contracting hcd hq h.1 h.2).fixedPoint (birkhoffOp q a hcd hq ρ))
    (fun _ ↦ 1)

/-- Normalized Birkhoff factor `u(ρ, x)` on `[c, d]`, defined as the unique fixed point of the
Volterra–Fredholm integral contraction for `0 ≤ Im(ρ a)` and `birkhoffRhoMin q a c d ≤ ‖ρ‖`. -/
@[expose]
def birkhoffFactorU (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  @dite _ (c ≤ d ∧ IntervalIntegrable q volume c d ∧ a ≠ 0 ∧
      ρ ∈ birkhoffUpperDomain q a c d) (Classical.propDecidable _)
    (fun h ↦ birkhoffFactorUMap q a h.1 h.2.1 ρ (Set.projIcc c d h.1 x))
    (fun _ ↦ 1)

/-- Basic Birkhoff solution `y(ρ, x) = exp(i ρ a (x - c)) u(ρ, x)` on `[c, d]` for
`0 ≤ Im(ρ a)` and `birkhoffRhoMin q a c d ≤ ‖ρ‖`. -/
@[expose]
def birkhoffBaseY (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) * birkhoffFactorU q a c d ρ x

/-- Spatial derivative `y'(ρ, x)` of the basic Birkhoff solution on `[c, d]`. -/
@[expose]
def birkhoffBaseY' (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  Complex.I * ρ * a * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
    (1 + (2 * Complex.I * ρ * a)⁻¹ *
      ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
        ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t))

theorem birkhoffBaseY_def (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) :
    birkhoffBaseY q a c d ρ x =
      Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) * birkhoffFactorU q a c d ρ x := rfl

theorem birkhoffBaseY'_def (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) (x : ℝ) :
    birkhoffBaseY' q a c d ρ x =
      Complex.I * ρ * a * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
        (1 + (2 * Complex.I * ρ * a)⁻¹ *
          ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
            ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
              birkhoffFactorU q a c d ρ t)) := rfl

/-- Spatial continuity of `birkhoffFactorU q a c d ρ` on `ℝ`. -/
theorem birkhoffFactorU_continuous (q : ℝ → ℂ) (a : ℂ) (c d : ℝ) (ρ : ℂ) :
    Continuous (birkhoffFactorU q a c d ρ) := by
  unfold birkhoffFactorU
  split_ifs with h
  · exact (birkhoffFactorUMap q a h.1 h.2.1 ρ).continuous.comp continuous_projIcc
  · exact continuous_const

/-- Integral fixed-point equation satisfied by `birkhoffFactorU q a c d ρ` on `[c, d]`. -/
theorem birkhoffFactorU_eq {q : ℝ → ℂ} {a ρ : ℂ} {c d x : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) (hx : x ∈ Icc c d) :
    birkhoffFactorU q a c d ρ x =
      1 + (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) +
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            birkhoffFactorU q a c d ρ t) := by
  have hall : c ≤ d ∧ IntervalIntegrable q volume c d ∧ a ≠ 0 ∧
      ρ ∈ birkhoffUpperDomain q a c d := ⟨hcd, hq, ha, hρ⟩
  have hmap : birkhoffFactorUMap q a hcd hq ρ =
      (birkhoffOp_contracting hcd hq ha hρ).fixedPoint (birkhoffOp q a hcd hq ρ) :=
    dite_eq_left ⟨ha, hρ⟩
  have hfix : birkhoffOp q a hcd hq ρ (birkhoffFactorUMap q a hcd hq ρ) =
      birkhoffFactorUMap q a hcd hq ρ := by
    rw [hmap]
    exact (birkhoffOp_contracting hcd hq ha hρ).fixedPoint_isFixedPt
  have hx_eval : birkhoffFactorU q a c d ρ x = birkhoffFactorUMap q a hcd hq ρ ⟨x, hx⟩ := by
    rw [birkhoffFactorU, dite_eq_left hall, Set.projIcc_of_mem hcd hx]
  have hcongr : ∀ t : ℝ, birkhoffFactorUMap q a hcd hq ρ (Set.projIcc c d hcd t) =
      birkhoffFactorU q a c d ρ t := fun t ↦ by
    rw [birkhoffFactorU, dite_eq_left hall]
  rw [hx_eval, ← hfix]
  simp only [birkhoffOp, ContinuousMap.coe_mk, birkhoffOpFun]
  simp_rw [hcongr]

/-- Uniform `O(1 / ‖ρ‖)` deviation bound `‖u(ρ, x) - 1‖ ≤ (2 ∫_c^d ‖q‖ / ‖a‖) / ‖ρ‖` and
uniform upper bound `‖u(ρ, x)‖ ≤ 4 / 3` on `birkhoffUpperDomain q a c d`. -/
theorem norm_birkhoffFactorU_sub_one_le {q : ℝ → ℂ} {a ρ : ℂ} {c d x : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) (hx : x ∈ Icc c d) :
    ‖birkhoffFactorU q a c d ρ x - 1‖ ≤ (2 * (∫ t in c..d, ‖q t‖) / ‖a‖) / ‖ρ‖ ∧
      ‖birkhoffFactorU q a c d ρ x‖ ≤ 4 / 3 := by
  have : Nonempty (Icc c d) := ⟨⟨c, left_mem_Icc.mpr hcd⟩⟩
  have hall : c ≤ d ∧ IntervalIntegrable q volume c d ∧ a ≠ 0 ∧
      ρ ∈ birkhoffUpperDomain q a c d := ⟨hcd, hq, ha, hρ⟩
  have hmap : birkhoffFactorUMap q a hcd hq ρ =
      (birkhoffOp_contracting hcd hq ha hρ).fixedPoint (birkhoffOp q a hcd hq ρ) :=
    dite_eq_left ⟨ha, hρ⟩
  have hint_nonneg : 0 ≤ ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_nonneg hcd fun t _ ↦ norm_nonneg (q t)
  have hdist_one : dist (1 : C(Icc c d, ℂ)) (birkhoffOp q a hcd hq ρ 1) ≤
      (∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖ := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro ⟨y, hy⟩
    rw [dist_eq_norm, norm_sub_rev]
    simp only [birkhoffOp, ContinuousMap.coe_mk, birkhoffOpFun, ContinuousMap.one_apply,
      mul_one, add_sub_cancel_left, norm_mul, norm_inv]
    have hsub_cy : Icc c y ⊆ Icc c d := Icc_subset_Icc le_rfl hy.2
    have hsub_yd : Icc y d ⊆ Icc c d := Icc_subset_Icc hy.1 le_rfl
    have hq_cy : IntervalIntegrable q volume c y :=
      hq.mono_set (by rw [uIcc_of_le hy.1, uIcc_of_le hcd]; exact hsub_cy)
    have hq_yd : IntervalIntegrable q volume y d :=
      hq.mono_set (by rw [uIcc_of_le hy.2, uIcc_of_le hcd]; exact hsub_yd)
    have hexp_cont : Continuous
        (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
    have h1 : ‖∫ t in c..y, q t‖ ≤ ∫ t in c..y, ‖q t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy.1
    have h2 : ‖∫ t in y..d, Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ)) * q t‖ ≤
        ∫ t in y..d, ‖q t‖ := by
      calc
        ‖∫ t in y..d, Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ)) * q t‖
          ≤ ∫ t in y..d, ‖Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ)) * q t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy.2
        _ ≤ ∫ t in y..d, ‖q t‖ :=
            intervalIntegral.integral_mono_on hy.2
              (hq_yd.continuousOn_mul hexp_cont.continuousOn).norm hq_yd.norm fun t ht ↦ by
                rw [norm_mul]
                exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_two_I_mul_le_one hρ.1 ht.1)
    have h_adj : (∫ t in c..y, ‖q t‖) + (∫ t in y..d, ‖q t‖) = ∫ t in c..d, ‖q t‖ :=
      intervalIntegral.integral_add_adjacent_intervals hq_cy.norm hq_yd.norm
    rw [div_eq_inv_mul]
    gcongr
    linarith [norm_add_le (∫ t in c..y, q t)
      (∫ t in y..d, Complex.exp (2 * Complex.I * ρ * a * ((t - y : ℝ) : ℂ)) * q t)]
  have hfp := (birkhoffOp_contracting hcd hq ha hρ).dist_fixedPoint_le (1 : C(Icc c d, ℂ))
  rw [← hmap] at hfp
  have hx_eval : birkhoffFactorU q a c d ρ x = birkhoffFactorUMap q a hcd hq ρ ⟨x, hx⟩ := by
    rw [birkhoffFactorU, dite_eq_left hall, Set.projIcc_of_mem hcd hx]
  have hpt : ‖birkhoffFactorU q a c d ρ x - 1‖ ≤
      (4 / 3 : ℝ) * ((∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖) := by
    have hpt0 : dist (1 : C(Icc c d, ℂ)) (birkhoffFactorUMap q a hcd hq ρ) ≤
        dist (1 : C(Icc c d, ℂ)) (birkhoffOp q a hcd hq ρ 1) / (1 - ((1 / 4 : ℝ≥0) : ℝ)) := hfp
    have hpt1 : dist ((1 : C(Icc c d, ℂ)) ⟨x, hx⟩) (birkhoffFactorUMap q a hcd hq ρ ⟨x, hx⟩) ≤
        dist (1 : C(Icc c d, ℂ)) (birkhoffFactorUMap q a hcd hq ρ) :=
      ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : Icc c d)
    rw [hx_eval, ← ContinuousMap.one_apply (⟨x, hx⟩ : Icc c d), norm_sub_rev, ← dist_eq_norm]
    refine hpt1.trans (hpt0.trans ?_)
    have hk : (1 - ((1 / 4 : ℝ≥0) : ℝ)) = 3 / 4 := by norm_num
    rw [hk]
    calc
      dist 1 (birkhoffOp q a hcd hq ρ 1) / (3 / 4)
        = (4 / 3 : ℝ) * dist 1 (birkhoffOp q a hcd hq ρ 1) := by ring
      _ ≤ (4 / 3 : ℝ) * ((∫ t in c..d, ‖q t‖) / ‖2 * Complex.I * ρ * a‖) :=
          mul_le_mul_of_nonneg_left hdist_one (by positivity)
  obtain ⟨hρ_ne, _, hq_quarter⟩ := birkhoff_param_bounds hcd ha hρ
  have hnorm_fac : ‖2 * Complex.I * ρ * a‖ = 2 * ‖ρ‖ * ‖a‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hbound1 : ‖birkhoffFactorU q a c d ρ x - 1‖ ≤ (2 * (∫ t in c..d, ‖q t‖) / ‖a‖) / ‖ρ‖ := by
    refine hpt.trans ?_
    rw [hnorm_fac]
    have h1 : (4 / 3 : ℝ) * ((∫ t in c..d, ‖q t‖) / (2 * ‖ρ‖ * ‖a‖)) =
        (2 / 3 : ℝ) * ((∫ t in c..d, ‖q t‖) / (‖ρ‖ * ‖a‖)) := by ring
    have h2 : (2 * (∫ t in c..d, ‖q t‖) / ‖a‖) / ‖ρ‖ =
        2 * ((∫ t in c..d, ‖q t‖) / (‖ρ‖ * ‖a‖)) := by ring
    rw [h1, h2]
    have hdiv_nonneg : 0 ≤ (∫ t in c..d, ‖q t‖) / (‖ρ‖ * ‖a‖) := by positivity
    linarith
  have hbound2 : ‖birkhoffFactorU q a c d ρ x‖ ≤ 4 / 3 := by
    have h1 : ‖birkhoffFactorU q a c d ρ x - 1‖ ≤ 1 / 3 :=
      hpt.trans (by linarith)
    calc
      ‖birkhoffFactorU q a c d ρ x‖ = ‖(birkhoffFactorU q a c d ρ x - 1) + 1‖ := by ring_nf
      _ ≤ ‖birkhoffFactorU q a c d ρ x - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 3 + 1 := by linarith [norm_one (α := ℂ)]
      _ = 4 / 3 := by norm_num
  exact ⟨hbound1, hbound2⟩

/-- Uniform `O(1 / ‖ρ‖)` asymptotics of `birkhoffBaseY` and `birkhoffBaseY'` on `[c, d]`. -/
theorem birkhoffBase_asymptotics {q : ℝ → ℂ} {a : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) :
    ∃ C ≥ 0, ∀ ρ ∈ birkhoffUpperDomain q a c d, ∀ x ∈ Icc c d,
      ‖birkhoffBaseY q a c d ρ x *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ C / ‖ρ‖ ∧
      ‖birkhoffBaseY' q a c d ρ x / (Complex.I * ρ * a) *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ C / ‖ρ‖ := by
  have hint_nonneg : 0 ≤ ∫ t in c..d, ‖q t‖ :=
    intervalIntegral.integral_nonneg hcd fun t _ ↦ norm_nonneg (q t)
  refine ⟨2 * (∫ t in c..d, ‖q t‖) / ‖a‖, by positivity, fun ρ hρ x hx ↦ ?_⟩
  obtain ⟨hρ_ne, hfac_ne, _⟩ := birkhoff_param_bounds hcd ha hρ
  have hira_ne : Complex.I * ρ * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hρ_ne) ha
  have hexp_cancel :
      Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : Complex.I * ρ * a * ((x - c : ℝ) : ℂ) + -Complex.I * ρ * a * ((x - c : ℝ) : ℂ) = 0 := by
      ring
    rw [this, Complex.exp_zero]
  obtain ⟨hu_sub, hu_norm⟩ := norm_birkhoffFactorU_sub_one_le hcd hq ha hρ hx
  refine ⟨?_, ?_⟩
  · have heq : birkhoffBaseY q a c d ρ x *
        Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1 =
        birkhoffFactorU q a c d ρ x - 1 := by
      rw [birkhoffBaseY_def]
      calc
        Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) * birkhoffFactorU q a c d ρ x *
            Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1
          = (Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) *
              birkhoffFactorU q a c d ρ x - 1 := by ring
        _ = birkhoffFactorU q a c d ρ x - 1 := by rw [hexp_cancel, one_mul]
    rw [heq]
    exact hu_sub
  · have heq : birkhoffBaseY' q a c d ρ x / (Complex.I * ρ * a) *
        Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1 =
        (2 * Complex.I * ρ * a)⁻¹ *
          ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
            ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
              birkhoffFactorU q a c d ρ t) := by
      rw [birkhoffBaseY'_def]
      set E := Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ))
      set F := 1 + (2 * Complex.I * ρ * a)⁻¹ *
        ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
          ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            birkhoffFactorU q a c d ρ t)
      have hdiv : (Complex.I * ρ * a * E * F) / (Complex.I * ρ * a) = E * F := by
        rw [mul_assoc (Complex.I * ρ * a) E F, mul_div_cancel_left₀ _ hira_ne]
      rw [hdiv]
      calc
        E * F * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1
          = (E * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) * F - 1 := by ring
        _ = _ := by dsimp only [E, F]; rw [hexp_cancel, one_mul, add_sub_cancel_left]
    rw [heq, norm_mul, norm_inv]
    have hu_cont := birkhoffFactorU_continuous q a c d ρ
    have hsub_cx : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have hsub_xd : Icc x d ⊆ Icc c d := Icc_subset_Icc hx.1 le_rfl
    have hq_cx : IntervalIntegrable q volume c x :=
      hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub_cx)
    have hq_xd : IntervalIntegrable q volume x d :=
      hq.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact hsub_xd)
    have hexp_cont : Continuous
        (fun t : ℝ ↦ Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
    have h1 : ‖∫ t in c..x, q t * birkhoffFactorU q a c d ρ t‖ ≤
        (∫ t in c..x, ‖q t‖) * (4 / 3) := by
      calc
        ‖∫ t in c..x, q t * birkhoffFactorU q a c d ρ t‖
          ≤ ∫ t in c..x, ‖q t * birkhoffFactorU q a c d ρ t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ t in c..x, ‖q t‖ * (4 / 3) :=
            intervalIntegral.integral_mono_on hx.1
              (hq_cx.mul_continuousOn hu_cont.continuousOn).norm (hq_cx.norm.mul_const _)
              fun t ht ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (norm_birkhoffFactorU_sub_one_le hcd hq ha hρ (hsub_cx ht)).2 (norm_nonneg _)
        _ = (∫ t in c..x, ‖q t‖) * (4 / 3) := intervalIntegral.integral_mul_const _ _
    have h2 : ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
        birkhoffFactorU q a c d ρ t‖ ≤ (∫ t in x..d, ‖q t‖) * (4 / 3) := by
      calc
        ‖∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
            birkhoffFactorU q a c d ρ t‖
          ≤ ∫ t in x..d, ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
              birkhoffFactorU q a c d ρ t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.2
        _ ≤ ∫ t in x..d, ‖q t‖ * (4 / 3) :=
            intervalIntegral.integral_mono_on hx.2
              ((hq_xd.continuousOn_mul hexp_cont.continuousOn).mul_continuousOn
                hu_cont.continuousOn).norm (hq_xd.norm.mul_const _) fun t ht ↦ by
              rw [norm_mul, norm_mul]
              have hexp1 := norm_cexp_two_I_mul_le_one hρ.1 ht.1
              have hu43 := (norm_birkhoffFactorU_sub_one_le hcd hq ha hρ (hsub_xd ht)).2
              calc
                ‖Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ))‖ * ‖q t‖ *
                    ‖birkhoffFactorU q a c d ρ t‖
                  ≤ 1 * ‖q t‖ * (4 / 3) := by gcongr
                _ = ‖q t‖ * (4 / 3) := by rw [one_mul]
        _ = (∫ t in x..d, ‖q t‖) * (4 / 3) := intervalIntegral.integral_mul_const _ _
    have h_adj : (∫ t in c..x, ‖q t‖) + (∫ t in x..d, ‖q t‖) = ∫ t in c..d, ‖q t‖ :=
      intervalIntegral.integral_add_adjacent_intervals hq_cx.norm hq_xd.norm
    have hadj_mul : (∫ t in c..x, ‖q t‖) * (4 / 3) + (∫ t in x..d, ‖q t‖) * (4 / 3) =
        (∫ t in c..d, ‖q t‖) * (4 / 3) := by rw [← add_mul, h_adj]
    have hsub_le : ‖(∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
        ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t‖ ≤ (∫ t in c..d, ‖q t‖) * (4 / 3) := by
      have htri := norm_sub_le (∫ t in c..x, q t * birkhoffFactorU q a c d ρ t)
        (∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t)
      linarith
    have hnorm_fac : ‖2 * Complex.I * ρ * a‖ = 2 * ‖ρ‖ * ‖a‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    calc
      ‖2 * Complex.I * ρ * a‖⁻¹ *
          ‖(∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
            ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
              birkhoffFactorU q a c d ρ t‖
        ≤ (2 * ‖ρ‖ * ‖a‖)⁻¹ * ((∫ t in c..d, ‖q t‖) * (4 / 3)) := by
            rw [hnorm_fac]
            exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = (2 / 3 : ℝ) * ((∫ t in c..d, ‖q t‖) / (‖ρ‖ * ‖a‖)) := by ring
      _ ≤ 2 * ((∫ t in c..d, ‖q t‖) / (‖ρ‖ * ‖a‖)) := by
            have : 0 ≤ (∫ t in c..d, ‖q t‖) / (‖ρ‖ * ‖a‖) := by positivity
            linarith
      _ = (2 * (∫ t in c..d, ‖q t‖) / ‖a‖) / ‖ρ‖ := by ring

private lemma intervalIntegral_mul_primitive_eq {c x : ℝ} (hcx : c ≤ x)
    {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume c x) (hg : ContinuousOn g (Icc c x)) :
    (∫ t in c..x, g t * (∫ s in c..t, f s)) = ∫ s in c..x, f s * (∫ t in s..x, g t) := by
  have hg_u : ContinuousOn g (uIcc c x) := by rwa [uIcc_of_le hcx]
  have hf_Ioc : IntegrableOn f (Ioc c x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).mp hf
  have hg_Ioc : IntegrableOn g (Ioc c x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).mp hg_u.intervalIntegrable
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let h : ℝ → ℝ → ℂ := fun t s ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.1 * f p.2) (t, s)
  have hh_int : Integrable (Function.uncurry h)
      ((volume.restrict (Ioc c x)).prod (volume.restrict (Ioc c x))) :=
    (hg_Ioc.mul_prod hf_Ioc).indicator hS_meas
  have h_lhs : (∫ t in c..x, g t * (∫ s in c..t, f s)) =
      ∫ t in Ioc c x, ∫ s in Ioc c x, h t s := by
    rw [intervalIntegral.integral_of_le hcx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le, ← integral_const_mul]
    have hind : (∫ s in Ioc c t, g t * f s) =
        ∫ s in Ioc c x, (Ioc c t).indicator (fun s ↦ g t * f s) s := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
    rw [hind]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    by_cases hst : s ≤ t
    · have hmem : s ∈ Ioc c t := ⟨hs.1, hst⟩
      simp [h, S, hst, hmem]
    · have hmem : s ∉ Ioc c t := fun h' ↦ hst h'.2
      simp [h, S, hst, hmem]
  have h_rhs : (∫ s in Ioc c x, ∫ t in Ioc c x, h t s) =
      ∫ s in c..x, f s * (∫ t in s..x, g t) := by
    rw [intervalIntegral.integral_of_le hcx]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hind : (∫ t in Ioc c x, h t s) =
        ∫ t in Ioc c x, (Icc s x).indicator (fun t ↦ f s * g t) t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      by_cases hst : s ≤ t
      · have hmem : t ∈ Icc s x := ⟨hst, ht.2⟩
        simp [h, S, hst, hmem, mul_comm]
      · have hmem : t ∉ Icc s x := fun h' ↦ hst h'.1
        simp [h, S, hst, hmem]
    rw [hind, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc s x ⊆ Ioc c x from fun _ ht ↦ ⟨hs.1.trans_le ht.1, ht.2⟩),
      integral_Icc_eq_integral_Ioc, integral_const_mul, intervalIntegral.integral_of_le hs.2]
  rw [h_lhs, MeasureTheory.integral_integral_swap hh_int, h_rhs]

private lemma intervalIntegral_cexp_mul {μ : ℂ} (hμ : μ ≠ 0) (s x : ℝ) :
    (∫ t in s..x, Complex.exp (μ * (t : ℂ))) =
      (Complex.exp (μ * (x : ℂ)) - Complex.exp (μ * (s : ℂ))) / μ := by
  have hderiv : ∀ t ∈ uIcc s x,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (μ * (r : ℂ)) / μ) (Complex.exp (μ * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun r : ℝ ↦ μ * (r : ℂ)) (μ * 1) t :=
      ((hasDerivAt_id t).ofReal_comp).const_mul μ
    have h2 := ((Complex.hasDerivAt_exp (μ * (t : ℂ))).comp t h1).div_const μ
    refine h2.congr_deriv ?_
    rw [mul_one, mul_div_cancel_right₀ _ hμ]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ))) volume s x :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable s x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- The basic Birkhoff solution `(birkhoffBaseY, birkhoffBaseY')` satisfies the differential
equation `-y'' + q(x) y = ρ^2 a^2 y` in Carathéodory integral form on `[c, d]`. -/
theorem birkhoffBase_isIntervalODESol {q : ℝ → ℂ} {a ρ : ℂ} {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0)
    (hρ : ρ ∈ birkhoffUpperDomain q a c d) :
    IsIntervalODESol q a (ρ ^ 2) c d (birkhoffBaseY q a c d ρ) (birkhoffBaseY' q a c d ρ) := by
  obtain ⟨hρ_ne, hfac_ne, _⟩ := birkhoff_param_bounds hcd ha hρ
  set μ : ℂ := Complex.I * ρ * a
  have hμ_ne : μ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hρ_ne) ha
  have h2μ_ne : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ_ne
  have hμ_sq : μ ^ 2 = -(ρ ^ 2 * a ^ 2) := by
    dsimp only [μ]
    linear_combination ρ ^ 2 * a ^ 2 * Complex.I_sq
  set u : ℝ → ℂ := birkhoffFactorU q a c d ρ
  have hu_cont : Continuous u := birkhoffFactorU_continuous q a c d ρ
  set f : ℝ → ℂ := fun t ↦ Complex.exp (2 * μ * (t : ℂ)) * q t * u t
  have hf_int : IntervalIntegrable f volume c d := by
    have hexp : Continuous (fun t : ℝ ↦ Complex.exp (2 * μ * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact (hq.continuousOn_mul hexp.continuousOn).mul_continuousOn hu_cont.continuousOn
  have hqu_int : IntervalIntegrable (fun t ↦ q t * u t) volume c d :=
    hq.mul_continuousOn hu_cont.continuousOn
  have hy_cont : ContinuousOn (birkhoffBaseY q a c d ρ) (Icc c d) := by
    refine Continuous.continuousOn ?_
    have hexp : Continuous (fun x : ℝ ↦ Complex.exp (μ * ((x - c : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
    exact hexp.mul hu_cont
  have hy'_cont : ContinuousOn (birkhoffBaseY' q a c d ρ) (Icc c d) := by
    have heq : EqOn (birkhoffBaseY' q a c d ρ) (fun x : ℝ ↦
        μ * Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
          (1 + (2 * μ)⁻¹ * ((∫ t in c..x, q t * u t) - Complex.exp (-2 * μ * (x : ℂ)) *
            ((∫ t in c..d, f t) - ∫ t in c..x, f t)))) (Icc c d) := by
      intro x hx
      rw [birkhoffBaseY'_def]
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        (hf_int.mono_set (by
          rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx.2))
        (hf_int.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl))
      have hpull : (∫ t in x..d, Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) * q t * u t) =
          Complex.exp (-2 * μ * (x : ℂ)) * ∫ t in x..d, f t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [f]
        have hexp : Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) =
            Complex.exp (-2 * μ * (x : ℂ)) * Complex.exp (2 * μ * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      have h2m_assoc : 2 * Complex.I * ρ * a = 2 * μ := by dsimp only [μ]; ring
      rw [h2m_assoc]
      dsimp only [u] at hpull ⊢
      rw [hpull]
      congr 2
      congr 1
      linear_combination -Complex.exp (-2 * μ * (x : ℂ)) * h_adj
    refine ContinuousOn.congr ?_ heq
    have hexp1 : Continuous (fun x : ℝ ↦ Complex.exp (μ * ((x - c : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
    have hexp2 : Continuous (fun x : ℝ ↦ Complex.exp (-2 * μ * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hp1 : ContinuousOn (fun x ↦ ∫ t in c..x, q t * u t) (Icc c d) := by
      have := intervalIntegral.continuousOn_primitive_interval' hqu_int left_mem_uIcc
      rwa [uIcc_of_le hcd] at this
    have hp2 : ContinuousOn (fun x ↦ ∫ t in c..x, f t) (Icc c d) := by
      have := intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
      rwa [uIcc_of_le hcd] at this
    exact (continuous_const.mul hexp1).continuousOn.mul
      (continuousOn_const.add
        (continuousOn_const.mul (hp1.sub (hexp2.continuousOn.mul (continuousOn_const.sub hp2)))))
  let P : ℝ → ℂ := fun r ↦ ∫ t in c..r, f t
  have hP_cont : ContinuousOn P (Icc c d) := by
    have := intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
    rwa [uIcc_of_le hcd] at this
  let g : ℝ → ℂ := fun r ↦ 2 * μ * Complex.exp (-2 * μ * (r : ℂ))
  have hg_cont : Continuous g :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  let uSmooth : ℝ → ℂ := fun s ↦
    1 + (2 * μ)⁻¹ * (Complex.exp (-2 * μ * (s : ℂ)) * (∫ t in c..d, f t) +
      ∫ r in c..s, g r * P r)
  have hfub_inner : ∀ s ∈ Icc c d,
      (∫ r in c..s, g r * P r) =
        (∫ t in c..s, q t * u t) - Complex.exp (-2 * μ * (s : ℂ)) * P s := by
    intro s hs
    have hsub_cs : Icc c s ⊆ Icc c d := Icc_subset_Icc le_rfl hs.2
    have hf_cs : IntervalIntegrable f volume c s :=
      hf_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hcd]; exact hsub_cs)
    have hqu_cs : IntervalIntegrable (fun t ↦ q t * u t) volume c s :=
      hqu_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hcd]; exact hsub_cs)
    rw [intervalIntegral_mul_primitive_eq hs.1 hf_cs hg_cont.continuousOn]
    have hcongr : EqOn (fun t ↦ f t * (∫ r in t..s, g r))
        (fun t ↦ q t * u t - Complex.exp (-2 * μ * (s : ℂ)) * f t) (uIcc c s) := by
      intro t _
      have hint_g : (∫ r in t..s, g r) =
          Complex.exp (-2 * μ * (t : ℂ)) - Complex.exp (-2 * μ * (s : ℂ)) := by
        dsimp only [g]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_cexp_mul (μ := -2 * μ) (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hμ_ne)]
        have hdiv : (2 * μ) * ((Complex.exp (-2 * μ * (s : ℂ)) -
            Complex.exp (-2 * μ * (t : ℂ))) / (-2 * μ)) =
            Complex.exp (-2 * μ * (t : ℂ)) - Complex.exp (-2 * μ * (s : ℂ)) := by
          field_simp [h2μ_ne]; ring
        exact hdiv
      dsimp only
      rw [hint_g]
      dsimp only [f]
      have hexp_prod : Complex.exp (2 * μ * (t : ℂ)) * Complex.exp (-2 * μ * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc
        Complex.exp (2 * μ * (t : ℂ)) * q t * u t *
            (Complex.exp (-2 * μ * (t : ℂ)) - Complex.exp (-2 * μ * (s : ℂ)))
          = (Complex.exp (2 * μ * (t : ℂ)) * Complex.exp (-2 * μ * (t : ℂ))) * (q t * u t) -
              Complex.exp (-2 * μ * (s : ℂ)) * (Complex.exp (2 * μ * (t : ℂ)) * q t * u t) := by
            ring
        _ = q t * u t - Complex.exp (-2 * μ * (s : ℂ)) *
              (Complex.exp (2 * μ * (t : ℂ)) * q t * u t) := by rw [hexp_prod, one_mul]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hqu_cs (hf_cs.const_mul _),
      intervalIntegral.integral_const_mul]
  have hu_eqOn : EqOn u uSmooth (Icc c d) := by
    intro s hs
    have hsub_cs : Icc c s ⊆ Icc c d := Icc_subset_Icc le_rfl hs.2
    have hf_cs : IntervalIntegrable f volume c s :=
      hf_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hcd]; exact hsub_cs)
    have h_adj := intervalIntegral.integral_add_adjacent_intervals hf_cs
      (hf_int.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le hcd]; exact Icc_subset_Icc hs.1 le_rfl))
    have hpull : (∫ t in s..d, Complex.exp (2 * Complex.I * ρ * a * ((t - s : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t) =
        Complex.exp (-2 * μ * (s : ℂ)) * ∫ t in s..d, f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [f, μ, u]
      have hexp : Complex.exp (2 * Complex.I * ρ * a * ((t - s : ℝ) : ℂ)) =
          Complex.exp (-2 * (Complex.I * ρ * a) * (s : ℂ)) *
            Complex.exp (2 * (Complex.I * ρ * a) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hu_s := birkhoffFactorU_eq hcd hq ha hρ hs
    change u s = _ at hu_s
    change u s = uSmooth s
    rw [hu_s, hpull]
    dsimp only [uSmooth, u]
    have hfi := hfub_inner s hs
    dsimp only [P, u] at hfi
    have h2m_eq : 2 * Complex.I * ρ * a = 2 * μ := by dsimp only [μ]; ring
    rw [hfi, ← h_adj, h2m_eq]
    ring
  refine ⟨hy_cont, hy'_cont, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- First derivative `y'(x) = d/dx y(x)` on `[c, d]`
    let H : ℝ → ℂ := fun r ↦ g (Set.projIcc c d hcd r) * P (Set.projIcc c d hcd r)
    have hproj_cont : Continuous (fun r : ℝ ↦ (Set.projIcc c d hcd r : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    have hH_cont : Continuous H :=
      (hg_cont.comp hproj_cont).mul
        (hP_cont.comp_continuous hproj_cont fun r ↦ (Set.projIcc c d hcd r).2)
    have hH_deriv : HasDerivAt (fun s : ℝ ↦ ∫ r in c..s, H r) (H x) x :=
      intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable c x)
        (hH_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hH_cont.continuousAt
    have hH_eq_int : EqOn (fun s ↦ ∫ r in c..s, g r * P r)
        (fun s ↦ ∫ r in c..s, H r) (Icc c d) := by
      intro s hs
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr' : r ∈ Icc c d := by
        rw [uIcc_of_le hs.1] at hr
        exact Icc_subset_Icc le_rfl hs.2 hr
      simp [H, Set.projIcc_of_mem hcd hr']
    have hP_int_deriv : HasDerivWithinAt (fun s ↦ ∫ r in c..s, g r * P r)
        (g x * P x) (Icc c d) x := by
      have hHx : H x = g x * P x := by simp [H, Set.projIcc_of_mem hcd hx]
      exact (hHx ▸ hH_deriv.hasDerivWithinAt).congr hH_eq_int (hH_eq_int hx)
    have hexp_neg_deriv : HasDerivAt (fun s : ℝ ↦ Complex.exp (-2 * μ * (s : ℂ)))
        (-2 * μ * Complex.exp (-2 * μ * (x : ℂ))) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * μ * (s : ℂ)) (-2 * μ * 1) x :=
        ((hasDerivAt_id x).ofReal_comp).const_mul (-2 * μ)
      exact ((Complex.hasDerivAt_exp (-2 * μ * (x : ℂ))).comp x h1).congr_deriv (by ring)
    have huSmooth_deriv : HasDerivWithinAt uSmooth
        (-(∫ t in x..d, Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) * q t * u t)) (Icc c d) x := by
      have hd1 := ((hexp_neg_deriv.mul_const (∫ t in c..d, f t)).hasDerivWithinAt).add hP_int_deriv
      have hd2 := ((hd1.const_mul (2 * μ)⁻¹).const_add (1 : ℂ))
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        (hf_int.mono_set (by
          rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx.2))
        (hf_int.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl))
      have hpull : (∫ t in x..d, Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) * q t * u t) =
          Complex.exp (-2 * μ * (x : ℂ)) * ∫ t in x..d, f t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [f]
        have hexp : Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) =
            Complex.exp (-2 * μ * (x : ℂ)) * Complex.exp (2 * μ * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      refine hd2.congr_deriv ?_
      rw [hpull]
      dsimp only [g, P]
      have h2m : (2 * μ)⁻¹ * (-2 * μ) = -1 := by field_simp [h2μ_ne]
      calc
        (2 * μ)⁻¹ * (-2 * μ * Complex.exp (-2 * μ * (x : ℂ)) * (∫ t in c..d, f t) +
            2 * μ * Complex.exp (-2 * μ * (x : ℂ)) * ∫ t in c..x, f t)
          = ((2 * μ)⁻¹ * (-2 * μ)) * Complex.exp (-2 * μ * (x : ℂ)) *
              ((∫ t in c..d, f t) - ∫ t in c..x, f t) := by ring
        _ = -1 * Complex.exp (-2 * μ * (x : ℂ)) * ((∫ t in c..d, f t) - ∫ t in c..x, f t) := by
              rw [h2m]
        _ = -(Complex.exp (-2 * μ * (x : ℂ)) * ∫ t in x..d, f t) := by
              rw [← h_adj]; ring
    have hu_deriv : HasDerivWithinAt u
        (-(∫ t in x..d, Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) * q t * u t)) (Icc c d) x :=
      huSmooth_deriv.congr hu_eqOn (hu_eqOn hx)
    have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * ((s - c : ℝ) : ℂ)))
        (μ * Complex.exp (μ * ((x - c : ℝ) : ℂ))) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ μ * ((s - c : ℝ) : ℂ)) (μ * 1) x :=
        (((hasDerivAt_id x).sub_const c).ofReal_comp).const_mul μ
      exact ((Complex.hasDerivAt_exp (μ * ((x - c : ℝ) : ℂ))).comp x h1).congr_deriv (by ring)
    have hy_eq : birkhoffBaseY q a c d ρ =
        fun s ↦ Complex.exp (μ * ((s - c : ℝ) : ℂ)) * u s := rfl
    rw [hy_eq]
    refine (hexp_deriv.hasDerivWithinAt.mul hu_deriv).congr_deriv ?_
    have hint_eq : (∫ t in x..d, Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) * q t * u t) =
        ∫ t in x..d, Complex.exp (2 * Complex.I * ρ * a * ((t - x : ℝ) : ℂ)) * q t *
          birkhoffFactorU q a c d ρ t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [μ, u]; congr 3; ring
    have hux := birkhoffFactorU_eq hcd hq ha hρ hx
    change u x = _ at hux
    have h2m_eq : 2 * Complex.I * ρ * a = 2 * μ := by dsimp only [μ]; ring
    rw [birkhoffBaseY'_def, hint_eq, h2m_eq, show Complex.I * ρ * a = μ by rfl, hux, h2m_eq]
    field_simp [h2μ_ne]
    ring
  · -- Second integral equation `y'(x) - y'(c) = ∫_c^x (q(t) - ρ^2 a^2) y(t) dt` on `[c, d]`
    have hsub_cx : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have hf_cx : IntervalIntegrable f volume c x :=
      hf_int.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub_cx)
    have hqu_cx : IntervalIntegrable (fun t ↦ q t * u t) volume c x :=
      hqu_int.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub_cx)
    have hy_cx : ContinuousOn (birkhoffBaseY q a c d ρ) (uIcc c x) := by
      rw [uIcc_of_le hx.1]; exact hy_cont.mono hsub_cx
    have hq_cx : IntervalIntegrable q volume c x :=
      hq.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub_cx)
    have hsplit_ode : (∫ t in c..x, (q t - ρ ^ 2 * a ^ 2) * birkhoffBaseY q a c d ρ t) =
        (∫ t in c..x, q t * birkhoffBaseY q a c d ρ t) +
          ∫ t in c..x, μ ^ 2 * birkhoffBaseY q a c d ρ t := by
      rw [← intervalIntegral.integral_add (hq_cx.mul_continuousOn hy_cx)
        (hy_cx.intervalIntegrable.const_mul _)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hμ_sq]; ring
    let E₀ : ℂ := Complex.exp (-μ * (c : ℂ))
    have h_int1 : (∫ t in c..x, q t * birkhoffBaseY q a c d ρ t) =
        E₀ * ∫ t in c..x, Complex.exp (μ * (t : ℂ)) * q t * u t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [birkhoffBaseY_def]
      dsimp only [μ, u, E₀]
      have hexp : Complex.exp (Complex.I * ρ * a * ((t - c : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * ρ * a) * (c : ℂ)) *
            Complex.exp (Complex.I * ρ * a * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hgP_cont : ContinuousOn (fun r ↦ g r * P r) (Icc c d) :=
      hg_cont.continuousOn.mul hP_cont
    have hgP_cx : ContinuousOn (fun r ↦ g r * P r) (uIcc c x) := by
      rw [uIcc_of_le hx.1]; exact hgP_cont.mono hsub_cx
    have h_int2_congr : (∫ t in c..x, μ ^ 2 * birkhoffBaseY q a c d ρ t) =
        ∫ t in c..x, μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) * uSmooth t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      rw [birkhoffBaseY_def]
      change μ ^ 2 * (Complex.exp (μ * ((t - c : ℝ) : ℂ)) * u t) =
        μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) * uSmooth t
      rw [hu_eqOn (hsub_cx ht)]
      ring
    have hexp_mc_cont : Continuous (fun t : ℝ ↦ Complex.exp (μ * ((t - c : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
    have h2a_int : IntervalIntegrable
        (fun t : ℝ ↦ μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ))) volume c x :=
      (continuous_const.mul hexp_mc_cont).intervalIntegrable c x
    have h2b_int : IntervalIntegrable (fun t : ℝ ↦
        μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
          ((2 * μ)⁻¹ * (Complex.exp (-2 * μ * (t : ℂ)) * ∫ s in c..d, f s))) volume c x :=
      (((continuous_const.mul hexp_mc_cont).mul
        (continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul
          continuous_const)))).intervalIntegrable c x
    have h2c_int : IntervalIntegrable (fun t : ℝ ↦
        μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
          ((2 * μ)⁻¹ * ∫ r in c..t, g r * P r)) volume c x := by
      have hp_int : ContinuousOn (fun t ↦ ∫ r in c..t, g r * P r) (uIcc c x) :=
        intervalIntegral.continuousOn_primitive_interval' hgP_cx.intervalIntegrable left_mem_uIcc
      exact ((continuous_const.mul hexp_mc_cont).continuousOn.mul
        (continuousOn_const.mul hp_int)).intervalIntegrable
    have h2a : (∫ t in c..x, μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ))) =
        μ * (Complex.exp (μ * ((x - c : ℝ) : ℂ)) - 1) := by
      rw [intervalIntegral.integral_const_mul]
      have hcongr : (∫ t in c..x, Complex.exp (μ * ((t - c : ℝ) : ℂ))) =
          E₀ * ∫ t in c..x, Complex.exp (μ * (t : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [E₀]
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hcongr, intervalIntegral_cexp_mul hμ_ne]
      have hμ_cancel :
          μ ^ 2 * (E₀ * ((Complex.exp (μ * (x : ℂ)) - Complex.exp (μ * (c : ℂ))) / μ)) =
          μ * (E₀ * Complex.exp (μ * (x : ℂ)) - E₀ * Complex.exp (μ * (c : ℂ))) := by
        field_simp [hμ_ne]
      have hexp_xc : E₀ * Complex.exp (μ * (x : ℂ)) = Complex.exp (μ * ((x - c : ℝ) : ℂ)) := by
        dsimp only [E₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_cc : E₀ * Complex.exp (μ * (c : ℂ)) = 1 := by
        dsimp only [E₀]; rw [← Complex.exp_add]; simp
      rw [hμ_cancel, hexp_xc, hexp_cc]
    have h2b : (∫ t in c..x, μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
          ((2 * μ)⁻¹ * (Complex.exp (-2 * μ * (t : ℂ)) * ∫ s in c..d, f s))) =
        (1 / 2 : ℂ) * (Complex.exp (-2 * μ * (c : ℂ)) -
          Complex.exp (μ * ((x - c : ℝ) : ℂ)) * Complex.exp (-2 * μ * (x : ℂ))) *
          ∫ s in c..d, f s := by
      have hcongr : (∫ t in c..x, μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
            ((2 * μ)⁻¹ * (Complex.exp (-2 * μ * (t : ℂ)) * ∫ s in c..d, f s))) =
          ((1 / 2 : ℂ) * μ * E₀ * ∫ s in c..d, f s) *
            ∫ t in c..x, Complex.exp (-μ * (t : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hexp : Complex.exp (μ * ((t - c : ℝ) : ℂ)) * Complex.exp (-2 * μ * (t : ℂ)) =
            E₀ * Complex.exp (-μ * (t : ℂ)) := by
          dsimp only [E₀]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc
          μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
              ((2 * μ)⁻¹ * (Complex.exp (-2 * μ * (t : ℂ)) * ∫ s in c..d, f s))
            = (μ ^ 2 * (2 * μ)⁻¹) * (Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
                Complex.exp (-2 * μ * (t : ℂ))) * ∫ s in c..d, f s := by ring
          _ = ((1 / 2 : ℂ) * μ) * (E₀ * Complex.exp (-μ * (t : ℂ))) * ∫ s in c..d, f s := by
                rw [hexp]; congr 1; field_simp [hμ_ne]
          _ = ((1 / 2 : ℂ) * μ * E₀ * ∫ s in c..d, f s) * Complex.exp (-μ * (t : ℂ)) := by ring
      rw [hcongr, intervalIntegral_cexp_mul (μ := -μ) (neg_ne_zero.mpr hμ_ne)]
      have hμ_cancel : ((1 / 2 : ℂ) * μ * E₀ * ∫ s in c..d, f s) *
          ((Complex.exp (-μ * (x : ℂ)) - Complex.exp (-μ * (c : ℂ))) / (-μ)) =
          (1 / 2 : ℂ) * (E₀ * Complex.exp (-μ * (c : ℂ)) - E₀ * Complex.exp (-μ * (x : ℂ))) *
            ∫ s in c..d, f s := by
        field_simp [hμ_ne]; ring
      have hcc : E₀ * Complex.exp (-μ * (c : ℂ)) = Complex.exp (-2 * μ * (c : ℂ)) := by
        dsimp only [E₀]; rw [← Complex.exp_add]; congr 1; ring
      have hxc : E₀ * Complex.exp (-μ * (x : ℂ)) =
          Complex.exp (μ * ((x - c : ℝ) : ℂ)) * Complex.exp (-2 * μ * (x : ℂ)) := by
        dsimp only [E₀]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hμ_cancel, hcc, hxc]
    have h2c : (∫ t in c..x, μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
          ((2 * μ)⁻¹ * ∫ r in c..t, g r * P r)) =
        (1 / 2 : ℂ) * Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
          ((∫ t in c..x, q t * u t) - Complex.exp (-2 * μ * (x : ℂ)) * P x) +
        (E₀ * Complex.exp (-μ * (x : ℂ)) * P x -
          E₀ * ∫ t in c..x, Complex.exp (μ * (t : ℂ)) * q t * u t) := by
      have hpull_half : (∫ t in c..x, μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
            ((2 * μ)⁻¹ * ∫ r in c..t, g r * P r)) =
          ((1 / 2 : ℂ) * μ) *
            ∫ t in c..x, Complex.exp (μ * ((t - c : ℝ) : ℂ)) * ∫ r in c..t, g r * P r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hhalf : μ ^ 2 * (2 * μ)⁻¹ = (1 / 2 : ℂ) * μ := by field_simp [hμ_ne]
        calc
          μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) * ((2 * μ)⁻¹ * ∫ r in c..t, g r * P r)
            = (μ ^ 2 * (2 * μ)⁻¹) * (Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
                ∫ r in c..t, g r * P r) := by ring
          _ = ((1 / 2 : ℂ) * μ) * (Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
                ∫ r in c..t, g r * P r) := by rw [hhalf]
      rw [hpull_half,
        intervalIntegral_mul_primitive_eq hx.1 hgP_cx.intervalIntegrable hexp_mc_cont.continuousOn]
      have hinner1 : (∫ r in c..x, g r * P r * ∫ t in r..x, Complex.exp (μ * ((t - c : ℝ) : ℂ))) =
          μ⁻¹ * ((∫ r in c..x, Complex.exp (μ * ((x - c : ℝ) : ℂ)) * (g r * P r)) -
            ∫ r in c..x, (2 * μ * E₀) * (Complex.exp (-μ * (r : ℂ)) * P r)) := by
        have hsub_i : IntervalIntegrable
            (fun r ↦ Complex.exp (μ * ((x - c : ℝ) : ℂ)) * (g r * P r)) volume c x :=
          hgP_cx.intervalIntegrable.const_mul _
        have hsub_ii : IntervalIntegrable
            (fun r ↦ (2 * μ * E₀) * (Complex.exp (-μ * (r : ℂ)) * P r)) volume c x := by
          have hexp_neg : Continuous (fun r : ℝ ↦ Complex.exp (-μ * (r : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
          have hP_cx : ContinuousOn P (uIcc c x) := by
            rw [uIcc_of_le hx.1]; exact hP_cont.mono hsub_cx
          exact ((hexp_neg.continuousOn.mul hP_cx).const_mul _).intervalIntegrable
        rw [← intervalIntegral.integral_sub hsub_i hsub_ii, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        have hint_e : (∫ t in r..x, Complex.exp (μ * ((t - c : ℝ) : ℂ))) =
            (Complex.exp (μ * ((x - c : ℝ) : ℂ)) - Complex.exp (μ * ((r - c : ℝ) : ℂ))) / μ := by
          have hpull : (∫ t in r..x, Complex.exp (μ * ((t - c : ℝ) : ℂ))) =
              E₀ * ∫ t in r..x, Complex.exp (μ * (t : ℂ)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            dsimp only [E₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hpull, intervalIntegral_cexp_mul hμ_ne]
          have hxc : E₀ * Complex.exp (μ * (x : ℂ)) = Complex.exp (μ * ((x - c : ℝ) : ℂ)) := by
            dsimp only [E₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hrc : E₀ * Complex.exp (μ * (r : ℂ)) = Complex.exp (μ * ((r - c : ℝ) : ℂ)) := by
            dsimp only [E₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [mul_div_assoc', mul_sub, hxc, hrc]
        rw [hint_e]
        have hexp_gr : g r * Complex.exp (μ * ((r - c : ℝ) : ℂ)) =
            (2 * μ * E₀) * Complex.exp (-μ * (r : ℂ)) := by
          dsimp only [g, E₀]
          rw [mul_assoc (2 * μ), mul_assoc (2 * μ), ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
        calc
          g r * P r * ((Complex.exp (μ * ((x - c : ℝ) : ℂ)) -
              Complex.exp (μ * ((r - c : ℝ) : ℂ))) / μ)
            = μ⁻¹ * (Complex.exp (μ * ((x - c : ℝ) : ℂ)) * (g r * P r) -
                (g r * Complex.exp (μ * ((r - c : ℝ) : ℂ))) * P r) := by
              rw [div_eq_inv_mul]; ring
          _ = μ⁻¹ * (Complex.exp (μ * ((x - c : ℝ) : ℂ)) * (g r * P r) -
                (2 * μ * E₀) * (Complex.exp (-μ * (r : ℂ)) * P r)) := by rw [hexp_gr]; ring
      have hinner2 : (∫ r in c..x, Complex.exp (-μ * (r : ℂ)) * P r) =
          μ⁻¹ * ((∫ t in c..x, Complex.exp (μ * (t : ℂ)) * q t * u t) -
            Complex.exp (-μ * (x : ℂ)) * P x) := by
        have hexp_neg_cont : Continuous (fun r : ℝ ↦ Complex.exp (-μ * (r : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        rw [intervalIntegral_mul_primitive_eq hx.1 hf_cx hexp_neg_cont.continuousOn]
        have hsub_i : IntervalIntegrable
            (fun t ↦ Complex.exp (μ * (t : ℂ)) * q t * u t) volume c x := by
          have hexp_pos : Continuous (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
          exact ((hq_cx.continuousOn_mul hexp_pos.continuousOn).mul_continuousOn
            hu_cont.continuousOn)
        have hsub_ii : IntervalIntegrable
            (fun t ↦ Complex.exp (-μ * (x : ℂ)) * f t) volume c x :=
          hf_cx.const_mul _
        have hP_pull : Complex.exp (-μ * (x : ℂ)) * P x =
            ∫ t in c..x, Complex.exp (-μ * (x : ℂ)) * f t := by
          dsimp only [P]
          rw [← intervalIntegral.integral_const_mul]
        rw [hP_pull, ← intervalIntegral.integral_sub hsub_i hsub_ii,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [intervalIntegral_cexp_mul (μ := -μ) (neg_ne_zero.mpr hμ_ne)]
        dsimp only [f]
        have hexp_prod : Complex.exp (2 * μ * (t : ℂ)) * Complex.exp (-μ * (t : ℂ)) =
            Complex.exp (μ * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have hdiv : Complex.exp (2 * μ * (t : ℂ)) * q t * u t *
            ((Complex.exp (-μ * (x : ℂ)) - Complex.exp (-μ * (t : ℂ))) / (-μ)) =
            μ⁻¹ * (Complex.exp (μ * (t : ℂ)) * q t * u t -
              Complex.exp (-μ * (x : ℂ)) * (Complex.exp (2 * μ * (t : ℂ)) * q t * u t)) := by
          calc
            Complex.exp (2 * μ * (t : ℂ)) * q t * u t *
                ((Complex.exp (-μ * (x : ℂ)) - Complex.exp (-μ * (t : ℂ))) / (-μ))
              = μ⁻¹ * ((Complex.exp (2 * μ * (t : ℂ)) * Complex.exp (-μ * (t : ℂ))) *
                  (q t * u t) - Complex.exp (-μ * (x : ℂ)) *
                  (Complex.exp (2 * μ * (t : ℂ)) * q t * u t)) := by
                rw [div_eq_inv_mul, inv_neg]; ring
            _ = μ⁻¹ * (Complex.exp (μ * (t : ℂ)) * q t * u t -
                  Complex.exp (-μ * (x : ℂ)) * (Complex.exp (2 * μ * (t : ℂ)) * q t * u t)) := by
                rw [hexp_prod]; ring
        exact hdiv
      rw [hinner1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hfub_inner x hx, hinner2]
      have hμ_inv : ((1 / 2 : ℂ) * μ) * μ⁻¹ = 1 / 2 := by field_simp [hμ_ne]
      have hμ_inv2 : (1 / 2 : ℂ) * ((2 * μ * E₀) * μ⁻¹) = E₀ := by field_simp [hμ_ne]
      calc
        ((1 / 2 : ℂ) * μ) * (μ⁻¹ * (Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
            ((∫ t in c..x, q t * u t) - Complex.exp (-2 * μ * (x : ℂ)) * P x) -
          (2 * μ * E₀) * (μ⁻¹ * ((∫ t in c..x, Complex.exp (μ * (t : ℂ)) * q t * u t) -
            Complex.exp (-μ * (x : ℂ)) * P x))))
          = (((1 / 2 : ℂ) * μ) * μ⁻¹) * (Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
              ((∫ t in c..x, q t * u t) - Complex.exp (-2 * μ * (x : ℂ)) * P x)) -
            (((1 / 2 : ℂ) * μ) * μ⁻¹) * ((2 * μ * E₀) * μ⁻¹) *
              ((∫ t in c..x, Complex.exp (μ * (t : ℂ)) * q t * u t) -
                Complex.exp (-μ * (x : ℂ)) * P x) := by ring
        _ = (1 / 2 : ℂ) * Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
              ((∫ t in c..x, q t * u t) - Complex.exp (-2 * μ * (x : ℂ)) * P x) +
            (E₀ * Complex.exp (-μ * (x : ℂ)) * P x -
              E₀ * ∫ t in c..x, Complex.exp (μ * (t : ℂ)) * q t * u t) := by
            rw [hμ_inv, hμ_inv2]; ring
    have h_int2 : (∫ t in c..x, μ ^ 2 * birkhoffBaseY q a c d ρ t) =
        μ * (Complex.exp (μ * ((x - c : ℝ) : ℂ)) - 1) +
        (1 / 2 : ℂ) * (Complex.exp (-2 * μ * (c : ℂ)) -
          Complex.exp (μ * ((x - c : ℝ) : ℂ)) * Complex.exp (-2 * μ * (x : ℂ))) *
          (∫ s in c..d, f s) +
        ((1 / 2 : ℂ) * Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
          ((∫ t in c..x, q t * u t) - Complex.exp (-2 * μ * (x : ℂ)) * P x) +
        (E₀ * Complex.exp (-μ * (x : ℂ)) * P x -
          E₀ * ∫ t in c..x, Complex.exp (μ * (t : ℂ)) * q t * u t)) := by
      rw [h_int2_congr]
      have hdistrib : (fun t : ℝ ↦ μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) * uSmooth t) =
          fun t ↦ (μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) +
            μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
              ((2 * μ)⁻¹ * (Complex.exp (-2 * μ * (t : ℂ)) * ∫ s in c..d, f s))) +
            μ ^ 2 * Complex.exp (μ * ((t - c : ℝ) : ℂ)) *
              ((2 * μ)⁻¹ * ∫ r in c..t, g r * P r) := by
        ext t; dsimp only [uSmooth]; ring
      rw [hdistrib, intervalIntegral.integral_add (h2a_int.add h2b_int) h2c_int,
        intervalIntegral.integral_add h2a_int h2b_int, h2a, h2b, h2c]
    have hexp_match : E₀ * Complex.exp (-μ * (x : ℂ)) =
        Complex.exp (μ * ((x - c : ℝ) : ℂ)) * Complex.exp (-2 * μ * (x : ℂ)) := by
      dsimp only [E₀]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hy'_x : birkhoffBaseY' q a c d ρ x =
        μ * Complex.exp (μ * ((x - c : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
          ((∫ t in c..x, q t * u t) -
            Complex.exp (-2 * μ * (x : ℂ)) * ((∫ s in c..d, f s) - P x)) := by
      rw [birkhoffBaseY'_def]
      have h_adj := intervalIntegral.integral_add_adjacent_intervals hf_cx
        (hf_int.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le hcd]; exact Icc_subset_Icc hx.1 le_rfl))
      have hpull : (∫ t in x..d, Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) * q t * u t) =
          Complex.exp (-2 * μ * (x : ℂ)) * ∫ t in x..d, f t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [f]
        have hexp : Complex.exp (2 * μ * ((t - x : ℝ) : ℂ)) =
            Complex.exp (-2 * μ * (x : ℂ)) * Complex.exp (2 * μ * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      have h2m_assoc : 2 * Complex.I * ρ * a = 2 * μ := by dsimp only [μ]; ring
      rw [h2m_assoc]
      dsimp only [u, P] at hpull ⊢
      rw [hpull]
      have hhalf : μ * Complex.exp (μ * ((x - c : ℝ) : ℂ)) * (2 * μ)⁻¹ =
          (1 / 2 : ℂ) * Complex.exp (μ * ((x - c : ℝ) : ℂ)) := by
        field_simp [hμ_ne]
      calc
        μ * Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
            (1 + (2 * μ)⁻¹ *
              ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
                Complex.exp (-2 * μ * (x : ℂ)) * ∫ t in x..d, f t))
          = μ * Complex.exp (μ * ((x - c : ℝ) : ℂ)) +
              (μ * Complex.exp (μ * ((x - c : ℝ) : ℂ)) * (2 * μ)⁻¹) *
                ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
                  Complex.exp (-2 * μ * (x : ℂ)) * ∫ t in x..d, f t) := by ring
        _ = μ * Complex.exp (μ * ((x - c : ℝ) : ℂ)) +
              (1 / 2 : ℂ) * Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
                ((∫ t in c..x, q t * birkhoffFactorU q a c d ρ t) -
                  Complex.exp (-2 * μ * (x : ℂ)) *
                    ((∫ s in c..d, f s) - ∫ t in c..x, f t)) := by
            rw [hhalf]
            linear_combination -(1 / 2 : ℂ) *
              Complex.exp (μ * ((x - c : ℝ) : ℂ)) *
              Complex.exp (-2 * μ * (x : ℂ)) * h_adj
    have hy'_c : birkhoffBaseY' q a c d ρ c =
        μ - (1 / 2 : ℂ) * Complex.exp (-2 * μ * (c : ℂ)) * (∫ s in c..d, f s) := by
      rw [birkhoffBaseY'_def, intervalIntegral.integral_same]
      have hpull : (∫ t in c..d, Complex.exp (2 * μ * ((t - c : ℝ) : ℂ)) * q t * u t) =
          Complex.exp (-2 * μ * (c : ℂ)) * (∫ t in c..d, f t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [f]
        have hexp : Complex.exp (2 * μ * ((t - c : ℝ) : ℂ)) =
            Complex.exp (-2 * μ * (c : ℂ)) * Complex.exp (2 * μ * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      have h2m_assoc : 2 * Complex.I * ρ * a = 2 * μ := by dsimp only [μ]; ring
      rw [h2m_assoc]
      dsimp only [u] at hpull ⊢
      rw [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hpull]
      field_simp [hμ_ne]; ring
    rw [hsplit_ode, h_int1, h_int2, hy'_x, hy'_c, hexp_match]; ring

end Papers.arxiv_2402_05697
