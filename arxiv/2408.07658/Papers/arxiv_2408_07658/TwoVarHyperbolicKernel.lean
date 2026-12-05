module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2408_07658.StructuralProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Comparison Kernels for Two-Variable Gini Means

This module defines the auxiliary hyperbolic kernels $\Phi$ and $\Psi$ arising from
$\ln G_{p,q}^{[2]}(e^{-u}, e^u) = u \Phi(p u, q u)$ and establishes their symmetry,
diagonal values, integral representations, and small-scale asymptotics for the two-variable
Gini mean comparison problem in Richárd Grünwald and Zsolt Páles, *Comparison of Gini means with
fixed number of variables* (`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.phi`: the hyperbolic slope kernel $\Phi(x, y)$.
* `Papers.arxiv_2408_07658.psi`: the conjugate hyperbolic slope kernel $\Psi(x, y)$.
* `Papers.arxiv_2408_07658.giniMean_two_exp_neg_pos`: the logarithmic identity
  $\ln G_{p,q}^{[2]}(e^{-u}, e^u) = u \Phi(p u, q u)$.
* `Papers.arxiv_2408_07658.tendsto_phi_scale_div_zero`: the limit
  $\lim_{u \to 0^+} \Phi(r u, s u) / u = (r + s) / 2$.

## Source correspondence

* Section 2, two-variable reduction kernel identities supporting Theorem 2.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u :=
    funext fun u ↦ Real.tanh_eq_sinh_div_cosh u
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hcne : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  field_simp
  linarith

private theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x ↦ (hasDerivAt_tanh x).differentiableAt

private theorem continuous_tanh : Continuous Real.tanh :=
  differentiable_tanh.continuous

private theorem strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos x) 2)

private theorem abs_tanh_le_abs (z : ℝ) : |Real.tanh z| ≤ |z| := by
  have hle : ∀ t ≥ 0, Real.tanh t ≤ t := by
    intro t ht
    let h : ℝ → ℝ := fun u ↦ u - Real.tanh u
    have hdiff : Differentiable ℝ h := differentiable_id.sub differentiable_tanh
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hdiff.continuous.continuousOn hdiff.differentiableOn fun u hu ↦ ?_
      have hd : HasDerivAt h (1 - 1 / Real.cosh u ^ 2) u :=
        (hasDerivAt_id u).sub (hasDerivAt_tanh u)
      rw [hd.deriv]
      have hc : 1 ≤ Real.cosh u ^ 2 := by
        nlinarith [Real.one_le_cosh u]
      have hdiv : 1 / Real.cosh u ^ 2 ≤ 1 := div_le_one_of_le₀ hc (sq_nonneg _)
      linarith
    have h0 : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [h] at h0
    rw [Real.tanh_zero, sub_zero] at h0
    linarith
  rcases le_total 0 z with hz | hz
  · have hpos : 0 ≤ Real.tanh z := by
      rw [← Real.tanh_zero]
      exact strictMono_tanh.monotone hz
    rw [abs_of_nonneg hpos, abs_of_nonneg hz]
    exact hle z hz
  · have hneg : Real.tanh z ≤ 0 := by
      rw [← Real.tanh_zero]
      exact strictMono_tanh.monotone hz
    rw [abs_of_nonpos hneg, abs_of_nonpos hz, ← Real.tanh_neg]
    exact hle (-z) (neg_nonneg.mpr hz)

private theorem abs_tanh_sub_self_le_cube (z : ℝ) : |Real.tanh z - z| ≤ |z| ^ 3 := by
  have hnonneg : ∀ t ≥ 0, |Real.tanh t - t| ≤ t ^ 3 := by
    intro t ht
    let g : ℝ → ℝ := fun u ↦ u - Real.tanh u
    have hg_deriv : ∀ u, HasDerivAt g (Real.tanh u ^ 2) u := by
      intro u
      have hd := (hasDerivAt_id u).sub (hasDerivAt_tanh u)
      have hval : 1 - 1 / Real.cosh u ^ 2 = Real.tanh u ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh u, div_pow]
        have hsq := Real.cosh_sq_sub_sinh_sq u
        have hcne : Real.cosh u ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos u).ne'
        field_simp
        linarith
      rw [hval] at hd
      exact hd
    have hlo : 0 ≤ g t := by
      have hmono : Monotone g := monotone_of_deriv_nonneg
        (fun u ↦ (hg_deriv u).differentiableAt)
        (fun u ↦ by rw [(hg_deriv u).deriv]; exact sq_nonneg _)
      have h0 := hmono ht
      dsimp only [g] at h0 ⊢
      rwa [Real.tanh_zero, sub_self] at h0
    have hhi : g t ≤ t ^ 3 := by
      let q : ℝ → ℝ := fun u ↦ u ^ 3 - g u
      have hq_diff : Differentiable ℝ q :=
        (differentiable_pow 3).sub (differentiable_id.sub differentiable_tanh)
      have hq_mono : MonotoneOn q (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          hq_diff.continuous.continuousOn hq_diff.differentiableOn fun u hu ↦ ?_
        rw [interior_Ici] at hu
        have hu_pos : 0 < u := hu
        have hdq : HasDerivAt q (3 * u ^ 2 - Real.tanh u ^ 2) u := by
          have hp3 : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * u ^ 2) u := by
            simpa using hasDerivAt_pow 3 u
          exact hp3.sub (hg_deriv u)
        rw [hdq.deriv]
        have habs := abs_tanh_le_abs u
        rw [abs_of_pos hu_pos] at habs
        have hsq : Real.tanh u ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hu_pos])
        nlinarith
      have h0 := hq_mono (Set.mem_Ici.mpr le_rfl) ht ht
      dsimp only [q, g] at h0
      rw [Real.tanh_zero] at h0
      linarith
    have hrew : |Real.tanh t - t| = g t := by
      rw [← abs_neg, neg_sub]
      exact abs_of_nonneg hlo
    rwa [hrew]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact hnonneg z hz
  · rw [abs_of_nonpos hz]
    have h := hnonneg (-z) (neg_nonneg.mpr hz)
    have heq : |Real.tanh (-z) - (-z)| = |Real.tanh z - z| := by
      rw [Real.tanh_neg, ← abs_neg]
      congr 1
      ring
    rwa [heq] at h

private theorem tendsto_inv_atTop_zero :
    Filter.Tendsto (fun z : ℝ ↦ z⁻¹) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨ε⁻¹ + 1, fun z hz ↦ ?_⟩
  have hz_gt : ε⁻¹ < z := lt_of_lt_of_le (lt_add_one _) hz
  have hz_pos : 0 < z := lt_trans (inv_pos.mpr hε) hz_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hz_pos)]
  exact (inv_lt_comm₀ hz_pos hε).mpr hz_gt

private theorem log_cosh_eq_abs (z : ℝ) :
    Real.log (Real.cosh z) = |z| - Real.log 2 + Real.log (1 + Real.exp (-2 * |z|)) := by
  rw [← Real.cosh_abs z, Real.cosh_eq]
  have hsum : Real.exp |z| + Real.exp (-|z|) = Real.exp |z| * (1 + Real.exp (-2 * |z|)) := by
    have hmul : Real.exp |z| * Real.exp (-2 * |z|) = Real.exp (-|z|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have h1pos : 0 < 1 + Real.exp (-2 * |z|) := by positivity
  rw [hsum, Real.log_div (mul_pos (Real.exp_pos _) h1pos).ne' two_ne_zero,
    Real.log_mul (Real.exp_pos _).ne' h1pos.ne', Real.log_exp]
  ring

private theorem log_cosh_bounds (z : ℝ) :
    |z| - Real.log 2 ≤ Real.log (Real.cosh z) ∧ Real.log (Real.cosh z) ≤ |z| := by
  constructor
  · rw [log_cosh_eq_abs]
    have hlog_pos : 0 ≤ Real.log (1 + Real.exp (-2 * |z|)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-2 * |z|)])
    linarith
  · have hcosh_le : Real.cosh z ≤ Real.exp |z| := by
      rw [← Real.cosh_abs z, Real.cosh_eq]
      have hexp_le : Real.exp (-|z|) ≤ Real.exp |z| :=
        Real.exp_le_exp.mpr (by linarith [abs_nonneg z])
      linarith
    calc Real.log (Real.cosh z) ≤ Real.log (Real.exp |z|) :=
          Real.log_le_log (Real.cosh_pos z) hcosh_le
      _ = |z| := Real.log_exp |z|

private theorem sub_div_two_le_log_one_add_sub {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    (y₂ - y₁) / 2 ≤ Real.log (1 + y₂) - Real.log (1 + y₁) := by
  let h : ℝ → ℝ := fun y ↦ Real.log (1 + y) - y / 2
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuous_id.div_const 2).continuousOn
    exact (continuous_const.add continuous_id).continuousOn.log fun u hu ↦ by
      change 1 + u ≠ 0
      linarith [hu.1]
  have hd_on : ∀ y ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt h ((1 + y)⁻¹ - 1 / 2) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy_pos : 0 < 1 + y := by linarith [hy.1]
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + y)) y := by
      simpa using ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log hy_pos.ne'
    have hlin : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id y).div_const 2
    exact (hlog.sub hlin).congr_deriv (by rw [one_div])
  have hmono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun y hy ↦ (hd_on y hy).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [(hd_on y hy).deriv]
    rw [interior_Icc] at hy
    have hy_pos : 0 < 1 + y := by linarith [hy.1]
    have hinv : 1 / 2 ≤ (1 + y)⁻¹ := by
      rw [one_div, inv_le_inv₀ two_pos hy_pos]
      linarith [hy.2]
    linarith
  have hle := hmono ⟨hy₁, hy₁₂.trans hy₂⟩ ⟨hy₁.trans hy₁₂, hy₂⟩ hy₁₂
  dsimp only [h] at hle
  linarith


private theorem continuous_tanh_convexComb (a b : ℝ) :
    Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * a + θ * b) :=
  continuous_tanh.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

/-! ### Bounded two-variable comparison characterization via $\Phi$ and $\Psi$ -/

/-- Auxiliary hyperbolic kernel $\Phi(x, y) = (\ln \cosh x - \ln \cosh y) / (x - y)$ for
$x \ne y$ and $\tanh x$ for $x = y$. -/
noncomputable def phi (x y : ℝ) : ℝ :=
  if x = y then Real.tanh x else (Real.log (Real.cosh x) - Real.log (Real.cosh y)) / (x - y)

/-- Auxiliary hyperbolic kernel $\Psi(x, y) = (x \tanh x - y \tanh y) / (x - y)$ for
$x \ne y$ and $\tanh x + x / \cosh^2 x$ for $x = y$. -/
noncomputable def psi (x y : ℝ) : ℝ :=
  if x = y then Real.tanh x + x / Real.cosh x ^ 2
  else (x * Real.tanh x - y * Real.tanh y) / (x - y)

/-- Symmetry $\Phi(x, y) = \Phi(y, x)$. -/
theorem phi_symm (x y : ℝ) : phi x y = phi y x := by
  dsimp only [phi]
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy),
      ← neg_sub (Real.log (Real.cosh y)) (Real.log (Real.cosh x)), ← neg_sub y x, neg_div_neg_eq]

/-- Symmetry $\Psi(x, y) = \Psi(y, x)$. -/
theorem psi_symm (x y : ℝ) : psi x y = psi y x := by
  dsimp only [psi]
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy),
      ← neg_sub (y * Real.tanh y) (x * Real.tanh x), ← neg_sub y x, neg_div_neg_eq]

/-- Oddness $\Phi(-x, -y) = -\Phi(x, y)$. -/
theorem phi_neg_neg (x y : ℝ) : phi (-x) (-y) = -phi x y := by
  dsimp only [phi]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hneg : -x ≠ -y := neg_inj.ne.mpr hxy
    rw [ite_eq_right hneg, ite_eq_right hxy, Real.cosh_neg, Real.cosh_neg]
    have hsub : -x - -y = -(x - y) := by ring
    rw [hsub, div_neg]

/-- Diagonal evaluation $\Phi(x, x) = \tanh x$. -/
theorem phi_self (x : ℝ) : phi x x = Real.tanh x := by
  simp [phi]

/-- Off-diagonal formula for $\Phi(x, y)$ when $x \ne y$. -/
theorem phi_of_ne {x y : ℝ} (hxy : x ≠ y) :
    phi x y = (Real.log (Real.cosh x) - Real.log (Real.cosh y)) / (x - y) := by
  rw [phi, ite_eq_right hxy]

/-- Diagonal evaluation $\Psi(x, x) = \tanh x + x / \cosh^2 x$. -/
theorem psi_self (x : ℝ) : psi x x = Real.tanh x + x / Real.cosh x ^ 2 := by
  simp [psi]

/-- Off-diagonal formula for $\Psi(x, y)$ when $x \ne y$. -/
theorem psi_of_ne {x y : ℝ} (hxy : x ≠ y) :
    psi x y = (x * Real.tanh x - y * Real.tanh y) / (x - y) := by
  rw [psi, ite_eq_right hxy]

/-- Vanishing $\Phi(d, -d) = 0$ on anti-diagonal arguments. -/
theorem phi_neg_eq_zero (d : ℝ) : phi d (-d) = 0 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [phi]
  · have hne : d ≠ -d := by intro h; apply hd0; linarith
    rw [phi_of_ne hne, Real.cosh_neg, sub_self, zero_div]

private noncomputable def fLogCosh (t : ℝ) : ℝ :=
  Real.log (Real.cosh t)

private noncomputable def gXTanh (t : ℝ) : ℝ :=
  t * Real.tanh t

/-- Hyperbolic secant squared $\mathrm{sech}^2(t) = 1 / \cosh^2 t$. -/
noncomputable def sechSq (t : ℝ) : ℝ :=
  1 / Real.cosh t ^ 2

/-- Unfolding formula $\mathrm{sech}^2(t) = 1 / \cosh^2 t$. -/
theorem sechSq_def (t : ℝ) : sechSq t = 1 / Real.cosh t ^ 2 := by rw [sechSq]

/-- Auxiliary kernel $K(t) = 2(1 - t \tanh t)$ appearing in $\Psi - \Phi$ double integrals. -/
noncomputable def kKer (t : ℝ) : ℝ :=
  2 * (1 - t * Real.tanh t)

/-- Unfolding formula $K(t) = 2(1 - t \tanh t)$. -/
theorem kKer_def (t : ℝ) : kKer t = 2 * (1 - t * Real.tanh t) := by rw [kKer]

private theorem hasDerivAt_fLogCosh (t : ℝ) : HasDerivAt fLogCosh (Real.tanh t) t := by
  have hd := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  refine hd.congr_deriv ?_
  exact (Real.tanh_eq_sinh_div_cosh t).symm

private theorem hasDerivAt_gXTanh (t : ℝ) :
    HasDerivAt gXTanh (Real.tanh t + t * sechSq t) t := by
  have hd := (hasDerivAt_id t).mul (hasDerivAt_tanh t)
  refine hd.congr_deriv ?_
  simp [sechSq]

private theorem hasDerivAt_tanh_eq_sechSq (t : ℝ) :
    HasDerivAt Real.tanh (sechSq t) t :=
  hasDerivAt_tanh t

private theorem hasDerivAt_tanh_add_mul_sechSq (t : ℝ) :
    HasDerivAt (fun u ↦ Real.tanh u + u * sechSq u) (kKer t * sechSq t) t := by
  have hsech : HasDerivAt sechSq (-2 * Real.tanh t * sechSq t) t := by
    have hpow : HasDerivAt (fun u ↦ Real.cosh u ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
      have hp := (hasDerivAt_pow 2 (Real.cosh t)).comp t (Real.hasDerivAt_cosh t)
      refine hp.congr_deriv ?_
      ring
    have hinv := hpow.inv (pow_ne_zero 2 (Real.cosh_pos t).ne')
    have heq : sechSq = fun u ↦ (Real.cosh u ^ 2)⁻¹ := by
      ext u; simp [sechSq, one_div]
    rw [heq]
    refine hinv.congr_deriv ?_
    have hcne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh t]
    field_simp
  have hmul := (hasDerivAt_id t).mul hsech
  have htot := (hasDerivAt_tanh_eq_sechSq t).add hmul
  refine htot.congr_deriv ?_
  simp only [id_eq, kKer, sechSq]
  ring

private theorem continuous_sechSq : Continuous sechSq :=
  continuous_const.div (Real.continuous_cosh.pow 2) fun t ↦ pow_ne_zero 2 (Real.cosh_pos t).ne'

private theorem sechSq_pos (t : ℝ) : 0 < sechSq t :=
  div_pos zero_lt_one (pow_pos (Real.cosh_pos t) 2)

private theorem continuous_kKer : Continuous kKer :=
  continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_tanh))

private theorem kKer_even (t : ℝ) : kKer (-t) = kKer t := by
  simp [kKer, Real.tanh_neg]

private theorem kKer_strictAntiOn_Ici : StrictAntiOn kKer (Set.Ici 0) := by
  have hd_on : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt kKer (-2 * (Real.tanh t + t * sechSq t)) t := by
    intro t _
    have hm := (hasDerivAt_const t (2 : ℝ)).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_gXTanh t))
    refine hm.congr_deriv ?_
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_kKer.continuousOn fun t ht ↦ ?_
  rw [(hd_on t ht).deriv]
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := ht
  have hth_pos : 0 < Real.tanh t := by
    rw [← Real.tanh_zero]
    exact strictMono_tanh ht_pos
  have hsech_pos : 0 < sechSq t := sechSq_pos t
  nlinarith

/-- Integral representation $\Phi(x, y) = \int_0^1 \tanh((1 - \theta) y + \theta x)\,d\theta$. -/
theorem phi_eq_integral_tanh (x y : ℝ) :
    phi x y = ∫ θ in (0 : ℝ)..1, Real.tanh ((1 - θ) * y + θ * x) := by
  by_cases hxy : x = y
  · subst hxy
    have hlin : ∀ θ : ℝ, (1 - θ) * x + θ * x = x := fun θ ↦ by ring
    simp_rw [hlin]
    rw [phi_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  · rw [phi_of_ne hxy]
    let g : ℝ → ℝ := fun θ ↦ (1 - θ) * y + θ * x
    have hcont : Continuous fun θ : ℝ ↦ Real.tanh (g θ) :=
      continuous_tanh.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ fLogCosh (g u) / (x - y)) (Real.tanh (g θ)) θ := by
      intro θ _
      have hlin : HasDerivAt g (x - y) θ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * y) (-y) θ := by
          simpa using ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const y
        have h2 : HasDerivAt (fun u : ℝ ↦ u * x) x θ := by
          simpa using (hasDerivAt_id θ).mul_const x
        exact (h1.add h2).congr_deriv (by ring)
      have hc := (hasDerivAt_fLogCosh (g θ)).comp θ hlin
      have hdiv := hc.div_const (x - y)
      refine hdiv.congr_deriv ?_
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    have hg1 : g 1 = x := by simp [g]
    have hg0 : g 0 = y := by simp [g]
    rw [hg1, hg0, fLogCosh, fLogCosh, sub_div]

/-- Integral representation of $\Psi(x, y)$ on $[0, 1]$. -/
theorem psi_eq_integral (x y : ℝ) :
    psi x y = ∫ θ in (0 : ℝ)..1,
      (Real.tanh ((1 - θ) * y + θ * x) +
        ((1 - θ) * y + θ * x) * sechSq ((1 - θ) * y + θ * x)) := by
  by_cases hxy : x = y
  · subst hxy
    have hlin : ∀ θ : ℝ, (1 - θ) * x + θ * x = x := fun θ ↦ by ring
    simp_rw [hlin]
    rw [psi_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, sechSq]
    ring
  · rw [psi_of_ne hxy]
    let g : ℝ → ℝ := fun θ ↦ (1 - θ) * y + θ * x
    have hg_cont : Continuous g :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hcont : Continuous fun θ : ℝ ↦ Real.tanh (g θ) + g θ * sechSq (g θ) :=
      (continuous_tanh.comp hg_cont).add (hg_cont.mul (continuous_sechSq.comp hg_cont))
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ gXTanh (g u) / (x - y))
          (Real.tanh (g θ) + g θ * sechSq (g θ)) θ := by
      intro θ _
      have hlin : HasDerivAt g (x - y) θ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * y) (-y) θ := by
          simpa using ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const y
        have h2 : HasDerivAt (fun u : ℝ ↦ u * x) x θ := by
          simpa using (hasDerivAt_id θ).mul_const x
        exact (h1.add h2).congr_deriv (by ring)
      have hc := (hasDerivAt_gXTanh (g θ)).comp θ hlin
      have hdiv := hc.div_const (x - y)
      refine hdiv.congr_deriv ?_
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    have hg1 : g 1 = x := by simp [g]
    have hg0 : g 0 = y := by simp [g]
    rw [hg1, hg0, gXTanh, gXTanh, sub_div]

/-- Derivative of $u \mapsto \Phi(r u, s u)$ at $u \in \mathbb{R}$. -/
theorem hasDerivAt_phi_scale (r s u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * phi (r * t) (s * t)) (psi (r * u) (s * u)) u := by
  by_cases hrs : r = s
  · subst hrs
    have heq : (fun t : ℝ ↦ t * phi (r * t) (r * t)) = fun t ↦ t * Real.tanh (r * t) := by
      ext t; rw [phi_self]
    rw [heq, psi_self]
    have hlin : HasDerivAt (fun t : ℝ ↦ r * t) r u := by
      simpa using (hasDerivAt_id u).const_mul r
    have hth : HasDerivAt (fun t : ℝ ↦ Real.tanh (r * t)) (1 / Real.cosh (r * u) ^ 2 * r) u :=
      (hasDerivAt_tanh (r * u)).comp u hlin
    have hmul := (hasDerivAt_id u).mul hth
    refine hmul.congr_deriv ?_
    simp only [id_eq]
    ring
  · have hpos : ∀ t : ℝ, t ≠ 0 →
        t * phi (r * t) (s * t) =
          (fLogCosh (r * t) - fLogCosh (s * t)) / (r - s) := by
      intro t ht
      have hne : r * t ≠ s * t := fun h ↦ hrs (mul_right_cancel₀ ht h)
      rw [phi_of_ne hne, fLogCosh, fLogCosh]
      have hsub : r * t - s * t = t * (r - s) := by ring
      rw [hsub]
      have hsub_ne : r - s ≠ 0 := sub_ne_zero.mpr hrs
      field_simp
    by_cases hu0 : u = 0
    · subst hu0
      have hlim : Filter.Tendsto (fun t : ℝ ↦ phi (r * t) (s * t))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hbound : ∀ t : ℝ, |phi (r * t) (s * t)| ≤ max |r| |s| * |t| := by
          intro t
          rw [phi_eq_integral_tanh]
          have hnorm : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
              ‖Real.tanh ((1 - θ) * (s * t) + θ * (r * t))‖ ≤ max |r| |s| * |t| := by
            intro θ hθ
            rw [Set.uIoc_of_le zero_le_one] at hθ
            have hθ0 : 0 ≤ θ := hθ.1.le
            have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
            rw [Real.norm_eq_abs]
            calc |Real.tanh ((1 - θ) * (s * t) + θ * (r * t))|
                ≤ |(1 - θ) * (s * t) + θ * (r * t)| := abs_tanh_le_abs _
              _ ≤ |(1 - θ) * (s * t)| + |θ * (r * t)| := abs_add_le _ _
              _ = (1 - θ) * (|s| * |t|) + θ * (|r| * |t|) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
              _ ≤ (1 - θ) * (max |r| |s| * |t|) + θ * (max |r| |s| * |t|) := by
                  gcongr
                  · exact le_max_right _ _
                  · exact le_max_left _ _
              _ = max |r| |s| * |t| := by ring
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
          simpa [Real.norm_eq_abs] using hi
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h0_bound : Filter.Tendsto (fun t : ℝ ↦ max |r| |s| * |t|)
            (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          have hc : Continuous (fun t : ℝ ↦ max |r| |s| * |t|) :=
            continuous_const.mul continuous_abs
          have h0 : Filter.Tendsto (fun t : ℝ ↦ max |r| |s| * |t|) (nhds 0) (nhds 0) := by
            simpa using hc.tendsto 0
          exact h0.mono_left nhdsWithin_le_nhds
        exact squeeze_zero (fun t ↦ norm_nonneg _) hbound h0_bound
      have hslope : Filter.Tendsto (slope (fun t : ℝ ↦ t * phi (r * t) (s * t)) 0)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        change t ≠ 0 at ht
        rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ ht]
      have hpsi0 : psi (r * 0) (s * 0) = 0 := by simp [psi, Real.tanh_zero]
      rw [hpsi0]
      exact hasDerivAt_iff_tendsto_slope.mpr hslope
    · have hlin_r : HasDerivAt (fun t : ℝ ↦ r * t) r u := by
        simpa using (hasDerivAt_id u).const_mul r
      have hlin_s : HasDerivAt (fun t : ℝ ↦ s * t) s u := by
        simpa using (hasDerivAt_id u).const_mul s
      have hdr := (hasDerivAt_fLogCosh (r * u)).comp u hlin_r
      have hds := (hasDerivAt_fLogCosh (s * u)).comp u hlin_s
      have hdiv := (hdr.sub hds).div_const (r - s)
      have hev : (fun t : ℝ ↦ (fLogCosh (r * t) - fLogCosh (s * t)) / (r - s)) =ᶠ[nhds u]
          fun t : ℝ ↦ t * phi (r * t) (s * t) := by
        filter_upwards [eventually_ne_nhds hu0] with t ht
        exact (hpos t ht).symm
      have hres := hdiv.congr_of_eventuallyEq hev.symm
      refine hres.congr_deriv ?_
      have hne : r * u ≠ s * u := fun h ↦ hrs (mul_right_cancel₀ hu0 h)
      rw [psi_of_ne hne]
      have hsub : r * u - s * u = u * (r - s) := by ring
      have hsub_ne : r - s ≠ 0 := sub_ne_zero.mpr hrs
      have hune : u ≠ 0 := hu0
      rw [hsub]
      field_simp

/-- Derivative of $u \mapsto \Phi(r u, s u)$ at $u > 0$. -/
theorem hasDerivAt_phi_scale_only {r s u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ phi (r * t) (s * t))
      ((psi (r * u) (s * u) - phi (r * u) (s * u)) / u) u := by
  have heq : (fun t : ℝ ↦ (t * phi (r * t) (s * t)) / t) =ᶠ[nhds u]
      fun t : ℝ ↦ phi (r * t) (s * t) := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    change 0 < t at ht
    rw [mul_div_cancel_left₀ _ ht.ne']
  have hd := (hasDerivAt_phi_scale r s u).div (hasDerivAt_id u) hu.ne'
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hune : u ≠ 0 := hu.ne'
  simp only [id_eq]
  field_simp

/-- Small-$u$ asymptotic $\Phi(r u, s u) / u \to (r + s) / 2$ as $u \to 0^+$. -/
theorem tendsto_phi_scale_div_zero (r s : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ phi (r * u) (s * u) / u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((r + s) / 2)) := by
  have hres : Filter.Tendsto
      (fun u : ℝ ↦ (phi (r * u) (s * u) - ((r + s) / 2) * u) / u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbound : ∀ u ∈ Set.Ioi (0 : ℝ),
        ‖(phi (r * u) (s * u) - ((r + s) / 2) * u) / u‖ ≤ (max |r| |s|) ^ 3 * |u| ^ 2 := by
      intro u hu
      change 0 < u at hu
      let M : ℝ := max |r| |s|
      have hphi : phi (r * u) (s * u) - ((r + s) / 2) * u =
          ∫ θ in (0 : ℝ)..1,
            (Real.tanh (((1 - θ) * s + θ * r) * u) - ((1 - θ) * s + θ * r) * u) := by
        rw [phi_eq_integral_tanh]
        have hlin_int : ((r + s) / 2) * u =
            ∫ θ in (0 : ℝ)..1, (((1 - θ) * s + θ * r) * u) := by
          have hd_lin : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun t : ℝ ↦ ((t - t ^ 2 / 2) * s + (t ^ 2 / 2) * r) * u)
                (((1 - θ) * s + θ * r) * u) θ := by
            intro θ _
            have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - θ) θ := by
              have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) θ θ := by
                convert (hasDerivAt_pow 2 θ).div_const 2 using 1; ring
              exact (hasDerivAt_id θ).sub hp
            have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) θ θ := by
              convert (hasDerivAt_pow 2 θ).div_const 2 using 1; ring
            have htot := ((h1.mul_const s).add (h2.mul_const r)).mul_const u
            exact htot.congr_deriv (by ring)
          have hcont : Continuous fun θ : ℝ ↦ ((1 - θ) * s + θ * r) * u :=
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).mul continuous_const
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_lin (hcont.intervalIntegrable 0 1)]
          ring
        rw [hlin_int, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          ring_nf
        · have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * (s * u) + θ * (r * u)) :=
            continuous_tanh.comp
              (((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const))
          exact hcont.intervalIntegrable 0 1
        · have hcont : Continuous fun θ : ℝ ↦ ((1 - θ) * s + θ * r) * u :=
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).mul continuous_const
          exact hcont.intervalIntegrable 0 1
      rw [Real.norm_eq_abs, abs_div, hphi]
      have hconst : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
          ‖Real.tanh (((1 - θ) * s + θ * r) * u) - ((1 - θ) * s + θ * r) * u‖ ≤
            M ^ 3 * |u| ^ 3 := by
        intro θ hθ
        rw [Set.uIoc_of_le zero_le_one] at hθ
        have hθ0 : 0 ≤ θ := hθ.1.le
        have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
        have harg : |((1 - θ) * s + θ * r) * u| ≤ M * |u| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg u)
          calc |(1 - θ) * s + θ * r|
              ≤ |(1 - θ) * s| + |θ * r| := abs_add_le _ _
            _ = (1 - θ) * |s| + θ * |r| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
            _ ≤ (1 - θ) * M + θ * M := by
                gcongr
                · exact le_max_right _ _
                · exact le_max_left _ _
            _ = M := by ring
        rw [Real.norm_eq_abs]
        calc |Real.tanh (((1 - θ) * s + θ * r) * u) - ((1 - θ) * s + θ * r) * u|
            ≤ |((1 - θ) * s + θ * r) * u| ^ 3 := abs_tanh_sub_self_le_cube _
          _ ≤ (M * |u|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) harg 3
          _ = M ^ 3 * |u| ^ 3 := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hconst
      simp only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hint
      rw [div_le_iff₀ (abs_pos.mpr hu.ne')]
      calc |∫ θ in (0 : ℝ)..1,
              (Real.tanh (((1 - θ) * s + θ * r) * u) - ((1 - θ) * s + θ * r) * u)|
          ≤ M ^ 3 * |u| ^ 3 := hint
        _ = M ^ 3 * |u| ^ 2 * |u| := by ring
    have hlim0 : Filter.Tendsto (fun u : ℝ ↦ (max |r| |s|) ^ 3 * |u| ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun u : ℝ ↦ (max |r| |s|) ^ 3 * |u| ^ 2) :=
        continuous_const.mul (continuous_abs.pow 2)
      have h0 : Filter.Tendsto (fun u : ℝ ↦ (max |r| |s|) ^ 3 * |u| ^ 2) (nhds 0) (nhds 0) := by
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hnorm0 : Filter.Tendsto
        (fun u : ℝ ↦ ‖(phi (r * u) (s * u) - ((r + s) / 2) * u) / u‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (Filter.Eventually.of_forall fun u ↦ norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hbound u hu
    rwa [← tendsto_zero_iff_norm_tendsto_zero] at hnorm0
  have hcomb := hres.add (tendsto_const_nhds (x := (r + s) / 2))
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  have hune : u ≠ 0 := hu.ne'
  change (phi (r * u) (s * u) - (r + s) / 2 * u) / u + (r + s) / 2 = phi (r * u) (s * u) / u
  field_simp
  ring

/-- Logarithmic evaluation $\ln G_{p,q}^{[2]}(e^{-u}, e^u) = u \Phi(p u, q u)$. -/
theorem giniMean_two_exp_neg_pos (p q u : ℝ) :
    Real.log (giniMean 2 p q ![Real.exp (-u), Real.exp u]) = u * phi (p * u) (q * u) := by
  by_cases hpq : p = q
  · subst hpq
    rw [giniMean_eq_self, Real.log_exp, phi_self]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Real.exp_mul, Real.log_exp]
    have hnum :
        Real.exp ((-u) * p) * (-u) + Real.exp (u * p) * u =
          2 * u * Real.sinh (p * u) := by
      rw [Real.sinh_eq]
      have h1 : (-u) * p = -(p * u) := by ring
      have h2 : u * p = p * u := by ring
      rw [h1, h2]
      ring
    have hden : Real.exp ((-u) * p) + Real.exp (u * p) = 2 * Real.cosh (p * u) := by
      rw [Real.cosh_eq]
      have h1 : (-u) * p = -(p * u) := by ring
      have h2 : u * p = p * u := by ring
      rw [h1, h2]
      ring
    rw [hnum, hden, Real.tanh_eq_sinh_div_cosh]
    have hcne : Real.cosh (p * u) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp
  · rw [giniMean_of_ne hpq]
    have hsum_p : (∑ i : Fin 2, ![Real.exp (-u), Real.exp u] i ^ p) = 2 * Real.cosh (p * u) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.exp_mul]
      rw [Real.cosh_eq]
      have h1 : (-u) * p = -(p * u) := by ring
      have h2 : u * p = p * u := by ring
      rw [h1, h2]
      ring
    have hsum_q : (∑ i : Fin 2, ![Real.exp (-u), Real.exp u] i ^ q) = 2 * Real.cosh (q * u) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.exp_mul]
      rw [Real.cosh_eq]
      have h1 : (-u) * q = -(q * u) := by ring
      have h2 : u * q = q * u := by ring
      rw [h1, h2]
      ring
    rw [hsum_p, hsum_q, mul_div_mul_left _ _ two_ne_zero]
    have hdiv_pos : 0 < Real.cosh (p * u) / Real.cosh (q * u) :=
      div_pos (Real.cosh_pos _) (Real.cosh_pos _)
    rw [Real.log_rpow hdiv_pos, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
    by_cases hu0 : u = 0
    · subst hu0; simp [phi]
    · have hne : p * u ≠ q * u := fun h ↦ hpq (mul_right_cancel₀ hu0 h)
      rw [phi_of_ne hne]
      have hsub : p * u - q * u = u * (p - q) := by ring
      have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hpq
      rw [hsub]
      field_simp


end Papers.arxiv_2408_07658
