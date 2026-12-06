module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section4RiemannPotential
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 4 (Part II): Explicit Robin Heat Kernel and Theorem 4.1 Vanishing-Viscosity Convergence

This module completes Section 4 (`main.tex`, lines 839–1056) of K. D. Joseph and P. A. Dinesh
(`arXiv:2408.08748`) from first principles using `ProbabilityTheory.gaussianQ` and
`ProbabilityTheory.millsRatio`:

1. **Exact Robin heat-equation solution `riemannRobinHeatSol` (Eq. (3.18), lines 739–759,
   850–860)**:
   - Solves `∂_t w^ε = ε ∂_{xx} w^ε` classically on `quarterPlane` for every `ε > 0`.
   - Satisfies the exact Robin boundary condition `2 ε w^ε_x(0, t) + \bar{u}_b w^ε(0, t) = 0` for
     every `t > 0`, and initial limit `lim_{t → 0^+} w^ε(x, t) = exp(-\bar{u}_0 x / (2 ε))` for
     every `x > 0` (`riemannRobinHeatSol_tendsto_initial`).
   - Strictly positive (`0 < w^ε(x, t)`) and satisfies the exact convex-combination representation
     `hopfColeVelocity ε w^ε x t ∈ [min \bar{u}_0 \bar{u}_b, max \bar{u}_0 \bar{u}_b]` for ALL
     `x ≥ 0, t > 0, ε > 0` via strict monotonicity of `u ↦ (u - ξ) * millsRatio u` (`ξ ≥ 0`).
2. **Theorem 4.1 (`theorem_4_1_riemann_vanishing_viscosity`, `main.tex`, lines 850–911)**:
   For all constant Riemann states `(u_0, σ_0)` and `(u_b, σ_b)` on the `c`-level set of the `j`-th
   Riemann invariant:
   - `(u^ε, σ^ε)` defined by (3.18) solves the parabolic elastodynamics system (3.1) with exact
     initial and boundary traces (`riemannViscous_parabolic_and_boundary`,
     `riemannViscous_initial_trace`).
   - As `ε → 0^+`, `u^ε(x, t) → variationalVelocity(x, t)` and `σ^ε(x, t) → variationalStress(x, t)`
     pointwise at every non-shock point of `quarterPlane` (hence almost everywhere on
     `quarterPlane`), and in the sense of distributions against every compactly supported continuous
     test function on `quarterPlane`.
   - The limit `(u, σ)` satisfies the repaired explicit formulas of Cases 1–6 (plus Case 7), solves
     system (1.1) weakly on `quarterPlane`, and satisfies the initial condition (1.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

/-! ### 4.4 Shifted Mills'-ratio monotonicity and second-order asymptotics -/

/-- For every `ξ ≥ 0`, the shifted product `u ↦ (u - ξ) * millsRatio u` has strictly positive
derivative `(u^2 + 1) * millsRatio u - u + ξ * (1 - u * millsRatio u) > 0` everywhere on `ℝ`, hence
is strictly increasing on `ℝ`. -/
theorem strictMono_sub_mul_millsRatio {ξ : ℝ} (hξ : 0 ≤ ξ) :
    StrictMono (fun u : ℝ ↦ (u - ξ) * millsRatio u) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ (z - ξ) * millsRatio z)
      (((u ^ 2 + 1) * millsRatio u - u) + ξ * (1 - u * millsRatio u)) u := by
    intro u
    have h1 : HasDerivAt (fun z : ℝ ↦ z - ξ) 1 u := (hasDerivAt_id' u).sub_const ξ
    convert h1.fun_mul (hasDerivAt_millsRatio u) using 1
    ring
  refine strictMono_of_hasDerivAt_pos hd (fun u ↦ ?_)
  have hterm1 : 0 < (u ^ 2 + 1) * millsRatio u - u := by
    have hlt := div_add_one_lt_millsRatio u
    have hden : 0 < u ^ 2 + 1 := by positivity
    have hm := (div_lt_iff₀ hden).mp hlt
    linarith
  have hterm2 : 0 ≤ ξ * (1 - u * millsRatio u) :=
    mul_nonneg hξ (sub_nonneg.mpr (mul_millsRatio_lt_one u).le)
  linarith

/-- Second-order rational upper bound `millsRatio z < (z^2 + 2) / (z * (z^2 + 3))` for all `z > 0`,
proved via `d/dz [((z^2 + 2) / (z^3 + 3 z)) φ(z) - Q(z)] = -6 φ(z) / (z^3 + 3 z)^2 < 0`. -/
theorem millsRatio_lt_cubic_rational {z : ℝ} (hz : 0 < z) :
    millsRatio z < (z ^ 2 + 2) / (z * (z ^ 2 + 3)) := by
  let r : ℝ → ℝ := fun u ↦ (u ^ 2 + 2) / (u ^ 3 + 3 * u)
  let h : ℝ → ℝ := fun u ↦ r u * gaussianPDFReal 0 1 u - gaussianQ u
  have hden_pos : ∀ {u : ℝ}, 0 < u → 0 < u ^ 3 + 3 * u := fun hu ↦ by positivity
  have hr_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt r
      ((-u ^ 4 - 3 * u ^ 2 - 6) / (u ^ 3 + 3 * u) ^ 2) u := by
    intro u hu
    have hnum : HasDerivAt (fun w : ℝ ↦ w ^ 2 + 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 2
    have hden : HasDerivAt (fun w : ℝ ↦ w ^ 3 + 3 * w)
        (3 * u ^ 2 + 3) u := by
      have hp3 : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * u ^ 2) u := by
        simpa using hasDerivAt_pow 3 u
      have hp1 : HasDerivAt (fun w : ℝ ↦ 3 * w) 3 u := by
        simpa using (hasDerivAt_id' u).const_mul 3
      exact hp3.fun_add hp1
    convert hnum.fun_div hden (hden_pos hu).ne' using 1
    ring
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h
      (-6 / (u ^ 3 + 3 * u) ^ 2 * gaussianPDFReal 0 1 u) u := by
    intro u hu
    rw [mem_Ioi] at hu
    have hd :=
      ((hr_deriv hu).fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u)).fun_sub
      (hasDerivAt_gaussianQ u)
    refine hd.congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]
    have hne : u ^ 3 + 3 * u ≠ 0 := (hden_pos hu).ne'
    dsimp only [r]
    field_simp [hne, hu.ne', (by positivity : u ^ 2 + 3 ≠ 0)]
    ring
  -- `u ↦ -h u` is strictly increasing on `(0, ∞)` and tends to `0` at `+∞`
  have hcont_neg : ContinuousOn (fun u ↦ -h u) (Ici z) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hz hu
    exact ((hh_deriv u hu_pos).fun_neg).continuousAt.continuousWithinAt
  have hmono_neg : StrictMonoOn (fun u ↦ -h u) (Ici z) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici z) hcont_neg (fun u hu ↦ ?_)
    rw [interior_Ici, mem_Ioi] at hu
    have hu_pos : 0 < u := lt_trans hz hu
    rw [((hh_deriv u hu_pos).fun_neg).deriv]
    have hφ : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
    have hden2 : 0 < (u ^ 3 + 3 * u) ^ 2 := pow_pos (hden_pos hu_pos) 2
    have hneg : -6 / (u ^ 3 + 3 * u) ^ 2 * gaussianPDFReal 0 1 u < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hden2) hφ
    linarith
  have htendsto_zero : Tendsto (fun u ↦ -h u) atTop (𝓝 0) := by
    have h_inv_lim : Tendsto (fun u : ℝ ↦ 1 / u) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    exact (by
      have hr0 : Tendsto r atTop (𝓝 0) := by
        refine squeeze_zero' (eventually_gt_atTop (1 : ℝ) |>.mono fun u _ ↦ by
          dsimp only [r]; positivity)
          (eventually_gt_atTop (1 : ℝ) |>.mono fun u hu ↦ by
            dsimp only [r]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith) h_inv_lim
      have hφ_bdd : ∀ᶠ u : ℝ in atTop, ‖gaussianPDFReal 0 1 u‖ ≤ 1 := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 u),
          TauCeti.Probability.gaussianPDFReal_zero_one]
        have hexp : Real.exp (-(u ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
        have hsp : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]))
        nlinarith [Real.exp_pos (-(u ^ 2 / 2))]
      have hprod0 : Tendsto (fun u ↦ r u * gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (hφ_bdd.mono fun u hu ↦ ?_)
          (by simpa only [norm_zero] using hr0.norm)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hu
      simpa [h] using (hprod0.sub tendsto_gaussianQ_atTop).neg)
  have hlt_step : -h z < -h (z + 1) :=
    hmono_neg self_mem_Ici (mem_Ici.mpr (by linarith)) (lt_add_one z)
  have hle_zero : -h (z + 1) ≤ 0 :=
    ge_of_tendsto htendsto_zero (eventually_atTop.mpr ⟨z + 1, fun u hu ↦
      hmono_neg.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hu⟩)
  have hhz_pos : 0 < h z := by linarith
  dsimp only [h, r] at hhz_pos
  have hφ_pos : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  rw [millsRatio_def, div_lt_iff₀ hφ_pos]
  have heq_den : z * (z ^ 2 + 3) = z ^ 3 + 3 * z := by ring
  rw [heq_den]
  linarith

/-- Second-order asymptotic `z^2 * (1 - z * millsRatio z) → 1` as `z → +∞`. -/
theorem tendsto_sq_mul_one_sub_mul_millsRatio_atTop :
    Tendsto (fun z : ℝ ↦ z ^ 2 * (1 - z * millsRatio z)) atTop (𝓝 1) := by
  have hlo_lim : Tendsto (fun z : ℝ ↦ z ^ 2 / (z ^ 2 + 3)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ ↦ 1 - 3 / (z ^ 2 + 3)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 3 (tendsto_pow_atTop (by norm_num))))
    rw [sub_zero] at h1
    refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun z _ ↦ ?_)
    have hne : z ^ 2 + 3 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hhi_lim : Tendsto (fun z : ℝ ↦ z ^ 2 / (z ^ 2 + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ ↦ 1 - 1 / (z ^ 2 + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop (by norm_num))))
    rw [sub_zero] at h1
    refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun z _ ↦ ?_)
    have hne : z ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (eventually_gt_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_)
  · have hub := millsRatio_lt_cubic_rational hz
    have hmul : z * millsRatio z < (z ^ 2 + 2) / (z ^ 2 + 3) := by
      have h1 := mul_lt_mul_of_pos_left hub hz
      have h2 : z * ((z ^ 2 + 2) / (z * (z ^ 2 + 3))) = (z ^ 2 + 2) / (z ^ 2 + 3) := by
        field_simp [hz.ne', (by positivity : z ^ 2 + 3 ≠ 0)]
      rwa [h2] at h1
    have hsub : 1 / (z ^ 2 + 3) < 1 - z * millsRatio z := by
      have hone : 1 - (z ^ 2 + 2) / (z ^ 2 + 3) = 1 / (z ^ 2 + 3) := by
        field_simp [(by positivity : z ^ 2 + 3 ≠ 0)]; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hsub.le (sq_nonneg z)
    rwa [mul_one_div] at hm
  · have hlb := div_add_one_lt_millsRatio z
    have hmul : z ^ 2 / (z ^ 2 + 1) < z * millsRatio z := by
      have h1 := mul_lt_mul_of_pos_left hlb hz
      rwa [← mul_div_assoc, ← sq] at h1
    have hsub : 1 - z * millsRatio z < 1 / (z ^ 2 + 1) := by
      have hone : 1 - z ^ 2 / (z ^ 2 + 1) = 1 / (z ^ 2 + 1) := by
        field_simp [(by positivity : z ^ 2 + 1 ≠ 0)]; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hsub.le (sq_nonneg z)
    rwa [mul_one_div] at hm

/-! ### 4.5 Explicit Robin heat-equation building blocks and exact PDE / boundary identities -/

/-- Fundamental Gaussian heat kernel `G_ε(x, t) = (4 π ε t)^{-1/2} exp(-x^2 / (4 ε t))`. -/
@[expose] def riemannHeatKernel (ε x t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-x ^ 2 / (4 * ε * t))

theorem riemannHeatKernel_def (ε x t : ℝ) :
    riemannHeatKernel ε x t =
      (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-x ^ 2 / (4 * ε * t)) :=
  rfl

/-- Exponential-Gaussian mode `E_ε(α, x, t) = exp(-(α x - α^2 t / 2) / (2 ε)) Q((α t - x) /
√(2 ε t))`. -/
@[expose] def riemannHeatMode (ε α x t : ℝ) : ℝ :=
  Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
    gaussianQ ((α * t - x) / Real.sqrt (2 * ε * t))

theorem riemannHeatMode_def (ε α x t : ℝ) :
    riemannHeatMode ε α x t =
      Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
        gaussianQ ((α * t - x) / Real.sqrt (2 * ε * t)) :=
  rfl

/-- Closed-form positive Robin heat solution `w^ε(x, t)` (`main.tex`, lines 740–750) for constant
Riemann parameters `α = \bar{u}_0` and `β = \bar{u}_b`, covering both `α + β ≠ 0` and the resonant
case `α + β = 0`. -/
@[expose] def riemannRobinHeatSol (ε α β x t : ℝ) : ℝ :=
  if α + β ≠ 0 then
    riemannHeatMode ε α x t +
      ((α - β) / (α + β)) * riemannHeatMode ε α (-x) t +
      (2 * β / (α + β)) * riemannHeatMode ε (-β) (-x) t
  else
    riemannHeatMode ε (-β) x t +
      (1 + β * (β * t - x) / ε) * riemannHeatMode ε (-β) (-x) t +
      2 * β * t * riemannHeatKernel ε x t

theorem riemannRobinHeatSol_def (ε α β x t : ℝ) :
    riemannRobinHeatSol ε α β x t =
      if α + β ≠ 0 then
        riemannHeatMode ε α x t +
          ((α - β) / (α + β)) * riemannHeatMode ε α (-x) t +
          (2 * β / (α + β)) * riemannHeatMode ε (-β) (-x) t
      else
        riemannHeatMode ε (-β) x t +
          (1 + β * (β * t - x) / ε) * riemannHeatMode ε (-β) (-x) t +
          2 * β * t * riemannHeatKernel ε x t :=
  rfl

/-- Viscous velocity `u^ε(x, t)` defined from `riemannRobinHeatSol` via (3.18)
(`main.tex`, lines 755, 851). -/
@[expose] def riemannViscousVelocity (ε k : ℝ) (j : ℕ) (u₀_val u_b_val x t : ℝ) : ℝ :=
  viscousLevelSetVelocity ε k j
    (riemannRobinHeatSol ε (shiftedBurgersVel k j u₀_val) (shiftedBurgersVel k j u_b_val)) x t

theorem riemannViscousVelocity_def (ε k : ℝ) (j : ℕ) (u₀_val u_b_val x t : ℝ) :
    riemannViscousVelocity ε k j u₀_val u_b_val x t =
      viscousLevelSetVelocity ε k j
        (riemannRobinHeatSol ε (shiftedBurgersVel k j u₀_val) (shiftedBurgersVel k j u_b_val))
        x t :=
  rfl

/-- Viscous stress `σ^ε(x, t)` defined from `riemannRobinHeatSol` via (3.18)
(`main.tex`, lines 756, 851). -/
@[expose] def riemannViscousStress (ε k c : ℝ) (j : ℕ) (u₀_val u_b_val x t : ℝ) : ℝ :=
  viscousLevelSetStress ε k c j
    (riemannRobinHeatSol ε (shiftedBurgersVel k j u₀_val) (shiftedBurgersVel k j u_b_val)) x t

theorem riemannHeatKernel_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    0 < riemannHeatKernel ε x t := by
  unfold riemannHeatKernel
  have hrad : 0 < 4 * Real.pi * ε * t := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hrad)) (Real.exp_pos _)

theorem riemannHeatKernel_neg_x (ε x t : ℝ) :
    riemannHeatKernel ε (-x) t = riemannHeatKernel ε x t := by
  unfold riemannHeatKernel
  rw [neg_sq]

/-- Key algebraic factorization:
`exp(-(α x - α^2 t / 2) / (2 ε)) * φ((α t - x) / √(2 ε t)) / √(2 ε t) = riemannHeatKernel ε x t`,
independent of `α`! -/
theorem exp_mul_gaussianPDFReal_div_sqrt_eq_heatKernel {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (α x : ℝ) :
    Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
      gaussianPDFReal 0 1 ((α * t - x) / Real.sqrt (2 * ε * t)) / Real.sqrt (2 * ε * t) =
      riemannHeatKernel ε x t := by
  set σ := Real.sqrt (2 * ε * t)
  have h2εt : 0 < 2 * ε * t := by positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h2εt
  have hσ_sq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt h2εt.le
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  unfold riemannHeatKernel
  have hexp_eq : -(α * x - α ^ 2 * t / 2) / (2 * ε) + -(((α * t - x) / σ) ^ 2 / 2) =
      -x ^ 2 / (4 * ε * t) := by
    rw [div_pow, hσ_sq]
    field_simp [hε.ne', ht.ne']
    ring
  have hsqrt_eq : Real.sqrt (2 * Real.pi) * σ = Real.sqrt (4 * Real.pi * ε * t) := by
    dsimp only [σ]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  calc
    Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((α * t - x) / σ) ^ 2 / 2))) / σ
        = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
          (Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
            Real.exp (-(((α * t - x) / σ) ^ 2 / 2))) := by
          rw [mul_inv_rev]
          ring
    _ = (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-x ^ 2 / (4 * ε * t)) := by
          rw [hsqrt_eq, ← Real.exp_add, hexp_eq]

/-- Factorization `riemannHeatMode ε α x t = √(2 ε t) * riemannHeatKernel ε x t *
millsRatio ((α t - x) / √(2 ε t))`. -/
theorem riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (α x : ℝ) :
    riemannHeatMode ε α x t =
      Real.sqrt (2 * ε * t) * riemannHeatKernel ε x t *
        millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) := by
  have hσ_ne : Real.sqrt (2 * ε * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold riemannHeatMode
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  calc
    Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
        (millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) *
          gaussianPDFReal 0 1 ((α * t - x) / Real.sqrt (2 * ε * t)))
        = (Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
            gaussianPDFReal 0 1 ((α * t - x) / Real.sqrt (2 * ε * t)) /
              Real.sqrt (2 * ε * t) * Real.sqrt (2 * ε * t)) *
            millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) := by
          rw [div_mul_cancel₀ _ hσ_ne]; ring
    _ = Real.sqrt (2 * ε * t) * riemannHeatKernel ε x t *
          millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) := by
          rw [exp_mul_gaussianPDFReal_div_sqrt_eq_heatKernel hε ht α x]; ring

/-- Spatial derivative `∂_x E_ε(α, x, t) = -(α / (2 ε)) E_ε(α, x, t) + G_ε(x, t)` and reflected
spatial derivative `∂_x (E_ε(α, -x, t)) = (α / (2 ε)) E_ε(α, -x, t) - G_ε(x, t)`. -/
theorem hasDerivAt_riemannHeatMode_x {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (α x : ℝ) :
    HasDerivAt (fun z ↦ riemannHeatMode ε α z t)
      (-(α / (2 * ε)) * riemannHeatMode ε α x t + riemannHeatKernel ε x t) x ∧
    HasDerivAt (fun z ↦ riemannHeatMode ε α (-z) t)
      ((α / (2 * ε)) * riemannHeatMode ε α (-x) t - riemannHeatKernel ε x t) x := by
  set σ := Real.sqrt (2 * ε * t)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd_fwd : ∀ y : ℝ, HasDerivAt (fun z ↦ riemannHeatMode ε α z t)
      (-(α / (2 * ε)) * riemannHeatMode ε α y t + riemannHeatKernel ε y t) y := by
    intro y
    unfold riemannHeatMode
    have hexp_in : HasDerivAt (fun z : ℝ ↦ -(α * z - α ^ 2 * t / 2) / (2 * ε))
        (-(α / (2 * ε))) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ α * z - α ^ 2 * t / 2) α y := by
        simpa using ((hasDerivAt_id' y).const_mul α).sub_const (α ^ 2 * t / 2)
      convert h1.neg.div_const (2 * ε) using 1
      ring
    have hexp := hexp_in.exp
    have hq_in : HasDerivAt (fun z : ℝ ↦ (α * t - z) / σ) (-σ⁻¹) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ α * t - z) (-1) y := (hasDerivAt_id' y).const_sub (α * t)
      convert h1.div_const σ using 1
      ring
    have hq : HasDerivAt (fun z : ℝ ↦ gaussianQ ((α * t - z) / σ))
        (-gaussianPDFReal 0 1 ((α * t - y) / σ) * (-σ⁻¹)) y := by
      simpa [Function.comp_def] using (hasDerivAt_gaussianQ ((α * t - y) / σ)).comp y hq_in
    refine (hexp.fun_mul hq).congr_deriv ?_
    have hk := exp_mul_gaussianPDFReal_div_sqrt_eq_heatKernel hε ht α y
    dsimp only [σ] at hk ⊢
    rw [← hk]
    field_simp [hσ_ne]
  refine ⟨hd_fwd x, ?_⟩
  have href := (hd_fwd (-x)).comp x (hasDerivAt_id' x).neg
  refine (by simpa [Function.comp_def] using href : HasDerivAt _ _ x).congr_deriv ?_
  rw [riemannHeatKernel_neg_x]
  ring

/-- Spatial and temporal derivatives of `riemannHeatKernel`:
`∂_x G = -(x / (2 ε t)) G`, `∂_{xx} G = ((x^2 - 2 ε t) / (4 ε^2 t^2)) G`, `∂_t G = ε ∂_{xx} G`. -/
theorem hasDerivAt_riemannHeatKernel_all {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ riemannHeatKernel ε z t)
      (-(x / (2 * ε * t)) * riemannHeatKernel ε x t) x ∧
    HasDerivAt (fun z ↦ deriv (fun w ↦ riemannHeatKernel ε w t) z)
      (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * riemannHeatKernel ε x t) x ∧
    HasDerivAt (fun s ↦ riemannHeatKernel ε x s)
      (ε * (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * riemannHeatKernel ε x t)) t := by
  have hd_x : ∀ y : ℝ, HasDerivAt (fun z ↦ riemannHeatKernel ε z t)
      (-(y / (2 * ε * t)) * riemannHeatKernel ε y t) y := by
    intro y
    unfold riemannHeatKernel
    have hin : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (4 * ε * t)) (-(y / (2 * ε * t))) y := by
      have hp2 := (hasDerivAt_pow 2 y).neg.div_const (4 * ε * t)
      convert hp2 using 1
      field_simp [hε.ne', ht.ne']
      ring
    convert hin.exp.const_mul (Real.sqrt (4 * Real.pi * ε * t))⁻¹ using 1
    ring
  have hd_xx : HasDerivAt (fun z ↦ deriv (fun w ↦ riemannHeatKernel ε w t) z)
      (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * riemannHeatKernel ε x t) x := by
    have heq : (fun z ↦ deriv (fun w ↦ riemannHeatKernel ε w t) z) =
        fun z ↦ -(z / (2 * ε * t)) * riemannHeatKernel ε z t :=
      funext (fun z ↦ (hd_x z).deriv)
    rw [heq]
    have hlin : HasDerivAt (fun z : ℝ ↦ -(z / (2 * ε * t))) (-(1 / (2 * ε * t))) x := by
      convert ((hasDerivAt_id' x).div_const (2 * ε * t)).fun_neg using 1
    refine (hlin.fun_mul (hd_x x)).congr_deriv ?_
    field_simp [hε.ne', ht.ne']
    ring
  -- Time derivative at `t > 0`
  have hd_t : HasDerivAt (fun s ↦ riemannHeatKernel ε x s)
      (ε * (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * riemannHeatKernel ε x t)) t := by
    unfold riemannHeatKernel
    have hrad_pos : 0 < 4 * Real.pi * ε * t := by positivity
    have hrad_d : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * ε * s) (4 * Real.pi * ε) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi * ε)
    have hsqrt_d := hrad_d.sqrt hrad_pos.ne'
    have hinv_d : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * ε * s))⁻¹)
        (-(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * ε * t))⁻¹) t := by
      have hc := (hasDerivAt_inv (Real.sqrt_pos.mpr hrad_pos).ne').comp t hsqrt_d
      refine (by simpa [Function.comp_def] using hc : HasDerivAt _ _ t).congr_deriv ?_
      have hsq : Real.sqrt (4 * Real.pi * ε * t) ^ 2 = 4 * Real.pi * ε * t :=
        Real.sq_sqrt hrad_pos.le
      have hs_ne : Real.sqrt (4 * Real.pi * ε * t) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      rw [hsq]
      field_simp [hs_ne, hrad_pos.ne', ht.ne', Real.pi_pos.ne', hε.ne']
    have hexp_in : HasDerivAt (fun s : ℝ ↦ -x ^ 2 / (4 * ε) * s⁻¹)
        (x ^ 2 / (4 * ε * t ^ 2)) t := by
      have hm := (hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / (4 * ε))
      convert hm using 1
      field_simp [hε.ne', ht.ne']
    have hexp_fun : (fun s : ℝ ↦ -x ^ 2 / (4 * ε) * s⁻¹) = fun s : ℝ ↦ -x ^ 2 / (4 * ε * s) := by
      ext s; ring
    rw [hexp_fun] at hexp_in
    refine (hinv_d.fun_mul hexp_in.exp).congr_deriv ?_
    field_simp [hε.ne', ht.ne']
    ring
  exact ⟨hd_x x, hd_xx, hd_t⟩

/-- `riemannHeatMode ε α` and its reflection `x ↦ riemannHeatMode ε α (-x) t` solve the linear heat
equation `w_t = ε w_{xx}` for all `ε > 0, t > 0, α, x ∈ ℝ`. -/
theorem riemannHeatMode_heat_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (α x : ℝ) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ riemannHeatMode ε α w t) z)
      ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α x t -
        (α / (2 * ε) + x / (2 * ε * t)) * riemannHeatKernel ε x t) x ∧
    HasDerivAt (fun s ↦ riemannHeatMode ε α x s)
      (ε * ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α x t -
        (α / (2 * ε) + x / (2 * ε * t)) * riemannHeatKernel ε x t)) t ∧
    HasDerivAt (fun z ↦ deriv (fun w ↦ riemannHeatMode ε α (-w) t) z)
      ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * riemannHeatKernel ε x t) x ∧
    HasDerivAt (fun s ↦ riemannHeatMode ε α (-x) s)
      (ε * ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * riemannHeatKernel ε x t)) t := by
  have hd_xx_all : ∀ y : ℝ, HasDerivAt (fun z ↦ deriv (fun w ↦ riemannHeatMode ε α w t) z)
      ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α y t -
        (α / (2 * ε) + y / (2 * ε * t)) * riemannHeatKernel ε y t) y := by
    intro y
    have heq : (fun z ↦ deriv (fun w ↦ riemannHeatMode ε α w t) z) =
        fun z ↦ -(α / (2 * ε)) * riemannHeatMode ε α z t + riemannHeatKernel ε z t :=
      funext (fun z ↦ (hasDerivAt_riemannHeatMode_x hε ht α z).1.deriv)
    rw [heq]
    have h1 := ((hasDerivAt_riemannHeatMode_x hε ht α y).1.const_mul (-(α / (2 * ε)))).fun_add
      (hasDerivAt_riemannHeatKernel_all hε ht y).1
    refine h1.congr_deriv ?_
    ring
  have hd_t_all : ∀ y : ℝ, HasDerivAt (fun s ↦ riemannHeatMode ε α y s)
      (ε * ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α y t -
        (α / (2 * ε) + y / (2 * ε * t)) * riemannHeatKernel ε y t)) t := by
    intro y
    unfold riemannHeatMode
    set σ := Real.sqrt (2 * ε * t)
    have h2εt : 0 < 2 * ε * t := by positivity
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h2εt
    have hexp_in : HasDerivAt (fun s : ℝ ↦ -(α * y - α ^ 2 * s / 2) / (2 * ε))
        (α ^ 2 / (4 * ε)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ α ^ 2 * s / 2) (α ^ 2 / 2) t := by
        simpa using ((hasDerivAt_id' t).const_mul (α ^ 2)).div_const 2
      have h2 := (h1.const_sub (α * y)).neg.div_const (2 * ε)
      convert h2 using 1
      ring
    have hσ_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * ε * s)) (ε / σ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ε * s) (2 * ε) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * ε)
      convert h1.sqrt h2εt.ne' using 1
      dsimp only [σ] at hσ_pos ⊢
      field_simp [hσ_pos.ne']
    have hq_in : HasDerivAt (fun s : ℝ ↦ (α * s - y) / Real.sqrt (2 * ε * s))
        ((α * t + y) / (2 * t * σ)) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ α * s - y) α t := by
        simpa using ((hasDerivAt_id' t).const_mul α).sub_const y
      refine (hnum.fun_div hσ_d hσ_pos.ne').congr_deriv ?_
      have hsq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt h2εt.le
      dsimp only [σ] at hsq hσ_pos ⊢
      field_simp [hσ_pos.ne', ht.ne', hε.ne']
      rw [hsq]
      ring
    have hq : HasDerivAt (fun s : ℝ ↦ gaussianQ ((α * s - y) / Real.sqrt (2 * ε * s)))
        (-gaussianPDFReal 0 1 ((α * t - y) / σ) * ((α * t + y) / (2 * t * σ))) t := by
      simpa [Function.comp_def, σ] using
        (hasDerivAt_gaussianQ ((α * t - y) / σ)).comp t hq_in
    refine (hexp_in.exp.fun_mul hq).congr_deriv ?_
    have hk := exp_mul_gaussianPDFReal_div_sqrt_eq_heatKernel hε ht α y
    dsimp only [σ] at hk ⊢
    have hrew : Real.exp (-(α * y - α ^ 2 * t / 2) / (2 * ε)) *
        (-gaussianPDFReal 0 1 ((α * t - y) / Real.sqrt (2 * ε * t)) *
          ((α * t + y) / (2 * t * Real.sqrt (2 * ε * t)))) =
        -((α * t + y) / (2 * t)) *
          (Real.exp (-(α * y - α ^ 2 * t / 2) / (2 * ε)) *
            gaussianPDFReal 0 1 ((α * t - y) / Real.sqrt (2 * ε * t)) /
              Real.sqrt (2 * ε * t)) := by
      field_simp [hσ_pos.ne', ht.ne']
    rw [hrew, hk]
    field_simp [hε.ne', ht.ne']
    ring
  -- Reflected second spatial derivative
  have hd_xx_ref : HasDerivAt (fun z ↦ deriv (fun w ↦ riemannHeatMode ε α (-w) t) z)
      ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * riemannHeatKernel ε x t) x := by
    have heq : (fun z ↦ deriv (fun w ↦ riemannHeatMode ε α (-w) t) z) =
        fun z ↦ (α / (2 * ε)) * riemannHeatMode ε α (-z) t - riemannHeatKernel ε z t :=
      funext (fun z ↦ (hasDerivAt_riemannHeatMode_x hε ht α z).2.deriv)
    rw [heq]
    have h1 := ((hasDerivAt_riemannHeatMode_x hε ht α x).2.const_mul (α / (2 * ε))).fun_sub
      (hasDerivAt_riemannHeatKernel_all hε ht x).1
    refine h1.congr_deriv ?_
    ring
  have hd_t_ref : HasDerivAt (fun s ↦ riemannHeatMode ε α (-x) s)
      (ε * ((α / (2 * ε)) ^ 2 * riemannHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * riemannHeatKernel ε x t)) t := by
    convert hd_t_all (-x) using 1
    rw [riemannHeatKernel_neg_x]
    ring
  exact ⟨hd_xx_all x, hd_t_all x, hd_xx_ref, hd_t_ref⟩

/-- **Exact Robin combination identity (both `α + β ≠ 0` and `α + β = 0`)**:
`2 ε ∂_x w^ε(x, t) + β w^ε(x, t) = (β - α) * (E_ε(α, x, t) - E_ε(α, -x, t))` for ALL `x ∈ ℝ` and
`ε > 0, t > 0`. In particular, at `x = 0`, `2 ε w^ε_x(0, t) + β w^ε(0, t) = 0`! -/
theorem hasDerivAt_riemannRobinHeatSol_x_and_robin {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (α β x : ℝ) :
    HasDerivAt (fun z ↦ riemannRobinHeatSol ε α β z t)
      ((-(β * riemannRobinHeatSol ε α β x t) +
        (β - α) * (riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t)) / (2 * ε)) x ∧
    2 * ε * deriv (fun z ↦ riemannRobinHeatSol ε α β z t) x +
      β * riemannRobinHeatSol ε α β x t =
      (β - α) * (riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t) := by
  have hd : HasDerivAt (fun z ↦ riemannRobinHeatSol ε α β z t)
      ((-(β * riemannRobinHeatSol ε α β x t) +
        (β - α) * (riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t)) / (2 * ε)) x := by
    by_cases hsum : α + β ≠ 0
    · have hfun : (fun z ↦ riemannRobinHeatSol ε α β z t) =
          fun z ↦ riemannHeatMode ε α z t +
            ((α - β) / (α + β)) * riemannHeatMode ε α (-z) t +
            (2 * β / (α + β)) * riemannHeatMode ε (-β) (-z) t := by
        ext z; simp only [riemannRobinHeatSol, ne_eq, hsum, not_false_eq_true, ↓reduceIte]
      rw [hfun]
      have h1 := (hasDerivAt_riemannHeatMode_x hε ht α x).1
      have h2 := (hasDerivAt_riemannHeatMode_x hε ht α x).2.const_mul ((α - β) / (α + β))
      have h3 := (hasDerivAt_riemannHeatMode_x hε ht (-β) x).2.const_mul (2 * β / (α + β))
      refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
      simp only [riemannRobinHeatSol, ne_eq, hsum, not_false_eq_true, ↓reduceIte]
      field_simp [hε.ne', hsum]
      ring
    · have hα_eq : α = -β := by push Not at hsum; linarith
      have hfun : (fun z ↦ riemannRobinHeatSol ε α β z t) =
          fun z ↦ riemannHeatMode ε (-β) z t +
            (1 + β * (β * t - z) / ε) * riemannHeatMode ε (-β) (-z) t +
            2 * β * t * riemannHeatKernel ε z t := by
        ext z; simp only [riemannRobinHeatSol, hsum, ↓reduceIte]
      rw [hfun]
      have h1 := (hasDerivAt_riemannHeatMode_x hε ht (-β) x).1
      have hlin : HasDerivAt (fun z : ℝ ↦ 1 + β * (β * t - z) / ε) (-(β / ε)) x := by
        have hs : HasDerivAt (fun z : ℝ ↦ β * t - z) (-1) x :=
          (hasDerivAt_id' x).const_sub (β * t)
        have hm := ((hs.const_mul β).div_const ε).const_add 1
        convert hm using 1
        ring
      have h2 := hlin.fun_mul (hasDerivAt_riemannHeatMode_x hε ht (-β) x).2
      have h3 := (hasDerivAt_riemannHeatKernel_all hε ht x).1.const_mul (2 * β * t)
      refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
      simp only [riemannRobinHeatSol, hsum, ↓reduceIte]
      rw [hα_eq]
      field_simp [hε.ne', ht.ne']
      ring
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  field_simp [hε.ne']
  ring

/-- **Strict positivity and convex-combination bounds (`0 < w^ε` and `min α β ≤ v^ε ≤ max α β`)**
for ALL `α, β ∈ ℝ`, `x ≥ 0`, `t > 0`, `ε > 0`! -/
theorem riemannRobinHeatSol_pos_and_hopfCole_bounds {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (α β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    let w := riemannRobinHeatSol ε α β
    let d := riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t
    0 ≤ d ∧
    d < w x t ∧
    0 < w x t ∧
    hopfColeVelocity ε w x t = β + (α - β) * (d / w x t) ∧
    min α β ≤ hopfColeVelocity ε w x t ∧
    hopfColeVelocity ε w x t ≤ max α β := by
  set w := riemannRobinHeatSol ε α β
  set d := riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t
  set σ := Real.sqrt (2 * ε * t)
  have h2εt : 0 < 2 * ε * t := by positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h2εt
  have hG_pos : 0 < riemannHeatKernel ε x t := riemannHeatKernel_pos hε ht x
  set ξ := x / σ
  have hξ_nn : 0 ≤ ξ := div_nonneg hx hσ_pos.le
  -- 1. `0 ≤ d = E(α, x, t) - E(α, -x, t)` via `antitone_millsRatio`
  have hd_nn : 0 ≤ d := by
    dsimp only [d]
    rw [riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε ht α x,
      riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε ht α (-x),
      riemannHeatKernel_neg_x]
    have hle_arg : (α * t - x) / σ ≤ (α * t - -x) / σ :=
      div_le_div_of_nonneg_right (by linarith) hσ_pos.le
    have hanti := antitone_millsRatio hle_arg
    have hfac_pos : 0 < σ * riemannHeatKernel ε x t := mul_pos hσ_pos hG_pos
    dsimp only [σ] at hanti ⊢
    nlinarith
  -- 2. `0 < w x t - d` via `strictMono_sub_mul_millsRatio hξ_nn`!
  have hw_gt_d : 0 < w x t - d := by
    by_cases hsum : α + β ≠ 0
    · dsimp only [w, d, riemannRobinHeatSol]
      simp only [ne_eq, hsum, not_false_eq_true, ↓reduceIte]
      have halg : (riemannHeatMode ε α x t +
          (α - β) / (α + β) * riemannHeatMode ε α (-x) t +
          2 * β / (α + β) * riemannHeatMode ε (-β) (-x) t) -
          (riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t) =
          (2 * α / (α + β)) * riemannHeatMode ε α (-x) t +
            (2 * β / (α + β)) * riemannHeatMode ε (-β) (-x) t := by
        field_simp [hsum]; ring
      rw [halg,
        riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε ht α (-x),
        riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε ht (-β) (-x),
        riemannHeatKernel_neg_x]
      set u := (α * t + x) / σ
      set v := (-β * t + x) / σ
      have huv_diff : u - v = (α + β) * t / σ := by dsimp only [u, v]; ring
      have hu_sub : u - ξ = α * t / σ := by dsimp only [u, ξ]; ring
      have hv_sub : v - ξ = -β * t / σ := by dsimp only [v, ξ]; ring
      have hrew :
          2 * α / (α + β) * (σ * riemannHeatKernel ε x t * millsRatio ((α * t - -x) / σ)) +
          2 * β / (α + β) * (σ * riemannHeatKernel ε x t * millsRatio ((-β * t - -x) / σ)) =
          2 * σ * riemannHeatKernel ε x t *
            (((u - ξ) * millsRatio u - (v - ξ) * millsRatio v) / (u - v)) := by
        have h1 : α * t - -x = α * t + x := by ring
        have h2 : -β * t - -x = -β * t + x := by ring
        dsimp only [σ] at u v ξ huv_diff hu_sub hv_sub ⊢
        rw [h1, h2]
        change 2 * α / (α + β) * (σ * riemannHeatKernel ε x t * millsRatio u) +
          2 * β / (α + β) * (σ * riemannHeatKernel ε x t * millsRatio v) = _
        rw [huv_diff, hu_sub, hv_sub]
        field_simp [hsum, ht.ne', hσ_pos.ne']
        ring
      dsimp only [σ] at hrew ⊢
      rw [hrew]
      have hmono := strictMono_sub_mul_millsRatio hξ_nn
      have hquot_pos : 0 < ((u - ξ) * millsRatio u - (v - ξ) * millsRatio v) / (u - v) := by
        have huv_ne : u - v ≠ 0 := by
          rw [huv_diff]
          exact div_ne_zero (mul_ne_zero hsum ht.ne') hσ_pos.ne'
        rcases lt_or_gt_of_ne (sub_ne_zero.mp huv_ne) with hlt | hgt
        · exact div_pos_of_neg_of_neg (sub_neg.mpr (hmono hlt)) (sub_neg.mpr hlt)
        · exact div_pos (sub_pos.mpr (hmono hgt)) (sub_pos.mpr hgt)
      exact mul_pos (mul_pos (mul_pos two_pos hσ_pos) hG_pos) hquot_pos
    · have hα_eq : α = -β := by push Not at hsum; linarith
      dsimp only [w, d, riemannRobinHeatSol]
      simp only [hsum, ↓reduceIte]
      rw [hα_eq]
      have halg : (riemannHeatMode ε (-β) x t +
          (1 + β * (β * t - x) / ε) * riemannHeatMode ε (-β) (-x) t +
          2 * β * t * riemannHeatKernel ε x t) -
          (riemannHeatMode ε (-β) x t - riemannHeatMode ε (-β) (-x) t) =
          (2 + β * (β * t - x) / ε) * riemannHeatMode ε (-β) (-x) t +
            2 * β * t * riemannHeatKernel ε x t := by ring
      rw [halg, riemannHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε ht (-β) (-x),
        riemannHeatKernel_neg_x]
      set v := (-β * t + x) / σ
      have hσ_sq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt h2εt.le
      have h1 : -β * t - -x = -β * t + x := by ring
      rw [h1]
      change (2 + β * (β * t - x) / ε) * (σ * riemannHeatKernel ε x t * millsRatio v) +
        2 * β * t * riemannHeatKernel ε x t > 0
      have hε_eq : ε = σ ^ 2 / (2 * t) := by rw [hσ_sq]; field_simp [ht.ne']
      have hv_id : (2 + β * (β * t - x) / (σ ^ 2 / (2 * t))) * σ * millsRatio v + 2 * β * t =
          2 * σ * (((v ^ 2 + 1) * millsRatio v - v) + ξ * (1 - v * millsRatio v)) := by
        dsimp only [v, ξ]
        field_simp [hσ_pos.ne', ht.ne']
        ring
      have hlhs_eq : (2 + β * (β * t - x) / ε) * (σ * riemannHeatKernel ε x t * millsRatio v) +
          2 * β * t * riemannHeatKernel ε x t =
          riemannHeatKernel ε x t *
            ((2 + β * (β * t - x) / (σ ^ 2 / (2 * t))) * σ * millsRatio v + 2 * β * t) := by
        rw [← hε_eq]; ring
      rw [hlhs_eq, hv_id]
      have ht1 : 0 < (v ^ 2 + 1) * millsRatio v - v := by
        have hlt := div_add_one_lt_millsRatio v
        have hm := (div_lt_iff₀ (by positivity : 0 < v ^ 2 + 1)).mp hlt
        linarith
      have ht2 : 0 ≤ ξ * (1 - v * millsRatio v) :=
        mul_nonneg hξ_nn (sub_nonneg.mpr (mul_millsRatio_lt_one v).le)
      have hbr_pos : 0 < ((v ^ 2 + 1) * millsRatio v - v) + ξ * (1 - v * millsRatio v) := by
        linarith
      positivity
  have hd_lt_w : d < w x t := sub_pos.mp hw_gt_d
  have hw_pos : 0 < w x t := lt_of_le_of_lt hd_nn hd_lt_w
  -- 3. Hopf–Cole velocity formula `v^ε = β + (α - β) * (d / w)` and `[min α β, max α β]` bounds
  have hrob := (hasDerivAt_riemannRobinHeatSol_x_and_robin hε ht α β x).2
  have hhc : hopfColeVelocity ε w x t = β + (α - β) * (d / w x t) := by
    rw [hopfColeVelocity_def]
    dsimp only [w, d] at hrob ⊢
    rw [div_eq_iff hw_pos.ne']
    have hmul : (β + (α - β) * ((riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t) /
        riemannRobinHeatSol ε α β x t)) * riemannRobinHeatSol ε α β x t =
        β * riemannRobinHeatSol ε α β x t +
          (α - β) * (riemannHeatMode ε α x t - riemannHeatMode ε α (-x) t) := by
      dsimp only [w] at hw_pos
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw_pos.ne']
    rw [hmul]
    linarith
  have htheta0 : 0 ≤ d / w x t := div_nonneg hd_nn hw_pos.le
  have htheta1 : d / w x t ≤ 1 := (div_le_one hw_pos).mpr hd_lt_w.le
  refine ⟨hd_nn, hd_lt_w, hw_pos, hhc, ?_, ?_⟩
  · rw [hhc]
    rcases le_total α β with hle | hge
    · rw [min_eq_left hle]
      nlinarith
    · rw [min_eq_right hge]
      nlinarith
  · rw [hhc]
    rcases le_total α β with hle | hge
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hge]
      nlinarith

/-- `riemannRobinHeatSol ε α β` solves the linear heat equation `∂_t w^ε = ε ∂_{xx} w^ε` for all
`ε > 0, t > 0, α, β, x ∈ ℝ`. -/
theorem riemannRobinHeatSol_heat_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (α β x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ riemannRobinHeatSol ε α β x s) t ∧
    DifferentiableAt ℝ (fun z ↦ riemannRobinHeatSol ε α β z t) x ∧
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ riemannRobinHeatSol ε α β w t) z) x ∧
    deriv (fun s ↦ riemannRobinHeatSol ε α β x s) t =
      ε * deriv (fun z ↦ deriv (fun w ↦ riemannRobinHeatSol ε α β w t) z) x := by
  by_cases hsum : α + β ≠ 0
  · have hfun_t : (fun s ↦ riemannRobinHeatSol ε α β x s) =
        fun s ↦ riemannHeatMode ε α x s +
          ((α - β) / (α + β)) * riemannHeatMode ε α (-x) s +
          (2 * β / (α + β)) * riemannHeatMode ε (-β) (-x) s := by
      ext s; simp only [riemannRobinHeatSol, ne_eq, hsum, not_false_eq_true, ↓reduceIte]
    have hfun_x : ∀ s : ℝ, (fun z ↦ riemannRobinHeatSol ε α β z s) =
        fun z ↦ riemannHeatMode ε α z s +
          ((α - β) / (α + β)) * riemannHeatMode ε α (-z) s +
          (2 * β / (α + β)) * riemannHeatMode ε (-β) (-z) s := by
      intro s; ext z; simp only [riemannRobinHeatSol, ne_eq, hsum, not_false_eq_true, ↓reduceIte]
    obtain ⟨hxx1, ht1, hxx2, ht2⟩ := riemannHeatMode_heat_eq hε ht α x
    obtain ⟨_, _, hxx3, ht3⟩ := riemannHeatMode_heat_eq hε ht (-β) x
    have hd_t := (ht1.fun_add (ht2.const_mul ((α - β) / (α + β)))).fun_add
      (ht3.const_mul (2 * β / (α + β)))
    rw [← hfun_t] at hd_t
    have hd_wx_eq : (fun z ↦ deriv (fun w ↦ riemannRobinHeatSol ε α β w t) z) =
        fun z ↦ deriv (fun w ↦ riemannHeatMode ε α w t) z +
          ((α - β) / (α + β)) * deriv (fun w ↦ riemannHeatMode ε α (-w) t) z +
          (2 * β / (α + β)) * deriv (fun w ↦ riemannHeatMode ε (-β) (-w) t) z := by
      ext z
      rw [hfun_x t]
      have h1 := (hasDerivAt_riemannHeatMode_x hε ht α z).1.differentiableAt.hasDerivAt
      have h2 :=
        (hasDerivAt_riemannHeatMode_x hε ht α z).2.differentiableAt.hasDerivAt.const_mul
          ((α - β) / (α + β))
      have h3 :=
        (hasDerivAt_riemannHeatMode_x hε ht (-β) z).2.differentiableAt.hasDerivAt.const_mul
          (2 * β / (α + β))
      exact ((h1.fun_add h2).fun_add h3).deriv
    have hd_xx := (hxx1.fun_add (hxx2.const_mul ((α - β) / (α + β)))).fun_add
      (hxx3.const_mul (2 * β / (α + β)))
    rw [← hd_wx_eq] at hd_xx
    refine ⟨hd_t.differentiableAt,
      (hasDerivAt_riemannRobinHeatSol_x_and_robin hε ht α β x).1.differentiableAt,
      hd_xx.differentiableAt, ?_⟩
    rw [hd_t.deriv, hd_xx.deriv]
    ring
  · have hfun_t : (fun s ↦ riemannRobinHeatSol ε α β x s) =
        fun s ↦ riemannHeatMode ε (-β) x s +
          (1 + β * (β * s - x) / ε) * riemannHeatMode ε (-β) (-x) s +
          2 * β * s * riemannHeatKernel ε x s := by
      ext s; simp only [riemannRobinHeatSol, hsum, ↓reduceIte]
    have hfun_x : (fun z ↦ riemannRobinHeatSol ε α β z t) =
        fun z ↦ riemannHeatMode ε (-β) z t +
          (1 + β * (β * t - z) / ε) * riemannHeatMode ε (-β) (-z) t +
          2 * β * t * riemannHeatKernel ε z t := by
      ext z; simp only [riemannRobinHeatSol, hsum, ↓reduceIte]
    obtain ⟨hxx1, ht1, hxx2, ht2⟩ := riemannHeatMode_heat_eq hε ht (-β) x
    obtain ⟨_, hk_xx, hk_t⟩ := hasDerivAt_riemannHeatKernel_all hε ht x
    have hlin_t : HasDerivAt (fun s : ℝ ↦ 1 + β * (β * s - x) / ε) (β ^ 2 / ε) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ β * s - x) β t := by
        simpa using ((hasDerivAt_id' t).const_mul β).sub_const x
      have hm := ((hs.const_mul β).div_const ε).const_add 1
      convert hm using 1; ring
    have hmul_kt : HasDerivAt (fun s : ℝ ↦ 2 * β * s * riemannHeatKernel ε x s)
        (2 * β * riemannHeatKernel ε x t +
          2 * β * t * (ε * (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) *
            riemannHeatKernel ε x t))) t := by
      have h2β : HasDerivAt (fun s : ℝ ↦ 2 * β * s) (2 * β) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * β)
      exact h2β.fun_mul hk_t
    have hd_t := (ht1.fun_add (hlin_t.fun_mul ht2)).fun_add hmul_kt
    rw [← hfun_t] at hd_t
    -- Second spatial derivative using `-(β/ε) E_- + (1 + ...) (E_-)_x`
    have hd_wx_eq : (fun z ↦ deriv (fun w ↦ riemannRobinHeatSol ε α β w t) z) =
        fun z ↦ deriv (fun w ↦ riemannHeatMode ε (-β) w t) z +
          (-(β / ε) * riemannHeatMode ε (-β) (-z) t +
            (1 + β * (β * t - z) / ε) * deriv (fun w ↦ riemannHeatMode ε (-β) (-w) t) z) +
          2 * β * t * deriv (fun w ↦ riemannHeatKernel ε w t) z := by
      ext z
      rw [hfun_x]
      have h1 := (hasDerivAt_riemannHeatMode_x hε ht (-β) z).1.differentiableAt.hasDerivAt
      have hlin_x : HasDerivAt (fun w : ℝ ↦ 1 + β * (β * t - w) / ε) (-(β / ε)) z := by
        have hs : HasDerivAt (fun w : ℝ ↦ β * t - w) (-1) z :=
          (hasDerivAt_id' z).const_sub (β * t)
        have hm := ((hs.const_mul β).div_const ε).const_add 1
        convert hm using 1; ring
      have h2 := hlin_x.fun_mul
        (hasDerivAt_riemannHeatMode_x hε ht (-β) z).2.differentiableAt.hasDerivAt
      have h3 :=
        (hasDerivAt_riemannHeatKernel_all hε ht z).1.differentiableAt.hasDerivAt.const_mul
          (2 * β * t)
      exact ((h1.fun_add h2).fun_add h3).deriv
    have hlin_x0 : HasDerivAt (fun z : ℝ ↦ 1 + β * (β * t - z) / ε) (-(β / ε)) x := by
      have hs : HasDerivAt (fun z : ℝ ↦ β * t - z) (-1) x :=
        (hasDerivAt_id' x).const_sub (β * t)
      have hm := ((hs.const_mul β).div_const ε).const_add 1
      convert hm using 1; ring
    have hd_ref_x := (hasDerivAt_riemannHeatMode_x hε ht (-β) x).2
    have hd_mid_xx := (hd_ref_x.const_mul (-(β / ε))).fun_add (hlin_x0.fun_mul hxx2)
    have hd_xx := (hxx1.fun_add hd_mid_xx).fun_add (hk_xx.const_mul (2 * β * t))
    rw [← hd_wx_eq] at hd_xx
    refine ⟨hd_t.differentiableAt,
      (hasDerivAt_riemannRobinHeatSol_x_and_robin hε ht α β x).1.differentiableAt,
      hd_xx.differentiableAt, ?_⟩
    rw [hd_t.deriv, hd_xx.deriv, hd_ref_x.deriv]
    field_simp [hε.ne', ht.ne']
    ring

/-- Smoothness (`ContDiffOn ℝ 3`) of `riemannRobinHeatSol ε α β` on `quarterPlane` for `ε > 0`,
instantiating `hopfCole_heat_to_viscousBurgers_and_parabolic` to prove that
`(riemannViscousVelocity, riemannViscousStress)` solves the parabolic system (3.1) with exact
Dirichlet boundary value `(u_b, σ_b)` at `x = 0` (`t > 0`). -/
theorem riemannViscous_parabolic_and_boundary {ε k c : ℝ} (hε : 0 < ε) (j : ℕ)
    (u₀_val u_b_val : ℝ) :
    IsParabolicElastodynamicsSolution ε k quarterPlane
      (riemannViscousVelocity ε k j u₀_val u_b_val)
      (riemannViscousStress ε k c j u₀_val u_b_val) ∧
    ∀ t > 0,
      riemannViscousVelocity ε k j u₀_val u_b_val 0 t = u_b_val ∧
      riemannViscousStress ε k c j u₀_val u_b_val 0 t = levelSetStress k c j u_b_val := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  set w := riemannRobinHeatSol ε α β
  have hopen : IsOpen quarterPlane :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hw_c3_mode : ∀ γ sgn : ℝ,
      ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ riemannHeatMode ε γ (sgn * p.1) p.2) quarterPlane := by
    intro γ sgn p ⟨hx, ht⟩
    unfold riemannHeatMode
    have hexp : ContDiffAt ℝ 3
        (fun q : ℝ × ℝ ↦ Real.exp (-(γ * (sgn * q.1) - γ ^ 2 * q.2 / 2) / (2 * ε)))
        (p.1, p.2) := by
      have hlin : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ -(γ * (sgn * q.1) - γ ^ 2 * q.2 / 2) / (2 * ε)) :=
        (((contDiff_const.mul (contDiff_const.mul contDiff_fst)).sub
          ((contDiff_const.mul contDiff_snd).div_const 2)).neg).div_const (2 * ε)
      exact hlin.exp.contDiffAt
    have hrad_pos : 0 < 2 * ε * p.2 := by positivity
    have hsqrt : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ Real.sqrt (2 * ε * q.2)) (p.1, p.2) :=
      (contDiff_const.mul contDiff_snd).contDiffAt.sqrt hrad_pos.ne'
    have harg : ContDiffAt ℝ 3
        (fun q : ℝ × ℝ ↦ (γ * q.2 - sgn * q.1) / Real.sqrt (2 * ε * q.2)) (p.1, p.2) :=
      ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).contDiffAt.div
        hsqrt (Real.sqrt_pos.mpr hrad_pos).ne'
    have hq_c3 := (contDiff_gaussianQ (n := 3)).contDiffAt.comp (p.1, p.2) harg
    exact (hexp.mul hq_c3).contDiffWithinAt
  have hw_c3_ker : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ riemannHeatKernel ε p.1 p.2) quarterPlane := by
    intro p ⟨hx, ht⟩
    unfold riemannHeatKernel
    have hrad_pos : 0 < 4 * Real.pi * ε * p.2 := by positivity
    have hsqrt : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ (Real.sqrt (4 * Real.pi * ε * q.2))⁻¹)
        (p.1, p.2) :=
      ((contDiff_const.mul contDiff_snd).contDiffAt.sqrt hrad_pos.ne').inv
        (Real.sqrt_pos.mpr hrad_pos).ne'
    have hexp_arg : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ -q.1 ^ 2 / (4 * ε * q.2)) (p.1, p.2) :=
      (contDiff_fst.pow 2).neg.contDiffAt.div
        (contDiff_const.mul contDiff_snd).contDiffAt (by positivity)
    exact (hsqrt.mul (Real.contDiff_exp.contDiffAt.comp (p.1, p.2) hexp_arg)).contDiffWithinAt
  have hw_c3 : ContDiffOn ℝ 3 (Function.uncurry w) quarterPlane := by
    dsimp only [w]
    by_cases hsum : α + β ≠ 0
    · have heq : Function.uncurry (riemannRobinHeatSol ε α β) =
          fun p : ℝ × ℝ ↦ riemannHeatMode ε α (1 * p.1) p.2 +
            ((α - β) / (α + β)) * riemannHeatMode ε α ((-1) * p.1) p.2 +
            (2 * β / (α + β)) * riemannHeatMode ε (-β) ((-1) * p.1) p.2 := by
        ext ⟨x, t⟩
        simp only [Function.uncurry, riemannRobinHeatSol, ne_eq, hsum, not_false_eq_true,
          ↓reduceIte, one_mul, neg_one_mul]
      rw [heq]
      simpa [Pi.add_apply, Pi.mul_apply] using
        ((hw_c3_mode α 1).add (contDiffOn_const.mul (hw_c3_mode α (-1)))).add
          (contDiffOn_const.mul (hw_c3_mode (-β) (-1)))
    · have heq : Function.uncurry (riemannRobinHeatSol ε α β) =
          fun p : ℝ × ℝ ↦ riemannHeatMode ε (-β) (1 * p.1) p.2 +
            (1 + β * (β * p.2 - p.1) / ε) * riemannHeatMode ε (-β) ((-1) * p.1) p.2 +
            (2 * β * p.2) * riemannHeatKernel ε p.1 p.2 := by
        ext ⟨x, t⟩
        simp only [Function.uncurry, riemannRobinHeatSol, hsum, ↓reduceIte,
          one_mul, neg_one_mul]
      rw [heq]
      have hpoly1 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ 1 + β * (β * p.2 - p.1) / ε) quarterPlane :=
        (contDiff_const.add (((contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub
          contDiff_fst))).div_const ε)).contDiffOn
      have hpoly2 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ 2 * β * p.2) quarterPlane :=
        (contDiff_const.mul contDiff_snd).contDiffOn
      simpa [Pi.add_apply, Pi.mul_apply] using
        ((hw_c3_mode (-β) 1).add (hpoly1.mul (hw_c3_mode (-β) (-1)))).add (hpoly2.mul hw_c3_ker)
  have hw_pos_qp : ∀ x t, (x, t) ∈ quarterPlane → 0 < w x t :=
    fun x t ⟨hx, ht⟩ ↦ (riemannRobinHeatSol_pos_and_hopfCole_bounds hε ht α β hx.le).2.2.1
  have hheat_qp : ∀ x t, (x, t) ∈ quarterPlane →
      deriv (fun s ↦ w x s) t = ε * deriv (fun z ↦ deriv (fun r ↦ w r t) z) x :=
    fun x t ⟨_, ht⟩ ↦ (riemannRobinHeatSol_heat_eq hε ht α β x).2.2.2
  have hpar := (hopfCole_heat_to_viscousBurgers_and_parabolic (k := k) (c := c) (j := j)
    hopen hw_c3 hw_pos_qp hheat_qp).2
  refine ⟨hpar, fun t ht ↦ ?_⟩
  have hw0_pos := (riemannRobinHeatSol_pos_and_hopfCole_bounds hε ht α β le_rfl).2.2.1
  have hrob0 := (hasDerivAt_riemannRobinHeatSol_x_and_robin hε ht α β 0).2
  rw [neg_zero, sub_self, mul_zero] at hrob0
  have hu0_bc : riemannViscousVelocity ε k j u₀_val u_b_val 0 t = u_b_val :=
    (viscousLevelSetVelocity_robinBC_iff j (u_b := fun _ ↦ u_b_val) hw0_pos.ne').mp hrob0
  refine ⟨hu0_bc, ?_⟩
  unfold riemannViscousVelocity at hu0_bc
  unfold riemannViscousStress
  rw [viscousLevelSetStress_def, hu0_bc]

/-- Small-time decay `riemannHeatKernel ε x t → 0` as `(x, t) → (x₀, 0)` in `quarterPlane`
for any `ε > 0` and `x₀ > 0`. -/
theorem tendsto_riemannHeatKernel_quarterPlane {ε x₀ : ℝ} (hε : 0 < ε) (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ riemannHeatKernel ε p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
  have hx_half : ∀ᶠ p : ℝ × ℝ in 𝓝[quarterPlane] (x₀, 0), x₀ / 2 < p.1 :=
    ((continuous_fst.continuousAt (x := (x₀, 0))).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by linarith))
  have hC_lim : Tendsto
      (fun p : ℝ × ℝ ↦
        (4 * ε / (Real.sqrt (4 * Real.pi * ε) * (x₀ / 2) ^ 2)) * Real.sqrt p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
    have hcont : Continuous
        (fun p : ℝ × ℝ ↦
          (4 * ε / (Real.sqrt (4 * Real.pi * ε) * (x₀ / 2) ^ 2)) * Real.sqrt p.2) :=
      continuous_const.mul continuous_snd.sqrt
    have ht := (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
    simpa using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (riemannHeatKernel_pos hε hp.2 p.1).le
  · filter_upwards [self_mem_nhdsWithin, hx_half] with p hp hpx
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have h4εt : 0 < 4 * ε * p.2 := by positivity
    have hx_sq : (x₀ / 2) ^ 2 ≤ p.1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpx.le 2
    have hu_pos : 0 < p.1 ^ 2 / (4 * ε * p.2) := by positivity
    have hexp_le : Real.exp (-p.1 ^ 2 / (4 * ε * p.2)) ≤ 4 * ε * p.2 / p.1 ^ 2 := by
      have harg : -p.1 ^ 2 / (4 * ε * p.2) = -(p.1 ^ 2 / (4 * ε * p.2)) := by ring
      rw [harg, Real.exp_neg]
      have hadd := Real.add_one_le_exp (p.1 ^ 2 / (4 * ε * p.2))
      have hle_exp : p.1 ^ 2 / (4 * ε * p.2) ≤ Real.exp (p.1 ^ 2 / (4 * ε * p.2)) := by
        linarith
      calc
        (Real.exp (p.1 ^ 2 / (4 * ε * p.2)))⁻¹ ≤ (p.1 ^ 2 / (4 * ε * p.2))⁻¹ :=
          inv_anti₀ hu_pos hle_exp
        _ = 4 * ε * p.2 / p.1 ^ 2 := by rw [inv_div]
    have hdiv_le : 4 * ε * p.2 / p.1 ^ 2 ≤ 4 * ε * p.2 / (x₀ / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hx_sq
    have hker_le : riemannHeatKernel ε p.1 p.2 ≤
        (Real.sqrt (4 * Real.pi * ε * p.2))⁻¹ * (4 * ε * p.2 / (x₀ / 2) ^ 2) := by
      unfold riemannHeatKernel
      exact mul_le_mul_of_nonneg_left (hexp_le.trans hdiv_le) (by positivity)
    have hsqrt_eq : Real.sqrt (4 * Real.pi * ε * p.2) =
        Real.sqrt (4 * Real.pi * ε) * Real.sqrt p.2 := by
      rw [← Real.sqrt_mul (by positivity)]
    have hpi_ne : Real.sqrt (4 * Real.pi * ε) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs_ne : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    have hrew : (Real.sqrt (4 * Real.pi * ε * p.2))⁻¹ * (4 * ε * p.2 / (x₀ / 2) ^ 2) =
        (4 * ε / (Real.sqrt (4 * Real.pi * ε) * (x₀ / 2) ^ 2)) * Real.sqrt p.2 := by
      rw [hsqrt_eq]
      field_simp [hpi_ne, hs_ne, hx₀.ne']
      rw [Real.sq_sqrt hp2.le]
    exact hker_le.trans_eq hrew

/-- Small-time limits of `riemannHeatMode` as `(x, t) → (x₀, 0)` in `quarterPlane` for `ε > 0`
and `x₀ > 0`: the forward mode tends to `exp(-γ x₀ / (2 ε))` while the reflected mode tends to
`0`. -/
theorem tendsto_riemannHeatMode_quarterPlane {ε x₀ : ℝ} (hε : 0 < ε) (hx₀ : 0 < x₀) (γ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ riemannHeatMode ε γ p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-γ * x₀ / (2 * ε)))) ∧
    Tendsto (fun p : ℝ × ℝ ↦ riemannHeatMode ε γ (-p.1) p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
  have hσ_lim : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (2 * ε * p.2))
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (2 * ε * p.2)) :=
      (continuous_const.mul continuous_snd).sqrt
    have ht := (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
    simpa using ht
  have hσ_pos : ∀ᶠ p : ℝ × ℝ in 𝓝[quarterPlane] (x₀, 0), 0 < Real.sqrt (2 * ε * p.2) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hε) hp.2)
  have hσ_inv : Tendsto (fun p : ℝ × ℝ ↦ (Real.sqrt (2 * ε * p.2))⁻¹)
      (𝓝[quarterPlane] (x₀, 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hσ_lim, hσ_pos⟩)
  have hfwd : Tendsto (fun p : ℝ × ℝ ↦ riemannHeatMode ε γ p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-γ * x₀ / (2 * ε)))) := by
    have hexp_lim : Tendsto
        (fun p : ℝ × ℝ ↦ Real.exp (-(γ * p.1 - γ ^ 2 * p.2 / 2) / (2 * ε)))
        (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-γ * x₀ / (2 * ε)))) := by
      have hcont : Continuous
          (fun p : ℝ × ℝ ↦ Real.exp (-(γ * p.1 - γ ^ 2 * p.2 / 2) / (2 * ε))) :=
        Real.continuous_exp.comp
          ((((continuous_const.mul continuous_fst).sub
            ((continuous_const.mul continuous_snd).div_const 2)).neg).div_const (2 * ε))
      have ht := (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
      convert ht using 2
      ring_nf
    have hnum_lim : Tendsto (fun p : ℝ × ℝ ↦ γ * p.2 - p.1)
        (𝓝[quarterPlane] (x₀, 0)) (𝓝 (-x₀)) := by
      have hcont : Continuous (fun p : ℝ × ℝ ↦ γ * p.2 - p.1) :=
        (continuous_const.mul continuous_snd).sub continuous_fst
      have ht := (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
      convert ht using 2
      ring
    have harg_lim : Tendsto (fun p : ℝ × ℝ ↦ (γ * p.2 - p.1) / Real.sqrt (2 * ε * p.2))
        (𝓝[quarterPlane] (x₀, 0)) atBot := by
      have hbot : Tendsto (fun p : ℝ × ℝ ↦ -(x₀ / 2) * (Real.sqrt (2 * ε * p.2))⁻¹)
          (𝓝[quarterPlane] (x₀, 0)) atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hσ_inv
      refine tendsto_atBot_mono' (𝓝[quarterPlane] (x₀, 0)) ?_ hbot
      filter_upwards [hnum_lim.eventually (Iic_mem_nhds (by linarith : -x₀ < -(x₀ / 2)))] with
        p hp
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hq_lim := tendsto_gaussianQ_atBot.comp harg_lim
    have hmul := hexp_lim.mul hq_lim
    rw [mul_one] at hmul
    exact hmul
  have href : Tendsto (fun p : ℝ × ℝ ↦ riemannHeatMode ε γ (-p.1) p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
    have hexp_lim : Tendsto
        (fun p : ℝ × ℝ ↦ Real.exp (-(γ * (-p.1) - γ ^ 2 * p.2 / 2) / (2 * ε)))
        (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (γ * x₀ / (2 * ε)))) := by
      have hcont : Continuous
          (fun p : ℝ × ℝ ↦ Real.exp (-(γ * (-p.1) - γ ^ 2 * p.2 / 2) / (2 * ε))) :=
        Real.continuous_exp.comp
          ((((continuous_const.mul continuous_fst.neg).sub
            ((continuous_const.mul continuous_snd).div_const 2)).neg).div_const (2 * ε))
      have ht := (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
      convert ht using 2
      ring_nf
    have hnum_lim : Tendsto (fun p : ℝ × ℝ ↦ γ * p.2 - -p.1)
        (𝓝[quarterPlane] (x₀, 0)) (𝓝 x₀) := by
      have hcont : Continuous (fun p : ℝ × ℝ ↦ γ * p.2 - -p.1) :=
        (continuous_const.mul continuous_snd).sub continuous_fst.neg
      have ht := (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
      convert ht using 2
      ring
    have harg_lim : Tendsto (fun p : ℝ × ℝ ↦ (γ * p.2 - -p.1) / Real.sqrt (2 * ε * p.2))
        (𝓝[quarterPlane] (x₀, 0)) atTop := by
      have htop : Tendsto (fun p : ℝ × ℝ ↦ (x₀ / 2) * (Real.sqrt (2 * ε * p.2))⁻¹)
          (𝓝[quarterPlane] (x₀, 0)) atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) hσ_inv
      refine tendsto_atTop_mono' (𝓝[quarterPlane] (x₀, 0)) ?_ htop
      filter_upwards [hnum_lim.eventually (Ici_mem_nhds (by linarith : x₀ / 2 < x₀))] with p hp
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hq_lim := tendsto_gaussianQ_atTop.comp harg_lim
    have hmul := hexp_lim.mul hq_lim
    rw [mul_zero] at hmul
    exact hmul
  exact ⟨hfwd, href⟩

private lemma tendsto_prod_quarterPlane_of_x_pos {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun t : ℝ ↦ (x₀, t)) (𝓝[>] 0) (𝓝[quarterPlane] (x₀, 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨hx₀, mem_Ioi.mp ht⟩

/-- **Initial-datum limit of `riemannRobinHeatSol`** (`main.tex`, lines 743–746): for every
`ε > 0`, `α, β ∈ ℝ`, and `x₀ > 0`, `w^ε(x, t) → exp(-α x₀ / (2 ε))` both jointly as
`(x, t) → (x₀, 0)` in `quarterPlane` and along `t → 0^+` at fixed `x₀`. -/
theorem riemannRobinHeatSol_tendsto_initial {ε : ℝ} (hε : 0 < ε) (α β : ℝ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ riemannRobinHeatSol ε α β p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-α * x₀ / (2 * ε)))) ∧
    Tendsto (fun t ↦ riemannRobinHeatSol ε α β x₀ t)
      (𝓝[>] 0) (𝓝 (Real.exp (-α * x₀ / (2 * ε)))) := by
  have hjoint : Tendsto (fun p : ℝ × ℝ ↦ riemannRobinHeatSol ε α β p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-α * x₀ / (2 * ε)))) := by
    by_cases hsum : α + β ≠ 0
    · have heq : (fun p : ℝ × ℝ ↦ riemannRobinHeatSol ε α β p.1 p.2) =
          fun p : ℝ × ℝ ↦ riemannHeatMode ε α p.1 p.2 +
            ((α - β) / (α + β)) * riemannHeatMode ε α (-p.1) p.2 +
            (2 * β / (α + β)) * riemannHeatMode ε (-β) (-p.1) p.2 := by
        ext p; simp only [riemannRobinHeatSol, ne_eq, hsum, not_false_eq_true, ↓reduceIte]
      rw [heq]
      have h1 := (tendsto_riemannHeatMode_quarterPlane hε hx₀ α).1
      have h2 := (tendsto_riemannHeatMode_quarterPlane hε hx₀ α).2.const_mul ((α - β) / (α + β))
      have h3 := (tendsto_riemannHeatMode_quarterPlane hε hx₀ (-β)).2.const_mul
        (2 * β / (α + β))
      have hsum_lim := (h1.add h2).add h3
      rw [show Real.exp (-α * x₀ / (2 * ε)) + (α - β) / (α + β) * 0 +
          2 * β / (α + β) * 0 = Real.exp (-α * x₀ / (2 * ε)) by ring] at hsum_lim
      exact hsum_lim
    · have hα_eq : α = -β := by push Not at hsum; linarith
      have heq : (fun p : ℝ × ℝ ↦ riemannRobinHeatSol ε α β p.1 p.2) =
          fun p : ℝ × ℝ ↦ riemannHeatMode ε (-β) p.1 p.2 +
            (1 + β * (β * p.2 - p.1) / ε) * riemannHeatMode ε (-β) (-p.1) p.2 +
            2 * β * p.2 * riemannHeatKernel ε p.1 p.2 := by
        ext p; simp only [riemannRobinHeatSol, hsum, ↓reduceIte]
      rw [heq]
      have h1 : Tendsto (fun p : ℝ × ℝ ↦ riemannHeatMode ε (-β) p.1 p.2)
          (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-α * x₀ / (2 * ε)))) := by
        have ht1 := (tendsto_riemannHeatMode_quarterPlane hε hx₀ (-β)).1
        rw [show -(-β) * x₀ / (2 * ε) = -α * x₀ / (2 * ε) by rw [hα_eq]] at ht1
        exact ht1
      have hlin : Tendsto (fun p : ℝ × ℝ ↦ 1 + β * (β * p.2 - p.1) / ε)
          (𝓝[quarterPlane] (x₀, 0)) (𝓝 (1 + β * (β * 0 - x₀) / ε)) := by
        have hcont : Continuous (fun p : ℝ × ℝ ↦ 1 + β * (β * p.2 - p.1) / ε) :=
          continuous_const.add
            ((continuous_const.mul
              ((continuous_const.mul continuous_snd).sub continuous_fst)).div_const ε)
        exact (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
      have h2 := hlin.mul (tendsto_riemannHeatMode_quarterPlane hε hx₀ (-β)).2
      have h2βt : Tendsto (fun p : ℝ × ℝ ↦ 2 * β * p.2) (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
        have hcont : Continuous (fun p : ℝ × ℝ ↦ 2 * β * p.2) :=
          continuous_const.mul continuous_snd
        have ht := (hcont.continuousWithinAt (x := (x₀, 0)) (s := quarterPlane)).tendsto
        rw [mul_zero] at ht
        exact ht
      have h3 := h2βt.mul (tendsto_riemannHeatKernel_quarterPlane hε hx₀)
      have hsum_lim := (h1.add h2).add h3
      rw [show Real.exp (-α * x₀ / (2 * ε)) + (1 + β * (β * 0 - x₀) / ε) * 0 + 0 * 0 =
          Real.exp (-α * x₀ / (2 * ε)) by ring] at hsum_lim
      exact hsum_lim
  have hslice := tendsto_prod_quarterPlane_of_x_pos hx₀
  have hjoint_t := hjoint.comp hslice
  exact ⟨hjoint, hjoint_t⟩

/-- **Pointwise initial trace of the closed-form Section 4 viscous Riemann pair**
`(riemannViscousVelocity, riemannViscousStress)` (`main.tex`, lines 743–746, 851): for every
`ε > 0`, `k, c, u₀_val, u_b_val ∈ ℝ`, `j : ℕ`, and `x₀ > 0`, `(u^ε(x, t), σ^ε(x, t)) →
(u₀_val, levelSetStress k c j u₀_val)` both jointly as `(x, t) → (x₀, 0)` in `quarterPlane` and
along `t → 0^+` at fixed `x₀`. -/
theorem riemannViscous_initial_trace {ε k c : ℝ} (hε : 0 < ε) (j : ℕ)
    (u₀_val u_b_val : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ riemannViscousVelocity ε k j u₀_val u_b_val p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 u₀_val) ∧
    Tendsto (fun p : ℝ × ℝ ↦ riemannViscousStress ε k c j u₀_val u_b_val p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (levelSetStress k c j u₀_val)) ∧
    Tendsto (fun t ↦ riemannViscousVelocity ε k j u₀_val u_b_val x₀ t)
      (𝓝[>] 0) (𝓝 u₀_val) ∧
    Tendsto (fun t ↦ riemannViscousStress ε k c j u₀_val u_b_val x₀ t)
      (𝓝[>] 0) (𝓝 (levelSetStress k c j u₀_val)) := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  have hd_lim : Tendsto
      (fun p : ℝ × ℝ ↦ riemannHeatMode ε α p.1 p.2 - riemannHeatMode ε α (-p.1) p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-α * x₀ / (2 * ε)))) := by
    have hsub := (tendsto_riemannHeatMode_quarterPlane hε hx₀ α).1.sub
      (tendsto_riemannHeatMode_quarterPlane hε hx₀ α).2
    rw [sub_zero] at hsub
    exact hsub
  have hw_lim : Tendsto (fun p : ℝ × ℝ ↦ riemannRobinHeatSol ε α β p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (Real.exp (-α * x₀ / (2 * ε)))) :=
    (riemannRobinHeatSol_tendsto_initial hε α β hx₀).1
  have hquot_lim : Tendsto
      (fun p : ℝ × ℝ ↦
        (riemannHeatMode ε α p.1 p.2 - riemannHeatMode ε α (-p.1) p.2) /
          riemannRobinHeatSol ε α β p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 1) := by
    have hq := hd_lim.div hw_lim (Real.exp_ne_zero _)
    rw [div_self (Real.exp_ne_zero _)] at hq
    exact hq
  have hcomb_lim : Tendsto
      (fun p : ℝ × ℝ ↦
        β + (α - β) * ((riemannHeatMode ε α p.1 p.2 - riemannHeatMode ε α (-p.1) p.2) /
          riemannRobinHeatSol ε α β p.1 p.2))
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 α) := by
    have hlim := (tendsto_const_nhds (x := β)).add (hquot_lim.const_mul (α - β))
    rw [show β + (α - β) * 1 = α by ring] at hlim
    exact hlim
  have hv_lim : Tendsto
      (fun p : ℝ × ℝ ↦ hopfColeVelocity ε (riemannRobinHeatSol ε α β) p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 α) := by
    refine hcomb_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact ((riemannRobinHeatSol_pos_and_hopfCole_bounds hε hp.2 α β hp.1.le).2.2.2.1).symm
  have hu_joint : Tendsto
      (fun p : ℝ × ℝ ↦ riemannViscousVelocity ε k j u₀_val u_b_val p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 u₀_val) := by
    have h1 := hv_lim.add_const ((-1 : ℝ) ^ (j + 1) * k)
    have hα_cancel : α + (-1 : ℝ) ^ (j + 1) * k = u₀_val := by
      dsimp only [α]
      rw [shiftedBurgersVel_def]
      ring
    rw [hα_cancel] at h1
    exact h1.congr fun p ↦ by
      rw [riemannViscousVelocity_def, viscousLevelSetVelocity_def]
  have hσ_joint : Tendsto
      (fun p : ℝ × ℝ ↦ riemannViscousStress ε k c j u₀_val u_b_val p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (levelSetStress k c j u₀_val)) := by
    have hcomp := (continuous_levelSetStress k c j).continuousAt.tendsto.comp hu_joint
    exact hcomp.congr fun p ↦ by
      dsimp only [Function.comp_def]
      unfold riemannViscousStress
      rw [viscousLevelSetStress_def, ← riemannViscousVelocity_def]
  have hslice := tendsto_prod_quarterPlane_of_x_pos hx₀
  have hu_t := hu_joint.comp hslice
  have hσ_t := hσ_joint.comp hslice
  exact ⟨hu_joint, hσ_joint, hu_t, hσ_t⟩

end Papers.arxiv_2408_08748
