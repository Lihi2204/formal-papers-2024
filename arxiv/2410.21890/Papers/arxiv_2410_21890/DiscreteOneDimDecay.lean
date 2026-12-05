module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_21890.DiscreteOneDim

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Discrete Lyapunov Decay, Taylor Residuals, and Section 4.1 Benchmark

This module completes the one-dimensional discrete Lyapunov decay theorem (`Parts III–IV` and the
exact non-exponential decay equality under energy-balancing feedback) and formalizes the analytical
1D test configuration of Herty, Hinzmann, Müller, and Thein (`arXiv:2410.21890v1`, Sections 3.1
and 4.1), including a non-vacuity witness on `Ω = [0, 1]` and a counterexample to the literal
CFL time-step typo on line 1329.

## Main declarations

* `Papers.arxiv_2410_21890.exists_forward_taylor_point`,
  `Papers.arxiv_2410_21890.exists_backward_taylor_point`,
  `Papers.arxiv_2410_21890.lagrangeXiPlus1D`,
  `Papers.arxiv_2410_21890.lagrangeXiMinus1D`, `Papers.arxiv_2410_21890.residual1D`: canonical
  Lagrange intermediate points on `[x_0, x_{M+1}]` and the combined six-term 1D residual
  `R^n(Δt, Δx; a, q)`.
* `Papers.arxiv_2410_21890.resEOneDim_eq_taylor`,
  `Papers.arxiv_2410_21890.discLyapunov1D_one_step_le`,
  `Papers.arxiv_2410_21890.discLyapunov1D_one_step_eq`,
  `Papers.arxiv_2410_21890.discLyapunov1D_nonexp_decay`,
  `Papers.arxiv_2410_21890.decay_discr_Lyapunov_theorem_1D`,
  `Papers.arxiv_2410_21890.equality_in_discr_rate_1D`: Parts III–IV of the discrete Lyapunov decay
  proof, exponential decay bound, and exact non-exponential decay identity under boundary balance.
* `Papers.arxiv_2410_21890.test1DW0`, `Papers.arxiv_2410_21890.test1DMu`,
  `Papers.arxiv_2410_21890.test1DControl`,
  `Papers.arxiv_2410_21890.resE2OneDim_le_grid_upper_bound`,
  `Papers.arxiv_2410_21890.test1D_sqrt_contraction_lt_one`,
  `Papers.arxiv_2410_21890.test1DControl_closed_loop_decay`,
  `Papers.arxiv_2410_21890.test1D_benchmark_nonvacuous`,
  `Papers.arxiv_2410_21890.literal_cfl_timestep_violates_cfl`: Section 4.1 analytical test
  configuration, third-order remainder upper bound, strict feedback contraction factor, joint
  non-vacuity witness on `[0, 1]`, and CFL time-step discrepancy check.

## Source correspondence

* Part III (`\label{eq:part3-1}`; with Taylor expansions of $\exp(\mu(x))$ evaluated on the
  ghost-extended
  stencil interval $[x_0, x_{M+1}] = [\overline{a} - \Delta x / 2, \overline{b} + \Delta x / 2]$
  where $\mathcal{E}_0$ and $\mathcal{E}_{M+1}$ are defined):
  `Papers.arxiv_2410_21890.lagrangeXiPlus1D`,
  `Papers.arxiv_2410_21890.lagrangeXiMinus1D`, `Papers.arxiv_2410_21890.residual1D`,
  `Papers.arxiv_2410_21890.resEOneDim_eq_taylor`,
  `Papers.arxiv_2410_21890.discLyapunov1D_one_step_le`,
  `Papers.arxiv_2410_21890.discLyapunov1D_one_step_eq`.
* Part IV, and
  `\label{equality_in_discr_rate}`: `Papers.arxiv_2410_21890.discLyapunov1D_nonexp_decay`,
  `Papers.arxiv_2410_21890.decay_discr_Lyapunov_theorem_1D`,
  `Papers.arxiv_2410_21890.equality_in_discr_rate_1D`.
* Section 4.1 (`\label{subsec:Analysis1D}`, remainder upper bound on line 1340, contraction
  bound on line 1429):
  `Papers.arxiv_2410_21890.test1DW0`, `Papers.arxiv_2410_21890.test1DMu`,
  `Papers.arxiv_2410_21890.test1DControl`,
  `Papers.arxiv_2410_21890.resE2OneDim_le_grid_upper_bound`,
  `Papers.arxiv_2410_21890.test1D_sqrt_contraction_lt_one`,
  `Papers.arxiv_2410_21890.test1DControl_closed_loop_decay`,
  `Papers.arxiv_2410_21890.test1D_benchmark_nonvacuous`,
  `Papers.arxiv_2410_21890.literal_cfl_timestep_violates_cfl`.

## Formalization Notes

* In Section 4.1 (`lines 1329–1330`), the text writes `Δt = CFL * a / Δx` with `CFL = 0.5` and
  `a = 2`, and states `Δt = Δx` and `λ = Δt / Δx = 1`. As proved in
  `literal_cfl_timestep_violates_cfl`, both `Δt = CFL * a / Δx` (giving `λ |a| = 2 / Δx² > 1` for
  `0 < Δx < √2`) and `λ = 1` (giving `λ |a| = 2 > 1`) violate the CFL bound `λ |a| ≤ 1`, whereas
  the dimensional formula `Δt = CFL * Δx / a = Δx / 4` yields `λ |a| = 0.5 ≤ 1`, matching Figure 1.
-/

@[expose] public section

namespace Papers.arxiv_2410_21890

open MeasureTheory Set

noncomputable section

private lemma mu_eq_affine_on_Icc {x₀ x₁ a C_L : ℝ} {μ : ℝ → ℝ} (ha : a ≠ 0)
    (hdiff : DifferentiableOn ℝ μ (Icc x₀ x₁))
    (hode : ∀ x ∈ Icc x₀ x₁, a * derivWithin μ (Icc x₀ x₁) x = -C_L) :
    ∀ x ∈ Icc x₀ x₁, μ x = μ x₀ - (C_L / a) * (x - x₀) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · ring
  · let g : ℝ → ℝ := fun y ↦ μ y + (C_L / a) * (y - x₀)
    have hg_cont : ContinuousOn g (Icc x₀ x) := by
      refine (hdiff.continuousOn.mono (Icc_subset_Icc_right hx.2)).add ?_
      fun_prop
    have hg_deriv : ∀ y ∈ Ioo x₀ x, HasDerivAt g 0 y := by
      intro y hy
      have hy_mem : y ∈ Icc x₀ x₁ := ⟨hy.1.le, hy.2.le.trans hx.2⟩
      have hnhds : Icc x₀ x₁ ∈ nhds y := Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)
      have hμ_at : DifferentiableAt ℝ μ y := (hdiff y hy_mem).differentiableAt hnhds
      have hdw : derivWithin μ (Icc x₀ x₁) y = deriv μ y := derivWithin_of_mem_nhds hnhds
      have hderiv_val : deriv μ y = -C_L / a := by
        have h1 := hode y hy_mem
        rw [hdw] at h1
        exact eq_div_of_mul_eq ha (by linarith)
      have hlin : HasDerivAt (fun z ↦ (C_L / a) * (z - x₀)) (C_L / a) y := by
        simpa using ((hasDerivAt_id y).sub_const x₀).const_mul (C_L / a)
      have hsum := hμ_at.hasDerivAt.add hlin
      rw [hderiv_val] at hsum
      convert hsum using 1
      ring
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hg_cont hg_deriv
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hgx : g x - g x₀ = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    simp only [g, sub_self, mul_zero, add_zero] at hgx
    linarith

private lemma exp_lagrange_order2 (z : ℝ) :
    ∃ θ ∈ uIcc 0 z,
      Real.exp z = 1 + z + z ^ 2 / 2 + Real.exp θ * z ^ 3 / 6 := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, left_mem_uIcc, by norm_num⟩
  have hstep : ∀ {p q p' q' : ℝ → ℝ} {y : ℝ}, y ≠ 0 →
      (∀ t, HasDerivAt p (p' t) t) → (∀ t, HasDerivAt q (q' t) t) →
      p 0 = 0 → q 0 = 0 →
      ∃ c ∈ uIoo 0 y, q y * p' c = p y * q' c := by
    intro p q p' q' y hy hp hq hp0 hq0
    have hlt : min 0 y < max 0 y := min_lt_max.mpr hy.symm
    have hp_cont : ContinuousOn p (uIcc 0 y) :=
      (Differentiable.continuous fun t ↦ (hp t).differentiableAt).continuousOn
    have hq_cont : ContinuousOn q (uIcc 0 y) :=
      (Differentiable.continuous fun t ↦ (hq t).differentiableAt).continuousOn
    obtain ⟨c, hc, hceq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope p p' hlt hp_cont
      (fun t _ ↦ hp t) q q' hq_cont (fun t _ ↦ hq t)
    refine ⟨c, hc, ?_⟩
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · simp only [min_eq_right hneg.le, max_eq_left hneg.le, hp0, hq0, zero_sub] at hceq
      linarith
    · simp only [min_eq_left hpos.le, max_eq_right hpos.le, hp0, hq0, sub_zero] at hceq
      linarith
  have hq2 : ∀ t, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    ring
  have hd1 : ∀ t, HasDerivAt (fun x ↦ Real.exp x - 1 - x - x ^ 2 / 2)
      (Real.exp t - 1 - t) t := fun t ↦
    (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub (hq2 t)
  have hq1 : ∀ t, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).div_const 6 using 1
    ring
  obtain ⟨c₁, hc₁, heq₁⟩ := hstep hz hd1 hq1 (by norm_num) (by norm_num)
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rw [h0, uIoo] at hc₁
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · simp [min_eq_right hneg.le, max_eq_left hneg.le] at hc₁
    · simp [min_eq_left hpos.le, max_eq_right hpos.le] at hc₁
  have hd2 : ∀ t, HasDerivAt (fun x ↦ Real.exp x - 1 - x) (Real.exp t - 1) t := fun t ↦
    ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
  obtain ⟨c₂, hc₂, heq₂⟩ := hstep hc₁_ne hd2 hq2 (by norm_num) (by norm_num)
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0
    rw [h0, uIoo] at hc₂
    rcases lt_or_gt_of_ne hc₁_ne with hneg | hpos
    · simp [min_eq_right hneg.le, max_eq_left hneg.le] at hc₂
    · simp [min_eq_left hpos.le, max_eq_right hpos.le] at hc₂
  have hd3 : ∀ t, HasDerivAt (fun x ↦ Real.exp x - 1) (Real.exp t) t := fun t ↦
    (Real.hasDerivAt_exp t).sub_const 1
  obtain ⟨c₃, hc₃, heq₃⟩ := hstep hc₂_ne hd3 hasDerivAt_id (by norm_num) (by norm_num)
  dsimp only [id] at heq₃
  have hc₃_mem : c₃ ∈ uIcc 0 z := by
    have hsub2 : uIcc 0 c₂ ⊆ uIcc 0 c₁ :=
      uIcc_subset_uIcc left_mem_uIcc (Ioo_subset_Icc_self hc₂)
    have hsub1 : uIcc 0 c₁ ⊆ uIcc 0 z :=
      uIcc_subset_uIcc left_mem_uIcc (Ioo_subset_Icc_self hc₁)
    exact hsub1 (hsub2 (Ioo_subset_Icc_self hc₃))
  refine ⟨c₃, hc₃_mem, ?_⟩
  have hc₂_val : Real.exp c₂ - 1 = Real.exp c₃ * c₂ := by linarith
  have hc₁_val : Real.exp c₁ - 1 - c₁ = Real.exp c₃ * (c₁ ^ 2 / 2) := by
    have hsub : c₂ * (Real.exp c₁ - 1 - c₁) = c₂ * (Real.exp c₃ * (c₁ ^ 2 / 2)) := by
      calc c₂ * (Real.exp c₁ - 1 - c₁) = (Real.exp c₂ - 1) * (c₁ ^ 2 / 2) := by linarith
        _ = (Real.exp c₃ * c₂) * (c₁ ^ 2 / 2) := by rw [hc₂_val]
        _ = c₂ * (Real.exp c₃ * (c₁ ^ 2 / 2)) := by ring
    exact mul_left_cancel₀ hc₂_ne hsub
  have hc₁_sq_ne : c₁ ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hc₁_ne) two_ne_zero
  have hz_val : Real.exp z - 1 - z - z ^ 2 / 2 = Real.exp c₃ * (z ^ 3 / 6) := by
    have hsub : (c₁ ^ 2 / 2) * (Real.exp z - 1 - z - z ^ 2 / 2) =
        (c₁ ^ 2 / 2) * (Real.exp c₃ * (z ^ 3 / 6)) := by
      calc (c₁ ^ 2 / 2) * (Real.exp z - 1 - z - z ^ 2 / 2)
          = (z ^ 3 / 6) * (Real.exp c₁ - 1 - c₁) := by linarith
        _ = (z ^ 3 / 6) * (Real.exp c₃ * (c₁ ^ 2 / 2)) := by rw [hc₁_val]
        _ = (c₁ ^ 2 / 2) * (Real.exp c₃ * (z ^ 3 / 6)) := by ring
    exact mul_left_cancel₀ hc₁_sq_ne hsub
  linarith

private lemma affine_exp_taylor_interval {xL xR μ₀ x₀ r : ℝ} {μ : ℝ → ℝ} (hLR : xL < xR)
    (haff : ∀ x ∈ Icc xL xR, μ x = μ₀ - r * (x - x₀)) :
    (∃ ξPlus ∈ Icc xL xR,
      Real.exp (μ xR) - Real.exp (μ xL) =
        -r * Real.exp (μ xR) * (xR - xL) - r ^ 2 * Real.exp (μ xR) * ((xR - xL) ^ 2 / 2) -
          r ^ 3 * Real.exp (μ ξPlus) * ((xR - xL) ^ 3 / 6)) ∧
    (∃ ξMinus ∈ Icc xL xR,
      Real.exp (μ xR) - Real.exp (μ xL) =
        -r * Real.exp (μ xL) * (xR - xL) + r ^ 2 * Real.exp (μ xL) * ((xR - xL) ^ 2 / 2) -
          r ^ 3 * Real.exp (μ ξMinus) * ((xR - xL) ^ 3 / 6)) := by
  let dx := xR - xL
  have hdx : 0 < dx := sub_pos.mpr hLR
  have hμL := haff xL ⟨le_rfl, hLR.le⟩
  have hμR := haff xR ⟨hLR.le, le_rfl⟩
  by_cases hr : r = 0
  · subst hr
    have heq : μ xL = μ xR := by linarith
    exact ⟨⟨xL, ⟨le_rfl, hLR.le⟩, by simp [heq]⟩, ⟨xL, ⟨le_rfl, hLR.le⟩, by simp [heq]⟩⟩
  · constructor
    · obtain ⟨θ, hθ, hexp⟩ := exp_lagrange_order2 (r * dx)
      have hr_ne : r * dx ≠ 0 := mul_ne_zero hr hdx.ne'
      let t := θ / (r * dx)
      have ht : t ∈ Icc 0 1 := by
        rcases lt_or_gt_of_ne hr_ne with hneg | hpos
        · rw [uIcc_of_ge hneg.le] at hθ
          exact ⟨div_nonneg_of_nonpos hθ.2 hneg.le, (div_le_one_of_neg hneg).mpr hθ.1⟩
        · rw [uIcc_of_le hpos.le] at hθ
          exact ⟨div_nonneg hθ.1 hpos.le, (div_le_one hpos).mpr hθ.2⟩
      let ξ := xR - t * dx
      have hξ_mem : ξ ∈ Icc xL xR :=
        ⟨by nlinarith [ht.2, show xR - xL = dx from rfl], by nlinarith [ht.1]⟩
      refine ⟨ξ, hξ_mem, ?_⟩
      have hμξ := haff ξ hξ_mem
      have hdiffL : μ xL = μ xR + r * dx := by
        rw [hμL, hμR]
        simp only [dx]
        ring
      have hdiffξ : μ ξ = μ xR + θ := by
        have ht_mul : t * (r * dx) = θ := div_mul_cancel₀ θ hr_ne
        have : μ₀ - r * (ξ - x₀) = (μ₀ - r * (xR - x₀)) + t * (r * dx) := by
          simp only [ξ]
          ring
        linarith
      rw [hdiffL, hdiffξ, Real.exp_add, Real.exp_add, hexp]
      simp only [dx]
      ring
    · obtain ⟨θ, hθ, hexp⟩ := exp_lagrange_order2 (-r * dx)
      have hr_ne : -r * dx ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hr) hdx.ne'
      let t := θ / (-r * dx)
      have ht : t ∈ Icc 0 1 := by
        rcases lt_or_gt_of_ne hr_ne with hneg | hpos
        · rw [uIcc_of_ge hneg.le] at hθ
          exact ⟨div_nonneg_of_nonpos hθ.2 hneg.le, (div_le_one_of_neg hneg).mpr hθ.1⟩
        · rw [uIcc_of_le hpos.le] at hθ
          exact ⟨div_nonneg hθ.1 hpos.le, (div_le_one hpos).mpr hθ.2⟩
      let ξ := xL + t * dx
      have hξ_mem : ξ ∈ Icc xL xR :=
        ⟨by nlinarith [ht.1], by nlinarith [ht.2, show xR - xL = dx from rfl]⟩
      refine ⟨ξ, hξ_mem, ?_⟩
      have hμξ := haff ξ hξ_mem
      have hdiffR : μ xR = μ xL + (-r * dx) := by
        rw [hμL, hμR]
        simp only [dx]
        ring
      have hdiffξ : μ ξ = μ xL + θ := by
        have ht_mul : t * (-r * dx) = θ := div_mul_cancel₀ θ hr_ne
        have : μ₀ - r * (ξ - x₀) = (μ₀ - r * (xL - x₀)) + t * (-r * dx) := by
          simp only [ξ]
          ring
        linarith
      rw [hdiffR, hdiffξ, Real.exp_add, Real.exp_add, hexp]
      simp only [dx]
      ring

/-- Unconditional existence of a forward-difference Lagrange intermediate point `ξPlus` for cell
`i`, lying in `[x_i, x_{i+1}]` and satisfying the third-order Taylor identity whenever the mesh and
weight hypotheses hold. -/
theorem exists_forward_taylor_point (aBar bBar C_L a : ℝ) (M : ℕ) (μ : ℝ → ℝ) (i : ℕ) :
    ∃ ξ : ℝ,
      aBar < bBar → 0 < M → a ≠ 0 → i ∈ Finset.Icc 1 M →
        DifferentiableOn ℝ μ
          (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) →
        (∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
          a * derivWithin μ
            (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L) →
        ξ ∈ Icc (cellCenter1D aBar bBar M i) (cellCenter1D aBar bBar M (i + 1)) ∧
        expWeight1D aBar bBar M μ (i + 1) - expWeight1D aBar bBar M μ i =
          -(C_L / a) * expWeight1D aBar bBar M μ (i + 1) * gridDx aBar bBar M -
            (C_L / a) ^ 2 * expWeight1D aBar bBar M μ (i + 1) * (gridDx aBar bBar M ^ 2 / 2) -
            (C_L / a) ^ 3 * Real.exp (μ ξ) * (gridDx aBar bBar M ^ 3 / 6) := by
  classical
  by_cases hcond : aBar < bBar ∧ 0 < M ∧ a ≠ 0 ∧ i ∈ Finset.Icc 1 M ∧
      DifferentiableOn ℝ μ (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) ∧
      (∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
        a * derivWithin μ
          (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
  · rcases hcond with ⟨hab, hM, ha, hi, hdiff, hode⟩
    rcases Finset.mem_Icc.mp hi with ⟨_, hiM⟩
    have hlt : cellCenter1D aBar bBar M i < cellCenter1D aBar bBar M (i + 1) :=
      cellCenter1D_strictMono hab hM (Nat.lt_succ_self i)
    have hsub : Icc (cellCenter1D aBar bBar M i) (cellCenter1D aBar bBar M (i + 1)) ⊆
        Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)) :=
      Icc_subset_Icc (cellCenter1D_le_of_le hab hM (Nat.zero_le i))
        (cellCenter1D_le_of_le hab hM (Nat.succ_le_succ hiM))
    have haff := fun x hx ↦ mu_eq_affine_on_Icc ha hdiff hode x (hsub hx)
    obtain ⟨ξ, hξ, heq⟩ := (affine_exp_taylor_interval hlt haff).1
    rw [cellCenter1D_succ_sub] at heq
    exact ⟨ξ, fun _ _ _ _ _ _ ↦ ⟨hξ, heq⟩⟩
  · exact ⟨cellCenter1D aBar bBar M i, fun h1 h2 h3 h4 h5 h6 ↦
      False.elim (hcond ⟨h1, h2, h3, h4, h5, h6⟩)⟩

/-- Unconditional existence of a backward-difference Lagrange intermediate point `ξMinus` for cell
`i`, lying in `[x_{i-1}, x_i]` and satisfying the third-order Taylor identity whenever the mesh and
weight hypotheses hold. -/
theorem exists_backward_taylor_point (aBar bBar C_L a : ℝ) (M : ℕ) (μ : ℝ → ℝ) (i : ℕ) :
    ∃ ξ : ℝ,
      aBar < bBar → 0 < M → a ≠ 0 → i ∈ Finset.Icc 1 M →
        DifferentiableOn ℝ μ
          (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) →
        (∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
          a * derivWithin μ
            (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L) →
        ξ ∈ Icc (cellCenter1D aBar bBar M (i - 1)) (cellCenter1D aBar bBar M i) ∧
        expWeight1D aBar bBar M μ i - expWeight1D aBar bBar M μ (i - 1) =
          -(C_L / a) * expWeight1D aBar bBar M μ (i - 1) * gridDx aBar bBar M +
            (C_L / a) ^ 2 * expWeight1D aBar bBar M μ (i - 1) * (gridDx aBar bBar M ^ 2 / 2) -
            (C_L / a) ^ 3 * Real.exp (μ ξ) * (gridDx aBar bBar M ^ 3 / 6) := by
  classical
  by_cases hcond : aBar < bBar ∧ 0 < M ∧ a ≠ 0 ∧ i ∈ Finset.Icc 1 M ∧
      DifferentiableOn ℝ μ (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) ∧
      (∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
        a * derivWithin μ
          (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
  · rcases hcond with ⟨hab, hM, ha, hi, hdiff, hode⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiM⟩
    have hlt : cellCenter1D aBar bBar M (i - 1) < cellCenter1D aBar bBar M i :=
      cellCenter1D_strictMono hab hM (by omega)
    have hsub : Icc (cellCenter1D aBar bBar M (i - 1)) (cellCenter1D aBar bBar M i) ⊆
        Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)) :=
      Icc_subset_Icc (cellCenter1D_le_of_le hab hM (Nat.zero_le _))
        (cellCenter1D_le_of_le hab hM (by omega))
    have haff := fun x hx ↦ mu_eq_affine_on_Icc ha hdiff hode x (hsub hx)
    obtain ⟨ξ, hξ, heq⟩ := (affine_exp_taylor_interval hlt haff).2
    have hdx_sub : cellCenter1D aBar bBar M i - cellCenter1D aBar bBar M (i - 1) =
        gridDx aBar bBar M := by
      simpa [Nat.sub_add_cancel hi1] using cellCenter1D_succ_sub aBar bBar M (i - 1)
    rw [hdx_sub] at heq
    exact ⟨ξ, fun _ _ _ _ _ _ ↦ ⟨hξ, heq⟩⟩
  · exact ⟨cellCenter1D aBar bBar M (i - 1), fun h1 h2 h3 h4 h5 h6 ↦
      False.elim (hcond ⟨h1, h2, h3, h4, h5, h6⟩)⟩

/-- Canonical forward-difference Lagrange intermediate point `ξ_i⁺ ∈ [x_i, x_{i+1}]` for the
exponential weight `exp (μ x)`. -/
def lagrangeXiPlus1D (aBar bBar C_L a : ℝ) (M : ℕ) (μ : ℝ → ℝ) (i : ℕ) : ℝ :=
  Classical.choose (exists_forward_taylor_point aBar bBar C_L a M μ i)

/-- Canonical backward-difference Lagrange intermediate point `ξ_i⁻ ∈ [x_{i-1}, x_i]` for the
exponential weight `exp (μ x)`. -/
def lagrangeXiMinus1D (aBar bBar C_L a : ℝ) (M : ℕ) (μ : ℝ → ℝ) (i : ℕ) : ℝ :=
  Classical.choose (exists_backward_taylor_point aBar bBar C_L a M μ i)

/-- Specification of `lagrangeXiPlus1D`: lies in `[x_i, x_{i+1}]` and satisfies the exact
third-order Taylor expansion of `E_{i+1} - E_i`. -/
theorem lagrangeXiPlus1D_spec {aBar bBar C_L a : ℝ} {M : ℕ} {μ : ℝ → ℝ} {i : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (ha : a ≠ 0) (hi : i ∈ Finset.Icc 1 M)
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L) :
    lagrangeXiPlus1D aBar bBar C_L a M μ i ∈
        Icc (cellCenter1D aBar bBar M i) (cellCenter1D aBar bBar M (i + 1)) ∧
      expWeight1D aBar bBar M μ (i + 1) - expWeight1D aBar bBar M μ i =
        -(C_L / a) * expWeight1D aBar bBar M μ (i + 1) * gridDx aBar bBar M -
          (C_L / a) ^ 2 * expWeight1D aBar bBar M μ (i + 1) * (gridDx aBar bBar M ^ 2 / 2) -
          (C_L / a) ^ 3 * Real.exp (μ (lagrangeXiPlus1D aBar bBar C_L a M μ i)) *
            (gridDx aBar bBar M ^ 3 / 6) :=
  Classical.choose_spec (exists_forward_taylor_point aBar bBar C_L a M μ i)
    hab hM ha hi hdiff hode

/-- Specification of `lagrangeXiMinus1D`: lies in `[x_{i-1}, x_i]` and satisfies the exact
third-order Taylor expansion of `E_i - E_{i-1}`. -/
theorem lagrangeXiMinus1D_spec {aBar bBar C_L a : ℝ} {M : ℕ} {μ : ℝ → ℝ} {i : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (ha : a ≠ 0) (hi : i ∈ Finset.Icc 1 M)
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L) :
    lagrangeXiMinus1D aBar bBar C_L a M μ i ∈
        Icc (cellCenter1D aBar bBar M (i - 1)) (cellCenter1D aBar bBar M i) ∧
      expWeight1D aBar bBar M μ i - expWeight1D aBar bBar M μ (i - 1) =
        -(C_L / a) * expWeight1D aBar bBar M μ (i - 1) * gridDx aBar bBar M +
          (C_L / a) ^ 2 * expWeight1D aBar bBar M μ (i - 1) * (gridDx aBar bBar M ^ 2 / 2) -
          (C_L / a) ^ 3 * Real.exp (μ (lagrangeXiMinus1D aBar bBar C_L a M μ i)) *
            (gridDx aBar bBar M ^ 3 / 6) :=
  Classical.choose_spec (exists_backward_taylor_point aBar bBar C_L a M μ i)
    hab hM ha hi hdiff hode

/-- Canonical six-term 1D discrete Lyapunov residual `R^n(Δt, Δx; a, q)` evaluated at the canonical
Lagrange intermediate points `lagrangeXiPlus1D` and `lagrangeXiMinus1D`. -/
def residual1D (aBar bBar : ℝ) (M : ℕ) (dt C_L a q : ℝ) (μ : ℝ → ℝ)
    (u : ℝ) (w : ℕ → ℝ) : ℝ :=
  resTotal1D M dt (gridDx aBar bBar M) C_L a q μ
    (lagrangeXiPlus1D aBar bBar C_L a M μ)
    (lagrangeXiMinus1D aBar bBar C_L a M μ)
    u (expWeight1D aBar bBar M μ) w

/-- Exact Taylor decomposition of `resEOneDim` into `-C_L L^n + R_0^n Δx + R_{E,1}^n Δx^2
+ R_{E,2}^n Δx^3`. -/
theorem resEOneDim_eq_taylor {aBar bBar C_L a : ℝ} {M : ℕ} (hab : aBar < bBar) (hM : 0 < M)
    (ha : a ≠ 0) {μ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
    (w : ℕ → ℝ) :
    let E := expWeight1D aBar bBar M μ
    let dx := gridDx aBar bBar M
    resEOneDim M a E w =
      -C_L * discLyapunov1D M dx E w +
        res0OneDim M C_L E w * dx +
        resE1OneDim M C_L a E w * dx ^ 2 +
        resE2OneDim M C_L a μ (lagrangeXiPlus1D aBar bBar C_L a M μ)
          (lagrangeXiMinus1D aBar bBar C_L a M μ) w * dx ^ 3 := by
  intro E dx
  have hpoint : ∀ i ∈ Finset.Icc 1 M,
      (a / 2) * ((w (i + 1)) ^ 2 * (E (i + 1) - E i) + (w (i - 1)) ^ 2 * (E i - E (i - 1))) =
        (-(C_L / 2) * dx) * ((w (i + 1)) ^ 2 * E (i + 1) + (w (i - 1)) ^ 2 * E (i - 1)) +
        (-(C_L ^ 2 / (4 * a)) * dx ^ 2) *
          ((w (i + 1)) ^ 2 * E (i + 1) - (w (i - 1)) ^ 2 * E (i - 1)) +
        (-(1 / 12) * (C_L ^ 3 / a ^ 2) * dx ^ 3) *
          ((w (i + 1)) ^ 2 * Real.exp (μ (lagrangeXiPlus1D aBar bBar C_L a M μ i)) +
            (w (i - 1)) ^ 2 * Real.exp (μ (lagrangeXiMinus1D aBar bBar C_L a M μ i))) := by
    intro i hi
    have hp := (lagrangeXiPlus1D_spec hab hM ha hi hdiff hode).2
    have hm := (lagrangeXiMinus1D_spec hab hM ha hi hdiff hode).2
    change (a / 2) * ((w (i + 1)) ^ 2 * (expWeight1D aBar bBar M μ (i + 1) -
          expWeight1D aBar bBar M μ i) +
        (w (i - 1)) ^ 2 * (expWeight1D aBar bBar M μ i -
          expWeight1D aBar bBar M μ (i - 1))) = _
    rw [hp, hm]
    simp only [E, dx]
    field_simp [ha]
    ring
  rw [resEOneDim_def, Finset.mul_sum, Finset.sum_congr rfl hpoint, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_succ_add_pred_1D hM (fun k ↦ (w k) ^ 2 * E k),
    sum_Icc_succ_sub_pred_1D hM (fun k ↦ (w k) ^ 2 * E k),
    discLyapunov1D_def, ← Finset.sum_mul]
  simp only [res0OneDim_def, resE1OneDim_def, resE2OneDim_def]
  ring

/-- One-step discrete Lyapunov decay inequality `(L^{n+1} - L^n) / dt ≤ -C_L L^n + R^n`. -/
theorem discLyapunov1D_one_step_le {aBar bBar dt C_L a q u : ℝ} {M : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (hdt : dt ≠ 0) (ha : a ≠ 0) {μ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
    (w wNext : ℕ → ℝ)
    (hstep : ∀ i ∈ Finset.Icc 1 M, wNext i = threePointStep (dt / gridDx aBar bBar M) a q w i)
    (hbc : ghostBoundaryCond1D M a u w)
    (hu : controlDissipationLe1D M a u (expWeight1D aBar bBar M μ) w) :
    let E := expWeight1D aBar bBar M μ
    let dx := gridDx aBar bBar M
    (discLyapunov1D M dx E wNext - discLyapunov1D M dx E w) / dt ≤
      -C_L * discLyapunov1D M dx E w + residual1D aBar bBar M dt C_L a q μ u w := by
  intro E dx
  have hdx : dx ≠ 0 := gridDx_ne_zero hab hM
  have hp2 := discLyapunov1D_diff_le_part2 hM hdt hdx ha q u E w wNext hstep hbc hu
  have hp3 := resEOneDim_eq_taylor hab hM ha hdiff hode w
  dsimp only at hp3
  simp only [residual1D, resTotal1D_def, E, dx] at hp2 hp3 ⊢
  linarith

/-- Exact one-step discrete Lyapunov identity `(L^{n+1} - L^n) / dt = -C_L L^n + R^n` when
boundary energy balance `controlDissipationEq1D` holds. -/
theorem discLyapunov1D_one_step_eq {aBar bBar dt C_L a q u : ℝ} {M : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (hdt : dt ≠ 0) (ha : a ≠ 0) {μ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
    (w wNext : ℕ → ℝ)
    (hstep : ∀ i ∈ Finset.Icc 1 M, wNext i = threePointStep (dt / gridDx aBar bBar M) a q w i)
    (hbc : ghostBoundaryCond1D M a u w)
    (hu : controlDissipationEq1D M a u (expWeight1D aBar bBar M μ) w) :
    let E := expWeight1D aBar bBar M μ
    let dx := gridDx aBar bBar M
    (discLyapunov1D M dx E wNext - discLyapunov1D M dx E w) / dt =
      -C_L * discLyapunov1D M dx E w + residual1D aBar bBar M dt C_L a q μ u w := by
  intro E dx
  have hdx : dx ≠ 0 := gridDx_ne_zero hab hM
  have hp2 := discLyapunov1D_diff_eq_part2 hM hdt hdx ha q u E w wNext hstep hbc hu
  have hp3 := resEOneDim_eq_taylor hab hM ha hdiff hode w
  dsimp only at hp3
  simp only [residual1D, resTotal1D_def, E, dx] at hp2 hp3 ⊢
  linarith

private lemma sum_Icc_duhamel_shift (n : ℕ) (α : ℝ) (R : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 (n + 1), α ^ (j - 1) * R (n + 1 - j) =
      R n + α * ∑ i ∈ Finset.Icc 1 n, α ^ (i - 1) * R (n - i) := by
  have hbij : ∑ i ∈ Finset.Icc 1 n, α ^ i * R (n - i) =
      ∑ j ∈ Finset.Icc 2 (n + 1), α ^ (j - 1) * R (n + 1 - j) := by
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h
      omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj2, hjn1⟩
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i _
      simp
  have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul,
    Nat.add_sub_cancel_right, Finset.mul_sum]
  have hmul : (∑ i ∈ Finset.Icc 1 n, α * (α ^ (i - 1) * R (n - i))) =
      ∑ i ∈ Finset.Icc 1 n, α ^ i * R (n - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
    have hpow : α * α ^ (i - 1) = α ^ i := by
      conv_rhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
    rw [← mul_assoc, hpow]
  rw [hmul, hbij]

private lemma discrete_duhamel_le (L R : ℕ → ℝ) {α : ℝ} (dt : ℝ) (hα : 0 ≤ α) (n : ℕ)
    (hstep : ∀ m < n, L (m + 1) ≤ α * L m + dt * R m) :
    L n ≤ α ^ n * L 0 + dt * ∑ i ∈ Finset.Icc 1 n, α ^ (i - 1) * R (n - i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := ih fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)
    have hlast := hstep k (Nat.lt_succ_self k)
    have hmul := mul_le_mul_of_nonneg_left hk hα
    rw [sum_Icc_duhamel_shift]
    calc L (k + 1) ≤ α * L k + dt * R k := hlast
      _ ≤ α * (α ^ k * L 0 + dt * ∑ i ∈ Finset.Icc 1 k, α ^ (i - 1) * R (k - i)) + dt * R k := by
        linarith
      _ = α ^ (k + 1) * L 0 +
          dt * (R k + α * ∑ i ∈ Finset.Icc 1 k, α ^ (i - 1) * R (k - i)) := by
        ring

private lemma discrete_duhamel_eq (L R : ℕ → ℝ) (α dt : ℝ) (n : ℕ)
    (hstep : ∀ m < n, L (m + 1) = α * L m + dt * R m) :
    L n = α ^ n * L 0 + dt * ∑ i ∈ Finset.Icc 1 n, α ^ (i - 1) * R (n - i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [hstep k (Nat.lt_succ_self k), ih fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm),
      sum_Icc_duhamel_shift]
    ring

/-- Non-exponential discrete Lyapunov decay bound: when `0 < dt` and `0 < 1 - C_L * dt`, the
discrete Lyapunov functional satisfies
`L^n ≤ (1 - C_L dt)^n L^0 + dt ∑_{i=1}^n (1 - C_L dt)^{i-1} R^{n-i}`. -/
theorem discLyapunov1D_nonexp_decay {aBar bBar dt C_L a q : ℝ} {M n : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (hdt : 0 < dt) (hCL_dt : 0 < 1 - C_L * dt) (ha : a ≠ 0)
    {μ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
    (u : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hstep : ∀ m < n, ∀ i ∈ Finset.Icc 1 M,
      w (m + 1) i = threePointStep (dt / gridDx aBar bBar M) a q (w m) i)
    (hbc : ∀ m < n, ghostBoundaryCond1D M a (u m) (w m))
    (hu : ∀ m < n, controlDissipationLe1D M a (u m) (expWeight1D aBar bBar M μ) (w m)) :
    let E := expWeight1D aBar bBar M μ
    let dx := gridDx aBar bBar M
    discLyapunov1D M dx E (w n) ≤
      (1 - C_L * dt) ^ n * discLyapunov1D M dx E (w 0) +
        dt * ∑ i ∈ Finset.Icc 1 n,
          (1 - C_L * dt) ^ (i - 1) *
            residual1D aBar bBar M dt C_L a q μ (u (n - i)) (w (n - i)) := by
  intro E dx
  refine discrete_duhamel_le (fun m ↦ discLyapunov1D M dx E (w m))
    (fun m ↦ residual1D aBar bBar M dt C_L a q μ (u m) (w m)) dt hCL_dt.le n fun m hm ↦ ?_
  have hone := discLyapunov1D_one_step_le hab hM hdt.ne' ha hdiff hode (w m) (w (m + 1))
    (hstep m hm) (hbc m hm) (hu m hm)
  dsimp only at hone
  have hmul := (div_le_iff₀ hdt).mp hone
  change discLyapunov1D M (gridDx aBar bBar M) (expWeight1D aBar bBar M μ) (w (m + 1)) ≤
    (1 - C_L * dt) * discLyapunov1D M (gridDx aBar bBar M) (expWeight1D aBar bBar M μ) (w m) +
      dt * residual1D aBar bBar M dt C_L a q μ (u m) (w m)
  linarith

/-- **One-dimensional discrete Lyapunov decay**: along any trajectory of the 3-point viscous
finite-volume scheme satisfying the ghost boundary realization and boundary dissipation condition,
the discrete Lyapunov functional obeys the exponential decay bound
`L^n ≤ exp(-C_L n dt) L^0 + dt ∑_{i=1}^n exp(-C_L (i - 1) dt) R^{n-i}`. -/
theorem decay_discr_Lyapunov_theorem_1D {aBar bBar dt C_L a q : ℝ} {M n : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (hdt : 0 < dt) (ha : a ≠ 0)
    {μ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
    (u : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hstep : ∀ m < n, ∀ i ∈ Finset.Icc 1 M,
      w (m + 1) i = threePointStep (dt / gridDx aBar bBar M) a q (w m) i)
    (hbc : ∀ m < n, ghostBoundaryCond1D M a (u m) (w m))
    (hu : ∀ m < n, controlDissipationLe1D M a (u m) (expWeight1D aBar bBar M μ) (w m)) :
    let E := expWeight1D aBar bBar M μ
    let dx := gridDx aBar bBar M
    discLyapunov1D M dx E (w n) ≤
      Real.exp (-C_L * (n : ℝ) * dt) * discLyapunov1D M dx E (w 0) +
        dt * ∑ i ∈ Finset.Icc 1 n,
          Real.exp (-C_L * ((i : ℝ) - 1) * dt) *
            residual1D aBar bBar M dt C_L a q μ (u (n - i)) (w (n - i)) := by
  intro E dx
  have hdx_pos : 0 < dx := gridDx_pos hab hM
  have hduhamel := discrete_duhamel_le
    (fun m ↦ discLyapunov1D M dx E (w m))
    (fun m ↦ residual1D aBar bBar M dt C_L a q μ (u m) (w m))
    (α := Real.exp (-C_L * dt)) dt (Real.exp_pos _).le n fun m hm ↦ by
      have hone := discLyapunov1D_one_step_le hab hM hdt.ne' ha hdiff hode (w m) (w (m + 1))
        (hstep m hm) (hbc m hm) (hu m hm)
      dsimp only at hone
      have hmul := (div_le_iff₀ hdt).mp hone
      have hLm_nonneg : 0 ≤ discLyapunov1D M dx E (w m) :=
        discLyapunov1D_nonneg M hdx_pos.le (fun j _ ↦ (expWeight1D_pos j).le) (w m)
      have hexp_ge : 1 - C_L * dt ≤ Real.exp (-C_L * dt) := by
        linarith [Real.add_one_le_exp (-C_L * dt)]
      have hprod : (1 - C_L * dt) * discLyapunov1D M dx E (w m) ≤
          Real.exp (-C_L * dt) * discLyapunov1D M dx E (w m) :=
        mul_le_mul_of_nonneg_right hexp_ge hLm_nonneg
      change discLyapunov1D M (gridDx aBar bBar M) (expWeight1D aBar bBar M μ) (w (m + 1)) ≤
        Real.exp (-C_L * dt) *
            discLyapunov1D M (gridDx aBar bBar M) (expWeight1D aBar bBar M μ) (w m) +
          dt * residual1D aBar bBar M dt C_L a q μ (u m) (w m)
      dsimp only [E, dx] at hprod
      linarith
  have hpow0 : Real.exp (-C_L * dt) ^ n = Real.exp (-C_L * (n : ℝ) * dt) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum_eq :
      (∑ i ∈ Finset.Icc 1 n,
          Real.exp (-C_L * dt) ^ (i - 1) *
            residual1D aBar bBar M dt C_L a q μ (u (n - i)) (w (n - i))) =
        ∑ i ∈ Finset.Icc 1 n,
          Real.exp (-C_L * ((i : ℝ) - 1) * dt) *
            residual1D aBar bBar M dt C_L a q μ (u (n - i)) (w (n - i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
    congr 1
    rw [← Real.exp_nat_mul, Nat.cast_sub hi1, Nat.cast_one]
    congr 1
    ring
  rw [hpow0, hsum_eq] at hduhamel
  exact hduhamel

/-- **Exact non-exponential discrete decay identity**: when the inflow control achieves exact
boundary energy balance (`controlDissipationEq1D`) at every step `m < n`, exact equality holds in
the non-exponential discrete Lyapunov decay formula. -/
theorem equality_in_discr_rate_1D {aBar bBar dt C_L a q : ℝ} {M n : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (hdt : dt ≠ 0) (ha : a ≠ 0)
    {μ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ μ
      (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    (hode : ∀ x ∈ Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)),
      a * derivWithin μ
        (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))) x = -C_L)
    (u : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hstep : ∀ m < n, ∀ i ∈ Finset.Icc 1 M,
      w (m + 1) i = threePointStep (dt / gridDx aBar bBar M) a q (w m) i)
    (hbc : ∀ m < n, ghostBoundaryCond1D M a (u m) (w m))
    (hu : ∀ m < n, controlDissipationEq1D M a (u m) (expWeight1D aBar bBar M μ) (w m)) :
    let E := expWeight1D aBar bBar M μ
    let dx := gridDx aBar bBar M
    discLyapunov1D M dx E (w n) =
      (1 - C_L * dt) ^ n * discLyapunov1D M dx E (w 0) +
        dt * ∑ i ∈ Finset.Icc 1 n,
          (1 - C_L * dt) ^ (i - 1) *
            residual1D aBar bBar M dt C_L a q μ (u (n - i)) (w (n - i)) := by
  intro E dx
  refine discrete_duhamel_eq (fun m ↦ discLyapunov1D M dx E (w m))
    (fun m ↦ residual1D aBar bBar M dt C_L a q μ (u m) (w m)) (1 - C_L * dt) dt n fun m hm ↦ ?_
  have hone := discLyapunov1D_one_step_eq hab hM hdt ha hdiff hode (w m) (w (m + 1))
    (hstep m hm) (hbc m hm) (hu m hm)
  dsimp only at hone
  have hmul := (div_eq_iff hdt).mp hone
  change discLyapunov1D M (gridDx aBar bBar M) (expWeight1D aBar bBar M μ) (w (m + 1)) =
    (1 - C_L * dt) * discLyapunov1D M (gridDx aBar bBar M) (expWeight1D aBar bBar M μ) (w m) +
      dt * residual1D aBar bBar M dt C_L a q μ (u m) (w m)
  linarith

/-! ### 5. Analytical 1D Test Configuration and Non-Vacuity Witness -/

/-- Sinusoidal 1D benchmark initial condition `w_0(x) = sin(2π x)`. -/
def test1DW0 (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x)

/-- Linear Lyapunov weight exponent `μ(x) = -(C_L / a) x` for the 1D analytical test problem. -/
def test1DMu (C_L a x : ℝ) : ℝ :=
  -(C_L / a) * x

/-- Energy-balancing feedback control `u = √(w_{M+1}^2 (E_M + E_{M+1}) / (E_0 + E_1))` for
positive advection velocity `0 < a`. -/
def test1DControl (M : ℕ) (E : ℕ → ℝ) (wOutflow : ℝ) : ℝ :=
  Real.sqrt (wOutflow ^ 2 * ((E M + E (M + 1)) / (E 0 + E 1)))

/-- Pointwise derivative of `test1DMu C_L a` equals `-(C_L / a)`. -/
theorem hasDerivAt_test1DMu (C_L a x : ℝ) :
    HasDerivAt (test1DMu C_L a) (-(C_L / a)) x := by
  change HasDerivAt (fun y ↦ -(C_L / a) * y) (-(C_L / a)) x
  simpa using (hasDerivAt_id x).const_mul (-(C_L / a))

/-- `test1DMu C_L a` satisfies the global ODE `a * deriv (test1DMu C_L a) x = -C_L` whenever
`a ≠ 0`. -/
theorem test1DMu_ode (C_L : ℝ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    a * deriv (test1DMu C_L a) x = -C_L := by
  rw [(hasDerivAt_test1DMu C_L a x).deriv]
  field_simp [ha]

/-- `test1DMu C_L a` is differentiable and satisfies `a * derivWithin (test1DMu C_L a) (Icc A B) x
= -C_L` on every interval `[A, B]` with `A < B` when `a ≠ 0`. -/
theorem test1DMu_derivWithin_Icc {A B C_L a : ℝ} (hAB : A < B) (ha : a ≠ 0) :
    DifferentiableOn ℝ (test1DMu C_L a) (Icc A B) ∧
      ∀ x ∈ Icc A B, a * derivWithin (test1DMu C_L a) (Icc A B) x = -C_L := by
  have hu : UniqueDiffOn ℝ (Icc A B) := uniqueDiffOn_Icc hAB
  refine ⟨fun x _ ↦ (hasDerivAt_test1DMu C_L a x).differentiableAt.differentiableWithinAt,
    fun x hx ↦ ?_⟩
  rw [(hasDerivAt_test1DMu C_L a x).hasDerivWithinAt.derivWithin (hu x hx)]
  field_simp [ha]

/-- For `0 < a` and positive weights `E`, `test1DControl` achieves exact equality in the discrete
boundary dissipation condition (`controlDissipationEq1D`). -/
theorem test1DControl_dissipation_eq (M : ℕ) {a : ℝ} (ha : 0 < a) {E : ℕ → ℝ}
    (hE01 : 0 < E 0 + E 1) (hEM : 0 ≤ E M + E (M + 1)) (w : ℕ → ℝ) :
    controlDissipationEq1D M a (test1DControl M E (w (M + 1))) E w := by
  refine ⟨fun _ ↦ ?_, fun hneg ↦ False.elim (lt_asymm ha hneg)⟩
  have hnonneg : 0 ≤ (w (M + 1)) ^ 2 * ((E M + E (M + 1)) / (E 0 + E 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg hEM hE01.le)
  rw [test1DControl, Real.sq_sqrt hnonneg]
  field_simp [hE01.ne']

/-- Strict feedback contraction factor `(E_M + E_{M+1}) / (E_0 + E_1) < 1` and
`√((E_M + E_{M+1}) / (E_0 + E_1)) < 1` for `test1DMu` when `aBar < bBar`, `0 < M`, `0 < a`, and
`0 < C_L`. -/
theorem test1D_sqrt_contraction_lt_one {aBar bBar C_L a : ℝ} {M : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (ha : 0 < a) (hCL : 0 < C_L) :
    let E := expWeight1D aBar bBar M (test1DMu C_L a)
    (E M + E (M + 1)) / (E 0 + E 1) < 1 ∧
      Real.sqrt ((E M + E (M + 1)) / (E 0 + E 1)) < 1 := by
  intro E
  have hanti : StrictAnti (test1DMu C_L a) := by
    intro x y hxy
    simp only [test1DMu]
    have hneg : -(C_L / a) < 0 := neg_lt_zero.mpr (div_pos hCL ha)
    exact mul_lt_mul_of_neg_left hxy hneg
  have hx0M : cellCenter1D aBar bBar M 0 < cellCenter1D aBar bBar M M :=
    cellCenter1D_strictMono hab hM hM
  have hx1M1 : cellCenter1D aBar bBar M 1 < cellCenter1D aBar bBar M (M + 1) :=
    cellCenter1D_strictMono hab hM (Nat.succ_lt_succ hM)
  have hEM0 : E M < E 0 := Real.exp_lt_exp.mpr (hanti hx0M)
  have hEM1 : E (M + 1) < E 1 := Real.exp_lt_exp.mpr (hanti hx1M1)
  have hE01_pos : 0 < E 0 + E 1 := add_pos (expWeight1D_pos 0) (expWeight1D_pos 1)
  have hEM_pos : 0 < E M + E (M + 1) := add_pos (expWeight1D_pos M) (expWeight1D_pos (M + 1))
  have hratio_lt : (E M + E (M + 1)) / (E 0 + E 1) < 1 :=
    (div_lt_one hE01_pos).mpr (by linarith)
  refine ⟨hratio_lt, ?_⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (div_nonneg hEM_pos.le hE01_pos.le) hratio_lt

/-- Upper bound on the third-order Lagrange remainder `R_{E,2}^n(a)` for any antitone weight
exponent `μ` on `[x_0, x_{M+1}]` and `0 ≤ C_L`:
`R_{E,2}^n(a) ≤ -(1/12) (C_L^3 / a^2) ∑_{i=1}^M (w_{i+1}^2 E_{i+1} + w_{i-1}^2 E_i)`. -/
theorem resE2OneDim_le_grid_upper_bound {aBar bBar C_L a : ℝ} {M : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (hCL : 0 ≤ C_L) {μ : ℝ → ℝ}
    (hanti : AntitoneOn μ (Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1))))
    {xiPlus xiMinus : ℕ → ℝ}
    (hxiP : ∀ i ∈ Finset.Icc 1 M,
      xiPlus i ∈ Icc (cellCenter1D aBar bBar M i) (cellCenter1D aBar bBar M (i + 1)))
    (hxiM : ∀ i ∈ Finset.Icc 1 M,
      xiMinus i ∈ Icc (cellCenter1D aBar bBar M (i - 1)) (cellCenter1D aBar bBar M i))
    (w : ℕ → ℝ) :
    let E := expWeight1D aBar bBar M μ
    resE2OneDim M C_L a μ xiPlus xiMinus w ≤
      -(1 / 12) * (C_L ^ 3 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M,
        ((w (i + 1)) ^ 2 * E (i + 1) + (w (i - 1)) ^ 2 * E i) := by
  intro E
  have hsum_ge :
      (∑ i ∈ Finset.Icc 1 M, ((w (i + 1)) ^ 2 * E (i + 1) + (w (i - 1)) ^ 2 * E i)) ≤
        ∑ i ∈ Finset.Icc 1 M,
          ((w (i + 1)) ^ 2 * Real.exp (μ (xiPlus i)) +
            (w (i - 1)) ^ 2 * Real.exp (μ (xiMinus i))) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨_, hiM⟩
    have hp := hxiP i hi
    have hm := hxiM i hi
    have hp_ext : xiPlus i ∈
        Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)) :=
      ⟨(cellCenter1D_le_of_le hab hM (Nat.zero_le i)).trans hp.1,
        hp.2.trans (cellCenter1D_le_of_le hab hM (Nat.succ_le_succ hiM))⟩
    have hi1_ext : cellCenter1D aBar bBar M (i + 1) ∈
        Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)) :=
      ⟨cellCenter1D_le_of_le hab hM (Nat.zero_le _),
        cellCenter1D_le_of_le hab hM (Nat.succ_le_succ hiM)⟩
    have hm_ext : xiMinus i ∈
        Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)) :=
      ⟨(cellCenter1D_le_of_le hab hM (Nat.zero_le _)).trans hm.1,
        hm.2.trans (cellCenter1D_le_of_le hab hM (by omega))⟩
    have hi_ext : cellCenter1D aBar bBar M i ∈
        Icc (cellCenter1D aBar bBar M 0) (cellCenter1D aBar bBar M (M + 1)) :=
      ⟨cellCenter1D_le_of_le hab hM (Nat.zero_le i),
        cellCenter1D_le_of_le hab hM (by omega)⟩
    have hEp : E (i + 1) ≤ Real.exp (μ (xiPlus i)) :=
      Real.exp_le_exp.mpr (hanti hp_ext hi1_ext hp.2)
    have hEm : E i ≤ Real.exp (μ (xiMinus i)) :=
      Real.exp_le_exp.mpr (hanti hm_ext hi_ext hm.2)
    exact add_le_add (mul_le_mul_of_nonneg_left hEp (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hEm (sq_nonneg _))
  have hcoeff_nonpos : -(1 / 12 : ℝ) * (C_L ^ 3 / a ^ 2) ≤ 0 := by
    have hpos : 0 ≤ C_L ^ 3 / a ^ 2 := div_nonneg (pow_nonneg hCL 3) (sq_nonneg a)
    linarith
  rw [resE2OneDim_def]
  exact mul_le_mul_of_nonpos_left hsum_ge hcoeff_nonpos

/-- Closed-loop exact non-exponential decay and exponential bound for the 1D feedback configuration
with `test1DMu` and `test1DControl`. -/
theorem test1DControl_closed_loop_decay {aBar bBar dt C_L a q : ℝ} {M : ℕ}
    (hab : aBar < bBar) (hM : 0 < M) (hdt : 0 < dt) (ha : 0 < a) (wInit : ℕ → ℝ) (n : ℕ) :
    let μ := test1DMu C_L a
    let E := expWeight1D aBar bBar M μ
    let dx := gridDx aBar bBar M
    let lam := dt / dx
    let w := runThreePointFeedback1D M lam a q wInit (test1DControl M E)
    let u := feedbackControlSeq1D M lam a q wInit (test1DControl M E)
    discLyapunov1D M dx E (w n) =
      (1 - C_L * dt) ^ n * discLyapunov1D M dx E (w 0) +
        dt * ∑ i ∈ Finset.Icc 1 n,
          (1 - C_L * dt) ^ (i - 1) *
            residual1D aBar bBar M dt C_L a q μ (u (n - i)) (w (n - i)) ∧
    discLyapunov1D M dx E (w n) ≤
      Real.exp (-C_L * (n : ℝ) * dt) * discLyapunov1D M dx E (w 0) +
        dt * ∑ i ∈ Finset.Icc 1 n,
          Real.exp (-C_L * ((i : ℝ) - 1) * dt) *
            residual1D aBar bBar M dt C_L a q μ (u (n - i)) (w (n - i)) := by
  intro μ E dx lam w u
  have hx01 : cellCenter1D aBar bBar M 0 < cellCenter1D aBar bBar M (M + 1) :=
    cellCenter1D_strictMono hab hM (Nat.succ_pos M)
  rcases test1DMu_derivWithin_Icc (C_L := C_L) hx01 ha.ne' with ⟨hdiff, hode⟩
  have hw_eq : w = runThreePoint1D M lam a q wInit u :=
    runThreePointFeedback1D_eq_runThreePoint1D M lam a q wInit (test1DControl M E)
  have hstep : ∀ m < n, ∀ i ∈ Finset.Icc 1 M, w (m + 1) i = threePointStep lam a q (w m) i := by
    intro m _ i hi
    rw [hw_eq]
    exact runThreePoint1D_succ_of_mem_Icc hi lam a q wInit u m
  have hbc : ∀ m < n, ghostBoundaryCond1D M a (u m) (w m) := by
    intro m _
    rw [hw_eq]
    exact runThreePoint1D_ghostBoundaryCond1D hM lam a q wInit u m
  have hE01 : 0 < E 0 + E 1 := add_pos (expWeight1D_pos 0) (expWeight1D_pos 1)
  have hEM : 0 ≤ E M + E (M + 1) := (add_pos (expWeight1D_pos M) (expWeight1D_pos (M + 1))).le
  have hu_eq : ∀ m < n, controlDissipationEq1D M a (u m) E (w m) := by
    intro m _
    have hfb := feedbackControlSeq1D_pos hM lam ha q wInit (test1DControl M E) m
    change controlDissipationEq1D M a (feedbackControlSeq1D M lam a q wInit (test1DControl M E) m)
      E (runThreePointFeedback1D M lam a q wInit (test1DControl M E) m)
    rw [hfb]
    exact test1DControl_dissipation_eq M ha hE01 hEM _
  refine ⟨equality_in_discr_rate_1D hab hM hdt.ne' ha.ne' hdiff hode u w hstep hbc hu_eq,
    decay_discr_Lyapunov_theorem_1D hab hM hdt ha.ne' hdiff hode u w hstep hbc
      fun m hm ↦ (hu_eq m hm).le⟩

/-- Concrete 1D intended-domain non-vacuity benchmark on `Ω = [0, 1]` with `a = 2`, `C_L = 3`,
`M = 4`, `dt = 1 / 8`, `q = 1`, sinusoidal initial data `test1DW0`, linear weight `test1DMu 3 2`,
and feedback control `test1DControl`: simultaneously establishes `0 < L^0`, CFL and positivity
of `1 - C_L dt = 5 / 8`, uniform `L^∞` boundedness in `[-1, 1]`, strict feedback contraction `< 1`,
exact non-exponential decay equality, and the exponential Lyapunov decay bound for every
step `n`. -/
theorem test1D_benchmark_nonvacuous :
    let μ := test1DMu 3 2
    let E := expWeight1D 0 1 4 μ
    let dx := gridDx 0 1 4
    let dt : ℝ := 1 / 8
    let lam := dt / dx
    let wInit := cellAvg1D 0 1 4 test1DW0
    let w := runThreePointFeedback1D 4 lam 2 1 wInit (test1DControl 4 E)
    let u := feedbackControlSeq1D 4 lam 2 1 wInit (test1DControl 4 E)
    (dt / dx) * |(2 : ℝ)| ≤ 1 ∧
      0 < 1 - (3 : ℝ) * dt ∧
      0 < discLyapunov1D 4 dx E (w 0) ∧
      Real.sqrt ((E 4 + E 5) / (E 0 + E 1)) < 1 ∧
      (∀ n, ∀ j ∈ Finset.Icc 0 5, w n j ∈ Icc (-1 : ℝ) 1) ∧
      (∀ n,
        discLyapunov1D 4 dx E (w n) =
          (1 - 3 * dt) ^ n * discLyapunov1D 4 dx E (w 0) +
            dt * ∑ i ∈ Finset.Icc 1 n,
              (1 - 3 * dt) ^ (i - 1) * residual1D 0 1 4 dt 3 2 1 μ (u (n - i)) (w (n - i)) ∧
        discLyapunov1D 4 dx E (w n) ≤
          Real.exp (-3 * (n : ℝ) * dt) * discLyapunov1D 4 dx E (w 0) +
            dt * ∑ i ∈ Finset.Icc 1 n,
              Real.exp (-3 * ((i : ℝ) - 1) * dt) *
                residual1D 0 1 4 dt 3 2 1 μ (u (n - i)) (w (n - i))) := by
  intro μ E dx dt lam wInit w u
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hM : 0 < 4 := by decide
  have hdx_eq : dx = 1 / 4 := by
    simp only [dx, gridDx_def]
    norm_num
  have hlam_eq : lam = 1 / 2 := by
    simp [lam, dt, hdx_eq]
    norm_num
  have hcfl1 : (dt / dx) * |(2 : ℝ)| ≤ 1 := by
    change lam * |(2 : ℝ)| ≤ 1
    rw [hlam_eq]
    norm_num
  have hCL_dt : 0 < 1 - (3 : ℝ) * dt := by
    simp [dt]
    norm_num
  have hcontr : Real.sqrt ((E 4 + E 5) / (E 0 + E 1)) < 1 :=
    (test1D_sqrt_contraction_lt_one hab hM (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3)).2
  have hwInit_1 : wInit 1 = 2 / Real.pi := by
    have hif1 : iface 0 1 4 1 = 0 := iface_one 0 1 4
    have hif2 : iface 0 1 4 2 = 1 / 4 := by
      simp only [iface_def, gridDx_def]
      norm_num
    have hanti_deriv : ∀ x ∈ uIcc (0 : ℝ) (1 / 4),
        HasDerivAt (fun y ↦ -Real.cos (2 * Real.pi * y) / (2 * Real.pi)) (test1DW0 x) x := by
      intro x _
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have hcos : HasDerivAt (Real.cos ∘ fun y : ℝ ↦ 2 * Real.pi * y)
          (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
        (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin
      have hcos' : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
          (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := hcos
      have hdiv := hcos'.neg.div_const (2 * Real.pi)
      have hval : -(-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) / (2 * Real.pi) =
          test1DW0 x := by
        unfold test1DW0
        have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        field_simp [hpi]
      rwa [hval] at hdiv
    have hint_sin : IntervalIntegrable test1DW0 volume 0 (1 / 4) := by
      have hcont : Continuous test1DW0 := by
        unfold test1DW0
        fun_prop
      exact hcont.intervalIntegrable _ _
    have hint_val : ∫ x in (0 : ℝ)..(1 / 4), test1DW0 x = 1 / (2 * Real.pi) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti_deriv hint_sin]
      have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.cos_pi_div_two, mul_zero, Real.cos_zero]
      ring
    change (gridDx 0 1 4)⁻¹ * ∫ x in iface 0 1 4 1..iface 0 1 4 2, test1DW0 x = 2 / Real.pi
    rw [hif1, hif2, hint_val, show gridDx 0 1 4 = 1 / 4 by simp only [gridDx_def]; norm_num]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hL0_pos : 0 < discLyapunov1D 4 dx E (w 0) := by
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 4 := by decide
    have hw01 : w 0 1 = 2 / Real.pi := by
      have h := runThreePoint1D_zero_of_mem_Icc h1_mem lam 2 1 wInit u
      rw [← runThreePointFeedback1D_eq_runThreePoint1D] at h
      exact h.trans hwInit_1
    have hterm_pos : 0 < (w 0 1) ^ 2 * E 1 * dx := by
      have hw01_pos : 0 < w 0 1 := by
        rw [hw01]
        exact div_pos two_pos Real.pi_pos
      exact mul_pos (mul_pos (sq_pos_of_pos hw01_pos) (expWeight1D_pos 1))
        (by rw [hdx_eq]; norm_num)
    have hterm_le : (w 0 1) ^ 2 * E 1 * dx ≤ discLyapunov1D 4 dx E (w 0) := by
      rw [discLyapunov1D_def]
      refine Finset.single_le_sum (f := fun j ↦ (w 0 j) ^ 2 * E j * dx) (fun j _ ↦ ?_) h1_mem
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (expWeight1D_pos j).le)
        (by rw [hdx_eq]; norm_num)
    exact hterm_pos.trans_le hterm_le
  have hwInit_bnd : ∀ i ∈ Finset.Icc 1 4, wInit i ∈ Icc (-1 : ℝ) 1 := by
    intro i _
    have hcont : Continuous test1DW0 := by
      unfold test1DW0
      fun_prop
    refine cellAvg1D_mem_Icc hab hM (hcont.intervalIntegrable _ _) fun x _ ↦ ?_
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hctrl_bnd : ∀ y ∈ Icc (-1 : ℝ) 1, test1DControl 4 E y ∈ Icc (-1 : ℝ) 1 := by
    intro y hy
    have hE01 : 0 < E 0 + E 1 := add_pos (expWeight1D_pos 0) (expWeight1D_pos 1)
    have hEM : 0 ≤ E 4 + E 5 := (add_pos (expWeight1D_pos 4) (expWeight1D_pos 5)).le
    have hnonneg : 0 ≤ test1DControl 4 E y := Real.sqrt_nonneg _
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hrat_le : (E 4 + E 5) / (E 0 + E 1) ≤ 1 :=
      (test1D_sqrt_contraction_lt_one hab hM (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 3)).1.le
    have hprod_le : y ^ 2 * ((E 4 + E 5) / (E 0 + E 1)) ≤ 1 := by
      calc y ^ 2 * ((E 4 + E 5) / (E 0 + E 1))
          ≤ 1 * ((E 4 + E 5) / (E 0 + E 1)) :=
            mul_le_mul_of_nonneg_right hy2 (div_nonneg hEM hE01.le)
        _ ≤ 1 := by linarith
    refine ⟨by linarith, ?_⟩
    rw [test1DControl, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hprod_le
  have hbnd : ∀ n, ∀ j ∈ Finset.Icc 0 5, w n j ∈ Icc (-1 : ℝ) 1 := by
    have hcfl_q : |(2 : ℝ) * lam| ≤ 1 := by
      rw [hlam_eq]
      norm_num
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hint_bnd : ∀ n, ∀ i ∈ Finset.Icc 1 4,
        runThreePointFeedbackInt1D 4 lam 2 1 wInit (test1DControl 4 E) n i ∈ Icc (-1 : ℝ) 1 := by
      intro n
      induction n with
      | zero => exact hwInit_bnd
      | succ k ih =>
        intro i hi
        have hM_mem : (4 : ℕ) ∈ Finset.Icc 1 4 := by decide
        have hu_k : test1DControl 4 E
            (if (0 : ℝ) < 2 then
              runThreePointFeedbackInt1D 4 lam 2 1 wInit (test1DControl 4 E) k 4
            else runThreePointFeedbackInt1D 4 lam 2 1 wInit (test1DControl 4 E) k 1) ∈
              Icc (-1 : ℝ) 1 := by
          rw [ite_eq_left h2pos]
          exact hctrl_bnd _ (ih 4 hM_mem)
        have hghost : ∀ m ∈ Finset.Icc 0 5,
            applyGhostCells1D 4 2
              (test1DControl 4 E
                (if (0 : ℝ) < 2 then
                  runThreePointFeedbackInt1D 4 lam 2 1 wInit (test1DControl 4 E) k 4
                else runThreePointFeedbackInt1D 4 lam 2 1 wInit (test1DControl 4 E) k 1))
              (runThreePointFeedbackInt1D 4 lam 2 1 wInit (test1DControl 4 E) k) m ∈
                Icc (-1 : ℝ) 1 :=
          fun m hm ↦ applyGhostCells1D_mem_Icc hM hm hu_k ih
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hi4⟩
        exact threePointStep_mem_Icc hcfl_q le_rfl
          (hghost (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (hghost i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (hghost (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    intro n j hj
    have hM_mem : (4 : ℕ) ∈ Finset.Icc 1 4 := by decide
    have hu_n : u n ∈ Icc (-1 : ℝ) 1 := by
      simp only [u, feedbackControlSeq1D_def, ite_eq_left h2pos]
      exact hctrl_bnd _ (hint_bnd n 4 hM_mem)
    exact applyGhostCells1D_mem_Icc hM hj hu_n (hint_bnd n)
  refine ⟨hcfl1, hCL_dt, hL0_pos, hcontr, hbnd, fun n ↦ ?_⟩
  exact test1DControl_closed_loop_decay hab hM (by simp [dt])
    (by norm_num : (0 : ℝ) < 2) wInit n

/-- **Counterexample to the literal 1D CFL time-step expression**: for positive mesh width
`0 < dx`, advection velocity `a = 2`, and `cfl = 1 / 2`, setting `dtStated = dx` violates the CFL
bound `(dtStated / dx) * |a| ≤ 1`, and setting `dtLiteral = cfl * a / dx` violates
`(dtLiteral / dx) * |a| ≤ 1` whenever `dx < √2`. By contrast, `dtCorrected = cfl * dx / a`
satisfies `(dtCorrected / dx) * |a| ≤ 1` and `(dtCorrected / dx) * a = cfl`. -/
theorem literal_cfl_timestep_violates_cfl (dx : ℝ) (hdx : 0 < dx) :
    let a : ℝ := 2
    let cfl : ℝ := 1 / 2
    let dtLiteral : ℝ := cfl * a / dx
    let dtStated : ℝ := dx
    let dtCorrected : ℝ := cfl * dx / a
    ¬ (dtStated / dx) * |a| ≤ 1 ∧
      (dx < Real.sqrt 2 → ¬ (dtLiteral / dx) * |a| ≤ 1) ∧
      (dtCorrected / dx) * |a| ≤ 1 ∧ (dtCorrected / dx) * a = cfl := by
  intro a cfl dtLiteral dtStated dtCorrected
  have h1 : ¬ (dtStated / dx) * |a| ≤ 1 := by
    have hdiv : dtStated / dx = 1 := div_self hdx.ne'
    simp [a, hdiv]
  have h2 : dx < Real.sqrt 2 → ¬ (dtLiteral / dx) * |a| ≤ 1 := by
    intro hlt
    have hsq : dx ^ 2 < 2 := by
      have := mul_self_lt_mul_self hdx.le hlt
      rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
    have hlit : dtLiteral / dx * |a| = 2 / dx ^ 2 := by
      simp only [dtLiteral, cfl, a, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp [hdx.ne']
    rw [hlit, not_le]
    exact (one_lt_div (sq_pos_of_pos hdx)).mpr hsq
  have h3 : (dtCorrected / dx) * |a| ≤ 1 := by
    have hcor : dtCorrected / dx * |a| = 1 / 2 := by
      simp only [dtCorrected, cfl, a, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp [hdx.ne']
    rw [hcor]
    norm_num
  have h4 : (dtCorrected / dx) * a = cfl := by
    simp only [dtCorrected, cfl, a]
    field_simp [hdx.ne']
  exact ⟨h1, h2, h3, h4⟩

end

end Papers.arxiv_2410_21890
