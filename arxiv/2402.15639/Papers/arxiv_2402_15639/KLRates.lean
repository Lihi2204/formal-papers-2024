/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Complexity of linearized quadratic penalty for optimization with nonlinear equality
   constraints", arXiv:2402.15639 (v2), https://arxiv.org/abs/2402.15639, DOI:
   https://doi.org/10.1007/s10898-024-01456-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Papers.arxiv_2402_15639.KLConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linearized Quadratic Penalty Method: Power-KL Convergence Rates

Formalization of Theorem 3 (`\label{corollary}`, Section 4.2 of El Bourkhissi and Necoara,
`revision4_corrected.tex`, `arXiv:2402.15639v2`) deriving finite termination (`\nu = 0`), linear
convergence (`\nu \in (0, 1/2]`, with canonical bridge to `Optimization.ConvergesRLinearlyTo`),
and sublinear convergence (`\nu \in (1/2, 1)`) under power Kurdyka–Łojasiewicz desingularizers
`\varphi(s) = s^{1 - \nu}`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_15639.kl_finite_termination`: Theorem 3, Part 1
  (`\nu = 0`).
* `Papers.arxiv_2402_15639.kl_linear_convergence`,
  `Papers.arxiv_2402_15639.kl_convergesRLinearlyTo`: Theorem 3, Part 2
  (`\nu \in (0, 1/2]`) with the exact stated constant
  `\bar{c} = \underline{\beta} / ((1 - \nu)^2 \Gamma_{\max}^2)`.
* `Papers.arxiv_2402_15639.kl_sublinear_convergence`: Theorem 3, Part 3
  (`\nu \in (1/2, 1)`).
* `Papers.arxiv_2402_15639.kl_convergence_rates`: combined Theorem 3
  across all three KL exponent regimes.

## Source correspondence

Formalizes Theorem 3 (`\label{corollary}`, `revision4_corrected.tex:776-906`) of
`revision4_corrected.tex` (`arXiv:2402.15639v2`).
-/

public section

namespace Papers.arxiv_2402_15639

open Filter Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

section ConvergenceRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

private theorem deriv_rpow_one_sub {ν s : ℝ} (hs : 0 < s) :
    deriv (fun t : ℝ ↦ t ^ (1 - ν)) s = (1 - ν) * s ^ (-ν) := by
  have hd := Real.hasDerivAt_rpow_const (p := 1 - ν) (x := s) (Or.inl hs.ne')
  rw [show 1 - ν - 1 = -ν by ring] at hd
  exact hd.deriv

private theorem sqrt_pow_nat {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.sqrt (r ^ n) = (Real.sqrt r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hr n), ih, pow_succ]

private theorem eventually_eq_limit_of_lyapunovErr_eq_zero
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E} {k₀ : ℕ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hE0 : lyapunovErr f F ρ x k₀ = 0) :
    ∀ k ≥ k₀, x k = xStar := by
  have hconst : ∀ m : ℕ, x (k₀ + m) = x k₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hEk_nn : 0 ≤ lyapunovErr f F ρ x (k₀ + m) :=
        lyapunovErr_nonneg hf h1 h3 hρ hx₀ hlqp (k₀ + m)
      have hEk_le : lyapunovErr f F ρ x (k₀ + m) ≤ lyapunovErr f F ρ x k₀ :=
        lyapunovErr_antitone hlqp (Nat.le_add_right k₀ m)
      have hEk0 : lyapunovErr f F ρ x (k₀ + m) = 0 := le_antisymm (by linarith) hEk_nn
      have hstep := norm_step_le_sqrt_lyapunovErr hf h1 h3 hρ hx₀ hlqp (k₀ + m)
      rw [hEk0, Real.sqrt_zero, mul_zero] at hstep
      have hnorm0 : ‖x (k₀ + m + 1) - x (k₀ + m)‖ = 0 := le_antisymm hstep (norm_nonneg _)
      have heq : x (k₀ + m + 1) = x (k₀ + m) := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
      rw [show k₀ + (m + 1) = k₀ + m + 1 by omega, heq, ih]
  have hxk₀ : x k₀ = xStar := by
    have hlim1 : Tendsto (fun m : ℕ ↦ x (k₀ + m)) atTop (𝓝 (x k₀)) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    have hlim2 : Tendsto (fun m : ℕ ↦ x (k₀ + m)) atTop (𝓝 xStar) := by
      simpa only [Function.comp_def, Nat.add_comm] using hx_lim.comp (tendsto_add_atTop_nat k₀)
    exact tendsto_nhds_unique hlim1 hlim2
  intro k hk
  rw [← Nat.add_sub_of_le hk, hconst (k - k₀), hxk₀]

private theorem gammaMax_pos_of_lqp
    {f : E → ℝ} {F : E → G} {M_F ρ βUnder βBar : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ j ≥ 1, β j ≤ βBar) :
    0 < gammaMax M_F ρ βBar := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨hρ_pos, hβU, hβ_ge, _, _⟩
  have hβBar_pos : 0 < βBar := hβU.trans_le ((hβ_ge 1 le_rfl).trans (hβBar 1 le_rfl))
  exact gammaMax_pos hρ_pos.le hβBar_pos

private theorem cBar_mul_rpow_le_err_diff
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ν : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {k : ℕ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ j ≥ 1, β j ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ j : ℕ, x j ∈ S)
    (hν_lt : ν < 1) (hEk_pos : 0 < lyapunovErr f F ρ x k)
    (hkl : 1 ≤ deriv (fun t : ℝ ↦ t ^ (1 - ν)) (lyapunovErr f F ρ x k) *
      ‖penaltyGrad f F ρ (x k)‖) :
    (βUnder / ((1 - ν) ^ 2 * gammaMax M_F ρ βBar ^ 2)) *
        lyapunovErr f F ρ x k ^ (2 * ν) ≤
      lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) := by
  have hβU : 0 < βUnder := (isLQPSequence_iff.1 hlqp).2.1
  let Γ := gammaMax M_F ρ βBar
  have hΓ_pos : 0 < Γ := gammaMax_pos_of_lqp hlqp hβBar
  have h1ν_pos : 0 < 1 - ν := sub_pos.2 hν_lt
  rw [deriv_rpow_one_sub hEk_pos] at hkl
  have hEν_le : lyapunovErr f F ρ x k ^ ν ≤ (1 - ν) * ‖penaltyGrad f F ρ (x k)‖ := by
    have hmul := mul_le_mul_of_nonneg_left hkl (Real.rpow_pos_of_pos hEk_pos ν).le
    have hcancel : lyapunovErr f F ρ x k ^ ν * lyapunovErr f F ρ x k ^ (-ν) = 1 := by
      rw [← Real.rpow_add hEk_pos, add_neg_cancel, Real.rpow_zero]
    calc lyapunovErr f F ρ x k ^ ν = lyapunovErr f F ρ x k ^ ν * 1 := (mul_one _).symm
      _ ≤ lyapunovErr f F ρ x k ^ ν *
          ((1 - ν) * lyapunovErr f F ρ x k ^ (-ν) * ‖penaltyGrad f F ρ (x k)‖) := hmul
      _ = (1 - ν) * (lyapunovErr f F ρ x k ^ ν * lyapunovErr f F ρ x k ^ (-ν)) *
          ‖penaltyGrad f F ρ (x k)‖ := by ring
      _ = (1 - ν) * ‖penaltyGrad f F ρ (x k)‖ := by rw [hcancel, mul_one]
  have hE2ν_le : lyapunovErr f F ρ x k ^ (2 * ν) ≤
      (1 - ν) ^ 2 * ‖penaltyGrad f F ρ (x k)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.rpow_pos_of_pos hEk_pos ν).le hEν_le 2
    rw [mul_pow, ← Real.rpow_natCast (lyapunovErr f F ρ x k ^ ν) 2,
      ← Real.rpow_mul hEk_pos.le, Nat.cast_ofNat, mul_comm ν 2] at hsq
    exact hsq
  have hsharp := penalty_descent_grad_sq_sharp h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hβBar_ge hxS k
  have hdiff_eq : penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1)) =
      lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) := by
    simp [lyapunovErr_apply]
  rw [hdiff_eq] at hsharp
  calc (βUnder / ((1 - ν) ^ 2 * Γ ^ 2)) * lyapunovErr f F ρ x k ^ (2 * ν)
      ≤ (βUnder / ((1 - ν) ^ 2 * Γ ^ 2)) * ((1 - ν) ^ 2 * ‖penaltyGrad f F ρ (x k)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hE2ν_le (by positivity)
    _ = (βUnder / Γ ^ 2) * ‖penaltyGrad f F ρ (x k)‖ ^ 2 := by
        field_simp [h1ν_pos.ne', hΓ_pos.ne']
    _ ≤ lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) := hsharp

private theorem eventually_cBar_mul_rpow_le_err_diff
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ν : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S)
    (hx_lim : Tendsto x atTop (𝓝 xStar)) (hν_lt : ν < 1)
    (hkl : HasSmoothKLAt (penaltyFn f F ρ) xStar (fun s : ℝ ↦ s ^ (1 - ν))) :
    ∃ N : ℕ, ∀ k ≥ N,
      lyapunovErr f F ρ x k ≤ 1 ∧
        (0 < lyapunovErr f F ρ x k →
          (βUnder / ((1 - ν) ^ 2 * gammaMax M_F ρ βBar ^ 2)) *
              lyapunovErr f F ρ x k ^ (2 * ν) ≤
            lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1)) := by
  rcases (hasSmoothKLAt_iff.1 hkl) with ⟨ε, τ, hkl_on⟩
  rcases (satisfiesSmoothKLOn_iff.1 hkl_on) with ⟨hε_pos, hφ, _, hkl_ineq⟩
  have hPstar : penaltyFn f F ρ xStar = lyapunovLimit f F ρ x :=
    tendsto_nhds_unique
      (((continuous_penaltyFn hf.continuous hF.continuous).tendsto xStar).comp hx_lim)
      (tendsto_lyapunov_limit hf.continuous h1 h3 hρ hx₀ hlqp)
  have hE_lim := tendsto_lyapunovErr_zero hf.continuous h1 h3 hρ hx₀ hlqp
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 hx_lim).eventually (gt_mem_nhds hε_pos))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hE_lim.eventually (gt_mem_nhds (lt_min hφ.eta_pos one_pos)))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hlt_min : lyapunovErr f F ρ x k < min τ 1 := hN₂ k ((le_max_right N₁ N₂).trans hk)
  refine ⟨(hlt_min.trans_le (min_le_right _ _)).le, fun hEk_pos ↦ ?_⟩
  have hdist : ‖x k - xStar‖ < ε := hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hlt1 : penaltyFn f F ρ xStar < penaltyFn f F ρ (x k) := by
    rw [hPstar]; simp only [lyapunovErr_apply] at hEk_pos; linarith
  have hlt2 : penaltyFn f F ρ (x k) < penaltyFn f F ρ xStar + τ := by
    rw [hPstar]
    have hlt_τ := hlt_min.trans_le (min_le_left _ _)
    simp only [lyapunovErr_apply] at hlt_τ
    linarith
  have hineq := hkl_ineq xStar rfl (x k) hdist hlt1 hlt2
  rw [hPstar, gradient_penaltyFn (hf (x k)) (hF (x k))] at hineq
  exact cBar_mul_rpow_le_err_diff h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hβBar_ge hxS hν_lt
    hEk_pos hineq

/-- **Theorem 3, Part 1 (`\nu = 0`, `revision4_corrected.tex:783`)**:
finite termination of `{x_k}` at `x_\rho^*`. -/
theorem kl_finite_termination
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar) (hxS : ∀ k : ℕ, x k ∈ S)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hkl : HasSmoothKLAt (penaltyFn f F ρ) xStar (fun s : ℝ ↦ s ^ (1 - (0 : ℝ)))) :
    ∃ k₁ : ℕ, ∀ k ≥ k₁, x k = xStar := by
  have hβU : 0 < βUnder := (isLQPSequence_iff.1 hlqp).2.1
  let βBar' := max βBar (adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀))
  have hβBar' : ∀ k ≥ 1, β k ≤ βBar' := fun k hk ↦ (hβBar k hk).trans (le_max_left _ _)
  have hβBar'_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar' :=
    le_max_right _ _
  let Γ := gammaMax M_F ρ βBar'
  have hΓ_pos : 0 < Γ := gammaMax_pos_of_lqp hlqp hβBar'
  obtain ⟨N, hN⟩ := eventually_cBar_mul_rpow_le_err_diff h1 h2 h3 hf hF hρ hx₀ hlqp hβBar'
    hβBar'_ge hxS hx_lim zero_lt_one hkl
  have hex0 : ∃ k ≥ N, lyapunovErr f F ρ x k = 0 := by
    by_contra hpos
    push Not at hpos
    have hstep : ∀ k ≥ N, βUnder / Γ ^ 2 ≤
        lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) := fun k hk ↦ by
      have hEk_pos : 0 < lyapunovErr f F ρ x k :=
        lt_of_le_of_ne (lyapunovErr_nonneg hf.continuous h1 h3 hρ hx₀ hlqp k)
          (Ne.symm (hpos k hk))
      simpa [Γ] using (hN k hk).2 hEk_pos
    have hdiff_lim : Tendsto (fun k ↦ lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1))
        atTop (𝓝 0) := by
      have hE_lim := tendsto_lyapunovErr_zero hf.continuous h1 h3 hρ hx₀ hlqp
      simpa using hE_lim.sub (hE_lim.comp (tendsto_add_atTop_nat 1))
    have hle0 : βUnder / Γ ^ 2 ≤ 0 :=
      ge_of_tendsto hdiff_lim (eventually_atTop.2 ⟨N, hstep⟩)
    linarith [div_pos hβU (sq_pos_of_pos hΓ_pos)]
  obtain ⟨k₀, _, hE0⟩ := hex0
  exact ⟨k₀, eventually_eq_limit_of_lyapunovErr_eq_zero hf.continuous h1 h3 hρ hx₀ hlqp hx_lim hE0⟩

/-- **Theorem 3, Part 2 (`\nu \in (0, 1/2]`,
`revision4_corrected.tex:784-787`)**: linear convergence with the exact rate constant
`\bar{c} = \underline{\beta} / ((1 - \nu)^2 \Gamma_{\max}^2)`. -/
theorem kl_linear_convergence
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ν : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hν_pos : 0 < ν) (hν_le : ν ≤ 1 / 2)
    (hkl : HasSmoothKLAt (penaltyFn f F ρ) xStar (fun s : ℝ ↦ s ^ (1 - ν))) :
    let cBar := βUnder / ((1 - ν) ^ 2 * gammaMax M_F ρ βBar ^ 2)
    ∃ C > 0, ∃ k₁ ≥ 1, ∀ k ≥ k₁,
      ‖x k - xStar‖ ≤
        C * (Real.sqrt (lyapunovErr f F ρ x k₁) /
          Real.sqrt ((1 + cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1)) ^ (k - k₁))) := by
  intro cBar
  by_cases hzero : ∃ k₀ ≥ 1, lyapunovErr f F ρ x k₀ = 0
  · obtain ⟨k₀, hk₀_ge, hE0⟩ := hzero
    have hconst := eventually_eq_limit_of_lyapunovErr_eq_zero hf.continuous h1 h3
      hρ hx₀ hlqp hx_lim hE0
    refine ⟨1, one_pos, k₀, hk₀_ge, fun k hk ↦ ?_⟩
    rw [hconst k hk, sub_self, norm_zero, hE0, Real.sqrt_zero, zero_div, mul_zero]
  · push Not at hzero
    have hβU : 0 < βUnder := (isLQPSequence_iff.1 hlqp).2.1
    have hΓ_pos : 0 < gammaMax M_F ρ βBar := gammaMax_pos_of_lqp hlqp hβBar
    have hν_lt : ν < 1 := by linarith
    have hcBar_pos : 0 < cBar :=
      div_pos hβU (mul_pos (sq_pos_of_pos (sub_pos.2 hν_lt)) (sq_pos_of_pos hΓ_pos))
    obtain ⟨C₀, hC₀_pos, k₀, hk₀_ge, hrate0⟩ :=
      whole_seq_convergence_rate h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS hx_lim hkl
    obtain ⟨N, hN⟩ := eventually_cBar_mul_rpow_le_err_diff h1 h2 h3 hf hF hρ hx₀ hlqp hβBar
      hβBar_ge hxS hx_lim hν_lt hkl
    let k₁ := max (max k₀ N) 1
    have hk₁_ge1 : 1 ≤ k₁ := le_max_right _ _
    have hEk_pos : ∀ k ≥ k₁, 0 < lyapunovErr f F ρ x k := fun k hk ↦
      lt_of_le_of_ne (lyapunovErr_nonneg hf.continuous h1 h3 hρ hx₀ hlqp k)
        (Ne.symm (hzero k (hk₁_ge1.trans hk)))
    have hEk₁_pos : 0 < lyapunovErr f F ρ x k₁ := hEk_pos k₁ le_rfl
    let r := 1 + cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1)
    have hr_gt1 : 1 < r :=
      lt_add_of_pos_right 1 (mul_pos hcBar_pos (Real.rpow_pos_of_pos hEk₁_pos _))
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
    have hstep_r : ∀ k ≥ k₁, r * lyapunovErr f F ρ x (k + 1) ≤ lyapunovErr f F ρ x k := by
      intro k hk
      have hkN : N ≤ k := (le_max_right k₀ N).trans ((le_max_left _ 1).trans hk)
      have hcE := (hN k hkN).2 (hEk_pos k hk)
      have hEk_le_Ek₁ : lyapunovErr f F ρ x k ≤ lyapunovErr f F ρ x k₁ :=
        lyapunovErr_antitone hlqp hk
      have hrpow_ge : lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) ≤
          lyapunovErr f F ρ x k ^ (2 * ν - 1) :=
        Real.rpow_le_rpow_of_nonpos (hEk_pos k hk) hEk_le_Ek₁ (by linarith)
      have hmul_Ek : lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) * lyapunovErr f F ρ x k ≤
          lyapunovErr f F ρ x k ^ (2 * ν) := by
        calc lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) * lyapunovErr f F ρ x k
            ≤ lyapunovErr f F ρ x k ^ (2 * ν - 1) * lyapunovErr f F ρ x k :=
              mul_le_mul_of_nonneg_right hrpow_ge (hEk_pos k hk).le
          _ = lyapunovErr f F ρ x k ^ (2 * ν - 1) * lyapunovErr f F ρ x k ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = lyapunovErr f F ρ x k ^ (2 * ν) := by
              rw [← Real.rpow_add (hEk_pos k hk), sub_add_cancel]
      have hEk1_le : lyapunovErr f F ρ x (k + 1) ≤ lyapunovErr f F ρ x k :=
        lyapunovErr_antitone hlqp (Nat.le_succ k)
      have hlin : cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) * lyapunovErr f F ρ x (k + 1) ≤
          lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) := by
        calc cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) * lyapunovErr f F ρ x (k + 1)
            ≤ cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) * lyapunovErr f F ρ x k :=
              mul_le_mul_of_nonneg_left hEk1_le
                (mul_nonneg hcBar_pos.le (Real.rpow_pos_of_pos hEk₁_pos _).le)
          _ = cBar * (lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) * lyapunovErr f F ρ x k) := by ring
          _ ≤ cBar * lyapunovErr f F ρ x k ^ (2 * ν) :=
              mul_le_mul_of_nonneg_left hmul_Ek hcBar_pos.le
          _ ≤ lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) := hcE
      have hr_eq : r = 1 + cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1) := rfl
      rw [hr_eq]; linarith
    have hgeom : ∀ m : ℕ, lyapunovErr f F ρ x (k₁ + m) ≤ lyapunovErr f F ρ x k₁ / r ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1' := hstep_r (k₁ + m) (Nat.le_add_right k₁ m)
        have h2' : lyapunovErr f F ρ x (k₁ + m + 1) ≤ lyapunovErr f F ρ x (k₁ + m) / r :=
          (le_div_iff₀' hr_pos).2 h1'
        calc lyapunovErr f F ρ x (k₁ + (m + 1))
            = lyapunovErr f F ρ x (k₁ + m + 1) := by rw [Nat.add_assoc]
          _ ≤ lyapunovErr f F ρ x (k₁ + m) / r := h2'
          _ ≤ (lyapunovErr f F ρ x k₁ / r ^ m) / r := div_le_div_of_nonneg_right ih hr_pos.le
          _ = lyapunovErr f F ρ x k₁ / r ^ (m + 1) := by rw [div_div, pow_succ]
    let C := max (C₀ * Real.sqrt r) (‖x k₁ - xStar‖ / Real.sqrt (lyapunovErr f F ρ x k₁) + 1)
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C, hC_pos, k₁, hk₁_ge1, fun k hk ↦ ?_⟩
    rcases hk.eq_or_lt with rfl | hlt
    · simp only [Nat.sub_self, pow_zero, Real.sqrt_one, div_one]
      have hle : ‖x k₁ - xStar‖ / Real.sqrt (lyapunovErr f F ρ x k₁) ≤ C :=
        le_trans (by linarith) (le_max_right _ _)
      exact (div_le_iff₀ (Real.sqrt_pos.2 hEk₁_pos)).1 hle
    · have hk_ge_k₀ : k₀ ≤ k := (le_max_left k₀ N).trans ((le_max_left _ 1).trans hk)
      have hkN : N ≤ k := (le_max_right k₀ N).trans ((le_max_left _ 1).trans hk)
      have hmax_le : max (lyapunovErr f F ρ x k ^ (1 - ν))
          (Real.sqrt (lyapunovErr f F ρ x (k - 1))) ≤
          Real.sqrt (lyapunovErr f F ρ x (k - 1)) := by
        refine max_le ?_ le_rfl
        have h1' : lyapunovErr f F ρ x k ^ (1 - ν) ≤ lyapunovErr f F ρ x k ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (hEk_pos k hk) (hN k hkN).1 (by linarith)
        rw [← Real.sqrt_eq_rpow] at h1'
        exact h1'.trans (Real.sqrt_le_sqrt (lyapunovErr_antitone hlqp (Nat.sub_le k 1)))
      have hk1_le : k₁ ≤ k - 1 := by omega
      let m := k - 1 - k₁
      have hm_eq : k₁ + m = k - 1 := by omega
      have hkm_eq : k - k₁ = m + 1 := by omega
      have hEm : lyapunovErr f F ρ x (k - 1) ≤ r * (lyapunovErr f F ρ x k₁ / r ^ (k - k₁)) := by
        rw [← hm_eq, hkm_eq, pow_succ]
        calc lyapunovErr f F ρ x (k₁ + m) ≤ lyapunovErr f F ρ x k₁ / r ^ m := hgeom m
          _ = r * (lyapunovErr f F ρ x k₁ / (r ^ m * r)) := by
              field_simp [hr_pos.ne', (pow_pos hr_pos m).ne']
      have hsqrt_le : Real.sqrt (lyapunovErr f F ρ x (k - 1)) ≤
          Real.sqrt r * (Real.sqrt (lyapunovErr f F ρ x k₁) / Real.sqrt (r ^ (k - k₁))) := by
        calc Real.sqrt (lyapunovErr f F ρ x (k - 1))
            ≤ Real.sqrt (r * (lyapunovErr f F ρ x k₁ / r ^ (k - k₁))) := Real.sqrt_le_sqrt hEm
          _ = Real.sqrt r * Real.sqrt (lyapunovErr f F ρ x k₁ / r ^ (k - k₁)) :=
              Real.sqrt_mul hr_pos.le _
          _ = Real.sqrt r * (Real.sqrt (lyapunovErr f F ρ x k₁) / Real.sqrt (r ^ (k - k₁))) := by
              rw [Real.sqrt_div hEk₁_pos.le]
      have hC_ge : C₀ * Real.sqrt r ≤ C := le_max_left _ _
      calc ‖x k - xStar‖
          ≤ C₀ * max (lyapunovErr f F ρ x k ^ (1 - ν))
              (Real.sqrt (lyapunovErr f F ρ x (k - 1))) := hrate0 k hk_ge_k₀
        _ ≤ C₀ * Real.sqrt (lyapunovErr f F ρ x (k - 1)) :=
            mul_le_mul_of_nonneg_left hmax_le hC₀_pos.le
        _ ≤ C₀ * (Real.sqrt r *
              (Real.sqrt (lyapunovErr f F ρ x k₁) / Real.sqrt (r ^ (k - k₁)))) :=
            mul_le_mul_of_nonneg_left hsqrt_le hC₀_pos.le
        _ = (C₀ * Real.sqrt r) *
              (Real.sqrt (lyapunovErr f F ρ x k₁) / Real.sqrt (r ^ (k - k₁))) := by ring
        _ ≤ C * (Real.sqrt (lyapunovErr f F ρ x k₁) / Real.sqrt (r ^ (k - k₁))) :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)

/-- Bridge to canonical `Optimization.ConvergesRLinearlyTo` for Theorem 3,
Part 2 (`\nu \in (0, 1/2]`, `revision4_corrected.tex:784-787`). -/
theorem kl_convergesRLinearlyTo
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ν : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hν_pos : 0 < ν) (hν_le : ν ≤ 1 / 2)
    (hkl : HasSmoothKLAt (penaltyFn f F ρ) xStar (fun s : ℝ ↦ s ^ (1 - ν))) :
    Optimization.ConvergesRLinearlyTo x xStar := by
  obtain ⟨C, hC_pos, k₁, _, hrate⟩ := kl_linear_convergence h1 h2 h3 hf hF hρ hx₀ hlqp hβBar
    hβBar_ge hxS hx_lim hν_pos hν_le hkl
  rw [Optimization.convergesRLinearlyTo_iff_exists_norm_le]
  let cBar := βUnder / ((1 - ν) ^ 2 * gammaMax M_F ρ βBar ^ 2)
  have hEk₁_nn : 0 ≤ lyapunovErr f F ρ x k₁ :=
    lyapunovErr_nonneg hf.continuous h1 h3 hρ hx₀ hlqp k₁
  rcases hEk₁_nn.eq_or_lt with hE0 | hEk₁_pos
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, k₁, fun k hk ↦ ?_⟩
    have h0 := hrate k hk
    rw [← hE0, Real.sqrt_zero, zero_div, mul_zero] at h0
    exact h0.trans (by positivity)
  · have hβU : 0 < βUnder := (isLQPSequence_iff.1 hlqp).2.1
    have hΓ_pos : 0 < gammaMax M_F ρ βBar := gammaMax_pos_of_lqp hlqp hβBar
    have hcBar_pos : 0 < cBar :=
      div_pos hβU (mul_pos (sq_pos_of_pos (by linarith : 0 < 1 - ν)) (sq_pos_of_pos hΓ_pos))
    let r := 1 + cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1)
    have hr_gt1 : 1 < r :=
      lt_add_of_pos_right 1 (mul_pos hcBar_pos (Real.rpow_pos_of_pos hEk₁_pos _))
    let q := (Real.sqrt r)⁻¹
    have hsqrt_gt1 : 1 < Real.sqrt r := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr_gt1
    have hq_pos : 0 < q := inv_pos.2 (zero_lt_one.trans hsqrt_gt1)
    have hq_lt1 : q < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
    refine ⟨q, ⟨hq_pos, hq_lt1⟩, C * Real.sqrt (lyapunovErr f F ρ x k₁) * (Real.sqrt r) ^ k₁,
      by positivity, k₁, fun k hk ↦ ?_⟩
    have hle := hrate k hk
    have hpow : (Real.sqrt (r ^ (k - k₁)))⁻¹ = (Real.sqrt r) ^ k₁ * q ^ k := by
      have hsr : Real.sqrt r ≠ 0 := (zero_lt_one.trans hsqrt_gt1).ne'
      rw [sqrt_pow_nat (zero_lt_one.trans hr_gt1).le]
      conv_rhs => rw [← Nat.sub_add_cancel hk]
      simp only [q, pow_add, inv_pow]
      field_simp [hsr]
    calc ‖x k - xStar‖
        ≤ C * (Real.sqrt (lyapunovErr f F ρ x k₁) / Real.sqrt (r ^ (k - k₁))) := hle
      _ = C * Real.sqrt (lyapunovErr f F ρ x k₁) * (Real.sqrt (r ^ (k - k₁)))⁻¹ := by ring
      _ = (C * Real.sqrt (lyapunovErr f F ρ x k₁) * (Real.sqrt r) ^ k₁) * q ^ k := by
          rw [hpow]; ring

/-- **Theorem 3, Part 3 (`\nu \in (1/2, 1)`,
`revision4_corrected.tex:789-792`)**: sublinear convergence rate
`\|x_k - x_\rho^*\| \le C (\mu (k - k_1) + \mathcal{E}_{k_1}^{1 - 2\nu})^{-(1-\nu)/(2\nu-1)}`. -/
theorem kl_sublinear_convergence
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ν : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hν_gt : 1 / 2 < ν) (hν_lt : ν < 1)
    (hkl : HasSmoothKLAt (penaltyFn f F ρ) xStar (fun s : ℝ ↦ s ^ (1 - ν))) :
    ∃ C > 0, ∃ μ > 0, ∃ k₁ ≥ 1, ∀ k > k₁,
      ‖x k - xStar‖ ≤
        C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + lyapunovErr f F ρ x k₁ ^ (1 - 2 * ν))) ^
          ((1 - ν) / (2 * ν - 1)) := by
  by_cases hzero : ∃ k₀ ≥ 1, lyapunovErr f F ρ x k₀ = 0
  · obtain ⟨k₀, hk₀_ge, hE0⟩ := hzero
    have hconst := eventually_eq_limit_of_lyapunovErr_eq_zero hf.continuous h1 h3
      hρ hx₀ hlqp hx_lim hE0
    refine ⟨1, one_pos, 1, one_pos, k₀, hk₀_ge, fun k hk ↦ ?_⟩
    rw [hconst k hk.le, sub_self, norm_zero]
    have hpos_den : 0 ≤ 1 * ((k - k₀ : ℕ) : ℝ) + lyapunovErr f F ρ x k₀ ^ (1 - 2 * ν) := by
      rw [hE0, Real.zero_rpow (by linarith)]; positivity
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg zero_le_one hpos_den) _)
  · push Not at hzero
    have hβU : 0 < βUnder := (isLQPSequence_iff.1 hlqp).2.1
    let Γ := gammaMax M_F ρ βBar
    have hΓ_pos : 0 < Γ := gammaMax_pos_of_lqp hlqp hβBar
    have h1ν_pos : 0 < 1 - ν := sub_pos.2 hν_lt
    have h2ν1_pos : 0 < 2 * ν - 1 := by linarith
    have hν_pos : 0 < ν := by linarith
    let cBar := βUnder / ((1 - ν) ^ 2 * Γ ^ 2)
    have hcBar_pos : 0 < cBar :=
      div_pos hβU (mul_pos (sq_pos_of_pos h1ν_pos) (sq_pos_of_pos hΓ_pos))
    obtain ⟨C₀, hC₀_pos, k₀, hk₀_ge, hrate0⟩ :=
      whole_seq_convergence_rate h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS hx_lim hkl
    obtain ⟨N, hN⟩ := eventually_cBar_mul_rpow_le_err_diff h1 h2 h3 hf hF hρ hx₀ hlqp hβBar
      hβBar_ge hxS hx_lim hν_lt hkl
    let k₁ := max (max k₀ N) 1
    have hk₁_ge1 : 1 ≤ k₁ := le_max_right _ _
    have hEk_pos : ∀ k ≥ k₁, 0 < lyapunovErr f F ρ x k := fun k hk ↦
      lt_of_le_of_ne (lyapunovErr_nonneg hf.continuous h1 h3 hρ hx₀ hlqp k)
        (Ne.symm (hzero k (hk₁_ge1.trans hk)))
    have hEk₁_pos : 0 < lyapunovErr f F ρ x k₁ := hEk_pos k₁ le_rfl
    let B := lyapunovErr f F ρ x k₁ ^ (1 - 2 * ν)
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hEk₁_pos _
    let q := (2 : ℝ) ^ (-(1 / (2 * ν)))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
    have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
      have : 0 < 1 / (2 * ν) := by positivity
      linarith)
    have hq_pow_gt1 : 1 < q ^ (1 - 2 * ν) := by
      simpa [Real.rpow_zero] using
        Real.rpow_lt_rpow_of_exponent_gt hq_pos hq_lt1 (show 1 - 2 * ν < 0 by linarith)
    let μ := min ((2 * ν - 1) * cBar / 2) ((q ^ (1 - 2 * ν) - 1) * B)
    have hμ_pos : 0 < μ := lt_min (by positivity) (mul_pos (sub_pos.2 hq_pow_gt1) hB_pos)
    have hstep_sub : ∀ k ≥ k₁,
        μ ≤ lyapunovErr f F ρ x (k + 1) ^ (1 - 2 * ν) - lyapunovErr f F ρ x k ^ (1 - 2 * ν) := by
      intro k hk
      have hkN : N ≤ k := (le_max_right k₀ N).trans ((le_max_left _ 1).trans hk)
      have hcE := (hN k hkN).2 (hEk_pos k hk)
      have hEk1_pos : 0 < lyapunovErr f F ρ x (k + 1) := hEk_pos (k + 1) (hk.trans (Nat.le_succ k))
      have hEk1_lt_Ek : lyapunovErr f F ρ x (k + 1) < lyapunovErr f F ρ x k := by
        have hpos_diff : 0 < cBar * lyapunovErr f F ρ x k ^ (2 * ν) :=
          mul_pos hcBar_pos (Real.rpow_pos_of_pos (hEk_pos k hk) _)
        linarith
      by_cases hcase : lyapunovErr f F ρ x (k + 1) ^ (-2 * ν) ≤
          2 * lyapunovErr f F ρ x k ^ (-2 * ν)
      · have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (1 - 2 * ν))
            (Set.Icc (lyapunovErr f F ρ x (k + 1)) (lyapunovErr f F ρ x k)) := by
          intro s hs
          exact (Real.continuousAt_rpow_const s (1 - 2 * ν)
            (Or.inl (lt_of_lt_of_le hEk1_pos hs.1).ne')).continuousWithinAt
        have hderiv : ∀ s ∈ Set.Ioo (lyapunovErr f F ρ x (k + 1)) (lyapunovErr f F ρ x k),
            HasDerivAt (fun t : ℝ ↦ t ^ (1 - 2 * ν)) ((1 - 2 * ν) * s ^ (-2 * ν)) s := by
          intro s hs
          have hd := Real.hasDerivAt_rpow_const (p := 1 - 2 * ν) (x := s)
            (Or.inl (hEk1_pos.trans hs.1).ne')
          rwa [show 1 - 2 * ν - 1 = -2 * ν by ring] at hd
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - 2 * ν))
          (fun s ↦ (1 - 2 * ν) * s ^ (-2 * ν)) hEk1_lt_Ek hcont hderiv
        have hξ_pos : 0 < ξ := hEk1_pos.trans hξ_mem.1
        have hmvt :
            lyapunovErr f F ρ x (k + 1) ^ (1 - 2 * ν) - lyapunovErr f F ρ x k ^ (1 - 2 * ν) =
            (2 * ν - 1) * ξ ^ (-2 * ν) * (lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1)) := by
          have hne : lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) ≠ 0 :=
            (sub_pos.2 hEk1_lt_Ek).ne'
          have hmul := (eq_div_iff hne).1 hξ_eq
          linarith
        have hξ_ge : lyapunovErr f F ρ x k ^ (-2 * ν) ≤ ξ ^ (-2 * ν) :=
          Real.rpow_le_rpow_of_nonpos hξ_pos hξ_mem.2.le (by linarith)
        have hEk_cancel :
            lyapunovErr f F ρ x k ^ (-2 * ν) * lyapunovErr f F ρ x k ^ (2 * ν) = 1 := by
          rw [← Real.rpow_add (hEk_pos k hk), show -2 * ν + 2 * ν = 0 by ring, Real.rpow_zero]
        have hdiff_ge : cBar ≤ lyapunovErr f F ρ x k ^ (-2 * ν) *
            (lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1)) := by
          have hmul := mul_le_mul_of_nonneg_left hcE
            (Real.rpow_pos_of_pos (hEk_pos k hk) (-2 * ν)).le
          calc cBar = cBar *
                (lyapunovErr f F ρ x k ^ (-2 * ν) * lyapunovErr f F ρ x k ^ (2 * ν)) := by
                rw [hEk_cancel, mul_one]
            _ = lyapunovErr f F ρ x k ^ (-2 * ν) *
                (cBar * lyapunovErr f F ρ x k ^ (2 * ν)) := by ring
            _ ≤ lyapunovErr f F ρ x k ^ (-2 * ν) *
                (lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1)) := hmul
        have hstep1 : (2 * ν - 1) * cBar ≤
            lyapunovErr f F ρ x (k + 1) ^ (1 - 2 * ν) - lyapunovErr f F ρ x k ^ (1 - 2 * ν) := by
          rw [hmvt]
          calc (2 * ν - 1) * cBar
              ≤ (2 * ν - 1) * (lyapunovErr f F ρ x k ^ (-2 * ν) *
                  (lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1))) :=
                mul_le_mul_of_nonneg_left hdiff_ge h2ν1_pos.le
            _ ≤ (2 * ν - 1) * (ξ ^ (-2 * ν) *
                  (lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hξ_ge (sub_pos.2 hEk1_lt_Ek).le) h2ν1_pos.le
            _ = (2 * ν - 1) * ξ ^ (-2 * ν) *
                  (lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1)) := by ring
        have hhalf : (2 * ν - 1) * cBar / 2 ≤ (2 * ν - 1) * cBar := by
          have : 0 ≤ (2 * ν - 1) * cBar := by positivity
          linarith
        exact (min_le_left _ _).trans (hhalf.trans hstep1)
      · push Not at hcase
        have hpow_gt : 2 * lyapunovErr f F ρ x (k + 1) ^ (2 * ν) <
            lyapunovErr f F ρ x k ^ (2 * ν) := by
          have h1' := mul_lt_mul_of_pos_left hcase
            (mul_pos (Real.rpow_pos_of_pos (hEk_pos k hk) (2 * ν))
              (Real.rpow_pos_of_pos hEk1_pos (2 * ν)))
          have hc1 : lyapunovErr f F ρ x k ^ (2 * ν) * lyapunovErr f F ρ x k ^ (-2 * ν) = 1 := by
            rw [← Real.rpow_add (hEk_pos k hk), show 2 * ν + -2 * ν = 0 by ring, Real.rpow_zero]
          have hc2 : lyapunovErr f F ρ x (k + 1) ^ (2 * ν) *
              lyapunovErr f F ρ x (k + 1) ^ (-2 * ν) = 1 := by
            rw [← Real.rpow_add hEk1_pos, show 2 * ν + -2 * ν = 0 by ring, Real.rpow_zero]
          calc 2 * lyapunovErr f F ρ x (k + 1) ^ (2 * ν)
              = (lyapunovErr f F ρ x k ^ (2 * ν) * lyapunovErr f F ρ x (k + 1) ^ (2 * ν)) *
                (2 * lyapunovErr f F ρ x k ^ (-2 * ν)) := by
                calc 2 * lyapunovErr f F ρ x (k + 1) ^ (2 * ν)
                    = 2 * lyapunovErr f F ρ x (k + 1) ^ (2 * ν) *
                      (lyapunovErr f F ρ x k ^ (2 * ν) * lyapunovErr f F ρ x k ^ (-2 * ν)) := by
                      rw [hc1, mul_one]
                  _ = _ := by ring
            _ < (lyapunovErr f F ρ x k ^ (2 * ν) * lyapunovErr f F ρ x (k + 1) ^ (2 * ν)) *
                lyapunovErr f F ρ x (k + 1) ^ (-2 * ν) := h1'
            _ = lyapunovErr f F ρ x k ^ (2 * ν) *
                (lyapunovErr f F ρ x (k + 1) ^ (2 * ν) *
                  lyapunovErr f F ρ x (k + 1) ^ (-2 * ν)) := by ring
            _ = lyapunovErr f F ρ x k ^ (2 * ν) := by rw [hc2, mul_one]
        have hEk1_le_q : lyapunovErr f F ρ x (k + 1) ≤ q * lyapunovErr f F ρ x k := by
          have hr1 := Real.rpow_le_rpow (by positivity) hpow_gt.le
            (show (0 : ℝ) ≤ 1 / (2 * ν) by positivity)
          rw [Real.mul_rpow two_pos.le (Real.rpow_pos_of_pos hEk1_pos _).le,
            ← Real.rpow_mul hEk1_pos.le, ← Real.rpow_mul (hEk_pos k hk).le,
            mul_one_div_cancel (by positivity : (2 * ν : ℝ) ≠ 0), Real.rpow_one,
            Real.rpow_one] at hr1
          have hmul := mul_le_mul_of_nonneg_left hr1 hq_pos.le
          have hq_cancel : q * (2 : ℝ) ^ (1 / (2 * ν)) = 1 := by
            dsimp [q]; rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
          calc lyapunovErr f F ρ x (k + 1) = (q * (2 : ℝ) ^ (1 / (2 * ν))) *
                lyapunovErr f F ρ x (k + 1) := by rw [hq_cancel, one_mul]
            _ = q * ((2 : ℝ) ^ (1 / (2 * ν)) * lyapunovErr f F ρ x (k + 1)) := by ring
            _ ≤ q * lyapunovErr f F ρ x k := hmul
        have hpow_ge : q ^ (1 - 2 * ν) * lyapunovErr f F ρ x k ^ (1 - 2 * ν) ≤
            lyapunovErr f F ρ x (k + 1) ^ (1 - 2 * ν) := by
          rw [← Real.mul_rpow hq_pos.le (hEk_pos k hk).le]
          exact Real.rpow_le_rpow_of_nonpos hEk1_pos hEk1_le_q (by linarith)
        have hEk_rpow_ge : B ≤ lyapunovErr f F ρ x k ^ (1 - 2 * ν) :=
          Real.rpow_le_rpow_of_nonpos (hEk_pos k hk) (lyapunovErr_antitone hlqp hk) (by linarith)
        have hstep2 : (q ^ (1 - 2 * ν) - 1) * B ≤
            lyapunovErr f F ρ x (k + 1) ^ (1 - 2 * ν) - lyapunovErr f F ρ x k ^ (1 - 2 * ν) := by
          have h1' : (q ^ (1 - 2 * ν) - 1) * B ≤
              (q ^ (1 - 2 * ν) - 1) * lyapunovErr f F ρ x k ^ (1 - 2 * ν) :=
            mul_le_mul_of_nonneg_left hEk_rpow_ge (sub_pos.2 hq_pow_gt1).le
          linarith
        exact (min_le_right _ _).trans hstep2
    have hlinear : ∀ m : ℕ, μ * (m : ℝ) + B ≤ lyapunovErr f F ρ x (k₁ + m) ^ (1 - 2 * ν) := by
      intro m
      induction m with
      | zero => simp [B]
      | succ m ih =>
        have hst := hstep_sub (k₁ + m) (Nat.le_add_right k₁ m)
        rw [show k₁ + (m + 1) = k₁ + m + 1 by omega, Nat.cast_add, Nat.cast_one]
        linarith
    let C := C₀ * (1 + μ / B) ^ ((1 - ν) / (2 * ν - 1))
    have hC_pos : 0 < C := mul_pos hC₀_pos (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨C, hC_pos, μ, hμ_pos, k₁, hk₁_ge1, fun k hk ↦ ?_⟩
    have hk_ge_k₀ : k₀ ≤ k := (le_max_left k₀ N).trans ((le_max_left _ 1).trans hk.le)
    have hk1_le : k₁ ≤ k - 1 := by omega
    have hk1N : N ≤ k - 1 := (le_max_right k₀ N).trans ((le_max_left _ 1).trans hk1_le)
    have hmax_le : max (lyapunovErr f F ρ x k ^ (1 - ν))
        (Real.sqrt (lyapunovErr f F ρ x (k - 1))) ≤
        lyapunovErr f F ρ x (k - 1) ^ (1 - ν) := by
      refine max_le ?_ ?_
      · exact Real.rpow_le_rpow (hEk_pos k hk.le).le (lyapunovErr_antitone hlqp (Nat.sub_le k 1))
          h1ν_pos.le
      · rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge (hEk_pos (k - 1) hk1_le) (hN (k - 1) hk1N).1
          (by linarith)
    let m := k - 1 - k₁
    have hm_eq : k₁ + m = k - 1 := by omega
    have hkm_eq : ((k - k₁ : ℕ) : ℝ) = (m : ℝ) + 1 := by
      have : k - k₁ = m + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    have hden_pos : 0 < μ * (m : ℝ) + B := by positivity
    have hden1_pos : 0 < μ * ((k - k₁ : ℕ) : ℝ) + B := by positivity
    have hEm_ge : μ * (m : ℝ) + B ≤ lyapunovErr f F ρ x (k - 1) ^ (1 - 2 * ν) := by
      rw [← hm_eq]; exact hlinear m
    have hEm_inv : lyapunovErr f F ρ x (k - 1) ^ (2 * ν - 1) ≤ 1 / (μ * (m : ℝ) + B) := by
      have h1' : (lyapunovErr f F ρ x (k - 1) ^ (1 - 2 * ν))⁻¹ ≤ (μ * (m : ℝ) + B)⁻¹ :=
        inv_anti₀ hden_pos hEm_ge
      rw [← Real.rpow_neg (hEk_pos (k - 1) hk1_le).le, show -(1 - 2 * ν) = 2 * ν - 1 by ring,
        ← one_div] at h1'
      exact h1'
    have hshift_den : 1 / (μ * (m : ℝ) + B) ≤
        (1 + μ / B) * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + B)) := by
      have hmul : μ * ((k - k₁ : ℕ) : ℝ) + B ≤ (1 + μ / B) * (μ * (m : ℝ) + B) := by
        rw [hkm_eq]
        have hpos_ex : 0 ≤ (μ ^ 2 / B) * (m : ℝ) := by positivity
        have hexp : (1 + μ / B) * (μ * (m : ℝ) + B) =
            μ * ((m : ℝ) + 1) + B + (μ ^ 2 / B) * (m : ℝ) := by field_simp [hB_pos.ne']; ring
        linarith
      rw [mul_one_div, div_le_div_iff₀ hden_pos hden1_pos, one_mul]
      linarith
    have hEm_pow : lyapunovErr f F ρ x (k - 1) ^ (1 - ν) ≤
        (1 + μ / B) ^ ((1 - ν) / (2 * ν - 1)) *
          (1 / (μ * ((k - k₁ : ℕ) : ℝ) + B)) ^ ((1 - ν) / (2 * ν - 1)) := by
      have hexp_eq : lyapunovErr f F ρ x (k - 1) ^ (1 - ν) =
          (lyapunovErr f F ρ x (k - 1) ^ (2 * ν - 1)) ^ ((1 - ν) / (2 * ν - 1)) := by
        rw [← Real.rpow_mul (hEk_pos (k - 1) hk1_le).le, mul_div_cancel₀ _ h2ν1_pos.ne']
      rw [hexp_eq]
      calc (lyapunovErr f F ρ x (k - 1) ^ (2 * ν - 1)) ^ ((1 - ν) / (2 * ν - 1))
          ≤ ((1 + μ / B) * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + B))) ^ ((1 - ν) / (2 * ν - 1)) :=
            Real.rpow_le_rpow (Real.rpow_pos_of_pos (hEk_pos (k - 1) hk1_le) _).le
              (hEm_inv.trans hshift_den) (by positivity)
        _ = (1 + μ / B) ^ ((1 - ν) / (2 * ν - 1)) *
            (1 / (μ * ((k - k₁ : ℕ) : ℝ) + B)) ^ ((1 - ν) / (2 * ν - 1)) :=
            Real.mul_rpow (by positivity) (by positivity)
    calc ‖x k - xStar‖
        ≤ C₀ * max (lyapunovErr f F ρ x k ^ (1 - ν))
            (Real.sqrt (lyapunovErr f F ρ x (k - 1))) := hrate0 k hk_ge_k₀
      _ ≤ C₀ * lyapunovErr f F ρ x (k - 1) ^ (1 - ν) :=
          mul_le_mul_of_nonneg_left hmax_le hC₀_pos.le
      _ ≤ C₀ * ((1 + μ / B) ^ ((1 - ν) / (2 * ν - 1)) *
            (1 / (μ * ((k - k₁ : ℕ) : ℝ) + B)) ^ ((1 - ν) / (2 * ν - 1))) :=
          mul_le_mul_of_nonneg_left hEm_pow hC₀_pos.le
      _ = C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + B)) ^ ((1 - ν) / (2 * ν - 1)) := by
          dsimp [C]; ring

/-- **Theorem 3 (Unified KL convergence rates,
`revision4_corrected.tex:776-794`)**: combines all three exponent regimes (`\nu = 0`,
`\nu \in (0, 1/2]`, and `\nu \in (1/2, 1)`) in a single statement. -/
theorem kl_convergence_rates
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ν : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hkl : HasSmoothKLAt (penaltyFn f F ρ) xStar (fun s : ℝ ↦ s ^ (1 - ν))) :
    let cBar := βUnder / ((1 - ν) ^ 2 * gammaMax M_F ρ βBar ^ 2)
    (ν = 0 → ∃ k₁ : ℕ, ∀ k ≥ k₁, x k = xStar) ∧
      (0 < ν → ν ≤ 1 / 2 →
        ∃ C > 0, ∃ k₁ ≥ 1, ∀ k ≥ k₁,
          ‖x k - xStar‖ ≤
            C * (Real.sqrt (lyapunovErr f F ρ x k₁) /
              Real.sqrt ((1 + cBar * lyapunovErr f F ρ x k₁ ^ (2 * ν - 1)) ^ (k - k₁)))) ∧
      (1 / 2 < ν → ν < 1 →
        ∃ C > 0, ∃ μ > 0, ∃ k₁ ≥ 1, ∀ k > k₁,
          ‖x k - xStar‖ ≤
            C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + lyapunovErr f F ρ x k₁ ^ (1 - 2 * ν))) ^
              ((1 - ν) / (2 * ν - 1))) :=
  ⟨fun h0 ↦ kl_finite_termination h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS hx_lim (h0 ▸ hkl),
    fun hpos hle ↦ kl_linear_convergence h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hβBar_ge hxS hx_lim
      hpos hle hkl,
    fun hgt hlt ↦ kl_sublinear_convergence h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hβBar_ge hxS hx_lim
      hgt hlt hkl⟩

end ConvergenceRates

end

end Papers.arxiv_2402_15639
