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

public import Papers.arxiv_2402_15639.Defs
public import Papers.arxiv_2402_15639.Descent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Linearized Quadratic Penalty Method: Convergence and Complexity

Formalization of Section 4.1 (`\label{sec4}`: eq. `\eqref{limit}`, step-length convergence
`\lim_{k \to \infty} \|\Delta x_k\| = 0` (`revision4_corrected.tex:629`), and Theorem 1) and
Section 4.3 (`\label{alg2}`: Algorithm 3 trial-penalty termination)
of El Bourkhissi and Necoara (`revision4_corrected.tex`, `arXiv:2402.15639v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2402_15639.norm_penaltyGrad_succ_le_gammaBoundV2`: uniform gradient bound in
  terms of step length under an explicit upper bound `\beta_k \le \bar{\beta}`.
* `Papers.arxiv_2402_15639.sum_step_sq_le`, `Papers.arxiv_2402_15639.summable_step_sq`,
  `Papers.arxiv_2402_15639.tendsto_step_sub_zero`: telescoping descent bound `\eqref{limit}`,
  step square-summability, and `\lim_{k \to \infty} \|x_{k+1} - x_k\| = 0`
  (`revision4_corrected.tex:629`).
* `main_result_limitPoints`: limit-point conclusion of Theorem 1 on cluster points, uniform
  multiplier boundedness, and `O(\epsilon)`
  feasibility.
* `Papers.arxiv_2402_15639.firstOrder_complexity_stationarity`,
  `Papers.arxiv_2402_15639.firstOrder_complexity_stationarity_two_half`,
  `Papers.arxiv_2402_15639.isScaledEpsFirstOrderSol_of_small_grad`,
  `Papers.arxiv_2402_15639.firstOrder_complexity_kkt`: Theorem 1 giving
  `O(\epsilon^{-2.5})` stationarity and first-order KKT complexity with
  `\underline{\beta} = \Theta(\sqrt{\rho})` and `\rho = O(\epsilon^{-1})`.
* `Papers.arxiv_2402_15639.trial_rho_termination`,
  `Papers.arxiv_2402_15639.trial_rho_termination_inv_eps`,
  `Papers.arxiv_2402_15639.trial_rho_isEpsFirstOrderSol`: outer-loop termination bounds and
  first-order KKT guarantee for Algorithm 3.
-/

public section

namespace Papers.arxiv_2402_15639

open Filter Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

section Helpers

private theorem continuousOn_of_norm_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {g : X → Y} {S : Set X} {L : ℝ}
    (hL : 0 ≤ L) (hg : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    ContinuousOn g S := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖g y - g x‖ ≤ L * ‖y - x‖ := hg y hy x hx
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

private theorem exists_bound_norm_gradient {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F : ℝ}
    (h2 : Assumption2 f F S M_F L_f L_F) :
    ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ x ∈ S, ‖gradient f x‖ ≤ M_f := by
  rcases h2.2 with ⟨hcomp, _, hLf_pos, _, hgrad, _, _, _⟩
  obtain ⟨C, hC⟩ :=
    hcomp.exists_bound_of_continuousOn (continuousOn_of_norm_sub_le hLf_pos.le hgrad)
  exact ⟨max 0 C, le_max_left _ _, fun x hx ↦ (hC x hx).trans (le_max_right _ _)⟩

end Helpers

section StepSummability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Uniform gradient bound in terms of step length and `gammaBoundV2` under an explicit
upper bound `∀ k ≥ 1, β k ≤ βBar`. -/
theorem norm_penaltyGrad_succ_le_gammaBoundV2
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ)
    (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar) (hxS : ∀ k : ℕ, x k ∈ S) (k : ℕ) :
    ‖penaltyGrad f F ρ (x (k + 1))‖ ≤
      gammaBoundV2 L_f L_F M_F ρ (fInf f) (alphaBar + c₀) βBar * ‖x (k + 1) - x k‖ := by
  have hgrad := norm_penaltyGrad_succ_le h1 h2 hf hF hlqp hxS k
  have hP := (lyapunov_bounded hf.continuous h1 h3 hρ hx₀ hlqp k).2
  have hB := adaptiveBetaBound_mono (L_f := L_f) (ρ := ρ) (fBar := fInf f) h2.2.2.2.2.1.le hP
  have hβ := hβBar (k + 1) (Nat.le_add_left 1 k)
  have hgam : gammaBoundV2 L_f L_F M_F ρ (fInf f) (penaltyFn f F ρ (x k)) (β (k + 1)) ≤
      gammaBoundV2 L_f L_F M_F ρ (fInf f) (alphaBar + c₀) βBar := by
    simp only [gammaBoundV2_apply]
    linarith
  exact hgrad.trans (mul_le_mul_of_nonneg_right hgam (norm_nonneg _))

private theorem betaUnder_half_mul_step_sq_le
    {f : E → ℝ} {F : E → G} {ρ βUnder : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (hlqp : IsLQPSequence f F ρ βUnder x β) (k : ℕ) :
    (βUnder / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1)) := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, _, hβ_ge, _, hdec⟩
  have hle : (βUnder / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hβ_ge (k + 1) (Nat.le_add_left 1 k)) two_pos.le) (sq_nonneg _)
  linarith [hdec k]

private theorem sum_penalty_diff_range_le
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ)
    (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) (K : ℕ) :
    ∑ i ∈ Finset.range K, (penaltyFn f F ρ (x i) - penaltyFn f F ρ (x (i + 1))) ≤
      (alphaBar + c₀) - penaltyInf f F ρ := by
  have htel : ∑ i ∈ Finset.range K, (penaltyFn f F ρ (x i) - penaltyFn f F ρ (x (i + 1))) =
      penaltyFn f F ρ (x 0) - penaltyFn f F ρ (x K) := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel]
  linarith [(lyapunov_bounded hf h1 h3 hρ hx₀ hlqp 0).2,
    (lyapunov_bounded hf h1 h3 hρ hx₀ hlqp K).1]

/-- **Equation `\eqref{limit}`**: telescoping bound on the weighted squared step lengths. -/
theorem sum_step_sq_le
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ)
    (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) (K : ℕ) :
    ∑ i ∈ Finset.range K, (β (i + 1) / 2) * ‖x (i + 1) - x i‖ ^ 2 ≤
      (alphaBar + c₀) - penaltyInf f F ρ :=
  (Finset.sum_le_sum fun i _ ↦ by linarith [(isLQPSequence_iff.1 hlqp).2.2.2.2 i]).trans
    (sum_penalty_diff_range_le hf h1 h3 hρ hx₀ hlqp K)

/-- Square-summability of LQP iterate steps `\sum_{k=0}^\infty \|x_{k+1} - x_k\|^2 < \infty`. -/
theorem summable_step_sq
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ)
    (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) :
    Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖ ^ 2) := by
  have hβU : 0 < βUnder := (isLQPSequence_iff.1 hlqp).2.1
  refine summable_of_sum_range_le (c := ((alphaBar + c₀) - penaltyInf f F ρ) / (βUnder / 2))
    (fun k ↦ sq_nonneg _) fun K ↦ ?_
  have hbound : ∑ i ∈ Finset.range K, (βUnder / 2) * ‖x (i + 1) - x i‖ ^ 2 ≤
      (alphaBar + c₀) - penaltyInf f F ρ :=
    (Finset.sum_le_sum fun i _ ↦ betaUnder_half_mul_step_sq_le hlqp i).trans
      (sum_penalty_diff_range_le hf h1 h3 hρ hx₀ hlqp K)
  rw [← Finset.mul_sum] at hbound
  exact (le_div_iff₀' (half_pos hβU)).2 hbound

/-- **Step-length convergence (`revision4_corrected.tex:629`)**: consecutive step lengths tend
to zero, `\lim_{k \to \infty} \|x_{k+1} - x_k\| = 0`. -/
theorem tendsto_step_sub_zero
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ)
    (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) :
    Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hsq := (summable_step_sq hf h1 h3 hρ hx₀ hlqp).tendsto_atTop_zero
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end StepSummability

section LimitPoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [FiniteDimensional ℝ G]

/-- **Theorem 1 (Limit points,
`revision4_corrected.tex:564-567, 620-638`)**:
there exists a uniform multiplier bound `M ≥ 0` (independent of `ρ`, `x`, `β`, `ε`, and the
cluster point `xStar`) such that for any LQP sequence in `S` with `ρ ≥ 1`, `β k ≤ βBar`, and
`\eqref{eq4}`, every subsequence limit point `xStar` lies in `S`, satisfies
`\nabla \mathcal{P}_\rho(xStar) = 0` and `‖ρ • F xStar‖ ≤ M`, and achieves `‖F xStar‖ ≤ M * ε`
whenever `0 < ε` and `max 1 ε⁻¹ ≤ ρ`. -/
theorem main_result_limitPoints
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ : ℝ}
    (h1 : Assumption1 f)
    (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {ρ βUnder βBar : ℝ} {x : ℕ → E} {β : ℕ → ℝ} {φ : ℕ → ℕ} {xStar : E},
        1 ≤ ρ →
        ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ) →
        IsLQPSequence f F ρ βUnder x β →
        (∀ k ≥ 1, β k ≤ βBar) →
        (∀ k : ℕ, x k ∈ S) →
        StrictMono φ →
        Tendsto (x ∘ φ) atTop (𝓝 xStar) →
        xStar ∈ S ∧
          penaltyGrad f F ρ xStar = 0 ∧
          gradient f xStar + (fderiv ℝ F xStar).adjoint (ρ • F xStar) = 0 ∧
          ‖ρ • F xStar‖ ≤ M ∧
          ∀ {ε : ℝ}, 0 < ε → max 1 ε⁻¹ ≤ ρ → ‖F xStar‖ ≤ M * ε := by
  rcases h2.2 with ⟨hcomp, hMF_pos, hLf_pos, hLF_pos, _, _, hJF, hlicq⟩
  obtain ⟨σ, hσ_pos, hσ⟩ :=
    exists_pos_licq_const hcomp (continuousOn_of_norm_sub_le hLF_pos.le hJF) hlicq
  obtain ⟨M_f, hMf_nn, hMf⟩ := exists_bound_norm_gradient h2
  refine ⟨M_f / σ, div_nonneg hMf_nn hσ_pos.le, ?_⟩
  intro ρ βUnder βBar x β φ xStar hρ hx₀ hlqp hβBar hxS hφ_mono hlim
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hxStar_mem : xStar ∈ S :=
    hcomp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hxS (φ n))
  have hpg_cont : ContinuousOn (penaltyGrad f F ρ) S :=
    continuousOn_of_norm_sub_le
      (lipschitzPenaltyConst_pos hMF_pos hLf_pos hLF_pos hρ_pos.le (deltaF_nonneg F S)).le
      fun a ha b hb ↦ norm_penaltyGrad_sub_le h2 hF hρ_pos.le ha hb
  have hpg_lim : Tendsto (fun n ↦ ‖penaltyGrad f F ρ (x (φ (n + 1)))‖) atTop
      (𝓝 ‖penaltyGrad f F ρ xStar‖) := by
    have htend : Tendsto (fun n ↦ x (φ (n + 1))) atTop (𝓝[S] xStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlim.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall fun n ↦ hxS (φ (n + 1)))
    exact ((hpg_cont xStar hxStar_mem).tendsto.comp htend).norm
  let ψ : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
  have hψ_succ : ∀ n : ℕ, ψ n + 1 = φ (n + 1) := fun n ↦ by
    have hge : n + 1 ≤ φ (n + 1) := hφ_mono.id_le (n + 1); dsimp only [ψ]; omega
  have hψ_top : Tendsto ψ atTop atTop := tendsto_atTop_atTop.2 fun b ↦
    ⟨b, fun n hn ↦ by
      have hge : n + 1 ≤ φ (n + 1) := hφ_mono.id_le (n + 1); dsimp only [ψ]; omega⟩
  have hstep_zero : Tendsto (fun n ↦ ‖x (ψ n + 1) - x (ψ n)‖) atTop (𝓝 0) :=
    (tendsto_step_sub_zero hf.continuous h1 h3 hρ_pos hx₀ hlqp).comp hψ_top
  let Γ := gammaBoundV2 L_f L_F M_F ρ (fInf f) (alphaBar + c₀) βBar
  have hpg_zero : Tendsto (fun n ↦ ‖penaltyGrad f F ρ (x (φ (n + 1)))‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun n ↦ Γ * ‖x (ψ n + 1) - x (ψ n)‖) (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [← hψ_succ n]
        exact norm_penaltyGrad_succ_le_gammaBoundV2 h1 h2 h3 hf hF hρ_pos hx₀ hlqp hβBar hxS _)
      (by simpa using hstep_zero.const_mul Γ)
  have hpg_eq_zero : penaltyGrad f F ρ xStar = 0 :=
    norm_eq_zero.1 (tendsto_nhds_unique hpg_lim hpg_zero)
  have hstat : gradient f xStar + (fderiv ℝ F xStar).adjoint (ρ • F xStar) = 0 := by
    simpa [penaltyGrad_apply, map_smul] using hpg_eq_zero
  have hlam_bound : ‖ρ • F xStar‖ ≤ M_f / σ := by
    have h1' := hσ xStar hxStar_mem (ρ • F xStar)
    rw [eq_neg_of_add_eq_zero_right hstat, norm_neg] at h1'
    exact (le_div_iff₀' hσ_pos).2 (h1'.trans (hMf xStar hxStar_mem))
  refine ⟨hxStar_mem, hpg_eq_zero, hstat, hlam_bound, fun {ε} hε hε_le ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at hlam_bound
  have h1' : ε⁻¹ * ‖F xStar‖ ≤ M_f / σ :=
    (mul_le_mul_of_nonneg_right ((le_max_right 1 ε⁻¹).trans hε_le) (norm_nonneg _)).trans
      hlam_bound
  calc ‖F xStar‖ = ε * (ε⁻¹ * ‖F xStar‖) := by rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    _ ≤ ε * (M_f / σ) := mul_le_mul_of_nonneg_left h1' hε.le
    _ = M_f / σ * ε := mul_comm _ _

end LimitPoints

section StationarityComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Theorem 1 (`revision4_corrected.tex:570-601`), stationarity bound**:
for any `ρ ≥ 1`, `ε > 0`, and LQP sequence in `S` satisfying `β k ≤ βBar` and `\eqref{eq4}`,
there is an iterate `kStar ∈ {1, ..., K}` with `‖∇ P_ρ(x_{kStar})‖ ≤ ε` for
`K = ⌈4 * (B + βBar)^2 * D / (βUnder * ε^2) + 2 * ρ * M_F * L_F * D / (βUnder * ε)⌉₊ + 1`. -/
theorem firstOrder_complexity_stationarity
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ε : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F) (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 1 ≤ ρ) (hε : 0 < ε)
    (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hxS : ∀ k : ℕ, x k ∈ S) (hβBar : ∀ k ≥ 1, β k ≤ βBar) :
    let D := max 1 ((alphaBar + c₀) - fInf f)
    let B := adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀)
    ∃ kStar ∈ Finset.Icc 1
        (⌈4 * (B + βBar) ^ 2 * D / (βUnder * ε ^ 2) +
          2 * ρ * M_F * L_F * D / (βUnder * ε)⌉₊ + 1),
      ‖penaltyGrad f F ρ (x kStar)‖ ≤ ε := by
  intro D B
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, hβU, hβ_ge, _, _⟩
  rcases h2.2 with ⟨_, hMF_pos, hLf_pos, hLF_pos, _, _, _, _⟩
  have hD_pos : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hB_pos : 0 < B := adaptiveBetaBound_pos hLf_pos hLF_pos.le
  have hβBar_pos : 0 < βBar := hβU.trans_le ((hβ_ge 1 le_rfl).trans (hβBar 1 le_rfl))
  let N := 4 * (B + βBar) ^ 2 * D / (βUnder * ε ^ 2) + 2 * ρ * M_F * L_F * D / (βUnder * ε)
  let K := ⌈N⌉₊ + 1
  by_contra hnone; push Not at hnone
  let c₁ := 4 * (B + βBar) ^ 2 / (βUnder * ε ^ 2)
  let c₂ := 2 * ρ * M_F * L_F / (βUnder * ε)
  have hc_nn : 0 ≤ c₁ + c₂ := by dsimp [c₁, c₂]; positivity
  have hstep_gt : ∀ i ∈ Finset.range K,
      1 < (c₁ + c₂) * (penaltyFn f F ρ (x i) - penaltyFn f F ρ (x (i + 1))) := by
    intro i hi
    have hi_mem : i + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨Nat.le_add_left 1 i,
      Nat.succ_le_of_lt (Finset.mem_range.1 hi)⟩
    have hgrad_gt : ε < ‖penaltyGrad f F ρ (x (i + 1))‖ := hnone (i + 1) hi_mem
    have hquad := norm_penaltyGrad_succ_le_quad h1 h2 hf hF hlqp hxS i
    have hB_le : adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x i)) ≤ B :=
      adaptiveBetaBound_mono hLF_pos.le (lyapunov_bounded hf.continuous h1 h3 hρ_pos hx₀ hlqp i).2
    have hβ_le : β (i + 1) ≤ βBar := hβBar (i + 1) (Nat.le_add_left 1 i)
    have hd_nn : 0 ≤ ‖x (i + 1) - x i‖ := norm_nonneg _
    have hlin_gt : ε < (B + βBar) * ‖x (i + 1) - x i‖ +
        (ρ * M_F * L_F / 2) * ‖x (i + 1) - x i‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (add_le_add hB_le hβ_le) hd_nn
      linarith
    let u := (B + βBar) * ‖x (i + 1) - x i‖ / ε
    let v := (ρ * M_F * L_F / 2) * ‖x (i + 1) - x i‖ ^ 2 / ε
    have huv : 1 < u + v := by
      have hdiv := (div_lt_div_iff_of_pos_right hε).2 hlin_gt
      rw [div_self hε.ne', add_div] at hdiv
      exact hdiv
    have hquad_uv : 1 < 2 * u ^ 2 + 2 * v := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hid : 2 * u ^ 2 + 2 * v = (c₁ + c₂) * ((βUnder / 2) * ‖x (i + 1) - x i‖ ^ 2) := by
      dsimp [u, v, c₁, c₂]; field_simp [hβU.ne', hε.ne']; ring
    have hdec := mul_le_mul_of_nonneg_left (betaUnder_half_mul_step_sq_le hlqp i) hc_nn
    linarith
  have hK_ne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  have hsum_gt : (K : ℝ) < ∑ i ∈ Finset.range K,
      (c₁ + c₂) * (penaltyFn f F ρ (x i) - penaltyFn f F ρ (x (i + 1))) := by
    calc (K : ℝ) = ∑ _i ∈ Finset.range K, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ < ∑ i ∈ Finset.range K,
          (c₁ + c₂) * (penaltyFn f F ρ (x i) - penaltyFn f F ρ (x (i + 1))) :=
          Finset.sum_lt_sum_of_nonempty hK_ne hstep_gt
  have hsum_le : ∑ i ∈ Finset.range K,
      (penaltyFn f F ρ (x i) - penaltyFn f F ρ (x (i + 1))) ≤ D := by
    have h1' := sum_penalty_diff_range_le hf.continuous h1 h3 hρ_pos hx₀ hlqp K
    have hinf := fInf_le_penaltyInf (F := F) hf.continuous h1 hρ_pos.le
    exact h1'.trans ((by linarith : (alphaBar + c₀) - penaltyInf f F ρ ≤ (alphaBar + c₀) -
      fInf f).trans (le_max_right _ _))
  have hbound : (K : ℝ) < N := by
    have hmul : (c₁ + c₂) * ∑ i ∈ Finset.range K,
        (penaltyFn f F ρ (x i) - penaltyFn f F ρ (x (i + 1))) ≤ (c₁ + c₂) * D :=
      mul_le_mul_of_nonneg_left hsum_le hc_nn
    rw [← Finset.mul_sum] at hsum_gt
    have hN_eq : (c₁ + c₂) * D = N := by dsimp [c₁, c₂, N]; ring
    linarith
  have hK_ge : N < (K : ℝ) := by
    have hceil : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
    dsimp [K]; push_cast; linarith
  linarith

/-- **Theorem 1 (`O(ε⁻²·⁵)` stationarity complexity)**:
under `c_lo * √ρ ≤ βUnder`, `βBar ≤ c_hi * √ρ`, and `1 ≤ ρ ≤ C_R / ε` with `0 < ε ≤ 1`,
there exists a uniform constant `C > 0` (independent of `ρ`, `βUnder`, `βBar`, `ε`, `x`, `β`)
such that Algorithm 1 finds `‖∇ P_ρ(x_{kStar})‖ ≤ ε` within `⌈C * ε ^ (-(5/2))⌉₊ + 1` steps. -/
theorem firstOrder_complexity_stationarity_two_half
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ c_lo c_hi C_R : ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F) (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (hC_R : 0 < C_R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ρ βUnder βBar ε : ℝ} {x : ℕ → E} {β : ℕ → ℝ},
        1 ≤ ρ → ρ ≤ C_R / ε → 0 < ε → ε ≤ 1 →
        c_lo * Real.sqrt ρ ≤ βUnder → βBar ≤ c_hi * Real.sqrt ρ →
        ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ) →
        IsLQPSequence f F ρ βUnder x β →
        (∀ k : ℕ, x k ∈ S) →
        (∀ k ≥ 1, β k ≤ βBar) →
        ∃ kStar ∈ Finset.Icc 1 (⌈C * ε ^ (-(5 / 2 : ℝ))⌉₊ + 1),
          ‖penaltyGrad f F ρ (x kStar)‖ ≤ ε := by
  rcases h2.2 with ⟨_, hMF_pos, hLf_pos, hLF_pos, _, _, _, _⟩
  let D := max 1 ((alphaBar + c₀) - fInf f)
  have hD_pos : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let K₁ := L_f + L_F * Real.sqrt (2 * D) + c_hi
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  let C := (4 * K₁ ^ 2 * D / c_lo + 2 * M_F * L_F * D / c_lo) * Real.sqrt C_R
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro ρ βUnder βBar ε x β hρ hρ_le hε_pos hε_le hβ_lo hβ_hi hx₀ hlqp hxS hβBar
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hsqrt_ge1 : 1 ≤ Real.sqrt ρ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ
  have hsqrt_pos : 0 < Real.sqrt ρ := zero_lt_one.trans_le hsqrt_ge1
  let B := adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀)
  have hB_pos : 0 < B := adaptiveBetaBound_pos hLf_pos hLF_pos.le
  have hβBar_nn : 0 ≤ βBar :=
    (hlqp.2.1.trans_le (hlqp.2.2.1 1 le_rfl)).le.trans (hβBar 1 le_rfl)
  have hB_le : B ≤ (L_f + L_F * Real.sqrt (2 * D)) * Real.sqrt ρ := by
    have hD_ge : (alphaBar + c₀) - fInf f ≤ D := le_max_right _ _
    have hrt1 : L_f ≤ L_f * Real.sqrt ρ := by nlinarith
    have hrt2 : Real.sqrt (2 * ρ) * Real.sqrt ((alphaBar + c₀) - fInf f) ≤
        Real.sqrt (2 * D) * Real.sqrt ρ := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
      have hsq : Real.sqrt ((alphaBar + c₀) - fInf f) ≤ Real.sqrt D := Real.sqrt_le_sqrt hD_ge
      calc Real.sqrt 2 * Real.sqrt ρ * Real.sqrt ((alphaBar + c₀) - fInf f)
          = (Real.sqrt 2 * Real.sqrt ((alphaBar + c₀) - fInf f)) * Real.sqrt ρ := by ring
        _ ≤ (Real.sqrt 2 * Real.sqrt D) * Real.sqrt ρ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
              hsqrt_pos.le
    have hmul := mul_le_mul_of_nonneg_left hrt2 hLF_pos.le
    dsimp [B]; linarith
  have hsum_le : B + βBar ≤ K₁ * Real.sqrt ρ := by
    dsimp [K₁]; linarith
  have hsq_le : (B + βBar) ^ 2 ≤ K₁ ^ 2 * ρ := by
    have hpow := pow_le_pow_left₀ (by positivity) hsum_le 2
    rwa [mul_pow, Real.sq_sqrt hρ_pos.le] at hpow
  have hsqrt_C : Real.sqrt ρ ≤ Real.sqrt C_R * ε ^ (-(1 / 2 : ℝ)) := by
    calc Real.sqrt ρ ≤ Real.sqrt (C_R / ε) := Real.sqrt_le_sqrt hρ_le
      _ = Real.sqrt C_R * Real.sqrt ε⁻¹ := by rw [div_eq_mul_inv, Real.sqrt_mul hC_R.le]
      _ = Real.sqrt C_R * ε ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow ε⁻¹, Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le]
  have hrpow_eq1 : Real.sqrt ρ / ε ^ 2 ≤ Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ)) := by
    calc Real.sqrt ρ / ε ^ 2 ≤ (Real.sqrt C_R * ε ^ (-(1 / 2 : ℝ))) / ε ^ 2 :=
          div_le_div_of_nonneg_right hsqrt_C (sq_nonneg ε)
      _ = Real.sqrt C_R * (ε ^ (-(1 / 2 : ℝ)) * ε ^ (-2 : ℝ)) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_two, ← Real.rpow_neg hε_pos.le]
      _ = Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_add hε_pos]; norm_num
  have hrpow_eq2 : Real.sqrt ρ / ε ≤ Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ)) := by
    calc Real.sqrt ρ / ε ≤ (Real.sqrt C_R * ε ^ (-(1 / 2 : ℝ))) / ε :=
          div_le_div_of_nonneg_right hsqrt_C hε_pos.le
      _ = Real.sqrt C_R * (ε ^ (-(1 / 2 : ℝ)) * ε ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one]
      _ = Real.sqrt C_R * ε ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hε_pos]; norm_num
      _ ≤ Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le (by norm_num)) (Real.sqrt_nonneg _)
  have hρ_div_sqrt : ρ / Real.sqrt ρ = Real.sqrt ρ := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hρ_pos.le]
  have hterm1 : 4 * (B + βBar) ^ 2 * D / (βUnder * ε ^ 2) ≤
      (4 * K₁ ^ 2 * D / c_lo) * (Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ))) := by
    calc 4 * (B + βBar) ^ 2 * D / (βUnder * ε ^ 2)
        ≤ 4 * (K₁ ^ 2 * ρ) * D / ((c_lo * Real.sqrt ρ) * ε ^ 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hD_pos.le)
            (by positivity) (mul_le_mul_of_nonneg_right hβ_lo (sq_nonneg ε))
      _ = (4 * K₁ ^ 2 * D / c_lo) * ((ρ / Real.sqrt ρ) / ε ^ 2) := by ring
      _ = (4 * K₁ ^ 2 * D / c_lo) * (Real.sqrt ρ / ε ^ 2) := by rw [hρ_div_sqrt]
      _ ≤ (4 * K₁ ^ 2 * D / c_lo) * (Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_eq1 (by positivity)
  have hterm2 : 2 * ρ * M_F * L_F * D / (βUnder * ε) ≤
      (2 * M_F * L_F * D / c_lo) * (Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ))) := by
    calc 2 * ρ * M_F * L_F * D / (βUnder * ε)
        ≤ 2 * ρ * M_F * L_F * D / ((c_lo * Real.sqrt ρ) * ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hβ_lo hε_pos.le)
      _ = (2 * M_F * L_F * D / c_lo) * ((ρ / Real.sqrt ρ) / ε) := by ring
      _ = (2 * M_F * L_F * D / c_lo) * (Real.sqrt ρ / ε) := by rw [hρ_div_sqrt]
      _ ≤ (2 * M_F * L_F * D / c_lo) * (Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_eq2 (by positivity)
  have hbudget : 4 * (B + βBar) ^ 2 * D / (βUnder * ε ^ 2) +
      2 * ρ * M_F * L_F * D / (βUnder * ε) ≤ C * ε ^ (-(5 / 2 : ℝ)) := by
    calc 4 * (B + βBar) ^ 2 * D / (βUnder * ε ^ 2) + 2 * ρ * M_F * L_F * D / (βUnder * ε)
        ≤ (4 * K₁ ^ 2 * D / c_lo) * (Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ))) +
            (2 * M_F * L_F * D / c_lo) * (Real.sqrt C_R * ε ^ (-(5 / 2 : ℝ))) :=
          add_le_add hterm1 hterm2
      _ = C * ε ^ (-(5 / 2 : ℝ)) := by dsimp [C]; ring
  obtain ⟨kStar, hkStar_mem, hkStar_grad⟩ :=
    firstOrder_complexity_stationarity h1 h2 h3 hf hF hρ hε_pos hx₀ hlqp hxS hβBar
  have hkStar_le := Finset.mem_Icc.1 hkStar_mem
  exact ⟨kStar, Finset.mem_Icc.2 ⟨hkStar_le.1,
    hkStar_le.2.trans (Nat.add_le_add_right (Nat.ceil_mono hbudget) 1)⟩, hkStar_grad⟩

end StationarityComplexity

section KKTComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
/-- **Theorem 1 (KKT bridge, `revision4_corrected.tex:604-619`)**:
without any small-step assumption, whenever `xStar ∈ S` satisfies `‖∇ P_ρ(xStar)‖ ≤ ε`
with `1 ≤ ρ`, `xStar` is a scaled `(1, c₂)` `ε`-first-order KKT solution for `max 1 ε⁻¹ ≤ ρ`,
and a unit-scaled `ε`-first-order KKT solution whenever `ε ≤ 1` and `R / ε ≤ ρ`. -/
theorem isScaledEpsFirstOrderSol_of_small_grad
    {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F : ℝ}
    (h2 : Assumption2 f F S M_F L_f L_F) :
    ∃ R c₂ : ℝ, 0 < R ∧ 0 < c₂ ∧
      ∀ {ρ ε : ℝ} {xStar : E},
        1 ≤ ρ → 0 < ε → xStar ∈ S → ‖penaltyGrad f F ρ xStar‖ ≤ ε →
        (max 1 ε⁻¹ ≤ ρ → IsScaledEpsFirstOrderSol f F 1 c₂ ε xStar) ∧
        (ε ≤ 1 → R / ε ≤ ρ → IsEpsFirstOrderSol f F ε xStar) := by
  rcases h2.2 with ⟨hcomp, _, _, hLF_pos, _, _, hJF, hlicq⟩
  obtain ⟨σ, hσ_pos, hσ⟩ :=
    exists_pos_licq_const hcomp (continuousOn_of_norm_sub_le hLF_pos.le hJF) hlicq
  obtain ⟨M_f, hMf_nn, hMf⟩ := exists_bound_norm_gradient h2
  let c₂ := (M_f + 1) / σ
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨c₂, c₂, hc₂_pos, hc₂_pos, ?_⟩
  intro ρ ε xStar hρ hε hxS hgrad_le
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hlam_dual : ‖gradient f xStar + (fderiv ℝ F xStar).adjoint (ρ • F xStar)‖ ≤ ε := by
    simpa [penaltyGrad_apply, map_smul] using hgrad_le
  have hσ_bound : σ * ρ * ‖F xStar‖ ≤ M_f + ε := by
    have h1' := hσ xStar hxS (ρ • F xStar)
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at h1'
    have htri : ‖(fderiv ℝ F xStar).adjoint (ρ • F xStar)‖ ≤
        ‖gradient f xStar + (fderiv ℝ F xStar).adjoint (ρ • F xStar)‖ + ‖gradient f xStar‖ := by
      simpa using norm_sub_le (gradient f xStar + (fderiv ℝ F xStar).adjoint (ρ • F xStar))
        (gradient f xStar)
    linarith [hMf xStar hxS]
  refine ⟨fun hρ_max ↦ ?_, fun hε_le hR_le ↦ ?_⟩
  · rw [isScaledEpsFirstOrderSol_iff]
    refine ⟨ρ • F xStar, by simpa using hlam_dual, ?_⟩
    have hε_inv : ε⁻¹ ≤ ρ := (le_max_right 1 ε⁻¹).trans hρ_max
    have h1_le : 1 ≤ ρ * ε := by
      calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
        _ ≤ ρ * ε := mul_le_mul_of_nonneg_right hε_inv hε.le
    have hε_le' : ε ≤ ρ * ε := by nlinarith
    have hnum : σ * ρ * ‖F xStar‖ ≤ σ * ρ * (c₂ * ε) := by
      have hrew : σ * ρ * (c₂ * ε) = (M_f + 1) * (ρ * ε) := by
        dsimp [c₂]; field_simp [hσ_pos.ne']
      nlinarith
    exact le_of_mul_le_mul_left hnum (mul_pos hσ_pos hρ_pos)
  · rw [isEpsFirstOrderSol_iff]
    refine ⟨ρ • F xStar, hlam_dual, ?_⟩
    have hR_mul : c₂ ≤ ρ * ε := (div_le_iff₀ hε).1 hR_le
    have hnum : σ * ρ * ‖F xStar‖ ≤ σ * ρ * ε := by
      have hmul := mul_le_mul_of_nonneg_left hR_mul hσ_pos.le
      rw [show σ * c₂ = M_f + 1 by dsimp [c₂]; field_simp [hσ_pos.ne']] at hmul
      linarith
    exact le_of_mul_le_mul_left hnum (mul_pos hσ_pos hρ_pos)

/-- **Theorem 1 (Full `O(ε⁻²·⁵)` KKT complexity,
`revision4_corrected.tex:563-619`)**: there exist problem-dependent constants `R, c₂ > 0`
(depending only on `Assumption2`) such that for any penalty and proximal scaling constants
`c_lo, c_hi, C_R > 0`, there exists `C > 0` such that whenever `c_lo * √ρ ≤ βUnder`,
`βBar ≤ c_hi * √ρ`, `max 1 ε⁻¹ ≤ ρ ≤ C_R / ε`, and `0 < ε ≤ 1`, Algorithm 1 yields a scaled
`(1, c₂)` `ε`-first-order KKT solution within `⌈C * ε ^ (-(5/2))⌉₊ + 1` iterations, and a
unit-scaled `ε`-first-order KKT solution when additionally `R / ε ≤ ρ` (which is non-vacuous
whenever `R ≤ C_R`). -/
theorem firstOrder_complexity_kkt
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ : ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F) (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F) :
    ∃ R c₂ : ℝ, 0 < R ∧ 0 < c₂ ∧
      ∀ {c_lo c_hi C_R : ℝ}, 0 < c_lo → 0 < c_hi → 0 < C_R →
        ∃ C : ℝ, 0 < C ∧
          ∀ {ρ βUnder βBar ε : ℝ} {x : ℕ → E} {β : ℕ → ℝ},
            max 1 ε⁻¹ ≤ ρ → ρ ≤ C_R / ε → 0 < ε → ε ≤ 1 →
            c_lo * Real.sqrt ρ ≤ βUnder → βBar ≤ c_hi * Real.sqrt ρ →
            ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ) →
            IsLQPSequence f F ρ βUnder x β →
            (∀ k : ℕ, x k ∈ S) →
            (∀ k ≥ 1, β k ≤ βBar) →
            (∃ kStar ∈ Finset.Icc 1 (⌈C * ε ^ (-(5 / 2 : ℝ))⌉₊ + 1),
              IsScaledEpsFirstOrderSol f F 1 c₂ ε (x kStar)) ∧
            (R / ε ≤ ρ → ∃ kStar ∈ Finset.Icc 1 (⌈C * ε ^ (-(5 / 2 : ℝ))⌉₊ + 1),
              IsEpsFirstOrderSol f F ε (x kStar)) := by
  obtain ⟨R, c₂, hR_pos, hc₂_pos, hkkt⟩ := isScaledEpsFirstOrderSol_of_small_grad h2
  refine ⟨R, c₂, hR_pos, hc₂_pos, fun {c_lo c_hi C_R} hc_lo hc_hi hC_R ↦ ?_⟩
  obtain ⟨C, hC_pos, hstat⟩ :=
    firstOrder_complexity_stationarity_two_half h1 h2 h3 hf hF hc_lo hc_hi hC_R
  refine ⟨C, hC_pos, fun {ρ βUnder βBar ε x β}
      hρ_ge hρ_le hε_pos hε_le hβ_lo hβ_hi hx₀ hlqp hxS hβBar ↦ ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ_ge
  obtain ⟨kStar, hkStar, hgrad⟩ :=
    hstat hρ1 hρ_le hε_pos hε_le hβ_lo hβ_hi hx₀ hlqp hxS hβBar
  have hsol := hkkt hρ1 hε_pos (hxS kStar) hgrad
  exact ⟨⟨kStar, hkStar, hsol.1 hρ_ge⟩, fun hR_le ↦ ⟨kStar, hkStar, hsol.2 hε_le hR_le⟩⟩

end KKTComplexity

section Algorithm3

/-- **Algorithm 3 termination**: for geometric penalty updates
`ρ_seq k = τ ^ (k + 1) * ρ_init` with `τ > 1` and `ρ_seq k * ‖F_val k‖ ≤ M`, feasibility
`‖F_val k‖ ≤ ε` is reached as soon as
`Real.log (M / ρ_init) + Real.log (1 / ε) ≤ (k + 1 : ℝ) * Real.log τ`. -/
theorem trial_rho_termination {G : Type*} [SeminormedAddCommGroup G]
    {τ ρ_init M ε : ℝ} {ρ_seq : ℕ → ℝ} {F_val : ℕ → G} {k : ℕ}
    (hτ : 1 < τ) (hρ_init : 0 < ρ_init) (hM : 0 ≤ M) (hε : 0 < ε)
    (hρ_eq : ρ_seq k = τ ^ (k + 1) * ρ_init) (hbound : ρ_seq k * ‖F_val k‖ ≤ M)
    (hk : Real.log (M / ρ_init) + Real.log (1 / ε) ≤ (k + 1 : ℝ) * Real.log τ) :
    ‖F_val k‖ ≤ ε := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hρ_pos : 0 < ρ_seq k := by rw [hρ_eq]; exact mul_pos (pow_pos hτ_pos (k + 1)) hρ_init
  rcases hM.eq_or_lt with rfl | hM_pos
  · exact (nonpos_of_mul_nonpos_right hbound hρ_pos).trans hε.le
  · have hlog_lhs : Real.log (M / (ρ_init * ε)) = Real.log (M / ρ_init) + Real.log (1 / ε) := by
      rw [show M / (ρ_init * ε) = (M / ρ_init) * (1 / ε) by field_simp [hρ_init.ne', hε.ne'],
        Real.log_mul (div_pos hM_pos hρ_init).ne' (one_div_pos.2 hε).ne']
    have hlog_le : Real.log (M / (ρ_init * ε)) ≤ Real.log (τ ^ (k + 1)) := by
      rw [hlog_lhs, Real.log_pow]; simpa [Nat.cast_add, Nat.cast_one] using hk
    have hexp := Real.exp_le_exp.2 hlog_le
    rw [Real.exp_log (div_pos hM_pos (mul_pos hρ_init hε)),
      Real.exp_log (pow_pos hτ_pos (k + 1))] at hexp
    have hM_le : M ≤ ρ_seq k * ε := by
      rw [hρ_eq]
      have hmul := mul_le_mul_of_nonneg_right hexp (mul_pos hρ_init hε).le
      rw [div_mul_cancel₀ M (mul_pos hρ_init hε).ne'] at hmul; linarith
    exact le_of_mul_le_mul_left (hbound.trans hM_le) hρ_pos

/-- **Algorithm 3 termination for `τ = 1 / ε`**: when `0 < ε < 1` and
`ρ_seq k = (1 / ε) ^ (k + 1) * ρ_init`, feasibility `‖F_val k‖ ≤ ε` holds as soon as
`Real.log (M / ρ_init) / Real.log (1 / ε) ≤ k`. -/
theorem trial_rho_termination_inv_eps {G : Type*} [SeminormedAddCommGroup G]
    {ρ_init M ε : ℝ} {ρ_seq : ℕ → ℝ} {F_val : ℕ → G} {k : ℕ}
    (hρ_init : 0 < ρ_init) (hM : 0 ≤ M) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hρ_eq : ρ_seq k = (1 / ε) ^ (k + 1) * ρ_init) (hbound : ρ_seq k * ‖F_val k‖ ≤ M)
    (hk : Real.log (M / ρ_init) / Real.log (1 / ε) ≤ (k : ℝ)) :
    ‖F_val k‖ ≤ ε := by
  have hτ : 1 < 1 / ε := (one_lt_div hε_pos).2 hε_lt
  have hk' : Real.log (M / ρ_init) + Real.log (1 / ε) ≤ (k + 1 : ℝ) * Real.log (1 / ε) := by
    linarith [(div_le_iff₀ (Real.log_pos hτ)).1 hk]
  exact trial_rho_termination hτ hρ_init hM hε_pos hρ_eq hbound hk'

/-- **Algorithm 3 (`\label{alg2}`, `revision4_corrected.tex:935-962`) KKT guarantee**:
under `Assumption2`, there is a uniform constant `M > 0` such that whenever an outer-loop iterate
`x_out k ∈ S` satisfies `‖∇ P_{ρ_k}(x_out k)‖ ≤ ε`, it is an `ε`-first-order KKT solution once the
geometric trial penalty reaches the termination threshold (both for general `τ > 1` with `ε ≤ 1`
and for `τ = 1 / ε` with `0 < ε < 1`). -/
theorem trial_rho_isEpsFirstOrderSol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [FiniteDimensional ℝ G]
    {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F : ℝ}
    (h2 : Assumption2 f F S M_F L_f L_F) :
    ∃ M : ℝ, 0 < M ∧
      (∀ {τ ρ_init ε : ℝ} {ρ_seq : ℕ → ℝ} {x_out : ℕ → E} {k : ℕ},
        1 < τ → 0 < ρ_init → 0 < ε → ε ≤ 1 →
        ρ_seq k = τ ^ (k + 1) * ρ_init →
        x_out k ∈ S → ‖penaltyGrad f F (ρ_seq k) (x_out k)‖ ≤ ε →
        Real.log (M / ρ_init) + Real.log (1 / ε) ≤ (k + 1 : ℝ) * Real.log τ →
        IsEpsFirstOrderSol f F ε (x_out k)) ∧
      (∀ {ρ_init ε : ℝ} {ρ_seq : ℕ → ℝ} {x_out : ℕ → E} {k : ℕ},
        0 < ρ_init → 0 < ε → ε < 1 →
        ρ_seq k = (1 / ε) ^ (k + 1) * ρ_init →
        x_out k ∈ S → ‖penaltyGrad f F (ρ_seq k) (x_out k)‖ ≤ ε →
        Real.log (M / ρ_init) / Real.log (1 / ε) ≤ (k : ℝ) →
        IsEpsFirstOrderSol f F ε (x_out k)) := by
  rcases h2.2 with ⟨hcomp, _, _, hLF_pos, _, _, hJF, hlicq⟩
  obtain ⟨σ, hσ_pos, hσ⟩ :=
    exists_pos_licq_const hcomp (continuousOn_of_norm_sub_le hLF_pos.le hJF) hlicq
  obtain ⟨M_f, hMf_nn, hMf⟩ := exists_bound_norm_gradient h2
  let M := (M_f + 1) / σ
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hbound : ∀ {ρ ε : ℝ} {x : E},
      0 < ρ → ε ≤ 1 → x ∈ S → ‖penaltyGrad f F ρ x‖ ≤ ε →
      ‖gradient f x + (fderiv ℝ F x).adjoint (ρ • F x)‖ ≤ ε ∧ ρ * ‖F x‖ ≤ M := by
    intro ρ ε x hρ_pos hε_le hxS hgrad_le
    have hlam_dual : ‖gradient f x + (fderiv ℝ F x).adjoint (ρ • F x)‖ ≤ ε := by
      simpa [penaltyGrad_apply, map_smul] using hgrad_le
    have h1' := hσ x hxS (ρ • F x)
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at h1'
    have htri : ‖(fderiv ℝ F x).adjoint (ρ • F x)‖ ≤
        ‖gradient f x + (fderiv ℝ F x).adjoint (ρ • F x)‖ + ‖gradient f x‖ := by
      simpa using norm_sub_le (gradient f x + (fderiv ℝ F x).adjoint (ρ • F x)) (gradient f x)
    have hσ_mul : σ * (ρ * ‖F x‖) ≤ M_f + 1 := by linarith [hMf x hxS]
    exact ⟨hlam_dual, (le_div_iff₀' hσ_pos).2 hσ_mul⟩
  refine ⟨M, hM_pos, ?_, ?_⟩
  · intro τ ρ_init ε ρ_seq x_out k hτ hρ_init hε_pos hε_le hρ_eq hxS hgrad_le hk
    have hρ_pos : 0 < ρ_seq k := by
      rw [hρ_eq]; exact mul_pos (pow_pos (zero_lt_one.trans hτ) (k + 1)) hρ_init
    obtain ⟨hlam_dual, hρF_le⟩ := hbound hρ_pos hε_le hxS hgrad_le
    rw [isEpsFirstOrderSol_iff]
    exact ⟨ρ_seq k • F (x_out k), hlam_dual,
      trial_rho_termination (F_val := fun n ↦ F (x_out n))
        hτ hρ_init hM_pos.le hε_pos hρ_eq hρF_le hk⟩
  · intro ρ_init ε ρ_seq x_out k hρ_init hε_pos hε_lt hρ_eq hxS hgrad_le hk
    have hρ_pos : 0 < ρ_seq k := by
      rw [hρ_eq]; exact mul_pos (pow_pos (one_div_pos.2 hε_pos) (k + 1)) hρ_init
    obtain ⟨hlam_dual, hρF_le⟩ := hbound hρ_pos hε_lt.le hxS hgrad_le
    rw [isEpsFirstOrderSol_iff]
    exact ⟨ρ_seq k • F (x_out k), hlam_dual,
      trial_rho_termination_inv_eps (F_val := fun n ↦ F (x_out n))
        hρ_init hM_pos.le hε_pos hε_lt hρ_eq hρF_le hk⟩

end Algorithm3

end

end Papers.arxiv_2402_15639
