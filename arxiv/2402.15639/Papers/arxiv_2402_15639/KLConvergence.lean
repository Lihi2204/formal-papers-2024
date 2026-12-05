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

public import Papers.arxiv_2402_15639.Complexity
public import Papers.arxiv_2402_15639.Defs
public import Papers.arxiv_2402_15639.Descent

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Linearized Quadratic Penalty Method: KL Cluster Set and Whole-Sequence Convergence

Formalization of the first part of Section 4.2 (`\label{sec4}`: eqs. `\eqref{key_formul}`,
`\eqref{rate}`, Lemma 4, Lemma 5, and
Theorem 2) of El Bourkhissi and Necoara (`revision4_corrected.tex`,
`arXiv:2402.15639v2`), under standard Lean axioms. See `KLRates.lean` for the power-KL
convergence rates (Theorem 3).

## Main declarations

* `Papers.arxiv_2402_15639.critSet`, `Papers.arxiv_2402_15639.limitPoints`,
  `Papers.arxiv_2402_15639.lyapunovLimit`, `Papers.arxiv_2402_15639.lyapunovErr`:
  critical-point set `\mathrm{crit}\,\mathcal{P}_\rho`, cluster-point set `\Omega`, Lyapunov limit
  `P^*`, and Lyapunov error `\mathcal{E}_k = P_k - P^*`.
* `Papers.arxiv_2402_15639.norm_penaltyGrad_sq_le`,
  `Papers.arxiv_2402_15639.penalty_descent_grad_sq`,
  `Papers.arxiv_2402_15639.penalty_descent_grad_sq_sharp`: eqs. `\eqref{key_formul}` and
  `\eqref{rate}`, plus the sharp gradient-descent energy ratio without the factor of `2`.
* `Papers.arxiv_2402_15639.limitPoints_compact_subset_crit`: Lemma 4
  showing `\Omega` is nonempty and compact inside `\mathrm{crit}\,\mathcal{P}_\rho`,
  `\mathrm{dist}(x_k, \Omega) \to 0`, and `\mathcal{P}_\rho` is constantly `P^*` on `\Omega`.
* `Papers.arxiv_2402_15639.finite_length_of_kl_on_limitPoints`: Lemma 5
  giving `\sum \|\Delta x_k\| < \infty` and convergence of `{x_k}` to a critical point.
* `Papers.arxiv_2402_15639.whole_seq_convergence_rate`: Theorem 2
  bounding `\|x_k - x_\rho^*\| \le C \max\{\varphi(\mathcal{E}_k), \sqrt{\mathcal{E}_{k-1}}\}`.

## Source correspondence

Formalizes Section 4.2 up to Theorem 2 and the Appendix proofs of Lemmas
4 (`\label{added_lemma}`, `1721-1735`) and 5 (`\label{finite_length}`, `1740-1830`) in
`revision4_corrected.tex` (`arXiv:2402.15639v2`).
-/

public section

namespace Papers.arxiv_2402_15639

open Filter Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

/-! ### Critical points, cluster set, and Lyapunov error -/

section KLDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Critical point set `\mathrm{crit}\,\mathcal{P}_\rho` where `\nabla \mathcal{P}_\rho(x) = 0`. -/
@[expose] def critSet (f : E → ℝ) (F : E → G) (ρ : ℝ) : Set E :=
  {x : E | penaltyGrad f F ρ x = 0}

theorem critSet_def (f : E → ℝ) (F : E → G) (ρ : ℝ) :
    critSet f F ρ = {x : E | penaltyGrad f F ρ x = 0} := rfl

@[simp]
theorem mem_critSet_iff {f : E → ℝ} {F : E → G} {ρ : ℝ} {x : E} :
    x ∈ critSet f F ρ ↔ penaltyGrad f F ρ x = 0 := Iff.rfl

/-- Cluster-point set `\Omega` of all subsequential limit points of a sequence `x : ℕ → E`. -/
@[expose] def limitPoints {X : Type*} [TopologicalSpace X] (x : ℕ → X) : Set X :=
  {xStar : X | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar)}

theorem limitPoints_def {X : Type*} [TopologicalSpace X] (x : ℕ → X) :
    limitPoints x = {xStar : X | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar)} := rfl

@[simp]
theorem mem_limitPoints_iff {X : Type*} [TopologicalSpace X] {x : ℕ → X} {xStar : X} :
    xStar ∈ limitPoints x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := Iff.rfl

/-- Limiting Lyapunov value `P^* = \inf_k \mathcal{P}_\rho(x_k)`. -/
@[expose] def lyapunovLimit {X Y : Type*} [Norm Y] (f : X → ℝ) (F : X → Y) (ρ : ℝ)
    (x : ℕ → X) : ℝ :=
  ⨅ k : ℕ, penaltyFn f F ρ (x k)

theorem lyapunovLimit_def {X Y : Type*} [Norm Y] (f : X → ℝ) (F : X → Y) (ρ : ℝ)
    (x : ℕ → X) :
    lyapunovLimit f F ρ x = ⨅ k : ℕ, penaltyFn f F ρ (x k) := rfl

/-- Lyapunov error sequence `\mathcal{E}_k = P_k - P^*`. -/
@[expose] def lyapunovErr {X Y : Type*} [Norm Y] (f : X → ℝ) (F : X → Y) (ρ : ℝ)
    (x : ℕ → X) (k : ℕ) : ℝ :=
  penaltyFn f F ρ (x k) - lyapunovLimit f F ρ x

theorem lyapunovErr_def {X Y : Type*} [Norm Y] (f : X → ℝ) (F : X → Y) (ρ : ℝ)
    (x : ℕ → X) (k : ℕ) :
    lyapunovErr f F ρ x k = penaltyFn f F ρ (x k) - lyapunovLimit f F ρ x := rfl

@[simp]
theorem lyapunovErr_apply {X Y : Type*} [Norm Y] (f : X → ℝ) (F : X → Y) (ρ : ℝ)
    (x : ℕ → X) (k : ℕ) :
    lyapunovErr f F ρ x k = penaltyFn f F ρ (x k) - lyapunovLimit f F ρ x := rfl

end KLDefs

/-! ### Lyapunov monotonicity, convergence, and gradient-descent energy inequalities -/

section EnergyInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The Lyapunov sequence `k ↦ P_ρ(x_k)` is monotonically nonincreasing. -/
theorem lyapunov_antitone
    {f : E → ℝ} {F : E → G} {ρ βUnder : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (hlqp : IsLQPSequence f F ρ βUnder x β) :
    Antitone (fun k : ℕ ↦ penaltyFn f F ρ (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, hβU, hβ_ge, _, hdec⟩
  have hβ_pos : 0 ≤ β (k + 1) := (hβU.trans_le (hβ_ge (k + 1) (Nat.le_add_left 1 k))).le
  have hnn : 0 ≤ (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
  linarith [hdec k]

/-- The Lyapunov sequence converges to `lyapunovLimit f F ρ x`. -/
theorem tendsto_lyapunov_limit
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) :
    Tendsto (fun k : ℕ ↦ penaltyFn f F ρ (x k)) atTop (𝓝 (lyapunovLimit f F ρ x)) :=
  tendsto_atTop_ciInf (lyapunov_antitone hlqp) ⟨penaltyInf f F ρ,
    fun _ ⟨k, hk⟩ ↦ hk ▸ (lyapunov_bounded hf h1 h3 hρ hx₀ hlqp k).1⟩

/-- Nonnegativity of `lyapunovErr`. -/
theorem lyapunovErr_nonneg
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) (k : ℕ) :
    0 ≤ lyapunovErr f F ρ x k := by
  rw [lyapunovErr_apply, sub_nonneg, lyapunovLimit_def]
  exact ciInf_le ⟨penaltyInf f F ρ,
    fun _ ⟨j, hj⟩ ↦ hj ▸ (lyapunov_bounded hf h1 h3 hρ hx₀ hlqp j).1⟩ k

/-- Monotonicity of `lyapunovErr`. -/
theorem lyapunovErr_antitone
    {f : E → ℝ} {F : E → G} {ρ βUnder : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (hlqp : IsLQPSequence f F ρ βUnder x β) :
    Antitone (lyapunovErr f F ρ x) := fun _ _ hle ↦ by
  simp only [lyapunovErr_apply]
  linarith [lyapunov_antitone hlqp hle]

/-- Convergence `\mathcal{E}_k \to 0`. -/
theorem tendsto_lyapunovErr_zero
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) :
    Tendsto (lyapunovErr f F ρ x) atTop (𝓝 0) := by
  have hsub := (tendsto_lyapunov_limit hf h1 h3 hρ hx₀ hlqp).sub_const (lyapunovLimit f F ρ x)
  rwa [sub_self] at hsub

/-- Step-length bound `\eqref{lmit2}` (`revision4_corrected.tex:713-715`):
`\|\Delta x_{k+1}\| \le \sqrt{2/\underline{\beta}} \sqrt{\mathcal{E}_k}`. -/
theorem norm_step_le_sqrt_lyapunovErr
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) (k : ℕ) :
    ‖x (k + 1) - x k‖ ≤ Real.sqrt (2 / βUnder) * Real.sqrt (lyapunovErr f F ρ x k) := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, hβU, hβ_ge, _, hdec⟩
  have hEk1 : 0 ≤ lyapunovErr f F ρ x (k + 1) := lyapunovErr_nonneg hf h1 h3 hρ hx₀ hlqp (k + 1)
  have hdiff : (βUnder / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ lyapunovErr f F ρ x k := by
    have hle := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hβ_ge (k + 1) (Nat.le_add_left 1 k)) two_pos.le)
      (sq_nonneg ‖x (k + 1) - x k‖)
    simp only [lyapunovErr_apply] at hEk1 ⊢; linarith [hdec k]
  have hsq : ‖x (k + 1) - x k‖ ^ 2 ≤ (2 / βUnder) * lyapunovErr f F ρ x k := by
    have hle := (le_div_iff₀' (half_pos hβU)).2 hdiff
    rwa [div_eq_mul_inv, show (βUnder / 2)⁻¹ = 2 / βUnder by field_simp [hβU.ne'], mul_comm] at hle
  calc ‖x (k + 1) - x k‖ = Real.sqrt (‖x (k + 1) - x k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 / βUnder) * lyapunovErr f F ρ x k) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 / βUnder) * Real.sqrt (lyapunovErr f F ρ x k) :=
        Real.sqrt_mul (by positivity) _

/-- **Equation `\eqref{key_formul}` (`revision4_corrected.tex:656-658`)**:
`\|\nabla \mathcal{P}_\rho(x_{k+1})\|^2 \le \Gamma_{\max}^2 \|\Delta x_{k+1}\|^2`. -/
theorem norm_penaltyGrad_sq_le
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S) (k : ℕ) :
    ‖penaltyGrad f F ρ (x (k + 1))‖ ^ 2 ≤
      gammaMax M_F ρ βBar ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
  have h1' := (norm_penaltyGrad_succ_le_gammaBoundV2 h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS k).trans
    (mul_le_mul_of_nonneg_right (gammaBoundV2_le_gammaMax hβBar_ge le_rfl) (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1' 2

/-- **Equation `\eqref{rate}` (`revision4_corrected.tex:660-662`)**:
`P_{k+1} - P_k \le -(\underline{\beta} / (2 \Gamma_{\max}^2))`
`\|\nabla \mathcal{P}_\rho(x_{k+1})\|^2`. -/
theorem penalty_descent_grad_sq
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S) (k : ℕ) :
    penaltyFn f F ρ (x (k + 1)) - penaltyFn f F ρ (x k) ≤
      -(βUnder / (2 * gammaMax M_F ρ βBar ^ 2)) * ‖penaltyGrad f F ρ (x (k + 1))‖ ^ 2 := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, hβU, hβ_ge, _, hdec⟩
  have hβBar_pos : 0 < βBar := hβU.trans_le ((hβ_ge 1 le_rfl).trans (hβBar 1 le_rfl))
  have hΓ_pos : 0 < gammaMax M_F ρ βBar := gammaMax_pos hρ.le hβBar_pos
  have hsq := norm_penaltyGrad_sq_le h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hβBar_ge hxS k
  have hstep_le : (βUnder / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1)) := by
    have hle := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hβ_ge (k + 1) (Nat.le_add_left 1 k)) two_pos.le)
      (sq_nonneg ‖x (k + 1) - x k‖)
    linarith [hdec k]
  have hmul : (βUnder / (2 * gammaMax M_F ρ βBar ^ 2)) * ‖penaltyGrad f F ρ (x (k + 1))‖ ^ 2 ≤
      (βUnder / 2) * ‖x (k + 1) - x k‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hΓ_pos.ne'])
  linarith

/-- Sharp gradient-descent energy ratio at `x_k` (without the factor of `2`):
`(\underline{\beta} / \Gamma_{\max}^2) \|\nabla \mathcal{P}_\rho(x_k)\|^2 \le P_k - P_{k+1}`. -/
theorem penalty_descent_grad_sq_sharp
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar)
    (hβBar_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀) ≤ βBar)
    (hxS : ∀ k : ℕ, x k ∈ S) (k : ℕ) :
    (βUnder / gammaMax M_F ρ βBar ^ 2) * ‖penaltyGrad f F ρ (x k)‖ ^ 2 ≤
      penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1)) := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, hβU, hβ_ge, hstep, hdec⟩
  rcases h2.2 with ⟨_, hMF_pos, hLf_pos, hLF_pos, hgrad, hMF, _, _⟩
  let B₀ := adaptiveBetaBound L_f L_F ρ (fInf f) (alphaBar + c₀)
  let a := ρ * M_F ^ 2
  let b := β (k + 1)
  let L_k := B₀ + a
  let d := x (k + 1) - x k
  let Γ := B₀ + b + 2 * a
  have hb_ge : βUnder ≤ b := hβ_ge (k + 1) (Nat.le_add_left 1 k)
  have hb_le : b ≤ βBar := hβBar (k + 1) (Nat.le_add_left 1 k)
  have hb_pos : 0 < b := hβU.trans_le hb_ge
  have hB₀_pos : 0 < B₀ := adaptiveBetaBound_pos hLf_pos hLF_pos.le
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hΓmax_pos : 0 < gammaMax M_F ρ βBar := gammaMax_pos hρ.le (hb_pos.trans_le hb_le)
  have hΓ_le : Γ ≤ gammaMax M_F ρ βBar := by
    change B₀ + b + 2 * (ρ * M_F ^ 2) ≤ 2 * (βBar + ρ * M_F ^ 2); linarith
  have hgrad_sq : ‖penaltyGrad f F ρ (x k)‖ ^ 2 ≤ (a + b) ^ 2 * ‖d‖ ^ 2 := by
    have hop := lqpOp_lqpStep_sub (f := f) (F := F) hρ.le hb_pos (x k)
    rw [← hstep k] at hop
    have hpg : penaltyGrad f F ρ (x k) = -(lqpOp F ρ b (x k) d) := by rw [hop, neg_neg]
    have hadj : ‖(fderiv ℝ F (x k)).adjoint (fderiv ℝ F (x k) d)‖ ≤ M_F ^ 2 * ‖d‖ :=
      calc ‖(fderiv ℝ F (x k)).adjoint (fderiv ℝ F (x k) d)‖
          ≤ ‖fderiv ℝ F (x k)‖ * ‖fderiv ℝ F (x k) d‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans_eq
              (by rw [ContinuousLinearMap.adjoint.norm_map])
        _ ≤ M_F * (M_F * ‖d‖) := mul_le_mul (hMF (x k) (hxS k))
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hMF (x k) (hxS k)) (norm_nonneg _)))
            (norm_nonneg _) hMF_pos.le
        _ = M_F ^ 2 * ‖d‖ := by ring
    have hgrad_le : ‖penaltyGrad f F ρ (x k)‖ ≤ (a + b) * ‖d‖ := by
      rw [hpg, norm_neg, lqpOp_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_smul, Real.norm_of_nonneg hb_pos.le]
      dsimp [a]; nlinarith [hρ.le]
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
  have hkey : b * (a + b) ^ 2 * ‖d‖ ^ 2 ≤
      Γ ^ 2 * (penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1))) := by
    by_cases hbl : b ≤ L_k
    · have hdec_k : (b / 2) * ‖d‖ ^ 2 ≤ penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1)) := by
        linarith [hdec k]
      have hcoef : b * (a + b) ^ 2 ≤ Γ ^ 2 * (b / 2) := by
        have hgap : Γ ^ 2 - 2 * (a + b) ^ 2 =
            ((B₀ + a) ^ 2 - b ^ 2) + 2 * B₀ * a + 2 * B₀ * b + a ^ 2 := by dsimp [Γ]; ring
        have h1' : 0 ≤ (B₀ + a) ^ 2 - b ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hb_pos.le hbl 2)
        have h2' : 0 ≤ 2 * B₀ * a + 2 * B₀ * b + a ^ 2 := by positivity
        nlinarith [hb_pos.le]
      calc b * (a + b) ^ 2 * ‖d‖ ^ 2
          ≤ (Γ ^ 2 * (b / 2)) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = Γ ^ 2 * ((b / 2) * ‖d‖ ^ 2) := by ring
        _ ≤ Γ ^ 2 * (penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1))) :=
            mul_le_mul_of_nonneg_left hdec_k (sq_nonneg _)
    · push Not at hbl
      have hf_lip : TauCeti.IsLipschitzGradOn L_f f (gradient f) S := by
        rw [PaperLib.Optimization.isLipschitzGradOn_def]
        exact ⟨hLf_pos.le, fun z _ ↦ (hf z).hasGradientAt.hasFDerivAt, hgrad⟩
      have hf_quad : f (x (k + 1)) - f (x k) - ⟪gradient f (x k), d⟫ ≤ (L_f / 2) * ‖d‖ ^ 2 := by
        linarith [hf_lip.apply_le_add_inner_add_div_norm_sq h2.1 (hxS k) (hxS (k + 1))]
      have hF_quad : (ρ / 2) * ‖F (x (k + 1))‖ ^ 2 - (ρ / 2) * ‖F (x k)‖ ^ 2 -
          ρ * ⟪F (x k), fderiv ℝ F (x k) d⟫ ≤
          (a / 2 + (L_F * Real.sqrt (2 * ρ) * Real.sqrt ((alphaBar + c₀) - fInf f)) / 2) *
            ‖d‖ ^ 2 := by
        let r := F (x (k + 1)) - F (x k) - fderiv ℝ F (x k) d
        have hid : (ρ / 2) * ‖F (x (k + 1))‖ ^ 2 - (ρ / 2) * ‖F (x k)‖ ^ 2 -
            ρ * ⟪F (x k), fderiv ℝ F (x k) d⟫ =
            (ρ / 2) * ‖F (x (k + 1)) - F (x k)‖ ^ 2 + ρ * ⟪F (x k), r⟫ := by
          have hnsq := norm_add_sq_real (F (x k)) (F (x (k + 1)) - F (x k))
          rw [add_sub_cancel] at hnsq
          have hin : ⟪F (x k), F (x (k + 1)) - F (x k)⟫ -
              ⟪F (x k), fderiv ℝ F (x k) d⟫ = ⟪F (x k), r⟫ := by rw [← inner_sub_right]
          rw [hnsq, ← hin]; ring
        have ht1 : (ρ / 2) * ‖F (x (k + 1)) - F (x k)‖ ^ 2 ≤ (a / 2) * ‖d‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _)
            (norm_F_sub_le_of_assumption2 h2 hF (hxS (k + 1)) (hxS k)) 2
          rw [mul_pow] at hsq; dsimp [a]; nlinarith [hρ.le]
        have hρF : ρ * ‖F (x k)‖ ≤ Real.sqrt (2 * ρ) * Real.sqrt ((alphaBar + c₀) - fInf f) :=
          (rho_mul_norm_F_le hf.continuous h1 hρ.le (x k)).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt
              (by linarith [(lyapunov_bounded hf.continuous h1 h3 hρ hx₀ hlqp k).2]))
            (Real.sqrt_nonneg _))
        have ht2 : ρ * ⟪F (x k), r⟫ ≤
            ((L_F * Real.sqrt (2 * ρ) * Real.sqrt ((alphaBar + c₀) - fInf f)) / 2) * ‖d‖ ^ 2 := by
          have h1' : ρ * ⟪F (x k), r⟫ ≤ (ρ * ‖F (x k)‖) * ‖r‖ := by
            nlinarith [real_inner_le_norm (F (x k)) r, hρ.le]
          have h2' := mul_le_mul hρF
            (norm_taylor_residual_F_le_half h2 hF (hxS k) (hxS (k + 1)))
            (norm_nonneg _) (by positivity)
          nlinarith
        linarith
      have hinner := inner_penaltyGrad_lqpStep_sub (f := f) (F := F) hρ.le hb_pos (x k)
      rw [← hstep k] at hinner
      have hpg_inner : ⟪gradient f (x k), d⟫ + ρ * ⟪F (x k), fderiv ℝ F (x k) d⟫ =
          ⟪penaltyGrad f F ρ (x k), d⟫ := by
        simp only [penaltyGrad_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          ContinuousLinearMap.adjoint_inner_left]
      have hJnn : 0 ≤ ρ * ‖fderiv ℝ F (x k) d‖ ^ 2 := by positivity
      have hB₀_eq : B₀ = L_f + L_F * Real.sqrt (2 * ρ) * Real.sqrt ((alphaBar + c₀) - fInf f) :=
        adaptiveBetaBound_apply ..
      have hcoef_sum : (L_f / 2) * ‖d‖ ^ 2 +
          (a / 2 + (L_F * Real.sqrt (2 * ρ) * Real.sqrt ((alphaBar + c₀) - fInf f)) / 2) *
            ‖d‖ ^ 2 - b * ‖d‖ ^ 2 = -((b - L_k / 2) * ‖d‖ ^ 2) := by
        dsimp [L_k]; rw [hB₀_eq]; ring
      have hdec_smooth : (b - L_k / 2) * ‖d‖ ^ 2 ≤
          penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1)) := by
        simp only [penaltyFn_apply]; linarith
      have hcoef : b * (a + b) ^ 2 ≤ Γ ^ 2 * (b - L_k / 2) := by
        let t := b - (B₀ + a)
        have ht : 0 < t := sub_pos.2 hbl
        have hdiff_id : Γ ^ 2 * (b - L_k / 2) - b * (a + b) ^ 2 = ((B₀ + a) / 2) *
            (2 * B₀ ^ 2 + 4 * B₀ * a + a ^ 2 + 6 * B₀ * t + 8 * a * t + 3 * t ^ 2) := by
          dsimp [Γ, L_k, t]; ring
        have hpos_rhs : 0 ≤ ((B₀ + a) / 2) *
            (2 * B₀ ^ 2 + 4 * B₀ * a + a ^ 2 + 6 * B₀ * t + 8 * a * t + 3 * t ^ 2) := by
          positivity
        linarith
      calc b * (a + b) ^ 2 * ‖d‖ ^ 2
          ≤ (Γ ^ 2 * (b - L_k / 2)) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = Γ ^ 2 * ((b - L_k / 2) * ‖d‖ ^ 2) := by ring
        _ ≤ Γ ^ 2 * (penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1))) :=
            mul_le_mul_of_nonneg_left hdec_smooth (sq_nonneg _)
  have hdiff_nn : 0 ≤ penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1)) := by
    have hnn : 0 ≤ (b / 2) * ‖d‖ ^ 2 := by positivity
    linarith [hdec k]
  have hΓ_sq_le : Γ ^ 2 ≤ gammaMax M_F ρ βBar ^ 2 :=
    pow_le_pow_left₀ (by dsimp [Γ]; positivity) hΓ_le 2
  have hnum : βUnder * ‖penaltyGrad f F ρ (x k)‖ ^ 2 ≤
      gammaMax M_F ρ βBar ^ 2 * (penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1))) :=
    calc βUnder * ‖penaltyGrad f F ρ (x k)‖ ^ 2
        ≤ b * ((a + b) ^ 2 * ‖d‖ ^ 2) := mul_le_mul hb_ge hgrad_sq (sq_nonneg _) hb_pos.le
      _ = b * (a + b) ^ 2 * ‖d‖ ^ 2 := by ring
      _ ≤ Γ ^ 2 * (penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1))) := hkey
      _ ≤ gammaMax M_F ρ βBar ^ 2 * (penaltyFn f F ρ (x k) - penaltyFn f F ρ (x (k + 1))) :=
          mul_le_mul_of_nonneg_right hΓ_sq_le hdiff_nn
  exact ((div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq
    (mul_div_cancel_left₀ _ (sq_pos_of_pos hΓmax_pos).ne')).trans_eq' (by ring)

end EnergyInequalities

/-! ### Cluster-point set `\Omega` (Lemma 4) -/

section ClusterSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem isClosed_limitPoints (x : ℕ → E) : IsClosed (limitPoints x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y yStar hy_mem hy_lim
  have hex : ∀ (n m : ℕ), ∃ k > m, ‖x k - y n‖ < 1 / ((n : ℝ) + 1) := fun n m ↦ by
    rcases hy_mem n with ⟨φ, hφ_mono, hφ_lim⟩
    have hdist : Tendsto (fun j ↦ ‖x (φ j) - y n‖) atTop (𝓝 0) := by
      simpa using (hφ_lim.sub_const (y n)).norm
    obtain ⟨J, hJ⟩ := eventually_atTop.1
      (hdist.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)))
    exact ⟨φ (max J (m + 1)), lt_of_lt_of_le (Nat.lt_succ_self m)
      ((le_max_right J (m + 1)).trans (hφ_mono.id_le _)), hJ _ (le_max_left J (m + 1))⟩
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
    fun n prev ↦ Classical.choose (hex (n + 1) prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hex (n + 1) (ψ n))).1
  have hψ_dist : ∀ n : ℕ, ‖x (ψ n) - y n‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n))).2
  refine ⟨ψ, hψ_mono, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hy_lim) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun n hn ↦ (dist_triangle (x (ψ n)) (y n) yStar).trans_lt ?_⟩
  have h1 : dist (y n) yStar < ε / 2 := hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hN2_le : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
  have hεN : 2 < ε * (N₂ : ℝ) := by linarith [(div_lt_iff₀ hε).1 hN₂]
  have h2 : dist (x (ψ n)) (y n) < ε / 2 := by
    rw [dist_eq_norm]
    exact (hψ_dist n).trans ((div_lt_div_iff₀ (by positivity) two_pos).2 (by nlinarith))
  linarith

/-- **Lemma 4 (`\label{added_lemma}`, `revision4_corrected.tex:668-675`, proof `1721-1735`)**:
the cluster-point set `\Omega = limitPoints x` is nonempty, compact, and contained in
`\mathrm{crit}\,\mathcal{P}_\rho`, `dist(x_k, \Omega) \to 0`, and `\mathcal{P}_\rho` is
constantly `P^*` on `\Omega`. -/
theorem limitPoints_compact_subset_crit
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar) (hxS : ∀ k : ℕ, x k ∈ S) :
    (limitPoints x).Nonempty ∧
      IsCompact (limitPoints x) ∧
      limitPoints x ⊆ critSet f F ρ ∧
      Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (limitPoints x)) atTop (𝓝 0) ∧
      ∀ xStar ∈ limitPoints x, penaltyFn f F ρ xStar = lyapunovLimit f F ρ x := by
  have hS_comp : IsCompact S := h2.2.1
  have hne : (limitPoints x).Nonempty :=
    let ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ := hS_comp.tendsto_subseq hxS
    ⟨xStar, φ, hφ_mono, hφ_lim⟩
  have hsubS : limitPoints x ⊆ S := fun _ ⟨φ, _, hφ_lim⟩ ↦
    hS_comp.isClosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hxS (φ n))
  have hcomp : IsCompact (limitPoints x) :=
    hS_comp.of_isClosed_subset (isClosed_limitPoints x) hsubS
  have hcrit : limitPoints x ⊆ critSet f F ρ := by
    rintro xStar ⟨φ, hφ_mono, hφ_lim⟩
    rw [mem_critSet_iff]
    have hxStar_mem : xStar ∈ S :=
      hS_comp.isClosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hxS (φ n))
    have hpg_cont := (isLipschitzGradOn_penaltyFn h2 hf hF hρ.le).continuousOn_grad
    have hpg_lim : Tendsto (fun n ↦ ‖penaltyGrad f F ρ (x (φ (n + 1)))‖) atTop
        (𝓝 ‖penaltyGrad f F ρ xStar‖) :=
      ((hpg_cont xStar hxStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hφ_lim.comp (tendsto_add_atTop_nat 1))
          (Eventually.of_forall fun n ↦ hxS (φ (n + 1))))).norm
    let ψ : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
    have hψ_succ : ∀ n : ℕ, ψ n + 1 = φ (n + 1) := fun n ↦
      Nat.sub_add_cancel ((Nat.le_add_left 1 n).trans (hφ_mono.id_le (n + 1)))
    have hψ_top : Tendsto ψ atTop atTop := tendsto_atTop_atTop.2 fun b ↦
      ⟨b, fun n hn ↦ by
        have hge : n + 1 ≤ φ (n + 1) := hφ_mono.id_le (n + 1); dsimp only [ψ]; omega⟩
    have hstep_zero := (tendsto_step_sub_zero hf.continuous h1 h3 hρ hx₀ hlqp).comp hψ_top
    let Γ := gammaBoundV2 L_f L_F M_F ρ (fInf f) (alphaBar + c₀) βBar
    have hpg_zero : Tendsto (fun n ↦ ‖penaltyGrad f F ρ (x (φ (n + 1)))‖) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ Γ * ‖x (ψ n + 1) - x (ψ n)‖) (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          rw [← hψ_succ n]
          exact norm_penaltyGrad_succ_le_gammaBoundV2 h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS _)
        (by simpa using hstep_zero.const_mul Γ)
    exact norm_eq_zero.1 (tendsto_nhds_unique hpg_lim hpg_zero)
  have hdist : Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (limitPoints x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot; push Not at hnot
    have hex : ∀ m : ℕ, ∃ k ≥ m, ε ≤ Metric.infDist (x k) (limitPoints x) := fun m ↦ by
      obtain ⟨k, hk_ge, hk_gt⟩ := hnot m
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk_gt
      exact ⟨k, hk_ge, hk_gt⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
      fun _ prev ↦ Classical.choose (hex (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (φ n + 1))).1
    have hφ_ge : ∀ n : ℕ, ε ≤ Metric.infDist (x (φ n)) (limitPoints x) := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hex 0)).2
      | succ n => exact (Classical.choose_spec (hex (φ n + 1))).2
    obtain ⟨yStar, _, ψ, hψ_mono, hψ_lim⟩ := hS_comp.tendsto_subseq fun n ↦ hxS (φ n)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      ((tendsto_iff_dist_tendsto_zero.1 hψ_lim).eventually (gt_mem_nhds hε))
    have hy_mem : yStar ∈ limitPoints x := ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, hψ_lim⟩
    linarith [hφ_ge (ψ n₀), Metric.infDist_le_dist_of_mem (x := x (φ (ψ n₀))) hy_mem,
      show dist (x (φ (ψ n₀))) yStar < ε from hn₀ n₀ le_rfl]
  have hconst : ∀ xStar ∈ limitPoints x, penaltyFn f F ρ xStar = lyapunovLimit f F ρ x :=
    fun xStar ⟨φ, hφ_mono, hφ_lim⟩ ↦ tendsto_nhds_unique
      (((continuous_penaltyFn hf.continuous hF.continuous).tendsto xStar).comp hφ_lim)
      ((tendsto_lyapunov_limit hf.continuous h1 h3 hρ hx₀ hlqp).comp hφ_mono.tendsto_atTop)
  exact ⟨hne, hcomp, hcrit, hdist, hconst⟩

end ClusterSet

/-! ### Finite length and whole-sequence convergence -/

section FiniteLengthAndWholeSeq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

private theorem kl_step_telescoping
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar τ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {φ : ℝ → ℝ} {k₁ : ℕ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar) (hxS : ∀ k : ℕ, x k ∈ S)
    (hφ : TauCeti.IsDesingularizingOn τ φ) (hk₁ : 1 ≤ k₁)
    (hE_lt : ∀ k ≥ k₁, lyapunovErr f F ρ x k < τ)
    (hkl : ∀ k ≥ k₁, 0 < lyapunovErr f F ρ x k →
      1 ≤ deriv φ (lyapunovErr f F ρ x k) * ‖penaltyGrad f F ρ (x k)‖)
    {k₀ : ℕ} (hk₀ : k₁ ≤ k₀) (N : ℕ) :
    ∑ j ∈ Finset.range N, ‖x (k₀ + j + 1) - x (k₀ + j)‖ ≤
      (4 * gammaBoundV2 L_f L_F M_F ρ (fInf f) (alphaBar + c₀) βBar / βUnder) *
        φ (lyapunovErr f F ρ x k₀) + ‖x k₀ - x (k₀ - 1)‖ := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, hβU, hβ_ge, _, hdec⟩
  have hβBar_pos : 0 < βBar := hβU.trans_le ((hβ_ge 1 le_rfl).trans (hβBar 1 le_rfl))
  let Γ := gammaBoundV2 L_f L_F M_F ρ (fInf f) (alphaBar + c₀) βBar
  have hΓ_pos : 0 < Γ :=
    gammaBoundV2_pos h2.2.2.2.1 h2.2.2.2.2.1.le hρ.le hβBar_pos.le
  have hstep : ∀ k ≥ k₁, ‖x (k + 1) - x k‖ ≤
      (4 * Γ / βUnder) * (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1))) +
        (‖x k - x (k - 1)‖ - ‖x (k + 1) - x k‖) := fun k hk ↦ by
    have hEk_nn := lyapunovErr_nonneg hf.continuous h1 h3 hρ hx₀ hlqp k
    have hEk1_nn := lyapunovErr_nonneg hf.continuous h1 h3 hρ hx₀ hlqp (k + 1)
    have hE_anti := lyapunovErr_antitone hlqp (Nat.le_succ k)
    have hdec_E : (βUnder / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
        lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1) := by
      have hle := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (hβ_ge (k + 1) (Nat.le_add_left 1 k)) two_pos.le) (sq_nonneg ‖x (k + 1) - x k‖)
      simp only [lyapunovErr_apply]; linarith [hdec k]
    rcases hEk_nn.eq_or_lt with hEk0 | hEk_pos
    · have hEk1_0 : lyapunovErr f F ρ x (k + 1) = 0 := le_antisymm (by linarith) hEk1_nn
      have hsq0 : ‖x (k + 1) - x k‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) (half_pos hβU)
      have hstep0 : ‖x (k + 1) - x k‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
      rw [← hEk0, hEk1_0, hstep0]; simp [norm_nonneg]
    · have hconc := hφ.mul_sub_le_sub hEk1_nn hE_anti (hE_lt k hk) hEk_pos
      have hd_sq : ‖x (k + 1) - x k‖ ^ 2 ≤
          (2 / βUnder) * (lyapunovErr f F ρ x k - lyapunovErr f F ρ x (k + 1)) := by
        have hle := (le_div_iff₀' (half_pos hβU)).2 hdec_E
        rwa [div_eq_mul_inv, show (βUnder / 2)⁻¹ = 2 / βUnder by field_simp [hβU.ne'],
          mul_comm] at hle
      have hderiv_pos : 0 < deriv φ (lyapunovErr f F ρ x k) := hφ.deriv_pos ⟨hEk_pos, hE_lt k hk⟩
      have h2bc : ‖x (k + 1) - x k‖ ^ 2 ≤ 2 * (((2 * Γ / βUnder) *
          (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1)))) *
          ((1 / (2 * Γ)) * ‖penaltyGrad f F ρ (x k)‖)) := by
        have h1' : ‖x (k + 1) - x k‖ ^ 2 ≤
            (deriv φ (lyapunovErr f F ρ x k) * ‖penaltyGrad f F ρ (x k)‖) *
              ‖x (k + 1) - x k‖ ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right (hkl k hk hEk_pos) (sq_nonneg _)
        have h2' := mul_le_mul_of_nonneg_left hd_sq
          (mul_nonneg hderiv_pos.le (norm_nonneg (penaltyGrad f F ρ (x k))))
        have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconc
          (show 0 ≤ 2 / βUnder by positivity)) (norm_nonneg (penaltyGrad f F ρ (x k)))
        have h4' : (2 / βUnder) * (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1))) *
            ‖penaltyGrad f F ρ (x k)‖ = 2 * (((2 * Γ / βUnder) *
              (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1)))) *
              ((1 / (2 * Γ)) * ‖penaltyGrad f F ρ (x k)‖)) := by
          field_simp [hΓ_pos.ne', hβU.ne']
        linarith
      have hφ_diff_nn : 0 ≤ φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1)) :=
        sub_nonneg.2 (hφ.strictMonoOn.monotoneOn ⟨hEk1_nn, hE_anti.trans_lt (hE_lt k hk)⟩
          ⟨hEk_nn, hE_lt k hk⟩ hE_anti)
      have hb_nn : 0 ≤ (2 * Γ / βUnder) *
          (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1))) := by positivity
      have hc_nn : 0 ≤ (1 / (2 * Γ)) * ‖penaltyGrad f F ρ (x k)‖ := by positivity
      have ham : ‖x (k + 1) - x k‖ ≤
          (2 * Γ / βUnder) * (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1))) +
            (1 / (2 * Γ)) * ‖penaltyGrad f F ρ (x k)‖ := by
        nlinarith [sq_nonneg ((2 * Γ / βUnder) *
            (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1))) -
          (1 / (2 * Γ)) * ‖penaltyGrad f F ρ (x k)‖), norm_nonneg (x (k + 1) - x k)]
      have hgrad_k : ‖penaltyGrad f F ρ (x k)‖ ≤ Γ * ‖x k - x (k - 1)‖ := by
        have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (hk₁.trans hk)
        simpa [hsucc, Γ] using
          norm_penaltyGrad_succ_le_gammaBoundV2 h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS (k - 1)
      have hterm2 : (1 / (2 * Γ)) * ‖penaltyGrad f F ρ (x k)‖ ≤ (1 / 2) * ‖x k - x (k - 1)‖ :=
        (mul_le_mul_of_nonneg_left hgrad_k
          (show 0 ≤ 1 / (2 * Γ) by positivity)).trans_eq (by field_simp [hΓ_pos.ne'])
      have hdoub : (4 * Γ / βUnder) *
          (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1))) =
          2 * ((2 * Γ / βUnder) *
            (φ (lyapunovErr f F ρ x k) - φ (lyapunovErr f F ρ x (k + 1)))) := by ring
      linarith
  have hsum_le : ∑ j ∈ Finset.range N, ‖x (k₀ + j + 1) - x (k₀ + j)‖ ≤
      (4 * Γ / βUnder) * (φ (lyapunovErr f F ρ x k₀) - φ (lyapunovErr f F ρ x (k₀ + N))) +
        (‖x k₀ - x (k₀ - 1)‖ - ‖x (k₀ + N) - x (k₀ + N - 1)‖) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hst := hstep (k₀ + N) (hk₀.trans (Nat.le_add_right k₀ N))
      rw [show k₀ + (N + 1) = k₀ + N + 1 by omega, show k₀ + N + 1 - 1 = k₀ + N by omega]
      linarith
  have hφN_nn := hφ.nonneg ⟨lyapunovErr_nonneg hf.continuous h1 h3 hρ hx₀ hlqp (k₀ + N),
    hE_lt (k₀ + N) (hk₀.trans (Nat.le_add_right k₀ N))⟩
  have hterm1 : 0 ≤ (4 * Γ / βUnder) * φ (lyapunovErr f F ρ x (k₀ + N)) := by positivity
  linarith [norm_nonneg (x (k₀ + N) - x (k₀ + N - 1))]

/-- **Lemma 5 (`\label{finite_length}`, `revision4_corrected.tex:682-688`, proof `1740-1830`)**:
if `\mathcal{P}_\rho` satisfies the KL property on the cluster-point set `\Omega = limitPoints x`,
then `\sum_{k=0}^\infty \|x_{k+1} - x_k\| < \infty` and `{x_k}` converges to a critical point
`x_\rho^* \in \mathrm{crit}\,\mathcal{P}_\rho`. -/
theorem finite_length_of_kl_on_limitPoints
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar ε τ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {φ : ℝ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar) (hxS : ∀ k : ℕ, x k ∈ S)
    (hkl : SatisfiesSmoothKLOn (penaltyFn f F ρ) (limitPoints x) (lyapunovLimit f F ρ x) ε τ φ) :
    Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) ∧
      ∃ xStar ∈ critSet f F ρ, Tendsto x atTop (𝓝 xStar) := by
  rcases limitPoints_compact_subset_crit h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS with
    ⟨hΩ_ne, _, hΩ_crit, hdist_zero, _⟩
  rcases (satisfiesSmoothKLOn_iff.1 hkl) with ⟨hε_pos, hφ, _, hkl_ineq⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hdist_zero.eventually (gt_mem_nhds hε_pos))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((tendsto_lyapunovErr_zero hf.continuous h1 h3 hρ hx₀ hlqp).eventually
      (gt_mem_nhds hφ.eta_pos))
  let k₁ := max (max N₁ N₂) 1
  have hk₁ : 1 ≤ k₁ := le_max_right _ _
  have hE_lt : ∀ k ≥ k₁, lyapunovErr f F ρ x k < τ := fun k hk ↦
    hN₂ k ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hk))
  have hkl_seq : ∀ k ≥ k₁, 0 < lyapunovErr f F ρ x k →
      1 ≤ deriv φ (lyapunovErr f F ρ x k) * ‖penaltyGrad f F ρ (x k)‖ := by
    intro k hk hEk_pos
    obtain ⟨xStar, hxStar_mem, hxStar_dist⟩ := (Metric.infDist_lt_iff hΩ_ne).1
      (hN₁ k ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hk)))
    rw [dist_eq_norm] at hxStar_dist
    have hlt1 : lyapunovLimit f F ρ x < penaltyFn f F ρ (x k) := by
      simp only [lyapunovErr_apply] at hEk_pos; linarith
    have hlt2 : penaltyFn f F ρ (x k) < lyapunovLimit f F ρ x + τ := by
      have := hE_lt k hk; simp only [lyapunovErr_apply] at this; linarith
    have hineq := hkl_ineq xStar hxStar_mem (x k) hxStar_dist hlt1 hlt2
    rwa [gradient_penaltyFn (hf (x k)) (hF (x k))] at hineq
  have hsum_tail : Summable (fun j : ℕ ↦ ‖x (k₁ + j + 1) - x (k₁ + j)‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦
      kl_step_telescoping h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS hφ hk₁ hE_lt hkl_seq le_rfl N
  have hsum_all : Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) := by
    have hshift : (fun j : ℕ ↦ ‖x (j + k₁ + 1) - x (j + k₁)‖) =
        fun j : ℕ ↦ ‖x (k₁ + j + 1) - x (k₁ + j)‖ := funext fun j ↦ by simp [Nat.add_comm]
    exact (summable_nat_add_iff k₁).1 (by simpa [hshift] using hsum_tail)
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist
    (by simpa [dist_eq_norm, norm_sub_rev] using hsum_all)
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨hsum_all, xStar, hΩ_crit ⟨id, strictMono_id, hx_lim⟩, hx_lim⟩

/-- **Theorem 2 (`\label{main_result2}`, `revision4_corrected.tex:696-773`, whole-sequence rate)**:
if `x_k \to x_\rho^*` and `\mathcal{P}_\rho` satisfies the KL property at `x_\rho^*`
with desingularizing function `\varphi`, then there exist `C > 0` and `k_1 \ge 1` such that for all
`k \ge k_1`, `\|x_k - x_\rho^*\| \le C \max\{\varphi(\mathcal{E}_k), \sqrt{\mathcal{E}_{k-1}}\}`.
-/
theorem whole_seq_convergence_rate
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F alphaBar c₀ ρ βUnder βBar : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {xStar : E} {φ : ℝ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (h3 : Assumption3 f F alphaBar)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β)
    (hβBar : ∀ k ≥ 1, β k ≤ βBar) (hxS : ∀ k : ℕ, x k ∈ S)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hkl : HasSmoothKLAt (penaltyFn f F ρ) xStar φ) :
    ∃ C > 0, ∃ k₁ ≥ 1, ∀ k ≥ k₁,
      ‖x k - xStar‖ ≤
        C * max (φ (lyapunovErr f F ρ x k)) (Real.sqrt (lyapunovErr f F ρ x (k - 1))) := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨_, hβU, hβ_ge, _, _⟩
  have hβBar_pos : 0 < βBar := hβU.trans_le ((hβ_ge 1 le_rfl).trans (hβBar 1 le_rfl))
  let Γ := gammaBoundV2 L_f L_F M_F ρ (fInf f) (alphaBar + c₀) βBar
  have hΓ_pos : 0 < Γ :=
    gammaBoundV2_pos h2.2.2.2.1 h2.2.2.2.2.1.le hρ.le hβBar_pos.le
  rcases (hasSmoothKLAt_iff.1 hkl) with ⟨ε, τ, hkl_on⟩
  rcases (satisfiesSmoothKLOn_iff.1 hkl_on) with ⟨hε_pos, hφ, _, hkl_ineq⟩
  have hPstar : penaltyFn f F ρ xStar = lyapunovLimit f F ρ x :=
    tendsto_nhds_unique
      (((continuous_penaltyFn hf.continuous hF.continuous).tendsto xStar).comp hx_lim)
      (tendsto_lyapunov_limit hf.continuous h1 h3 hρ hx₀ hlqp)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 hx_lim).eventually (gt_mem_nhds hε_pos))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((tendsto_lyapunovErr_zero hf.continuous h1 h3 hρ hx₀ hlqp).eventually
      (gt_mem_nhds hφ.eta_pos))
  let k₁ := max (max N₁ N₂) 1
  have hk₁ : 1 ≤ k₁ := le_max_right _ _
  have hE_lt : ∀ k ≥ k₁, lyapunovErr f F ρ x k < τ := fun k hk ↦
    hN₂ k ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hk))
  have hkl_seq : ∀ k ≥ k₁, 0 < lyapunovErr f F ρ x k →
      1 ≤ deriv φ (lyapunovErr f F ρ x k) * ‖penaltyGrad f F ρ (x k)‖ := by
    intro k hk hEk_pos
    have hdist := hN₁ k ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hk))
    have hlt1 : penaltyFn f F ρ xStar < penaltyFn f F ρ (x k) := by
      rw [hPstar]; simp only [lyapunovErr_apply] at hEk_pos; linarith
    have hlt2 : penaltyFn f F ρ (x k) < penaltyFn f F ρ xStar + τ := by
      rw [hPstar]; have := hE_lt k hk; simp only [lyapunovErr_apply] at this; linarith
    have hineq := hkl_ineq xStar rfl (x k) hdist hlt1 hlt2
    rwa [hPstar, gradient_penaltyFn (hf (x k)) (hF (x k))] at hineq
  let C := 4 * Γ / βUnder + Real.sqrt (2 / βUnder)
  refine ⟨C, by dsimp [C]; positivity, k₁, hk₁, fun k hk ↦ ?_⟩
  have hbound_N : ∀ N : ℕ, ‖x k - x (k + N)‖ ≤
      (4 * Γ / βUnder) * φ (lyapunovErr f F ρ x k) + ‖x k - x (k - 1)‖ := fun N ↦ by
    have htri : ‖x k - x (k + N)‖ ≤ ∑ j ∈ Finset.range N, ‖x (k + j + 1) - x (k + j)‖ := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, show x k - x (k + (N + 1)) =
          (x k - x (k + N)) - (x (k + N + 1) - x (k + N)) by
            rw [show k + (N + 1) = k + N + 1 by omega]; abel]
        exact (norm_sub_le _ _).trans (add_le_add ih le_rfl)
    exact htri.trans (kl_step_telescoping h1 h2 h3 hf hF hρ hx₀ hlqp hβBar hxS hφ hk₁ hE_lt
      hkl_seq hk N)
  have hlim_norm : Tendsto (fun N : ℕ ↦ ‖x k - x (k + N)‖) atTop (𝓝 ‖x k - xStar‖) :=
    (tendsto_const_nhds.sub (by
      simpa only [Function.comp_def, Nat.add_comm] using
        hx_lim.comp (tendsto_add_atTop_nat k))).norm
  have hdist_le := le_of_tendsto hlim_norm (Eventually.of_forall hbound_N)
  have hstep_le : ‖x k - x (k - 1)‖ ≤
      Real.sqrt (2 / βUnder) * Real.sqrt (lyapunovErr f F ρ x (k - 1)) := by
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (hk₁.trans hk)
    simpa [hsucc] using norm_step_le_sqrt_lyapunovErr hf.continuous h1 h3 hρ hx₀ hlqp (k - 1)
  have h1' := mul_le_mul_of_nonneg_left
    (le_max_left (φ (lyapunovErr f F ρ x k)) (Real.sqrt (lyapunovErr f F ρ x (k - 1))))
    (show 0 ≤ 4 * Γ / βUnder by positivity)
  have h2' := mul_le_mul_of_nonneg_left
    (le_max_right (φ (lyapunovErr f F ρ x k)) (Real.sqrt (lyapunovErr f F ρ x (k - 1))))
    (Real.sqrt_nonneg (2 / βUnder))
  have hC_eq : C = 4 * Γ / βUnder + Real.sqrt (2 / βUnder) := rfl
  rw [hC_eq]; linarith

end FiniteLengthAndWholeSeq

end

end Papers.arxiv_2402_15639
