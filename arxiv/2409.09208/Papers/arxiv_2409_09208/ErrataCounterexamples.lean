

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kiessling, Sven Leyffer, Charlie
   Vanaret, "A Unified Funnel Restoration SQP Algorithm", arXiv:2409.09208,
   https://arxiv.org/abs/2409.09208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09208.Subproblems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples for Source Gaps and Typos (Funnel-SQP)

Formal counterexamples verifying each documented source gap or typographical slip in David
Kiessling, Sven Leyffer, and Charlie Vanaret, *A Unified Funnel Restoration SQP Algorithm*
(`arXiv:2409.09208`): each theorem establishes all remaining original hypotheses of the verbatim
source claim and refutes its verbatim conclusion.

## Main declarations

- **Feasibility convergence errata (`05-convergence.tex:47-62`)**:
  - `Optimization.exists_funnel_not_tendsto_zero_of_sigma_zero`: omitting `0 < σ` allows accepted
    constant-violation $f$-steps with `h k = 1 ↛ 0`.
  - `Optimization.exists_funnel_not_tendsto_zero_of_delta_zero`: omitting `0 < δ` allows accepted
    constant-violation $f$-steps with `h k = 1 ↛ 0`.
  - `Optimization.exists_funnel_f_step_seq_not_le_beta_mul_width`: accepted $f$-step sequence
    converging to feasibility inside the funnel (`h k ≤ τ k`) while violating the overstated
    two-index bound `∀ k n, h (k + n) ≤ β * τ k` at both `n = 0` and `n = 1`.
- **Telescoping sum index typo (`05-convergence.tex:87`)**:
  - `Optimization.exists_telescoping_typo_counterexample`: exhibits
    `c * (h k) ^ 2 ≤ f k - f (k + 1)` for all `k ≥ kBar` where
    `f kBar - f (kBar + N) = 0 < 1 = ∑ k ∈ Icc kBar (kBar + N), c * h k ^ 2`.
- **Hermite quintic and Taylor/model reduction errata (`05-convergence.tex:110-136`)**:
  - `Optimization.hermiteQuintic`, `Optimization.contDiff_hermiteQuintic`,
    `Optimization.gradient_hermiteQuintic_zero`, `Optimization.gradient_hermiteQuintic_one`,
    `Optimization.hessianMatrix_hermiteQuintic_zero`,
    `Optimization.hessianMatrix_hermiteQuintic_one`.
  - `Optimization.exists_disconnected_compact_taylor_errata_fin1`: on compact disconnected
    `X = {!₂[0], !₂[1]}`, omitting `segment ℝ x (x + d) ⊆ X` simultaneously refutes both the
    objective reduction bound and the constraint violation Taylor bound despite vanishing endpoint
    gradients and Hessians.
  - `Optimization.exists_unbounded_model_hessian_ared_errata_fin1`: on convex compact
    `X = Metric.closedBall 0 2` with `segment ℝ x₀ (x₀ + d) ⊆ X`, omitting `‖W‖ ≤ M` refutes the
    objective reduction Taylor bound.
- **Funnel sufficient-reduction erratum (`05-convergence.tex:151-159`)**:
  - `Optimization.exists_tr_qp_funnel_unacceptable_disconnected_fin1`: unique global `(TR-QP)`
    minimizer `d = !₂[1]` satisfying `Δ ^ 2 ≤ 2 * β * τ / (1 * 1 * M)` on compact `X` whose trial
    point violates both `ncoInfeasibility c (x₀ + d) ≤ β * τ` and `≤ τ` when
    `segment ℝ x₀ (x₀ + d) ⊆ X` is omitted.
- **Global stationarity and `maratos` example errata (`05-convergence.tex:264-303`,
  `06-results.tex:198-215`)**:
  - `Optimization.exists_tr_zero_radius_stalls_at_non_kkt_fin1`: omitting
    `0 < Δ_{\mathrm{TR}}^\circ` (`Δ_{\mathrm{TR}}^\circ = 0`) forces `d = 0` to solve `(TR-QP)` at
    a feasible MFCQ non-KKT point, refuting all three outcomes of the global convergence theorem.
  - `Optimization.exists_tr_interval_skip_of_contraction_lt_half`: a trust-region contraction factor
    `γ₁ ∈ (0, 1 / 2)` can jump strictly across `[L, U]` (`2 * L < U`) below `min (U / 2) Δ₀`.
  - `Optimization.maratos_constraint_typo_at_pi_div_six`,
    `Optimization.scaledLagrangianHessian_maratos_sign_erratum`.
- **Feasible restoration QP (`(FQP)`) LICQ failure (`03-unified-abstraction.tex:131`)**:
  - `Optimization.exists_fqp_full_rank_eq_jac_fails_licq_fin1`: `[J(x), -I_m, I_m]` has full row
    rank and surjective `mulVecLin`, yet `NonlinearProgram.HasLICQ` fails at `0` for `c(y) = y`,
    `x₀ = !₂[0]` because all three bounds `x₀ + d ≥ 0, u ≥ 0, v ≥ 0` are active.
- **Lemma 4 missing hypotheses & Lemma 5 KKT stalling (`05-convergence.tex:191-212, 225`)**:
  - `Optimization.exists_lemma4_fails_without_nonneg_fin1`: omitting `x ∈ nonnegOrthant n` makes
    `(TR-QP)` infeasible arbitrarily close to `x₀`.
  - `Optimization.exists_lemma4_fails_sigma_one_fin1`: omitting `σ < 1` (`σ = 1`) breaks Armijo
    even with exact Hessian `W₁ = ∇²f`.
  - `Optimization.exists_lemma4_fails_unbounded_model_hessian_fin1`: omitting uniform `‖W₁ x‖ ≤ M`
    breaks Armijo arbitrarily close to `x₀`.
  - `Optimization.exists_lemma5_kkt_indefinite_stalls_fin2`: at a feasible MFCQ KKT point with
    exact indefinite Hessian `W₁ = diag(-2, 0)`, `d = 0` is not `(TR-QP)`-optimal and every
    optimal step at any `Δ > 0` fails `funnelOptimalityAccepted`.

## Source correspondence

- `03-unified-abstraction.tex`: `(FQP)` LICQ claim (line 131).
- `05-convergence.tex`:
  - `\label{theorem:convergence_to_feasibility}` (lines 47–62) and telescoping display (line 87).
  - `\label{eq:ared_pred_relation}`–`\label{eq:constraint_bounds}` (lines 110–136).
  - `\label{lemma:sufficient_reduction}` (lines 151–159).
  - `\label{lemma:sufficient_reduction_at_feasible_point}` (lines 191–212) and
    `\label{lemma:finite_inner_loop}` KKT termination claim (line 225).
  - Global trust-region stationarity theorem (lines 264–303).
- `06-results.tex`: `\texttt{maratos}` display (lines 198–215).

## Formalization notes

1. `05-convergence.tex:49,59` (Theorem 1): omits `0 < σ` and `0 < δ` and overstates the funnel
   invariant as `h^{(k+n)} ≤ β τ^{(k)}` instead of `h^{(k)} ≤ τ^{(k)}`
   (`03-unified-abstraction.tex:187`).
2. `05-convergence.tex:87`: writes `f^{(\overline{k})} - f^{(\overline{k}+N)}` instead of
   `f^{(\overline{k})} - f^{(\overline{k}+N+1)}` on `[\overline{k}, \overline{k}+N]`.
3. `05-convergence.tex:110-136` (Lemma 2, Eqs. (18)–(19)): omits segment containment
   `segment ℝ x (x + d) ⊆ X` (needed to bound Hessians at Taylor points in `X`) and model Hessian
   boundedness `‖W_1^{(k)}‖₂ ≤ M`.
4. `05-convergence.tex:151-159` (Lemma 3): inherits the missing `segment ℝ x (x + d) ⊆ X`
   hypothesis, allowing `(TR-QP)` global solutions with arbitrarily small `Δ^2 / τ` to jump
   outside the funnel on disconnected compact domains `X`.
5. `05-convergence.tex:264-303` and `06-results.tex:203,205,208`: global stationarity omits
   `0 < Δ_{\mathrm{TR}}^\circ` and a trust-region contraction lower bound `γ₁ ≥ 1 / 2`; the
   `maratos` constraint display writes `x_1^2 + x_1^2 - 1 = 0` for `x_1^2 + x_2^2 - 1 = 0` and
   flips the sign of the KKT multiplier from `λ = 3 / 2` to `-3 / 2`, yielding `W_1 = 7 I ≠ I`.
6. `03-unified-abstraction.tex:131`: claims `(u, v)` guarantee LICQ for `(FQP)`; `[J, -I, I]` has
   full row rank, yet `NonlinearProgram.HasLICQ` fails when `(x + d ≥ 0, u ≥ 0, v ≥ 0)` bind.
7. `05-convergence.tex:191-212, 225`: Lemma 4 omits `x ∈ nonnegOrthant n`, `σ < 1`, and uniform
   `‖W_1^{(k)}‖₂ ≤ M`; Lemma 5 claims `d = 0` solves `(TR-QP)` and terminates at any KKT point.
-/

@[expose] public section

open Filter Matrix Metric Optimization Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2409_09208

/-! ### 1. Feasibility Convergence Counterexamples (`05-convergence.tex:47-62`) -/

section FeasibilityConvergenceErrata

private lemma not_tendsto_const_one_nhds_zero :
    ¬ Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := fun hlim ↦ by
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

/-- Omitting `0 < σ` (`σ = 0`) allows constant sequences `τ = 2`, `h = 1`, `f = 0` (`f` bounded
below) satisfying `0 ≤ h k`, `h (k + n) ≤ β * τ k`, `h k ≤ τ k`, switching, Armijo decrease, and
`Optimization.funnelOptimalityAccepted` at every step `k`, while `h` does not converge to `0`. -/
theorem exists_funnel_not_tendsto_zero_of_sigma_zero :
    ∃ (β κ δ σ : ℝ) (τ h f predObjRed : ℕ → ℝ),
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < δ ∧ σ = 0 ∧
      BddBelow (Set.range f) ∧
      (∀ k : ℕ, 0 ≤ h k ∧ h k ≤ β * τ k ∧ h k ≤ τ k) ∧
      (∀ k n : ℕ, h (k + n) ≤ β * τ k) ∧
      (∀ k : ℕ,
        funnelSwitching δ (predObjRed k) (h k) ∧
        σ * predObjRed k ≤ f k - f (k + 1) ∧
        funnelOptimalityAccepted β δ σ (τ k) (h k) (h (k + 1)) (predObjRed k) (f k - f (k + 1)) ∧
        τ (k + 1) = τ k ∧
        σ * δ * (h k) ^ 2 ≤ f k - f (k + 1)) ∧
      ¬ Filter.Tendsto h Filter.atTop (nhds 0) := by
  refine ⟨1 / 2, 1 / 2, 1, 0, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, rfl,
    ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩,
    fun _ _ ↦ by norm_num,
    fun _ ↦ ?_, not_tendsto_const_one_nhds_zero⟩
  have hsw : funnelSwitching 1 1 1 := by rw [funnelSwitching_iff]; norm_num
  refine ⟨hsw, by norm_num, funnelOptimalityAccepted_f_step (by norm_num) hsw (by norm_num),
    rfl, by norm_num⟩

/-- Omitting `0 < δ` (`δ = 0`) allows constant sequences `τ = 2`, `h = 1`, `f = 0` (`f` bounded
below) satisfying `0 ≤ h k`, `h (k + n) ≤ β * τ k`, `h k ≤ τ k`, switching, Armijo decrease, and
`Optimization.funnelOptimalityAccepted` at every step `k`, while `h` does not converge to `0`. -/
theorem exists_funnel_not_tendsto_zero_of_delta_zero :
    ∃ (β κ σ δ : ℝ) (τ h f predObjRed : ℕ → ℝ),
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < σ ∧ δ = 0 ∧
      BddBelow (Set.range f) ∧
      (∀ k : ℕ, 0 ≤ h k ∧ h k ≤ β * τ k ∧ h k ≤ τ k) ∧
      (∀ k n : ℕ, h (k + n) ≤ β * τ k) ∧
      (∀ k : ℕ,
        funnelSwitching δ (predObjRed k) (h k) ∧
        σ * predObjRed k ≤ f k - f (k + 1) ∧
        funnelOptimalityAccepted β δ σ (τ k) (h k) (h (k + 1)) (predObjRed k) (f k - f (k + 1)) ∧
        τ (k + 1) = τ k ∧
        σ * δ * (h k) ^ 2 ≤ f k - f (k + 1)) ∧
      ¬ Filter.Tendsto h Filter.atTop (nhds 0) := by
  refine ⟨1 / 2, 1 / 2, 1 / 2, 0, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, rfl,
    ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩,
    fun _ _ ↦ by norm_num,
    fun _ ↦ ?_, not_tendsto_const_one_nhds_zero⟩
  have hsw : funnelSwitching 0 0 1 := by rw [funnelSwitching_iff]; norm_num
  refine ⟨hsw, by norm_num, funnelOptimalityAccepted_f_step (by norm_num) hsw (by norm_num),
    rfl, by norm_num⟩

/-- Accepted $f$-step sequence with `β = κ = σ = δ = 1 / 2` and constant width `τ = 1`
(`τ 0 = funnelInitWidth 1 (4 / 3) (h 0)`) satisfying `0 ≤ h k ≤ τ k`, `funnelOptimalityAccepted`,
`τ (k + 1) = funnelNextWidth .optimality True β δ κ 1 (τ k) (h k) (h k) (h (k + 1)) (predObjRed k)`,
`BddBelow (Set.range f)`, and `h k → 0`, yet refuting `∀ k n : ℕ, h (k + n) ≤ β * τ k` (as well as
`∀ k n : ℕ, 0 < n → h (k + n) ≤ β * τ k`). -/
theorem exists_funnel_f_step_seq_not_le_beta_mul_width :
    ∃ (β κ σ δ : ℝ) (τ h f predObjRed : ℕ → ℝ),
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < σ ∧ 0 < δ ∧
      τ 0 = funnelInitWidth 1 (4 / 3) (h 0) ∧
      (∀ k : ℕ, 0 ≤ h k ∧ h k ≤ τ k) ∧
      (∀ k : ℕ,
        funnelOptimalityAccepted β δ σ (τ k) (h k) (h (k + 1)) (predObjRed k) (f k - f (k + 1)) ∧
        τ (k + 1) = funnelNextWidth .optimality True β δ κ 1 (τ k) (h k) (h k) (h (k + 1))
          (predObjRed k) ∧
        σ * δ * (h k) ^ 2 ≤ f k - f (k + 1)) ∧
      BddBelow (Set.range f) ∧
      Filter.Tendsto h Filter.atTop (nhds 0) ∧
      ¬ (∀ k n : ℕ, h (k + n) ≤ β * τ k) ∧
      ¬ (∀ k n : ℕ, 0 < n → h (k + n) ≤ β * τ k) := by
  let τ : ℕ → ℝ := fun _ ↦ 1
  let h : ℕ → ℝ := fun k ↦ match k with | 0 => 3 / 4 | 1 => 3 / 4 | _ + 2 => 0
  let f : ℕ → ℝ := fun k ↦ 4 * (1 / 4 : ℝ) ^ k
  let predObjRed : ℕ → ℝ := fun k ↦ 2 * (1 / 4 : ℝ) ^ k
  have hh_bounds : ∀ k : ℕ, 0 ≤ h k ∧ h k ≤ τ k := by
    intro k
    match k with
    | 0 => norm_num [h, τ]
    | 1 => norm_num [h, τ]
    | _ + 2 => norm_num [h, τ]
  have hsw : ∀ k : ℕ, funnelSwitching (1 / 2) (predObjRed k) (h k) := by
    intro k
    rw [funnelSwitching_iff]
    match k with
    | 0 => norm_num [h, predObjRed]
    | 1 => norm_num [h, predObjRed]
    | n + 2 =>
      have hpow : 0 ≤ (1 / 4 : ℝ) ^ (n + 2) := pow_nonneg (by norm_num) _
      simp only [h, predObjRed]
      linarith
  have hf_diff : ∀ k : ℕ, f k - f (k + 1) = 3 * (1 / 4 : ℝ) ^ k := fun k ↦ by
    simp only [f, pow_succ]; ring
  have hlim : Filter.Tendsto h Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨2, fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl⟩
  refine ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, τ, h, f, predObjRed,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by rw [funnelInitWidth_apply]; norm_num [τ, h], hh_bounds, fun k ↦ ?_,
    ⟨0, by rintro _ ⟨k, rfl⟩; exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k)⟩,
    hlim, fun hall ↦ ?_, fun hall_pos ↦ ?_⟩
  · have harm : (1 / 2 : ℝ) * predObjRed k ≤ f k - f (k + 1) := by
      rw [hf_diff k]
      have hpow : 0 ≤ (1 / 4 : ℝ) ^ k := pow_nonneg (by norm_num) k
      dsimp only [predObjRed]
      linarith
    have hdesc : (1 / 2 : ℝ) * (1 / 2) * (h k) ^ 2 ≤ f k - f (k + 1) := by
      have hsw_k := (funnelSwitching_iff (1 / 2) (predObjRed k) (h k)).1 (hsw k)
      linarith
    exact ⟨funnelOptimalityAccepted_f_step (hh_bounds (k + 1)).2 (hsw k) harm,
      (funnelNextWidth_of_f_step True (hsw k)).symm, hdesc⟩
  · have h00 := hall 0 0
    norm_num [h, τ] at h00
  · have h01 := hall_pos 0 1 zero_lt_one
    norm_num [h, τ] at h01

end FeasibilityConvergenceErrata

/-! ### 2. Telescoping Sum Upper-Endpoint Counterexample (`05-convergence.tex:87`) -/

section TelescopingErratum

/-- Counterexample to the telescoping inequality `f kBar - f (kBar + N) ≥ ∑ k ∈ Icc kBar (kBar + N),
c * (h k) ^ 2` (missing `+ 1` on the upper index `kBar + N + 1`): at `kBar = 0`, `N = 0`, `c = 1`,
every `k ≥ kBar` satisfies `c * (h k) ^ 2 ≤ f k - f (k + 1)` with `f` bounded below and `0 ≤ h k`,
yet `∑ k ∈ Finset.Icc kBar (kBar + N), c * (h k) ^ 2 = 1` while `f kBar - f (kBar + N) = 0 < 1`. -/
theorem exists_telescoping_typo_counterexample :
    ∃ (c : ℝ) (kBar N : ℕ) (h f : ℕ → ℝ),
      0 < c ∧
      (∀ k : ℕ, 0 ≤ h k) ∧
      BddBelow (Set.range f) ∧
      (∀ k ≥ kBar, c * (h k) ^ 2 ≤ f k - f (k + 1)) ∧
      ∑ k ∈ Finset.Icc kBar (kBar + N), c * (h k) ^ 2 = 1 ∧
      f kBar - f (kBar + N) = 0 ∧
      f kBar - f (kBar + N) < ∑ k ∈ Finset.Icc kBar (kBar + N), c * (h k) ^ 2 := by
  let h : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  refine ⟨1, 0, 0, h, f, one_pos,
    fun k ↦ by dsimp only [h]; split_ifs <;> norm_num,
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp only [f]; split_ifs <;> norm_num⟩,
    fun k _ ↦ ?_, by simp [h], by simp [f], by simp [h, f]⟩
  cases k with
  | zero => norm_num [h, f]
  | succ m => simp [h, f]

end TelescopingErratum

/-! ### 3. Hermite Quintic and Taylor Bound Counterexamples (`05-convergence.tex:110-136`) -/

section HermiteQuinticAndTaylorErrata

private abbrev R1 := EuclideanSpace ℝ (Fin 1)

private noncomputable abbrev proj0Fin1 : StrongDual ℝ R1 :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)

/-- Scaled Hermite quintic `q(y) = 10 (6 y₀⁵ - 15 y₀⁴ + 10 y₀³)` on `EuclideanSpace ℝ (Fin 1)`,
which satisfies `q(0) = 0`, `q(1) = 10`, and has vanishing gradient and Hessian at both `0` and
`1`. -/
def hermiteQuintic (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  10 * (6 * (y 0) ^ 5 - 15 * (y 0) ^ 4 + 10 * (y 0) ^ 3)

theorem hermiteQuintic_def (y : EuclideanSpace ℝ (Fin 1)) :
    hermiteQuintic y = 10 * (6 * (y 0) ^ 5 - 15 * (y 0) ^ 4 + 10 * (y 0) ^ 3) := rfl

@[simp, grind =]
theorem hermiteQuintic_apply (y : EuclideanSpace ℝ (Fin 1)) :
    hermiteQuintic y = 10 * (6 * (y 0) ^ 5 - 15 * (y 0) ^ 4 + 10 * (y 0) ^ 3) := rfl

private def quintic1DDeriv (t : ℝ) : ℝ :=
  10 * (30 * t ^ 4 - 60 * t ^ 3 + 30 * t ^ 2)

private def quintic1DDeriv2 (t : ℝ) : ℝ :=
  10 * (120 * t ^ 3 - 180 * t ^ 2 + 60 * t)

private lemma hasFDerivAt_hermiteQuintic (y : R1) :
    HasFDerivAt hermiteQuintic (quintic1DDeriv (y 0) • proj0Fin1) y := by
  have hp : HasFDerivAt (fun z : R1 ↦ z 0) proj0Fin1 y := proj0Fin1.hasFDerivAt
  have h5 := (hp.pow 5).const_mul (6 : ℝ)
  have h4 := (hp.pow 4).const_mul (15 : ℝ)
  have h3 := (hp.pow 3).const_mul (10 : ℝ)
  refine (((h5.sub h4).add h3).const_mul (10 : ℝ)).congr_fderiv ?_
  ext v
  simp [quintic1DDeriv, proj0Fin1]
  ring

private lemma fderiv_hermiteQuintic_eq :
    fderiv ℝ hermiteQuintic = fun y : R1 ↦ quintic1DDeriv (y 0) • proj0Fin1 :=
  funext fun y ↦ (hasFDerivAt_hermiteQuintic y).fderiv

private lemma hasFDerivAt_fderiv_hermiteQuintic (y : R1) :
    HasFDerivAt (fderiv ℝ hermiteQuintic)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) proj0Fin1).comp
        (quintic1DDeriv2 (y 0) • proj0Fin1)) y := by
  rw [fderiv_hermiteQuintic_eq]
  let L : ℝ →L[ℝ] StrongDual ℝ R1 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) proj0Fin1
  have hp : HasFDerivAt (fun z : R1 ↦ z 0) proj0Fin1 y := proj0Fin1.hasFDerivAt
  have h4 := (hp.pow 4).const_mul (30 : ℝ)
  have h3 := (hp.pow 3).const_mul (60 : ℝ)
  have h2 := (hp.pow 2).const_mul (30 : ℝ)
  have hinner : HasFDerivAt (fun z : R1 ↦ quintic1DDeriv (z 0))
      (quintic1DDeriv2 (y 0) • proj0Fin1) y := by
    refine (((h4.sub h3).add h2).const_mul (10 : ℝ)).congr_fderiv ?_
    ext v
    simp [quintic1DDeriv2, proj0Fin1]
    ring
  exact L.hasFDerivAt.comp y hinner

/-- The Hermite quintic `Optimization.hermiteQuintic` is `C^∞` (`ContDiff ℝ ⊤`) on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_hermiteQuintic : ContDiff ℝ ⊤ hermiteQuintic := by
  have hp : ContDiff ℝ ⊤ proj0Fin1 := proj0Fin1.contDiff
  exact contDiff_const.mul
    (((contDiff_const.mul (hp.pow 5)).sub (contDiff_const.mul (hp.pow 4))).add
      (contDiff_const.mul (hp.pow 3)))

/-- Gradient of `Optimization.hermiteQuintic` vanishes at `!₂[0]`. -/
theorem gradient_hermiteQuintic_zero : ∇ hermiteQuintic (!₂[(0 : ℝ)]) = 0 := by
  apply (InnerProductSpace.toDual ℝ R1).injective
  rw [toDual_gradient, fderiv_hermiteQuintic_eq]
  ext v
  simp [quintic1DDeriv]

/-- Gradient of `Optimization.hermiteQuintic` vanishes at `!₂[1]`. -/
theorem gradient_hermiteQuintic_one : ∇ hermiteQuintic (!₂[(1 : ℝ)]) = 0 := by
  apply (InnerProductSpace.toDual ℝ R1).injective
  rw [toDual_gradient, fderiv_hermiteQuintic_eq]
  ext v
  simp [quintic1DDeriv]
  norm_num

/-- Hessian matrix of `Optimization.hermiteQuintic` vanishes at `!₂[0]`. -/
theorem hessianMatrix_hermiteQuintic_zero : hessianMatrix hermiteQuintic (!₂[(0 : ℝ)]) = 0 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hessianMatrix_apply,
    (hasFDerivAt_fderiv_hermiteQuintic (!₂[(0 : ℝ)])).fderiv]
  simp [quintic1DDeriv2]

/-- Hessian matrix of `Optimization.hermiteQuintic` vanishes at `!₂[1]`. -/
theorem hessianMatrix_hermiteQuintic_one : hessianMatrix hermiteQuintic (!₂[(1 : ℝ)]) = 0 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hessianMatrix_apply,
    (hasFDerivAt_fderiv_hermiteQuintic (!₂[(1 : ℝ)])).fderiv]
  simp [quintic1DDeriv2]
  norm_num

private lemma vec_zero_add_one_fin1 : (!₂[(0 : ℝ)] : R1) + (!₂[(1 : ℝ)]) = !₂[(1 : ℝ)] := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

private lemma norm_unit_fin1 : ‖(!₂[(1 : ℝ)] : R1)‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp

private lemma linfVecNorm_unit_fin1 : linfVecNorm (!₂[(1 : ℝ)] : R1) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [linfVecNorm_le_iff]
    exact ⟨zero_le_one, fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩
  · have h := abs_apply_le_linfVecNorm (!₂[(1 : ℝ)] : R1) 0
    simpa using h

private lemma hasNCOAssumptions_two_point_hermite {f : R1 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hf0 : hessianMatrix f (!₂[(0 : ℝ)]) = 0) (hf1 : hessianMatrix f (!₂[(1 : ℝ)]) = 0) :
    HasNCOAssumptions f (fun y : R1 ↦ !₂[hermiteQuintic y])
      ({!₂[(0 : ℝ)], (!₂[(0 : ℝ)] : R1) + (!₂[(1 : ℝ)])} : Set R1) 1 := by
  let c : R1 → R1 := fun y ↦ !₂[hermiteQuintic y]
  have hc_fun : (fun y : R1 ↦ c y 0) = hermiteQuintic := rfl
  have hc_cd : ContDiff ℝ 2 c :=
    contDiff_euclidean_iff.2 fun j ↦ by
      rw [Subsingleton.elim j 0, hc_fun]
      exact contDiff_hermiteQuintic.of_le le_top
  rw [hasNCOAssumptions_iff]
  refine ⟨⟨!₂[(0 : ℝ)], Or.inl rfl⟩,
    (Set.finite_singleton _ |>.insert _).isCompact,
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, (hf.of_le le_top).contDiffOn, hc_cd.contDiffOn⟩,
    one_pos, fun y hy ↦ ?_⟩
  rcases hy with rfl | hy1
  · refine ⟨by rw [hf0, norm_zero]; exact zero_le_one, fun j ↦ ?_⟩
    rw [Subsingleton.elim j 0, hc_fun, hessianMatrix_hermiteQuintic_zero, norm_zero]
    exact zero_le_one
  · rw [Set.mem_singleton_iff, vec_zero_add_one_fin1] at hy1
    subst hy1
    refine ⟨by rw [hf1, norm_zero]; exact zero_le_one, fun j ↦ ?_⟩
    rw [Subsingleton.elim j 0, hc_fun, hessianMatrix_hermiteQuintic_one, norm_zero]
    exact zero_le_one

/-- Disconnected compact domain counterexample refuting both second-order Taylor bounds when
`segment ℝ x₀ (x₀ + d) ⊆ X` is omitted: on `X = {!₂[0], !₂[0] + !₂[1]} ⊆ EuclideanSpace ℝ (Fin 1)`
with `f = hermiteQuintic`, `c y = !₂[hermiteQuintic y]`, `M = 1`, `W = 0`, and `Δ = 1`, all
`HasNCOAssumptions` and `(TR-QP)` feasibility conditions hold with `‖W‖ ≤ 1`, yet both
`1 * ‖d‖ ^ 2 < |funnelActualObjRed f x₀ d - funnelPredObjRed f W x₀ d|` (`1 < 10`, with
`funnelActualObjRed f x₀ d < funnelPredObjRed f W x₀ d - 1 * Δ ^ 2 * 1`) and
`funnelConstraintModel (fun j y ↦ c y j) x₀ d + (1 / 2) * 1 * 1 * ‖d‖ ^ 2 <
funnelViolation (fun j y ↦ c y j) (x₀ + d)` (`1 / 2 < 10`, with `(1 / 2) * 1 * Δ ^ 2 * 1 <
|c (x₀ + d) 0|`). -/
theorem exists_disconnected_compact_taylor_errata_fin1 :
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let d : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x₀, x₀ + d}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := hermiteQuintic
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ !₂[hermiteQuintic y]
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    HasNCOAssumptions f c X 1 ∧
      x₀ ∈ X ∧ x₀ + d ∈ X ∧ ¬ (segment ℝ x₀ (x₀ + d) ⊆ X) ∧
      W.IsSymm ∧ ‖W‖ ≤ 1 ∧
      c x₀ 0 + ⟪∇ (fun y ↦ c y 0) x₀, d⟫_ℝ = 0 ∧
      (∀ i : Fin 1, 0 ≤ x₀ i + d i) ∧
      linfVecNorm d ≤ 1 ∧
      1 * ‖d‖ ^ 2 < |funnelActualObjRed f x₀ d - funnelPredObjRed f W x₀ d| ∧
      funnelActualObjRed f x₀ d < funnelPredObjRed f W x₀ d - 1 * (1 : ℝ) ^ 2 * 1 ∧
      funnelConstraintModel (fun j y ↦ c y j) x₀ d + (1 / 2) * 1 * 1 * ‖d‖ ^ 2 <
        funnelViolation (fun j y ↦ c y j) (x₀ + d) ∧
      (1 / 2 : ℝ) * 1 * (1 : ℝ) ^ 2 * 1 < |c (x₀ + d) 0| := by
  intro x₀ d X f c W
  have hassump : HasNCOAssumptions f c X 1 :=
    hasNCOAssumptions_two_point_hermite contDiff_hermiteQuintic
      hessianMatrix_hermiteQuintic_zero hessianMatrix_hermiteQuintic_one
  have hnot_seg : ¬ (segment ℝ x₀ (x₀ + d) ⊆ X) := fun hsub ↦ by
    have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (x₀ + d) ∈ segment ℝ x₀ (x₀ + d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    rcases hsub hmid with h0 | h1
    · have hc0 := congr_arg (fun v : R1 ↦ v 0) h0
      simp [x₀, d] at hc0
    · rw [Set.mem_singleton_iff] at h1
      have hc1 := congr_arg (fun v : R1 ↦ v 0) h1
      simp [x₀, d] at hc1
  have hact : funnelActualObjRed f x₀ d = -10 := by
    rw [funnelActualObjRed_apply, show x₀ + d = !₂[(1 : ℝ)] from vec_zero_add_one_fin1]
    simp [f, x₀]
    norm_num
  have hpred : funnelPredObjRed f W x₀ d = 0 := by
    rw [funnelPredObjRed_eq, show ∇ f x₀ = 0 from gradient_hermiteQuintic_zero]
    simp [W]
  have hlin : c x₀ 0 + ⟪∇ (fun y ↦ c y 0) x₀, d⟫_ℝ = 0 := by
    change hermiteQuintic x₀ + ⟪∇ hermiteQuintic x₀, d⟫_ℝ = 0
    rw [gradient_hermiteQuintic_zero]
    simp [x₀]
  have hcmodel : funnelConstraintModel (fun j y ↦ c y j) x₀ d = 0 := by
    rw [funnelConstraintModel_apply, Fin.sum_univ_one, hlin, abs_zero]
  have hviol : funnelViolation (fun j y ↦ c y j) (x₀ + d) = 10 := by
    rw [funnelViolation_apply, show x₀ + d = !₂[(1 : ℝ)] from vec_zero_add_one_fin1]
    simp [c]
    norm_num
  refine ⟨hassump, Or.inl rfl, Or.inr rfl, hnot_seg, Matrix.isSymm_zero,
    by simp [W], hlin, fun i ↦ by rw [Subsingleton.elim i 0]; simp [x₀, d],
    by rw [linfVecNorm_unit_fin1], ?_, ?_, ?_, ?_⟩
  · rw [hact, hpred, norm_unit_fin1]; norm_num
  · rw [hact, hpred]; norm_num
  · rw [hcmodel, hviol, norm_unit_fin1]; norm_num
  · rw [show x₀ + d = !₂[(1 : ℝ)] from vec_zero_add_one_fin1]
    simp [c]
    norm_num

/-- Convex compact domain counterexample refuting the objective model Taylor bound when the model
Hessian bound `‖W‖ ≤ M` is omitted: on `X = Metric.closedBall 0 2 ⊆ EuclideanSpace ℝ (Fin 1)` with
`f = 0`, `c = 0`, `M = 1`, `x₀ = 0`, `d = !₂[1]`, `Δ = 1`, and symmetric matrix
`W = (-10 : ℝ) • 1`, `segment ℝ x₀ (x₀ + d) ⊆ X` and `HasNCOAssumptions f c X 1` hold, yet
`|funnelActualObjRed f x₀ d - funnelPredObjRed f W x₀ d| = 5 > 1 * ‖d‖ ^ 2` and
`funnelActualObjRed f x₀ d < funnelPredObjRed f W x₀ d - 1 * Δ ^ 2 * 1`. -/
theorem exists_unbounded_model_hessian_ared_errata_fin1 :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let d : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    let W : Matrix (Fin 1) (Fin 1) ℝ := (-10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    Convex ℝ X ∧ IsCompact X ∧ segment ℝ x₀ (x₀ + d) ⊆ X ∧
      HasNCOAssumptions f c X 1 ∧ W.IsSymm ∧
      c x₀ 0 + ⟪∇ (fun y ↦ c y 0) x₀, d⟫_ℝ = 0 ∧
      (∀ i : Fin 1, 0 ≤ x₀ i + d i) ∧
      linfVecNorm d ≤ 1 ∧
      |funnelActualObjRed f x₀ d - funnelPredObjRed f W x₀ d| = 5 ∧
      1 * ‖d‖ ^ 2 < |funnelActualObjRed f x₀ d - funnelPredObjRed f W x₀ d| ∧
      funnelActualObjRed f x₀ d < funnelPredObjRed f W x₀ d - 1 * (1 : ℝ) ^ 2 * 1 := by
  intro X f c x₀ d W
  have hx₀ : x₀ ∈ X := Metric.mem_closedBall_self (by norm_num)
  have hxd : x₀ + d ∈ X := by
    rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_unit_fin1]
    norm_num
  have hseg : segment ℝ x₀ (x₀ + d) ⊆ X := (convex_closedBall (0 : R1) 2).segment_subset hx₀ hxd
  have hhess0 : ∀ z : R1, hessianMatrix (0 : R1 → ℝ) z = 0 := fun z ↦ by
    ext i j
    rw [hessianMatrix_apply]
    simp
  have hassump : HasNCOAssumptions f c X 1 := by
    rw [hasNCOAssumptions_iff]
    refine ⟨⟨x₀, hx₀⟩, isCompact_closedBall 0 2,
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const, contDiffOn_const⟩,
      one_pos, fun z _ ↦ ⟨by rw [hhess0 z, norm_zero]; exact zero_le_one,
        fun _ ↦ by change ‖hessianMatrix (0 : R1 → ℝ) z‖ ≤ 1; rw [hhess0 z, norm_zero]; norm_num⟩⟩
  have hact : funnelActualObjRed f x₀ d = 0 := by simp [funnelActualObjRed_apply, f]
  have hgrad0 : ∇ f x₀ = 0 := by
    apply (InnerProductSpace.toDual ℝ R1).injective
    rw [toDual_gradient]
    simp [f]
  have hpred : funnelPredObjRed f W x₀ d = 5 := by
    rw [funnelPredObjRed_eq, hgrad0]
    simp [W, d, dotProduct, Matrix.mulVec]
    norm_num
  refine ⟨convex_closedBall 0 2, isCompact_closedBall 0 2, hseg, hassump,
    Matrix.isSymm_one.smul (-10), by simp [c],
    fun i ↦ by rw [Subsingleton.elim i 0]; simp [x₀, d],
    by rw [linfVecNorm_unit_fin1],
    by rw [hact, hpred]; norm_num,
    by rw [hact, hpred, norm_unit_fin1]; norm_num,
    by rw [hact, hpred]; norm_num⟩

/-! ### 4. Funnel Sufficient-Reduction Counterexample (`05-convergence.tex:151-159`) -/

private lemma gradient_neg_coord_fin1 (x : R1) :
    ∇ (fun y : R1 ↦ -y 0) x = !₂[(-1 : ℝ)] := by
  have hd : HasFDerivAt (fun y : R1 ↦ -y 0) (InnerProductSpace.toDual ℝ R1 (!₂[(-1 : ℝ)])) x := by
    refine proj0Fin1.hasFDerivAt.neg.congr_fderiv ?_
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, proj0Fin1]
  exact (hasGradientAt_iff_hasFDerivAt.2 hd).gradient

private lemma hessianMatrix_neg_coord_fin1 (x : R1) :
    hessianMatrix (fun y : R1 ↦ -y 0) x = 0 := by
  have hfd : fderiv ℝ (fun y : R1 ↦ -y 0) = fun _ ↦ -proj0Fin1 :=
    funext fun y ↦ proj0Fin1.hasFDerivAt.neg.fderiv
  ext i j
  rw [hessianMatrix_apply, hfd]
  simp

/-- Counterexample refuting funnel acceptability of the global `(TR-QP)` step when
`segment ℝ x₀ (x₀ + d) ⊆ X` is omitted: on `X = {!₂[0], !₂[0] + !₂[1]} ⊆ EuclideanSpace ℝ (Fin 1)`
with `f y = -y 0`, `c y = !₂[hermiteQuintic y]`, `M = 1`, `W = 0` (`scaledLagrangianHessian` at
`(x₀, 1, 0)`), `β = 1 / 2 ∈ (0, 1)`, `τ = 2 > 0`, and `Δ = 1 > 0`, `HasNCOAssumptions f c X 1` and
`Δ ^ 2 ≤ 2 * β * τ / (1 * 1 * M)` hold and `d = !₂[1]` uniquely minimizes `qpObj W (∇ f x₀).ofLp`
over the `(TR-QP)` feasible set, yet `ncoInfeasibility c (x₀ + d) = 10` exceeds both `β * τ = 1`
and `τ = 2`. -/
theorem exists_tr_qp_funnel_unacceptable_disconnected_fin1 :
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let d : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x₀, x₀ + d}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -y 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ !₂[hermiteQuintic y]
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let β : ℝ := 1 / 2
    let τ : ℝ := 2
    let Δ : ℝ := 1
    let trFeas : Set (EuclideanSpace ℝ (Fin 1)) :=
      {q | c x₀ 0 + ⟪∇ (fun y ↦ c y 0) x₀, q⟫_ℝ = 0 ∧ 0 ≤ x₀ 0 + q 0 ∧ linfVecNorm q ≤ Δ}
    HasNCOAssumptions f c X 1 ∧
      x₀ ∈ X ∧ x₀ + d ∈ X ∧
      W = scaledLagrangianHessian f c x₀ 1 0 ∧ ‖W‖ ≤ 1 ∧
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < τ ∧ 0 < Δ ∧
      Δ ^ 2 ≤ 2 * β * τ / ((1 : ℝ) * 1 * 1) ∧
      d ∈ trFeas ∧
      (∀ q ∈ trFeas,
        qpObj W (∇ f x₀).ofLp d.ofLp ≤ qpObj W (∇ f x₀).ofLp q.ofLp ∧
          (qpObj W (∇ f x₀).ofLp q.ofLp ≤ qpObj W (∇ f x₀).ofLp d.ofLp → q = d)) ∧
      ncoInfeasibility c (x₀ + d) = 10 ∧
      β * τ < ncoInfeasibility c (x₀ + d) ∧
      τ < ncoInfeasibility c (x₀ + d) := by
  intro x₀ d X f c W β τ Δ trFeas
  have hassump : HasNCOAssumptions f c X 1 :=
    hasNCOAssumptions_two_point_hermite proj0Fin1.contDiff.neg
      (hessianMatrix_neg_coord_fin1 (!₂[(0 : ℝ)])) (hessianMatrix_neg_coord_fin1 (!₂[(1 : ℝ)]))
  have hW_eq : W = scaledLagrangianHessian f c x₀ 1 0 := by
    rw [scaledLagrangianHessian_def, hessianMatrix_neg_coord_fin1]
    simp [W]
  have hd_mem : d ∈ trFeas := by
    refine ⟨?_, by simp [x₀, d], by rw [linfVecNorm_unit_fin1]⟩
    change hermiteQuintic x₀ + ⟪∇ hermiteQuintic x₀, d⟫_ℝ = 0
    rw [gradient_hermiteQuintic_zero]
    simp [x₀]
  have hopt : ∀ q ∈ trFeas,
      qpObj W (∇ f x₀).ofLp d.ofLp ≤ qpObj W (∇ f x₀).ofLp q.ofLp ∧
        (qpObj W (∇ f x₀).ofLp q.ofLp ≤ qpObj W (∇ f x₀).ofLp d.ofLp → q = d) := by
    intro q hq
    have hq_le : q 0 ≤ 1 := by
      have habs := ((linfVecNorm_le_iff).1 hq.2.2).2 0
      exact (le_abs_self (q 0)).trans habs
    have hqd : qpObj W (∇ f x₀).ofLp d.ofLp = -1 := by
      rw [qpObj_zero_hessian, gradient_neg_coord_fin1]
      simp [dotProduct, d]
    have hqq : qpObj W (∇ f x₀).ofLp q.ofLp = -q 0 := by
      rw [qpObj_zero_hessian, gradient_neg_coord_fin1]
      simp [dotProduct]
    rw [hqd, hqq]
    refine ⟨by linarith, fun hle ↦ ?_⟩
    ext i
    rw [Subsingleton.elim i 0]
    simp only [d, Matrix.cons_val_zero]
    linarith
  have hinf : ncoInfeasibility c (x₀ + d) = 10 := by
    rw [ncoInfeasibility_def, l1VecNorm_def,
      show x₀ + d = !₂[(1 : ℝ)] from vec_zero_add_one_fin1]
    simp [c]
    norm_num
  exact ⟨hassump, Or.inl rfl, Or.inr rfl, hW_eq, by simp [W],
    ⟨by norm_num [β], by norm_num [β]⟩, by norm_num [τ], by norm_num [Δ],
    by norm_num [Δ, β, τ], hd_mem, hopt, hinf,
    by rw [hinf]; norm_num [β, τ], by rw [hinf]; norm_num [τ]⟩

end HermiteQuinticAndTaylorErrata

/-! ### 5. Global Stationarity and `maratos` Example Errata
(`05-convergence.tex:264-303`, `06-results.tex:198-215`) -/

section StationarityAndMaratosErrata

/-- Omitting `0 < Δ_{\mathrm{TR}}^\circ` (`Δ₀ = 0`) refutes all three outcomes of the trust-region
global stationarity claim: for `f x = -x 0` and empty equality constraints on the nonempty convex
compact interval `X = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 2}`, the feasible initial
point `x₀ = !₂[0] ∈ X` satisfies `HasNCOAssumptions f c X 1` and `IsNCOMFCQ c x₀`, is funnel
acceptable (`ncoInfeasibility c x₀ ≤ β * τ`), and has a feasible `(TR-QP)` subproblem at
`Δ = 0 ≥ Δ₀` whose unique feasible (hence uniquely optimal) step is `d = 0` — stalling the constant
sequence `fun _ ↦ x₀` at a feasible MFCQ point that admits no KKT multipliers `(lam, mu)`. -/
theorem exists_tr_zero_radius_stalls_at_non_kkt_fin1 :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -y 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) 2}
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Δ₀ : ℝ := 0
    let trFeasAtZero : Set (EuclideanSpace ℝ (Fin 1)) :=
      {q | (∀ j : Fin 0, c x₀ j + ⟪∇ (fun y ↦ c y j) x₀, q⟫_ℝ = 0) ∧
        (∀ i : Fin 1, 0 ≤ x₀ i + q i) ∧ linfVecNorm q ≤ Δ₀}
    HasNCOAssumptions f c X 1 ∧
      Convex ℝ X ∧ x₀ ∈ X ∧
      IsNCOFeasible c x₀ ∧ IsNCOMFCQ c x₀ ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 0)) (mu : EuclideanSpace ℝ (Fin 1)),
        ¬ IsNCOKKT f c x₀ lam mu) ∧
      ncoInfeasibility c x₀ ≤ (1 / 2 : ℝ) * 1 ∧
      trFeasAtZero = {0} ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ trFeasAtZero ∧
      (∀ q ∈ trFeasAtZero, qpObj W (∇ f x₀).ofLp 0 ≤ qpObj W (∇ f x₀).ofLp q.ofLp) ∧
      Filter.Tendsto (fun _ : ℕ ↦ x₀) Filter.atTop (nhds x₀) := by
  intro f c X x₀ W Δ₀ trFeasAtZero
  have hX_eq : X = Metric.closedBall (!₂[(1 : ℝ)]) 1 := by
    ext y
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq,
      sq_abs, Real.sqrt_sq_eq_abs]
    simp only [X, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hassump : HasNCOAssumptions f c X 1 := by
    rw [hasNCOAssumptions_iff]
    refine ⟨⟨x₀, by simp [X, x₀]⟩, hX_eq ▸ isCompact_closedBall (!₂[(1 : ℝ)]) 1,
      ⟨Set.univ, isOpen_univ, Set.subset_univ _,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.neg.contDiffOn, contDiffOn_const⟩,
      one_pos, fun z _ ↦ ⟨?_, fun j ↦ Fin.elim0 j⟩⟩
    rw [hessianMatrix_neg_coord_fin1 z, norm_zero]
    exact zero_le_one
  have hconv : Convex ℝ X := hX_eq ▸ convex_closedBall (!₂[(1 : ℝ)]) 1
  have hfeas : IsNCOFeasible c x₀ := by
    rw [isNCOFeasible_iff]
    exact ⟨rfl, fun i ↦ by rw [Subsingleton.elim i 0]; simp [x₀]⟩
  have hmfcq : IsNCOMFCQ c x₀ := by
    rw [isNCOMFCQ_iff]
    exact ⟨hfeas, linearIndependent_empty_type, !₂[(1 : ℝ)], fun j ↦ Fin.elim0 j,
      fun i _ ↦ by rw [Subsingleton.elim i 0]; simp⟩
  have hnot_kkt : ∀ (lam : EuclideanSpace ℝ (Fin 0)) (mu : EuclideanSpace ℝ (Fin 1)),
      ¬ IsNCOKKT f c x₀ lam mu := fun lam mu hkkt ↦ by
    have hkk := (isNCOKKT_iff f c x₀ lam mu).1 hkkt
    have hst := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hkk.1
    rw [scaledLagrangianGrad_def, gradient_neg_coord_fin1] at hst
    simp only [one_smul, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, PiLp.sub_apply,
      Matrix.cons_val_zero, PiLp.zero_apply] at hst
    linarith [hkk.2.2.2.1 0]
  have hinf0 : ncoInfeasibility c x₀ ≤ (1 / 2 : ℝ) * 1 := by
    rw [ncoInfeasibility_def, l1VecNorm_def]
    simp [c]
  have htr_eq : trFeasAtZero = {0} := by
    ext q
    simp only [trFeasAtZero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hq ↦ (linfVecNorm_eq_zero_iff q).1
      (le_antisymm hq.2.2 (linfVecNorm_nonneg q)), ?_⟩
    rintro rfl
    exact ⟨fun j ↦ Fin.elim0 j, fun i ↦ by rw [Subsingleton.elim i 0]; simp [x₀],
      by rw [show Δ₀ = 0 from rfl, (linfVecNorm_eq_zero_iff 0).2 rfl]⟩
  refine ⟨hassump, hconv, by simp [X, x₀], hfeas, hmfcq, hnot_kkt, hinf0, htr_eq,
    htr_eq ▸ Set.mem_singleton 0, fun q hq ↦ ?_, tendsto_const_nhds⟩
  rw [htr_eq, Set.mem_singleton_iff] at hq
  subst hq
  exact le_rfl

/-- If the trust-region contraction factor satisfies `γ₁ < 1 / 2` (`γ₁ = 1 / 8 ∈ (0, 1 / 2)`), the
geometric radius sequence `Δ l = γ₁ ^ l * Δ₀` starting above `U` can miss `[L, U]` completely even
when `0 < L` and `2 * L < U`, dropping strictly below `min ((1 / 2) * U) Δ₀` at `l = 1`. -/
theorem exists_tr_interval_skip_of_contraction_lt_half :
    ∃ (γ₁ L U Δ₀ : ℝ),
      γ₁ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      0 < L ∧ 2 * L < U ∧ U < Δ₀ ∧
      (∀ l : ℕ, γ₁ ^ l * Δ₀ ∉ Set.Icc L U) ∧
      γ₁ ^ (1 : ℕ) * Δ₀ < min ((1 / 2) * U) Δ₀ := by
  refine ⟨1 / 8, 1 / 3, 1, 2, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, fun l ↦ ?_, by norm_num⟩
  cases l with
  | zero => norm_num
  | succ m =>
    intro hmem
    have hpow : (1 / 8 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : (1 / 8 : ℝ) ^ (m + 1) * 2 ≤ 1 / 4 := by
      rw [pow_succ]
      nlinarith
    linarith [hmem.1]

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-- At `x = !₂[Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]`, the duplicated-subscript formula
`x 0 ^ 2 + x 0 ^ 2 - 1` evaluates to `1 / 2 ≠ 0`, whereas `x 0 ^ 2 + x 1 ^ 2 - 1 = 0` and
`IsNCOFeasible c x` holds for `c y = !₂[y 0 ^ 2 + y 1 ^ 2 - 1]`. -/
theorem maratos_constraint_typo_at_pi_div_six :
    let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ !₂[y 0 ^ 2 + y 1 ^ 2 - 1]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]
    x 0 ^ 2 + x 0 ^ 2 - 1 = 1 / 2 ∧
      x 0 ^ 2 + x 0 ^ 2 - 1 ≠ 0 ∧
      x 0 ^ 2 + x 1 ^ 2 - 1 = 0 ∧
      IsNCOFeasible c x := by
  intro c x
  have hx0 : x 0 = Real.sqrt 3 / 2 := by simp [x, Real.cos_pi_div_six]
  have hx1 : x 1 = 1 / 2 := by simp [x, Real.sin_pi_div_six]
  have hsq0 : x 0 ^ 2 = 3 / 4 := by
    rw [hx0, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq1 : x 1 ^ 2 = 1 / 4 := by rw [hx1]; norm_num
  have hfeas : IsNCOFeasible c x := by
    rw [isNCOFeasible_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · ext j
      rw [Subsingleton.elim j 0]
      simp [c, hsq0, hsq1]
      norm_num
    · fin_cases i
      · dsimp; rw [hx0]; positivity
      · dsimp; rw [hx1]; norm_num
  exact ⟨by linarith, by linarith, by linarith, hfeas⟩

private lemma hasFDerivAt_unit_circle_quad (y : R2) :
    HasFDerivAt (fun z : R2 ↦ z 0 ^ 2 + z 1 ^ 2 - 1)
      (((2 : ℝ) • (InnerProductSpace.toDual ℝ R2).toContinuousLinearMap) y) y := by
  have h0 : HasFDerivAt (fun z : R2 ↦ z 0 ^ 2) ((2 * y 0) • proj2 0) y := by
    simpa [mul_comm] using ((proj2 0).hasFDerivAt (x := y)).pow 2
  have h1 : HasFDerivAt (fun z : R2 ↦ z 1 ^ 2) ((2 * y 1) • proj2 1) y := by
    simpa [mul_comm] using ((proj2 1).hasFDerivAt (x := y)).pow 2
  refine ((h0.add h1).sub_const (1 : ℝ)).congr_fderiv ?_
  ext v
  simp [proj2, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Fin.sum_univ_two, dotProduct]
  ring

private lemma hasFDerivAt_maratosQuadObj (y : R2) :
    HasFDerivAt (fun z : R2 ↦ 2 * (z 0 ^ 2 + z 1 ^ 2 - 1) - z 0)
      (((4 : ℝ) • (InnerProductSpace.toDual ℝ R2).toContinuousLinearMap) y - proj2 0) y := by
  have hquad := (hasFDerivAt_unit_circle_quad y).const_mul (2 : ℝ)
  refine (hquad.sub ((proj2 0).hasFDerivAt (x := y))).congr_fderiv ?_
  ext v
  simp [proj2, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Fin.sum_univ_two, dotProduct]
  ring

private lemma hessianMatrix_unit_circle_quad (x : R2) :
    hessianMatrix (fun y : R2 ↦ y 0 ^ 2 + y 1 ^ 2 - 1) x =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let L₂ : R2 →L[ℝ] StrongDual ℝ R2 :=
    (2 : ℝ) • (InnerProductSpace.toDual ℝ R2).toContinuousLinearMap
  have hfd : fderiv ℝ (fun y : R2 ↦ y 0 ^ 2 + y 1 ^ 2 - 1) = fun y ↦ L₂ y :=
    funext fun y ↦ (hasFDerivAt_unit_circle_quad y).fderiv
  ext i j
  rw [hessianMatrix_apply, hfd, L₂.hasFDerivAt.fderiv]
  simp [L₂, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
    Matrix.one_apply]

private lemma hessianMatrix_maratosQuadObj (x : R2) :
    hessianMatrix (fun z : R2 ↦ 2 * (z 0 ^ 2 + z 1 ^ 2 - 1) - z 0) x =
      (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let L₄ : R2 →L[ℝ] StrongDual ℝ R2 :=
    (4 : ℝ) • (InnerProductSpace.toDual ℝ R2).toContinuousLinearMap
  have hfd : fderiv ℝ (fun z : R2 ↦ 2 * (z 0 ^ 2 + z 1 ^ 2 - 1) - z 0) = fun y ↦ L₄ y - proj2 0 :=
    funext fun y ↦ (hasFDerivAt_maratosQuadObj y).fderiv
  ext i j
  rw [hessianMatrix_apply, hfd, (L₄.hasFDerivAt.sub_const (proj2 0)).fderiv]
  simp [L₄, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
    Matrix.one_apply]

/-- Under the scaled Lagrangian sign convention `L = ρ f - ⟨λ, c⟩ - ⟨μ, x⟩`, for the Maratos
functions `f y = 2 * (y 0 ^ 2 + y 1 ^ 2 - 1) - y 0` and `c y = !₂[y 0 ^ 2 + y 1 ^ 2 - 1]`, for
every `x : EuclideanSpace ℝ (Fin 2)`, `scaledLagrangianHessian f c x 1 (!₂[-3 / 2])` equals
`(7 : ℝ) • 1 ≠ 1`, whereas `scaledLagrangianHessian f c x 1 (!₂[3 / 2]) = 1`; moreover, at
`xStar = !₂[1, 0]`, `IsNCOKKT f c xStar (!₂[3 / 2]) 0` holds while no bound multiplier `mu`
satisfies `IsNCOKKT f c xStar (!₂[-3 / 2]) mu`. -/
theorem scaledLagrangianHessian_maratos_sign_erratum :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 2 * (y 0 ^ 2 + y 1 ^ 2 - 1) - y 0
    let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ !₂[y 0 ^ 2 + y 1 ^ 2 - 1]
    (∀ x : EuclideanSpace ℝ (Fin 2),
      scaledLagrangianHessian f c x 1 (!₂[(-3 / 2 : ℝ)]) =
        (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      scaledLagrangianHessian f c x 1 (!₂[(-3 / 2 : ℝ)]) ≠
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      scaledLagrangianHessian f c x 1 (!₂[(3 / 2 : ℝ)]) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    IsNCOKKT f c !₂[(1 : ℝ), 0] (!₂[(3 / 2 : ℝ)]) 0 ∧
    (∀ mu : EuclideanSpace ℝ (Fin 2),
      ¬ IsNCOKKT f c !₂[(1 : ℝ), 0] (!₂[(-3 / 2 : ℝ)]) mu) := by
  intro f c
  have hH_formula : ∀ (x : R2) (lam : EuclideanSpace ℝ (Fin 1)),
      scaledLagrangianHessian f c x 1 lam =
        (4 - 2 * lam 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x lam ↦ by
    rw [scaledLagrangianHessian_def, hessianMatrix_maratosQuadObj, Fin.sum_univ_one]
    have hc0 : (fun y : R2 ↦ c y 0) = fun z ↦ z 0 ^ 2 + z 1 ^ 2 - 1 := by ext z; simp [c]
    rw [hc0, hessianMatrix_unit_circle_quad, one_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have hx_grad_f : ∇ f !₂[(1 : ℝ), 0] = !₂[(3 : ℝ), 0] := by
    apply (InnerProductSpace.toDual ℝ R2).injective
    rw [toDual_gradient]
    change fderiv ℝ (fun z : R2 ↦ 2 * (z 0 ^ 2 + z 1 ^ 2 - 1) - z 0) !₂[(1 : ℝ), 0] = _
    rw [(hasFDerivAt_maratosQuadObj !₂[(1 : ℝ), 0]).fderiv]
    ext v
    simp [proj2, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, dotProduct]
    ring
  have hx_grad_c : ∇ (fun y : R2 ↦ c y 0) !₂[(1 : ℝ), 0] = !₂[(2 : ℝ), 0] := by
    have hc0 : (fun y : R2 ↦ c y 0) = fun z ↦ z 0 ^ 2 + z 1 ^ 2 - 1 := by ext z; simp [c]
    apply (InnerProductSpace.toDual ℝ R2).injective
    rw [toDual_gradient, hc0, (hasFDerivAt_unit_circle_quad !₂[(1 : ℝ), 0]).fderiv]
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, dotProduct]
    ring
  refine ⟨fun x ↦ ?_, ?_, fun mu hkkt ↦ ?_⟩
  · have hneg : scaledLagrangianHessian f c x 1 (!₂[(-3 / 2 : ℝ)]) =
        (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hH_formula]; norm_num
    have hpos : scaledLagrangianHessian f c x 1 (!₂[(3 / 2 : ℝ)]) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hH_formula]; norm_num
    refine ⟨hneg, ?_, hpos⟩
    rw [hneg]
    intro heq
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    norm_num at h00
  · rw [isNCOKKT_iff]
    refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num, fun _ ↦ le_rfl,
      (hadamardProd_eq_zero_iff _ _).2 fun _ ↦ mul_zero _⟩
    · rw [scaledLagrangianGrad_def, Fin.sum_univ_one, hx_grad_f, hx_grad_c]
      ext i
      fin_cases i <;> norm_num
    · ext j
      rw [Subsingleton.elim j 0]
      simp [c]
  · have hkk := (isNCOKKT_iff f c !₂[(1 : ℝ), 0] (!₂[(-3 / 2 : ℝ)]) mu).1 hkkt
    have hcomp0 := ((hadamardProd_eq_zero_iff !₂[(1 : ℝ), 0] mu).1 hkk.2.2.2.2) 0
    have hmu0 : mu 0 = 0 := by simpa using hcomp0
    have hst0 := congr_arg (fun v : R2 ↦ v 0) hkk.1
    rw [scaledLagrangianGrad_def, Fin.sum_univ_one, hx_grad_f, hx_grad_c] at hst0
    simp only [one_smul, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, hmu0, sub_zero, PiLp.zero_apply] at hst0
    norm_num at hst0

end StationarityAndMaratosErrata

/-! ### 6. `(FQP)` LICQ Failure Despite Full Row Rank (`03-unified-abstraction.tex:131`) -/

section FQPLICQErratum

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev proj3 (i : Fin 3) : StrongDual ℝ R3 := EuclideanSpace.proj (𝕜 := ℝ) i

/-- Despite `[J(x), -I_m, I_m]` (`Optimization.fqpEqJacobian`) having linearly independent rows
and surjective `mulVecLin`, full `Optimization.NonlinearProgram.HasLICQ` fails for the canonical
`(FQP)` program when all bound constraints (`x₀ + d ≥ 0`, `u ≥ 0`, `v ≥ 0`) bind at `z = 0`. -/
theorem exists_fqp_full_rank_eq_jac_fails_licq_fin1 :
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ y
    let P : NonlinearProgram (EuclideanSpace ℝ (Fin 3)) (Fin 1) (Fin 3) :=
      { obj := fun z ↦ fqpObj (0 : Matrix (Fin 1) (Fin 1) ℝ) (!₂[z 0]) (!₂[z 1]) (!₂[z 2])
        eqCon := fun _ z ↦ c x₀ 0 + ⟪∇ (fun y ↦ c y 0) x₀, !₂[z 0]⟫_ℝ - z 1 + z 2
        ineqCon := fun i z ↦ ![x₀ 0 + z 0, z 1, z 2] i }
    LinearIndependent ℝ (fqpEqJacobian c x₀) ∧
      LinearMap.range (fqpEqJacobian c x₀).mulVecLin = ⊤ ∧
      IsFQPLsFeasible c x₀ 0 0 0 ∧ P.IsFeasible 0 ∧
      P.activeSet 0 = Set.univ ∧ ¬ P.HasLICQ 0 := by
  intro x₀ c P
  have hgrad_c : ∇ (fun y : R1 ↦ c y 0) x₀ = !₂[(1 : ℝ)] := by
    refine (hasGradientAt_iff_hasFDerivAt.2 (proj0Fin1.hasFDerivAt.congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, proj0Fin1]
  have heq_fun : P.eqCon 0 = fun z : R3 ↦ z 0 - z 1 + z 2 := by
    ext z; simp [P, hgrad_c, x₀, c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hact : P.activeSet 0 = Set.univ := by
    ext j; rw [P.mem_activeSet_iff]; fin_cases j <;> simp [P, x₀]
  have hnot_licq : ¬ P.HasLICQ 0 := fun hlicq ↦ by
    have hfd_eq : fderiv ℝ (P.eqCon 0) 0 = proj3 0 - proj3 1 + proj3 2 := by
      rw [heq_fun]
      exact (((proj3 0).hasFDerivAt.sub (proj3 1).hasFDerivAt).add (proj3 2).hasFDerivAt).fderiv
    have hfd_in0 : fderiv ℝ (P.ineqCon 0) 0 = proj3 0 := by
      rw [show P.ineqCon 0 = fun z : R3 ↦ x₀ 0 + z 0 from rfl]
      exact ((proj3 0).hasFDerivAt.const_add (x₀ 0)).fderiv
    have hin1 : P.ineqCon 1 = proj3 1 := by ext z; simp [P]
    have hin2 : P.ineqCon 2 = proj3 2 := by ext z; simp [P]
    have hsum_zero : (∑ i : Fin 1, (1 : ℝ) • fderiv ℝ (P.eqCon i) 0) +
        (∑ j : Fin 3, (![(-1 : ℝ), 1, -1] j) • fderiv ℝ (P.ineqCon j) 0) = 0 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_three, hfd_eq, hfd_in0, hin1, hin2,
        (proj3 1).hasFDerivAt.fderiv, (proj3 2).hasFDerivAt.fderiv]
      ext v; simp; ring
    exact one_ne_zero (congr_fun ((P.hasLICQ_iff_forall_sum_eq_zero 0).1 hlicq (fun _ ↦ 1)
      ![(-1 : ℝ), 1, -1] (fun j hj ↦ absurd (hact ▸ Set.mem_univ j) hj) hsum_zero).1 0)
  exact ⟨linearIndependent_fqpEqJacobian c x₀, range_mulVecLin_fqpEqJacobian c x₀,
    (isFQPLsFeasible_iff c x₀ 0 0 0).2 ⟨fun j ↦ by rw [Subsingleton.elim j 0]; simp [c, x₀],
      fun i ↦ by rw [Subsingleton.elim i 0]; simp [x₀], fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    (P.isFeasible_iff 0).2 ⟨fun i ↦ by rw [Subsingleton.elim i 0, heq_fun]; simp,
      fun j ↦ by fin_cases j <;> simp [P, x₀]⟩, hact, hnot_licq⟩

end FQPLICQErratum

/-! ### 7. Lemma 4 Missing Hypotheses and Lemma 5 Indefinite-Hessian Stalling
(`05-convergence.tex:191-212, 225`) -/

section Lemma4And5Errata

private lemma norm_singleton_fin1 (t : ℝ) : ‖(!₂[t] : R1)‖ = |t| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.sqrt_sq_eq_abs]

private lemma isTRQPFeasible_zero_con_singleton_fin1 {x₀ Δ : ℝ} (hΔ : 0 ≤ Δ) (hx : 0 ≤ x₀ + Δ) :
    IsTRQPFeasible (0 : R1 → EuclideanSpace ℝ (Fin 0)) (!₂[x₀]) Δ (!₂[Δ]) := by
  refine ⟨⟨fun j ↦ Fin.elim0 j, fun i ↦ by rw [Subsingleton.elim i 0]; simpa using hx⟩, ?_⟩
  rw [linfVecNorm_le_iff]
  exact ⟨hΔ, fun i ↦ by rw [Subsingleton.elim i 0]; simp [abs_of_nonneg hΔ]⟩

private lemma isNCOMFCQ_zero_con_origin_fin1 :
    IsNCOMFCQ (0 : R1 → EuclideanSpace ℝ (Fin 0)) !₂[(0 : ℝ)] :=
  (isNCOMFCQ_iff _ _).2
    ⟨(isNCOFeasible_iff _ _).2 ⟨rfl, fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩,
      linearIndependent_empty_type, !₂[(1 : ℝ)], fun j ↦ Fin.elim0 j,
      fun i _ ↦ by rw [Subsingleton.elim i 0]; simp⟩

private lemma not_isNCOKKT_of_grad_neg_one_fin1 {f : R1 → ℝ}
    (hgrad : ∇ f (!₂[(0 : ℝ)]) = !₂[(-1 : ℝ)]) (lam : EuclideanSpace ℝ (Fin 0)) (mu : R1) :
    ¬ IsNCOKKT f (0 : R1 → EuclideanSpace ℝ (Fin 0)) (!₂[(0 : ℝ)]) lam mu := fun hkkt ↦ by
  have hkk := (isNCOKKT_iff f _ (!₂[(0 : ℝ)]) lam mu).1 hkkt
  have hst := congr_arg (fun v : R1 ↦ v 0) hkk.1
  rw [scaledLagrangianGrad_def, hgrad] at hst
  simp only [one_smul, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, PiLp.sub_apply,
    Matrix.cons_val_zero, PiLp.zero_apply] at hst
  linarith [hkk.2.2.2.1 0]

private lemma hasNCOAssumptions_zero_con_neg_coord_fin1 {r : ℝ} (hr : 0 < r) :
    HasNCOAssumptions (fun y : R1 ↦ -y 0) (0 : R1 → EuclideanSpace ℝ (Fin 0))
      (Metric.closedBall 0 r) 1 :=
  (hasNCOAssumptions_iff _ _ _ _).2 ⟨⟨0, Metric.mem_closedBall_self hr.le⟩,
    isCompact_closedBall 0 r, ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      proj0Fin1.contDiff.neg.contDiffOn, contDiffOn_const⟩, one_pos,
    fun z _ ↦ ⟨by rw [hessianMatrix_neg_coord_fin1 z, norm_zero]; exact zero_le_one,
      fun j ↦ Fin.elim0 j⟩⟩

private lemma l2OpNorm_le_of_fin1 {H : Matrix (Fin 1) (Fin 1) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h00 : |H 0 0| ≤ C) : ‖H‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  change ‖H.toEuclideanLin v‖ ≤ C * ‖v‖
  have hnorm : ‖H.toEuclideanLin v‖ = |H 0 0| * ‖v‖ := by
    have hv : ‖v‖ = |v 0| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq_eq_abs]
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hv]
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_pow,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hnorm]; exact mul_le_mul_of_nonneg_right h00 (norm_nonneg v)

private lemma hasFDerivAt_cubic_fin1 (y : R1) :
    HasFDerivAt (fun z : R1 ↦ -z 0 + z 0 ^ 3) ((3 * y 0 ^ 2 - 1) • proj0Fin1) y := by
  refine ((proj0Fin1.hasFDerivAt (x := y)).neg.add
    ((proj0Fin1.hasFDerivAt (x := y)).pow 3)).congr_fderiv ?_
  ext v; simp [proj0Fin1]; ring

private lemma hessianMatrix_cubic_fin1 (y : R1) :
    hessianMatrix (fun z : R1 ↦ -z 0 + z 0 ^ 3) y = Matrix.of fun _ _ ↦ 6 * y 0 := by
  have hfd : fderiv ℝ (fun z : R1 ↦ -z 0 + z 0 ^ 3) =
      fun z : R1 ↦ (3 * z 0 ^ 2 - 1) • proj0Fin1 := funext fun z ↦ (hasFDerivAt_cubic_fin1 z).fderiv
  let L : ℝ →L[ℝ] StrongDual ℝ R1 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) proj0Fin1
  have hinner : HasFDerivAt (fun z : R1 ↦ 3 * z 0 ^ 2 - 1) ((6 * y 0) • proj0Fin1) y := by
    refine ((((proj0Fin1.hasFDerivAt (x := y)).pow 2).const_mul (3 : ℝ)).sub_const
      (1 : ℝ)).congr_fderiv ?_
    ext v; simp [proj0Fin1]; ring
  have h2 : HasFDerivAt (fun z : R1 ↦ (3 * z 0 ^ 2 - 1) • proj0Fin1)
      (L.comp ((6 * y 0) • proj0Fin1)) y := L.hasFDerivAt.comp y hinner
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hessianMatrix_apply, hfd, h2.fderiv]; simp [L]

/-- Without `x ∈ nonnegOrthant n`, uniform local sufficient reduction fails already at
feasibility of `(TR-QP)`: for `f y = -y 0`, `c = 0`, `X = closedBall 0 2`, `x₀ = !₂[0]`, and
`W₁ = 0`, every open neighborhood `N₀` of `x₀` and every `μ, κ > 0` admit `x ∈ N₀ ∩ X` and
`Δ ∈ (0, κ]` with `μ * h(x) ≤ Δ` for which `(TR-QP)` is infeasible. -/
theorem exists_lemma4_fails_without_nonneg_fin1 :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -y 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let W₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let σ : ℝ := 1 / 2
    HasNCOAssumptions f c X 1 ∧ x₀ ∈ X ∧ IsNCOMFCQ c x₀ ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 0)) (mu : EuclideanSpace ℝ (Fin 1)),
        ¬ IsNCOKKT f c x₀ lam mu) ∧
      (∀ x ∈ X, ‖W₁ x‖ ≤ 1) ∧ σ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ N₀ : Set (EuclideanSpace ℝ (Fin 1)), IsOpen N₀ → x₀ ∈ N₀ →
        ∀ ε > 0, ∀ μ > 0, ∀ κ > 0,
          ∃ x ∈ N₀ ∩ X, ∃ Δ > 0, μ * ncoInfeasibility c x ≤ Δ ∧ Δ ≤ κ ∧
            ¬ ∃ d, IsTRQPFeasible c x Δ d := by
  intro f c X x₀ W₁ σ
  have hx₀0 : x₀ = 0 := by ext i; rw [Subsingleton.elim i 0]; simp [x₀]
  refine ⟨hasNCOAssumptions_zero_con_neg_coord_fin1 (by norm_num),
    hx₀0 ▸ Metric.mem_closedBall_self (by norm_num), isNCOMFCQ_zero_con_origin_fin1,
    not_isNCOKKT_of_grad_neg_one_fin1 (gradient_neg_coord_fin1 x₀),
    fun _ _ ↦ by simp [W₁], ⟨by norm_num, by norm_num⟩, ?_⟩
  intro N₀ hN₀ hx₀N₀ _ _ μ _ κ hκ
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hN₀ x₀ hx₀N₀
  let t : ℝ := min (r / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hr) one_pos
  let x : R1 := !₂[-t]
  let Δ : ℝ := min κ (t / 2)
  have hΔ_pos : 0 < Δ := lt_min hκ (half_pos ht_pos)
  refine ⟨x, ⟨hrsub (by
      rw [Metric.mem_ball, hx₀0, dist_zero_right, norm_singleton_fin1, abs_neg, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_singleton_fin1, abs_neg, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans (by norm_num)⟩,
    Δ, hΔ_pos, by rw [(ncoInfeasibility_eq_zero_iff c x).2 rfl, mul_zero]; exact hΔ_pos.le,
    min_le_left _ _, fun ⟨d, hd⟩ ↦ ?_⟩
  have hd_le : d 0 ≤ Δ := (abs_le.1 ((abs_apply_le_linfVecNorm d 0).trans hd.2)).2
  linarith [hd.1.2 0, show Δ ≤ t / 2 from min_le_right _ _, show x 0 = -t from rfl]

/-- With `σ = 1` (omitting `σ < 1`), local Armijo decrease fails even for exact Hessian
`W₁ x = hessianMatrix f x`: for `f y = -y 0 + y 0 ^ 3`, `c = 0`, `X = closedBall 0 1`, and
`x₀ = !₂[0]`, at `x = x₀` and `Δ = min κ (1 / 2)`, every `(TR-QP)`-feasible `d` satisfying
`(1 / 3) * Δ * ε ≤ Δm_f` fails `σ * Δm_f ≤ Δf`. -/
theorem exists_lemma4_fails_sigma_one_fin1 :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -y 0 + y 0 ^ 3
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let W₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ hessianMatrix f x
    let σ : ℝ := 1
    HasNCOAssumptions f c X 6 ∧ x₀ ∈ X ∧ x₀ ∈ nonnegOrthant 1 ∧ IsNCOMFCQ c x₀ ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 0)) (mu : EuclideanSpace ℝ (Fin 1)),
        ¬ IsNCOKKT f c x₀ lam mu) ∧
      (∀ x ∈ X, ‖W₁ x‖ ≤ 6) ∧
      ∀ N₀ : Set (EuclideanSpace ℝ (Fin 1)), x₀ ∈ N₀ →
        ∀ ε > 0, ∀ μ > 0, ∀ κ > 0,
          let Δ : ℝ := min κ (1 / 2)
          x₀ ∈ N₀ ∩ X ∧ x₀ ∈ nonnegOrthant 1 ∧
            0 < Δ ∧ μ * ncoInfeasibility c x₀ ≤ Δ ∧ Δ ≤ κ ∧
            IsTRQPFeasible c x₀ Δ !₂[Δ] ∧
            ∀ d, IsTRQPFeasible c x₀ Δ d →
              (1 / 3 : ℝ) * Δ * ε ≤ funnelPredObjRed f (W₁ x₀) x₀ d →
              funnelActualObjRed f x₀ d < σ * funnelPredObjRed f (W₁ x₀) x₀ d := by
  intro f c X x₀ W₁ σ
  have hx₀0 : x₀ = 0 := by ext i; rw [Subsingleton.elim i 0]; simp [x₀]
  have hhess_le : ∀ z ∈ X, ‖hessianMatrix f z‖ ≤ 6 := fun z hz ↦ by
    have hz0 : |z 0| ≤ 1 :=
      (abs_apply_le_linfVecNorm z 0).trans ((linfVecNorm_le_norm z).trans (by simpa [X] using hz))
    refine l2OpNorm_le_of_fin1 (by norm_num) ?_
    rw [hessianMatrix_cubic_fin1 z]
    simp only [Matrix.of_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have hf_cd : ContDiff ℝ 2 f :=
    (proj0Fin1.contDiff.neg.add (proj0Fin1.contDiff.pow 3)).of_le le_top
  have hgrad0 : ∇ f x₀ = !₂[(-1 : ℝ)] := by
    refine (hasGradientAt_iff_hasFDerivAt.2 ((hasFDerivAt_cubic_fin1 x₀).congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      x₀, dotProduct, proj0Fin1]
  have hW0 : W₁ x₀ = 0 := by dsimp only [W₁]; rw [hessianMatrix_cubic_fin1]; ext i j; simp [x₀]
  refine ⟨(hasNCOAssumptions_iff f c X 6).2 ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      isCompact_closedBall 0 1, ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf_cd.contDiffOn,
        contDiffOn_const⟩, by norm_num, fun z hz ↦ ⟨hhess_le z hz, fun j ↦ Fin.elim0 j⟩⟩,
    hx₀0 ▸ Metric.mem_closedBall_self zero_le_one,
    (mem_nonnegOrthant_iff _).2 fun i ↦ by rw [Subsingleton.elim i 0]; simp [x₀],
    isNCOMFCQ_zero_con_origin_fin1, not_isNCOKKT_of_grad_neg_one_fin1 hgrad0, hhess_le, ?_⟩
  intro N₀ hx₀N₀ ε hε μ _ κ hκ
  dsimp only
  let Δ : ℝ := min κ (1 / 2)
  have hΔ_pos : 0 < Δ := lt_min hκ (by norm_num)
  refine ⟨⟨hx₀N₀, hx₀0 ▸ Metric.mem_closedBall_self zero_le_one⟩,
    (mem_nonnegOrthant_iff _).2 fun i ↦ by rw [Subsingleton.elim i 0]; simp [x₀],
    hΔ_pos, by rw [(ncoInfeasibility_eq_zero_iff c x₀).2 rfl, mul_zero]; exact hΔ_pos.le,
    min_le_left _ _, isTRQPFeasible_zero_con_singleton_fin1 hΔ_pos.le (by linarith), ?_⟩
  intro d _ hpred
  have hpred_eq : funnelPredObjRed f (W₁ x₀) x₀ d = d 0 := by
    rw [funnelPredObjRed_eq, hW0, hgrad0]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hact_eq : funnelActualObjRed f x₀ d = d 0 - d 0 ^ 3 := by
    rw [funnelActualObjRed_apply]; simp [f, x₀]; ring
  have hpos_m : (0 : ℝ) < (1 / 3 : ℝ) * Δ * ε := by positivity
  have hd_pos : 0 < d 0 := by linarith [hpred_eq ▸ hpred]
  rw [hact_eq, hpred_eq, show σ = 1 from rfl, one_mul]
  linarith [pow_pos hd_pos 3]

/-- Without uniform model-Hessian boundedness `‖W₁ x‖ ≤ M_W`, local Armijo decrease breaks
arbitrarily close to `x₀`: for `f y = -y 0`, `c = 0`, `X = closedBall 0 1`, `x₀ = !₂[0]`,
`σ = 1 / 2`, and `W₁ x = diag(-4 / x₀⁴)`, every open neighborhood `N₀` of `x₀` and every
`ε, μ, κ > 0` admit `x ∈ N₀ ∩ X` in `nonnegOrthant 1` and `Δ ∈ (0, κ]` where every
`(TR-QP)`-feasible `d` with `(1 / 3) * Δ * ε ≤ Δm_f` fails Armijo. -/
theorem exists_lemma4_fails_unbounded_model_hessian_fin1 :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -y 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let W₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ if x 0 = 0 then 0 else Matrix.of fun _ _ ↦ -(4 : ℝ) / x 0 ^ 4
    let σ : ℝ := 1 / 2
    HasNCOAssumptions f c X 1 ∧ x₀ ∈ X ∧ IsNCOMFCQ c x₀ ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 0)) (mu : EuclideanSpace ℝ (Fin 1)),
        ¬ IsNCOKKT f c x₀ lam mu) ∧
      σ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ M_W : ℝ, ∃ x ∈ X, M_W < ‖W₁ x‖) ∧
      ∀ N₀ : Set (EuclideanSpace ℝ (Fin 1)), IsOpen N₀ → x₀ ∈ N₀ →
        ∀ ε > 0, ∀ μ > 0, ∀ κ > 0,
          ∃ x ∈ N₀ ∩ X, x ∈ nonnegOrthant 1 ∧
            ∃ Δ > 0, μ * ncoInfeasibility c x ≤ Δ ∧ Δ ≤ κ ∧
              IsTRQPFeasible c x Δ !₂[Δ] ∧
              ∀ d, IsTRQPFeasible c x Δ d →
                (1 / 3 : ℝ) * Δ * ε ≤ funnelPredObjRed f (W₁ x) x d →
                funnelActualObjRed f x d < σ * funnelPredObjRed f (W₁ x) x d := by
  intro f c X x₀ W₁ σ
  have hx₀0 : x₀ = 0 := by ext i; rw [Subsingleton.elim i 0]; simp [x₀]
  have hunbdd : ∀ M_W : ℝ, ∃ x ∈ X, M_W < ‖W₁ x‖ := fun M_W ↦ by
    let k : ℕ := Nat.ceil (max M_W 1) + 1
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hM_lt : M_W < (k : ℝ) := by
      have := Nat.le_ceil (max M_W 1)
      have hlt : (Nat.ceil (max M_W 1) : ℝ) < k := by exact_mod_cast Nat.lt_succ_self _
      linarith [le_max_left M_W 1]
    let t : ℝ := 1 / (k : ℝ)
    have ht_pos : 0 < t := one_div_pos.2 (by positivity)
    let x : R1 := !₂[t]
    have hW_val : W₁ x = Matrix.of fun _ _ ↦ -(4 : ℝ) * (k : ℝ) ^ 4 := by
      dsimp only [W₁]
      split_ifs with h
      · exact absurd h ht_pos.ne'
      · ext i j; simp [x, t]
    have hval0 : ((W₁ x).toEuclideanLin (!₂[(1 : ℝ)])) 0 = -(4 : ℝ) * (k : ℝ) ^ 4 := by
      rw [hW_val]
      simp [Matrix.toEuclideanLin]
    have hv : (4 : ℝ) * (k : ℝ) ^ 4 ≤ ‖(W₁ x).toEuclideanLin (!₂[(1 : ℝ)])‖ := by
      have h0 := (abs_apply_le_linfVecNorm ((W₁ x).toEuclideanLin (!₂[(1 : ℝ)])) 0).trans
        (linfVecNorm_le_norm _)
      rw [hval0, show -(4 : ℝ) * (k : ℝ) ^ 4 = -((4 : ℝ) * (k : ℝ) ^ 4) by ring, abs_neg,
        abs_of_pos (by positivity)] at h0
      exact h0
    have hle_op : ‖(W₁ x).toEuclideanLin (!₂[(1 : ℝ)])‖ ≤ ‖W₁ x‖ := by
      rw [Matrix.l2_opNorm_def]
      simpa [norm_unit_fin1] using (W₁ x).toEuclideanLin.toContinuousLinearMap.le_opNorm !₂[(1 : ℝ)]
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
    exact ⟨x, by rw [Metric.mem_closedBall, dist_zero_right, norm_singleton_fin1,
      abs_of_pos ht_pos]; exact div_le_one_of_le₀ hk_ge (by positivity), by linarith⟩
  refine ⟨hasNCOAssumptions_zero_con_neg_coord_fin1 one_pos,
    hx₀0 ▸ Metric.mem_closedBall_self zero_le_one, isNCOMFCQ_zero_con_origin_fin1,
    not_isNCOKKT_of_grad_neg_one_fin1 (gradient_neg_coord_fin1 x₀),
    ⟨by norm_num, by norm_num⟩, hunbdd, ?_⟩
  intro N₀ hN₀ hx₀N₀ ε hε μ _ κ hκ
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hN₀ x₀ hx₀N₀
  let Δ : ℝ := min κ 1
  have hΔ_pos : 0 < Δ := lt_min hκ one_pos
  let t : ℝ := min (1 / 2 : ℝ) (min (r / 2) ((1 / 6 : ℝ) * Δ * ε))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hr) (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht4_lt : t ^ 4 < (1 / 3 : ℝ) * Δ * ε := by
    by_cases hbig : 1 / 2 < (1 / 6 : ℝ) * Δ * ε
    · exact (pow_le_pow_left₀ ht_pos.le ht_half 4).trans_lt (by linarith)
    · have hpow : t ^ 4 ≤ t :=
        pow_le_of_le_one ht_pos.le (ht_half.trans (by norm_num)) (by norm_num)
      have hpos6 : 0 < (1 / 6 : ℝ) * Δ * ε := by positivity
      linarith [show t ≤ (1 / 6 : ℝ) * Δ * ε from (min_le_right _ _).trans (min_le_right _ _)]
  let x : R1 := !₂[t]
  refine ⟨x, ⟨hrsub (by
      rw [Metric.mem_ball, hx₀0, dist_zero_right, norm_singleton_fin1, abs_of_pos ht_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_singleton_fin1, abs_of_pos ht_pos]
      exact ht_half.trans (by norm_num)⟩,
    (mem_nonnegOrthant_iff _).2 fun i ↦ by rw [Subsingleton.elim i 0]; exact ht_pos.le,
    Δ, hΔ_pos, by rw [(ncoInfeasibility_eq_zero_iff c x).2 rfl, mul_zero]; exact hΔ_pos.le,
    min_le_left _ _, isTRQPFeasible_zero_con_singleton_fin1 hΔ_pos.le (by linarith), ?_⟩
  intro d _ hpred
  have hW_val : W₁ x = Matrix.of fun _ _ ↦ -(4 : ℝ) / t ^ 4 := by
    dsimp only [W₁]
    split_ifs with h
    · exact absurd h ht_pos.ne'
    · rfl
  have hpred_eq : funnelPredObjRed f (W₁ x) x d = d 0 + (2 / t ^ 4) * d 0 ^ 2 := by
    rw [funnelPredObjRed_eq, gradient_neg_coord_fin1, hW_val,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mulVec]; ring
  rw [show funnelActualObjRed f x d = d 0 by simp [funnelActualObjRed_apply, f]]
  by_cases hd_small : d 0 < (1 / 6 : ℝ) * Δ * ε
  · calc d 0 < (1 / 6 : ℝ) * Δ * ε := hd_small
      _ = σ * ((1 / 3 : ℝ) * Δ * ε) := by dsimp only [σ]; ring
      _ ≤ σ * funnelPredObjRed f (W₁ x) x d := mul_le_mul_of_nonneg_left hpred (by norm_num [σ])
  · have hd_le := not_lt.1 hd_small
    have hd_pos : 0 < d 0 := lt_of_lt_of_le (by positivity) hd_le
    have hdiv : (1 / 2 : ℝ) * d 0 < (1 / t ^ 4) * d 0 ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_lt_div_iff₀ (by norm_num) (pow_pos ht_pos 4)]
      nlinarith
    have hhalf : (1 / 2 : ℝ) * (d 0 + (2 / t ^ 4) * d 0 ^ 2) =
        (1 / 2 : ℝ) * d 0 + (1 / t ^ 4) * d 0 ^ 2 := by ring
    rw [hpred_eq]; dsimp only [σ]; linarith

private lemma l2OpNorm_diagonal_fin2_le (a b : ℝ) :
    ‖Matrix.diagonal ![a, b]‖ ≤ max |a| |b| := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg a)) fun v ↦ ?_
  change ‖(Matrix.diagonal ![a, b]).toEuclideanLin v‖ ≤ max |a| |b| * ‖v‖
  let M : ℝ := max |a| |b|
  have ha2 : a ^ 2 ≤ M ^ 2 := sq_le_sq.2 ((le_max_left |a| |b|).trans (le_abs_self M))
  have hb2 : b ^ 2 ≤ M ^ 2 := sq_le_sq.2 ((le_max_right |a| |b|).trans (le_abs_self M))
  have hsq : ‖(Matrix.diagonal ![a, b]).toEuclideanLin v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    have h0 : ‖((Matrix.diagonal ![a, b]).toEuclideanLin v) 0‖ ^ 2 = a ^ 2 * ‖v 0‖ ^ 2 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_pow]
    have h1 : ‖((Matrix.diagonal ![a, b]).toEuclideanLin v) 1‖ ^ 2 = b ^ 2 * ‖v 1‖ ^ 2 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_pow]
    rw [h0, h1]; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (le_max_of_le_left (abs_nonneg a))
    (norm_nonneg v))).2

private lemma grad_neg_y1_fin2 (y : R2) : ∇ (fun z : R2 ↦ -(z 1)) y = !₂[(0 : ℝ), -1] := by
  refine (hasGradientAt_iff_hasFDerivAt.2 ((proj2 1).hasFDerivAt.neg.congr_fderiv ?_)).gradient
  ext v; simp [proj2, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]

private lemma hessianMatrix_neg_y1_fin2 (y : R2) :
    hessianMatrix (fun z : R2 ↦ -(z 1)) y = 0 := by
  have hfd : fderiv ℝ (fun z : R2 ↦ -(z 1)) = fun _ : R2 ↦ -proj2 1 :=
    funext fun z ↦ (proj2 1).hasFDerivAt.neg.fderiv
  ext i j; rw [hessianMatrix_apply, hfd]; simp

private lemma hasFDerivAt_parabola_con_fin2 (y : R2) :
    HasFDerivAt (fun z : R2 ↦ (z 0) ^ 2 - (z 1 - 1)) ((2 * y 0) • proj2 0 - proj2 1) y := by
  have h0 : HasFDerivAt (fun z : R2 ↦ (z 0) ^ 2) ((2 * y 0) • proj2 0) y := by
    simpa [mul_comm] using ((proj2 0).hasFDerivAt (x := y)).pow 2
  exact h0.sub ((proj2 1).hasFDerivAt.sub_const 1)

private lemma hessianMatrix_parabola_con_fin2 (y : R2) :
    hessianMatrix (fun z : R2 ↦ (z 0) ^ 2 - (z 1 - 1)) y = Matrix.diagonal ![(2 : ℝ), 0] := by
  have hfd : fderiv ℝ (fun z : R2 ↦ (z 0) ^ 2 - (z 1 - 1)) =
      fun z : R2 ↦ (2 * z 0) • proj2 0 - proj2 1 :=
    funext fun z ↦ (hasFDerivAt_parabola_con_fin2 z).fderiv
  let L : ℝ →L[ℝ] StrongDual ℝ R2 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (proj2 0)
  have h2 : HasFDerivAt (fun z : R2 ↦ (2 * z 0) • proj2 0 - proj2 1)
      (L.comp ((2 : ℝ) • proj2 0)) y :=
    (L.hasFDerivAt.comp y ((proj2 0).hasFDerivAt.const_mul (2 : ℝ))).sub_const (proj2 1)
  ext i j; rw [hessianMatrix_apply, hfd, h2.fderiv]; fin_cases i <;> fin_cases j <;> simp [L]

private lemma hasNCOAssumptions_parabola_fin2 :
    HasNCOAssumptions (fun y : R2 ↦ -(y 1))
      (fun y : R2 ↦ !₂[(y 0) ^ 2 - (y 1 - 1)]) (Metric.closedBall 0 2) 2 := by
  have hc_cd : ContDiff ℝ 2 (fun y : R2 ↦ !₂[(y 0) ^ 2 - (y 1 - 1)]) :=
    contDiff_euclidean_iff.2 fun j ↦ by
      rw [Subsingleton.elim j 0]
      exact (((proj2 0).contDiff.pow 2).sub ((proj2 1).contDiff.sub contDiff_const)).of_le le_top
  refine (hasNCOAssumptions_iff _ _ _ _).2 ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
    isCompact_closedBall 0 2, ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      ((proj2 1).contDiff.neg.of_le le_top).contDiffOn, hc_cd.contDiffOn⟩,
    by norm_num, fun z _ ↦ ⟨by rw [hessianMatrix_neg_y1_fin2 z, norm_zero]; norm_num,
      fun j ↦ ?_⟩⟩
  rw [Subsingleton.elim j 0]
  change ‖hessianMatrix (fun z : R2 ↦ (z 0) ^ 2 - (z 1 - 1)) z‖ ≤ 2
  rw [hessianMatrix_parabola_con_fin2 z]; exact (l2OpNorm_diagonal_fin2_le 2 0).trans (by norm_num)

private lemma isTRQPFeasible_parabola_fin2_iff {Δ : ℝ} (hΔ : 0 < Δ)
    (hgc : ∇ (fun y : R2 ↦ (!₂[(y 0) ^ 2 - (y 1 - 1)] : R1) 0) (!₂[(0 : ℝ), 1]) = !₂[(0 : ℝ), -1])
    (q : R2) :
    IsTRQPFeasible (fun y : R2 ↦ !₂[(y 0) ^ 2 - (y 1 - 1)]) (!₂[(0 : ℝ), 1]) Δ q ↔
      q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ Δ := by
  rw [isTRQPFeasible_iff, isQPSubproblemFeasible_iff, linfVecNorm_le_iff]
  constructor
  · rintro ⟨⟨heq, hnn⟩, _, hbox⟩
    have hq1 : q 1 = 0 := by
      have h0 := heq 0; rw [hgc, EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [dotProduct, Fin.sum_univ_two] using h0
    exact ⟨hq1, by simpa using hnn 0, (abs_le.1 (hbox 0)).2⟩
  · rintro ⟨hq1, hq0_nn, hq0_le⟩
    refine ⟨⟨fun j ↦ ?_, fun i ↦ by fin_cases i <;> simp [hq0_nn, hq1]⟩, hΔ.le, fun i ↦ ?_⟩
    · rw [Subsingleton.elim j 0, hgc, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, hq1]
    · fin_cases i <;> dsimp
      · exact abs_le.2 ⟨by linarith, hq0_le⟩
      · simp [hq1, hΔ.le]

/-- Without positive semidefiniteness of `W₁`, `d = 0` need not solve `(TR-QP)` at a KKT
point: for `f y = -(y 1)`, `c y = !₂[(y 0) ^ 2 - (y 1 - 1)]`, `x = !₂[0, 1]`, `lam = !₂[1]`,
`mu = 0`, `X = closedBall 0 2`, and exact indefinite Lagrangian Hessian
`W₁ = scaledLagrangianHessian f c x 1 lam = diag(-2, 0)`, `x` is a feasible MFCQ KKT point
satisfying `HasNCOAssumptions f c X 2`, yet for every `Δ > 0`, `d = 0` is not `(TR-QP)`-optimal,
and every `(TR-QP)`-optimal step `d` satisfies `Δ ^ 2 ≤ Δm_f`, `Δf = 0`,
`0 < ncoInfeasibility c (x + d)`, and fails `funnelOptimalityAccepted` for all `σ > 0`, `δ > 0`,
`β ∈ (0, 1)`, `τ > 0`. -/
theorem exists_lemma5_kkt_indefinite_stalls_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -(y 1)
    let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ !₂[(y 0) ^ 2 - (y 1 - 1)]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
    let lam : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    let mu : EuclideanSpace ℝ (Fin 2) := 0
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := scaledLagrangianHessian f c x 1 lam
    HasNCOAssumptions f c X 2 ∧ x ∈ X ∧ IsNCOMFCQ c x ∧ IsNCOKKT f c x lam mu ∧
      W₁ = Matrix.diagonal ![(-2 : ℝ), 0] ∧ ‖W₁‖ ≤ 2 ∧
      ∀ Δ > 0,
        let d₀ : EuclideanSpace ℝ (Fin 2) := !₂[Δ, 0]
        IsTRQPFeasible c x Δ d₀ ∧ qpObj W₁ (∇ f x).ofLp d₀.ofLp = -Δ ^ 2 ∧
          qpObj W₁ (∇ f x).ofLp d₀.ofLp < qpObj W₁ (∇ f x).ofLp 0 ∧
          IsTRQPPrimalOpt f c W₁ x Δ d₀ ∧ ¬ IsTRQPPrimalOpt f c W₁ x Δ 0 ∧
          ∀ d, IsTRQPPrimalOpt f c W₁ x Δ d →
            Δ ^ 2 ≤ funnelPredObjRed f W₁ x d ∧ funnelActualObjRed f x d = 0 ∧
              (∀ σ > 0, funnelActualObjRed f x d < σ * funnelPredObjRed f W₁ x d) ∧
              (∀ δ > 0, funnelSwitching δ (funnelPredObjRed f W₁ x d)
                (funnelViolation (fun j y ↦ c y j) x)) ∧
              0 < ncoInfeasibility c (x + d) ∧
              ∀ (σ δ β τ : ℝ), 0 < σ → 0 < δ → β ∈ Set.Ioo (0 : ℝ) 1 → 0 < τ →
                ¬ funnelOptimalityAccepted β δ σ τ (funnelViolation (fun j y ↦ c y j) x)
                  (funnelViolation (fun j y ↦ c y j) (x + d))
                  (funnelPredObjRed f W₁ x d) (funnelActualObjRed f x d) := by
  intro f c x lam mu X W₁
  have hx_mem : x ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
  have hgrad_f : ∇ f x = !₂[(0 : ℝ), -1] := grad_neg_y1_fin2 x
  have hc0 : (fun y : R2 ↦ c y 0) = fun z ↦ (z 0) ^ 2 - (z 1 - 1) := by ext z; simp [c]
  have hgrad_c : ∇ (fun y : R2 ↦ c y 0) x = !₂[(0 : ℝ), -1] := by
    refine (hasGradientAt_iff_hasFDerivAt.2
      ((hc0 ▸ hasFDerivAt_parabola_con_fin2 x).congr_fderiv ?_)).gradient
    ext v; simp [proj2, x, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  have hfeas : IsNCOFeasible c x := (isNCOFeasible_iff c x).2
    ⟨by ext j; rw [Subsingleton.elim j 0]; simp [c, x], fun i ↦ by fin_cases i <;> norm_num [x]⟩
  have hmfcq : IsNCOMFCQ c x := (isNCOMFCQ_iff c x).2
    ⟨hfeas, Fintype.linearIndependent_iff.2 fun a ha j ↦ by
       rw [Subsingleton.elim j 0]
       have h1 := congr_arg (fun v : R2 ↦ v 1) ha
       simp only [Fin.sum_univ_one, hgrad_c, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
         Matrix.cons_val_fin_one, PiLp.zero_apply] at h1; linarith,
     !₂[(1 : ℝ), 0], fun j ↦ by rw [Subsingleton.elim j 0, hgrad_c,
       EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two],
     fun i hi ↦ by
       fin_cases i
       · exact zero_lt_one
       · norm_num [x] at hi⟩
  have hkkt : IsNCOKKT f c x lam mu := (isNCOKKT_iff f c x lam mu).2
    ⟨by rw [scaledLagrangianGrad_def, Fin.sum_univ_one, hgrad_f, hgrad_c]
        ext i; fin_cases i <;> simp [lam, mu],
     hfeas.1, hfeas.2, fun _ ↦ le_rfl, by ext i; simp [mu]⟩
  have hW_eq : W₁ = Matrix.diagonal ![(-2 : ℝ), 0] := by
    dsimp only [W₁]
    rw [scaledLagrangianHessian_def, hessianMatrix_neg_y1_fin2 x, smul_zero, zero_sub,
      Fin.sum_univ_one, hc0, hessianMatrix_parabola_con_fin2 x]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam]
  refine ⟨hasNCOAssumptions_parabola_fin2, hx_mem, hmfcq, hkkt, hW_eq,
    hW_eq ▸ (l2OpNorm_diagonal_fin2_le (-2) 0).trans (by norm_num), ?_⟩
  intro Δ hΔ
  dsimp only
  let d₀ : R2 := !₂[Δ, (0 : ℝ)]
  have hobj : ∀ q : R2, q 1 = 0 → qpObj W₁ (∇ f x).ofLp q.ofLp = -(q 0) ^ 2 := fun q hq1 ↦ by
    rw [qpObj_def, hW_eq, hgrad_f]; simp [dotProduct, mulVec, Fin.sum_univ_two, hq1]; ring
  have hd₀_feas : IsTRQPFeasible c x Δ d₀ :=
    (isTRQPFeasible_parabola_fin2_iff hΔ hgrad_c d₀).2 ⟨rfl, hΔ.le, le_rfl⟩
  have hd₀_obj : qpObj W₁ (∇ f x).ofLp d₀.ofLp = -Δ ^ 2 := by simpa [d₀] using hobj d₀ rfl
  have hd₀_lt : qpObj W₁ (∇ f x).ofLp d₀.ofLp < qpObj W₁ (∇ f x).ofLp 0 := by
    rw [hd₀_obj, qpObj_zero]; nlinarith
  have hd₀_opt : IsTRQPPrimalOpt f c W₁ x Δ d₀ := ⟨hd₀_feas, fun q hq ↦ by
    obtain ⟨hq1, _, hq0_le⟩ := (isTRQPFeasible_parabola_fin2_iff hΔ hgrad_c q).1 hq
    rw [hd₀_obj, hobj q hq1]; nlinarith⟩
  refine ⟨hd₀_feas, hd₀_obj, hd₀_lt, hd₀_opt,
    fun h0 ↦ not_lt_of_ge (h0.le_of_feasible hd₀_feas) hd₀_lt, ?_⟩
  intro d hd_opt
  obtain ⟨hd1, _, _⟩ := (isTRQPFeasible_parabola_fin2_iff hΔ hgrad_c d).1 hd_opt.feasible
  have hd_le_d₀ := hd_opt.le_of_feasible hd₀_feas
  rw [hobj d hd1, hd₀_obj] at hd_le_d₀
  have hd_sq_ge : Δ ^ 2 ≤ d 0 ^ 2 := by linarith
  have hpred_eq : funnelPredObjRed f W₁ x d = d 0 ^ 2 := by
    rw [funnelPredObjRed_eq, hW_eq, hgrad_f, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mulVec, Fin.sum_univ_two, hd1]; ring
  have hact_eq : funnelActualObjRed f x d = 0 := by rw [funnelActualObjRed_apply]; simp [f, x, hd1]
  have hviol_x : funnelViolation (fun j y ↦ c y j) x = 0 := by simp [funnelViolation_apply, c, x]
  have hinf_pos : 0 < ncoInfeasibility c (x + d) := by
    rw [ncoInfeasibility_def, l1VecNorm_def, Fin.sum_univ_one]
    have hval : c (x + d) 0 = d 0 ^ 2 := by simp [c, x, hd1]
    rw [hval, abs_of_nonneg (sq_nonneg _)]; nlinarith
  have hpred_pos : 0 < funnelPredObjRed f W₁ x d := by rw [hpred_eq]; nlinarith
  refine ⟨hpred_eq ▸ hd_sq_ge, hact_eq, fun σ hσ ↦ by rw [hact_eq]; exact mul_pos hσ hpred_pos,
    fun δ _ ↦ by rw [funnelSwitching_iff, hviol_x]; simpa using hpred_pos.le, hinf_pos, ?_⟩
  intro σ δ β τ hσ _ _ _ hacc
  rw [funnelOptimalityAccepted_iff, hviol_x, hact_eq] at hacc
  rcases hacc.2 with ⟨_, harm⟩ | ⟨hnotsw, _⟩
  · linarith [mul_pos hσ hpred_pos]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hnotsw
    linarith

end Lemma4And5Errata

end Papers.arxiv_2409_09208
