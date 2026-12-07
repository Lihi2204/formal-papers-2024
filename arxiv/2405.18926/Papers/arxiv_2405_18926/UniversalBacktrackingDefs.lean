module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.RootNewton

/-!
# Universal Stepsize Backtracking Definitions and Inner Loop

Universal stepsize backtracking procedure (`UN`), acceptance predicate `unAccepts`, inner-loop
termination `unInnerSteps`, coupled iterate sequences `unSeq` / `unSigmaSeq`, and universal
smoothness parameter definitions `universalParamAt` / `universalParam` on
`EuclideanSpace ℝ (Fin d)` (`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.unTheta`, `Papers.arxiv_2405_18926.unStepsize`,
  `Papers.arxiv_2405_18926.unCandidate`, `Papers.arxiv_2405_18926.unAccepts`,
  `Papers.arxiv_2405_18926.unInnerSteps`, `Papers.arxiv_2405_18926.unStepPair`,
  `Papers.arxiv_2405_18926.unRun`, `Papers.arxiv_2405_18926.unSeq`,
  `Papers.arxiv_2405_18926.unSigmaSeq`, `Papers.arxiv_2405_18926.unStepCount`,
  `Papers.arxiv_2405_18926.unTotalCalls`, `Papers.arxiv_2405_18926.universalParamAt`,
  `Papers.arxiv_2405_18926.universalParam`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Algorithm 2 (`\label{alg:un}`, lines 594–616) and Section 6 (`\label{sec:un}`, lines 622–642).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Candidate steps, acceptance condition, and inner-loop termination (`alg:un`) -/

section InnerLoop

variable {d : ℕ}

/-- Candidate regularization parameter `c ^ j * σ * ‖∇f(x)‖_x^{*β}` at inner-loop trial `j` of
universal backtracking. -/
noncomputable def unTheta (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  c ^ j * σ * localDualNorm f x (gradient f x) ^ β

lemma unTheta_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    unTheta f β c σ x j = c ^ j * σ * localDualNorm f x (gradient f x) ^ β := by
  unfold unTheta; rfl

@[simp]
lemma unTheta_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    unTheta f β c σ x 0 = σ * localDualNorm f x (gradient f x) ^ β := by simp [unTheta_def]

lemma unTheta_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    unTheta f β c σ x (j + 1) = c * unTheta f β c σ x j := by
  rw [unTheta_def, unTheta_def, pow_succ']; ring

/-- Nonnegativity of `unTheta` when `0 ≤ c` and `0 ≤ σ`. -/
theorem unTheta_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) {c σ : ℝ}
    (hc : 0 ≤ c) (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    0 ≤ unTheta f β c σ x j := by
  rw [unTheta_def]
  exact mul_nonneg (mul_nonneg (pow_nonneg hc j) hσ)
    (Real.rpow_nonneg (localDualNorm_nonneg f x (gradient f x)) β)

/-- Strict positivity of `unTheta` when `0 < c`, `0 < σ`, and `0 < ‖∇f(x)‖_x^*`. -/
theorem unTheta_pos {f : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ) {c σ : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) {x : EuclideanSpace ℝ (Fin d)}
    (hg : 0 < localDualNorm f x (gradient f x)) (j : ℕ) :
    0 < unTheta f β c σ x j := by
  rw [unTheta_def]
  exact mul_pos (mul_pos (pow_pos hc j) hσ) (Real.rpow_pos_of_pos hg β)

/-- Candidate damped-Newton stepsize `1 / (1 + unTheta f β c σ x j)` at inner-loop trial `j`. -/
noncomputable def unStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  1 / (1 + unTheta f β c σ x j)

lemma unStepsize_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    unStepsize f β c σ x j = 1 / (1 + unTheta f β c σ x j) := by unfold unStepsize; rfl

/-- Positivity `0 < unStepsize f β c σ x j` when `0 ≤ c` and `0 ≤ σ`. -/
theorem unStepsize_pos (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) {c σ : ℝ}
    (hc : 0 ≤ c) (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    0 < unStepsize f β c σ x j := by
  rw [unStepsize_def]; exact div_pos one_pos (by linarith [unTheta_nonneg f β hc hσ x j])

/-- Upper bound `unStepsize f β c σ x j ≤ 1` when `0 ≤ c` and `0 ≤ σ`. -/
theorem unStepsize_le_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) {c σ : ℝ}
    (hc : 0 ≤ c) (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    unStepsize f β c σ x j ≤ 1 := by
  rw [unStepsize_def]
  have hθ := unTheta_nonneg f β hc hσ x j
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- Candidate iterate `x - unStepsize f β c σ x j • newtonDir f x` at inner-loop trial `j`. -/
noncomputable def unCandidate (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  x - unStepsize f β c σ x j • newtonDir f x

lemma unCandidate_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    unCandidate f β c σ x j = x - unStepsize f β c σ x j • newtonDir f x := by
  unfold unCandidate; rfl

/-- At a stationary point `gradient f x = 0`, every candidate iterate equals `x`. -/
theorem unCandidate_of_gradient_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : gradient f x = 0) (β c σ : ℝ) (j : ℕ) :
    unCandidate f β c σ x j = x := by
  rw [unCandidate_def, newtonDir_def, hg, map_zero, smul_zero, sub_zero]

/-- Cross-multiplied inner-loop acceptance condition for regularization parameter `θ` at `x`:
`‖∇f(x - α • newtonDir f x)‖_x^{*2} ≤ 2 * α * θ * ⟪∇f(x - α • newtonDir f x), newtonDir f x⟫_ℝ`
with `α = 1 / (1 + θ)`. -/
def unAccepts (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : Prop :=
  localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 ≤
    2 * (1 / (1 + θ)) * θ * ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ

lemma unAccepts_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    unAccepts f x θ =
      (localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 ≤
        2 * (1 / (1 + θ)) * θ *
          ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ) := by
  unfold unAccepts; rfl

@[simp, grind =]
lemma unAccepts_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ} :
    unAccepts f x θ ↔
      localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 ≤
        2 * (1 / (1 + θ)) * θ *
          ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ := by
  rw [unAccepts_def]

/-- For `0 < θ`, `unAccepts f x θ` is equivalent to the quotient inner-product inequality
`‖∇f(x_next)‖_x^{*2} / (2 * α * θ) ≤ ⟪∇f(x_next), newtonDir f x⟫_ℝ`. -/
theorem unAccepts_iff_div_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {θ : ℝ} (hθ : 0 < θ) :
    unAccepts f x θ ↔
      localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 /
          (2 * (1 / (1 + θ)) * θ) ≤
        ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ := by
  have h1θ : 0 < 1 + θ := by linarith
  rw [unAccepts_iff, div_le_iff₀ (by positivity), mul_comm]

/-- At any stationary point `gradient f x = 0`, `unAccepts f x θ` holds for every `θ : ℝ`
(in particular at `θ = 0`). -/
theorem unAccepts_of_gradient_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : gradient f x = 0) (θ : ℝ) : unAccepts f x θ := by
  rw [unAccepts_iff, newtonDir_def, hg, map_zero, smul_zero, sub_zero, hg,
    localDualNorm_zero, inner_zero_left]
  norm_num

/-- Objective decrease guaranteed by an accepted parameter `0 < θ` under `HasPosDefHessian f`. -/
theorem HasPosDefHessian.dampedNewton_decrease_of_unAccepts
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ} (hθ : 0 < θ) (hacc : unAccepts f x θ) :
    localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 / (2 * θ) ≤
      f x - f (x - (1 / (1 + θ)) • newtonDir f x) := by
  have h1θ : 0 < 1 + θ := by linarith
  have hdiv := (unAccepts_iff_div_le hθ).mp hacc
  have h2αθ : 2 * (1 / (1 + θ)) * θ = 2 * 1 * (1 - 1 / (1 + θ)) := by field_simp [h1θ.ne']; ring
  rw [h2αθ] at hdiv
  simpa only [mul_one] using hf.dampedNewton_decrease_ge_div_two_theta x hθ one_pos hdiv

/-- Single-step local-dual-norm gradient bound from `unAccepts`: when `HasPosDefHessian f` and
`0 ≤ θ`, acceptance implies `‖∇f(x_next)‖_x^* ≤ 2 * (1 / (1 + θ)) * θ * ‖∇f(x)‖_x^*`. -/
theorem HasPosDefHessian.localDualNorm_dampedNewton_le_of_unAccepts
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ} (hθ : 0 ≤ θ) (hacc : unAccepts f x θ) :
    localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ≤
      2 * (1 / (1 + θ)) * θ * localDualNorm f x (gradient f x) := by
  let x_next := x - (1 / (1 + θ)) • newtonDir f x
  let u := localDualNorm f x (gradient f x_next)
  have hu_nn : 0 ≤ u := localDualNorm_nonneg f x (gradient f x_next)
  have h1θ : 0 < 1 + θ := by linarith
  have hcoeff_nn : 0 ≤ 2 * (1 / (1 + θ)) * θ := by positivity
  have hcs : ⟪gradient f x_next, newtonDir f x⟫_ℝ ≤ u * localDualNorm f x (gradient f x) := by
    simpa [hf.localNorm_newtonDir x] using
      hf.inner_le_localDualNorm_mul_localNorm x (gradient f x_next) (newtonDir f x)
  have hsq : u ^ 2 ≤ (2 * (1 / (1 + θ)) * θ * localDualNorm f x (gradient f x)) * u := by
    have hacc' := unAccepts_iff.mp hacc
    have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_nn
    dsimp only [u, x_next] at hmul ⊢; linarith
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · rw [show localDualNorm f x (gradient f x_next) = 0 from hu0.symm]
    exact mul_nonneg hcoeff_nn (localDualNorm_nonneg f x (gradient f x))
  · nlinarith

/-- Uniform factor-`2` gradient bound `‖∇f(x_next)‖_x^* ≤ 2 * ‖∇f(x)‖_x^*` for any accepted
parameter `0 ≤ θ`. -/
theorem HasPosDefHessian.localDualNorm_dampedNewton_le_two_mul_of_unAccepts
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ} (hθ : 0 ≤ θ) (hacc : unAccepts f x θ) :
    localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ≤
      2 * localDualNorm f x (gradient f x) := by
  have h1 := hf.localDualNorm_dampedNewton_le_of_unAccepts hθ hacc
  have hfrac : (1 / (1 + θ)) * θ ≤ 1 := by
    rw [one_div_mul_eq_div]; exact (div_le_one (by linarith)).mpr (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (localDualNorm_nonneg f x _))

/-- Under `IsLocalHolderSmoothQ f q M_q`, any `0 < θ` satisfying
`(9 * M_q) ^ (1 / (q - 1)) * ‖∇f(x)‖_x^{*((q - 2) / (q - 1))} ≤ θ` satisfies `unAccepts f x θ`. -/
theorem IsLocalHolderSmoothQ.unAccepts_of_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (x : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ : (9 * M_q) ^ (1 / (q - 1)) *
      localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)) ≤ θ) :
    unAccepts f x θ :=
  (unAccepts_iff_div_le hθ_pos).mpr (hf.inner_newtonDir_ge x hθ_pos hθ)

/-- Finite termination of the universal backtracking inner loop: if `f` satisfies
`IsLocalHolderSmoothQ f q M_q` for some `(q, M_q)`, `1 < c`, and `0 < σ`, then at every point `x`
there exists `j : ℕ` such that `unAccepts f x (unTheta f β c σ x j)`. -/
theorem IsLocalHolderSmoothQ.exists_unInnerSteps
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (β : ℝ) {c σ : ℝ} (hc : 1 < c) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ j : ℕ, unAccepts f x (unTheta f β c σ x j) := by
  rcases eq_or_lt_of_le (localDualNorm_nonneg f x (gradient f x)) with hg0 | hg_pos
  · exact ⟨0, unAccepts_of_gradient_eq_zero
      ((hf.hasPosDefHessian.localDualNorm_eq_zero_iff x).mp hg0.symm) _⟩
  · let base : ℝ := σ * localDualNorm f x (gradient f x) ^ β
    have hbase_pos : 0 < base := mul_pos hσ (Real.rpow_pos_of_pos hg_pos β)
    let target : ℝ :=
      max 1 ((9 * M_q) ^ (1 / (q - 1)) * localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)))
    obtain ⟨j, hj⟩ := exists_nat_gt ((target / base) / (c - 1))
    have hbern : 1 + (j : ℝ) * (c - 1) ≤ c ^ j := by
      simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c - 1) j
    have hpow_gt : target / base < c ^ j := by
      linarith [(div_lt_iff₀ (sub_pos.mpr hc)).mp hj]
    have hθ_ge : target ≤ unTheta f β c σ x j := by
      rw [unTheta_def, mul_assoc]; exact ((div_lt_iff₀ hbase_pos).mp hpow_gt).le
    have hθ_pos : 0 < unTheta f β c σ x j :=
      lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hθ_ge
    exact ⟨j, hf.unAccepts_of_ge x hθ_pos ((le_max_right _ _).trans hθ_ge)⟩

/-- Number of inner-loop backtracking increments `j_k` taken at `(x, σ)` before acceptance
(defaulting to `0` if no `j : ℕ` satisfies `unAccepts`). -/
noncomputable def unInnerSteps (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, unAccepts f x (unTheta f β c σ x j) then Nat.find h else 0

lemma unInnerSteps_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    unInnerSteps f β c σ x = by
      classical
      exact if h : ∃ j : ℕ, unAccepts f x (unTheta f β c σ x j) then Nat.find h else 0 := by
  unfold unInnerSteps; rfl

/-- Acceptance holds at `unInnerSteps f β c σ x` whenever an accepting index exists. -/
theorem unInnerSteps_spec {f : EuclideanSpace ℝ (Fin d) → ℝ} {β c σ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ∃ j : ℕ, unAccepts f x (unTheta f β c σ x j)) :
    unAccepts f x (unTheta f β c σ x (unInnerSteps f β c σ x)) := by
  classical
  rw [unInnerSteps_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

/-- Minimality of `unInnerSteps`: every index `i < unInnerSteps f β c σ x` fails `unAccepts`. -/
theorem unInnerSteps_min {f : EuclideanSpace ℝ (Fin d) → ℝ} {β c σ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : ℕ} (hi : i < unInnerSteps f β c σ x) :
    ¬ unAccepts f x (unTheta f β c σ x i) := by
  classical
  rw [unInnerSteps_def] at hi
  split_ifs at hi with h
  · exact Nat.find_min h hi
  · exact False.elim (Nat.not_lt_zero i hi)

/-- When trial `j = 0` already satisfies `unAccepts`, `unInnerSteps` returns `0`. -/
theorem unInnerSteps_eq_zero_of_unAccepts {f : EuclideanSpace ℝ (Fin d) → ℝ} {β c σ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h0 : unAccepts f x (unTheta f β c σ x 0)) :
    unInnerSteps f β c σ x = 0 := by
  by_contra hne; exact unInnerSteps_min (Nat.pos_of_ne_zero hne) h0

/-- Under `IsLocalHolderSmoothQ f q M_q`, `1 < c`, and `0 < σ`, `unInnerSteps` satisfies
`unAccepts`. -/
theorem IsLocalHolderSmoothQ.unAccepts_unInnerSteps
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (β : ℝ) {c σ : ℝ} (hc : 1 < c) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    unAccepts f x (unTheta f β c σ x (unInnerSteps f β c σ x)) :=
  unInnerSteps_spec (hf.exists_unInnerSteps β hc hσ x)

/-- Coupled one-step state transition `(x_k, σ_k) ↦ (x_{k+1}, σ_{k+1})` of universal backtracking,
updating `σ_{k+1} = c ^ ((j_k : ℤ) - 1) * σ_k`. -/
noncomputable def unStepPair (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ :=
  let j := unInnerSteps f β c p.2 p.1
  (unCandidate f β c p.2 p.1 j, c ^ ((j : ℤ) - 1) * p.2)

lemma unStepPair_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    unStepPair f β c p =
      let j := unInnerSteps f β c p.2 p.1
      (unCandidate f β c p.2 p.1 j, c ^ ((j : ℤ) - 1) * p.2) := by
  unfold unStepPair; rfl

/-- Coupled state trajectory `(x_k, σ_k)` generated by universal backtracking from `(x₀, σ₀)`. -/
noncomputable def unRun (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) : ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (x₀, σ₀)
  | k + 1 => unStepPair f β c (unRun f β c x₀ σ₀ k)

@[simp] lemma unRun_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) : unRun f β c x₀ σ₀ 0 = (x₀, σ₀) := by
  unfold unRun; rfl

@[simp] lemma unRun_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) :
    unRun f β c x₀ σ₀ (k + 1) = unStepPair f β c (unRun f β c x₀ σ₀ k) := by
  conv_lhs => unfold unRun

/-- Iterate sequence `x_k` generated by universal backtracking from `(x₀, σ₀)`. -/
noncomputable def unSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (unRun f β c x₀ σ₀ k).1

lemma unSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) :
    unSeq f β c x₀ σ₀ k = (unRun f β c x₀ σ₀ k).1 := by unfold unSeq; rfl

/-- Regularization-estimate sequence `σ_k` generated by universal backtracking from `(x₀, σ₀)`. -/
noncomputable def unSigmaSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) : ℝ :=
  (unRun f β c x₀ σ₀ k).2

lemma unSigmaSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) :
    unSigmaSeq f β c x₀ σ₀ k = (unRun f β c x₀ σ₀ k).2 := by unfold unSigmaSeq; rfl

/-- Number of inner-loop backtracking increments `j_k` performed at outer iteration `k`. -/
noncomputable def unStepCount (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) : ℕ :=
  unInnerSteps f β c (unSigmaSeq f β c x₀ σ₀ k) (unSeq f β c x₀ σ₀ k)

lemma unStepCount_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) :
    unStepCount f β c x₀ σ₀ k =
      unInnerSteps f β c (unSigmaSeq f β c x₀ σ₀ k) (unSeq f β c x₀ σ₀ k) := by
  unfold unStepCount; rfl

/-- Cumulative number of inner-loop candidate evaluations `∑_{k=0}^{K-1} (1 + j_k)` during the
first `K` outer iterations. -/
noncomputable def unTotalCalls (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, (1 + unStepCount f β c x₀ σ₀ k)

lemma unTotalCalls_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (K : ℕ) :
    unTotalCalls f β c x₀ σ₀ K = ∑ k ∈ Finset.range K, (1 + unStepCount f β c x₀ σ₀ k) := by
  unfold unTotalCalls; rfl

@[simp] lemma unTotalCalls_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) : unTotalCalls f β c x₀ σ₀ 0 = 0 := by
  simp [unTotalCalls_def]

@[simp] lemma unTotalCalls_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (K : ℕ) :
    unTotalCalls f β c x₀ σ₀ (K + 1) =
      unTotalCalls f β c x₀ σ₀ K + (1 + unStepCount f β c x₀ σ₀ K) := by
  rw [unTotalCalls_def, unTotalCalls_def, Finset.sum_range_succ]

@[simp] lemma unSeq_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) : unSeq f β c x₀ σ₀ 0 = x₀ := by simp [unSeq_def]

@[simp] lemma unSeq_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) :
    unSeq f β c x₀ σ₀ (k + 1) =
      unCandidate f β c (unSigmaSeq f β c x₀ σ₀ k) (unSeq f β c x₀ σ₀ k)
        (unStepCount f β c x₀ σ₀ k) := by
  rw [unSeq_def, unRun_succ, unStepPair_def, ← unSeq_def, ← unSigmaSeq_def, ← unStepCount_def]

@[simp] lemma unSigmaSeq_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) : unSigmaSeq f β c x₀ σ₀ 0 = σ₀ := by
  simp [unSigmaSeq_def]

@[simp] lemma unSigmaSeq_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (k : ℕ) :
    unSigmaSeq f β c x₀ σ₀ (k + 1) =
      c ^ ((unStepCount f β c x₀ σ₀ k : ℤ) - 1) * unSigmaSeq f β c x₀ σ₀ k := by
  rw [unSigmaSeq_def, unRun_succ, unStepPair_def, ← unSeq_def, ← unSigmaSeq_def, ← unStepCount_def]

/-- Positivity `0 < unSigmaSeq f β c x₀ σ₀ k` for all `k` whenever `0 < c` and `0 < σ₀`. -/
theorem unSigmaSeq_pos {f : EuclideanSpace ℝ (Fin d) → ℝ} {β c : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ} (hc : 0 < c) (hσ₀ : 0 < σ₀) (k : ℕ) :
    0 < unSigmaSeq f β c x₀ σ₀ k := by
  induction k with
  | zero => simpa using hσ₀
  | succ _ ih => rw [unSigmaSeq_succ]; exact mul_pos (zpow_pos hc _) ih

/-- Nonnegativity `0 ≤ unSigmaSeq f β c x₀ σ₀ k` for all `k` whenever `0 ≤ c` and `0 ≤ σ₀`. -/
theorem unSigmaSeq_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {β c : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ} (hc : 0 ≤ c) (hσ₀ : 0 ≤ σ₀) (k : ℕ) :
    0 ≤ unSigmaSeq f β c x₀ σ₀ k := by
  induction k with
  | zero => simpa using hσ₀
  | succ _ ih => rw [unSigmaSeq_succ]; exact mul_nonneg (zpow_nonneg hc _) ih

/-- Once `gradient f (unSeq f β c x₀ σ₀ t) = 0`, all subsequent iterates `unSeq ... k` (`t ≤ k`)
remain equal to `unSeq ... t`. -/
theorem unSeq_eq_of_gradient_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ} {β c : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ} {t k : ℕ}
    (hg : gradient f (unSeq f β c x₀ σ₀ t) = 0) (htk : t ≤ k) :
    unSeq f β c x₀ σ₀ k = unSeq f β c x₀ σ₀ t := by
  induction k with
  | zero => have ht0 := Nat.eq_zero_of_le_zero htk; subst ht0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le htk with rfl | hlt
    · rfl
    · rw [unSeq_succ, ih (Nat.le_of_lt_succ hlt), unCandidate_of_gradient_eq_zero hg]

/-- Consecutive local-dual-norm gradient bound along `unSeq` under `IsLocalHolderSmoothQ` and
`HasBoundedHessianChange`: `g_{k+1} ≤ (2 / √γ) * g_k` at every step `k`. -/
theorem IsLocalHolderSmoothQ.localDualNorm_unSeq_succ_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q β c σ₀ γ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ)
    (hc : 1 < c) (hσ₀ : 0 < σ₀) (k : ℕ) :
    localDualNorm f (unSeq f β c x₀ σ₀ (k + 1))
        (gradient f (unSeq f β c x₀ σ₀ (k + 1))) ≤
      (2 / Real.sqrt γ) *
        localDualNorm f (unSeq f β c x₀ σ₀ k) (gradient f (unSeq f β c x₀ σ₀ k)) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hσ_pos : 0 < unSigmaSeq f β c x₀ σ₀ k := unSigmaSeq_pos hc_pos hσ₀ k
  have hacc := hf.unAccepts_unInnerSteps β hc hσ_pos (unSeq f β c x₀ σ₀ k)
  have hθ_nn := unTheta_nonneg f β hc_pos.le hσ_pos.le (unSeq f β c x₀ σ₀ k)
    (unStepCount f β c x₀ σ₀ k)
  have h2 : localDualNorm f (unSeq f β c x₀ σ₀ k)
      (gradient f (unSeq f β c x₀ σ₀ (k + 1))) ≤
      2 * localDualNorm f (unSeq f β c x₀ σ₀ k) (gradient f (unSeq f β c x₀ σ₀ k)) := by
    rw [unSeq_succ, unCandidate_def, unStepsize_def, unStepCount_def]
    exact hf.hasPosDefHessian.localDualNorm_dampedNewton_le_two_mul_of_unAccepts hθ_nn hacc
  have hchange := hγ.sqrt_mul_localDualNorm_le k
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr hγ.pos)).mpr (hchange.trans h2)

end InnerLoop

/-! ### Universal smoothness parameter and Lemma 7 (`le:universal`) -/

section UniversalParameter

variable {d : ℕ}

/-- Single-parameter universal smoothness ratio
`(9 * M_q) ^ (1 / (q - 1)) * ‖∇f(x)‖_x^{*((q - 2) / (q - 1) - β)}` at point `x`. -/
noncomputable def universalParamAt (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (9 * M_q) ^ (1 / (q - 1)) * localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1) - β)

lemma universalParamAt_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    universalParamAt f q M_q β x =
      (9 * M_q) ^ (1 / (q - 1)) *
        localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1) - β) := by
  unfold universalParamAt; rfl

/-- Nonnegativity of `universalParamAt` when `0 ≤ M_q`. -/
theorem universalParamAt_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) {M_q : ℝ}
    (hM : 0 ≤ M_q) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ universalParamAt f q M_q β x := by
  rw [universalParamAt_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (localDualNorm_nonneg f x (gradient f x)) _)

/-- Strict positivity of `universalParamAt` when `0 < M_q` and `0 < ‖∇f(x)‖_x^*`. -/
theorem universalParamAt_pos {f : EuclideanSpace ℝ (Fin d) → ℝ} (q : ℝ) {M_q : ℝ}
    (hM : 0 < M_q) (β : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hg : 0 < localDualNorm f x (gradient f x)) :
    0 < universalParamAt f q M_q β x := by
  rw [universalParamAt_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hg _)

/-- Product identity `universalParamAt f q M_q β x * ‖∇f(x)‖_x^{*β} = rnTheta f q M_q x` when
`0 < ‖∇f(x)‖_x^*`. -/
theorem universalParamAt_mul_rpow {f : EuclideanSpace ℝ (Fin d) → ℝ} (q M_q β : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hg : 0 < localDualNorm f x (gradient f x)) :
    universalParamAt f q M_q β x * localDualNorm f x (gradient f x) ^ β = rnTheta f q M_q x := by
  rw [universalParamAt_def, rnTheta_def, mul_assoc, ← Real.rpow_add hg, sub_add_cancel]

/-- Universal smoothness parameter `⨅ i, universalParamAt f (q i) (M i) β x` over an arbitrary
indexed family of smoothness parameterizations `(q i, M i)`. -/
noncomputable def universalParam {ι : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (q M : ι → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ i : ι, universalParamAt f (q i) (M i) β x

lemma universalParam_def {ι : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (q M : ι → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    universalParam f q M β x = ⨅ i : ι, universalParamAt f (q i) (M i) β x := by
  unfold universalParam; rfl

/-- Nonnegativity of `universalParam` when `0 ≤ M i` for all `i`. -/
theorem universalParam_nonneg {ι : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ι → ℝ) {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ universalParam f q M β x := by
  rw [universalParam_def]; exact Real.iInf_nonneg fun i ↦ universalParamAt_nonneg f (q i) (hM i) β x

/-- Specialization bound `universalParam f q M β x ≤ universalParamAt f (q i) (M i) β x` when
`0 ≤ M j` for all `j`. -/
theorem universalParam_le {ι : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ι → ℝ) {M : ι → ℝ} (hM : ∀ j, 0 ≤ M j) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : ι) :
    universalParam f q M β x ≤ universalParamAt f (q i) (M i) β x := by
  rw [universalParam_def]
  refine ciInf_le ⟨0, ?_⟩ i
  rintro _ ⟨j, rfl⟩; exact universalParamAt_nonneg f (q j) (hM j) β x


end UniversalParameter

end Papers.arxiv_2405_18926
