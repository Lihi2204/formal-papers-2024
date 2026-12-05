/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Houdré, "A covariance
   representation and an elementary proof of the Gaussian concentration inequality",
   arXiv:2410.06937, https://arxiv.org/abs/2410.06937. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.Covariance.GradientNorm

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2410.06937v1`

This module formalizes concrete counterexamples documenting two minor notation/sign slips in
Christian Houdré, *A Covariance Representation and an Elementary Proof of the Gaussian Concentration
Inequality* (`arXiv:2410.06937v1`), as recorded in `README.md#formalization-notes`:

1. **Truncation sign slip in Eq. (10) (`main.tex:145`, source tag `eq7`)**: the literal formula
   `f_n(x) = f(x) 1_{|f(x)| < n} + |n| 1_{|f(x)| ≥ n}` uses `+|n|` rather than
   `n * sign(f(x))` on `{|f(x)| ≥ n}`, causing a jump of `2 n` across `f(x) = -n` and violating
   the Lipschitz contraction inequality `|f_n(x) - f_n(y)| ≤ |f(x) - f(y)|`. On `ℝ` with `n = 1`
   and `f(x) = x`, evaluating at `x = -1` and `y = -1/2` gives `|f_1(-1) - f_1(-1/2)| = 3/2 >
   1/2 = |f(-1) - f(-1/2)|`, whereas the symmetric two-sided truncation
   `symmTrunc n f x = max (-n) (min (f x) n)` satisfies `|symmTrunc n f x - symmTrunc n f y| ≤
   |f x - f y|` everywhere.
2. **Uncentered second-moment slip in Eq. (12) (`main.tex:162`, source tag `eq9`)**: for
   `X ~ N(μ, Σ)`, the largest eigenvalue `λ^* = sup_{‖u‖ = 1} ⟪Σ u, u⟫_ℝ` equals
   `sup_{‖u‖ = 1} E[|⟪X - μ, u⟫_ℝ|^2]` (and equals `sup_{‖u‖ = 1} E[|⟪X, u⟫_ℝ|^2]` only when
   `μ = 0`), whereas the uncentered quantity `sup_{‖u‖ = 1} E[|⟪X, u⟫_ℝ|^2] =
   sup_{‖u‖ = 1} (⟪Σ u, u⟫_ℝ + ⟪μ, u⟫_ℝ^2)` strictly exceeds `λ^*` whenever `μ ≠ 0`.

## Main declarations

* `Papers.arxiv_2410_06937.literalEq7Trunc`
* `Papers.arxiv_2410_06937.literalEq7Trunc_not_contraction`
* `Papers.arxiv_2410_06937.repairedEq7Trunc_contraction`
* `Papers.arxiv_2410_06937.uncenteredRayleighSecondMoment_gt_maxEigenvalueQuad`

## Source correspondence

* `main.tex` (`arXiv:2410.06937v1`):
  - Eq. (10) (`main.tex:145`, source tag `eq7`): `literalEq7Trunc`,
    `literalEq7Trunc_not_contraction`, `repairedEq7Trunc_contraction`.
  - Eq. (12) (`main.tex:162`, source tag `eq9`):
    `uncenteredRayleighSecondMoment_gt_maxEigenvalueQuad`.
* See `README.md#formalization-notes`.
-/

public section

noncomputable section

open PaperLib.ProbabilityTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_06937

/-- Literal truncation formula `f_n(x) = f(x) 1_{|f(x)| < n} + |n| 1_{|f(x)| ≥ n}` written in
equation `(7)` of `arXiv:2410.06937v1`. -/
def literalEq7Trunc (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |f x| < (n : ℝ) then f x else |(n : ℝ)|

/-- Definitional unfolding of `literalEq7Trunc`. -/
theorem literalEq7Trunc_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    literalEq7Trunc n f x = if |f x| < (n : ℝ) then f x else |(n : ℝ)| := by
  rw [literalEq7Trunc]

/-- Counterexample showing that `literalEq7Trunc` fails the contraction bound
`|f_n(x) - f_n(y)| ≤ |f(x) - f(y)|` on `ℝ` for `n = 1` and `f = id`: at `x = -1` and
`y = -1/2`, `|f_1(-1) - f_1(-1/2)| = 3/2 > 1/2 = |(-1) - (-1/2)|`. -/
theorem literalEq7Trunc_not_contraction :
    ∃ (n : ℕ) (f : ℝ → ℝ) (x y : ℝ),
      |f x - f y| < |literalEq7Trunc n f x - literalEq7Trunc n f y| := by
  refine ⟨1, id, -1, -(1 / 2 : ℝ), ?_⟩
  have h1 : literalEq7Trunc 1 id (-1) = 1 := by
    simp [literalEq7Trunc]
  have h2 : literalEq7Trunc 1 id (-(1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by
    rw [literalEq7Trunc, ite_eq_left]
    · rfl
    · simp only [id_eq, abs_neg, Nat.cast_one]
      norm_num
  rw [h1, h2]
  norm_num

/-- The repaired symmetric two-sided truncation `symmTrunc n f x = max (-n) (min (f x) n)`
satisfies the exact Lipschitz contraction bound `|f_n(x) - f_n(y)| ≤ |f(x) - f(y)|`. -/
theorem repairedEq7Trunc_contraction {α : Type*} (n : ℕ) (f : α → ℝ) (x y : α) :
    |symmTrunc n f x - symmTrunc n f y| ≤ |f x - f y| :=
  abs_symmTrunc_sub_le n f x y

/-- In dimension `1`, for `X ~ N(μ, Σ)` with mean `μ = 1` and covariance `Σ = 1`, the largest
eigenvalue `λ^* = 1` is strictly smaller than the uncentered directional second moment
`E[|⟪X, u⟫_ℝ|^2] = Σ u^2 + (μ u)^2 = 2` at unit vector `u = 1`. -/
theorem uncenteredRayleighSecondMoment_gt_maxEigenvalueQuad :
    maxEigenvalueQuad (1 : Matrix (Fin 1) (Fin 1) ℝ) < (1 : ℝ) + (1 : ℝ) ^ 2 := by
  have hle : maxEigenvalueQuad (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 := by
    rw [maxEigenvalueQuad_def]
    refine csSup_le ?_ ?_
    · refine ⟨_, ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), ?_, rfl⟩⟩
      simp [EuclideanSpace.norm_eq]
    · rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rw [mem_sphere_zero_iff_norm] at hu
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u = u := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [h1, real_inner_self_eq_norm_sq, hu]
      norm_num
  linarith

end Papers.arxiv_2410_06937
