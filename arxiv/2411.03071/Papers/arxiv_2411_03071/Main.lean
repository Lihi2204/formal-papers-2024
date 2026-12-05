module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Multi-dimensional Approximate
   Counting", arXiv:2411.03071, https://arxiv.org/abs/2411.03071. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03071.LowerBound
public import Papers.arxiv_2411_03071.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Theorem: Optimal Space Complexity of Multi-dimensional Approximate Counting

This module packages **Theorem 1 (`thm:main`)** of Dingyu Wang, *Multi-dimensional Approximate
Counting* (`arXiv:2411.03071`), together with concrete intended-domain joint non-vacuity witnesses:

* **Upper bound**: for all `n ≥ 2`, `d ≥ 1`, and `σ ∈ (0, 1/3)`, there exists an
  `(n, d, σ)`-counter with space complexity `log₂ |Ω| ≤ log₂ log₂ n + C d log₂(σ⁻¹)` (explicit
  universal constant `C = 20`).
* **Lower bound** (repaired with sublinear regime hypothesis `d σ⁻¹ ≤ n^(2/3)` matching
  `n / (d σ⁻¹) ≥ n^(1/3)` in `main.tex:508`, paired with compiling counterexamples to the
  unconditioned statement in `LowerBound.lean`): for all `n ≥ e²`, `d ≥ 1`, and `σ ∈ (0, 1/16)`
  with `d σ⁻¹ ≤ n^(2/3)`, every `(n, d, σ)`-counter with state space `Ω` satisfies
  `log₂ |Ω| ≥ log₂ log₂ n + c d log₂(σ⁻¹)` (explicit universal constant `c = 1 / 32`).

## Main results

* `Papers.arxiv_2411_03071.theorem_main_upper_bound`: Theorem 1 (Upper bound).
* `Papers.arxiv_2411_03071.theorem_main_lower_bound`: Theorem 1 (Lower bound, repaired).
* `Papers.arxiv_2411_03071.theorem_main`: combined Theorem 1 (`thm:main`).
* `Papers.arxiv_2411_03071.main_hypotheses_nonvacuous`: concrete intended-domain witness
  (`n = 1000`, `d = 2`, `σ = 1 / 20`) jointly inhabiting both the upper-bound and repaired
  lower-bound hypotheses and an explicit `(n, d, σ)`-counter.
-/

public section

namespace Papers.arxiv_2411_03071

/-- **Theorem 1, Upper bound (`thm:main`, `main.tex:123-124`)**: there exists a universal constant
`C > 0` such that for all `n ≥ 2`, `d ≥ 1`, and `σ ∈ (0, 1/3)`, there exists an `(n, d, σ)`-counter
with state space `Ω` satisfying `log₂ |Ω| ≤ log₂ log₂ n + C d log₂(σ⁻¹)`. -/
theorem theorem_main_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d : ℕ} {σ : ℝ}, 2 ≤ n → 1 ≤ d → 0 < σ → σ < 1 / 3 →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (alg : EuclideanCounter d Ω),
          alg.IsCounter n σ ∧
          Real.logb 2 (Fintype.card Ω : ℝ) ≤
            Real.logb 2 (Real.logb 2 (n : ℝ)) + C * (d : ℝ) * Real.logb 2 σ⁻¹ :=
  ⟨20, by norm_num, fun hn hd hσ0 hσ3 ↦ corollary_upper_bound hn hd hσ0 hσ3⟩

/-- **Theorem 1, Lower bound (`thm:main`, `main.tex:125-126`, repaired)**: there exists a universal
constant `c > 0` such that for all `n ≥ e²`, `d ≥ 1`, and `σ ∈ (0, 1/16)` in the sublinear regime
`d σ⁻¹ ≤ n^(2/3)`, every `(n, d, σ)`-counter with state space `Ω` satisfies
`log₂ |Ω| ≥ log₂ log₂ n + c d log₂(σ⁻¹)`.
(Without an upper bound relating `d σ⁻¹` to `n`, the claim is refuted by
`lower_bound_bits_counterexample_small_sigma` and `lower_bound_bits_counterexample_large_dim`.) -/
theorem theorem_main_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n d : ℕ} {σ : ℝ} {Ω : Type*} [Fintype Ω] (alg : EuclideanCounter d Ω),
        Real.exp 2 ≤ (n : ℝ) → 1 ≤ d → 0 < σ → σ < 1 / 16 →
        (d : ℝ) * σ⁻¹ ≤ (n : ℝ) ^ (2 / 3 : ℝ) → alg.IsCounter n σ →
        Real.logb 2 (Real.logb 2 (n : ℝ)) + c * (d : ℝ) * Real.logb 2 σ⁻¹ ≤
          Real.logb 2 (Fintype.card Ω : ℝ) :=
  ⟨1 / 32, by norm_num, fun _ hn hd hσ0 hσ16 hreg hC ↦
    lower_bound_bits hn hd hσ0 hσ16 hreg hC⟩

/-- **Theorem 1 (`thm:main`, `main.tex:120-128`)**: matching optimal space upper and (repaired
sublinear-regime) lower bounds `log₂ log₂ n + Θ(d log₂(σ⁻¹))` for Euclidean `d`-dimensional
approximate counting. -/
theorem theorem_main :
    (∃ C : ℝ, 0 < C ∧
      ∀ {n d : ℕ} {σ : ℝ}, 2 ≤ n → 1 ≤ d → 0 < σ → σ < 1 / 3 →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (alg : EuclideanCounter d Ω),
          alg.IsCounter n σ ∧
          Real.logb 2 (Fintype.card Ω : ℝ) ≤
            Real.logb 2 (Real.logb 2 (n : ℝ)) + C * (d : ℝ) * Real.logb 2 σ⁻¹) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ {n d : ℕ} {σ : ℝ} {Ω : Type*} [Fintype Ω] (alg : EuclideanCounter d Ω),
        Real.exp 2 ≤ (n : ℝ) → 1 ≤ d → 0 < σ → σ < 1 / 16 →
        (d : ℝ) * σ⁻¹ ≤ (n : ℝ) ^ (2 / 3 : ℝ) → alg.IsCounter n σ →
        Real.logb 2 (Real.logb 2 (n : ℝ)) + c * (d : ℝ) * Real.logb 2 σ⁻¹ ≤
          Real.logb 2 (Fintype.card Ω : ℝ)) :=
  ⟨theorem_main_upper_bound, theorem_main_lower_bound⟩

/-- Intended-domain joint non-vacuity witness (`n = 1000`, `d = 2`, `σ = 1/20`) satisfying all
hypotheses of both parts of `theorem_main` simultaneously, with an explicit `(n, d, σ)`-counter. -/
theorem main_hypotheses_nonvacuous :
    ∃ (n d : ℕ) (σ : ℝ) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (alg : EuclideanCounter d Ω),
      2 ≤ n ∧ Real.exp 2 ≤ (n : ℝ) ∧ 2 ≤ d ∧ 0 < σ ∧ σ < 1 / 16 ∧
      (d : ℝ) * σ⁻¹ ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧ alg.IsCounter n σ := by
  have hexp : Real.exp 2 ≤ (1000 : ℝ) := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hreg : ((2 : ℕ) : ℝ) * (1 / 20 : ℝ)⁻¹ ≤ ((1000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    have h1000 : ((1000 : ℕ) : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h1000, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  obtain ⟨Ω, hF, hN, alg, hC, _⟩ :=
    corollary_upper_bound (n := 1000) (d := 2) (σ := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1000, 2, 1 / 20, Ω, hF, hN, alg, by norm_num, hexp, by norm_num,
    by norm_num, by norm_num, hreg, hC⟩

end Papers.arxiv_2411_03071
