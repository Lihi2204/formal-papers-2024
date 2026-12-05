module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "A Third Order Dynamical System for Mixed Variational Inequalities",
arXiv:2406.19345 (v1), https://arxiv.org/abs/2406.19345. Original paper copyright (c) 2024 Oday
Hazaimah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2406_19345.IterativeMethods

/-!
# Discrete Convergence Analysis of Inertial Proximal Algorithm 1

Formalization of the discrete convergence analysis in `main.tex`
(`arXiv:2406.19345v1`, Section 3.2, lines 361–445):

1. **Lyapunov-type norm-square descent inequality** (Theorem 5, Eq. (11)):
   `inner_implicitBackwardNumerator_eq`, `algorithm1_lyapunov_descent`,
   `algorithm1_norm_sub_sq_le_div`, and `paper_lyapunov_descent_counterexample` refuting the
   un-doubled $\beta h$ / $\gamma h^2$ coefficients in Eq. (11).
2. **Counterexamples to convergence under monotonicity alone** (Theorem 6, lines 409–445):
   `algorithm1_divergent_counterexample` constructs an explicit real root
   $r_* \in (-2, -1)$ of $r^3 + r^2 - r + 1 = 0$ such that $x_n = r_*^n$ solves
   `IsAlgorithm1VariationalStep` for monotone $T = 0$, regularizer $\varphi = 0$, and
   $\alpha = \beta = \gamma = h = \lambda = \varrho = 1$ while $\|x_n\| \to +\infty$;
   `algorithm1_fixedPoint_divergent_counterexample` establishes the analogous exponentially
   divergent trajectory for `IsAlgorithm1FixedPointStep` and `IsImplicitResolventStep` via a root
   of $3r^3 + 3r^2 - r + 1 = 0$ in $(-2, -1)$.
3. **Asymptotic consistency of cluster points and strong convergence under strong monotonicity**:
   `algorithm1_subseq_limit_isMVISolution`, `algorithm1_limit_isMVISolution`,
   `algorithm1_norm_sub_le_of_isStronglyMonotoneOperator`, and
   `algorithm1_tendsto_of_isStronglyMonotoneOperator`.

## Main declarations

- `Papers.arxiv_2406_19345.inner_implicitBackwardNumerator_eq`,
  `Papers.arxiv_2406_19345.algorithm1_lyapunov_descent`,
  `Papers.arxiv_2406_19345.algorithm1_norm_sub_sq_le_div`,
  `Papers.arxiv_2406_19345.paper_lyapunov_descent_counterexample`
- `Papers.arxiv_2406_19345.algorithm1_divergent_counterexample`,
  `Papers.arxiv_2406_19345.algorithm1_fixedPoint_divergent_counterexample`
- `Papers.arxiv_2406_19345.algorithm1_subseq_limit_isMVISolution`,
  `Papers.arxiv_2406_19345.algorithm1_limit_isMVISolution`,
  `Papers.arxiv_2406_19345.algorithm1_norm_sub_le_of_isStronglyMonotoneOperator`,
  `Papers.arxiv_2406_19345.algorithm1_tendsto_of_isStronglyMonotoneOperator`

## Source correspondence

Read against `main.tex` (`arXiv:2406.19345v1`, Section 3.2,
lines 361–445):

- Theorem 5, Eq. (11) (lines 361–407):
  `inner_implicitBackwardNumerator_eq`, `algorithm1_lyapunov_descent`,
  `paper_lyapunov_descent_counterexample`.
- Theorem 6 (lines 409–445): `algorithm1_norm_sub_sq_le_div`,
  `algorithm1_divergent_counterexample`, `algorithm1_fixedPoint_divergent_counterexample`,
  `algorithm1_subseq_limit_isMVISolution`, `algorithm1_limit_isMVISolution`,
  `algorithm1_norm_sub_le_of_isStronglyMonotoneOperator`,
  `algorithm1_tendsto_of_isStronglyMonotoneOperator`.

See `README.md` (`## Formalization Notes`) for detailed discrepancy notes and counterexample
summaries.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_19345

/-! ### 1. Lyapunov-Type Descent Inequality -/

section DiscreteDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma two_real_inner_eq_norm_add_sq_sub (u w : H) :
    2 * ⟪u, w⟫_ℝ = ‖u + w‖ ^ 2 - ‖u‖ ^ 2 - ‖w‖ ^ 2 := by
  rw [norm_add_sq_real]
  ring

private lemma two_real_inner_le_norm_sq_add (u w : H) :
    2 * ⟪u, w⟫_ℝ ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := norm_sub_sq_real u w
  linarith [sq_nonneg ‖u - w‖]

/-- Inner-product decomposition of `implicitBackwardNumerator` into third-order central,
second-order central, and first-order backward difference pairings. -/
theorem inner_implicitBackwardNumerator_eq (α β γ h : ℝ) (x : ℕ → H) (n : ℕ) (w : H) :
    ⟪implicitBackwardNumerator α β γ h x n, w⟫_ℝ =
      α * ⟪x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2), w⟫_ℝ +
        β * h * (2 * ⟪x (n + 1) - (2 : ℝ) • x n + x (n - 1), w⟫_ℝ) +
        γ * h ^ 2 * (2 * ⟪x n - x (n - 1), w⟫_ℝ) := by
  rw [implicitBackwardNumerator_eq_sum, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- **One-step norm-square descent inequality for the inertial variational proximal update**:
if $x^*$ solves the mixed variational inequality for monotone $T$ and $\varphi$, and $(x_k)$
satisfies `IsAlgorithm1VariationalStep` at index $n$ with $\beta \ge 0$, $h > 0$, and
$\varrho = \lambda > 0$, then
$(\alpha - 2\beta h + 2\gamma h^2)\|x^* - x_{n+2}\|^2 \le
\alpha \|x^* - 2 x_{n+1} + 2 x_{n-1} - x_{n-2}\|^2 -
\alpha \|x_{n+2} - 2 x_{n+1} + 2 x_{n-1} - x_{n-2}\|^2 +
2\beta h \|x_{n+1} - 2 x_n + x_{n-1}\|^2 +
2\gamma h^2 \|x_n - x_{n-1} + x^* - x_{n+2}\|^2 -
2\gamma h^2 \|x_n - x_{n-1}\|^2$. -/
theorem algorithm1_lyapunov_descent {T : H → H} {φ : H → EReal} {xStar : H}
    (hmono : IsMonotoneOperator T) (hsol : IsMVISolution T φ xStar)
    {α β γ h lam : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hlam : 0 < lam)
    {x : ℕ → H} {n : ℕ} (hstep : IsAlgorithm1VariationalStep T φ α β γ h lam lam x n) :
    (α - 2 * β * h + 2 * γ * h ^ 2) * ‖xStar - x (n + 2)‖ ^ 2 ≤
      α * ‖xStar - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)‖ ^ 2 -
        α * ‖x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)‖ ^ 2 +
        2 * β * h * ‖x (n + 1) - (2 : ℝ) • x n + x (n - 1)‖ ^ 2 +
        2 * γ * h ^ 2 * ‖x n - x (n - 1) + xStar - x (n + 2)‖ ^ 2 -
        2 * γ * h ^ 2 * ‖x n - x (n - 1)‖ ^ 2 := by
  obtain ⟨_, htop_n, hall⟩ := hstep
  have h1 := hsol.inner_smul_add_mul_sub_nonneg hmono htop_n hlam.le
  have h2 := hall xStar hsol.ne_top
  rw [inner_add_left] at h2
  have hneg_inner :
      ⟪lam • T (x (n + 2)), x (n + 2) - xStar⟫_ℝ =
        -⟪lam • T (x (n + 2)), xStar - x (n + 2)⟫_ℝ := by
    rw [show x (n + 2) - xStar = -(xStar - x (n + 2)) by abel, inner_neg_right]
  have hscaled :
      0 ≤ ⟪((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n, xStar - x (n + 2)⟫_ℝ := by
    linarith
  rw [real_inner_smul_left] at hscaled
  have hpos_step : 0 < (2 * h ^ 3)⁻¹ := by positivity
  have hnum_nonneg : 0 ≤ ⟪implicitBackwardNumerator α β γ h x n, xStar - x (n + 2)⟫_ℝ :=
    nonneg_of_mul_nonneg_right hscaled hpos_step
  set u := x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)
  set v := x (n + 1) - (2 : ℝ) • x n + x (n - 1)
  set d := x n - x (n - 1)
  set w := xStar - x (n + 2)
  have huw : u + w = xStar - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2) := by
    simp only [u, w]
    abel
  have hdw : d + w = x n - x (n - 1) + xStar - x (n + 2) := by
    simp only [d, w]
    abel
  have hexp :
      0 ≤ α * (‖u + w‖ ^ 2 - ‖u‖ ^ 2 - ‖w‖ ^ 2) +
        2 * β * h * (2 * ⟪v, w⟫_ℝ) +
        2 * γ * h ^ 2 * (‖d + w‖ ^ 2 - ‖d‖ ^ 2 - ‖w‖ ^ 2) := by
    have hmul2 : 0 ≤ 2 * ⟪implicitBackwardNumerator α β γ h x n, w⟫_ℝ := by linarith
    rw [inner_implicitBackwardNumerator_eq] at hmul2
    have hmul2' :
        0 ≤ α * (2 * ⟪u, w⟫_ℝ) + 2 * β * h * (2 * ⟪v, w⟫_ℝ) +
          2 * γ * h ^ 2 * (2 * ⟪d, w⟫_ℝ) := by
      dsimp [u, v, d]
      linarith
    rw [two_real_inner_eq_norm_add_sq_sub u w, two_real_inner_eq_norm_add_sq_sub d w] at hmul2'
    exact hmul2'
  have hβ_bound : 2 * β * h * (2 * ⟪v, w⟫_ℝ) ≤ 2 * β * h * (‖v‖ ^ 2 + ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (two_real_inner_le_norm_sq_add v w) (by positivity)
  rw [huw, hdw] at hexp
  linarith

/-- Divided norm-square bound when $\alpha - 2\beta h + 2\gamma h^2 > 0$. -/
theorem algorithm1_norm_sub_sq_le_div {T : H → H} {φ : H → EReal} {xStar : H}
    (hmono : IsMonotoneOperator T) (hsol : IsMVISolution T φ xStar)
    {α β γ h lam : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hlam : 0 < lam)
    (hdenom : 0 < α - 2 * β * h + 2 * γ * h ^ 2)
    {x : ℕ → H} {n : ℕ} (hstep : IsAlgorithm1VariationalStep T φ α β γ h lam lam x n) :
    ‖xStar - x (n + 2)‖ ^ 2 ≤
      (α * ‖xStar - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)‖ ^ 2 -
        α * ‖x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)‖ ^ 2 +
        2 * β * h * ‖x (n + 1) - (2 : ℝ) • x n + x (n - 1)‖ ^ 2 +
        2 * γ * h ^ 2 * ‖x n - x (n - 1) + xStar - x (n + 2)‖ ^ 2 -
        2 * γ * h ^ 2 * ‖x n - x (n - 1)‖ ^ 2) / (α - 2 * β * h + 2 * γ * h ^ 2) := by
  rw [le_div_iff₀ hdenom, mul_comm]
  exact algorithm1_lyapunov_descent hmono hsol hβ hh hlam hstep

end DiscreteDescent

/-! ### 2. Counterexamples to Un-Doubled Descent and Monotone-Only Convergence -/

section Counterexamples

/-- Counterexample refuting the un-doubled $\beta h$ and $\gamma h^2$ coefficients in the
one-step descent inequality: on $H = \mathbb{R}$ with monotone $T = 0$, $\varphi = 0$,
$x^* = 0$, and $\alpha = \beta = \gamma = h = \lambda = \varrho = 1$, the sequence
$(-1, 0, 0, 2, -1, 0, \dots)$ satisfies `IsAlgorithm1VariationalStep` at $n = 2$, whereas the
un-doubled inequality evaluates to $1 \le -2$. -/
theorem paper_lyapunov_descent_counterexample :
    let x : ℕ → ℝ := fun k ↦
      if k = 0 then -1 else if k = 3 then 2 else if k = 4 then -1 else 0
    IsMonotoneOperator (0 : ℝ → ℝ) ∧
      IsMVISolution (0 : ℝ → ℝ) 0 0 ∧
      IsAlgorithm1VariationalStep (0 : ℝ → ℝ) 0 1 1 1 1 1 1 x 2 ∧
      ¬ ((1 - 1 * 1 + 1 * 1 ^ 2 : ℝ) * ‖(0 : ℝ) - x 4‖ ^ 2 ≤
          1 * ‖(0 : ℝ) - (2 : ℝ) • x 3 + (2 : ℝ) • x 1 - x 0‖ ^ 2 -
            1 * ‖x 4 - (2 : ℝ) • x 3 + (2 : ℝ) • x 1 - x 0‖ ^ 2 +
            1 * 1 * ‖x 3 - (2 : ℝ) • x 2 + x 1‖ ^ 2 +
            1 * 1 ^ 2 * ‖x 2 - x 1 + (0 : ℝ) - x 4‖ ^ 2 -
            1 * 1 ^ 2 * ‖x 2 - x 1‖ ^ 2) := by
  intro x
  have hnum : implicitBackwardNumerator 1 1 1 1 x 2 = 0 := by
    rw [implicitBackwardNumerator_def]
    simp [x]
  refine ⟨isMonotoneOperator_zero, by simp, ?_, ?_⟩
  · have hzero : (0 : ℝ → EReal) = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := rfl
    rw [isAlgorithm1VariationalStep_iff, hzero, hnum]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ _ ↦ by simp⟩
  · simp only [x, smul_eq_mul, Real.norm_eq_abs]
    norm_num

/-- **Counterexample to convergence under monotonicity alone for `IsAlgorithm1VariationalStep`**:
on $H = \mathbb{R}$ with monotone operator $T = 0$, regularizer $\varphi = 0$, equilibrium
$x^* = 0$, and parameters $\alpha = \beta = \gamma = h = \lambda = \varrho = 1$ (so
$\alpha - 2\beta h + 2\gamma h^2 = 1 > 0$), there exists $r_* < -1$ solving
$r_*^3 + r_*^2 - r_* + 1 = 0$ such that $x_n = r_*^n$ satisfies `IsAlgorithm1VariationalStep` for
every $n \ge 2$ while $\|x_n\| \to +\infty$. -/
theorem algorithm1_divergent_counterexample :
    ∃ r : ℝ, r < -1 ∧
      IsMonotoneOperator (0 : ℝ → ℝ) ∧
      IsMVISolution (0 : ℝ → ℝ) 0 0 ∧
      (∀ n : ℕ, 2 ≤ n →
        IsAlgorithm1VariationalStep (0 : ℝ → ℝ) 0 1 1 1 1 1 1
          (fun k ↦ r ^ k) n) ∧
      Tendsto (fun n : ℕ ↦ ‖r ^ n‖) atTop atTop := by
  let f : ℝ → ℝ := fun r ↦ r ^ 3 + r ^ 2 - r + 1
  have hf_cont : Continuous f := by fun_prop
  have hf_le : f (-2) ≤ 0 := by
    dsimp [f]
    norm_num
  have hf_ge : 0 ≤ f (-1) := by
    dsimp [f]
    norm_num
  obtain ⟨r, hr_mem, hr_root⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hf_cont.continuousOn ⟨hf_le, hf_ge⟩
  have hr_ne : r ≠ -1 := by
    intro h
    rw [h] at hr_root
    dsimp [f] at hr_root
    norm_num at hr_root
  have hr_lt : r < -1 := lt_of_le_of_ne hr_mem.2 hr_ne
  refine ⟨r, hr_lt, isMonotoneOperator_zero, by simp, fun n hn ↦ ?_, ?_⟩
  · have hzero : (0 : ℝ → EReal) = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := rfl
    rw [isAlgorithm1VariationalStep_iff, hzero]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y _ ↦ ?_⟩
    have hnum : implicitBackwardNumerator 1 1 1 1 (fun k ↦ r ^ k) n = 0 := by
      rw [implicitBackwardNumerator_eq_sum]
      have hidx :
          r ^ (n + 2) = r ^ (n - 2) * r ^ 4 ∧
          r ^ (n + 1) = r ^ (n - 2) * r ^ 3 ∧
          r ^ n = r ^ (n - 2) * r ^ 2 ∧
          r ^ (n - 1) = r ^ (n - 2) * r := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [show n + 2 = (n - 2) + 4 by omega, pow_add]
        · rw [show n + 1 = (n - 2) + 3 by omega, pow_add]
        · conv_lhs => rw [show n = (n - 2) + 2 by omega]
          rw [pow_add]
        · rw [show n - 1 = (n - 2) + 1 by omega, pow_add, pow_one]
      simp only [smul_eq_mul, hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2]
      have hpoly : r ^ 4 - 2 * r ^ 2 + 2 * r - 1 = (r - 1) * f r := by
        dsimp [f]
        ring
      calc 1 * (r ^ (n - 2) * r ^ 4 - 2 * (r ^ (n - 2) * r ^ 3) +
              2 * (r ^ (n - 2) * r) - r ^ (n - 2)) +
            2 * 1 * 1 * (r ^ (n - 2) * r ^ 3 - 2 * (r ^ (n - 2) * r ^ 2) + r ^ (n - 2) * r) +
            2 * 1 * 1 ^ 2 * (r ^ (n - 2) * r ^ 2 - r ^ (n - 2) * r)
          = r ^ (n - 2) * (r ^ 4 - 2 * r ^ 2 + 2 * r - 1) := by ring
        _ = r ^ (n - 2) * ((r - 1) * f r) := by rw [hpoly]
        _ = 0 := by rw [hr_root]; ring
    simp [hnum]
  · have habs : 1 < |r| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hnorm : (fun n : ℕ ↦ ‖r ^ n‖) = fun n : ℕ ↦ |r| ^ n := by
      ext n
      rw [Real.norm_eq_abs, abs_pow]
    rw [hnorm]
    exact tendsto_pow_atTop_atTop_of_one_lt habs

/-- **Counterexample to convergence under monotonicity alone for `IsAlgorithm1FixedPointStep` and
`IsImplicitResolventStep`**: on $H = \mathbb{R}$ with $T = 0$, $\varphi = 0$, and
$\alpha = \beta = \gamma = h = \tau = \lambda = 1$, there exists a real root $r_* < -1$ of
$3 r^3 + 3 r^2 - r + 1 = 0$ such that $x_n = r_*^n$ solves both `IsAlgorithm1FixedPointStep` and
`IsImplicitResolventStep` for every $n \ge 2$ while $\|x_n\| \to +\infty$. -/
theorem algorithm1_fixedPoint_divergent_counterexample :
    ∃ r : ℝ, r < -1 ∧
      IsMonotoneOperator (0 : ℝ → ℝ) ∧
      IsMVISolution (0 : ℝ → ℝ) 0 0 ∧
      (∀ n : ℕ, 2 ≤ n →
        IsAlgorithm1FixedPointStep (0 : ℝ → ℝ) 0 1 1 1 1 1 1 (fun k ↦ r ^ k) n ∧
          IsImplicitResolventStep (0 : ℝ → ℝ) 0 1 1 1 1 1 1 (fun k ↦ r ^ k) n) ∧
      Tendsto (fun n : ℕ ↦ ‖r ^ n‖) atTop atTop := by
  let g : ℝ → ℝ := fun r ↦ 3 * r ^ 3 + 3 * r ^ 2 - r + 1
  have hg_cont : Continuous g := by fun_prop
  have hg_le : g (-2) ≤ 0 := by
    dsimp [g]
    norm_num
  have hg_ge : 0 ≤ g (-1) := by
    dsimp [g]
    norm_num
  obtain ⟨r, hr_mem, hr_root⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hg_cont.continuousOn ⟨hg_le, hg_ge⟩
  have hr_ne : r ≠ -1 := by
    intro h
    rw [h] at hr_root
    dsimp [g] at hr_root
    norm_num at hr_root
  have hr_lt : r < -1 := lt_of_le_of_ne hr_mem.2 hr_ne
  refine ⟨r, hr_lt, isMonotoneOperator_zero, by simp, fun n hn ↦ ?_, ?_⟩
  · have hidx :
        r ^ (n + 2) = r ^ (n - 2) * r ^ 4 ∧
        r ^ (n + 1) = r ^ (n - 2) * r ^ 3 ∧
        r ^ n = r ^ (n - 2) * r ^ 2 ∧
        r ^ (n - 1) = r ^ (n - 2) * r := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show n + 2 = (n - 2) + 4 by omega, pow_add]
      · rw [show n + 1 = (n - 2) + 3 by omega, pow_add]
      · conv_lhs => rw [show n = (n - 2) + 2 by omega]
        rw [pow_add]
      · rw [show n - 1 = (n - 2) + 1 by omega, pow_add, pow_one]
    have hpoly : 3 * r ^ 4 - 4 * r ^ 2 + 2 * r - 1 = (r - 1) * g r := by
      dsimp [g]
      ring
    have hbal :
        (2 * (1 : ℝ) ^ 3)⁻¹ * implicitBackwardNumerator 1 1 1 1 (fun k ↦ r ^ k) n +
          r ^ (n + 2) = r ^ n := by
      rw [implicitBackwardNumerator_eq_sum]
      simp only [smul_eq_mul, hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2]
      have hdiff :
          (2 * (1 : ℝ) ^ 3)⁻¹ *
              (1 * (r ^ (n - 2) * r ^ 4 - 2 * (r ^ (n - 2) * r ^ 3) +
                  2 * (r ^ (n - 2) * r) - r ^ (n - 2)) +
                2 * 1 * 1 * (r ^ (n - 2) * r ^ 3 - 2 * (r ^ (n - 2) * r ^ 2) + r ^ (n - 2) * r) +
                2 * 1 * 1 ^ 2 * (r ^ (n - 2) * r ^ 2 - r ^ (n - 2) * r)) +
            r ^ (n - 2) * r ^ 4 - r ^ (n - 2) * r ^ 2 =
            (1 / 2 : ℝ) * r ^ (n - 2) * (3 * r ^ 4 - 4 * r ^ 2 + 2 * r - 1) := by
        ring
      rw [hpoly, hr_root] at hdiff
      linarith
    refine ⟨?_, ?_⟩
    · rw [isAlgorithm1FixedPointStep_iff, proximalMap_zero_eq zero_lt_one]
      simp only [Pi.zero_apply, smul_eq_mul, mul_zero, sub_zero]
      linarith
    · rw [isImplicitResolventStep_iff, proximalMap_zero_eq zero_lt_one,
        finiteDiff_backward_comb_eq one_ne_zero]
      simp only [Pi.zero_apply, smul_eq_mul, mul_zero, sub_zero]
      exact hbal
  · have habs : 1 < |r| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hnorm : (fun n : ℕ ↦ ‖r ^ n‖) = fun n : ℕ ↦ |r| ^ n := by
      ext n
      rw [Real.norm_eq_abs, abs_pow]
    rw [hnorm]
    exact tendsto_pow_atTop_atTop_of_one_lt habs

end Counterexamples

/-! ### 3. Asymptotic Consistency and Strong Convergence Theorems -/

section PositiveConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma implicitBackwardNumerator_tendsto_zero {α β γ h : ℝ} {x : ℕ → H} {ns : ℕ → ℕ}
    (hd0 : Tendsto (fun k ↦ x (ns k + 2) - x (ns k + 1)) atTop (𝓝 0))
    (hd1 : Tendsto (fun k ↦ x (ns k + 1) - x (ns k)) atTop (𝓝 0))
    (hd2 : Tendsto (fun k ↦ x (ns k) - x (ns k - 1)) atTop (𝓝 0))
    (hd3 : Tendsto (fun k ↦ x (ns k - 1) - x (ns k - 2)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ implicitBackwardNumerator α β γ h x (ns k)) atTop (𝓝 0) := by
  have hu :
      Tendsto (fun k ↦ x (ns k + 2) - (2 : ℝ) • x (ns k + 1) +
        (2 : ℝ) • x (ns k - 1) - x (ns k - 2)) atTop (𝓝 0) := by
    have hrew :
        (fun k ↦ x (ns k + 2) - (2 : ℝ) • x (ns k + 1) +
          (2 : ℝ) • x (ns k - 1) - x (ns k - 2)) =
          fun k ↦ (x (ns k + 2) - x (ns k + 1)) - (x (ns k + 1) - x (ns k)) -
            (x (ns k) - x (ns k - 1)) + (x (ns k - 1) - x (ns k - 2)) := by
      ext k
      simp only [two_smul]
      abel
    rw [hrew]
    simpa only [add_zero, sub_zero] using ((hd0.sub hd1).sub hd2).add hd3
  have hv : Tendsto (fun k ↦ x (ns k + 1) - (2 : ℝ) • x (ns k) + x (ns k - 1)) atTop (𝓝 0) := by
    have hrew :
        (fun k ↦ x (ns k + 1) - (2 : ℝ) • x (ns k) + x (ns k - 1)) =
          fun k ↦ (x (ns k + 1) - x (ns k)) - (x (ns k) - x (ns k - 1)) := by
      ext k
      simp only [two_smul]
      abel
    rw [hrew]
    simpa only [sub_zero] using hd1.sub hd2
  have hfun :
      (fun k ↦ implicitBackwardNumerator α β γ h x (ns k)) =
        fun k ↦
          α • (x (ns k + 2) - (2 : ℝ) • x (ns k + 1) + (2 : ℝ) • x (ns k - 1) - x (ns k - 2)) +
            (2 * β * h) • (x (ns k + 1) - (2 : ℝ) • x (ns k) + x (ns k - 1)) +
            (2 * γ * h ^ 2) • (x (ns k) - x (ns k - 1)) := by
    ext k
    exact implicitBackwardNumerator_eq_sum α β γ h x (ns k)
  rw [hfun]
  have h0 : (α • (0 : H) + (2 * β * h) • (0 : H)) + (2 * γ * h ^ 2) • (0 : H) = 0 := by
    simp only [smul_zero, add_zero]
  rw [← h0]
  exact ((hu.const_smul α).add (hv.const_smul (2 * β * h))).add (hd2.const_smul (2 * γ * h ^ 2))

/-- **Asymptotic consistency of cluster points**: if $(x_n)$ satisfies
`IsAlgorithm1VariationalStep` along a subsequence $(n_k)$ with $h \ne 0$ and
$\varrho = \lambda > 0$, $x_{n_k + 2} \to x^*$, the local consecutive increments vanish, $T$ is
continuous at $x^*$, and $\varphi$ avoids $\bot$ and is lower semicontinuous at $x^*$, then $x^*$
solves `IsMVISolution T φ xStar`. -/
theorem algorithm1_subseq_limit_isMVISolution {T : H → H} {φ : H → EReal} {xStar : H}
    {α β γ h lam : ℝ} (hh : h ≠ 0) (hlam : 0 < lam) (hT_cont : ContinuousAt T xStar)
    (hbot : ∀ z, φ z ≠ ⊥) (hlsc : LowerSemicontinuousAt φ xStar)
    {x : ℕ → H} {ns : ℕ → ℕ}
    (hstep : ∀ k : ℕ, IsAlgorithm1VariationalStep T φ α β γ h lam lam x (ns k))
    (hlim : Tendsto (fun k ↦ x (ns k + 2)) atTop (𝓝 xStar))
    (hd0 : Tendsto (fun k ↦ x (ns k + 2) - x (ns k + 1)) atTop (𝓝 0))
    (hd1 : Tendsto (fun k ↦ x (ns k + 1) - x (ns k)) atTop (𝓝 0))
    (hd2 : Tendsto (fun k ↦ x (ns k) - x (ns k - 1)) atTop (𝓝 0))
    (hd3 : Tendsto (fun k ↦ x (ns k - 1) - x (ns k - 2)) atTop (𝓝 0)) :
    IsMVISolution T φ xStar := by
  have htop_seq : ∀ k, φ (x (ns k + 2)) ≠ ⊤ := fun k ↦ (hstep k).2.1
  have hfd : Tendsto (fun k ↦ α • centralThirdDiff h x (ns k) +
      β • centralSecondDiff h x (ns k) + γ • backwardFirstDiff h x (ns k)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ implicitBackwardNumerator α β γ h x (ns k)) atTop (𝓝 0) :=
      implicitBackwardNumerator_tendsto_zero hd0 hd1 hd2 hd3
    have h0 : ((2 * h ^ 3)⁻¹) • (0 : H) = 0 := smul_zero _
    have hsmul : Tendsto (fun k ↦ ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x (ns k))
        atTop (𝓝 0) := h0 ▸ hnum.const_smul ((2 * h ^ 3)⁻¹)
    exact hsmul.congr fun k ↦ (finiteDiff_backward_comb_eq hh α β γ x (ns k)).symm
  have hvec :
      Tendsto (fun k ↦ lam • T (x (ns k + 2)) +
        ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x (ns k))
        atTop (𝓝 (lam • T xStar)) := by
    have h0 : lam • T xStar + (0 : H) = lam • T xStar := add_zero _
    have hsum : Tendsto (fun k ↦ lam • T (x (ns k + 2)) +
        (α • centralThirdDiff h x (ns k) + β • centralSecondDiff h x (ns k) +
          γ • backwardFirstDiff h x (ns k)))
        atTop (𝓝 (lam • T xStar)) :=
      h0 ▸ ((hT_cont.tendsto.comp hlim).const_smul lam).add hfd
    exact hsum.congr fun k ↦ congrArg (lam • T (x (ns k + 2)) + ·)
      (finiteDiff_backward_comb_eq hh α β γ x (ns k))
  have hdiff_lim : ∀ y : H, Tendsto (fun k ↦ y - x (ns k + 2)) atTop (𝓝 (y - xStar)) := fun y ↦
    tendsto_const_nhds.sub hlim
  have ha_tendsto : ∀ y : H,
      Tendsto (fun k ↦
        ⟪lam • T (x (ns k + 2)) + ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x (ns k),
          y - x (ns k + 2)⟫_ℝ + lam * (φ y).toReal)
        atTop (𝓝 (⟪lam • T xStar, y - xStar⟫_ℝ + lam * (φ y).toReal)) := fun y ↦
    (hvec.inner (hdiff_lim y)).add tendsto_const_nhds
  have hφ_xStar_top : φ xStar ≠ ⊤ := by
    intro htop
    let y₀ : H := x (ns 0 + 2)
    have hy₀_top : φ y₀ ≠ ⊤ := htop_seq 0
    set L₀ := ⟪lam • T xStar, y₀ - xStar⟫_ℝ + lam * (φ y₀).toReal
    have ha₀_ev := (tendsto_order.mp (ha_tendsto y₀)).2 (L₀ + 1) (by linarith)
    have hlt_top : (((L₀ + 1) / lam : ℝ) : EReal) < φ xStar := by
      rw [htop]
      exact EReal.coe_lt_top _
    have hφ_ev : ∀ᶠ k in atTop, (((L₀ + 1) / lam : ℝ) : EReal) < φ (x (ns k + 2)) :=
      hlim.eventually (hlsc _ hlt_top)
    obtain ⟨k, hak, hφk⟩ := (ha₀_ev.and hφ_ev).exists
    rw [← EReal.coe_toReal (htop_seq k) (hbot _), EReal.coe_lt_coe_iff,
      div_lt_iff₀ hlam] at hφk
    have hstep_k := (hstep k).2.2 y₀ hy₀_top
    linarith
  rw [isMVISolution_iff_toReal hbot]
  refine ⟨hφ_xStar_top, fun y hy_top ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦
    ⟪lam • T (x (ns k + 2)) + ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x (ns k),
      y - x (ns k + 2)⟫_ℝ + lam * (φ y).toReal
  have ha_lim : Tendsto a atTop (𝓝 (⟪lam • T xStar, y - xStar⟫_ℝ + lam * (φ y).toReal)) :=
    ha_tendsto y
  have h_upper : lam * (φ xStar).toReal ≤ ⟪lam • T xStar, y - xStar⟫_ℝ + lam * (φ y).toReal := by
    by_contra hlt
    push Not at hlt
    set L := ⟪lam • T xStar, y - xStar⟫_ℝ + lam * (φ y).toReal
    set M := (L + lam * (φ xStar).toReal) / 2
    have hM_def : M = (L + lam * (φ xStar).toReal) / 2 := rfl
    have hLM : L < M := by linarith [hM_def]
    have hMφ : M / lam < (φ xStar).toReal := by
      rw [div_lt_iff₀ hlam]
      linarith [hM_def]
    have ha_ev : ∀ᶠ k in atTop, a k < M :=
      (tendsto_order.mp ha_lim).2 M hLM
    have hφ_lt : ((M / lam : ℝ) : EReal) < φ xStar := by
      rw [← EReal.coe_toReal hφ_xStar_top (hbot xStar), EReal.coe_lt_coe_iff]
      exact hMφ
    have hφ_ev : ∀ᶠ k in atTop, ((M / lam : ℝ) : EReal) < φ (x (ns k + 2)) :=
      hlim.eventually (hlsc _ hφ_lt)
    obtain ⟨k, hak, hφk⟩ := (ha_ev.and hφ_ev).exists
    rw [← EReal.coe_toReal (htop_seq k) (hbot _), EReal.coe_lt_coe_iff,
      div_lt_iff₀ hlam] at hφk
    have hstep_k := (hstep k).2.2 y hy_top
    dsimp [a] at hak
    linarith
  have hmul : 0 ≤ lam * (⟪T xStar, y - xStar⟫_ℝ + (φ y).toReal - (φ xStar).toReal) := by
    rw [real_inner_smul_left] at h_upper
    linarith
  exact nonneg_of_mul_nonneg_right hmul hlam

/-- **Full-sequence limit consistency**: if $(x_n)$ satisfies `IsAlgorithm1VariationalStep` for
all $n \ge 2$ with $h \ne 0$ and $\varrho = \lambda > 0$ and converges to $x^*$, where $T$ is
continuous at $x^*$ and $\varphi$ avoids $\bot$ and is lower semicontinuous at $x^*$, then $x^*$
solves `IsMVISolution T φ xStar`. -/
theorem algorithm1_limit_isMVISolution {T : H → H} {φ : H → EReal} {xStar : H}
    {α β γ h lam : ℝ} (hh : h ≠ 0) (hlam : 0 < lam) (hT_cont : ContinuousAt T xStar)
    (hbot : ∀ z, φ z ≠ ⊥) (hlsc : LowerSemicontinuousAt φ xStar)
    {x : ℕ → H} (hstep : ∀ n : ℕ, 2 ≤ n → IsAlgorithm1VariationalStep T φ α β γ h lam lam x n)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    IsMVISolution T φ xStar := by
  let ns : ℕ → ℕ := fun k ↦ k + 2
  have hns_ge : ∀ k : ℕ, 2 ≤ ns k := fun k ↦ by dsimp [ns]; omega
  have hshift : ∀ m : ℕ, Tendsto (fun k : ℕ ↦ x (k + m)) atTop (𝓝 xStar) := fun m ↦
    hlim.comp (tendsto_add_atTop_nat m)
  refine algorithm1_subseq_limit_isMVISolution hh hlam hT_cont hbot hlsc
    (fun k ↦ hstep (ns k) (hns_ge k)) ?_ ?_ ?_ ?_ ?_
  · simpa [ns, Nat.add_assoc] using hshift 4
  · have h1 : (fun k : ℕ ↦ x (ns k + 2) - x (ns k + 1)) = fun k ↦ x (k + 4) - x (k + 3) := by
      ext k; simp [ns, Nat.add_assoc]
    rw [h1]
    simpa only [sub_self] using (hshift 4).sub (hshift 3)
  · have h1 : (fun k : ℕ ↦ x (ns k + 1) - x (ns k)) = fun k ↦ x (k + 3) - x (k + 2) := by
      ext k; simp [ns, Nat.add_assoc]
    rw [h1]
    simpa only [sub_self] using (hshift 3).sub (hshift 2)
  · have h1 : (fun k : ℕ ↦ x (ns k) - x (ns k - 1)) = fun k ↦ x (k + 2) - x (k + 1) := by
      ext k; simp [ns]
    rw [h1]
    simpa only [sub_self] using (hshift 2).sub (hshift 1)
  · have h1 : (fun k : ℕ ↦ x (ns k - 1) - x (ns k - 2)) = fun k ↦ x (k + 1) - x k := by
      ext k; simp [ns]
    rw [h1]
    simpa only [sub_self] using (hshift 1).sub hlim

/-- **Quantitative error bound under strong monotonicity**: if $T$ is $\mu$-strongly monotone,
$x^*$ solves the MVI, and $(x_k)$ satisfies `IsAlgorithm1VariationalStep` at $n$ with
$\varrho = \lambda > 0$ and $h > 0$, then
$\lambda \mu \|x_{n+2} - x^*\| \le (2 h^3)^{-1} \|\mathrm{implicitBackwardNumerator}\;
\alpha\;\beta\;\gamma\;h\;x\;n\|$. -/
theorem algorithm1_norm_sub_le_of_isStronglyMonotoneOperator {μ : ℝ} {T : H → H}
    {φ : H → EReal} {xStar : H} (hμ : IsStronglyMonotoneOperator μ T)
    (hsol : IsMVISolution T φ xStar) {α β γ h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam)
    {x : ℕ → H} {n : ℕ} (hstep : IsAlgorithm1VariationalStep T φ α β γ h lam lam x n) :
    lam * μ * ‖x (n + 2) - xStar‖ ≤
      (2 * h ^ 3)⁻¹ * ‖implicitBackwardNumerator α β γ h x n‖ := by
  rcases eq_or_ne (x (n + 2)) xStar with heq | hne
  · simp only [heq, sub_self, norm_zero, mul_zero]
    positivity
  · obtain ⟨_, htop_n, hall⟩ := hstep
    have hbot : ∀ z, φ z ≠ ⊥ := hsol.apply_ne_bot
    have hmvi := ((isMVISolution_iff_toReal hbot).mp hsol).2 (x (n + 2)) htop_n
    have hstr := isStronglyMonotoneOperator_iff.mp hμ (x (n + 2)) xStar
    rw [inner_sub_left] at hstr
    have h1 :
        lam * μ * ‖x (n + 2) - xStar‖ ^ 2 ≤
          ⟪lam • T (x (n + 2)), x (n + 2) - xStar⟫_ℝ +
            lam * (φ (x (n + 2))).toReal - lam * (φ xStar).toReal := by
      rw [real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : μ * ‖x (n + 2) - xStar‖ ^ 2 ≤
        ⟪T (x (n + 2)), x (n + 2) - xStar⟫_ℝ + (φ (x (n + 2))).toReal - (φ xStar).toReal) hlam.le]
    have h2 := hall xStar hsol.ne_top
    rw [inner_add_left] at h2
    have hneg_inner :
        ⟪lam • T (x (n + 2)), x (n + 2) - xStar⟫_ℝ =
          -⟪lam • T (x (n + 2)), xStar - x (n + 2)⟫_ℝ := by
      rw [show x (n + 2) - xStar = -(xStar - x (n + 2)) by abel, inner_neg_right]
    have hsq :
        lam * μ * ‖x (n + 2) - xStar‖ ^ 2 ≤
          ⟪((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n, xStar - x (n + 2)⟫_ℝ := by
      linarith
    have hcs :
        ⟪((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n, xStar - x (n + 2)⟫_ℝ ≤
          (2 * h ^ 3)⁻¹ * ‖implicitBackwardNumerator α β γ h x n‖ * ‖x (n + 2) - xStar‖ := by
      rw [real_inner_smul_left, norm_sub_rev, mul_assoc]
      have hnonneg : 0 ≤ (2 * h ^ 3)⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_left
        (real_inner_le_norm (implicitBackwardNumerator α β γ h x n) (xStar - x (n + 2)))
        hnonneg
    have hpos : 0 < ‖x (n + 2) - xStar‖ := norm_sub_pos_iff.mpr hne
    have hlin :
        (lam * μ * ‖x (n + 2) - xStar‖) * ‖x (n + 2) - xStar‖ ≤
          ((2 * h ^ 3)⁻¹ * ‖implicitBackwardNumerator α β γ h x n‖) * ‖x (n + 2) - xStar‖ := by
      linarith [show lam * μ * ‖x (n + 2) - xStar‖ ^ 2 =
        (lam * μ * ‖x (n + 2) - xStar‖) * ‖x (n + 2) - xStar‖ by ring]
    exact le_of_mul_le_mul_right hlin hpos

/-- **Strong convergence under strong monotonicity and asymptotic regularity**:
if $T$ is $\mu$-strongly monotone ($\mu > 0$), $x^*$ solves the MVI, $(x_n)$ satisfies
`IsAlgorithm1VariationalStep` for all $n \ge 2$ with $\varrho = \lambda > 0$ and $h > 0$, and
consecutive increments vanish ($\lim_{n \to \infty} (x_{n+1} - x_n) = 0$), then
$\lim_{n \to \infty} x_{n+2} = x^*$. -/
theorem algorithm1_tendsto_of_isStronglyMonotoneOperator {μ : ℝ} {T : H → H}
    {φ : H → EReal} {xStar : H} (hμ : IsStronglyMonotoneOperator μ T) (hμ_pos : 0 < μ)
    (hsol : IsMVISolution T φ xStar) {α β γ h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam)
    {x : ℕ → H} (hstep : ∀ n : ℕ, 2 ≤ n → IsAlgorithm1VariationalStep T φ α β γ h lam lam x n)
    (hreg : Tendsto (fun n : ℕ ↦ x (n + 1) - x n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ x (n + 2)) atTop (𝓝 xStar) := by
  let ns : ℕ → ℕ := fun k ↦ k + 2
  have hshift : ∀ m : ℕ, Tendsto (fun k : ℕ ↦ x (k + m + 1) - x (k + m)) atTop (𝓝 0) := fun m ↦
    hreg.comp (tendsto_add_atTop_nat m)
  have hnum : Tendsto (fun k ↦ implicitBackwardNumerator α β γ h x (ns k)) atTop (𝓝 0) := by
    refine implicitBackwardNumerator_tendsto_zero ?_ ?_ ?_ ?_
    · have h1 : (fun k : ℕ ↦ x (ns k + 2) - x (ns k + 1)) = fun k ↦ x (k + 3 + 1) - x (k + 3) := by
        ext k; simp [ns, Nat.add_assoc]
      rw [h1]; exact hshift 3
    · have h1 : (fun k : ℕ ↦ x (ns k + 1) - x (ns k)) = fun k ↦ x (k + 2 + 1) - x (k + 2) := by
        ext k; simp [ns, Nat.add_assoc]
      rw [h1]; exact hshift 2
    · have h1 : (fun k : ℕ ↦ x (ns k) - x (ns k - 1)) = fun k ↦ x (k + 1 + 1) - x (k + 1) := by
        ext k; simp [ns]
      rw [h1]; exact hshift 1
    · have h1 : (fun k : ℕ ↦ x (ns k - 1) - x (ns k - 2)) = fun k ↦ x (k + 1) - x k := by
        ext k; simp [ns]
      rw [h1]; exact hreg
  have hbound_tendsto :
      Tendsto (fun k : ℕ ↦ (lam * μ)⁻¹ * ((2 * h ^ 3)⁻¹ *
        ‖implicitBackwardNumerator α β γ h x (ns k)‖)) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      (hnum.norm.const_mul ((2 * h ^ 3)⁻¹)).const_mul ((lam * μ)⁻¹)
  have htail : Tendsto (fun k : ℕ ↦ x (k + 4)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_tendsto
    have hstep_k := hstep (ns k) (by dsimp [ns]; omega)
    have herr := algorithm1_norm_sub_le_of_isStronglyMonotoneOperator hμ hsol hh hlam hstep_k
    have hns_eq : ns k + 2 = k + 4 := by simp [ns, Nat.add_assoc]
    rw [hns_eq] at herr
    have hc : 0 < lam * μ := mul_pos hlam hμ_pos
    exact (le_inv_mul_iff₀ hc).mpr herr
  rw [← tendsto_add_atTop_iff_nat 2]
  simpa [Nat.add_assoc] using htail

end PositiveConvergence

end Papers.arxiv_2406_19345
