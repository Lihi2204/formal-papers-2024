module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Analysis of error
   propagation in the RK3GL2 method", arXiv:2408.07186, https://arxiv.org/abs/2408.07186.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07186.Defs

import Papers.arxiv_2408_07186.RK3GL2Propagation
import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-Channel Error Accumulation, RK Quenching, and Fourth-Order Convergence of RK3GL2

Formalization of Sections 3.2 and 4 of J. S. C. Prentice, *Analysis of error propagation in the
RK3GL2 method* (`arXiv:2408.07186`), under standard Lean axioms: the three-channel decomposition
of the Gauss–Legendre node global error $\Delta_{3N}$, uniform derivative and mean-value
linearization coefficient bounds, quenching of $O(h^4)$ RK3 local errors by a factor of $h$ at
the Gauss–Legendre nodes, fourth-order global convergence $O(h^4)$ across all Gauss–Legendre and
Runge–Kutta grid nodes via discrete Grönwall analysis, and intended-domain non-vacuity witnesses.

## Main declarations
- `rk3gl2GLSum`, `rk3gl2QuenchedRKSum`, `rk3gl2FeedbackSum`,
  `rk3gl2GlobalError_three_mul_eq_three_channels`: exact three-channel decomposition of
  $\Delta_{3N}$ into accumulated Gauss–Legendre local errors, $h$-quenched Runge–Kutta local
  errors, and inter-block feedback terms.
- `abs_rk3gl2Step_le`, `abs_rk3gl2Alpha_le`, `abs_rk3gl2Gamma_le`, `abs_rk3gl2B_le`: uniform
  bounds on step sizes and mean-value linearization coefficients $\alpha_k$, $\gamma_j$, and
  $B_{3(q+1)}$.
- `abs_rk3gl2QuenchedRKSum_le`, `abs_rk3gl2GLSum_le`, `abs_rk3gl2FeedbackSum_le`,
  `abs_rk3gl2GlobalError_three_mul_le`, `abs_rk3gl2GlobalError_all_nodes_le`: RK3 local-error
  quenching ($O(h^4)$ per step yielding an $O(h^4)$ accumulated sum), $O(h^4)$ bounds on all
  three error channels, and $O(h^4)$ global error convergence at every Gauss–Legendre and
  interior Runge–Kutta node.
- `rk3gl2_cubic_exact_gl_witness`, `rk3gl2_linear_ode_nonvacuity_witness`: non-vacuity witnesses
  for exact Gauss–Legendre integration on $y'(x) = 4 x^3$ and joint hypothesis satisfiability on
  $y'(x) = y$.

## Source correspondence
- `RK4GL2_error_prop.tex` (`arXiv:2408.07186`):
  - Section 3.2 (Eq. (8), lines 464–477): `rk3gl2GLSum`, `rk3gl2QuenchedRKSum`,
    `rk3gl2FeedbackSum`, `rk3gl2GlobalError_three_mul_eq_three_channels`, `abs_rk3gl2Step_le`,
    `abs_rk3gl2Alpha_le`, `abs_rk3gl2Gamma_le`, `abs_rk3gl2B_le`, `abs_rk3gl2QuenchedRKSum_le`,
    `abs_rk3gl2GLSum_le`, `abs_rk3gl2FeedbackSum_le`, `abs_rk3gl2GlobalError_three_mul_le`,
    `abs_rk3gl2GlobalError_all_nodes_le`.
  - Section 4 (lines 479–492): RK3 local error quenching mechanism and fourth-order global error
    accumulation (`abs_rk3gl2QuenchedRKSum_le`, `abs_rk3gl2FeedbackSum_le`,
    `abs_rk3gl2GlobalError_three_mul_le`, `abs_rk3gl2GlobalError_all_nodes_le`).

## Formalization Notes
- In Section 4 (line 485) of `RK4GL2_error_prop.tex`, the prose illustrates the quenching
  mechanism by writing that each RK local error is $\propto h^5$ and the quenched term is
  $\propto h^6$, whereas for the 3rd-order RK3 method of Section 2.1 each RK3 step has local
  error $O(h^4)$ and the factor of $h$ at the Gauss–Legendre nodes quenches the accumulated RK3
  sum from $O(h^3)$ to $O(h^4)$; `abs_rk3gl2QuenchedRKSum_le` and
  `abs_rk3gl2GlobalError_three_mul_le` formalize the exact $O(h^4)$ RK3 bounds.
-/

public section

namespace Papers.arxiv_2408_07186

open Quadrature
open scoped Polynomial

/-! ### Three-Channel Error Decomposition -/

/-- Accumulated Gauss–Legendre local error channel $\sum_{m=1}^N \varepsilon_{3m}$. -/
@[expose] noncomputable def rk3gl2GLSum (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, rk3gl2LocalError f F a h y (3 * m)

/-- Unfolding lemma for `rk3gl2GLSum`. -/
lemma rk3gl2GLSum_def (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) (N : ℕ) :
    rk3gl2GLSum f F a h y N =
      ∑ m ∈ Finset.Icc 1 N, rk3gl2LocalError f F a h y (3 * m) := rfl

/-- Evaluation lemma for `rk3gl2GLSum`. -/
@[simp, grind =] lemma rk3gl2GLSum_apply (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) (N : ℕ) :
    rk3gl2GLSum f F a h y N =
      ∑ m ∈ Finset.Icc 1 N, rk3gl2LocalError f F a h y (3 * m) := rfl

/-- At `N = 0`, `rk3gl2GLSum` vanishes. -/
lemma rk3gl2GLSum_zero (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) :
    rk3gl2GLSum f F a h y 0 = 0 := by
  simp [rk3gl2GLSum_apply]

/-- Inductive step for `rk3gl2GLSum`. -/
lemma rk3gl2GLSum_succ (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) (N : ℕ) :
    rk3gl2GLSum f F a h y (N + 1) =
      rk3gl2GLSum f F a h y N + rk3gl2LocalError f F a h y (3 * (N + 1)) := by
  simp only [rk3gl2GLSum_apply]
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- Quenched Runge–Kutta local error channel
$h \sum_{q=0}^{N-1} A_{3q+1, 3q+2}$ accumulated at the Gauss–Legendre nodes. -/
@[expose] noncomputable def rk3gl2QuenchedRKSum (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) : ℝ :=
  h * ∑ q ∈ Finset.range N, rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q

/-- Unfolding lemma for `rk3gl2QuenchedRKSum`. -/
lemma rk3gl2QuenchedRKSum_def (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    rk3gl2QuenchedRKSum f fy F Fy a h y ξ ζ N =
      h * ∑ q ∈ Finset.range N, rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q := rfl

/-- Evaluation lemma for `rk3gl2QuenchedRKSum`. -/
@[simp, grind =] lemma rk3gl2QuenchedRKSum_apply (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    rk3gl2QuenchedRKSum f fy F Fy a h y ξ ζ N =
      h * ∑ q ∈ Finset.range N, rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q := rfl

/-- At `N = 0`, `rk3gl2QuenchedRKSum` vanishes. -/
lemma rk3gl2QuenchedRKSum_zero (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y ξ ζ : ℕ → ℝ) :
    rk3gl2QuenchedRKSum f fy F Fy a h y ξ ζ 0 = 0 := by
  simp [rk3gl2QuenchedRKSum_apply]

/-- Inductive step for `rk3gl2QuenchedRKSum`. -/
lemma rk3gl2QuenchedRKSum_succ (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    rk3gl2QuenchedRKSum f fy F Fy a h y ξ ζ (N + 1) =
      rk3gl2QuenchedRKSum f fy F Fy a h y ξ ζ N +
        h * rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ N := by
  simp only [rk3gl2QuenchedRKSum_apply, Finset.sum_range_succ, mul_add]

/-- Inter-block feedback channel $h \sum_{q=0}^{N-1} B_{3(q+1)} \Delta_{3q}$. -/
@[expose] noncomputable def rk3gl2FeedbackSum (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) : ℝ :=
  h * ∑ q ∈ Finset.range N,
    rk3gl2B fy Fy a h ξ ζ (q + 1) * oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)

/-- Unfolding lemma for `rk3gl2FeedbackSum`. -/
lemma rk3gl2FeedbackSum_def (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    rk3gl2FeedbackSum f fy F Fy a h y₀ y ξ ζ N =
      h * ∑ q ∈ Finset.range N,
        rk3gl2B fy Fy a h ξ ζ (q + 1) *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) := rfl

/-- Evaluation lemma for `rk3gl2FeedbackSum`. -/
@[simp, grind =] lemma rk3gl2FeedbackSum_apply (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    rk3gl2FeedbackSum f fy F Fy a h y₀ y ξ ζ N =
      h * ∑ q ∈ Finset.range N,
        rk3gl2B fy Fy a h ξ ζ (q + 1) *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) := rfl

/-- At `N = 0`, `rk3gl2FeedbackSum` vanishes. -/
lemma rk3gl2FeedbackSum_zero (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) :
    rk3gl2FeedbackSum f fy F Fy a h y₀ y ξ ζ 0 = 0 := by
  simp [rk3gl2FeedbackSum_apply]

/-- Inductive step for `rk3gl2FeedbackSum`. -/
lemma rk3gl2FeedbackSum_succ (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    rk3gl2FeedbackSum f fy F Fy a h y₀ y ξ ζ (N + 1) =
      rk3gl2FeedbackSum f fy F Fy a h y₀ y ξ ζ N +
        h * (rk3gl2B fy Fy a h ξ ζ (N + 1) *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * N)) := by
  simp only [rk3gl2FeedbackSum_apply, Finset.sum_range_succ, mul_add]

/-- Three-channel decomposition of the global error $\Delta_{3N}$ at Gauss–Legendre nodes:
$\Delta_{3N} = \sum_{m=1}^N \varepsilon_{3m} + h \sum_{q=0}^{N-1} A_{3q+1, 3q+2} +
h \sum_{q=0}^{N-1} B_{3(q+1)} \Delta_{3q}$. -/
theorem rk3gl2GlobalError_three_mul_eq_three_channels
    {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hy0 : y 0 = y₀)
    (hblock : ∀ q < N,
      oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * (q + 1)) =
        oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) +
          rk3gl2LocalError f F a h y (3 * (q + 1)) +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h +
          rk3gl2B fy Fy a h ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) * h) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * N) =
      rk3gl2GLSum f F a h y N +
        rk3gl2QuenchedRKSum f fy F Fy a h y ξ ζ N +
        rk3gl2FeedbackSum f fy F Fy a h y₀ y ξ ζ N := by
  induction N with
  | zero =>
    simp [oneStepGlobalError_apply, rk3gl2Trajectory_zero, hy0]
  | succ N ih =>
    have ih' := ih fun q hq ↦ hblock q (Nat.lt_succ_of_lt hq)
    rw [hblock N (Nat.lt_succ_self N), rk3gl2GLSum_succ, rk3gl2QuenchedRKSum_succ,
      rk3gl2FeedbackSum_succ, ih']
    ring

/-! ### Uniform Derivative and Mean-Value Linearization Coefficient Bounds -/

private lemma sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  calc
    Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Every RK3GL2 substep $h_k = x_{k+1} - x_k$ is nonnegative when $h \ge 0$. -/
theorem rk3gl2Step_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    0 ≤ rk3gl2Step a h k := by
  have hsqrt_le : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have hmod : k % 3 < 3 := Nat.mod_lt k (by omega)
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
  · have hk : k = 3 * (k / 3) := by omega
    rw [hk, rk3gl2Step_three_mul]
    nlinarith
  · have hk : k = 3 * (k / 3) + 1 := by omega
    rw [hk, rk3gl2Step_three_mul_add_one]
    exact mul_nonneg (Real.sqrt_nonneg 3) hh
  · have hk : k = 3 * (k / 3) + 2 := by omega
    rw [hk, rk3gl2Step_three_mul_add_two]
    nlinarith

/-- Uniform step-size bound $|h_k| \le 2 h$ for all $k \in \mathbb{N}$ when $h \ge 0$. -/
theorem abs_rk3gl2Step_le (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    |rk3gl2Step a h k| ≤ 2 * h := by
  rw [abs_of_nonneg (rk3gl2Step_nonneg a hh k)]
  have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrt_le : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have hmod : k % 3 < 3 := Nat.mod_lt k (by omega)
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
  · have hk : k = 3 * (k / 3) := by omega
    rw [hk, rk3gl2Step_three_mul]
    nlinarith
  · have hk : k = 3 * (k / 3) + 1 := by omega
    rw [hk, rk3gl2Step_three_mul_add_one]
    nlinarith
  · have hk : k = 3 * (k / 3) + 2 := by omega
    rw [hk, rk3gl2Step_three_mul_add_two]
    nlinarith

/-- Uniform bound $|\alpha_k| \le 1 + 2 h_{\max} L_F$ on the one-step amplification factors. -/
theorem abs_rk3gl2Alpha_le
    {Fy : ℝ → ℝ → ℝ → ℝ} {a h h_max L_F : ℝ} {ξ : ℕ → ℝ}
    (hh : 0 ≤ h) (hhmax : h ≤ h_max)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F) (k : ℕ) :
    |rk3gl2Alpha Fy a h ξ k| ≤ 1 + 2 * h_max * L_F := by
  rw [rk3gl2Alpha_apply]
  have hstep : |rk3gl2Step a h k| ≤ 2 * h := abs_rk3gl2Step_le a hh k
  have hstep_max : |rk3gl2Step a h k| ≤ 2 * h_max := by linarith
  have hprod :
      |rk3gl2Step a h k| * |Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) (ξ k)| ≤
        (2 * h_max) * L_F :=
    mul_le_mul hstep_max (hFy _ _ _ hstep_max) (abs_nonneg _) (by linarith)
  calc
    |1 + rk3gl2Step a h k * Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) (ξ k)|
        ≤ |1| + |rk3gl2Step a h k * Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) (ξ k)| :=
          abs_add_le _ _
    _ = 1 + |rk3gl2Step a h k| * |Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) (ξ k)| := by
          rw [abs_one, abs_mul]
    _ ≤ 1 + 2 * h_max * L_F := by linarith

/-- Uniform bound $|\gamma_j| \le \frac{3}{2} L_f (1 + A_{\mathrm{bound}})$ with
$A_{\mathrm{bound}} = 1 + 2 h_{\max} L_F$. -/
theorem abs_rk3gl2Gamma_le
    {fy : ℝ → ℝ → ℝ} {Fy : ℝ → ℝ → ℝ → ℝ} {a h h_max L_f L_F : ℝ} {ξ ζ : ℕ → ℝ}
    (hh : 0 ≤ h) (hhmax : h ≤ h_max) (hLf : 0 ≤ L_f) (hLF : 0 ≤ L_F)
    (hfy : ∀ t z, |fy t z| ≤ L_f)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F) (j : ℕ) :
    |rk3gl2Gamma fy Fy a h ξ ζ j| ≤ (3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F)) := by
  have hA_nonneg : 0 ≤ 1 + 2 * h_max * L_F := by nlinarith
  have hw_nonneg : (0 : ℝ) ≤ gl2Weight := by rw [gl2Weight_def]; norm_num
  have hterm : ∀ i : ℕ, |gl2Weight * fy (rk3gl2Grid a h i) (ζ i)| ≤ (3 / 2) * L_f := by
    intro i
    rw [abs_mul, abs_of_nonneg hw_nonneg, gl2Weight_def]
    exact mul_le_mul_of_nonneg_left (hfy _ _) (by norm_num)
  rw [rk3gl2Gamma_def]
  split_ifs
  · have hα := abs_rk3gl2Alpha_le (Fy := Fy) (a := a) (ξ := ξ) hh hhmax hFy j
    have hmul :
        |rk3gl2Alpha Fy a h ξ j * (gl2Weight * fy (rk3gl2Grid a h (j + 1)) (ζ (j + 1)))| ≤
          (1 + 2 * h_max * L_F) * ((3 / 2) * L_f) := by
      rw [abs_mul]
      exact mul_le_mul hα (hterm (j + 1)) (abs_nonneg _) hA_nonneg
    calc
      |gl2Weight * fy (rk3gl2Grid a h j) (ζ j) +
          rk3gl2Alpha Fy a h ξ j * (gl2Weight * fy (rk3gl2Grid a h (j + 1)) (ζ (j + 1)))|
          ≤ |gl2Weight * fy (rk3gl2Grid a h j) (ζ j)| +
              |rk3gl2Alpha Fy a h ξ j * (gl2Weight * fy (rk3gl2Grid a h (j + 1)) (ζ (j + 1)))| :=
            abs_add_le _ _
      _ ≤ (3 / 2) * L_f + (1 + 2 * h_max * L_F) * ((3 / 2) * L_f) := add_le_add (hterm j) hmul
      _ = (3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F)) := by ring
  · have h1 : (3 / 2) * L_f ≤ (3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F)) := by nlinarith
    exact (hterm j).trans h1

/-- Uniform bound $|B_{3(q+1)}| \le \frac{3}{2} L_f A_{\mathrm{bound}} (1 + A_{\mathrm{bound}})$
with $A_{\mathrm{bound}} = 1 + 2 h_{\max} L_F$. -/
theorem abs_rk3gl2B_le
    {fy : ℝ → ℝ → ℝ} {Fy : ℝ → ℝ → ℝ → ℝ} {a h h_max L_f L_F : ℝ} {ξ ζ : ℕ → ℝ}
    (hh : 0 ≤ h) (hhmax : h ≤ h_max) (hLf : 0 ≤ L_f) (hLF : 0 ≤ L_F)
    (hfy : ∀ t z, |fy t z| ≤ L_f)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F) (q : ℕ) :
    |rk3gl2B fy Fy a h ξ ζ (q + 1)| ≤
      (3 / 2) * L_f * (1 + 2 * h_max * L_F) * (1 + (1 + 2 * h_max * L_F)) := by
  have hA_nonneg : 0 ≤ 1 + 2 * h_max * L_F := by nlinarith
  have hw_nonneg : (0 : ℝ) ≤ gl2Weight := by rw [gl2Weight_def]; norm_num
  have hterm : ∀ i : ℕ, |gl2Weight * fy (rk3gl2Grid a h i) (ζ i)| ≤ (3 / 2) * L_f := by
    intro i
    rw [abs_mul, abs_of_nonneg hw_nonneg, gl2Weight_def]
    exact mul_le_mul_of_nonneg_left (hfy _ _) (by norm_num)
  have hα0 := abs_rk3gl2Alpha_le (Fy := Fy) (a := a) (ξ := ξ) hh hhmax hFy (3 * q)
  have hα1 := abs_rk3gl2Alpha_le (Fy := Fy) (a := a) (ξ := ξ) hh hhmax hFy (3 * q + 1)
  have hprod1 :
      |gl2Weight * fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
          rk3gl2Alpha Fy a h ξ (3 * q)| ≤
        (3 / 2) * L_f * (1 + 2 * h_max * L_F) := by
    rw [abs_mul]
    exact mul_le_mul (hterm (3 * q + 1)) hα0 (abs_nonneg _) (by positivity)
  have hprod2 :
      |gl2Weight * fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
          rk3gl2Alpha Fy a h ξ (3 * q) * rk3gl2Alpha Fy a h ξ (3 * q + 1)| ≤
        (3 / 2) * L_f * (1 + 2 * h_max * L_F) * (1 + 2 * h_max * L_F) := by
    rw [abs_mul, abs_mul]
    have h12 :
        |gl2Weight * fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2))| *
            |rk3gl2Alpha Fy a h ξ (3 * q)| ≤
          (3 / 2) * L_f * (1 + 2 * h_max * L_F) :=
      mul_le_mul (hterm (3 * q + 2)) hα0 (abs_nonneg _) (by positivity)
    exact mul_le_mul h12 hα1 (abs_nonneg _) (by positivity)
  rw [rk3gl2B_succ]
  calc
    |gl2Weight * fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
          rk3gl2Alpha Fy a h ξ (3 * q) +
        gl2Weight * fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
          rk3gl2Alpha Fy a h ξ (3 * q) * rk3gl2Alpha Fy a h ξ (3 * q + 1)|
        ≤ |gl2Weight * fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
              rk3gl2Alpha Fy a h ξ (3 * q)| +
            |gl2Weight * fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
              rk3gl2Alpha Fy a h ξ (3 * q) * rk3gl2Alpha Fy a h ξ (3 * q + 1)| :=
          abs_add_le _ _
    _ ≤ (3 / 2) * L_f * (1 + 2 * h_max * L_F) +
          (3 / 2) * L_f * (1 + 2 * h_max * L_F) * (1 + 2 * h_max * L_F) :=
        add_le_add hprod1 hprod2
    _ = (3 / 2) * L_f * (1 + 2 * h_max * L_F) * (1 + (1 + 2 * h_max * L_F)) := by ring

/-! ### Fourth-Order Global Convergence and RK3 Local-Error Quenching -/

private lemma nat_cast_mul_step_eq {a b h : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hh_eq : h = (b - a) / (3 * (N : ℝ))) :
    (N : ℝ) * h = (b - a) / 3 := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [hh_eq]
  field_simp [hN_ne]

private lemma abs_rk3gl2A_le_of_rk_bound
    {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h h_max L_f L_F K_RK : ℝ} {y ξ ζ : ℕ → ℝ} {N q : ℕ}
    (hh : 0 ≤ h) (hhmax : h ≤ h_max)
    (hLf : 0 ≤ L_f) (hLF : 0 ≤ L_F)
    (hfy : ∀ t z, |fy t z| ≤ L_f)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F)
    (hRK_err : ∀ q < N,
      |rk3gl2LocalError f F a h y (3 * q + 1)| ≤ K_RK * h ^ 4 ∧
        |rk3gl2LocalError f F a h y (3 * q + 2)| ≤ K_RK * h ^ 4)
    (hq : q < N) :
    |rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q| ≤
      (3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4 := by
  have hA_nonneg : 0 ≤ 1 + 2 * h_max * L_F := by nlinarith
  have hG_nonneg : 0 ≤ (3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F)) := by positivity
  have hG1 := abs_rk3gl2Gamma_le (fy := fy) (Fy := Fy) (a := a) (ξ := ξ) (ζ := ζ)
    hh hhmax hLf hLF hfy hFy (3 * q + 1)
  have hG2 := abs_rk3gl2Gamma_le (fy := fy) (Fy := Fy) (a := a) (ξ := ξ) (ζ := ζ)
    hh hhmax hLf hLF hfy hFy (3 * q + 2)
  obtain ⟨he1, he2⟩ := hRK_err q hq
  have hp1 :
      |rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) * rk3gl2LocalError f F a h y (3 * q + 1)| ≤
        ((3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F))) * (K_RK * h ^ 4) := by
    rw [abs_mul]
    exact mul_le_mul hG1 he1 (abs_nonneg _) hG_nonneg
  have hp2 :
      |rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) * rk3gl2LocalError f F a h y (3 * q + 2)| ≤
        ((3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F))) * (K_RK * h ^ 4) := by
    rw [abs_mul]
    exact mul_le_mul hG2 he2 (abs_nonneg _) hG_nonneg
  rw [rk3gl2A_apply]
  calc
    |rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) * rk3gl2LocalError f F a h y (3 * q + 1) +
        rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) * rk3gl2LocalError f F a h y (3 * q + 2)|
        ≤ |rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) * rk3gl2LocalError f F a h y (3 * q + 1)| +
            |rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) * rk3gl2LocalError f F a h y (3 * q + 2)| :=
          abs_add_le _ _
    _ ≤ ((3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F))) * (K_RK * h ^ 4) +
          ((3 / 2) * L_f * (1 + (1 + 2 * h_max * L_F))) * (K_RK * h ^ 4) :=
        add_le_add hp1 hp2
    _ = (3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4 := by ring

/-- **RK3 local-error quenching bound**: although each interior RK3 step has local error
$O(h^4)$ (which would accumulate to $O(h^3)$ in a standalone RK3 integration), the factor of $h$
multiplying $A_{3q+1, 3q+2}$ at the Gauss–Legendre nodes quenches the accumulated RK3 sum to
$O(h^4)$: $|h \sum_{q=0}^{N-1} A_{3q+1,3q+2}| \le
\frac{b - a}{3} \bigl(3 L_f (1 + A_{\mathrm{bound}}) K_{\mathrm{RK}}\bigr) h^4$. -/
theorem abs_rk3gl2QuenchedRKSum_le
    {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a b h h_max L_f L_F K_RK : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hh_eq : h = (b - a) / (3 * (N : ℝ)))
    (hh : 0 ≤ h) (hhmax : h ≤ h_max)
    (hLf : 0 ≤ L_f) (hLF : 0 ≤ L_F)
    (hfy : ∀ t z, |fy t z| ≤ L_f)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F)
    (hRK_err : ∀ q < N,
      |rk3gl2LocalError f F a h y (3 * q + 1)| ≤ K_RK * h ^ 4 ∧
        |rk3gl2LocalError f F a h y (3 * q + 2)| ≤ K_RK * h ^ 4) :
    |rk3gl2QuenchedRKSum f fy F Fy a h y ξ ζ N| ≤
      ((b - a) / 3) * (3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4 := by
  have hsum_le :
      ∑ q ∈ Finset.range N, |rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q| ≤
        (N : ℝ) * ((3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4) := by
    calc
      ∑ q ∈ Finset.range N, |rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q|
          ≤ ∑ _ ∈ Finset.range N, ((3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4) :=
            Finset.sum_le_sum fun q hq ↦
              abs_rk3gl2A_le_of_rk_bound hh hhmax hLf hLF hfy hFy hRK_err
                (Finset.mem_range.mp hq)
      _ = (N : ℝ) * ((3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4) := by
            simp [nsmul_eq_mul]
  rw [rk3gl2QuenchedRKSum_apply, abs_mul, abs_of_nonneg hh]
  calc
    h * |∑ q ∈ Finset.range N, rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q|
        ≤ h * ∑ q ∈ Finset.range N, |rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh
    _ ≤ h * ((N : ℝ) * ((3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4)) :=
          mul_le_mul_of_nonneg_left hsum_le hh
    _ = ((N : ℝ) * h) * (3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4 := by ring
    _ = ((b - a) / 3) * (3 * L_f * (1 + (1 + 2 * h_max * L_F)) * K_RK) * h ^ 4 := by
          rw [nat_cast_mul_step_eq hN hh_eq]

/-- Fourth-order bound $|\sum_{m=1}^N \varepsilon_{3m}| \le \frac{b - a}{3} K_{\mathrm{GL}} h^4$
on the accumulated Gauss–Legendre local error channel. -/
theorem abs_rk3gl2GLSum_le
    {f : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {a b h K_GL : ℝ} {y : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hh_eq : h = (b - a) / (3 * (N : ℝ)))
    (hGL_err : ∀ q < N, |rk3gl2LocalError f F a h y (3 * (q + 1))| ≤ K_GL * h ^ 5) :
    |rk3gl2GLSum f F a h y N| ≤ ((b - a) / 3) * K_GL * h ^ 4 := by
  have hreindex :
      ∑ m ∈ Finset.Icc 1 N, |rk3gl2LocalError f F a h y (3 * m)| =
        ∑ q ∈ Finset.range N, |rk3gl2LocalError f F a h y (3 * (q + 1))| := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring_nf
  have hsum_le :
      ∑ m ∈ Finset.Icc 1 N, |rk3gl2LocalError f F a h y (3 * m)| ≤ (N : ℝ) * (K_GL * h ^ 5) := by
    rw [hreindex]
    calc
      ∑ q ∈ Finset.range N, |rk3gl2LocalError f F a h y (3 * (q + 1))|
          ≤ ∑ _ ∈ Finset.range N, (K_GL * h ^ 5) :=
            Finset.sum_le_sum fun q hq ↦ hGL_err q (Finset.mem_range.mp hq)
      _ = (N : ℝ) * (K_GL * h ^ 5) := by simp [nsmul_eq_mul]
  rw [rk3gl2GLSum_apply]
  calc
    |∑ m ∈ Finset.Icc 1 N, rk3gl2LocalError f F a h y (3 * m)|
        ≤ ∑ m ∈ Finset.Icc 1 N, |rk3gl2LocalError f F a h y (3 * m)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ (N : ℝ) * (K_GL * h ^ 5) := hsum_le
    _ = ((N : ℝ) * h) * K_GL * h ^ 4 := by ring
    _ = ((b - a) / 3) * K_GL * h ^ 4 := by rw [nat_cast_mul_step_eq hN hh_eq]

/-- Fourth-order global error bound at every Gauss–Legendre node $x_{3m}$ ($m \le N$) via
stepwise affine discrete Grönwall (`discrete_gronwall_step_affine_exp`):
$|\Delta_{3m}| \le \exp\bigl(\frac{b - a}{3} B_{\mathrm{bound}}\bigr) \frac{b - a}{3}
\bigl(K_{\mathrm{GL}} + 3 L_f (1 + A_{\mathrm{bound}}) K_{\mathrm{RK}}\bigr) h^4$. -/
theorem abs_rk3gl2GlobalError_three_mul_le
    {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a b h h_max y₀ L_f L_F K_GL K_RK : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hh_eq : h = (b - a) / (3 * (N : ℝ)))
    (hh : 0 ≤ h) (hhmax : h ≤ h_max)
    (hLf : 0 ≤ L_f) (hLF : 0 ≤ L_F) (hKGL : 0 ≤ K_GL) (hKRK : 0 ≤ K_RK)
    (hfy : ∀ t z, |fy t z| ≤ L_f)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F)
    (hy0 : y 0 = y₀)
    (hblock : ∀ q < N,
      oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * (q + 1)) =
        oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) +
          rk3gl2LocalError f F a h y (3 * (q + 1)) +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h +
          rk3gl2B fy Fy a h ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) * h)
    (hGL_err : ∀ q < N, |rk3gl2LocalError f F a h y (3 * (q + 1))| ≤ K_GL * h ^ 5)
    (hRK_err : ∀ q < N,
      |rk3gl2LocalError f F a h y (3 * q + 1)| ≤ K_RK * h ^ 4 ∧
        |rk3gl2LocalError f F a h y (3 * q + 2)| ≤ K_RK * h ^ 4)
    {m : ℕ} (hmN : m ≤ N) :
    let A_bound := 1 + 2 * h_max * L_F
    let B_bound := (3 / 2) * L_f * A_bound * (1 + A_bound)
    |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * m)| ≤
      Real.exp (((b - a) / 3) * B_bound) * ((b - a) / 3) *
        (K_GL + 3 * L_f * (1 + A_bound) * K_RK) * h ^ 4 := by
  intro A_bound B_bound
  let E : ℕ → ℝ := fun q ↦ |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)|
  let α_step : ℝ := B_bound * h
  let β_step : ℝ := (K_GL + 3 * L_f * (1 + A_bound) * K_RK) * h ^ 5
  have hA_nonneg : 0 ≤ A_bound := by dsimp only [A_bound]; nlinarith
  have hB_nonneg : 0 ≤ B_bound := by dsimp only [B_bound]; positivity
  have hE0 : 0 ≤ E 0 := abs_nonneg _
  have hE0_eq : E 0 = 0 := by
    simp [E, oneStepGlobalError_apply, rk3gl2Trajectory_zero, hy0]
  have hα_nonneg : 0 ≤ α_step := mul_nonneg hB_nonneg hh
  have hβ_nonneg : 0 ≤ β_step := by dsimp only [β_step]; positivity
  have hstep : ∀ q < N, E (q + 1) ≤ (1 + α_step) * E q + β_step := by
    intro q hq
    have hB_q := abs_rk3gl2B_le (fy := fy) (Fy := Fy) (a := a) (ξ := ξ) (ζ := ζ)
      hh hhmax hLf hLF hfy hFy q
    have hA_q := abs_rk3gl2A_le_of_rk_bound (f := f) (fy := fy) (F := F) (Fy := Fy)
      (a := a) (ξ := ξ) (ζ := ζ) hh hhmax hLf hLF hfy hFy hRK_err hq
    have hEq_nonneg : 0 ≤ E q := abs_nonneg _
    have hrec :
        oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * (q + 1)) =
          (1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h) *
              oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) +
            (rk3gl2LocalError f F a h y (3 * (q + 1)) +
              rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h) := by
      rw [hblock q hq]
      ring
    have h1 :
        |1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h| ≤ 1 + α_step := by
      have hBh : |rk3gl2B fy Fy a h ξ ζ (q + 1)| * h ≤ B_bound * h :=
        mul_le_mul_of_nonneg_right hB_q hh
      calc
        |1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h|
            ≤ |1| + |rk3gl2B fy Fy a h ξ ζ (q + 1) * h| := abs_add_le _ _
        _ = 1 + |rk3gl2B fy Fy a h ξ ζ (q + 1)| * h := by
              rw [abs_one, abs_mul, abs_of_nonneg hh]
        _ ≤ 1 + α_step := by dsimp only [α_step]; linarith
    have h2 :
        |rk3gl2LocalError f F a h y (3 * (q + 1)) +
            rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h| ≤ β_step := by
      calc
        |rk3gl2LocalError f F a h y (3 * (q + 1)) +
            rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h|
            ≤ |rk3gl2LocalError f F a h y (3 * (q + 1))| +
                |rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h| := abs_add_le _ _
        _ = |rk3gl2LocalError f F a h y (3 * (q + 1))| +
              |rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q| * h := by
              rw [abs_mul, abs_of_nonneg hh]
        _ ≤ K_GL * h ^ 5 +
              ((3 * L_f * (1 + A_bound) * K_RK) * h ^ 4) * h :=
            add_le_add (hGL_err q hq) (mul_le_mul_of_nonneg_right hA_q hh)
        _ = β_step := by dsimp only [β_step]; ring
    dsimp only [E]
    rw [hrec]
    calc
      |(1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) +
          (rk3gl2LocalError f F a h y (3 * (q + 1)) +
            rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h)|
          ≤ |(1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h) *
              oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)| +
            |rk3gl2LocalError f F a h y (3 * (q + 1)) +
              rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h| := abs_add_le _ _
      _ = |1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h| * E q +
            |rk3gl2LocalError f F a h y (3 * (q + 1)) +
              rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h| := by
            rw [abs_mul]
      _ ≤ (1 + α_step) * E q + β_step :=
            add_le_add (mul_le_mul_of_nonneg_right h1 hEq_nonneg) h2
  have hgron := discrete_gronwall_step_affine_exp hE0 hα_nonneg hβ_nonneg hstep m hmN
  rw [hE0_eq, zero_add] at hgron
  have hm_le_N : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
  have hNh : (N : ℝ) * h = (b - a) / 3 := nat_cast_mul_step_eq hN hh_eq
  have hexp_le : Real.exp ((m : ℝ) * α_step) ≤ Real.exp (((b - a) / 3) * B_bound) := by
    apply Real.exp_le_exp.mpr
    calc
      (m : ℝ) * α_step ≤ (N : ℝ) * α_step := mul_le_mul_of_nonneg_right hm_le_N hα_nonneg
      _ = ((N : ℝ) * h) * B_bound := by dsimp only [α_step]; ring
      _ = ((b - a) / 3) * B_bound := by rw [hNh]
  have hforcing_le :
      (m : ℝ) * β_step ≤
        ((b - a) / 3) * (K_GL + 3 * L_f * (1 + A_bound) * K_RK) * h ^ 4 := by
    calc
      (m : ℝ) * β_step ≤ (N : ℝ) * β_step := mul_le_mul_of_nonneg_right hm_le_N hβ_nonneg
      _ = ((N : ℝ) * h) * (K_GL + 3 * L_f * (1 + A_bound) * K_RK) * h ^ 4 := by
            dsimp only [β_step]; ring
      _ = ((b - a) / 3) * (K_GL + 3 * L_f * (1 + A_bound) * K_RK) * h ^ 4 := by rw [hNh]
  calc
    E m ≤ Real.exp ((m : ℝ) * α_step) * ((m : ℝ) * β_step) := hgron
    _ ≤ Real.exp (((b - a) / 3) * B_bound) *
          (((b - a) / 3) * (K_GL + 3 * L_f * (1 + A_bound) * K_RK) * h ^ 4) :=
        mul_le_mul hexp_le hforcing_le (mul_nonneg (Nat.cast_nonneg m) hβ_nonneg)
          (Real.exp_nonneg _)
    _ = Real.exp (((b - a) / 3) * B_bound) * ((b - a) / 3) *
          (K_GL + 3 * L_f * (1 + A_bound) * K_RK) * h ^ 4 := by ring

/-- Fourth-order bound on the inter-block Gauss–Legendre feedback channel
$h \sum_{q=0}^{N-1} B_{3(q+1)} \Delta_{3q}$: since each $|\Delta_{3q}| \le C_{\mathrm{GL}} h^4$
and $N h = (b - a)/3$,
$|h \sum_{q=0}^{N-1} B_{3(q+1)} \Delta_{3q}| \le
\frac{b - a}{3} B_{\mathrm{bound}} C_{\mathrm{GL}} h^4$. -/
theorem abs_rk3gl2FeedbackSum_le
    {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a b h h_max y₀ L_f L_F K_GL K_RK : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hh_eq : h = (b - a) / (3 * (N : ℝ)))
    (hh : 0 ≤ h) (hhmax : h ≤ h_max)
    (hLf : 0 ≤ L_f) (hLF : 0 ≤ L_F) (hKGL : 0 ≤ K_GL) (hKRK : 0 ≤ K_RK)
    (hfy : ∀ t z, |fy t z| ≤ L_f)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F)
    (hy0 : y 0 = y₀)
    (hblock : ∀ q < N,
      oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * (q + 1)) =
        oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) +
          rk3gl2LocalError f F a h y (3 * (q + 1)) +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h +
          rk3gl2B fy Fy a h ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) * h)
    (hGL_err : ∀ q < N, |rk3gl2LocalError f F a h y (3 * (q + 1))| ≤ K_GL * h ^ 5)
    (hRK_err : ∀ q < N,
      |rk3gl2LocalError f F a h y (3 * q + 1)| ≤ K_RK * h ^ 4 ∧
        |rk3gl2LocalError f F a h y (3 * q + 2)| ≤ K_RK * h ^ 4) :
    let A_bound := 1 + 2 * h_max * L_F
    let B_bound := (3 / 2) * L_f * A_bound * (1 + A_bound)
    let C_GL :=
      Real.exp (((b - a) / 3) * B_bound) * ((b - a) / 3) *
        (K_GL + 3 * L_f * (1 + A_bound) * K_RK)
    |rk3gl2FeedbackSum f fy F Fy a h y₀ y ξ ζ N| ≤
      ((b - a) / 3) * B_bound * C_GL * h ^ 4 := by
  intro A_bound B_bound C_GL
  have hA_nonneg : 0 ≤ A_bound := by dsimp only [A_bound]; nlinarith
  have hB_nonneg : 0 ≤ B_bound := by dsimp only [B_bound]; positivity
  have hsum_le :
      ∑ q ∈ Finset.range N,
          |rk3gl2B fy Fy a h ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)| ≤
        (N : ℝ) * (B_bound * (C_GL * h ^ 4)) := by
    calc
      ∑ q ∈ Finset.range N,
          |rk3gl2B fy Fy a h ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)|
          ≤ ∑ _ ∈ Finset.range N, (B_bound * (C_GL * h ^ 4)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqN : q ≤ N := (Finset.mem_range.mp hq).le
            have hBq := abs_rk3gl2B_le (fy := fy) (Fy := Fy) (a := a) (ξ := ξ) (ζ := ζ)
              hh hhmax hLf hLF hfy hFy q
            have hΔq := abs_rk3gl2GlobalError_three_mul_le hN hh_eq hh hhmax hLf hLF hKGL hKRK
              hfy hFy hy0 hblock hGL_err hRK_err hqN
            rw [abs_mul]
            exact mul_le_mul hBq hΔq (abs_nonneg _) hB_nonneg
      _ = (N : ℝ) * (B_bound * (C_GL * h ^ 4)) := by simp [nsmul_eq_mul]
  rw [rk3gl2FeedbackSum_apply, abs_mul, abs_of_nonneg hh]
  calc
    h * |∑ q ∈ Finset.range N,
          rk3gl2B fy Fy a h ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)|
        ≤ h * ∑ q ∈ Finset.range N,
            |rk3gl2B fy Fy a h ξ ζ (q + 1) *
              oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh
    _ ≤ h * ((N : ℝ) * (B_bound * (C_GL * h ^ 4))) :=
          mul_le_mul_of_nonneg_left hsum_le hh
    _ = ((N : ℝ) * h) * B_bound * C_GL * h ^ 4 := by ring
    _ = ((b - a) / 3) * B_bound * C_GL * h ^ 4 := by
          rw [nat_cast_mul_step_eq hN hh_eq]

private lemma abs_sub_le_of_hasDerivAt_bound
    {F Fy : ℝ → ℝ → ℝ → ℝ} {L_F : ℝ} {t s : ℝ}
    (hFy : ∀ z, |Fy t s z| ≤ L_F)
    (hF_deriv : ∀ z, HasDerivAt (fun z' ↦ F t s z') (Fy t s z) z)
    (z₁ z₂ : ℝ) :
    |F t s z₁ - F t s z₂| ≤ L_F * |z₁ - z₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z' ↦ F t s z') (f' := fun z' ↦ Fy t s z') (s := Set.univ)
    (fun z _ ↦ (hF_deriv z).hasDerivWithinAt)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hFy z)
    convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)
  simpa only [Real.norm_eq_abs] using h

/-- Uniform fourth-order global error bound $|\Delta_n| \le C_{\mathrm{total}} h^4$ across **all**
grid nodes $n \le 3N$ (both Gauss–Legendre nodes $3q$ and interior RK3 nodes $3q + 1, 3q + 2$),
with an explicit constant $C_{\mathrm{total}} \ge 0$ independent of $N$ and $h$. -/
theorem abs_rk3gl2GlobalError_all_nodes_le
    {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a b h h_max y₀ L_f L_F K_GL K_RK : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hh_eq : h = (b - a) / (3 * (N : ℝ)))
    (hh : 0 ≤ h) (hhmax : h ≤ h_max)
    (hLf : 0 ≤ L_f) (hLF : 0 ≤ L_F) (hKGL : 0 ≤ K_GL) (hKRK : 0 ≤ K_RK)
    (hfy : ∀ t z, |fy t z| ≤ L_f)
    (hFy : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F)
    (hF_deriv : ∀ t s z, HasDerivAt (fun z' ↦ F t s z') (Fy t s z) z)
    (hy0 : y 0 = y₀)
    (hblock : ∀ q < N,
      oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * (q + 1)) =
        oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) +
          rk3gl2LocalError f F a h y (3 * (q + 1)) +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h +
          rk3gl2B fy Fy a h ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) * h)
    (hGL_err : ∀ q < N, |rk3gl2LocalError f F a h y (3 * (q + 1))| ≤ K_GL * h ^ 5)
    (hRK_err : ∀ q < N,
      |rk3gl2LocalError f F a h y (3 * q + 1)| ≤ K_RK * h ^ 4 ∧
        |rk3gl2LocalError f F a h y (3 * q + 2)| ≤ K_RK * h ^ 4) :
    let A_bound := 1 + 2 * h_max * L_F
    let B_bound := (3 / 2) * L_f * A_bound * (1 + A_bound)
    let C_GL :=
      Real.exp (((b - a) / 3) * B_bound) * ((b - a) / 3) *
        (K_GL + 3 * L_f * (1 + A_bound) * K_RK)
    let C_total := (1 + A_bound) * K_RK + A_bound ^ 2 * C_GL
    0 ≤ C_total ∧
      ∀ n ≤ 3 * N,
        |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y n| ≤ C_total * h ^ 4 := by
  intro A_bound B_bound C_GL C_total
  have hA1 : 1 ≤ A_bound := by dsimp only [A_bound]; nlinarith
  have hA_nonneg : 0 ≤ A_bound := by linarith
  have hba_nonneg : 0 ≤ (b - a) / 3 := by
    rw [← nat_cast_mul_step_eq hN hh_eq]
    exact mul_nonneg (Nat.cast_nonneg N) hh
  have hCGL_nonneg : 0 ≤ C_GL := by dsimp only [C_GL]; positivity
  have hCtotal_nonneg : 0 ≤ C_total := by dsimp only [C_total]; positivity
  have hCGL_le : C_GL ≤ C_total := by
    dsimp only [C_total]
    have hA_sq : 1 ≤ A_bound ^ 2 := by nlinarith
    nlinarith
  let C_1 : ℝ := K_RK + A_bound * C_GL
  have hC1_le : C_1 ≤ C_total := by
    dsimp only [C_1, C_total]
    nlinarith
  have hstep_rk : ∀ k : ℕ, (k + 1) % 3 ≠ 0 →
      |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (k + 1)| ≤
        |oneStepLocalError F (rk3gl2Grid a h) y k| +
          A_bound * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| := by
    intro k hk_mod
    have hw_rk :
        rk3gl2Trajectory f F a h y₀ (k + 1) =
          oneStepUpdate F (rk3gl2Grid a h k)
            (rk3gl2Grid a h (k + 1) - rk3gl2Grid a h k)
            (rk3gl2Trajectory f F a h y₀ k) := by
      rw [← rk3gl2Step_def]
      have hmod_k : k % 3 < 3 := Nat.mod_lt k (by omega)
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1) with h0 | h1
      · have hk : k = 3 * (k / 3) := by omega
        rw [hk, rk3gl2Trajectory_three_mul_add_one]
      · have hk : k = 3 * (k / 3) + 1 := by omega
        have hk1 : k + 1 = 3 * (k / 3) + 2 := by omega
        rw [hk1, rk3gl2Trajectory_three_mul_add_two, ← hk]
    have hdiff_x :
        rk3gl2Grid a h (k + 1) - rk3gl2Grid a h k = rk3gl2Step a h k :=
      (rk3gl2Step_def a h k).symm
    have hstep_le : |rk3gl2Step a h k| ≤ 2 * h_max :=
      (abs_rk3gl2Step_le a hh k).trans (by linarith)
    have hlip :
        |F (rk3gl2Grid a h k) (rk3gl2Step a h k) (rk3gl2Trajectory f F a h y₀ k) -
            F (rk3gl2Grid a h k) (rk3gl2Step a h k) (y k)| ≤
          L_F * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| := by
      rw [oneStepGlobalError_apply]
      exact abs_sub_le_of_hasDerivAt_bound
        (fun z ↦ hFy (rk3gl2Grid a h k) (rk3gl2Step a h k) z hstep_le)
        (hF_deriv (rk3gl2Grid a h k) (rk3gl2Step a h k))
        (rk3gl2Trajectory f F a h y₀ k) (y k)
    have hprod :
        |rk3gl2Step a h k *
            (F (rk3gl2Grid a h k) (rk3gl2Step a h k) (rk3gl2Trajectory f F a h y₀ k) -
              F (rk3gl2Grid a h k) (rk3gl2Step a h k) (y k))| ≤
          (2 * h_max * L_F) * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| := by
      rw [abs_mul]
      calc
        |rk3gl2Step a h k| *
            |F (rk3gl2Grid a h k) (rk3gl2Step a h k) (rk3gl2Trajectory f F a h y₀ k) -
              F (rk3gl2Grid a h k) (rk3gl2Step a h k) (y k)|
            ≤ (2 * h_max) * (L_F * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k|) :=
              mul_le_mul hstep_le hlip (abs_nonneg _) (by linarith)
        _ = (2 * h_max * L_F) * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| := by ring
    dsimp only [A_bound]
    calc
      |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (k + 1)|
          ≤ |oneStepLocalError F (rk3gl2Grid a h) y k +
              oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| +
            |(rk3gl2Grid a h (k + 1) - rk3gl2Grid a h k) *
              (F (rk3gl2Grid a h k) (rk3gl2Grid a h (k + 1) - rk3gl2Grid a h k)
                  (rk3gl2Trajectory f F a h y₀ k) -
                F (rk3gl2Grid a h k) (rk3gl2Grid a h (k + 1) - rk3gl2Grid a h k) (y k))| := by
            rw [oneStepGlobalError_succ_eq_sub_add_mul hw_rk]
            exact abs_add_le _ _
      _ ≤ |oneStepLocalError F (rk3gl2Grid a h) y k| +
            |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| +
            (2 * h_max * L_F) * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| := by
            rw [hdiff_x]
            exact add_le_add (abs_add_le _ _) hprod
      _ = |oneStepLocalError F (rk3gl2Grid a h) y k| +
            (1 + 2 * h_max * L_F) * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y k| := by
            ring
  refine ⟨hCtotal_nonneg, fun n hn ↦ ?_⟩
  have hmod : n % 3 < 3 := Nat.mod_lt n (by omega)
  let q : ℕ := n / 3
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · have hn_eq : n = 3 * q := by omega
    have hqN : q ≤ N := by omega
    rw [hn_eq]
    have hGL_q := abs_rk3gl2GlobalError_three_mul_le hN hh_eq hh hhmax hLf hLF hKGL hKRK
      hfy hFy hy0 hblock hGL_err hRK_err hqN
    exact hGL_q.trans (mul_le_mul_of_nonneg_right hCGL_le (pow_nonneg hh 4))
  · have hn_eq : n = 3 * q + 1 := by omega
    have hqN : q < N := by omega
    have hGL_q := abs_rk3gl2GlobalError_three_mul_le hN hh_eq hh hhmax hLf hLF hKGL hKRK
      hfy hFy hy0 hblock hGL_err hRK_err hqN.le
    obtain ⟨he1, _⟩ := hRK_err q hqN
    rw [rk3gl2LocalError_three_mul_add_one] at he1
    have h1_bound :
        |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 1)| ≤ C_1 * h ^ 4 := by
      calc
        |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 1)|
            ≤ |oneStepLocalError F (rk3gl2Grid a h) y (3 * q)| +
                A_bound * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)| :=
              hstep_rk (3 * q) (by omega)
        _ ≤ K_RK * h ^ 4 + A_bound * (C_GL * h ^ 4) :=
              add_le_add he1 (mul_le_mul_of_nonneg_left hGL_q hA_nonneg)
        _ = C_1 * h ^ 4 := by dsimp only [C_1]; ring
    rw [hn_eq]
    exact h1_bound.trans (mul_le_mul_of_nonneg_right hC1_le (pow_nonneg hh 4))
  · have hn_eq : n = 3 * q + 2 := by omega
    have hqN : q < N := by omega
    have hGL_q := abs_rk3gl2GlobalError_three_mul_le hN hh_eq hh hhmax hLf hLF hKGL hKRK
      hfy hFy hy0 hblock hGL_err hRK_err hqN.le
    obtain ⟨he1, he2⟩ := hRK_err q hqN
    rw [rk3gl2LocalError_three_mul_add_one] at he1
    rw [rk3gl2LocalError_three_mul_add_two] at he2
    have h1_bound :
        |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 1)| ≤ C_1 * h ^ 4 := by
      calc
        |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 1)|
            ≤ |oneStepLocalError F (rk3gl2Grid a h) y (3 * q)| +
                A_bound * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q)| :=
              hstep_rk (3 * q) (by omega)
        _ ≤ K_RK * h ^ 4 + A_bound * (C_GL * h ^ 4) :=
              add_le_add he1 (mul_le_mul_of_nonneg_left hGL_q hA_nonneg)
        _ = C_1 * h ^ 4 := by dsimp only [C_1]; ring
    have h2_bound :
        |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 2)| ≤ C_total * h ^ 4 := by
      have hidx : 3 * q + 2 = (3 * q + 1) + 1 := by omega
      rw [hidx]
      calc
        |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y ((3 * q + 1) + 1)|
            ≤ |oneStepLocalError F (rk3gl2Grid a h) y (3 * q + 1)| +
                A_bound * |oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 1)| :=
              hstep_rk (3 * q + 1) (by omega)
        _ ≤ K_RK * h ^ 4 + A_bound * (C_1 * h ^ 4) :=
              add_le_add he2 (mul_le_mul_of_nonneg_left h1_bound hA_nonneg)
        _ = C_total * h ^ 4 := by dsimp only [C_1, C_total]; ring
    rw [hn_eq]
    exact h2_bound

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- **Non-vacuity witness 1 (cubic ODE exactness at Gauss–Legendre nodes)**: for $y'(x) = 4x^3$
($f(x, y) = 4x^3$, $y(x) = x^4$) on $[0, 1]$ with $N = 2$ ($h = 1/6$), 2-point Gauss–Legendre
quadrature (`gl2_exact_on_cubics`) yields zero local error $\varepsilon_{3(q+1)} = 0$ at every
Gauss–Legendre node ($q = 0, 1$) and exact global value $w_6 = 1 = y(1)$, while the interior
Ralston RK3 step has exact nonzero local error $\varepsilon_1 = -\frac{1}{12} h_0^4 \ne 0$. -/
theorem rk3gl2_cubic_exact_gl_witness :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ 4 * x ^ 3
    let F : ℝ → ℝ → ℝ → ℝ := fun t s z ↦ rk3Increment f s t z
    let y : ℕ → ℝ := fun n ↦ (rk3gl2Grid 0 (1 / 6) n) ^ 4
    (∀ q < 2, rk3gl2LocalError f F 0 (1 / 6) y (3 * (q + 1)) = 0) ∧
      rk3gl2Trajectory f F 0 (1 / 6) 0 6 = 1 ∧
      rk3gl2LocalError f F 0 (1 / 6) y 1 =
        -(1 / 12) * (((3 - Real.sqrt 3) / 2) * (1 / 6)) ^ 4 ∧
      rk3gl2LocalError f F 0 (1 / 6) y 1 ≠ 0 := by
  intro f F y
  have hgl_block : ∀ q : ℕ,
      (1 / 6 : ℝ) *
          (gl2Weight * (4 * (rk3gl2Grid 0 (1 / 6) (3 * q + 1)) ^ 3) +
            gl2Weight * (4 * (rk3gl2Grid 0 (1 / 6) (3 * q + 2)) ^ 3)) =
        (rk3gl2Grid 0 (1 / 6) (3 * (q + 1))) ^ 4 - (rk3gl2Grid 0 (1 / 6) (3 * q)) ^ 4 := by
    intro q
    let u : ℝ := rk3gl2Grid 0 (1 / 6) (3 * q)
    let v : ℝ := rk3gl2Grid 0 (1 / 6) (3 * (q + 1))
    let p : ℝ[X] := Polynomial.C 4 * Polynomial.X ^ 3
    have hp_deg : p.natDegree ≤ 3 := by
      calc
        p.natDegree ≤ (Polynomial.C (4 : ℝ)).natDegree + (Polynomial.X ^ 3 : ℝ[X]).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 0 + 3 := by simp
        _ = 3 := zero_add 3
    have hexact := gl2_exact_on_cubics u v p hp_deg
    have hstep : gl2Step u v = 1 / 6 := by
      dsimp only [u, v]
      rw [gl2Step_apply, rk3gl2Grid_three_mul, rk3gl2Grid_three_mul, Nat.cast_add, Nat.cast_one]
      ring
    have hn0 : gl2Node u v 0 = rk3gl2Grid 0 (1 / 6) (3 * q + 1) := by
      dsimp only [u, v]
      rw [gl2Node_apply, gl2RefNode_zero, rk3gl2Grid_three_mul, rk3gl2Grid_three_mul,
        rk3gl2Grid_three_mul_add_one, Nat.cast_add, Nat.cast_one]
      ring
    have hn1 : gl2Node u v 1 = rk3gl2Grid 0 (1 / 6) (3 * q + 2) := by
      dsimp only [u, v]
      rw [gl2Node_apply, gl2RefNode_one, rk3gl2Grid_three_mul, rk3gl2Grid_three_mul,
        rk3gl2Grid_three_mul_add_two, Nat.cast_add, Nat.cast_one]
      ring
    have hint : ∫ x in u..v, p.eval x = v ^ 4 - u ^ 4 := by
      have hp_eval : (fun x ↦ p.eval x) = fun x : ℝ ↦ 4 * x ^ 3 := by
        ext x
        simp [p]
      rw [hp_eval, intervalIntegral.integral_const_mul, integral_pow]
      ring
    rw [hint, hstep, hn0, hn1] at hexact
    have hp_x1 : p.eval (rk3gl2Grid 0 (1 / 6) (3 * q + 1)) =
        4 * (rk3gl2Grid 0 (1 / 6) (3 * q + 1)) ^ 3 := by
      simp [p]
    have hp_x2 : p.eval (rk3gl2Grid 0 (1 / 6) (3 * q + 2)) =
        4 * (rk3gl2Grid 0 (1 / 6) (3 * q + 2)) ^ 3 := by
      simp [p]
    rw [hp_x1, hp_x2] at hexact
    exact hexact.symm
  have hgl_err : ∀ q : ℕ,
      rk3gl2LocalError f F 0 (1 / 6) y (3 * (q + 1)) = 0 := by
    intro q
    rw [rk3gl2LocalError_three_mul_add_three]
    dsimp only [f, y]
    rw [hgl_block q]
    ring
  have hw3 : rk3gl2Trajectory f F 0 (1 / 6) 0 3 =
      (rk3gl2Grid 0 (1 / 6) 3) ^ 4 := by
    have h3 : (3 : ℕ) = 3 * (0 + 1) := rfl
    rw [h3, rk3gl2Trajectory_three_mul_add_three, rk3gl2Trajectory_zero]
    dsimp only [f]
    rw [hgl_block 0, rk3gl2Grid_zero]
    ring
  have hw6 : rk3gl2Trajectory f F 0 (1 / 6) 0 6 = 1 := by
    have h6 : (6 : ℕ) = 3 * (1 + 1) := rfl
    rw [h6, rk3gl2Trajectory_three_mul_add_three, hw3]
    dsimp only [f]
    rw [hgl_block 1, rk3gl2Grid_three_mul]
    norm_num
  have he1_eq : rk3gl2LocalError f F 0 (1 / 6) y 1 =
      -(1 / 12) * (((3 - Real.sqrt 3) / 2) * (1 / 6)) ^ 4 := by
    have h1 : (1 : ℕ) = 3 * 0 + 1 := rfl
    conv_lhs => rw [h1, rk3gl2LocalError_three_mul_add_one, oneStepLocalError_apply]
    dsimp only [F, y, f]
    rw [rk3gl2Grid_zero, rk3gl2Grid_three_mul_add_one,
      rk3Increment_apply, rk3Stage1_apply, rk3Stage3_apply, rk3Stage2_apply]
    simp only [Nat.cast_zero]
    ring
  have he1_ne : rk3gl2LocalError f F 0 (1 / 6) y 1 ≠ 0 := by
    rw [he1_eq]
    have hstep_pos : 0 < ((3 - Real.sqrt 3) / 2) * (1 / 6 : ℝ) := by
      have hsqrt_lt : Real.sqrt 3 < 3 := by
        calc
          Real.sqrt 3 ≤ 2 := sqrt_three_le_two
          _ < 3 := by norm_num
      linarith
    have hpow_pos : 0 < (((3 - Real.sqrt 3) / 2) * (1 / 6 : ℝ)) ^ 4 := pow_pos hstep_pos 4
    linarith
  exact ⟨fun q _ ↦ hgl_err q, hw6, he1_eq, he1_ne⟩

/-- **Non-vacuity witness 2 (linear autonomous ODE $y'(x) = y$ on $[0, 1]$)**: for $f(x, y) = y$,
$f_y(x, y) = 1$, $N = 2$ ($h = 1/6$), and $h_{\max} \ge 1/6$, all differentiability and
bounded-stepsize derivative bounds ($L_f = 1$, $L_F = 1 + h_{\max} + \frac{2}{3} h_{\max}^2$
for $|s| \le 2 h_{\max}$) hold simultaneously with strictly positive inter-block feedback
$B_6 > 0$, non-trivial numerical trajectory $w_6 \ne 0$, and direct joint instantiation of the
feedback-channel and all-nodes $O(h^4)$ convergence theorems. -/
theorem rk3gl2_linear_ode_nonvacuity_witness {h_max : ℝ} (hhmax : 1 / 6 ≤ h_max) :
    let f : ℝ → ℝ → ℝ := fun _ y ↦ y
    let fy : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let F : ℝ → ℝ → ℝ → ℝ := fun t s z ↦ rk3Increment f s t z
    let Fy : ℝ → ℝ → ℝ → ℝ := fun t s z ↦ rk3IncrementDerivY f fy s t z
    let y : ℕ → ℝ := fun n ↦ Real.exp (rk3gl2Grid 0 (1 / 6) n)
    let L_f : ℝ := 1
    let L_F : ℝ := 1 + h_max + (2 / 3) * h_max ^ 2
    (∀ t z, HasDerivAt (fun z' ↦ f t z') (fy t z) z) ∧
      (∀ t s z, HasDerivAt (fun z' ↦ F t s z') (Fy t s z) z) ∧
      (∀ t z, |fy t z| ≤ L_f) ∧
      (∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F) ∧
      (∀ k, |Fy (rk3gl2Grid 0 (1 / 6) k) (rk3gl2Step 0 (1 / 6) k) 0| ≤ L_F) ∧
      (∀ ξ ζ : ℕ → ℝ, 0 < rk3gl2B fy Fy 0 (1 / 6) ξ ζ 2) ∧
      rk3gl2Trajectory f F 0 (1 / 6) 1 6 ≠ 0 ∧
      ∃ (ξ ζ : ℕ → ℝ) (K_GL K_RK : ℝ),
        0 ≤ K_GL ∧ 0 ≤ K_RK ∧
        let A_bound := 1 + 2 * h_max * L_F
        let B_bound := (3 / 2) * L_f * A_bound * (1 + A_bound)
        let C_GL :=
          Real.exp (((1 - 0) / 3) * B_bound) * ((1 - 0) / 3) *
            (K_GL + 3 * L_f * (1 + A_bound) * K_RK)
        let C_total := (1 + A_bound) * K_RK + A_bound ^ 2 * C_GL
        |rk3gl2FeedbackSum f fy F Fy 0 (1 / 6) 1 y ξ ζ 2| ≤
          ((1 - 0) / 3) * B_bound * C_GL * (1 / 6) ^ 4 ∧
        ∀ n ≤ 6,
          |oneStepGlobalError (rk3gl2Trajectory f F 0 (1 / 6) 1) y n| ≤
            C_total * (1 / 6) ^ 4 := by
  intro f fy F Fy y L_f L_F
  have hf_deriv : ∀ t z, HasDerivAt (fun z' ↦ f t z') (fy t z) z := fun _ z ↦ hasDerivAt_id z
  have hF_eq : ∀ t s z, F t s z = z * (1 + s / 2 + s ^ 2 / 6) := by
    intro t s z
    dsimp only [F, f]
    rw [rk3Increment_apply, rk3Stage1_apply, rk3Stage3_apply, rk3Stage2_apply]
    ring
  have hFy_eq : ∀ t s z, Fy t s z = 1 + s / 2 + s ^ 2 / 6 := by
    intro t s z
    dsimp only [Fy, f, fy]
    rw [rk3IncrementDerivY_apply]
    ring
  have hF_deriv : ∀ t s z, HasDerivAt (fun z' ↦ F t s z') (Fy t s z) z := by
    intro t s z
    have hfun : (fun z' ↦ F t s z') = fun z' ↦ z' * (1 + s / 2 + s ^ 2 / 6) :=
      funext (hF_eq t s)
    rw [hfun, hFy_eq]
    simpa using (hasDerivAt_id z).mul_const (1 + s / 2 + s ^ 2 / 6)
  have hFy_bound : ∀ t s z, |s| ≤ 2 * h_max → |Fy t s z| ≤ L_F := by
    intro t s z hs
    rw [hFy_eq]
    dsimp only [L_F]
    have hs_nonneg : 0 ≤ |s| := abs_nonneg s
    have hsq : s ^ 2 ≤ (2 * h_max) ^ 2 := by
      calc
        s ^ 2 = |s| ^ 2 := (sq_abs s).symm
        _ ≤ (2 * h_max) ^ 2 := pow_le_pow_left₀ hs_nonneg hs 2
    have hpoly_nonneg : 0 ≤ 1 + s / 2 + s ^ 2 / 6 := by
      have : (s + 3 / 2) ^ 2 ≥ 0 := sq_nonneg (s + 3 / 2)
      linarith
    rw [abs_of_nonneg hpoly_nonneg]
    have hs_le : s ≤ 2 * h_max := (le_abs_self s).trans hs
    linarith
  have hFy_step : ∀ k, |Fy (rk3gl2Grid 0 (1 / 6) k) (rk3gl2Step 0 (1 / 6) k) 0| ≤ L_F := by
    intro k
    refine hFy_bound _ _ _ ?_
    have hstep := abs_rk3gl2Step_le 0 (by norm_num : (0 : ℝ) ≤ 1 / 6) k
    linarith
  have hB6_pos : ∀ ξ ζ : ℕ → ℝ, 0 < rk3gl2B fy Fy 0 (1 / 6) ξ ζ 2 := by
    intro ξ ζ
    have h2 : (2 : ℕ) = 1 + 1 := rfl
    rw [h2, rk3gl2B_succ]
    dsimp only [fy]
    have hw : (0 : ℝ) < gl2Weight := by rw [gl2Weight_def]; norm_num
    have hα_pos : ∀ k : ℕ, 0 < rk3gl2Alpha Fy 0 (1 / 6) ξ k := by
      intro k
      rw [rk3gl2Alpha_apply, hFy_eq]
      have hs := rk3gl2Step_nonneg 0 (by norm_num : (0 : ℝ) ≤ 1 / 6) k
      have hsq : 0 ≤ (rk3gl2Step 0 (1 / 6) k) ^ 2 := sq_nonneg _
      nlinarith
    have hα3 := hα_pos (3 * 1)
    have hα4 := hα_pos (3 * 1 + 1)
    positivity
  have hw_pos : ∀ n : ℕ, 0 < rk3gl2Trajectory f F 0 (1 / 6) 1 n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [rk3gl2Trajectory_zero]
        norm_num
      | succ n =>
        have hmod : (n + 1) % 3 < 3 := Nat.mod_lt (n + 1) (by omega)
        rcases (by omega : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2) with h0 | h1 | h2
        · let q : ℕ := (n + 1) / 3 - 1
          have hsucc : n + 1 = 3 * (q + 1) := by omega
          rw [hsucc, rk3gl2Trajectory_three_mul_add_three]
          have hw0 := ih (3 * q) (by omega)
          have hw1 := ih (3 * q + 1) (by omega)
          have hw2 := ih (3 * q + 2) (by omega)
          have hw_wt : (0 : ℝ) < gl2Weight := by rw [gl2Weight_def]; norm_num
          dsimp only [f]
          positivity
        · let q : ℕ := (n + 1) / 3
          have hsucc : n + 1 = 3 * q + 1 := by omega
          rw [hsucc, rk3gl2Trajectory_three_mul_add_one, oneStepUpdate_apply, hF_eq]
          have hwn := ih (3 * q) (by omega)
          have hs := rk3gl2Step_nonneg 0 (by norm_num : (0 : ℝ) ≤ 1 / 6) (3 * q)
          have hsq : 0 ≤ (rk3gl2Step 0 (1 / 6) (3 * q)) ^ 2 := sq_nonneg _
          have hfac :
              0 < 1 + rk3gl2Step 0 (1 / 6) (3 * q) / 2 +
                (rk3gl2Step 0 (1 / 6) (3 * q)) ^ 2 / 6 := by
            nlinarith
          positivity
        · let q : ℕ := (n + 1) / 3
          have hsucc : n + 1 = 3 * q + 2 := by omega
          rw [hsucc, rk3gl2Trajectory_three_mul_add_two, oneStepUpdate_apply, hF_eq]
          have hwn := ih (3 * q + 1) (by omega)
          have hs := rk3gl2Step_nonneg 0 (by norm_num : (0 : ℝ) ≤ 1 / 6) (3 * q + 1)
          have hsq : 0 ≤ (rk3gl2Step 0 (1 / 6) (3 * q + 1)) ^ 2 := sq_nonneg _
          have hfac :
              0 < 1 + rk3gl2Step 0 (1 / 6) (3 * q + 1) / 2 +
                (rk3gl2Step 0 (1 / 6) (3 * q + 1)) ^ 2 / 6 := by
            nlinarith
          positivity
  have hfy_bound : ∀ t z, |fy t z| ≤ L_f := fun _ _ ↦ by dsimp only [fy, L_f]; norm_num
  have hLf_nn : 0 ≤ L_f := by dsimp only [L_f]; norm_num
  have hLF_nn : 0 ≤ L_F := by dsimp only [L_F]; positivity
  have hy0 : y 0 = 1 := by simp [y]
  obtain ⟨ξ, ζ, hlin⟩ :=
    exists_isRK3GL2Linearization f fy F Fy hf_deriv hF_deriv 0 (1 / 6) 1 y 2
  have hblock : ∀ q < 2,
      oneStepGlobalError (rk3gl2Trajectory f F 0 (1 / 6) 1) y (3 * (q + 1)) =
        oneStepGlobalError (rk3gl2Trajectory f F 0 (1 / 6) 1) y (3 * q) +
          rk3gl2LocalError f F 0 (1 / 6) y (3 * (q + 1)) +
          rk3gl2A fy Fy 0 (1 / 6) (rk3gl2LocalError f F 0 (1 / 6) y) ξ ζ q * (1 / 6) +
          rk3gl2B fy Fy 0 (1 / 6) ξ ζ (q + 1) *
            oneStepGlobalError (rk3gl2Trajectory f F 0 (1 / 6) 1) y (3 * q) * (1 / 6) := by
    intro q hq
    exact rk3gl2GlobalError_three_mul_succ hlin hq
  let K_GL : ℝ :=
    max |rk3gl2LocalError f F 0 (1 / 6) y 3| |rk3gl2LocalError f F 0 (1 / 6) y 6| / (1 / 6 : ℝ) ^ 5
  let K_RK : ℝ :=
    max (max |rk3gl2LocalError f F 0 (1 / 6) y 1| |rk3gl2LocalError f F 0 (1 / 6) y 2|)
      (max |rk3gl2LocalError f F 0 (1 / 6) y 4| |rk3gl2LocalError f F 0 (1 / 6) y 5|) /
      (1 / 6 : ℝ) ^ 4
  have hKGL_nn : 0 ≤ K_GL := by dsimp only [K_GL]; positivity
  have hKRK_nn : 0 ≤ K_RK := by dsimp only [K_RK]; positivity
  have hGL_err : ∀ q < 2,
      |rk3gl2LocalError f F 0 (1 / 6) y (3 * (q + 1))| ≤ K_GL * (1 / 6 : ℝ) ^ 5 := by
    intro q hq
    dsimp only [K_GL]
    rw [div_mul_cancel₀ _ (by norm_num)]
    interval_cases q
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hRK_err : ∀ q < 2,
      |rk3gl2LocalError f F 0 (1 / 6) y (3 * q + 1)| ≤ K_RK * (1 / 6 : ℝ) ^ 4 ∧
        |rk3gl2LocalError f F 0 (1 / 6) y (3 * q + 2)| ≤ K_RK * (1 / 6 : ℝ) ^ 4 := by
    intro q hq
    dsimp only [K_RK]
    rw [div_mul_cancel₀ _ (by norm_num)]
    interval_cases q
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _)⟩
    · exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  have hfb := abs_rk3gl2FeedbackSum_le (N := 2) (a := 0) (b := 1) (h := 1 / 6)
    (h_max := h_max) (y₀ := 1) (L_f := L_f) (L_F := L_F) (K_GL := K_GL) (K_RK := K_RK)
    (by omega) (by norm_num) (by norm_num) hhmax hLf_nn hLF_nn hKGL_nn hKRK_nn
    hfy_bound hFy_bound hy0 hblock hGL_err hRK_err
  have hall := abs_rk3gl2GlobalError_all_nodes_le (N := 2) (a := 0) (b := 1) (h := 1 / 6)
    (h_max := h_max) (y₀ := 1) (L_f := L_f) (L_F := L_F) (K_GL := K_GL) (K_RK := K_RK)
    (by omega) (by norm_num) (by norm_num) hhmax hLf_nn hLF_nn hKGL_nn hKRK_nn
    hfy_bound hFy_bound hF_deriv hy0 hblock hGL_err hRK_err
  refine ⟨hf_deriv, hF_deriv, hfy_bound, hFy_bound, hFy_step, hB6_pos, (hw_pos 6).ne',
    ξ, ζ, K_GL, K_RK, hKGL_nn, hKRK_nn, hfb, ?_⟩
  simpa using hall.2

end Papers.arxiv_2408_07186
