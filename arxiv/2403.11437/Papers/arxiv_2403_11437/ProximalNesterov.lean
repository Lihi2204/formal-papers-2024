module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, and Zaiwen Wen, "Formalization of
Complexity Analysis of the First-order Algorithms for Convex Optimization", arXiv:2403.11437,
https://arxiv.org/abs/2403.11437v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2403_11437/README.md. -/

public import Papers.arxiv_2403_11437.SubgradientProximal

import Papers.arxiv_2403_11437.ConvexSmooth

/-!
# Proximal Gradient and Nesterov Accelerated Composite Methods on Hilbert Spaces

Convergence complexity analysis for composite convex optimization problems `min_x f(x) + h(x)` on
arbitrary real Hilbert spaces (without `ProperSpace` or finite-dimensionality restrictions), where
`f : E → ℝ` is convex with `L`-Lipschitz continuous gradient `f'` and `h : E → ℝ` is convex and
possibly nonsmooth, adapting Sections 2.2, 8.3, and 8.4 of Li, Wang, He, Wu, Xu, and Wen
(`arXiv:2403.11437v1`):

1. **Three-point proximal-gradient inequalities**: exact quadratic residual bound
   `Papers.arxiv_2403_11437.proximal_gradient_three_point_sub`, step-size-controlled three-point
   inequality `Papers.arxiv_2403_11437.proximal_gradient_three_point`, and sufficient objective
   descent `Papers.arxiv_2403_11437.proximal_gradient_descent`.
2. **Proximal gradient method (ISTA)**: algorithmic typeclass
   `Papers.arxiv_2403_11437.ProximalGradientMethod`, canonical Hilbert-space constructor
   `Papers.arxiv_2403_11437.proximalGradientMethodOfComposite`, objective monotonicity
   `Papers.arxiv_2403_11437.proximal_gradient_method_antitone`, and `O(1 / k)` suboptimality
   rate `Papers.arxiv_2403_11437.proximal_gradient_method_converge` (along with
   arbitrary-reference and `k + 1` variants).
3. **First Nesterov acceleration (FISTA)**: general variable-parameter class
   `Papers.arxiv_2403_11437.NesterovFirstGeneral` and Lyapunov `O(γ_k^2 / t_k)` convergence
   theorem `Papers.arxiv_2403_11437.nesterov_first_general_converge`, fixed-parameter
   specialization `Papers.arxiv_2403_11437.NesterovFirst` with
   `Papers.arxiv_2403_11437.instNesterovFirstGeneralOfFixed` and canonical constructor
   `Papers.arxiv_2403_11437.nesterovFirstOfComposite`, and `O(1 / (k + 2)^2)` convergence
   theorems `Papers.arxiv_2403_11437.nesterov_first_fix_stepsize_converge` and
   `Papers.arxiv_2403_11437.nesterov_first_const_stepsize_converge`.
4. **Second Nesterov acceleration (Tseng three-sequence form)**: general variable-parameter class
   `Papers.arxiv_2403_11437.NesterovSecondGeneral` and Lyapunov convergence theorem
   `Papers.arxiv_2403_11437.nesterov_second_general_converge`, fixed-parameter specialization
   `Papers.arxiv_2403_11437.NesterovSecond` with
   `Papers.arxiv_2403_11437.instNesterovSecondGeneralOfFixed` and canonical constructor
   `Papers.arxiv_2403_11437.nesterovSecondOfComposite`, and `O(1 / (k + 2)^2)` convergence
   theorems `Papers.arxiv_2403_11437.nesterov_second_fix_stepsize_converge` and
   `Papers.arxiv_2403_11437.nesterov_second_const_stepsize_converge`.
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: simultaneous non-degenerate composite
   witness `Papers.arxiv_2403_11437.composite_quadratic_norm_fin2_witness`
   (`f(x) = x_0^2 + 2 x_1^2`, `h(x) = ‖x‖`) and small-step sharpness counterexample
   `Papers.arxiv_2403_11437.nesterov_small_stepsize_counterexample`.

## Main declarations

* `Papers.arxiv_2403_11437.proximal_gradient_three_point_sub`,
  `Papers.arxiv_2403_11437.proximal_gradient_three_point`,
  `Papers.arxiv_2403_11437.proximal_gradient_descent`: three-point proximal-gradient and descent
  inequalities.
* `Papers.arxiv_2403_11437.ProximalGradientMethod`,
  `Papers.arxiv_2403_11437.proximalGradientMethodOfComposite`,
  `Papers.arxiv_2403_11437.proximal_gradient_method_antitone`,
  `Papers.arxiv_2403_11437.proximal_gradient_method_converge_any_ref`,
  `Papers.arxiv_2403_11437.proximal_gradient_method_converge`,
  `Papers.arxiv_2403_11437.proximal_gradient_method_converge_succ`: proximal gradient method and
  `O(1 / k)` complexity bounds.
* `Papers.arxiv_2403_11437.NesterovFirstGeneral`, `Papers.arxiv_2403_11437.NesterovFirst`,
  `Papers.arxiv_2403_11437.instNesterovFirstGeneralOfFixed`,
  `Papers.arxiv_2403_11437.nesterovFirstOfComposite`,
  `Papers.arxiv_2403_11437.nesterov_first_general_converge`,
  `Papers.arxiv_2403_11437.nesterov_first_const_stepsize_converge`,
  `Papers.arxiv_2403_11437.nesterov_first_fix_stepsize_converge`: first Nesterov acceleration
  (FISTA) and `O(1 / k^2)` complexity bounds.
* `Papers.arxiv_2403_11437.NesterovSecondGeneral`, `Papers.arxiv_2403_11437.NesterovSecond`,
  `Papers.arxiv_2403_11437.instNesterovSecondGeneralOfFixed`,
  `Papers.arxiv_2403_11437.nesterovSecondOfComposite`,
  `Papers.arxiv_2403_11437.nesterov_second_general_converge`,
  `Papers.arxiv_2403_11437.nesterov_second_const_stepsize_converge`,
  `Papers.arxiv_2403_11437.nesterov_second_fix_stepsize_converge`: second Nesterov acceleration
  and `O(1 / k^2)` complexity bounds.
* `Papers.arxiv_2403_11437.composite_quadratic_norm_fin2_witness`,
  `Papers.arxiv_2403_11437.nesterov_small_stepsize_counterexample`: concrete two-dimensional
  Euclidean composite witnesses.

## Source correspondence

From `sn-article.tex` (`arXiv:2403.11437v1`, established on arbitrary real Hilbert spaces without
the `[ProperSpace E]` restriction noted on line 760):

* Section 2.2 and Section 8.3
  (`\label{sec: proximal gradient method}`, Assumption 2 `\label{assumption}`, Theorem 9):
  `Papers.arxiv_2403_11437.proximal_gradient_three_point`,
  `Papers.arxiv_2403_11437.ProximalGradientMethod`,
  `Papers.arxiv_2403_11437.proximalGradientMethodOfComposite`,
  `Papers.arxiv_2403_11437.proximal_gradient_method_converge`.
* Section 2.2 and Section 8.4 (Theorem 10):
  `Papers.arxiv_2403_11437.NesterovFirstGeneral`, `Papers.arxiv_2403_11437.NesterovFirst`,
  `Papers.arxiv_2403_11437.instNesterovFirstGeneralOfFixed`,
  `Papers.arxiv_2403_11437.nesterovFirstOfComposite`,
  `Papers.arxiv_2403_11437.nesterov_first_general_converge`,
  `Papers.arxiv_2403_11437.nesterov_first_const_stepsize_converge`,
  `Papers.arxiv_2403_11437.nesterov_first_fix_stepsize_converge`.
* Section 2.2 and Section 8.4 (Theorem 11):
  `Papers.arxiv_2403_11437.NesterovSecondGeneral`, `Papers.arxiv_2403_11437.NesterovSecond`,
  `Papers.arxiv_2403_11437.instNesterovSecondGeneralOfFixed`,
  `Papers.arxiv_2403_11437.nesterovSecondOfComposite`,
  `Papers.arxiv_2403_11437.nesterov_second_general_converge`,
  `Papers.arxiv_2403_11437.nesterov_second_const_stepsize_converge`,
  `Papers.arxiv_2403_11437.nesterov_second_fix_stepsize_converge`.

## Formalization Notes

* **Typographical `lstlisting` identifier truncations (Section 8.3 line 802, Section 8.4 line
  825):** in `proximal_gradient_method_converge` (line 802), `‖ x₀ - alg.x ‖ ^ 2` truncates
  `alg.xm` (`alg.x : ℕ → E`), whereas Theorem 9 (line 795) writes `‖x^0 - x^*‖^2`; in
  `Nesterov_first_fix_stepsize_converge` (line 825), `alg.xm` appears in place of the theorem
  parameter `xm` (`Nesterov_first` has no `xm` field, unlike `Nesterov_second_fix_stepsize_converge`
  on line 850 which uses `xm`). Both theorems are stated with the intended minimizer points
  `alg.xm` and `xm`.
* **Fixed step-size `t ∈ (0, 1 / L]` vs `t = 1 / L` in accelerated rate displays (Section 8.4,
  Theorems 10 and 11, lines 815–819 and 841–845):** while the prose hypotheses allow arbitrary
  fixed step size `t ∈ (0, 1 / L]`, the displayed bound `2 L / (k + 1)^2 * ‖x^0 - x^*‖^2` (for
  `k ≥ 1`) substitutes `1 / t = L` (matching `teq : ∀ n, t n = 1 / l` in the paper's code listings
  on lines 811 and 834). For `t < 1 / L`, the `2 L` constant can fail (see
  `Papers.arxiv_2403_11437.nesterov_small_stepsize_counterexample`), whereas the sharp general
  fixed-step bound is `2 / (t * (k + 2)^2) * ‖x_0 - x^*‖^2` at `x (k + 1)` (`k : ℕ`), proved in
  `Papers.arxiv_2403_11437.nesterov_first_const_stepsize_converge` and
  `Papers.arxiv_2403_11437.nesterov_second_const_stepsize_converge`.
-/

@[expose] public section

namespace Papers.arxiv_2403_11437

open Set
open scoped InnerProductSpace NNReal

/-! ### Private algebraic and arithmetic helpers -/

section PrivateHelpers

private lemma two_mul_inner_sub_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y xNext z : E) :
    2 * ⟪y - xNext, xNext - z⟫_ℝ =
      ‖y - z‖ ^ 2 - ‖xNext - z‖ ^ 2 - ‖xNext - y‖ ^ 2 := by
  have hsplit : y - z = (y - xNext) + (xNext - z) := (sub_add_sub_cancel y xNext z).symm
  rw [hsplit, norm_add_sq_real, norm_sub_rev xNext y]
  ring

private lemma gamma_ratio_step_le (m : ℕ) :
    (1 - (2 : ℝ) / ((m : ℝ) + 3)) / ((2 : ℝ) / ((m : ℝ) + 3)) ^ 2 ≤
      1 / ((2 : ℝ) / ((m : ℝ) + 2)) ^ 2 := by
  have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hlhs :
      (1 - (2 : ℝ) / ((m : ℝ) + 3)) / ((2 : ℝ) / ((m : ℝ) + 3)) ^ 2 =
        ((m : ℝ) + 1) * ((m : ℝ) + 3) / 4 := by
    field_simp [hm3.ne']
    ring
  have hrhs : 1 / ((2 : ℝ) / ((m : ℝ) + 2)) ^ 2 = ((m : ℝ) + 2) ^ 2 / 4 := by
    field_simp [hm2.ne']
    ring
  rw [hlhs, hrhs]
  linarith

private lemma gamma_sq_div_two_inv_eq {l t γ : ℝ} {k : ℕ} (hl : 0 < l) (ht : t = 1 / l)
    (hγ : γ = 2 / (2 + (k : ℝ))) :
    γ ^ 2 / (2 * t) = 2 * l / ((k : ℝ) + 2) ^ 2 := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk2' : (2 : ℝ) + (k : ℝ) = (k : ℝ) + 2 := add_comm 2 (k : ℝ)
  rw [ht, hγ, hk2']
  field_simp [hl.ne', hk2.ne']

private lemma gamma_sq_div_two_step_eq {t γ : ℝ} {k : ℕ} (ht : t ≠ 0)
    (hγ : γ = 2 / (2 + (k : ℝ))) :
    γ ^ 2 / (2 * t) = 2 / (t * ((k : ℝ) + 2) ^ 2) := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk2' : (2 : ℝ) + (k : ℝ) = (k : ℝ) + 2 := add_comm 2 (k : ℝ)
  rw [hγ, hk2']
  field_simp [ht, hk2.ne']

end PrivateHelpers

/-! ### Fundamental three-point proximal-gradient inequalities -/

section ThreePoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Tightened three-point proximal-gradient inequality on a real Hilbert space: if `f` and `h` are
convex on `Set.univ`, `f` has `L`-Lipschitz gradient `f'`, `0 < t`, and `xNext` satisfies
`proxProp (t • h) (y - t • f' y) xNext`, then for every reference point `z : E`,
`f xNext + h xNext - (f z + h z) ≤ 1 / (2 * t) * (‖y - z‖ ^ 2 - ‖xNext - z‖ ^ 2) -
  (1 / (2 * t) - (L : ℝ) / 2) * ‖xNext - y‖ ^ 2`. -/
theorem proximal_gradient_three_point_sub {f h : E → ℝ} {f' : E → E} {L : ℝ≥0} {t : ℝ}
    {y xNext : E} (convf : ConvexOn ℝ Set.univ f) (convh : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ w, HasGradientAt f (f' w) w) (hsmooth : LipschitzWith L f') (ht_pos : 0 < t)
    (hprox : proxProp (t • h) (y - t • f' y) xNext) (z : E) :
    f xNext + h xNext - (f z + h z) ≤
      1 / (2 * t) * (‖y - z‖ ^ 2 - ‖xNext - z‖ ^ 2) -
        (1 / (2 * t) - (L : ℝ) / 2) * ‖xNext - y‖ ^ 2 := by
  have hf_conv : f y + ⟪f' y, z - y⟫_ℝ ≤ f z :=
    (convex_first_order_condition_iff convex_univ (fun w _ ↦ hgrad w)).mp convf y trivial z trivial
  have hf_smooth : f xNext ≤ f y + ⟪f' y, xNext - y⟫_ℝ + (L : ℝ) / 2 * ‖xNext - y‖ ^ 2 :=
    lipschitz_continuous_upper_bound_gradient hgrad hsmooth y xNext
  have hsub_mem : (1 / t) • (y - t • f' y - xNext) ∈ subderivAt h xNext :=
    (prox_smul_iff_subderiv ht_pos convh (y - t • f' y) xNext).mp hprox
  have hh_sub : h xNext + ⟪(1 / t) • (y - t • f' y - xNext), z - xNext⟫_ℝ ≤ h z :=
    (hasSubgradientAt_iff.mp (mem_subderivAt.mp hsub_mem)) z
  have hvec : (1 / t) • (y - t • f' y - xNext) = (1 / t) • (y - xNext) - f' y := by
    have hsplit : y - t • f' y - xNext = (y - xNext) - t • f' y := by abel
    rw [hsplit, smul_sub, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul]
  rw [hvec, inner_sub_left, real_inner_smul_left] at hh_sub
  have hinner_f : ⟪f' y, xNext - y⟫_ℝ - ⟪f' y, z - y⟫_ℝ + ⟪f' y, z - xNext⟫_ℝ = 0 := by
    rw [← inner_sub_right, ← inner_add_right]
    have hzero : xNext - y - (z - y) + (z - xNext) = 0 := by abel
    rw [hzero, inner_zero_right]
  have hinner_prox : ⟪y - xNext, z - xNext⟫_ℝ = -⟪y - xNext, xNext - z⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner_prox, mul_neg] at hh_sub
  have htwo := two_mul_inner_sub_eq_norm_sq y xNext z
  have hterm :
      1 / t * ⟪y - xNext, xNext - z⟫_ℝ + (L : ℝ) / 2 * ‖xNext - y‖ ^ 2 =
        1 / (2 * t) * (‖y - z‖ ^ 2 - ‖xNext - z‖ ^ 2) -
          (1 / (2 * t) - (L : ℝ) / 2) * ‖xNext - y‖ ^ 2 := by
    have hprod :
        1 / t * ⟪y - xNext, xNext - z⟫_ℝ = 1 / (2 * t) * (2 * ⟪y - xNext, xNext - z⟫_ℝ) := by
      field_simp [ht_pos.ne']
    rw [hprod, htwo]
    ring
  linarith

/-- Fundamental three-point proximal-gradient inequality on a real Hilbert space: if `f` and `h`
are convex on `Set.univ`, `f` has `L`-Lipschitz gradient `f'`, `0 < t`, `t * (L : ℝ) ≤ 1`, and
`proxProp (t • h) (y - t • f' y) xNext`, then
`f xNext + h xNext - (f z + h z) ≤ 1 / (2 * t) * (‖y - z‖ ^ 2 - ‖xNext - z‖ ^ 2)` for every
`z : E`. -/
theorem proximal_gradient_three_point {f h : E → ℝ} {f' : E → E} {L : ℝ≥0} {t : ℝ}
    {y xNext : E} (convf : ConvexOn ℝ Set.univ f) (convh : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ w, HasGradientAt f (f' w) w) (hsmooth : LipschitzWith L f') (ht_pos : 0 < t)
    (htL : t * (L : ℝ) ≤ 1) (hprox : proxProp (t • h) (y - t • f' y) xNext) (z : E) :
    f xNext + h xNext - (f z + h z) ≤
      1 / (2 * t) * (‖y - z‖ ^ 2 - ‖xNext - z‖ ^ 2) := by
  have htight := proximal_gradient_three_point_sub convf convh hgrad hsmooth ht_pos hprox z
  have hL_le : (L : ℝ) ≤ 1 / t := (le_div_iff₀' ht_pos).mpr htL
  have hcoeff_nonneg : 0 ≤ 1 / (2 * t) - (L : ℝ) / 2 := by
    have hdiv : (L : ℝ) / 2 ≤ (1 / t) / 2 := div_le_div_of_nonneg_right hL_le (by positivity)
    have heq : (1 / t) / 2 = 1 / (2 * t) := by ring
    linarith
  have hdrop : 0 ≤ (1 / (2 * t) - (L : ℝ) / 2) * ‖xNext - y‖ ^ 2 :=
    mul_nonneg hcoeff_nonneg (sq_nonneg _)
  linarith

/-- Sufficient-descent bound for a single proximal-gradient update under `0 < t` and
`t * (L : ℝ) ≤ 1`: `f xNext + h xNext ≤ f y + h y - 1 / (2 * t) * ‖xNext - y‖ ^ 2`, and in
particular `f xNext + h xNext ≤ f y + h y`. -/
theorem proximal_gradient_descent {f h : E → ℝ} {f' : E → E} {L : ℝ≥0} {t : ℝ}
    {y xNext : E} (convf : ConvexOn ℝ Set.univ f) (convh : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ w, HasGradientAt f (f' w) w) (hsmooth : LipschitzWith L f') (ht_pos : 0 < t)
    (htL : t * (L : ℝ) ≤ 1) (hprox : proxProp (t • h) (y - t • f' y) xNext) :
    f xNext + h xNext ≤ f y + h y - 1 / (2 * t) * ‖xNext - y‖ ^ 2 ∧
      f xNext + h xNext ≤ f y + h y := by
  have hy := proximal_gradient_three_point convf convh hgrad hsmooth ht_pos htL hprox y
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub, mul_neg] at hy
  have hnn : 0 ≤ 1 / (2 * t) * ‖xNext - y‖ ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

end ThreePoint

/-! ### Proximal gradient method (ISTA) and `O(1 / k)` convergence -/

section ProximalGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Typeclass packaging a composite convex optimization problem `min_x f(x) + h(x)` on a real
Hilbert space together with a fixed-stepsize proximal gradient iterate sequence `x : ℕ → E`
satisfying `x (k + 1) ∈ \mathrm{prox}_{t h}(x k - t f'(x k))`. -/
class ProximalGradientMethod (f h : E → ℝ) (f' : E → E) (x₀ : E) where
  /-- Designated global minimizer of `f + h`. -/
  xm : E
  /-- Fixed positive step size. -/
  t : ℝ
  /-- Iterate sequence generated by the proximal gradient method. -/
  x : ℕ → E
  /-- Lipschitz constant of the smooth gradient `f'`. -/
  L : ℝ≥0
  /-- Global convexity of the smooth component `f`. -/
  fconv : ConvexOn ℝ Set.univ f
  /-- Global convexity of the nonsmooth component `h`. -/
  hconv : ConvexOn ℝ Set.univ h
  /-- Pointwise gradient relation `HasGradientAt f (f' x₁) x₁`. -/
  h1 : ∀ x₁, HasGradientAt f (f' x₁) x₁
  /-- Global `L`-Lipschitz continuity of `f'`. -/
  h2 : LipschitzWith L f'
  /-- Global continuity of `h`. -/
  h3 : ContinuousOn h Set.univ
  /-- Global optimality of `xm` for `f + h`. -/
  minphi : IsMinOn (f + h) Set.univ xm
  /-- Positivity of the step size `t`. -/
  tpos : 0 < t
  /-- Upper bound `t ≤ 1 / L` on the fixed step size. -/
  step : t ≤ 1 / (L : ℝ)
  /-- Initial condition `x 0 = x₀`. -/
  ori : x 0 = x₀
  /-- Positivity of the Lipschitz constant `L`. -/
  hL : (0 : ℝ) < L
  /-- Proximal-gradient update rule at iteration `k`. -/
  update : ∀ k : ℕ, proxProp (t • h) (x k - t • f' (x k)) (x (k + 1))

/-- Canonical constructor witnessing that `ProximalGradientMethod f h f' x₀` is inhabited on any
real Hilbert space whenever `f` is convex with `L`-Lipschitz gradient (`0 < L`), `h` is continuous
and convex, `xm` minimizes `f + h`, and `0 < t ≤ 1 / L`. -/
@[instance_reducible]
noncomputable def proximalGradientMethodOfComposite {f h : E → ℝ} {f' : E → E}
    (x₀ xm : E) (L : ℝ≥0) (t : ℝ) (fconv : ConvexOn ℝ Set.univ f)
    (hconv : ConvexOn ℝ Set.univ h) (h1 : ∀ x₁, HasGradientAt f (f' x₁) x₁)
    (h2 : LipschitzWith L f') (h3 : ContinuousOn h Set.univ)
    (minphi : IsMinOn (f + h) Set.univ xm) (tpos : 0 < t) (step : t ≤ 1 / (L : ℝ))
    (hL : (0 : ℝ) < L) : ProximalGradientMethod f h f' x₀ where
  xm := xm
  t := t
  x := Nat.rec x₀ fun _ xk ↦
    proxPoint (t • h) (xk - t • f' xk)
      (proxSet_compact_of_convex (t • h) (h3.const_smul t) (hconv.smul tpos.le)
        (xk - t • f' xk)).1
  L := L
  fconv := fconv
  hconv := hconv
  h1 := h1
  h2 := h2
  h3 := h3
  minphi := minphi
  tpos := tpos
  step := step
  ori := rfl
  hL := hL
  update _ :=
    proxProp_proxPoint (t • h) _
      (proxSet_compact_of_convex (t • h) (h3.const_smul t) (hconv.smul tpos.le) _).1

private lemma pg_step_mul_le {f h : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : ProximalGradientMethod f h f' x₀] : alg.t * (alg.L : ℝ) ≤ 1 :=
  (le_div_iff₀ alg.hL).mp alg.step

/-- The composite objective sequence `k ↦ f (alg.x k) + h (alg.x k)` of a proximal gradient method
is nonincreasing. -/
theorem proximal_gradient_method_antitone {f h : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : ProximalGradientMethod f h f' x₀] :
    Antitone (fun k : ℕ ↦ f (alg.x k) + h (alg.x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  exact (proximal_gradient_descent alg.fconv alg.hconv alg.h1 alg.h2 alg.tpos pg_step_mul_le
    (alg.update k)).2

/-- Reference-point `O(1 / k)` ergodic-to-last-iterate bound for the proximal gradient method:
for every reference point `z : E` and positive iteration count `k : ℕ+`,
`f (alg.x k) + h (alg.x k) - f z - h z ≤ 1 / (2 * (k : ℝ) * alg.t) * ‖x₀ - z‖ ^ 2`. -/
theorem proximal_gradient_method_converge_any_ref {f h : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : ProximalGradientMethod f h f' x₀] (z : E) (k : ℕ+) :
    f (alg.x k) + h (alg.x k) - f z - h z ≤
      1 / (2 * (k : ℝ) * alg.t) * ‖x₀ - z‖ ^ 2 := by
  let φ : ℕ → ℝ := fun i ↦ f (alg.x i) + h (alg.x i) - (f z + h z)
  have hstep : ∀ i : ℕ,
      φ (i + 1) ≤ 1 / (2 * alg.t) * (‖alg.x i - z‖ ^ 2 - ‖alg.x (i + 1) - z‖ ^ 2) := fun i ↦
    proximal_gradient_three_point alg.fconv alg.hconv alg.h1 alg.h2 alg.tpos pg_step_mul_le
      (alg.update i) z
  have hmono : ∀ i ∈ Finset.range (k : ℕ), φ k ≤ φ (i + 1) := by
    intro i hi
    have hik : i + 1 ≤ (k : ℕ) := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hle := proximal_gradient_method_antitone (alg := alg) hik
    dsimp only [φ]
    linarith
  have hsum_low : ((k : ℕ) : ℝ) * φ k ≤ ∑ i ∈ Finset.range (k : ℕ), φ (i + 1) := by
    calc
      ((k : ℕ) : ℝ) * φ k = ∑ _i ∈ Finset.range (k : ℕ), φ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (k : ℕ), φ (i + 1) := Finset.sum_le_sum hmono
  have hsum_upp :
      ∑ i ∈ Finset.range (k : ℕ), φ (i + 1) ≤ 1 / (2 * alg.t) * ‖x₀ - z‖ ^ 2 := by
    calc
      ∑ i ∈ Finset.range (k : ℕ), φ (i + 1) ≤
          ∑ i ∈ Finset.range (k : ℕ),
            1 / (2 * alg.t) * (‖alg.x i - z‖ ^ 2 - ‖alg.x (i + 1) - z‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
      _ = 1 / (2 * alg.t) *
            ∑ i ∈ Finset.range (k : ℕ), (‖alg.x i - z‖ ^ 2 - ‖alg.x (i + 1) - z‖ ^ 2) := by
        rw [← Finset.mul_sum]
      _ = 1 / (2 * alg.t) * (‖alg.x 0 - z‖ ^ 2 - ‖alg.x k - z‖ ^ 2) := by
        rw [Finset.sum_range_sub' (fun i ↦ ‖alg.x i - z‖ ^ 2) (k : ℕ)]
      _ ≤ 1 / (2 * alg.t) * ‖x₀ - z‖ ^ 2 := by
        rw [alg.ori]
        have hnn : 0 ≤ 1 / (2 * alg.t) * ‖alg.x k - z‖ ^ 2 := by
          have ht := alg.tpos
          positivity
        linarith
  have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
  have ht_pos : 0 < alg.t := alg.tpos
  have hcomb : ((k : ℕ) : ℝ) * φ k ≤ 1 / (2 * alg.t) * ‖x₀ - z‖ ^ 2 := hsum_low.trans hsum_upp
  have hdiv : φ k ≤ (1 / (2 * alg.t) * ‖x₀ - z‖ ^ 2) / (k : ℝ) :=
    (le_div_iff₀' hk_pos).mpr hcomb
  have hrhs :
      (1 / (2 * alg.t) * ‖x₀ - z‖ ^ 2) / (k : ℝ) =
        1 / (2 * (k : ℝ) * alg.t) * ‖x₀ - z‖ ^ 2 := by
    field_simp [hk_pos.ne', ht_pos.ne']
  dsimp only [φ] at hdiv
  linarith

/-- Sublinear `O(1 / k)` convergence rate of the fixed-stepsize proximal gradient method on a real
Hilbert space: for every `k : ℕ+`,
`f (alg.x k) + h (alg.x k) - f alg.xm - h alg.xm ≤
  1 / (2 * (k : ℝ) * alg.t) * ‖x₀ - alg.xm‖ ^ 2`. -/
theorem proximal_gradient_method_converge {f h : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : ProximalGradientMethod f h f' x₀] (k : ℕ+) :
    f (alg.x k) + h (alg.x k) - f alg.xm - h alg.xm ≤
      1 / (2 * (k : ℝ) * alg.t) * ‖x₀ - alg.xm‖ ^ 2 :=
  proximal_gradient_method_converge_any_ref alg.xm k

/-- Natural-number `k + 1` formulation of `proximal_gradient_method_converge`. -/
theorem proximal_gradient_method_converge_succ {f h : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : ProximalGradientMethod f h f' x₀] (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f alg.xm - h alg.xm ≤
      1 / (2 * ((k : ℝ) + 1) * alg.t) * ‖x₀ - alg.xm‖ ^ 2 := by
  simpa [Nat.cast_add, Nat.cast_one] using
    proximal_gradient_method_converge (alg := alg) ⟨k + 1, Nat.succ_pos k⟩

end ProximalGradient

/-! ### First Nesterov acceleration method (FISTA) and `O(1 / k^2)` convergence -/

section NesterovFirst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- General variable-parameter first Nesterov accelerated proximal-gradient (FISTA) method on a
real Hilbert space, governed by step sizes `t : ℕ → ℝ` in `(0, 1 / l]` and momentum weights
`γ : ℕ → ℝ` in `(0, 1]` satisfying `(1 - γ n) * t n / γ n ^ 2 ≤ t (n - 1) / γ (n - 1) ^ 2` for
`n ≥ 1`. -/
class NesterovFirstGeneral (f h : E → ℝ) (f' : E → E) (x₀ : E) where
  /-- Lipschitz constant of `f'`. -/
  l : ℝ≥0
  /-- Positivity of the Lipschitz constant `l`. -/
  hl : (0 : ℝ) < l
  /-- Primal iterate sequence. -/
  x : ℕ → E
  /-- Extrapolated momentum sequence. -/
  y : ℕ → E
  /-- Step-size sequence. -/
  t : ℕ → ℝ
  /-- Momentum weight sequence. -/
  γ : ℕ → ℝ
  /-- Global convexity of `f`. -/
  convf : ConvexOn ℝ Set.univ f
  /-- Global convexity of `h`. -/
  convh : ConvexOn ℝ Set.univ h
  /-- Pointwise gradient relation `HasGradientAt f (f' z) z`. -/
  h1 : ∀ z : E, HasGradientAt f (f' z) z
  /-- Global `l`-Lipschitz continuity of `f'`. -/
  h2 : LipschitzWith l f'
  /-- Extrapolation initialization `y 0 = x 0`. -/
  oriy : y 0 = x 0
  /-- Primal initialization `x 0 = x₀`. -/
  initial : x 0 = x₀
  /-- Initial momentum weight `γ 0 = 1`. -/
  oriγ : γ 0 = 1
  /-- Positivity of all step sizes `t n`. -/
  tpos : ∀ n : ℕ, 0 < t n
  /-- Upper step-size condition `t n ≤ 1 / l`. -/
  tle : ∀ n : ℕ, t n ≤ 1 / (l : ℝ)
  /-- Positivity of all momentum weights `γ n`. -/
  γpos : ∀ n : ℕ, 0 < γ n
  /-- Upper bound `γ n ≤ 1` on momentum weights. -/
  γle : ∀ n : ℕ, γ n ≤ 1
  /-- Lyapunov coupling inequality `(1 - γ n) * t n / γ n ^ 2 ≤ t (n - 1) / γ (n - 1) ^ 2` for
  `1 ≤ n`. -/
  stepCond : ∀ n : ℕ, 1 ≤ n → (1 - γ n) * t n / γ n ^ 2 ≤ t (n - 1) / γ (n - 1) ^ 2
  /-- Momentum extrapolation rule for `y k`. -/
  update1 : ∀ k : ℕ, y k = x k + (γ k * (1 - γ (k - 1)) / γ (k - 1)) • (x k - x (k - 1))
  /-- Proximal-gradient update rule for `x (k + 1)` from `y k`. -/
  update2 : ∀ k : ℕ, proxProp (t k • h) (y k - t k • f' (y k)) (x (k + 1))

private noncomputable def nesterovFirstAux {f h : E → ℝ} {f' : E → E} {x₀ : E}
    (alg : NesterovFirstGeneral f h f' x₀) : ℕ → E
  | 0 => alg.x 0
  | k + 1 => alg.x k + (1 / alg.γ k) • (alg.x (k + 1) - alg.x k)

private lemma nesterovFirst_y_decomp {f h : E → ℝ} {f' : E → E} {x₀ : E}
    (alg : NesterovFirstGeneral f h f' x₀) (k : ℕ) :
    alg.y k = (1 - alg.γ k) • alg.x k + alg.γ k • nesterovFirstAux alg k := by
  cases k with
  | zero =>
    rw [alg.oriy, nesterovFirstAux]
    module
  | succ m =>
    have hγm : alg.γ m ≠ 0 := (alg.γpos m).ne'
    have hup := alg.update1 (m + 1)
    simp only [Nat.add_sub_cancel] at hup
    rw [hup, nesterovFirstAux]
    have hcoef :
        alg.γ (m + 1) * (1 / alg.γ m) - alg.γ (m + 1) =
          alg.γ (m + 1) * (1 - alg.γ m) / alg.γ m := by
      field_simp [hγm]
    calc
      alg.x (m + 1) +
          (alg.γ (m + 1) * (1 - alg.γ m) / alg.γ m) • (alg.x (m + 1) - alg.x m)
        = alg.x (m + 1) +
            (alg.γ (m + 1) * (1 / alg.γ m) - alg.γ (m + 1)) • (alg.x (m + 1) - alg.x m) := by
          rw [← hcoef]
      _ = (1 - alg.γ (m + 1)) • alg.x (m + 1) +
            alg.γ (m + 1) • (alg.x m + (1 / alg.γ m) • (alg.x (m + 1) - alg.x m)) := by
          module

private lemma nesterovFirst_one_step_lyapunov {f h : E → ℝ} {f' : E → E} {x₀ : E}
    (alg : NesterovFirstGeneral f h f' x₀) (xm : E) (k : ℕ) :
    let φ : E → ℝ := fun u ↦ f u + h u
    let v : ℕ → E := nesterovFirstAux alg
    alg.t k / alg.γ k ^ 2 * (φ (alg.x (k + 1)) - φ xm) + 1 / 2 * ‖v (k + 1) - xm‖ ^ 2 ≤
      (1 - alg.γ k) * alg.t k / alg.γ k ^ 2 * (φ (alg.x k) - φ xm) + 1 / 2 * ‖v k - xm‖ ^ 2 := by
  intro φ v
  let z : E := (1 - alg.γ k) • alg.x k + alg.γ k • xm
  have ht_pos : 0 < alg.t k := alg.tpos k
  have hγ_pos : 0 < alg.γ k := alg.γpos k
  have hγ_le : alg.γ k ≤ 1 := alg.γle k
  have htL : alg.t k * (alg.l : ℝ) ≤ 1 := (le_div_iff₀ alg.hl).mp (alg.tle k)
  have h3pt := proximal_gradient_three_point alg.convf alg.convh alg.h1 alg.h2 ht_pos htL
    (alg.update2 k) z
  have hφ_conv : ConvexOn ℝ Set.univ φ := alg.convf.add alg.convh
  have hz_conv : φ z ≤ (1 - alg.γ k) * φ (alg.x k) + alg.γ k * φ xm :=
    hφ_conv.2 trivial trivial (sub_nonneg.mpr hγ_le) hγ_pos.le (sub_add_cancel 1 (alg.γ k))
  have hy_sub : alg.y k - z = alg.γ k • (v k - xm) := by
    dsimp only [z, v]
    rw [nesterovFirst_y_decomp alg k]
    module
  have hx_next : alg.x (k + 1) = (1 - alg.γ k) • alg.x k + alg.γ k • v (k + 1) := by
    dsimp only [v, nesterovFirstAux]
    rw [smul_add, smul_smul, mul_one_div_cancel hγ_pos.ne', one_smul]
    module
  have hx_sub : alg.x (k + 1) - z = alg.γ k • (v (k + 1) - xm) := by
    dsimp only [z]
    rw [hx_next]
    module
  have hy_norm : ‖alg.y k - z‖ ^ 2 = alg.γ k ^ 2 * ‖v k - xm‖ ^ 2 := by
    rw [hy_sub, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
  have hx_norm : ‖alg.x (k + 1) - z‖ ^ 2 = alg.γ k ^ 2 * ‖v (k + 1) - xm‖ ^ 2 := by
    rw [hx_sub, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
  change φ (alg.x (k + 1)) - φ z ≤
    1 / (2 * alg.t k) * (‖alg.y k - z‖ ^ 2 - ‖alg.x (k + 1) - z‖ ^ 2) at h3pt
  rw [hy_norm, hx_norm] at h3pt
  have hstep :
      φ (alg.x (k + 1)) - φ xm - (1 - alg.γ k) * (φ (alg.x k) - φ xm) ≤
        alg.γ k ^ 2 / (2 * alg.t k) * (‖v k - xm‖ ^ 2 - ‖v (k + 1) - xm‖ ^ 2) := by
    have hfactor :
        1 / (2 * alg.t k) * (alg.γ k ^ 2 * ‖v k - xm‖ ^ 2 - alg.γ k ^ 2 * ‖v (k + 1) - xm‖ ^ 2) =
          alg.γ k ^ 2 / (2 * alg.t k) * (‖v k - xm‖ ^ 2 - ‖v (k + 1) - xm‖ ^ 2) := by
      ring
    linarith
  have hscale_pos : 0 < alg.t k / alg.γ k ^ 2 := div_pos ht_pos (sq_pos_of_pos hγ_pos)
  have hmul := mul_le_mul_of_nonneg_left hstep hscale_pos.le
  have hlhs :
      alg.t k / alg.γ k ^ 2 *
          (φ (alg.x (k + 1)) - φ xm - (1 - alg.γ k) * (φ (alg.x k) - φ xm)) =
        alg.t k / alg.γ k ^ 2 * (φ (alg.x (k + 1)) - φ xm) -
          (1 - alg.γ k) * alg.t k / alg.γ k ^ 2 * (φ (alg.x k) - φ xm) := by
    ring
  have hrhs :
      alg.t k / alg.γ k ^ 2 *
          (alg.γ k ^ 2 / (2 * alg.t k) * (‖v k - xm‖ ^ 2 - ‖v (k + 1) - xm‖ ^ 2)) =
        1 / 2 * ‖v k - xm‖ ^ 2 - 1 / 2 * ‖v (k + 1) - xm‖ ^ 2 := by
    field_simp [ht_pos.ne', hγ_pos.ne']
  linarith

/-- General Lyapunov convergence theorem for the first Nesterov acceleration method (FISTA) on a
real Hilbert space: for any global minimizer `xm` of `f + h` and iteration index `k : ℕ`,
`f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
  alg.γ k ^ 2 / (2 * alg.t k) * ‖x₀ - xm‖ ^ 2`. -/
theorem nesterov_first_general_converge {f h : E → ℝ} {f' : E → E} {x₀ xm : E}
    [alg : NesterovFirstGeneral f h f' x₀] (minφ : IsMinOn (f + h) Set.univ xm) (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
      alg.γ k ^ 2 / (2 * alg.t k) * ‖x₀ - xm‖ ^ 2 := by
  let φ : E → ℝ := fun u ↦ f u + h u
  let v : ℕ → E := nesterovFirstAux alg
  have hlyap : ∀ n : ℕ,
      alg.t n / alg.γ n ^ 2 * (φ (alg.x (n + 1)) - φ xm) + 1 / 2 * ‖v (n + 1) - xm‖ ^ 2 ≤
        1 / 2 * ‖x₀ - xm‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      have h0 := nesterovFirst_one_step_lyapunov alg xm 0
      dsimp only at h0
      have hv0 : nesterovFirstAux alg 0 = x₀ := alg.initial
      rw [alg.oriγ, hv0] at h0
      dsimp only [Nat.zero_add, φ, v]
      rw [alg.oriγ]
      linarith
    | succ m ih =>
      have hm1 := nesterovFirst_one_step_lyapunov alg xm (m + 1)
      dsimp only at hm1
      have hcond := alg.stepCond (m + 1) (Nat.le_add_left 1 m)
      simp only [Nat.add_sub_cancel] at hcond
      have hmin : 0 ≤ φ (alg.x (m + 1)) - φ xm :=
        sub_nonneg.mpr (minφ (mem_univ (alg.x (m + 1))))
      have hcoeff_le :
          (1 - alg.γ (m + 1)) * alg.t (m + 1) / alg.γ (m + 1) ^ 2 * (φ (alg.x (m + 1)) - φ xm) ≤
            alg.t m / alg.γ m ^ 2 * (φ (alg.x (m + 1)) - φ xm) :=
        mul_le_mul_of_nonneg_right hcond hmin
      dsimp only [φ, v] at ih ⊢
      linarith
  have hk := hlyap k
  have hnorm_nn : 0 ≤ 1 / 2 * ‖v (k + 1) - xm‖ ^ 2 := by positivity
  have hdrop : alg.t k / alg.γ k ^ 2 * (φ (alg.x (k + 1)) - φ xm) ≤ 1 / 2 * ‖x₀ - xm‖ ^ 2 := by
    linarith
  have ht_pos : 0 < alg.t k := alg.tpos k
  have hγ_pos : 0 < alg.γ k := alg.γpos k
  have hinv_pos : 0 < alg.γ k ^ 2 / alg.t k := div_pos (sq_pos_of_pos hγ_pos) ht_pos
  have hmul := mul_le_mul_of_nonneg_left hdrop hinv_pos.le
  have hlhs :
      alg.γ k ^ 2 / alg.t k * (alg.t k / alg.γ k ^ 2 * (φ (alg.x (k + 1)) - φ xm)) =
        φ (alg.x (k + 1)) - φ xm := by
    field_simp [ht_pos.ne', hγ_pos.ne']
  have hrhs :
      alg.γ k ^ 2 / alg.t k * (1 / 2 * ‖x₀ - xm‖ ^ 2) =
        alg.γ k ^ 2 / (2 * alg.t k) * ‖x₀ - xm‖ ^ 2 := by
    ring
  dsimp only [φ] at hlhs
  linarith

/-- Accelerated `O(1 / (k + 2)^2)` convergence rate of the first Nesterov method for an arbitrary
constant step size `t ∈ (0, 1 / l]` and momentum schedule `γ n = 2 / (2 + n)`. -/
theorem nesterov_first_const_stepsize_converge {f h : E → ℝ} {f' : E → E} {x₀ xm : E}
    {t : ℝ} [alg : NesterovFirstGeneral f h f' x₀] (ht : ∀ n : ℕ, alg.t n = t)
    (hγ : ∀ n : ℕ, alg.γ n = 2 / (2 + (n : ℝ))) (minφ : IsMinOn (f + h) Set.univ xm)
    (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
      2 / (t * ((k : ℝ) + 2) ^ 2) * ‖x₀ - xm‖ ^ 2 := by
  have hgen := nesterov_first_general_converge (alg := alg) minφ k
  have ht0 : t ≠ 0 := (ht k ▸ alg.tpos k).ne'
  rwa [ht k, gamma_sq_div_two_step_eq ht0 (hγ k)] at hgen

/-- Fixed-stepsize first Nesterov accelerated proximal-gradient (FISTA) class on a real Hilbert
space with `t n = 1 / l` and `γ n = 2 / (2 + n)`. -/
class NesterovFirst (f h : E → ℝ) (f' : E → E) (x₀ : E) where
  /-- Lipschitz constant of `f'`. -/
  l : ℝ≥0
  /-- Positivity of `l`. -/
  hl : (0 : ℝ) < l
  /-- Primal iterate sequence. -/
  x : ℕ → E
  /-- Extrapolated momentum sequence. -/
  y : ℕ → E
  /-- Step-size sequence. -/
  t : ℕ → ℝ
  /-- Momentum weight sequence. -/
  γ : ℕ → ℝ
  /-- Global convexity of `f`. -/
  convf : ConvexOn ℝ Set.univ f
  /-- Global convexity of `h`. -/
  convh : ConvexOn ℝ Set.univ h
  /-- Pointwise gradient relation `HasGradientAt f (f' z) z`. -/
  h1 : ∀ z : E, HasGradientAt f (f' z) z
  /-- Global `l`-Lipschitz continuity of `f'`. -/
  h2 : LipschitzWith l f'
  /-- Extrapolation initialization `y 0 = x 0`. -/
  oriy : y 0 = x 0
  /-- Primal initialization `x 0 = x₀`. -/
  initial : x 0 = x₀
  /-- Constant step-size schedule `t n = 1 / l`. -/
  teq : ∀ n : ℕ, t n = 1 / (l : ℝ)
  /-- Momentum weight schedule `γ n = 2 / (2 + n)`. -/
  γeq : ∀ n : ℕ, γ n = 2 / (2 + (n : ℝ))
  /-- Momentum extrapolation rule for `y k`. -/
  update1 : ∀ k : ℕ, y k = x k + (γ k * (1 - γ (k - 1)) / γ (k - 1)) • (x k - x (k - 1))
  /-- Proximal-gradient update rule for `x (k + 1)` from `y k`. -/
  update2 : ∀ k : ℕ, proxProp (t k • h) (y k - t k • f' (y k)) (x (k + 1))

/-- Every fixed-stepsize `NesterovFirst` instance canonically satisfies `NesterovFirstGeneral`. -/
instance instNesterovFirstGeneralOfFixed {f h : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : NesterovFirst f h f' x₀] : NesterovFirstGeneral f h f' x₀ where
  l := alg.l
  hl := alg.hl
  x := alg.x
  y := alg.y
  t := alg.t
  γ := alg.γ
  convf := alg.convf
  convh := alg.convh
  h1 := alg.h1
  h2 := alg.h2
  oriy := alg.oriy
  initial := alg.initial
  oriγ := by
    rw [alg.γeq 0]
    norm_num
  tpos n := by
    rw [alg.teq n]
    exact one_div_pos.mpr alg.hl
  tle n := by
    rw [alg.teq n]
  γpos n := by
    rw [alg.γeq n]
    positivity
  γle n := by
    rw [alg.γeq n]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (div_le_one (by positivity)).mpr (by linarith)
  stepCond n hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    rw [alg.teq (m + 1), alg.teq m, alg.γeq (m + 1), alg.γeq m]
    have ht_pos : 0 < 1 / (alg.l : ℝ) := one_div_pos.mpr alg.hl
    have h2m1 : (2 : ℝ) + ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
    have h2m : (2 : ℝ) + (m : ℝ) = (m : ℝ) + 2 := add_comm 2 (m : ℝ)
    rw [h2m1, h2m]
    have hmul := mul_le_mul_of_nonneg_right (gamma_ratio_step_le m) ht_pos.le
    calc
      (1 - 2 / ((m : ℝ) + 3)) * (1 / (alg.l : ℝ)) / (2 / ((m : ℝ) + 3)) ^ 2
        = (1 - 2 / ((m : ℝ) + 3)) / (2 / ((m : ℝ) + 3)) ^ 2 * (1 / (alg.l : ℝ)) := by ring
      _ ≤ 1 / (2 / ((m : ℝ) + 2)) ^ 2 * (1 / (alg.l : ℝ)) := hmul
      _ = (1 / (alg.l : ℝ)) / (2 / ((m : ℝ) + 2)) ^ 2 := by ring
  update1 := alg.update1
  update2 := alg.update2

/-- Canonical constructor proving `NesterovFirst f h f' x₀` is inhabited on any real Hilbert space
for every convex `l`-smooth `f` (`0 < l`) and continuous convex `h`. -/
@[instance_reducible]
noncomputable def nesterovFirstOfComposite {f h : E → ℝ} {f' : E → E}
    (x₀ : E) (l : ℝ≥0) (hl : (0 : ℝ) < l) (convf : ConvexOn ℝ Set.univ f)
    (convh : ConvexOn ℝ Set.univ h) (hcont : ContinuousOn h Set.univ)
    (h1 : ∀ z : E, HasGradientAt f (f' z) z) (h2 : LipschitzWith l f') :
    NesterovFirst f h f' x₀ :=
  let tk : ℝ := 1 / (l : ℝ)
  let ht_pos : 0 < tk := one_div_pos.mpr hl
  let γSeq : ℕ → ℝ := fun n ↦ 2 / (2 + (n : ℝ))
  let pair : ℕ → E × E := Nat.rec (x₀, x₀) fun k p ↦
    let xNext := proxPoint (tk • h) (p.2 - tk • f' p.2)
      (proxSet_compact_of_convex (tk • h) (hcont.const_smul tk) (convh.smul ht_pos.le)
        (p.2 - tk • f' p.2)).1
    let yNext := xNext + (γSeq (k + 1) * (1 - γSeq k) / γSeq k) • (xNext - p.1)
    (xNext, yNext)
  { l := l
    hl := hl
    x := fun k ↦ (pair k).1
    y := fun k ↦ (pair k).2
    t := fun _ ↦ tk
    γ := γSeq
    convf := convf
    convh := convh
    h1 := h1
    h2 := h2
    oriy := rfl
    initial := rfl
    teq := fun _ ↦ rfl
    γeq := fun _ ↦ rfl
    update1 := fun k ↦ by
      cases k with
      | zero =>
        change x₀ = x₀ + (γSeq 0 * (1 - γSeq 0) / γSeq 0) • (x₀ - x₀)
        simp
      | succ m => rfl
    update2 := fun k ↦
      proxProp_proxPoint (tk • h) _
        (proxSet_compact_of_convex (tk • h) (hcont.const_smul tk) (convh.smul ht_pos.le) _).1 }

/-- Accelerated `O(1 / (k + 2)^2)` convergence rate of the fixed-stepsize first Nesterov method
(FISTA) on a real Hilbert space: for any global minimizer `xm` of `f + h` and `k : ℕ`,
`f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤ 2 * (alg.l : ℝ) / ((k : ℝ) + 2) ^ 2 *
  ‖x₀ - xm‖ ^ 2`. -/
theorem nesterov_first_fix_stepsize_converge {f h : E → ℝ} {f' : E → E} {x₀ xm : E}
    [alg : NesterovFirst f h f' x₀] (minφ : IsMinOn (f + h) Set.univ xm) (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
      2 * (alg.l : ℝ) / ((k : ℝ) + 2) ^ 2 * ‖x₀ - xm‖ ^ 2 := by
  have hgen :=
    nesterov_first_general_converge (alg := instNesterovFirstGeneralOfFixed (alg := alg)) minφ k
  change f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
    alg.γ k ^ 2 / (2 * alg.t k) * ‖x₀ - xm‖ ^ 2 at hgen
  rwa [gamma_sq_div_two_inv_eq alg.hl (alg.teq k) (alg.γeq k)] at hgen

end NesterovFirst

/-! ### Second Nesterov acceleration method and `O(1 / k^2)` convergence -/

section NesterovSecond

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- General variable-parameter second Nesterov accelerated proximal-gradient (three-sequence Tseng)
method on a real Hilbert space, governed by step sizes `t : ℕ → ℝ` in `(0, 1 / l]` and weights
`γ : ℕ → ℝ` in `(0, 1]` satisfying `(1 - γ (n + 1)) * t (n + 1) / γ (n + 1) ^ 2 ≤ t n / γ n ^ 2`
for `1 ≤ n`. -/
class NesterovSecondGeneral (f h : E → ℝ) (f' : E → E) (x₀ : E) where
  /-- Lipschitz constant of `f'`. -/
  l : ℝ≥0
  /-- Positivity of `l`. -/
  hl : (0 : ℝ) < l
  /-- Primal iterate sequence. -/
  x : ℕ → E
  /-- Dual/mirror proximal sequence. -/
  y : ℕ → E
  /-- Convex-combination query sequence indexed by `ℕ+`. -/
  z : ℕ+ → E
  /-- Step-size sequence. -/
  t : ℕ → ℝ
  /-- Momentum weight sequence. -/
  γ : ℕ → ℝ
  /-- Pointwise gradient relation `HasGradientAt f (f' w) w`. -/
  h1 : ∀ w : E, HasGradientAt f (f' w) w
  /-- Global convexity of `f`. -/
  convf : ConvexOn ℝ Set.univ f
  /-- Global `l`-Lipschitz continuity of `f'`. -/
  h2 : LipschitzWith l f'
  /-- Global convexity of `h`. -/
  convh : ConvexOn ℝ Set.univ h
  /-- Mirror initialization `y 0 = x 0`. -/
  oriy : y 0 = x 0
  /-- First-step weight `γ 1 = 1`. -/
  oriγ : γ 1 = 1
  /-- Primal initialization `x₀ = x 0`. -/
  initial : x₀ = x 0
  /-- Positivity of all step sizes `t n`. -/
  tpos : ∀ n : ℕ, 0 < t n
  /-- Upper step-size bound `t n ≤ 1 / l`. -/
  tle : ∀ n : ℕ, t n ≤ 1 / (l : ℝ)
  /-- Positivity of all weights `γ n`. -/
  γpos : ∀ n : ℕ, 0 < γ n
  /-- Upper bound `γ n ≤ 1` on weights. -/
  γle : ∀ n : ℕ, γ n ≤ 1
  /-- Lyapunov coupling inequality `(1 - γ (n + 1)) * t (n + 1) / γ (n + 1) ^ 2 ≤ t n / γ n ^ 2`
  for `1 ≤ n`. -/
  stepCond : ∀ n : ℕ, 1 ≤ n → (1 - γ (n + 1)) * t (n + 1) / γ (n + 1) ^ 2 ≤ t n / γ n ^ 2
  /-- Query-point update `z k = (1 - γ k) • x (k - 1) + γ k • y (k - 1)` for `k : ℕ+`. -/
  update1 : ∀ k : ℕ+, z k = (1 - γ k) • x ((k : ℕ) - 1) + γ k • y ((k : ℕ) - 1)
  /-- Scaled proximal-gradient update for `y k` centered at `y (k - 1) - (t k / γ k) • f' (z k)`. -/
  update2 : ∀ k : ℕ+, proxProp ((t k / γ k) • h) (y ((k : ℕ) - 1) - (t k / γ k) • f' (z k)) (y k)
  /-- Primal averaging update `x k = (1 - γ k) • x (k - 1) + γ k • y k` for `k : ℕ+`. -/
  update3 : ∀ k : ℕ+, x k = (1 - γ k) • x ((k : ℕ) - 1) + γ k • y k

private lemma nesterovSecond_one_step_lyapunov {f h : E → ℝ} {f' : E → E} {x₀ : E}
    (alg : NesterovSecondGeneral f h f' x₀) (xm : E) (k : ℕ+) :
    let φ : E → ℝ := fun u ↦ f u + h u
    alg.t k / alg.γ k ^ 2 * (φ (alg.x k) - φ xm) + 1 / 2 * ‖alg.y k - xm‖ ^ 2 ≤
      (1 - alg.γ k) * alg.t k / alg.γ k ^ 2 * (φ (alg.x ((k : ℕ) - 1)) - φ xm) +
        1 / 2 * ‖alg.y ((k : ℕ) - 1) - xm‖ ^ 2 := by
  intro φ
  set prev : ℕ := (k : ℕ) - 1
  have ht_pos : 0 < alg.t k := alg.tpos k
  have hγ_pos : 0 < alg.γ k := alg.γpos k
  have hγ_le : alg.γ k ≤ 1 := alg.γle k
  have hτ_pos : 0 < alg.t k / alg.γ k := div_pos ht_pos hγ_pos
  have hl_le : (alg.l : ℝ) ≤ 1 / alg.t k :=
    (le_div_iff₀' ht_pos).mpr ((le_div_iff₀ alg.hl).mp (alg.tle k))
  have hf_smooth := lipschitz_continuous_upper_bound_gradient alg.h1 alg.h2 (alg.z k) (alg.x k)
  have hxz : alg.x k - alg.z k = alg.γ k • (alg.y k - alg.y prev) := by
    rw [alg.update3 k, alg.update1 k]
    dsimp only [prev]
    module
  have hxz_norm : ‖alg.x k - alg.z k‖ ^ 2 = alg.γ k ^ 2 * ‖alg.y k - alg.y prev‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
  rw [hxz_norm, hxz, inner_smul_right] at hf_smooth
  have hquad_le :
      (alg.l : ℝ) / 2 * (alg.γ k ^ 2 * ‖alg.y k - alg.y prev‖ ^ 2) ≤
        alg.γ k ^ 2 / (2 * alg.t k) * ‖alg.y k - alg.y prev‖ ^ 2 := by
    have h1 : (alg.l : ℝ) * (alg.γ k ^ 2 * ‖alg.y k - alg.y prev‖ ^ 2) ≤
        (1 / alg.t k) * (alg.γ k ^ 2 * ‖alg.y k - alg.y prev‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hl_le (by positivity)
    have hrew :
        1 / alg.t k * (alg.γ k ^ 2 * ‖alg.y k - alg.y prev‖ ^ 2) / 2 =
          alg.γ k ^ 2 / (2 * alg.t k) * ‖alg.y k - alg.y prev‖ ^ 2 := by
      ring
    linarith
  have hf_tan := (convex_first_order_condition_iff convex_univ (fun w _ ↦ alg.h1 w)).mp alg.convf
  have hf_prev : f (alg.z k) + ⟪f' (alg.z k), alg.x prev - alg.z k⟫_ℝ ≤ f (alg.x prev) :=
    hf_tan (alg.z k) trivial (alg.x prev) trivial
  have hf_xm : f (alg.z k) + ⟪f' (alg.z k), xm - alg.z k⟫_ℝ ≤ f xm :=
    hf_tan (alg.z k) trivial xm trivial
  have hf_prev_mul := mul_le_mul_of_nonneg_left hf_prev (sub_nonneg.mpr hγ_le)
  have hf_xm_mul := mul_le_mul_of_nonneg_left hf_xm hγ_pos.le
  rw [mul_add] at hf_prev_mul hf_xm_mul
  have hlin_comb :
      -(1 - alg.γ k) * ⟪f' (alg.z k), alg.x prev - alg.z k⟫_ℝ -
        alg.γ k * ⟪f' (alg.z k), xm - alg.z k⟫_ℝ +
        alg.γ k * ⟪f' (alg.z k), alg.y k - alg.y prev⟫_ℝ =
        alg.γ k * ⟪f' (alg.z k), alg.y k - xm⟫_ℝ := by
    have hneg1 :
        -(1 - alg.γ k) * ⟪f' (alg.z k), alg.x prev - alg.z k⟫_ℝ =
          ⟪f' (alg.z k), (-(1 - alg.γ k)) • (alg.x prev - alg.z k)⟫_ℝ := by
      rw [inner_smul_right]
    have hneg2 :
        -(alg.γ k * ⟪f' (alg.z k), xm - alg.z k⟫_ℝ) =
          ⟪f' (alg.z k), (-alg.γ k) • (xm - alg.z k)⟫_ℝ := by
      rw [inner_smul_right, neg_mul]
    rw [sub_eq_add_neg, hneg1, hneg2, ← inner_smul_right, ← inner_smul_right,
      ← inner_add_right, ← inner_add_right]
    congr 1
    rw [alg.update1 k]
    dsimp only [prev]
    module
  have hf_bound :
      f (alg.x k) ≤ (1 - alg.γ k) * f (alg.x prev) + alg.γ k * f xm +
        alg.γ k * ⟪f' (alg.z k), alg.y k - xm⟫_ℝ +
        alg.γ k ^ 2 / (2 * alg.t k) * ‖alg.y k - alg.y prev‖ ^ 2 := by
    have hsum_f :
        (1 - alg.γ k) * f (alg.z k) + alg.γ k * f (alg.z k) = f (alg.z k) := by ring
    linarith
  have hh_xk : h (alg.x k) ≤ (1 - alg.γ k) * h (alg.x prev) + alg.γ k * h (alg.y k) := by
    rw [alg.update3 k]
    exact alg.convh.2 trivial trivial (sub_nonneg.mpr hγ_le) hγ_pos.le (sub_add_cancel 1 (alg.γ k))
  have hsub_mem :=
    (prox_smul_iff_subderiv hτ_pos alg.convh
      (alg.y prev - (alg.t k / alg.γ k) • f' (alg.z k)) (alg.y k)).mp (alg.update2 k)
  have hh_yk :
      h (alg.y k) +
        ⟪(1 / (alg.t k / alg.γ k)) •
          (alg.y prev - (alg.t k / alg.γ k) • f' (alg.z k) - alg.y k), xm - alg.y k⟫_ℝ ≤
        h xm :=
    (hasSubgradientAt_iff.mp (mem_subderivAt.mp hsub_mem)) xm
  have hvec :
      (1 / (alg.t k / alg.γ k)) • (alg.y prev - (alg.t k / alg.γ k) • f' (alg.z k) - alg.y k) =
        (alg.γ k / alg.t k) • (alg.y prev - alg.y k) - f' (alg.z k) := by
    have hsplit :
        alg.y prev - (alg.t k / alg.γ k) • f' (alg.z k) - alg.y k =
          (alg.y prev - alg.y k) - (alg.t k / alg.γ k) • f' (alg.z k) := by abel
    have hinv : 1 / (alg.t k / alg.γ k) = alg.γ k / alg.t k := one_div_div (alg.t k) (alg.γ k)
    rw [hsplit, smul_sub, smul_smul, one_div_mul_cancel hτ_pos.ne', one_smul, hinv]
  rw [hvec, inner_sub_left, real_inner_smul_left] at hh_yk
  have hh_yk_mul := mul_le_mul_of_nonneg_left hh_yk hγ_pos.le
  have hinner_neg1 : ⟪f' (alg.z k), xm - alg.y k⟫_ℝ = -⟪f' (alg.z k), alg.y k - xm⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hinner_neg2 :
      ⟪alg.y prev - alg.y k, xm - alg.y k⟫_ℝ = -⟪alg.y prev - alg.y k, alg.y k - xm⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner_neg1, hinner_neg2, mul_neg] at hh_yk_mul
  have hnorm_id := two_mul_inner_sub_eq_norm_sq (alg.y prev) (alg.y k) xm
  have hquad_id :
      alg.γ k * (alg.γ k / alg.t k * ⟪alg.y prev - alg.y k, alg.y k - xm⟫_ℝ) +
          alg.γ k ^ 2 / (2 * alg.t k) * ‖alg.y k - alg.y prev‖ ^ 2 =
        alg.γ k ^ 2 / (2 * alg.t k) * (‖alg.y prev - xm‖ ^ 2 - ‖alg.y k - xm‖ ^ 2) := by
    have hprod :
        alg.γ k * (alg.γ k / alg.t k * ⟪alg.y prev - alg.y k, alg.y k - xm⟫_ℝ) =
          alg.γ k ^ 2 / (2 * alg.t k) * (2 * ⟪alg.y prev - alg.y k, alg.y k - xm⟫_ℝ) := by
      field_simp [ht_pos.ne']
    rw [hprod, hnorm_id]
    ring
  have hφ_step :
      φ (alg.x k) - φ xm - (1 - alg.γ k) * (φ (alg.x prev) - φ xm) ≤
        alg.γ k ^ 2 / (2 * alg.t k) * (‖alg.y prev - xm‖ ^ 2 - ‖alg.y k - xm‖ ^ 2) := by
    dsimp only [φ] at *
    linarith
  have hscale_pos : 0 < alg.t k / alg.γ k ^ 2 := div_pos ht_pos (sq_pos_of_pos hγ_pos)
  have hmul := mul_le_mul_of_nonneg_left hφ_step hscale_pos.le
  have hlhs :
      alg.t k / alg.γ k ^ 2 * (φ (alg.x k) - φ xm - (1 - alg.γ k) * (φ (alg.x prev) - φ xm)) =
        alg.t k / alg.γ k ^ 2 * (φ (alg.x k) - φ xm) -
          (1 - alg.γ k) * alg.t k / alg.γ k ^ 2 * (φ (alg.x prev) - φ xm) := by
    ring
  have hrhs :
      alg.t k / alg.γ k ^ 2 *
          (alg.γ k ^ 2 / (2 * alg.t k) * (‖alg.y prev - xm‖ ^ 2 - ‖alg.y k - xm‖ ^ 2)) =
        1 / 2 * ‖alg.y prev - xm‖ ^ 2 - 1 / 2 * ‖alg.y k - xm‖ ^ 2 := by
    field_simp [ht_pos.ne', hγ_pos.ne']
  linarith

/-- General Lyapunov convergence theorem for the second Nesterov acceleration method on a real
Hilbert space: for any global minimizer `xm` of `f + h` and `k : ℕ`,
`f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
  alg.γ (k + 1) ^ 2 / (2 * alg.t (k + 1)) * ‖x₀ - xm‖ ^ 2`. -/
theorem nesterov_second_general_converge {f h : E → ℝ} {f' : E → E} {x₀ xm : E}
    [alg : NesterovSecondGeneral f h f' x₀] (minφ : IsMinOn (f + h) Set.univ xm) (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
      alg.γ (k + 1) ^ 2 / (2 * alg.t (k + 1)) * ‖x₀ - xm‖ ^ 2 := by
  let φ : E → ℝ := fun u ↦ f u + h u
  have hlyap : ∀ n : ℕ,
      alg.t (n + 1) / alg.γ (n + 1) ^ 2 * (φ (alg.x (n + 1)) - φ xm) +
        1 / 2 * ‖alg.y (n + 1) - xm‖ ^ 2 ≤ 1 / 2 * ‖x₀ - xm‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      have h1 := nesterovSecond_one_step_lyapunov alg xm ⟨1, Nat.one_pos⟩
      dsimp only [PNat.mk_coe] at h1
      have hy0 : alg.y (1 - 1) = x₀ := by
        simpa [alg.initial] using alg.oriy
      rw [alg.oriγ, sub_self, zero_mul, zero_div, zero_mul, zero_add, hy0] at h1
      simpa only [Nat.zero_add, alg.oriγ, φ] using h1
    | succ m ih =>
      have hm2 := nesterovSecond_one_step_lyapunov alg xm ⟨m + 2, Nat.succ_pos (m + 1)⟩
      dsimp only [PNat.mk_coe] at hm2
      have hsub : m + 2 - 1 = m + 1 := rfl
      rw [hsub] at hm2
      have hcond := alg.stepCond (m + 1) (Nat.le_add_left 1 m)
      have hmin : 0 ≤ φ (alg.x (m + 1)) - φ xm :=
        sub_nonneg.mpr (minφ (mem_univ (alg.x (m + 1))))
      have hcoeff_le :
          (1 - alg.γ (m + 2)) * alg.t (m + 2) / alg.γ (m + 2) ^ 2 * (φ (alg.x (m + 1)) - φ xm) ≤
            alg.t (m + 1) / alg.γ (m + 1) ^ 2 * (φ (alg.x (m + 1)) - φ xm) :=
        mul_le_mul_of_nonneg_right hcond hmin
      dsimp only [φ] at ih ⊢
      linarith
  have hk := hlyap k
  have hnorm_nn : 0 ≤ 1 / 2 * ‖alg.y (k + 1) - xm‖ ^ 2 := by positivity
  have hdrop :
      alg.t (k + 1) / alg.γ (k + 1) ^ 2 * (φ (alg.x (k + 1)) - φ xm) ≤
        1 / 2 * ‖x₀ - xm‖ ^ 2 := by linarith
  have ht_pos : 0 < alg.t (k + 1) := alg.tpos (k + 1)
  have hγ_pos : 0 < alg.γ (k + 1) := alg.γpos (k + 1)
  have hinv_pos : 0 < alg.γ (k + 1) ^ 2 / alg.t (k + 1) :=
    div_pos (sq_pos_of_pos hγ_pos) ht_pos
  have hmul := mul_le_mul_of_nonneg_left hdrop hinv_pos.le
  have hlhs :
      alg.γ (k + 1) ^ 2 / alg.t (k + 1) *
          (alg.t (k + 1) / alg.γ (k + 1) ^ 2 * (φ (alg.x (k + 1)) - φ xm)) =
        φ (alg.x (k + 1)) - φ xm := by
    field_simp [ht_pos.ne', hγ_pos.ne']
  have hrhs :
      alg.γ (k + 1) ^ 2 / alg.t (k + 1) * (1 / 2 * ‖x₀ - xm‖ ^ 2) =
        alg.γ (k + 1) ^ 2 / (2 * alg.t (k + 1)) * ‖x₀ - xm‖ ^ 2 := by
    ring
  dsimp only [φ] at hlhs
  linarith

/-- Accelerated `O(1 / (k + 2)^2)` convergence rate of the second Nesterov method for an arbitrary
constant step size `t ∈ (0, 1 / l]` and weight schedule `γ n = 2 / (1 + n)` (`n ≥ 1`). -/
theorem nesterov_second_const_stepsize_converge {f h : E → ℝ} {f' : E → E} {x₀ xm : E}
    {t : ℝ} [alg : NesterovSecondGeneral f h f' x₀] (ht : ∀ n : ℕ, alg.t n = t)
    (hγ : ∀ n : ℕ, 1 ≤ n → alg.γ n = 2 / (1 + (n : ℝ)))
    (minφ : IsMinOn (f + h) Set.univ xm) (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
      2 / (t * ((k : ℝ) + 2) ^ 2) * ‖x₀ - xm‖ ^ 2 := by
  have hgen := nesterov_second_general_converge (alg := alg) minφ k
  have ht0 : t ≠ 0 := (ht (k + 1) ▸ alg.tpos (k + 1)).ne'
  have hγk : alg.γ (k + 1) = 2 / (2 + (k : ℝ)) := by
    rw [hγ (k + 1) (Nat.le_add_left 1 k)]
    push_cast
    ring
  rwa [ht (k + 1), gamma_sq_div_two_step_eq ht0 hγk] at hgen

/-- Fixed-stepsize second Nesterov accelerated proximal-gradient (three-sequence) class on a real
Hilbert space with `t n = 1 / l` and `γ n = if n = 0 then 1 / 2 else 2 / (1 + n)`. -/
class NesterovSecond (f h : E → ℝ) (f' : E → E) (x₀ : E) where
  /-- Lipschitz constant of `f'`. -/
  l : ℝ≥0
  /-- Positivity of `l`. -/
  hl : (0 : ℝ) < l
  /-- Primal iterate sequence. -/
  x : ℕ → E
  /-- Dual/mirror proximal sequence. -/
  y : ℕ → E
  /-- Convex-combination query sequence indexed by `ℕ+`. -/
  z : ℕ+ → E
  /-- Step-size sequence. -/
  t : ℕ → ℝ
  /-- Momentum weight sequence. -/
  γ : ℕ → ℝ
  /-- Pointwise gradient relation `HasGradientAt f (f' w) w`. -/
  h1 : ∀ w : E, HasGradientAt f (f' w) w
  /-- Global convexity of `f`. -/
  convf : ConvexOn ℝ Set.univ f
  /-- Global `l`-Lipschitz continuity of `f'`. -/
  h2 : LipschitzWith l f'
  /-- Global convexity of `h`. -/
  convh : ConvexOn ℝ Set.univ h
  /-- Mirror initialization `y 0 = x 0`. -/
  oriy : y 0 = x 0
  /-- First-step weight `γ 1 = 1`. -/
  oriγ : γ 1 = 1
  /-- Primal initialization `x₀ = x 0`. -/
  initial : x₀ = x 0
  /-- Constant step-size schedule `t n = 1 / l`. -/
  teq : ∀ n : ℕ, t n = 1 / (l : ℝ)
  /-- Momentum weight schedule `γ n = if n = 0 then 1 / 2 else 2 / (1 + n)`. -/
  γeq : ∀ n : ℕ, γ n = if n = 0 then (1 / (2 : ℝ)) else (2 : ℝ) / (1 + (n : ℝ))
  /-- Query-point update `z k = (1 - γ k) • x (k - 1) + γ k • y (k - 1)` for `k : ℕ+`. -/
  update1 : ∀ k : ℕ+, z k = (1 - γ k) • x ((k : ℕ) - 1) + γ k • y ((k : ℕ) - 1)
  /-- Scaled proximal-gradient update for `y k` centered at `y (k - 1) - (t k / γ k) • f' (z k)`. -/
  update2 : ∀ k : ℕ+, proxProp ((t k / γ k) • h) (y ((k : ℕ) - 1) - (t k / γ k) • f' (z k)) (y k)
  /-- Primal averaging update `x k = (1 - γ k) • x (k - 1) + γ k • y k` for `k : ℕ+`. -/
  update3 : ∀ k : ℕ+, x k = (1 - γ k) • x ((k : ℕ) - 1) + γ k • y k

/-- Every fixed-stepsize `NesterovSecond` instance canonically satisfies `NesterovSecondGeneral`. -/
instance instNesterovSecondGeneralOfFixed {f h : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : NesterovSecond f h f' x₀] : NesterovSecondGeneral f h f' x₀ where
  l := alg.l
  hl := alg.hl
  x := alg.x
  y := alg.y
  z := alg.z
  t := alg.t
  γ := alg.γ
  h1 := alg.h1
  convf := alg.convf
  h2 := alg.h2
  convh := alg.convh
  oriy := alg.oriy
  oriγ := alg.oriγ
  initial := alg.initial
  tpos n := by
    rw [alg.teq n]
    exact one_div_pos.mpr alg.hl
  tle n := by
    rw [alg.teq n]
  γpos n := by
    rw [alg.γeq n]
    split_ifs <;> positivity
  γle n := by
    rw [alg.γeq n]
    split_ifs with hn
    · norm_num
    · have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr h1
      exact (div_le_one (by positivity)).mpr (by linarith)
  stepCond n hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [alg.teq (m + 1 + 1), alg.teq (m + 1), alg.γeq (m + 1 + 1), alg.γeq (m + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have ht_pos : 0 < 1 / (alg.l : ℝ) := one_div_pos.mpr alg.hl
    have h1m2 : (1 : ℝ) + ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
    have h1m1 : (1 : ℝ) + ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [h1m2, h1m1]
    have hmul := mul_le_mul_of_nonneg_right (gamma_ratio_step_le m) ht_pos.le
    calc
      (1 - 2 / ((m : ℝ) + 3)) * (1 / (alg.l : ℝ)) / (2 / ((m : ℝ) + 3)) ^ 2
        = (1 - 2 / ((m : ℝ) + 3)) / (2 / ((m : ℝ) + 3)) ^ 2 * (1 / (alg.l : ℝ)) := by ring
      _ ≤ 1 / (2 / ((m : ℝ) + 2)) ^ 2 * (1 / (alg.l : ℝ)) := hmul
      _ = (1 / (alg.l : ℝ)) / (2 / ((m : ℝ) + 2)) ^ 2 := by ring
  update1 := alg.update1
  update2 := alg.update2
  update3 := alg.update3

/-- Canonical constructor proving `NesterovSecond f h f' x₀` is inhabited on any real Hilbert space
for every convex `l`-smooth `f` (`0 < l`) and continuous convex `h`. -/
@[instance_reducible]
noncomputable def nesterovSecondOfComposite {f h : E → ℝ} {f' : E → E}
    (x₀ : E) (l : ℝ≥0) (hl : (0 : ℝ) < l) (convf : ConvexOn ℝ Set.univ f)
    (convh : ConvexOn ℝ Set.univ h) (hcont : ContinuousOn h Set.univ)
    (h1 : ∀ w : E, HasGradientAt f (f' w) w) (h2 : LipschitzWith l f') :
    NesterovSecond f h f' x₀ :=
  let tk : ℝ := 1 / (l : ℝ)
  let γSeq : ℕ → ℝ := fun n ↦ if n = 0 then (1 / (2 : ℝ)) else (2 : ℝ) / (1 + (n : ℝ))
  let hγ_pos : ∀ n : ℕ, 0 < γSeq n := fun n ↦ by
    dsimp only [γSeq]
    split_ifs <;> positivity
  let pair : ℕ → E × E := Nat.rec (x₀, x₀) fun m p ↦
    let τk : ℝ := tk / γSeq (m + 1)
    let hτ_pos : 0 < τk := div_pos (one_div_pos.mpr hl) (hγ_pos (m + 1))
    let zk : E := (1 - γSeq (m + 1)) • p.1 + γSeq (m + 1) • p.2
    let yk : E := proxPoint (τk • h) (p.2 - τk • f' zk)
      (proxSet_compact_of_convex (τk • h) (hcont.const_smul τk) (convh.smul hτ_pos.le)
        (p.2 - τk • f' zk)).1
    let xk : E := (1 - γSeq (m + 1)) • p.1 + γSeq (m + 1) • yk
    (xk, yk)
  { l := l
    hl := hl
    x := fun n ↦ (pair n).1
    y := fun n ↦ (pair n).2
    z := fun k ↦ (1 - γSeq k) • (pair ((k : ℕ) - 1)).1 + γSeq k • (pair ((k : ℕ) - 1)).2
    t := fun _ ↦ tk
    γ := γSeq
    h1 := h1
    convf := convf
    h2 := h2
    convh := convh
    oriy := rfl
    oriγ := by norm_num [γSeq]
    initial := rfl
    teq := fun _ ↦ rfl
    γeq := fun _ ↦ rfl
    update1 := fun _ ↦ rfl
    update2 := fun k ↦ by
      have hsucc : ∀ n : ℕ,
          proxProp ((tk / γSeq (n + 1)) • h)
            ((pair n).2 - (tk / γSeq (n + 1)) •
              f' ((1 - γSeq (n + 1)) • (pair n).1 + γSeq (n + 1) • (pair n).2))
            (pair (n + 1)).2 :=
        fun n ↦ proxProp_proxPoint _ _ _
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
      change proxProp ((tk / γSeq (k : ℕ)) • h)
        ((pair ((k : ℕ) - 1)).2 - (tk / γSeq (k : ℕ)) •
          f' ((1 - γSeq (k : ℕ)) • (pair ((k : ℕ) - 1)).1 +
            γSeq (k : ℕ) • (pair ((k : ℕ) - 1)).2))
        (pair (k : ℕ)).2
      rw [hm]
      exact hsucc m
    update3 := fun k ↦ by
      have hsucc : ∀ n : ℕ,
          (pair (n + 1)).1 = (1 - γSeq (n + 1)) • (pair n).1 + γSeq (n + 1) • (pair (n + 1)).2 :=
        fun _ ↦ rfl
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
      change (pair (k : ℕ)).1 =
        (1 - γSeq (k : ℕ)) • (pair ((k : ℕ) - 1)).1 + γSeq (k : ℕ) • (pair (k : ℕ)).2
      rw [hm]
      exact hsucc m }

/-- Accelerated `O(1 / (k + 2)^2)` convergence rate of the fixed-stepsize second Nesterov method
on a real Hilbert space: for any global minimizer `xm` of `f + h` and `k : ℕ`,
`f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤ 2 * (alg.l : ℝ) / ((k : ℝ) + 2) ^ 2 *
  ‖x₀ - xm‖ ^ 2`. -/
theorem nesterov_second_fix_stepsize_converge {f h : E → ℝ} {f' : E → E} {x₀ xm : E}
    [alg : NesterovSecond f h f' x₀] (minφ : IsMinOn (f + h) Set.univ xm) (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
      2 * (alg.l : ℝ) / ((k : ℝ) + 2) ^ 2 * ‖x₀ - xm‖ ^ 2 := by
  have hgen :=
    nesterov_second_general_converge (alg := instNesterovSecondGeneralOfFixed (alg := alg)) minφ k
  change f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
    alg.γ (k + 1) ^ 2 / (2 * alg.t (k + 1)) * ‖x₀ - xm‖ ^ 2 at hgen
  have hγk : alg.γ (k + 1) = 2 / (2 + (k : ℝ)) := by
    rw [alg.γeq (k + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    ring
  rwa [gamma_sq_div_two_inv_eq alg.hl (alg.teq (k + 1)) hγk] at hgen

end NesterovSecond

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` composite witnesses -/

section ConcreteWitnesses

/-- Non-degenerate composite convex witness on `EuclideanSpace ℝ (Fin 2)` with anisotropic smooth
component `f(x) = (x 0) ^ 2 + 2 * (x 1) ^ 2`, nonsmooth Euclidean norm regularizer `h(x) = ‖x‖`,
initial iterate `x₀ = (1, 1)`, and unique global minimizer `xm = 0`, simultaneously instantiating
`ProximalGradientMethod`, `NesterovFirst`, and `NesterovSecond` together with their `4 / k` and
`16 / (k + 2) ^ 2` suboptimality guarantees. -/
theorem composite_quadratic_norm_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + 2 * (x 1) ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := norm
    let f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 4 * x 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ∃ (algPG : ProximalGradientMethod f h f' x₀)
      (algN1 : NesterovFirst f h f' x₀)
      (algN2 : NesterovSecond f h f' x₀),
      algPG.xm = 0 ∧ algPG.L = 4 ∧ algPG.t = 1 / 4 ∧
      algN1.l = 4 ∧ algN2.l = 4 ∧
      (∀ k : ℕ+, f (algPG.x k) + h (algPG.x k) ≤ 4 / (k : ℝ)) ∧
      (∀ k : ℕ, f (algN1.x (k + 1)) + h (algN1.x (k + 1)) ≤ 16 / ((k : ℝ) + 2) ^ 2) ∧
      (∀ k : ℕ, f (algN2.x (k + 1)) + h (algN2.x (k + 1)) ≤ 16 / ((k : ℝ) + 2) ^ 2) := by
  intro f h f' x₀
  obtain ⟨hsc, hgrad, hlip, _⟩ := anisotropic_quadratic_fin2_witness
  have hconvf : ConvexOn ℝ Set.univ f := by
    rw [convex_first_order_condition_iff convex_univ (fun x _ ↦ hgrad x)]
    intro x _ y _
    have htan := (strong_convex_iff_first_order (fun z _ ↦ hgrad z) convex_univ).mp hsc
      x trivial y trivial
    have hsq : 0 ≤ (2 : ℝ) / 2 * ‖y - x‖ ^ 2 := by positivity
    linarith
  have hconvh : ConvexOn ℝ Set.univ h := convexOn_univ_norm
  have hconth : ContinuousOn h Set.univ := continuous_norm.continuousOn
  have hmin0 : IsMinOn (f + h) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [isMinOn_iff]
    intro x _
    simp only [Pi.add_apply, f, h, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, norm_zero]
    positivity
  have hL_pos : (0 : ℝ) < (4 : ℝ≥0) := by norm_num
  have ht_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have ht_step : (1 / 4 : ℝ) ≤ 1 / ((4 : ℝ≥0) : ℝ) := by norm_num
  let algPG := proximalGradientMethodOfComposite x₀ 0 4 (1 / 4) hconvf hconvh hgrad hlip hconth
    hmin0 ht_pos ht_step hL_pos
  let algN1 := nesterovFirstOfComposite x₀ 4 hL_pos hconvf hconvh hconth hgrad hlip
  let algN2 := nesterovSecondOfComposite x₀ 4 hL_pos hconvf hconvh hconth hgrad hlip
  have hx₀_norm : ‖x₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs]
    norm_num
  have hf0 : f 0 = 0 := by simp [f]
  have hh0 : h 0 = 0 := norm_zero
  refine ⟨algPG, algN1, algN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · intro k
    have hpg := proximal_gradient_method_converge (alg := algPG) k
    change f (algPG.x k) + h (algPG.x k) - f 0 - h 0 ≤
      1 / (2 * (k : ℝ) * (1 / 4 : ℝ)) * ‖x₀ - 0‖ ^ 2 at hpg
    rw [hf0, hh0, hx₀_norm] at hpg
    have hk_ne : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    have hrhs : 1 / (2 * (k : ℝ) * (1 / 4 : ℝ)) * 2 = 4 / (k : ℝ) := by
      field_simp [hk_ne]
    linarith
  · intro k
    have hn1 := nesterov_first_fix_stepsize_converge (alg := algN1) hmin0 k
    change f (algN1.x (k + 1)) + h (algN1.x (k + 1)) - f 0 - h 0 ≤
      2 * ((4 : ℝ≥0) : ℝ) / ((k : ℝ) + 2) ^ 2 * ‖x₀ - 0‖ ^ 2 at hn1
    rw [hf0, hh0, hx₀_norm] at hn1
    have hrhs : 2 * ((4 : ℝ≥0) : ℝ) / ((k : ℝ) + 2) ^ 2 * 2 = 16 / ((k : ℝ) + 2) ^ 2 := by
      push_cast
      ring
    linarith
  · intro k
    have hn2 := nesterov_second_fix_stepsize_converge (alg := algN2) hmin0 k
    change f (algN2.x (k + 1)) + h (algN2.x (k + 1)) - f 0 - h 0 ≤
      2 * ((4 : ℝ≥0) : ℝ) / ((k : ℝ) + 2) ^ 2 * ‖x₀ - 0‖ ^ 2 at hn2
    rw [hf0, hh0, hx₀_norm] at hn2
    have hrhs : 2 * ((4 : ℝ≥0) : ℝ) / ((k : ℝ) + 2) ^ 2 * 2 = 16 / ((k : ℝ) + 2) ^ 2 := by
      push_cast
      ring
    linarith

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 2)` showing that for a fixed step size
`t ∈ (0, 1 / l]` strictly smaller than `1 / l`, the `1 / l`-specialized display
`2 * l / (k + 2) ^ 2 * ‖x₀ - xm‖ ^ 2` can fail while the general fixed-step bound
`2 / (t * (k + 2) ^ 2) * ‖x₀ - xm‖ ^ 2` holds: for `f(x) = 1 / 2 * ‖x‖ ^ 2` (`l = 1`), `h = 0`,
`x₀ = (2, 0)`, `xm = 0`, and `t = 1 / 10 ≤ 1`, the `NesterovFirstGeneral` iterate at `k = 1`
(`x 2 = (1.62, 0)`) has `f(x 2) = 1.3122 > 8 / 9 = 2 * 1 / (1 + 2) ^ 2 * ‖x₀ - 0‖ ^ 2`. -/
theorem nesterov_small_stepsize_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    ∃ alg : NesterovFirstGeneral f h f' x₀,
      alg.l = 1 ∧ (∀ n, alg.t n = 1 / 10) ∧ (∀ n, alg.γ n = 2 / (2 + (n : ℝ))) ∧
      IsMinOn (f + h) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      f (alg.x 2) + h (alg.x 2) - f 0 - h 0 ≤
        2 / ((1 / 10 : ℝ) * ((1 : ℝ) + 2) ^ 2) * ‖x₀ - 0‖ ^ 2 ∧
      ¬(f (alg.x 2) + h (alg.x 2) - f 0 - h 0 ≤
          2 * (alg.l : ℝ) / ((1 : ℝ) + 2) ^ 2 * ‖x₀ - 0‖ ^ 2) := by
  intro f h f' x₀
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt f (f' z) z := by
    intro z
    rw [hasGradientAt_iff_tendsto_abs_div_norm]
    have hcongr :
        (fun d : EuclideanSpace ℝ (Fin 2) ↦ |f (z + d) - f z - ⟪f' z, d⟫_ℝ| / ‖d‖) =
          fun d ↦ (1 / 2 : ℝ) * ‖d‖ := by
      ext d
      have hdiff : f (z + d) - f z - ⟪f' z, d⟫_ℝ = 1 / 2 * ‖d‖ ^ 2 := by
        dsimp only [f, f', id_eq]
        rw [norm_add_sq_real]
        ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      by_cases hd : ‖d‖ = 0
      · simp [hd]
      · field_simp [hd]
    rw [hcongr]
    simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 2))).const_mul (1 / 2 : ℝ)
  have hconvf : ConvexOn ℝ Set.univ f := by
    rw [convex_first_order_condition_iff convex_univ (fun z _ ↦ hgrad z)]
    intro x _ y _
    have hnsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
    dsimp only [f, f', id_eq]
    rw [hnsq]
    nlinarith [sq_nonneg ‖y - x‖]
  have hconvh : ConvexOn ℝ Set.univ h := convexOn_const 0 convex_univ
  have hlip : LipschitzWith 1 f' := LipschitzWith.id
  let tSeq : ℕ → ℝ := fun _ ↦ 1 / 10
  let γSeq : ℕ → ℝ := fun n ↦ 2 / (2 + (n : ℝ))
  let xy : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (x₀, x₀) fun k p ↦
      let xNext := (9 / 10 : ℝ) • p.2
      let yNext := xNext + (γSeq (k + 1) * (1 - γSeq k) / γSeq k) • (xNext - p.1)
      (xNext, yNext)
  have hprox_zero : ∀ y : EuclideanSpace ℝ (Fin 2),
      proxProp ((1 / 10 : ℝ) • h) (y - (1 / 10 : ℝ) • f' y) ((9 / 10 : ℝ) • y) := by
    intro y
    rw [prox_smul_iff_subderiv (by norm_num : (0 : ℝ) < 1 / 10) hconvh]
    rw [mem_subderivAt, hasSubgradientAt_iff]
    intro w
    have hzero : y - (1 / 10 : ℝ) • f' y - (9 / 10 : ℝ) • y = 0 := by
      dsimp only [f', id_eq]
      module
    rw [hzero, smul_zero, inner_zero_left]
    simp [h]
  let alg : NesterovFirstGeneral f h f' x₀ := {
    l := 1
    hl := by norm_num
    x := fun k ↦ (xy k).1
    y := fun k ↦ (xy k).2
    t := tSeq
    γ := γSeq
    convf := hconvf
    convh := hconvh
    h1 := hgrad
    h2 := hlip
    oriy := rfl
    initial := rfl
    oriγ := by simp [γSeq]
    tpos := fun _ ↦ by norm_num [tSeq]
    tle := fun _ ↦ by norm_num [tSeq]
    γpos := fun n ↦ by dsimp only [γSeq]; positivity
    γle := fun n ↦ by
      dsimp only [γSeq]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact (div_le_one (by positivity)).mpr (by linarith)
    stepCond := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [Nat.add_sub_cancel, tSeq, γSeq]
      have h2m1 : (2 : ℝ) + ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
      have h2m : (2 : ℝ) + (m : ℝ) = (m : ℝ) + 2 := add_comm 2 (m : ℝ)
      rw [h2m1, h2m]
      have ht10 : (0 : ℝ) ≤ 1 / 10 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right (gamma_ratio_step_le m) ht10
      calc
        (1 - 2 / ((m : ℝ) + 3)) * (1 / 10) / (2 / ((m : ℝ) + 3)) ^ 2
          = (1 - 2 / ((m : ℝ) + 3)) / (2 / ((m : ℝ) + 3)) ^ 2 * (1 / 10) := by ring
        _ ≤ 1 / (2 / ((m : ℝ) + 2)) ^ 2 * (1 / 10) := hmul
        _ = (1 / 10) / (2 / ((m : ℝ) + 2)) ^ 2 := by ring
    update1 := fun k ↦ by
      cases k with
      | zero =>
        change x₀ = x₀ + (γSeq 0 * (1 - γSeq 0) / γSeq 0) • (x₀ - x₀)
        simp
      | succ m => rfl
    update2 := fun k ↦ hprox_zero (xy k).2
  }
  have hmin0 : IsMinOn (f + h) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [isMinOn_iff]
    intro x _
    simp only [Pi.add_apply, f, h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    positivity
  have hsharp := nesterov_first_const_stepsize_converge (t := (1 / 10 : ℝ)) (alg := alg)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hmin0 1
  have hsharp' :
      f (alg.x 2) + h (alg.x 2) - f 0 - h 0 ≤
        2 / ((1 / 10 : ℝ) * ((1 : ℝ) + 2) ^ 2) * ‖x₀ - 0‖ ^ 2 := by
    have h1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := Nat.cast_one
    rwa [h1] at hsharp
  refine ⟨alg, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hmin0, hsharp', ?_⟩
  have hy1 : (xy 1).2 = (9 / 10 : ℝ) • x₀ := by
    have hγ0 : γSeq 0 = 1 := by norm_num [γSeq]
    change (9 / 10 : ℝ) • x₀ + (γSeq 1 * (1 - γSeq 0) / γSeq 0) • ((9 / 10 : ℝ) • x₀ - x₀) =
      (9 / 10 : ℝ) • x₀
    rw [hγ0, sub_self, mul_zero, zero_div, zero_smul, add_zero]
  have hx2 : alg.x 2 = (81 / 100 : ℝ) • x₀ := by
    change (9 / 10 : ℝ) • (xy 1).2 = (81 / 100 : ℝ) • x₀
    rw [hy1, smul_smul]
    norm_num
  have hx₀_sq : ‖x₀‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs]
    norm_num
  have hx2_sq : ‖alg.x 2‖ ^ 2 = (81 / 100 : ℝ) ^ 2 * 4 := by
    rw [hx2, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hx₀_sq]
  have hl1 : alg.l = 1 := rfl
  simp only [f, h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, sub_zero, hx2_sq, hx₀_sq, hl1]
  change ¬(1 / 2 * ((81 / 100 : ℝ) ^ 2 * 4) ≤ 2 * ((1 : ℝ≥0) : ℝ) / ((1 : ℝ) + 2) ^ 2 * 4)
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2403_11437
