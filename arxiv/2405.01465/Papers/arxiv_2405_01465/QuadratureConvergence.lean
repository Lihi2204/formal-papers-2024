module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.Quadrature.MidpointEulerMaclaurin
public import Papers.arxiv_2405_01465.DiscreteConvolution
public import Papers.arxiv_2405_01465.NewtonCotesQuadrature
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quadrature Convergence Rates for Iterated Discrete Convolutions and Failure Probabilities

This module formalizes the theoretical convergence analysis from Section 3 (lines 320–436) and
Equation (1) (lines 155–158) of Ben Rached, Hoel, and Meo (arXiv:2405.01465v1), establishing
invariance of the interval space $C_0^{2p}([0, \gamma])$ under causal convolution, the high-order
$O(N^{-2p})$ Euler--Maclaurin convergence of iterated discrete linear convolutions (Lemma 1), and
the combined $O(N^{-2p}) + O(N^{-r})$ convergence rate for composite closed Newton--Cotes
failure-probability estimators (Theorem 1), including explicit Table 4 specializations for the
trapezoidal, Simpson, and Boole rules, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01465.c0Space`,
  `Papers.arxiv_2405_01465.c0PerSpace`: Exact interval function spaces $C_0^{2p}([0, \gamma])$
  and $C_{0,\mathrm{per}}^{2p}([0, \gamma])$ defined via `ContDiffOn` and `iteratedDerivWithin`
  on $[0, \gamma]$.
- `Papers.arxiv_2405_01465.hasDerivAt_causalConv`,
  `Papers.arxiv_2405_01465.deriv_causalConv`,
  `Papers.arxiv_2405_01465.iteratedDeriv_causalConv`,
  `Papers.arxiv_2405_01465.causalConv_eqOn_Icc_of_eqOn`,
  `Papers.arxiv_2405_01465.iteratedCausalConv_eqOn_Icc_of_eqOn`,
  `Papers.arxiv_2405_01465.iteratedCausalConv_mem_c0Space`: Preservation of $C^m$ regularity and
  vanishing origin derivatives under causal convolution, and invariance of $C_0^{2p}([0, \gamma])$
  under $n$-fold causal convolution.
- `Papers.arxiv_2405_01465.causalConv_assoc`,
  `Papers.arxiv_2405_01465.iteratedCausalConv_add`,
  `Papers.arxiv_2405_01465.iteratedCausalConv_add_of_mem_c0Space`: Associativity of continuous
  causal convolution and Equation (1) ($f^{*(k+l)} = f^{*k} * f^{*l}$).
- `Papers.arxiv_2405_01465.convIntegrand_mem_c0PerSpace`: Membership of the parametric
  convolution integrand $y \mapsto f^{*m}(y) f^{*l}(x_1 - y)$ in
  $C_{0,\mathrm{per}}^{2p}([0, x_1])$ for $f \in C_0^{2p}([0, \gamma])$ and $0 < x_1 \le \gamma$.
- `Papers.arxiv_2405_01465.convDerivMax`,
  `Papers.arxiv_2405_01465.convMultiIndices`,
  `Papers.arxiv_2405_01465.convErrorC2`,
  `Papers.arxiv_2405_01465.trapezoidalConvC1`,
  `Papers.arxiv_2405_01465.fNumConvErr_explicit`,
  `Papers.arxiv_2405_01465.fNumConvErr`: Lemma 1 ($O(N^{-2p})$ pointwise convergence rate of
  $\bar{f}^{\circledast n}(x_k) \to f^{*n}(x_k)$).
- `Papers.arxiv_2405_01465.convErrorC2Bar`,
  `Papers.arxiv_2405_01465.maxIteratedCausalConvDeriv`,
  `Papers.arxiv_2405_01465.errorEstimate_explicit`,
  `Papers.arxiv_2405_01465.errorEstimate`,
  `Papers.arxiv_2405_01465.errorEstimate_trapezoidWeight`,
  `Papers.arxiv_2405_01465.errorEstimate_simpsonWeight`,
  `Papers.arxiv_2405_01465.errorEstimate_booleWeight`: Theorem 1 ($O(N^{-2p}) + O(N^{-r})$
  convergence rate for $\bar{\alpha}_N \to \alpha$) directly on composite closed Newton--Cotes
  weights and its Table 4 specializations.

## Source correspondence

- Equation (1) (`\eqref{eq:nConv}`, lines 155–158): `causalConv_assoc`, `iteratedCausalConv_add`,
  `iteratedCausalConv_add_of_mem_c0Space`.
- Section 3 function spaces (lines 329–331): `c0Space`, `c0PerSpace`,
  `iteratedCausalConv_mem_c0Space`, `convIntegrand_mem_c0PerSpace`.
- Lemma 1 (`\label{lem:fNumConvErr}`, `\eqref{eq:convRateFNumConv}`, lines 334–404):
  `convDerivMax`, `convMultiIndices`, `convErrorC2`, `convDerivMax_le_convErrorC2`,
  `convErrorC2_mul_le_succ`, `trapezoidalConvC1`, `fNumConvErr_explicit`, `fNumConvErr`.
- Theorem 1 (`\label{thm:errorEstimate}`, `\eqref{eq:convRate}`, lines 408–436):
  `convErrorC2Bar`, `maxIteratedCausalConvDeriv`, `errorEstimate_explicit`, `errorEstimate`,
  `errorEstimate_trapezoidWeight`, `errorEstimate_simpsonWeight`, `errorEstimate_booleWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01465

open Filter intervalIntegral MeasureTheory Real Set
open scoped BigOperators Topology Interval

/-! ### 1. Function Spaces $C_0^{2p}([0, \gamma])$ and $C_{0,\mathrm{per}}^{2p}([0, \gamma])$ -/

/-- The space $C_0^{2p}([0, \gamma])$ of $2p$-times continuously differentiable functions on
$[0, \gamma]$ whose one-sided derivatives of order $k < 2p$ vanish at $0$. -/
def c0Space (p : ℕ) (γ : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ContDiffOn ℝ (2 * p) f (Set.Icc 0 γ) ∧
    ∀ k < 2 * p, iteratedDerivWithin k f (Set.Icc 0 γ) 0 = 0}

/-- Definitional expansion of `c0Space`. -/
theorem c0Space_def (p : ℕ) (γ : ℝ) :
    c0Space p γ =
      {f : ℝ → ℝ | ContDiffOn ℝ (2 * p) f (Set.Icc 0 γ) ∧
        ∀ k < 2 * p, iteratedDerivWithin k f (Set.Icc 0 γ) 0 = 0} := by rfl

@[simp, grind =]
theorem mem_c0Space_iff {p : ℕ} {γ : ℝ} {f : ℝ → ℝ} :
    f ∈ c0Space p γ ↔ ContDiffOn ℝ (2 * p) f (Set.Icc 0 γ) ∧
      ∀ k < 2 * p, iteratedDerivWithin k f (Set.Icc 0 γ) 0 = 0 := by rfl

/-- Every function $f \in C_0^{2p}([0, \gamma])$ with $p \ge 1$ satisfies $f(0) = 0$. -/
theorem mem_c0Space_zero_eq_zero {p : ℕ} {γ : ℝ} {f : ℝ → ℝ} (hp : 1 ≤ p)
    (hf : f ∈ c0Space p γ) : f 0 = 0 := by
  simpa [iteratedDerivWithin_zero] using (mem_c0Space_iff.mp hf).2 0 (by omega)

/-- Any globally $C^{2p}$ function whose derivatives of order $k < 2p$ vanish at $0$ belongs to
$C_0^{2p}([0, \gamma])$ for every $\gamma > 0$. -/
theorem mem_c0Space_of_contDiff {p : ℕ} {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * p) f) (h0 : ∀ k < 2 * p, iteratedDeriv k f 0 = 0) :
    f ∈ c0Space p γ := by
  rw [mem_c0Space_iff]
  refine ⟨hf.contDiffOn, fun k hk ↦ ?_⟩
  rw [← iteratedDeriv_eq_iteratedDerivWithin_Icc hγ hf (Set.eqOn_refl f _) hk.le
    (Set.left_mem_Icc.mpr hγ.le), h0 k hk]

/-- The subspace $C_{0,\mathrm{per}}^{2p}([0, \gamma]) \subseteq C_0^{2p}([0, \gamma])$ of
functions in $C_0^{2p}([0, \gamma])$ whose derivatives up to order $2p - 1$ match at $0$ and
$\gamma$. -/
def c0PerSpace (p : ℕ) (γ : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | f ∈ c0Space p γ ∧
    ∀ k < 2 * p, iteratedDerivWithin k f (Set.Icc 0 γ) 0 =
      iteratedDerivWithin k f (Set.Icc 0 γ) γ}

/-- Definitional expansion of `c0PerSpace`. -/
theorem c0PerSpace_def (p : ℕ) (γ : ℝ) :
    c0PerSpace p γ =
      {f : ℝ → ℝ | f ∈ c0Space p γ ∧
        ∀ k < 2 * p, iteratedDerivWithin k f (Set.Icc 0 γ) 0 =
          iteratedDerivWithin k f (Set.Icc 0 γ) γ} := by rfl

@[simp, grind =]
theorem mem_c0PerSpace_iff {p : ℕ} {γ : ℝ} {f : ℝ → ℝ} :
    f ∈ c0PerSpace p γ ↔
      f ∈ c0Space p γ ∧
        ∀ k < 2 * p, iteratedDerivWithin k f (Set.Icc 0 γ) 0 =
          iteratedDerivWithin k f (Set.Icc 0 γ) γ := by rfl

/-- Inclusion $C_{0,\mathrm{per}}^{2p}([0, \gamma]) \subseteq C_0^{2p}([0, \gamma])$. -/
theorem c0PerSpace_subset_c0Space (p : ℕ) (γ : ℝ) :
    c0PerSpace p γ ⊆ c0Space p γ := fun _ hf ↦ (mem_c0PerSpace_iff.mp hf).1

/-- For $f \in C_{0,\mathrm{per}}^{2p}([0, \gamma])$, all derivatives within $[0, \gamma]$ of
order $k < 2p$ vanish at the right endpoint $\gamma$. -/
theorem iteratedDerivWithin_right_eq_zero_of_mem_c0PerSpace {p : ℕ} {γ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ c0PerSpace p γ) {k : ℕ} (hk : k < 2 * p) :
    iteratedDerivWithin k f (Set.Icc 0 γ) γ = 0 := by
  have h := mem_c0PerSpace_iff.mp hf
  rw [← h.2 k hk, (mem_c0Space_iff.mp h.1).2 k hk]

/-! ### 2. Causal Convolution Calculus and Interval Regularity -/

/-- Continuity of the causal convolution $f * g$ of two continuous functions
$f, g : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_causalConv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (causalConv f g) := by
  rw [show causalConv f g = fun x ↦ ∫ y in (0 : ℝ)..x, f y * g (x - y) from
    funext (causalConv_apply f g)]
  have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ f y * g (x - y)) :=
    (hf.comp continuous_snd).mul (hg.comp (continuous_fst.sub continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hcont continuous_id

/-- Continuity of the $n$-fold causal convolution $f^{*n}$ of a continuous function $f$. -/
theorem continuous_iteratedCausalConv {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (iteratedCausalConv f n) := by
  induction n with
  | zero => simpa using hf
  | succ m ih =>
    cases m with
    | zero => simpa using hf
    | succ k =>
      rw [iteratedCausalConv_succ f (Nat.succ_pos k)]
      exact continuous_causalConv ih hf

/-- Leibniz differentiation rule for variable-limit integrals $\int_0^t \Phi(t, s) \, ds$ whose
integrand vanishes on the diagonal $\Phi(s, s) = 0$. -/
private theorem hasDerivAt_integral_of_diag_zero {Φ Φ' : ℝ → ℝ → ℝ}
    (hΦ_cont : ∀ t, Continuous (Φ t)) (hΦ'_cont : Continuous Φ'.uncurry)
    (hΦ_deriv : ∀ t s, HasDerivAt (fun t' ↦ Φ t' s) (Φ' t s) t)
    (hΦ_diag : ∀ s, Φ s s = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, Φ t s) (∫ s in (0 : ℝ)..x, Φ' x s) x := by
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall x 1 |>.prod isCompact_uIcc).exists_bound_of_continuousOn
      hΦ'_cont.continuousOn
  have hA : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..x, Φ t s) (∫ s in (0 : ℝ)..x, Φ' x s) x :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦ (hΦ_cont t).aestronglyMeasurable)
      ((hΦ_cont x).intervalIntegrable 0 x)
      ((hΦ'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s hs t ht ↦ hM₁ (t, s) ⟨ht, uIoc_subset_uIcc hs⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun s _ t _ ↦ hΦ_deriv t s)).2
  obtain ⟨C₂, hC₂⟩ :=
    (isCompact_closedBall x 1 |>.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
      hΦ'_cont.continuousOn
  let M₂ : ℝ := max C₂ 0
  have hM₂_nonneg : 0 ≤ M₂ := le_max_right C₂ 0
  have hB_bound : ∀ t ∈ Metric.closedBall x 1,
      ‖∫ s in x..t, Φ t s‖ ≤ M₂ * ‖t - x‖ * ‖t - x‖ := by
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    have hpoint : ∀ s ∈ Ι x t, ‖Φ t s‖ ≤ M₂ * ‖t - x‖ := by
      intro s hs
      have hs_uIcc : s ∈ uIcc x t := uIoc_subset_uIcc hs
      rw [mem_uIcc] at hs_uIcc
      have hs_ball : s ∈ Metric.closedBall x 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        rcases hs_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hts_le : ‖t - s‖ ≤ ‖t - x‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases hs_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [abs_le] <;> constructor <;> linarith [le_abs_self (t - x), neg_le_abs (t - x)]
      have h_mvt : ‖Φ t s - Φ s s‖ ≤ M₂ * ‖t - s‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ ↦ Φ τ s)
          (f' := fun τ ↦ Φ' τ s) (s := uIcc s t)
          (fun τ _ ↦ (hΦ_deriv τ s).hasDerivWithinAt)
          (fun τ hτ ↦ ?_) (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
        rw [mem_uIcc] at hτ
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs_ball
        have hτ_ball : τ ∈ Metric.closedBall x 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        exact (hC₂ (τ, s) ⟨hτ_ball, by rwa [Metric.mem_closedBall, Real.dist_eq, abs_le]⟩).trans
          (le_max_left C₂ 0)
      rw [hΦ_diag s, sub_zero] at h_mvt
      exact h_mvt.trans (mul_le_mul_of_nonneg_left hts_le hM₂_nonneg)
    simpa [Real.norm_eq_abs, mul_assoc] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have hB : HasDerivAt (fun t ↦ ∫ s in x..t, Φ t s) 0 x := by
    rw [hasDerivAt_iff_tendsto]
    have hcont_sub : Continuous (fun t : ℝ ↦ M₂ * ‖t - x‖) := by fun_prop
    have hupper : Tendsto (fun t : ℝ ↦ M₂ * ‖t - x‖) (𝓝 x) (𝓝 0) := by
      simpa using hcont_sub.tendsto x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun t ↦ by positivity) ?_
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with t ht
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rcases eq_or_ne t x with rfl | hne
    · simp
    · have hnorm_pos : 0 < ‖t - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      calc
        ‖t - x‖⁻¹ * ‖∫ s in x..t, Φ t s‖
            ≤ ‖t - x‖⁻¹ * (M₂ * ‖t - x‖ * ‖t - x‖) :=
              mul_le_mul_of_nonneg_left (hB_bound t ht) (inv_nonneg.mpr hnorm_pos.le)
        _ = M₂ * ‖t - x‖ := by
              rw [← mul_assoc, mul_comm ‖t - x‖⁻¹ (M₂ * ‖t - x‖), mul_assoc,
                inv_mul_cancel₀ hnorm_pos.ne', mul_one]
  have hsum : (fun t ↦ ∫ s in (0 : ℝ)..t, Φ t s) =
      fun t ↦ (∫ s in (0 : ℝ)..x, Φ t s) + (∫ s in x..t, Φ t s) := by
    ext t
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hΦ_cont t).intervalIntegrable 0 x) ((hΦ_cont t).intervalIntegrable x t)).symm
  rw [hsum]
  simpa using hA.fun_add hB

/-- If $f \in C^1(\mathbb{R})$ with $f(0) = 0$ and $g$ is continuous, then $f * g$ is
differentiable at every $x \in \mathbb{R}$ with derivative $(f' * g)(x)$. -/
theorem hasDerivAt_causalConv {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hg : Continuous g) (x : ℝ) :
    HasDerivAt (causalConv f g) (causalConv (deriv f) g x) x := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hΦ : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s * f (t - s))
      (∫ s in (0 : ℝ)..x, g s * deriv f (x - s)) x := by
    refine hasDerivAt_integral_of_diag_zero
      (Φ := fun t s ↦ g s * f (t - s)) (Φ' := fun t s ↦ g s * deriv f (t - s))
      (fun t ↦ hg.mul (hf.continuous.comp (continuous_const.sub continuous_id)))
      (show Continuous (fun p : ℝ × ℝ ↦ g p.2 * deriv f (p.1 - p.2)) from
        (hg.comp continuous_snd).mul (hf'_cont.comp (continuous_fst.sub continuous_snd)))
      (fun t s ↦ ?_) (fun s ↦ by rw [sub_self, hf0, mul_zero]) x
    have hsub : HasDerivAt (fun t' : ℝ ↦ t' - s) 1 t := (hasDerivAt_id t).sub_const s
    have hcomp : HasDerivAt (fun t' : ℝ ↦ f (t' - s)) (deriv f (t - s) * 1) t :=
      HasDerivAt.comp t (hf_diff (t - s)).hasDerivAt hsub
    rw [mul_one] at hcomp
    exact hcomp.const_mul (g s)
  have hconv_eq : causalConv f g = fun t ↦ ∫ s in (0 : ℝ)..t, g s * f (t - s) := by
    ext t; rw [causalConv_comm, causalConv_apply]
  rw [hconv_eq, causalConv_comm (deriv f) g x, causalConv_apply]
  exact hΦ

/-- If $f \in C^1(\mathbb{R})$ with $f(0) = 0$ and $g$ is continuous, then
$\frac{d}{dx}(f * g) = f' * g$. -/
theorem deriv_causalConv {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hg : Continuous g) :
    deriv (causalConv f g) = causalConv (deriv f) g :=
  funext fun x ↦ (hasDerivAt_causalConv hf hf0 hg x).deriv

/-- If $f \in C^m(\mathbb{R})$ with $f^{(k)}(0) = 0$ for all $k < m$ and $g$ is continuous, then
$f * g \in C^m(\mathbb{R})$, $(f * g)^{(r)} = f^{(r)} * g$ for all $r \le m$, and
$(f * g)^{(r)}(0) = 0$ for all $r < m$. -/
theorem contDiff_and_iteratedDeriv_causalConv {m : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ m f) (hf0 : ∀ k < m, iteratedDeriv k f 0 = 0) (hg : Continuous g) :
    ContDiff ℝ m (causalConv f g) ∧
      (∀ r ≤ m, iteratedDeriv r (causalConv f g) = causalConv (iteratedDeriv r f) g) ∧
      ∀ r < m, iteratedDeriv r (causalConv f g) 0 = 0 := by
  induction m generalizing f with
  | zero =>
    refine ⟨contDiff_zero.mpr (continuous_causalConv hf.continuous hg), fun r hr ↦ ?_,
      fun r hr ↦ (Nat.not_lt_zero r hr).elim⟩
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    simp
  | succ m ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hf_zero : f 0 = 0 := by simpa using hf0 0 (Nat.succ_pos m)
    have hderiv_f : ContDiff ℝ m (deriv f) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf
      exact hf.2.2
    have hderiv_f0 : ∀ k < m, iteratedDeriv k (deriv f) 0 = 0 := fun k hk ↦ by
      rw [← iteratedDeriv_succ']; exact hf0 (k + 1) (Nat.succ_lt_succ hk)
    obtain ⟨hcd_ih, hiter_ih, _⟩ := ih hderiv_f hderiv_f0
    have hderiv_conv : deriv (causalConv f g) = causalConv (deriv f) g :=
      deriv_causalConv hf1 hf_zero hg
    have hcd : ContDiff ℝ (m + 1) (causalConv f g) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_causalConv hf1 hf_zero hg x).differentiableAt, by simp, ?_⟩
      rwa [hderiv_conv]
    have hiter : ∀ r ≤ m + 1,
        iteratedDeriv r (causalConv f g) = causalConv (iteratedDeriv r f) g := by
      intro r hr
      cases r with
      | zero => simp
      | succ r =>
        rw [iteratedDeriv_succ', hderiv_conv, hiter_ih r (Nat.le_of_succ_le_succ hr),
          iteratedDeriv_succ']
    refine ⟨hcd, hiter, fun r hr ↦ ?_⟩
    rw [hiter r (Nat.le_of_lt hr), causalConv_zero_right]

/-- Smoothness of $f * g$ when $f \in C^m(\mathbb{R})$ has vanishing derivatives of order $< m$ at
$0$ and $g$ is continuous. -/
theorem contDiff_causalConv {m : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ m f) (hf0 : ∀ k < m, iteratedDeriv k f 0 = 0) (hg : Continuous g) :
    ContDiff ℝ m (causalConv f g) :=
  (contDiff_and_iteratedDeriv_causalConv hf hf0 hg).1

/-- Formula $(f * g)^{(r)} = f^{(r)} * g$ for $r \le m$ when $f \in C^m(\mathbb{R})$ has vanishing
derivatives of order $< m$ at $0$ and $g$ is continuous. -/
theorem iteratedDeriv_causalConv {m r : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ m f) (hf0 : ∀ k < m, iteratedDeriv k f 0 = 0) (hg : Continuous g)
    (hr : r ≤ m) :
    iteratedDeriv r (causalConv f g) = causalConv (iteratedDeriv r f) g :=
  (contDiff_and_iteratedDeriv_causalConv hf hf0 hg).2.1 r hr

/-- Global $C^m$ regularity and vanishing derivatives at $0$ are preserved under $n$-fold causal
convolution. -/
private theorem contDiff_and_zero_iteratedCausalConv {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ m g) (hg0 : ∀ k < m, iteratedDeriv k g 0 = 0) (n : ℕ) :
    ContDiff ℝ m (iteratedCausalConv g n) ∧
      ∀ k < m, iteratedDeriv k (iteratedCausalConv g n) 0 = 0 := by
  induction n with
  | zero => simpa using ⟨hg, hg0⟩
  | succ k ih =>
    cases k with
    | zero => simpa using ⟨hg, hg0⟩
    | succ r =>
      rw [iteratedCausalConv_succ g (Nat.succ_pos r)]
      obtain ⟨hcd, _, hzero⟩ := contDiff_and_iteratedDeriv_causalConv ih.1 ih.2 hg.continuous
      exact ⟨hcd, hzero⟩

/-- Causal convolution on $[0, \gamma]$ depends only on the values of its factors on
$[0, \gamma]$. -/
theorem causalConv_eqOn_Icc_of_eqOn {γ : ℝ} {g₁ f₁ g₂ f₂ : ℝ → ℝ}
    (h₁ : Set.EqOn g₁ f₁ (Set.Icc 0 γ)) (h₂ : Set.EqOn g₂ f₂ (Set.Icc 0 γ)) :
    Set.EqOn (causalConv g₁ g₂) (causalConv f₁ f₂) (Set.Icc 0 γ) := by
  intro x hx
  rw [causalConv_apply, causalConv_apply]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hx.1] at hy
  have hyγ : y ∈ Set.Icc 0 γ := ⟨hy.1, hy.2.trans hx.2⟩
  have hxyγ : x - y ∈ Set.Icc 0 γ := ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
  rw [h₁ hyγ, h₂ hxyγ]

/-- Iterated causal convolution on $[0, \gamma]$ depends only on the values of the input function
on $[0, \gamma]$. -/
theorem iteratedCausalConv_eqOn_Icc_of_eqOn {γ : ℝ} {g f : ℝ → ℝ}
    (h : Set.EqOn g f (Set.Icc 0 γ)) (n : ℕ) :
    Set.EqOn (iteratedCausalConv g n) (iteratedCausalConv f n) (Set.Icc 0 γ) := by
  induction n with
  | zero => simpa [iteratedCausalConv_zero] using h
  | succ m ih =>
    cases m with
    | zero => simpa [iteratedCausalConv_one] using h
    | succ k =>
      rw [iteratedCausalConv_succ g (Nat.succ_pos k), iteratedCausalConv_succ f (Nat.succ_pos k)]
      exact causalConv_eqOn_Icc_of_eqOn ih h

/-- The interval space $C_0^{2p}([0, \gamma])$ ($\gamma > 0$) is invariant under $n$-fold
continuous causal convolution: if $f \in C_0^{2p}([0, \gamma])$, then
$f^{*n} \in C_0^{2p}([0, \gamma])$ for every $n \in \mathbb{N}$. -/
theorem iteratedCausalConv_mem_c0Space {p : ℕ} {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : f ∈ c0Space p γ) (n : ℕ) :
    iteratedCausalConv f n ∈ c0Space p γ := by
  have hf' := mem_c0Space_iff.mp hf
  obtain ⟨g, hg_cd, hg_eq, hg_0, _⟩ :=
    exists_contDiff_eqOn_Icc_of_derivWithin_zero hγ hf'.1 hf'.2
  obtain ⟨hgn_cd, hgn_0⟩ := contDiff_and_zero_iteratedCausalConv hg_cd hg_0 n
  have hgn_eq : Set.EqOn (iteratedCausalConv g n) (iteratedCausalConv f n) (Set.Icc 0 γ) :=
    iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq n
  rw [mem_c0Space_iff]
  refine ⟨hgn_cd.contDiffOn.congr hgn_eq.symm, fun k hk ↦ ?_⟩
  rw [← iteratedDeriv_eq_iteratedDerivWithin_Icc hγ hgn_cd hgn_eq hk.le
    (Set.left_mem_Icc.mpr hγ.le), hgn_0 k hk]

/-- One-dimensional triangular Fubini theorem for continuous integrands:
$\int_0^x (\int_0^y H(y, s) \, ds) \, dy = \int_0^x (\int_s^x H(y, s) \, dy) \, ds$. -/
private theorem integral_integral_triangle {H : ℝ → ℝ → ℝ} (hH : Continuous H.uncurry) (x : ℝ) :
    (∫ y in (0 : ℝ)..x, ∫ s in (0 : ℝ)..y, H y s) =
      ∫ s in (0 : ℝ)..x, ∫ y in s..x, H y s := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, ∫ s in (0 : ℝ)..y, H y s
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ∫ y in s..t, H y s
  have hinner_cont : Continuous (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, H y s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH continuous_id
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (∫ s in (0 : ℝ)..t, H t s) t :=
    fun t ↦ intervalIntegral.integral_hasDerivAt_right
      (hinner_cont.intervalIntegrable 0 t)
      (hinner_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hinner_cont.continuousAt
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (∫ s in (0 : ℝ)..t, H t s) t := by
    intro t
    refine hasDerivAt_integral_of_diag_zero (Φ := fun t' s ↦ ∫ y in s..t', H y s)
      (Φ' := H) (fun t' ↦ ?_) hH (fun t' s ↦ ?_) (fun s ↦ intervalIntegral.integral_same) t
    · have hswap : Continuous (Function.uncurry fun s y : ℝ ↦ H y s) :=
        hH.comp (continuous_snd.prodMk continuous_fst)
      have hsymm : (fun s : ℝ ↦ ∫ y in s..t', H y s) = fun s : ℝ ↦ -∫ y in t'..s, H y s := by
        ext s; exact intervalIntegral.integral_symm t' s
      rw [hsymm]
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hswap continuous_id).neg
    · have hH_s : Continuous (fun y : ℝ ↦ H y s) :=
        hH.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_hasDerivAt_right
        (hH_s.intervalIntegrable s t')
        (hH_s.stronglyMeasurableAtFilter volume (𝓝 t'))
        hH_s.continuousAt
  have hdiff_zero : ∀ t : ℝ, HasDerivAt (fun τ ↦ F τ - G τ) 0 t :=
    fun t ↦ by simpa using (hF_deriv t).fun_sub (hG_deriv t)
  have hconst : F x - G x = F 0 - G 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hdiff_zero t).differentiableAt)
      (fun t ↦ (hdiff_zero t).deriv) x 0
  have h0 : F 0 - G 0 = 0 := by simp [F, G]
  linarith

/-- Associativity of continuous-space causal linear convolution:
$((u * v) * w)(x) = (u * (v * w))(x)$ for any continuous functions
$u, v, w : \mathbb{R} \to \mathbb{R}$. -/
theorem causalConv_assoc {u v w : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (x : ℝ) :
    causalConv (causalConv u v) w x = causalConv u (causalConv v w) x := by
  let H : ℝ → ℝ → ℝ := fun y s ↦ u s * v (y - s) * w (x - y)
  have hH : Continuous H.uncurry := by dsimp [H, Function.uncurry]; fun_prop
  have hLHS : causalConv (causalConv u v) w x =
      ∫ y in (0 : ℝ)..x, ∫ s in (0 : ℝ)..y, H y s := by
    rw [causalConv_apply]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [causalConv_apply, ← intervalIntegral.integral_mul_const]
  have hRHS : causalConv u (causalConv v w) x =
      ∫ s in (0 : ℝ)..x, ∫ y in s..x, H y s := by
    rw [causalConv_apply]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [causalConv_apply, ← intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun z ↦ u s * (v z * w (x - s - z))) s (a := s) (b := x)
    rw [sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [H]
    have hxy : x - s - (y - s) = x - y := by ring
    rw [hxy, mul_assoc]
  rw [hLHS, hRHS, integral_integral_triangle hH x]

/-- For any continuous function $f : \mathbb{R} \to \mathbb{R}$ and integers $k, l \ge 1$,
$f^{*(k+l)}(x) = (f^{*k} * f^{*l})(x) = \int_0^x f^{*k}(y) f^{*l}(x - y) \, dy$. -/
theorem iteratedCausalConv_add {f : ℝ → ℝ} (hf : Continuous f) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (x : ℝ) :
    iteratedCausalConv f (k + l) x =
      causalConv (iteratedCausalConv f k) (iteratedCausalConv f l) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction d generalizing x with
  | zero =>
    rw [Nat.add_zero, iteratedCausalConv_succ f hk, iteratedCausalConv_one]
  | succ d ih =>
    have h1d : 1 ≤ 1 + d := Nat.le_add_right 1 d
    have hkd : 1 ≤ k + (1 + d) := le_trans hk (Nat.le_add_right k (1 + d))
    have hadd1 : k + (1 + (d + 1)) = (k + (1 + d)) + 1 := by omega
    have hadd2 : 1 + (d + 1) = (1 + d) + 1 := by omega
    rw [hadd1, hadd2, iteratedCausalConv_succ f hkd, iteratedCausalConv_succ f h1d]
    have hfun : iteratedCausalConv f (k + (1 + d)) =
        causalConv (iteratedCausalConv f k) (iteratedCausalConv f (1 + d)) :=
      funext fun y ↦ ih y h1d
    rw [hfun, causalConv_assoc (continuous_iteratedCausalConv hf k)
      (continuous_iteratedCausalConv hf (1 + d)) hf x]

/-- Equation $f^{*(k+l)}(x) = (f^{*k} * f^{*l})(x)$ for $f \in C_0^{2p}([0, \gamma])$ and
$x \in [0, \gamma]$. -/
theorem iteratedCausalConv_add_of_mem_c0Space {p : ℕ} {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : f ∈ c0Space p γ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {x : ℝ} (hx : x ∈ Set.Icc 0 γ) :
    iteratedCausalConv f (k + l) x =
      causalConv (iteratedCausalConv f k) (iteratedCausalConv f l) x := by
  have hf' := mem_c0Space_iff.mp hf
  obtain ⟨g, hg_cd, hg_eq, _, _⟩ :=
    exists_contDiff_eqOn_Icc_of_derivWithin_zero hγ hf'.1 hf'.2
  calc
    iteratedCausalConv f (k + l) x
        = iteratedCausalConv g (k + l) x :=
          (iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq (k + l) hx).symm
    _ = causalConv (iteratedCausalConv g k) (iteratedCausalConv g l) x :=
          iteratedCausalConv_add hg_cd.continuous hk hl x
    _ = causalConv (iteratedCausalConv f k) (iteratedCausalConv f l) x :=
          causalConv_eqOn_Icc_of_eqOn (iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq k)
            (iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq l) hx

/-- For a global $C^{2p}$ function `g` with vanishing derivatives of order $< 2p$ at $0$, the
parametric convolution integrand $y \mapsto g^{*m}(y) g^{*l}(x_1 - y)$ is $C^{2p}$ on $\mathbb{R}$
and has vanishing derivatives of order $r < 2p$ at both $0$ and $x_1$. -/
private theorem contDiff_and_endpoints_zero_convIntegrand {p : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (2 * p) g) (hg0 : ∀ k < 2 * p, iteratedDeriv k g 0 = 0)
    (m l : ℕ) (x₁ : ℝ) :
    ContDiff ℝ (2 * p) (fun y ↦ iteratedCausalConv g m y * iteratedCausalConv g l (x₁ - y)) ∧
      (∀ r < 2 * p,
        iteratedDeriv r
          (fun y ↦ iteratedCausalConv g m y * iteratedCausalConv g l (x₁ - y)) 0 = 0) ∧
      ∀ r < 2 * p,
        iteratedDeriv r
          (fun y ↦ iteratedCausalConv g m y * iteratedCausalConv g l (x₁ - y)) x₁ = 0 := by
  obtain ⟨hgm_cd, hgm_0⟩ := contDiff_and_zero_iteratedCausalConv hg hg0 m
  obtain ⟨hgl_cd, hgl_0⟩ := contDiff_and_zero_iteratedCausalConv hg hg0 l
  have hgl_sub : ContDiff ℝ (2 * p) (fun y ↦ iteratedCausalConv g l (x₁ - y)) :=
    hgl_cd.comp (contDiff_const.sub contDiff_id)
  refine ⟨hgm_cd.mul hgl_sub, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr_le : (r : WithTop ℕ∞) ≤ (2 * p : ℕ) := by exact_mod_cast hr.le
    rw [iteratedDeriv_fun_mul (hgm_cd.of_le hr_le).contDiffAt (hgl_sub.of_le hr_le).contDiffAt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < 2 * p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hr
    rw [hgm_0 i hi_lt, mul_zero, zero_mul]
  · have hr_le : (r : WithTop ℕ∞) ≤ (2 * p : ℕ) := by exact_mod_cast hr.le
    rw [iteratedDeriv_fun_mul (hgm_cd.of_le hr_le).contDiffAt (hgl_sub.of_le hr_le).contDiffAt]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hri_lt : r - i < 2 * p := lt_of_le_of_lt (Nat.sub_le r i) hr
    have hsub_deriv :=
      congr_fun (iteratedDeriv_comp_const_sub (r - i) (iteratedCausalConv g l) x₁) x₁
    simp only [sub_self, smul_eq_mul] at hsub_deriv
    rw [hsub_deriv, hgl_0 (r - i) hri_lt, mul_zero, mul_zero]

/-- For $f \in C_0^{2p}([0, \gamma])$, $m, l \in \mathbb{N}$, and $0 < x_1 \le \gamma$, the
parametric convolution integrand $y \mapsto f^{*m}(y) f^{*l}(x_1 - y)$ belongs to
$C_{0,\mathrm{per}}^{2p}([0, x_1])$ and has vanishing derivatives of order $r < 2p$ at both
$y = 0$ and $y = x_1$. -/
theorem convIntegrand_mem_c0PerSpace {p : ℕ} {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : f ∈ c0Space p γ) (m l : ℕ) {x₁ : ℝ} (hx₁ : 0 < x₁) (hx₁γ : x₁ ≤ γ) :
    (fun y ↦ iteratedCausalConv f m y * iteratedCausalConv f l (x₁ - y)) ∈ c0PerSpace p x₁ := by
  have hf' := mem_c0Space_iff.mp hf
  obtain ⟨g, hg_cd, hg_eq, hg_0, _⟩ :=
    exists_contDiff_eqOn_Icc_of_derivWithin_zero hγ hf'.1 hf'.2
  obtain ⟨hH_cd, hH_0, hH_x₁⟩ := contDiff_and_endpoints_zero_convIntegrand hg_cd hg_0 m l x₁
  have hH_eq :
      Set.EqOn (fun y ↦ iteratedCausalConv g m y * iteratedCausalConv g l (x₁ - y))
        (fun y ↦ iteratedCausalConv f m y * iteratedCausalConv f l (x₁ - y))
        (Set.Icc 0 x₁) := by
    intro y hy
    have hyγ : y ∈ Set.Icc 0 γ := ⟨hy.1, hy.2.trans hx₁γ⟩
    have hxyγ : x₁ - y ∈ Set.Icc 0 γ := ⟨sub_nonneg.mpr hy.2, (sub_le_self x₁ hy.1).trans hx₁γ⟩
    dsimp only
    rw [iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq m hyγ,
      iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq l hxyγ]
  have hzero_left : ∀ r < 2 * p,
      iteratedDerivWithin r
        (fun y ↦ iteratedCausalConv f m y * iteratedCausalConv f l (x₁ - y))
        (Set.Icc 0 x₁) 0 = 0 := fun r hr ↦ by
    rw [← iteratedDeriv_eq_iteratedDerivWithin_Icc hx₁ hH_cd hH_eq hr.le
      (Set.left_mem_Icc.mpr hx₁.le), hH_0 r hr]
  have hzero_right : ∀ r < 2 * p,
      iteratedDerivWithin r
        (fun y ↦ iteratedCausalConv f m y * iteratedCausalConv f l (x₁ - y))
        (Set.Icc 0 x₁) x₁ = 0 := fun r hr ↦ by
    rw [← iteratedDeriv_eq_iteratedDerivWithin_Icc hx₁ hH_cd hH_eq hr.le
      (Set.right_mem_Icc.mpr hx₁.le), hH_x₁ r hr]
  rw [mem_c0PerSpace_iff, mem_c0Space_iff]
  refine ⟨⟨hH_cd.contDiffOn.congr hH_eq.symm, hzero_left⟩, fun r hr ↦ ?_⟩
  rw [hzero_left r hr, hzero_right r hr]

/-! ### 3. Lemma 1: $O(N^{-2p})$ Convergence Rate of Iterated Discrete Convolutions -/

/-- Supremum $\max_{0 \le y \le x_1} |\frac{d^{2p}}{dy^{2p}} (f^{*q}(y) f(x_1 - y))|$ defined via
within-interval derivatives on $[0, x_1]$. -/
noncomputable def convDerivMax (f : ℝ → ℝ) (p q : ℕ) (x₁ : ℝ) : ℝ :=
  sSup ((fun y ↦ |iteratedDerivWithin (2 * p)
      (fun t ↦ iteratedCausalConv f q t * f (x₁ - t)) (Set.Icc 0 x₁) y|) ''
    Set.Icc 0 x₁)

/-- Definitional expansion of `convDerivMax`. -/
theorem convDerivMax_def (f : ℝ → ℝ) (p q : ℕ) (x₁ : ℝ) :
    convDerivMax f p q x₁ =
      sSup ((fun y ↦ |iteratedDerivWithin (2 * p)
          (fun t ↦ iteratedCausalConv f q t * f (x₁ - t)) (Set.Icc 0 x₁) y|) ''
        Set.Icc 0 x₁) := by rfl

/-- Non-negativity of `convDerivMax f p q x₁` when $0 \le x_1$. -/
theorem convDerivMax_nonneg {f : ℝ → ℝ} (p q : ℕ) {x₁ : ℝ} (hx₁ : 0 ≤ x₁) :
    0 ≤ convDerivMax f p q x₁ := by
  let s := (fun y ↦ |iteratedDerivWithin (2 * p)
      (fun t ↦ iteratedCausalConv f q t * f (x₁ - t)) (Set.Icc 0 x₁) y|) ''
    Set.Icc 0 x₁
  rw [convDerivMax_def]
  change 0 ≤ sSup s
  by_cases hbdd : BddAbove s
  · exact (abs_nonneg _).trans
      (le_csSup hbdd (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hx₁)))
  · rw [Real.sSup_def]; simp [hbdd]

/-- For a global $C^{2p}$ extension `g` of `f` on $[0, \gamma]$ with vanishing derivatives of order
$< 2p$ at $0$ and $0 < x_1 \le \gamma$, `convDerivMax f p q x₁` agrees with the supremum of the
global $2p$-th derivative of $t \mapsto g^{*q}(t) g(x_1 - t)$ on $[0, x_1]$. -/
theorem convDerivMax_eq_sSup_iteratedDeriv {p q : ℕ} {γ x₁ : ℝ} {f g : ℝ → ℝ}
    (hx₁ : 0 < x₁) (hx₁γ : x₁ ≤ γ) (hg : ContDiff ℝ (2 * p) g)
    (hg0 : ∀ k < 2 * p, iteratedDeriv k g 0 = 0) (heq : Set.EqOn g f (Set.Icc 0 γ)) :
    convDerivMax f p q x₁ =
      sSup ((fun y ↦ |iteratedDeriv (2 * p)
          (fun t ↦ iteratedCausalConv g q t * g (x₁ - t)) y|) '' Set.Icc 0 x₁) := by
  obtain ⟨hgm_cd, _⟩ := contDiff_and_zero_iteratedCausalConv hg hg0 q
  have hH_cd : ContDiff ℝ (2 * p) (fun t ↦ iteratedCausalConv g q t * g (x₁ - t)) :=
    hgm_cd.mul (hg.comp (contDiff_const.sub contDiff_id))
  have hH_eq :
      Set.EqOn (fun t ↦ iteratedCausalConv g q t * g (x₁ - t))
        (fun t ↦ iteratedCausalConv f q t * f (x₁ - t)) (Set.Icc 0 x₁) := by
    intro t ht
    have htγ : t ∈ Set.Icc 0 γ := ⟨ht.1, ht.2.trans hx₁γ⟩
    have hxtγ : x₁ - t ∈ Set.Icc 0 γ := ⟨sub_nonneg.mpr ht.2, (sub_le_self x₁ ht.1).trans hx₁γ⟩
    dsimp only
    rw [iteratedCausalConv_eqOn_Icc_of_eqOn heq q htγ, heq hxtγ]
  rw [convDerivMax_def]
  congr 1
  refine Set.image_congr fun y hy ↦ ?_
  rw [iteratedDeriv_eq_iteratedDerivWithin_Icc hx₁ hH_cd hH_eq le_rfl hy]

/-- The finite set of $r$-tuples $(j_1, \ldots, j_r) \in \{0, \ldots, k\}^r$ summing to $k$. -/
def convMultiIndices (r k : ℕ) : Finset (Fin r → Fin (k + 1)) :=
  Finset.univ.filter (fun j : Fin r → Fin (k + 1) ↦ ∑ i : Fin r, (j i : ℕ) = k)

/-- Definitional expansion of `convMultiIndices`. -/
theorem convMultiIndices_def (r k : ℕ) :
    convMultiIndices r k =
      Finset.univ.filter (fun j : Fin r → Fin (k + 1) ↦ ∑ i : Fin r, (j i : ℕ) = k) := by rfl

@[simp, grind =]
theorem mem_convMultiIndices_iff {r k : ℕ} {j : Fin r → Fin (k + 1)} :
    j ∈ convMultiIndices r k ↔ ∑ i : Fin r, (j i : ℕ) = k := by simp [convMultiIndices]

/-- Individual multi-index term
$\max_{0 \le y \le x_{j_1}} |\frac{d^{2p}}{dy^{2p}} f^{*q}(y) f(x_{j_1} - y)|
\prod_{\ell=2}^r f(x_{j_\ell})$ appearing inside $C_2(n, x_k)$. -/
noncomputable def convMultiIndexTerm (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N q r k : ℕ)
    (j : Fin r → Fin (k + 1)) : ℝ :=
  if hr : 0 < r then
    let i₀ : Fin r := ⟨0, hr⟩
    convDerivMax f p q (meshNode γ N (j i₀ : ℕ)) *
      ∏ i ∈ Finset.univ.erase i₀, f (meshNode γ N (j i : ℕ))
  else 0

/-- Definitional expansion of `convMultiIndexTerm`. -/
theorem convMultiIndexTerm_def (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N q r k : ℕ)
    (j : Fin r → Fin (k + 1)) :
    convMultiIndexTerm f p γ N q r k j =
      if hr : 0 < r then
        let i₀ : Fin r := ⟨0, hr⟩
        convDerivMax f p q (meshNode γ N (j i₀ : ℕ)) *
          ∏ i ∈ Finset.univ.erase i₀, f (meshNode γ N (j i : ℕ))
      else 0 := by rfl

/-- The quantity $C_2(n, x_k)$:
$C_2(n, x_k) = \max_{m=2,\ldots,n} \max_{j_1 + \cdots + j_{m-1} = k}
\max_{0 \le y \le x_{j_1}} |\frac{d^{2p}}{dy^{2p}} f^{*(n+1-m)}(y) f(x_{j_1} - y)|
\prod_{\ell=2}^{m-1} f(x_{j_\ell})$. -/
noncomputable def convErrorC2 (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N n k : ℕ) : ℝ :=
  (Finset.Icc 2 n).fold max 0 fun m ↦
    (convMultiIndices (m - 1) k).fold max 0 fun j ↦
      convMultiIndexTerm f p γ N (n + 1 - m) (m - 1) k j

/-- Definitional expansion of `convErrorC2`. -/
theorem convErrorC2_def (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N n k : ℕ) :
    convErrorC2 f p γ N n k =
      (Finset.Icc 2 n).fold max 0 fun m ↦
        (convMultiIndices (m - 1) k).fold max 0 fun j ↦
          convMultiIndexTerm f p γ N (n + 1 - m) (m - 1) k j := by rfl

private theorem fold_max_zero_nonneg {α : Type*} (s : Finset α) (g : α → ℝ) :
    0 ≤ s.fold max 0 g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.fold_cons]; exact le_max_of_le_right ih

private theorem le_fold_max_zero {α : Type*} {s : Finset α} (g : α → ℝ) {x : α} (hx : x ∈ s) :
    g x ≤ s.fold max 0 g := by
  classical
  rw [← Finset.insert_erase hx, Finset.fold_insert (Finset.notMem_erase x s)]
  exact le_max_left _ _

private theorem fold_max_zero_mul_le {α : Type*} (s : Finset α) (g : α → ℝ) {a b : ℝ}
    (hb : 0 ≤ b) (h : ∀ x ∈ s, g x * a ≤ b) :
    s.fold max 0 g * a ≤ b := by
  induction s using Finset.cons_induction with
  | empty => simp [hb]
  | cons x s hx ih =>
    rw [Finset.fold_cons]
    rcases max_choice (g x) (s.fold max 0 g) with hmax | hmax <;> rw [hmax]
    · exact h x (Finset.mem_cons_self x s)
    · exact ih fun y hy ↦ h y (Finset.mem_cons_of_mem hy)

/-- `convErrorC2 f p γ N n k` is always non-negative. -/
theorem convErrorC2_nonneg (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N n k : ℕ) :
    0 ≤ convErrorC2 f p γ N n k := by
  rw [convErrorC2_def]
  exact fold_max_zero_nonneg _ _

/-- Key inequality $m = 2$ for $C_2(n + 1, x_k)$: for all $n \ge 1$,
$\max_{0 \le y \le x_k} |\frac{d^{2p}}{dy^{2p}} f^{*n}(y) f(x_k - y)| \le C_2(n + 1, x_k)$. -/
theorem convDerivMax_le_convErrorC2 (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    convDerivMax f p n (meshNode γ N k) ≤ convErrorC2 f p γ N (n + 1) k := by
  let idx₀ : Fin 1 → Fin (k + 1) := fun _ ↦ ⟨k, Nat.lt_succ_self k⟩
  have hidx₀ : idx₀ ∈ convMultiIndices 1 k := by simp [convMultiIndices, idx₀]
  have hterm : convMultiIndexTerm f p γ N n 1 k idx₀ = convDerivMax f p n (meshNode γ N k) := by
    simp [convMultiIndexTerm, idx₀]
  have hm : 2 ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hsub : n + 1 + 1 - 2 = n := by omega
  rw [convErrorC2_def]
  calc
    convDerivMax f p n (meshNode γ N k)
        = convMultiIndexTerm f p γ N (n + 1 + 1 - 2) 1 k idx₀ := by rw [hsub, hterm]
    _ ≤ (convMultiIndices 1 k).fold max 0
          (fun j ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - 2) 1 k j) :=
          le_fold_max_zero (fun j ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - 2) 1 k j) hidx₀
    _ ≤ (Finset.Icc 2 (n + 1)).fold max 0
          (fun m ↦ (convMultiIndices (m - 1) k).fold max 0
            (fun j ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - m) (m - 1) k j)) :=
          le_fold_max_zero
            (fun m ↦ (convMultiIndices (m - 1) k).fold max 0
              (fun j ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - m) (m - 1) k j)) hm

private theorem prod_univ_erase_zero {s : ℕ} (F : Fin (s + 1) → ℝ) :
    (∏ i ∈ Finset.univ.erase (0 : Fin (s + 1)), F i) = ∏ i : Fin s, F i.succ := by
  refine (Finset.prod_bij (fun (i : Fin s) _ ↦ i.succ) ?_ ?_ ?_ ?_).symm
  · intro i _; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
  · intro j hj; exact ⟨j.pred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, Fin.succ_pred j _⟩
  · intro _ _; rfl

private theorem prod_univ_erase_zero_succ {s : ℕ} (G : Fin (s + 2) → ℝ) :
    (∏ i ∈ Finset.univ.erase (0 : Fin (s + 2)), G i) =
      (∏ i ∈ Finset.univ.erase (0 : Fin (s + 1)), G i.castSucc) * G (Fin.last (s + 1)) := by
  rw [prod_univ_erase_zero G, Fin.prod_univ_castSucc, prod_univ_erase_zero (fun i ↦ G i.castSucc),
    Fin.succ_last]
  rfl

private theorem exists_convMultiIndices_succ_mul (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N q : ℕ)
    {r : ℕ} (hr : 0 < r) {j k : ℕ} (hjk : j ≤ k)
    {idx : Fin r → Fin (j + 1)} (hidx : idx ∈ convMultiIndices r j) :
    ∃ idx' ∈ convMultiIndices (r + 1) k,
      convMultiIndexTerm f p γ N q r j idx * f (meshNode γ N (k - j)) =
        convMultiIndexTerm f p γ N q (r + 1) k idx' := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let idx₀ : Fin (s + 1) → Fin (k + 1) := fun i ↦ Fin.castLE (Nat.succ_le_succ hjk) (idx i)
  let lastVal : Fin (k + 1) := ⟨k - j, by omega⟩
  let idx' : Fin (s + 2) → Fin (k + 1) := Fin.snoc idx₀ lastVal
  have hsum : ∑ i : Fin (s + 1), (idx i : ℕ) = j := mem_convMultiIndices_iff.mp hidx
  refine ⟨idx', ?_, ?_⟩
  · rw [mem_convMultiIndices_iff, Fin.sum_univ_castSucc]
    simp only [idx', Fin.snoc_castSucc, Fin.snoc_last, idx₀, Fin.val_castLE, lastVal]
    omega
  · have hpos1 : 0 < s + 1 := Nat.succ_pos s
    have hpos2 : 0 < s + 2 := Nat.succ_pos (s + 1)
    simp only [convMultiIndexTerm, hpos1, hpos2, ↓reduceDIte]
    have h0_eq : (⟨0, hpos2⟩ : Fin (s + 2)) = (0 : Fin (s + 2)) := rfl
    have h0_eq1 : (⟨0, hpos1⟩ : Fin (s + 1)) = (0 : Fin (s + 1)) := rfl
    have hhead : (idx' ⟨0, hpos2⟩ : ℕ) = (idx ⟨0, hpos1⟩ : ℕ) := by
      have hcast : (⟨0, hpos2⟩ : Fin (s + 2)) = Fin.castSucc (⟨0, hpos1⟩ : Fin (s + 1)) := rfl
      rw [hcast]; simp [idx', idx₀]
    rw [hhead, h0_eq, h0_eq1,
      prod_univ_erase_zero_succ (fun i : Fin (s + 2) ↦ f (meshNode γ N (idx' i : ℕ)))]
    simp only [idx', Fin.snoc_castSucc, Fin.snoc_last, idx₀, Fin.val_castLE, lastVal, mul_assoc]

/-- Key inductive inequality for $C_2(n, x_k)$: for $j \le k$,
$C_2(n, x_j) f(x_{k - j}) \le C_2(n + 1, x_k)$. -/
theorem convErrorC2_mul_le_succ (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N n : ℕ)
    {j k : ℕ} (hjk : j ≤ k) :
    convErrorC2 f p γ N n j * f (meshNode γ N (k - j)) ≤
      convErrorC2 f p γ N (n + 1) k := by
  rw [convErrorC2_def f p γ N n j]
  refine fold_max_zero_mul_le (Finset.Icc 2 n) _ (convErrorC2_nonneg f p γ N (n + 1) k)
    fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  refine fold_max_zero_mul_le (convMultiIndices r j) _
    (convErrorC2_nonneg f p γ N (n + 1) k) fun idx hidx ↦ ?_
  have hr : 0 < r := by omega
  obtain ⟨idx', hidx', hterm_eq⟩ :=
    exists_convMultiIndices_succ_mul f p γ N (n + 1 - (r + 1)) hr hjk hidx
  change convMultiIndexTerm f p γ N (n + 1 - (r + 1)) r j idx * f (meshNode γ N (k - j)) ≤
    convErrorC2 f p γ N (n + 1) k
  rw [hterm_eq, convErrorC2_def]
  have hm1 : r + 2 ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub1 : n + 1 + 1 - (r + 2) = n + 1 - (r + 1) := by omega
  calc
    convMultiIndexTerm f p γ N (n + 1 - (r + 1)) (r + 1) k idx'
        = convMultiIndexTerm f p γ N (n + 1 + 1 - (r + 2)) (r + 2 - 1) k idx' := by
          rw [hsub1]; rfl
    _ ≤ (convMultiIndices (r + 2 - 1) k).fold max 0
          (fun l ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - (r + 2)) (r + 2 - 1) k l) :=
          le_fold_max_zero
            (fun l ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - (r + 2)) (r + 2 - 1) k l) hidx'
    _ ≤ (Finset.Icc 2 (n + 1)).fold max 0
          (fun m' ↦ (convMultiIndices (m' - 1) k).fold max 0
            (fun l ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - m') (m' - 1) k l)) :=
          le_fold_max_zero
            (fun m' ↦ (convMultiIndices (m' - 1) k).fold max 0
              (fun l ↦ convMultiIndexTerm f p γ N (n + 1 + 1 - m') (m' - 1) k l)) hm1

/-- Explicit positive Euler--Maclaurin constant
$C_1(p, \gamma) = \frac{(\max(1, \gamma))^{2p + 1}}{12 (2\pi)^{2p - 2}} > 0$. -/
noncomputable def trapezoidalConvC1 (p : ℕ) (γ : ℝ) : ℝ :=
  (max 1 γ) ^ (2 * p + 1) / (12 * (2 * Real.pi) ^ (2 * p - 2))

/-- Definitional expansion of `trapezoidalConvC1`. -/
theorem trapezoidalConvC1_def (p : ℕ) (γ : ℝ) :
    trapezoidalConvC1 p γ =
      (max 1 γ) ^ (2 * p + 1) / (12 * (2 * Real.pi) ^ (2 * p - 2)) := by rfl

/-- The Euler--Maclaurin constant `trapezoidalConvC1 p γ` is strictly positive for all $p$ and
$\gamma$. -/
theorem trapezoidalConvC1_pos (p : ℕ) (γ : ℝ) : 0 < trapezoidalConvC1 p γ := by
  rw [trapezoidalConvC1_def]
  have hmax : (0 : ℝ) < max 1 γ := lt_of_lt_of_le zero_lt_one (le_max_left 1 γ)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Single-step composite trapezoidal rule error bound on $[0, x_k]$ for the convolution integrand
$y \mapsto f^{*m}(y) f(x_k - y)$. -/
theorem abs_discreteConv_sub_causalConv_le {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (m : ℕ) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    |discreteConv (meshStep γ N) (sampleOnMesh (iteratedCausalConv f m) γ N)
        (sampleOnMesh f γ N) k -
      causalConv (iteratedCausalConv f m) f (meshNode γ N k)| ≤
      trapezoidalConvC1 p γ * convDerivMax f p m (meshNode γ N k) *
        (N : ℝ) ^ (-(2 * p : ℤ)) := by
  have hfm : iteratedCausalConv f m ∈ c0Space p γ := iteratedCausalConv_mem_c0Space hγ hf m
  have hf0 : f 0 = 0 := mem_c0Space_zero_eq_zero hp hf
  have hfm0 : iteratedCausalConv f m 0 = 0 := mem_c0Space_zero_eq_zero hp hfm
  have hC1_pos : 0 < trapezoidalConvC1 p γ := trapezoidalConvC1_pos p γ
  have hxk_mem : meshNode γ N k ∈ Set.Icc 0 γ := meshNode_mem_Icc hγ.le hk
  have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-(2 * p : ℤ)) := zpow_nonneg (Nat.cast_nonneg N) _
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [discreteConv_zero_of_left_zero (by simp [hfm0]), meshNode_zero,
      causalConv_zero_right, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hC1_pos.le (convDerivMax_nonneg p m (by simp))) hNpow_nonneg
  · let xk : ℝ := meshNode γ N k
    have hxk_pos : 0 < xk := by
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hh_pos : 0 < meshStep γ N := meshStep_pos hγ (by omega)
      simpa [xk, meshNode_def] using mul_pos hk_posR hh_pos
    have hf' := mem_c0Space_iff.mp hf
    obtain ⟨g, hg_cd, hg_eq, hg_0, _⟩ :=
      exists_contDiff_eqOn_Icc_of_derivWithin_zero hγ hf'.1 hf'.2
    obtain ⟨hH_cd, hH_0, hH_xk⟩ := contDiff_and_endpoints_zero_convIntegrand hg_cd hg_0 m 1 xk
    let H : ℝ → ℝ := fun y ↦ iteratedCausalConv g m y * g (xk - y)
    have hH_cd' : ContDiff ℝ (2 * p) H := by simpa [H, iteratedCausalConv_one] using hH_cd
    have hH_0' : ∀ r < 2 * p, iteratedDeriv r H 0 = 0 := by
      simpa [H, iteratedCausalConv_one] using hH_0
    have hH_xk' : ∀ r < 2 * p, iteratedDeriv r H xk = 0 := by
      simpa [H, iteratedCausalConv_one] using hH_xk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hstep_eq : trapezoidalStep 0 xk k = meshStep γ N := by
      rw [trapezoidalStep_def, sub_zero, show xk = (k : ℝ) * meshStep γ N from rfl,
        mul_div_cancel_left₀ _ hk0]
    have hnode_eq : ∀ j : ℕ, trapezoidalNode 0 xk k j = meshNode γ N j := fun j ↦ by
      rw [trapezoidalNode_def, zero_add, hstep_eq, meshNode_def]
    have hg0 : g 0 = 0 := by
      rw [hg_eq (Set.left_mem_Icc.mpr hγ.le), hf0]
    have hgm0 : iteratedCausalConv g m 0 = 0 := by
      rw [iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq m (Set.left_mem_Icc.mpr hγ.le), hfm0]
    have hH0 : H 0 = 0 := by simp [H, hgm0]
    have hHxk : H xk = 0 := by simp [H, hg0]
    have htrap_eq : compositeTrapezoidal H 0 xk k =
        discreteConv (meshStep γ N) (sampleOnMesh (iteratedCausalConv f m) γ N)
          (sampleOnMesh f γ N) k := by
      rw [compositeTrapezoidal_eq_step_mul_sum_Ico H 0 xk hk_pos.ne', hstep_eq, hH0, hHxk,
        add_zero, zero_div, zero_add, discreteConv_apply,
        Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk_pos]
      simp only [sampleOnMesh_apply, meshNode_zero, Nat.sub_self, hfm0, hf0, zero_mul, mul_zero,
        zero_add, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := (Finset.mem_Ico.mp hj).2.le
      have hjN : j ≤ N := hj_le.trans hk
      have hkjN : k - j ≤ N := (Nat.sub_le k j).trans hk
      rw [hnode_eq j, meshNode_sub hj_le]
      dsimp [H]
      rw [iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq m (meshNode_mem_Icc hγ.le hjN),
        ← meshNode_sub hj_le, hg_eq (meshNode_mem_Icc hγ.le hkjN)]
    have hsum_zero :
        ∑ r ∈ Finset.Icc 1 p,
          ((_root_.bernoulli (2 * r) : ℝ) / ((Nat.factorial (2 * r)) : ℝ)) *
            ((xk - 0) / k) ^ (2 * r) *
            (iteratedDeriv (2 * r - 1) H xk - iteratedDeriv (2 * r - 1) H 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [hH_xk' (2 * r - 1) (by omega), hH_0' (2 * r - 1) (by omega), sub_self, mul_zero]
    have hH_bound : ∀ y ∈ Set.Icc 0 xk,
        |iteratedDeriv (2 * p) H y| ≤ convDerivMax f p m xk := by
      intro y hy
      rw [convDerivMax_eq_sSup_iteratedDeriv hxk_pos hxk_mem.2 hg_cd hg_0 hg_eq]
      have hcont : Continuous (fun t ↦ |iteratedDeriv (2 * p) H t|) :=
        (hH_cd'.continuous_iteratedDeriv (2 * p) le_rfl).abs
      exact le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn)
        (Set.mem_image_of_mem _ hy)
    have hem := Quadrature.abs_compositeTrapezoidal_eulerMaclaurin_sub_le
      hxk_mem.1 hk_pos hp hH_cd' hH_bound
    rw [hsum_zero, sub_zero, sub_zero, htrap_eq] at hem
    have hconv_eq : (∫ y in (0 : ℝ)..xk, H y) = causalConv (iteratedCausalConv f m) f xk := by
      change causalConv (iteratedCausalConv g m) g xk = causalConv (iteratedCausalConv f m) f xk
      exact causalConv_eqOn_Icc_of_eqOn (iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq m) hg_eq
        hxk_mem
    rw [hconv_eq] at hem
    refine hem.trans ?_
    have hquot : xk ^ (2 * p + 1) / (k : ℝ) ^ (2 * p) =
        (xk * γ ^ (2 * p)) * ((N : ℝ) ^ (2 * p))⁻¹ := by
      have hxk_div : xk / (k : ℝ) = γ / (N : ℝ) := by
        rw [show xk = meshNode γ N k from rfl, meshNode_def, meshStep_def,
          mul_div_cancel_left₀ _ hk0]
      rw [pow_succ', mul_div_assoc, ← div_pow, hxk_div, div_pow, div_eq_mul_inv, mul_assoc]
    have hmax_γ : γ ≤ max 1 γ := le_max_right 1 γ
    have hpow_le : xk * γ ^ (2 * p) ≤ (max 1 γ) ^ (2 * p + 1) := by
      rw [pow_succ']
      exact mul_le_mul (hxk_mem.2.trans hmax_γ) (pow_le_pow_left₀ hγ.le hmax_γ (2 * p))
        (pow_nonneg hγ.le _) (le_trans zero_le_one (le_max_left 1 γ))
    have hzpow : (N : ℝ) ^ (-(2 * p : ℤ)) = ((N : ℝ) ^ (2 * p))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_ofNat, ← Nat.cast_mul, zpow_natCast]
    have hB_nonneg : 0 ≤ convDerivMax f p m xk := convDerivMax_nonneg p m hxk_mem.1
    rw [hzpow, trapezoidalConvC1_def]
    calc
      1 / (12 * (2 * Real.pi) ^ (2 * p - 2)) * convDerivMax f p m xk *
          xk ^ (2 * p + 1) / (k : ℝ) ^ (2 * p)
          = (1 / (12 * (2 * Real.pi) ^ (2 * p - 2))) * convDerivMax f p m xk *
              (xk * γ ^ (2 * p)) * ((N : ℝ) ^ (2 * p))⁻¹ := by rw [mul_div_assoc, hquot]; ring
      _ ≤ (1 / (12 * (2 * Real.pi) ^ (2 * p - 2))) * convDerivMax f p m xk *
            (max 1 γ) ^ (2 * p + 1) * ((N : ℝ) ^ (2 * p))⁻¹ := by gcongr
      _ = (max 1 γ) ^ (2 * p + 1) / (12 * (2 * Real.pi) ^ (2 * p - 2)) *
            convDerivMax f p m xk * ((N : ℝ) ^ (2 * p))⁻¹ := by ring

/-- Explicit-constant convergence bound for iterated discrete linear convolutions on
$C_0^{2p}([0, \gamma])$: for $f \in C_0^{2p}([0, \gamma])$ non-negative on $[0, \gamma]$ with
$p \ge 1$, $\gamma > 0$, $n \ge 2$, $N \ge 1$, and $k \le N$,
$|\bar{f}^{\circledast n}(x_k) - f^{*n}(x_k)| \le
(1 + x_k)^{n - 2} C_1(p, \gamma) C_2(n, x_k) N^{-2p}$. -/
theorem fNumConvErr_explicit {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N k : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (hk : k ≤ N) :
    |iteratedDiscreteConv (meshStep γ N) (sampleOnMesh f γ N) n k -
      iteratedCausalConv f n (meshNode γ N k)| ≤
      (1 + meshNode γ N k) ^ (n - 2) * trapezoidalConvC1 p γ *
        convErrorC2 f p γ N n k * (N : ℝ) ^ (-(2 * p : ℤ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d generalizing k with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, pow_zero, one_mul, iteratedDiscreteConv_two,
      iteratedCausalConv_two]
    have hstep := abs_discreteConv_sub_causalConv_le hp hγ hf 1 hN hk
    rw [iteratedCausalConv_one] at hstep
    refine hstep.trans ?_
    have hC2 := convDerivMax_le_convErrorC2 f p γ N le_rfl k
    have hC1 : 0 ≤ trapezoidalConvC1 p γ := (trapezoidalConvC1_pos p γ).le
    have hNpow : 0 ≤ (N : ℝ) ^ (-(2 * p : ℤ)) := zpow_nonneg (Nat.cast_nonneg N) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 hC1) hNpow
  | succ d ih =>
    set nBar := 2 + d
    have hnBar1 : 1 ≤ nBar := by omega
    have hadd : 2 + (d + 1) = nBar + 1 := by omega
    rw [hadd, iteratedDiscreteConv_succ _ _ hnBar1, iteratedCausalConv_succ _ hnBar1]
    set h := meshStep γ N
    set fBar := sampleOnMesh f γ N
    set fBar_n := iteratedDiscreteConv h fBar nBar
    set f_n := iteratedCausalConv f nBar
    have hsplit : discreteConv h fBar_n fBar k - causalConv f_n f (meshNode γ N k) =
        (discreteConv h fBar_n fBar k - discreteConv h (sampleOnMesh f_n γ N) fBar k) +
        (discreteConv h (sampleOnMesh f_n γ N) fBar k -
          causalConv f_n f (meshNode γ N k)) := by ring
    have htri : |discreteConv h fBar_n fBar k - causalConv f_n f (meshNode γ N k)| ≤
        |discreteConv h fBar_n fBar k - discreteConv h (sampleOnMesh f_n γ N) fBar k| +
        |discreteConv h (sampleOnMesh f_n γ N) fBar k -
          causalConv f_n f (meshNode γ N k)| := by rw [hsplit]; exact abs_add_le _ _
    have hh_nonneg : 0 ≤ h := meshStep_nonneg hγ.le N
    have hC1_nonneg : 0 ≤ trapezoidalConvC1 p γ := (trapezoidalConvC1_pos p γ).le
    have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-(2 * p : ℤ)) := zpow_nonneg (Nat.cast_nonneg N) _
    have hxk_nonneg : 0 ≤ meshNode γ N k := meshNode_nonneg hγ.le N k
    have hI :
        |discreteConv h fBar_n fBar k - discreteConv h (sampleOnMesh f_n γ N) fBar k| ≤
          meshNode γ N k * (1 + meshNode γ N k) ^ (nBar - 2) *
            trapezoidalConvC1 p γ * convErrorC2 f p γ N (nBar + 1) k *
            (N : ℝ) ^ (-(2 * p : ℤ)) := by
      rw [discreteConv_apply, discreteConv_apply, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_nonneg hh_nonneg]
      have hsum_abs :
          |∑ j ∈ Finset.range (k + 1),
              (fBar_n j * fBar (k - j) - sampleOnMesh f_n γ N j * fBar (k - j))| ≤
            ∑ j ∈ Finset.range k,
              |fBar_n j - f_n (meshNode γ N j)| * f (meshNode γ N (k - j)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_range_succ]
        have hlast :
            |fBar_n k * fBar (k - k) - sampleOnMesh f_n γ N k * fBar (k - k)| = 0 := by
          simp [fBar, sampleOnMesh_apply, mem_c0Space_zero_eq_zero hp hf]
        rw [hlast, add_zero]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfkj : 0 ≤ fBar (k - j) :=
          hf_nonneg _ (meshNode_mem_Icc hγ.le (le_trans (Nat.sub_le k j) hk))
        rw [← sub_mul, abs_mul, abs_of_nonneg hfkj]; rfl
      refine (mul_le_mul_of_nonneg_left hsum_abs hh_nonneg).trans ?_
      have hterm_le : ∀ j ∈ Finset.range k,
          |fBar_n j - f_n (meshNode γ N j)| * f (meshNode γ N (k - j)) ≤
            (1 + meshNode γ N k) ^ (nBar - 2) * trapezoidalConvC1 p γ *
              convErrorC2 f p γ N (nBar + 1) k * (N : ℝ) ^ (-(2 * p : ℤ)) := by
        intro j hj
        have hjk : j ≤ k := (Finset.mem_range.mp hj).le
        have hjN : j ≤ N := le_trans hjk hk
        have hfkj : 0 ≤ f (meshNode γ N (k - j)) :=
          hf_nonneg _ (meshNode_mem_Icc hγ.le (le_trans (Nat.sub_le k j) hk))
        have hih_j := ih hjN (by omega)
        have hpow_mono : (1 + meshNode γ N j) ^ (nBar - 2) ≤
            (1 + meshNode γ N k) ^ (nBar - 2) :=
          pow_le_pow_left₀ (by linarith [meshNode_nonneg hγ.le N j])
            (add_le_add_right (meshNode_le_of_le hγ.le hjk) 1) (nBar - 2)
        have hC2_step := convErrorC2_mul_le_succ f p γ N nBar hjk
        calc
          |fBar_n j - f_n (meshNode γ N j)| * f (meshNode γ N (k - j))
              ≤ ((1 + meshNode γ N j) ^ (nBar - 2) * trapezoidalConvC1 p γ *
                  convErrorC2 f p γ N nBar j * (N : ℝ) ^ (-(2 * p : ℤ))) *
                f (meshNode γ N (k - j)) := mul_le_mul_of_nonneg_right hih_j hfkj
          _ = (1 + meshNode γ N j) ^ (nBar - 2) * trapezoidalConvC1 p γ *
                (convErrorC2 f p γ N nBar j * f (meshNode γ N (k - j))) *
                (N : ℝ) ^ (-(2 * p : ℤ)) := by ring
          _ ≤ (1 + meshNode γ N k) ^ (nBar - 2) * trapezoidalConvC1 p γ *
                convErrorC2 f p γ N (nBar + 1) k *
                (N : ℝ) ^ (-(2 * p : ℤ)) := by
                refine mul_le_mul_of_nonneg_right ?_ hNpow_nonneg
                refine mul_le_mul (mul_le_mul_of_nonneg_right hpow_mono hC1_nonneg) hC2_step
                  (mul_nonneg (convErrorC2_nonneg f p γ N nBar j) hfkj) (by positivity)
      calc
        h * ∑ j ∈ Finset.range k,
            |fBar_n j - f_n (meshNode γ N j)| * f (meshNode γ N (k - j))
            ≤ h * ∑ _j ∈ Finset.range k,
                ((1 + meshNode γ N k) ^ (nBar - 2) * trapezoidalConvC1 p γ *
                  convErrorC2 f p γ N (nBar + 1) k * (N : ℝ) ^ (-(2 * p : ℤ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hh_nonneg
        _ = meshNode γ N k * (1 + meshNode γ N k) ^ (nBar - 2) *
              trapezoidalConvC1 p γ * convErrorC2 f p γ N (nBar + 1) k *
              (N : ℝ) ^ (-(2 * p : ℤ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                show h = meshStep γ N from rfl, ← mul_assoc (meshStep γ N) (k : ℝ),
                mul_comm (meshStep γ N) (k : ℝ), ← meshNode_def]
              ring
    have hII :
        |discreteConv h (sampleOnMesh f_n γ N) fBar k -
          causalConv f_n f (meshNode γ N k)| ≤
          1 * (1 + meshNode γ N k) ^ (nBar - 2) *
            trapezoidalConvC1 p γ * convErrorC2 f p γ N (nBar + 1) k *
            (N : ℝ) ^ (-(2 * p : ℤ)) := by
      have hstep := abs_discreteConv_sub_causalConv_le hp hγ hf nBar hN hk
      refine hstep.trans ?_
      have hC2 := convDerivMax_le_convErrorC2 f p γ N hnBar1 k
      have h1_le_pow : (1 : ℝ) ≤ (1 + meshNode γ N k) ^ (nBar - 2) :=
        one_le_pow₀ (by linarith)
      calc
        trapezoidalConvC1 p γ * convDerivMax f p nBar (meshNode γ N k) *
            (N : ℝ) ^ (-(2 * p : ℤ))
            ≤ trapezoidalConvC1 p γ * convErrorC2 f p γ N (nBar + 1) k *
                (N : ℝ) ^ (-(2 * p : ℤ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 hC1_nonneg) hNpow_nonneg
        _ = 1 * (trapezoidalConvC1 p γ * convErrorC2 f p γ N (nBar + 1) k *
              (N : ℝ) ^ (-(2 * p : ℤ))) := (one_mul _).symm
        _ ≤ (1 + meshNode γ N k) ^ (nBar - 2) *
              (trapezoidalConvC1 p γ * convErrorC2 f p γ N (nBar + 1) k *
                (N : ℝ) ^ (-(2 * p : ℤ))) :=
              mul_le_mul_of_nonneg_right h1_le_pow
                (mul_nonneg (mul_nonneg hC1_nonneg (convErrorC2_nonneg _ _ _ _ _ _)) hNpow_nonneg)
        _ = 1 * (1 + meshNode γ N k) ^ (nBar - 2) *
              trapezoidalConvC1 p γ * convErrorC2 f p γ N (nBar + 1) k *
              (N : ℝ) ^ (-(2 * p : ℤ)) := by ring
    have hpow_succ : (1 + meshNode γ N k) ^ (nBar + 1 - 2) =
        (meshNode γ N k + 1) * (1 + meshNode γ N k) ^ (nBar - 2) := by
      have hsub : nBar + 1 - 2 = (nBar - 2) + 1 := by omega
      rw [hsub, pow_succ', add_comm 1 (meshNode γ N k)]
    refine htri.trans ((add_le_add hI hII).trans_eq ?_)
    rw [hpow_succ]; ring

/-- Existential-constant convergence bound for iterated discrete linear convolutions on
$C_0^{2p}([0, \gamma])$: for $p \ge 1$ and $\gamma > 0$, there exists $C_1 > 0$ such that for all
non-negative $f \in C_0^{2p}([0, \gamma])$, $n \ge 2$, $N \ge 1$, and $k \le N$,
$|\bar{f}^{\circledast n}(x_k) - f^{*n}(x_k)| \le (1 + x_k)^{n - 2} C_1 C_2(n, x_k) N^{-2p}$. -/
theorem fNumConvErr {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C₁ > 0, ∀ {f : ℝ → ℝ}, f ∈ c0Space p γ → (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) →
      ∀ {n N k : ℕ}, 2 ≤ n → 1 ≤ N → k ≤ N →
        |iteratedDiscreteConv (meshStep γ N) (sampleOnMesh f γ N) n k -
          iteratedCausalConv f n (meshNode γ N k)| ≤
          (1 + meshNode γ N k) ^ (n - 2) * C₁ * convErrorC2 f p γ N n k *
            (N : ℝ) ^ (-(2 * p : ℤ)) :=
  ⟨trapezoidalConvC1 p γ, trapezoidalConvC1_pos p γ,
    fun hf hf_nonneg _ _ _ hn hN hk ↦ fNumConvErr_explicit hp hγ hf hf_nonneg hn hN hk⟩

/-! ### 4. Theorem 1: Convergence Rate of Newton--Cotes Failure-Probability Approximation -/

/-- The uniform mesh maximum $\overline{C}_2(n, \gamma) := \max_{k=0,\ldots,N} (1 + x_k)^{n - 2}
C_2(n, x_k)$. -/
noncomputable def convErrorC2Bar (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N n : ℕ) : ℝ :=
  (Finset.range (N + 1)).fold max 0 fun k ↦
    (1 + meshNode γ N k) ^ (n - 2) * convErrorC2 f p γ N n k

/-- Definitional expansion of `convErrorC2Bar`. -/
theorem convErrorC2Bar_def (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N n : ℕ) :
    convErrorC2Bar f p γ N n =
      (Finset.range (N + 1)).fold max 0 fun k ↦
        (1 + meshNode γ N k) ^ (n - 2) * convErrorC2 f p γ N n k := by rfl

/-- `convErrorC2Bar f p γ N n` is non-negative. -/
theorem convErrorC2Bar_nonneg (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) (N n : ℕ) :
    0 ≤ convErrorC2Bar f p γ N n := by
  rw [convErrorC2Bar_def]
  exact fold_max_zero_nonneg _ _

/-- For every node index $k \le N$,
$(1 + x_k)^{n - 2} C_2(n, x_k) \le \overline{C}_2(n, \gamma)$. -/
theorem le_convErrorC2Bar (f : ℝ → ℝ) (p : ℕ) (γ : ℝ) {N n k : ℕ} (hk : k ≤ N) :
    (1 + meshNode γ N k) ^ (n - 2) * convErrorC2 f p γ N n k ≤
      convErrorC2Bar f p γ N n := by
  rw [convErrorC2Bar_def]
  exact le_fold_max_zero
    (fun j ↦ (1 + meshNode γ N j) ^ (n - 2) * convErrorC2 f p γ N n j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Maximum $\max_{x \in [0, \gamma]} |\frac{d^r}{dx^r} f^{*n}(x)|$ defined via within-interval
derivatives on $[0, \gamma]$. -/
noncomputable def maxIteratedCausalConvDeriv (f : ℝ → ℝ) (r n : ℕ) (γ : ℝ) : ℝ :=
  sSup ((fun x ↦ |iteratedDerivWithin r (iteratedCausalConv f n) (Set.Icc 0 γ) x|) ''
    Set.Icc 0 γ)

/-- Definitional expansion of `maxIteratedCausalConvDeriv`. -/
theorem maxIteratedCausalConvDeriv_def (f : ℝ → ℝ) (r n : ℕ) (γ : ℝ) :
    maxIteratedCausalConvDeriv f r n γ =
      sSup ((fun x ↦ |iteratedDerivWithin r (iteratedCausalConv f n) (Set.Icc 0 γ) x|) ''
        Set.Icc 0 γ) := by rfl

/-- Non-negativity of `maxIteratedCausalConvDeriv f r n γ` for $\gamma \ge 0$. -/
theorem maxIteratedCausalConvDeriv_nonneg {f : ℝ → ℝ} (r n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ maxIteratedCausalConvDeriv f r n γ := by
  let s := (fun x ↦ |iteratedDerivWithin r (iteratedCausalConv f n) (Set.Icc 0 γ) x|) ''
    Set.Icc 0 γ
  rw [maxIteratedCausalConvDeriv_def]
  change 0 ≤ sSup s
  by_cases hbdd : BddAbove s
  · exact (abs_nonneg _).trans
      (le_csSup hbdd (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hγ)))
  · rw [Real.sSup_def]; simp [hbdd]

/-- Pointwise upper bound on the $r$-th within-interval derivative of $f^{*n}$ on $[0, \gamma]$
when $f \in C_0^{2p}([0, \gamma])$ and $r \le 2p$. -/
private theorem abs_iteratedDerivWithin_le_maxIteratedCausalConvDeriv {p r n : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (hr : r ≤ 2 * p) {f : ℝ → ℝ} (hf : f ∈ c0Space p γ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 γ) :
    |iteratedDerivWithin r (iteratedCausalConv f n) (Set.Icc 0 γ) x| ≤
      maxIteratedCausalConvDeriv f r n γ := by
  have hf' := mem_c0Space_iff.mp hf
  obtain ⟨g, hg_cd, hg_eq, hg_0, _⟩ :=
    exists_contDiff_eqOn_Icc_of_derivWithin_zero hγ hf'.1 hf'.2
  obtain ⟨hgn_cd, _⟩ := contDiff_and_zero_iteratedCausalConv hg_cd hg_0 n
  have hgn_eq : Set.EqOn (iteratedCausalConv g n) (iteratedCausalConv f n) (Set.Icc 0 γ) :=
    iteratedCausalConv_eqOn_Icc_of_eqOn hg_eq n
  have hcont : ContinuousOn
      (fun y ↦ |iteratedDerivWithin r (iteratedCausalConv f n) (Set.Icc 0 γ) y|)
      (Set.Icc 0 γ) := by
    have hcont_g : Continuous (fun y ↦ |iteratedDeriv r (iteratedCausalConv g n) y|) :=
      (hgn_cd.continuous_iteratedDeriv r (by exact_mod_cast hr)).abs
    refine hcont_g.continuousOn.congr fun y hy ↦ ?_
    dsimp only
    rw [iteratedDeriv_eq_iteratedDerivWithin_Icc hγ hgn_cd hgn_eq hr hy]
  rw [maxIteratedCausalConvDeriv_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hcont) (Set.mem_image_of_mem _ hx)

/-- Explicit-constant convergence bound for composite closed Newton--Cotes failure-probability
estimators on $C_0^{2p}([0, \gamma])$: for non-negative $f \in C_0^{2p}([0, \gamma])$,
$p \ge 1$, $d \ge 1$ with $\mathrm{order}(d) \le 2p$ and non-negative Newton--Cotes weights,
$\gamma > 0$, $n \ge 2$, $N \ge 1$, and $d \mid N$,
$|\bar{\alpha}_N - \alpha| \le \gamma C_1(p, \gamma) \overline{C}_2(n, \gamma) N^{-2p} +
C_3(d, \gamma) \max_{x \in [0, \gamma]} |\frac{d^r}{dx^r} f^{*n}(x)| N^{-r}$. -/
theorem errorEstimate_explicit {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (hdN : d ∣ N) :
    |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
        (sampleOnMesh f γ N) n N -
      failureProb f n γ| ≤
      γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
        (N : ℝ) ^ (-(2 * p : ℤ)) +
      closedNewtonCotesErrorConst d γ *
        maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
        (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) := by
  set w := compositeClosedNewtonCotesWeight d γ N
  set h := meshStep γ N
  set fBar := sampleOnMesh f γ N
  set f_n := iteratedCausalConv f n
  have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := compositeClosedNewtonCotesWeight_nonneg hγ.le hw
  have hw_sum : ∑ j ∈ Finset.range (N + 1), w j = γ :=
    sum_compositeClosedNewtonCotesWeight hN hdN γ
  have hfn_c0 : f_n ∈ c0Space p γ := iteratedCausalConv_mem_c0Space hγ hf n
  have hfn_cr : ContDiffOn ℝ (closedNewtonCotesOrder d) f_n (Set.Icc 0 γ) :=
    (mem_c0Space_iff.mp hfn_c0).1.of_le (by exact_mod_cast hr)
  rw [approxFailureProb_apply, failureProb_apply]
  have hsplit :
      (∑ j ∈ Finset.range (N + 1), w j * iteratedDiscreteConv h fBar n j) -
        (∫ x in (0 : ℝ)..γ, f_n x) =
        (∑ j ∈ Finset.range (N + 1),
          w j * (iteratedDiscreteConv h fBar n j - f_n (meshNode γ N j))) -
        ((∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
  have htri :
      |(∑ j ∈ Finset.range (N + 1), w j * iteratedDiscreteConv h fBar n j) -
        (∫ x in (0 : ℝ)..γ, f_n x)| ≤
        |∑ j ∈ Finset.range (N + 1),
          w j * (iteratedDiscreteConv h fBar n j - f_n (meshNode γ N j))| +
        |(∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)| := by
    rw [hsplit]; exact abs_sub _ _
  have hC1_nonneg : 0 ≤ trapezoidalConvC1 p γ := (trapezoidalConvC1_pos p γ).le
  have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-(2 * p : ℤ)) := zpow_nonneg (Nat.cast_nonneg N) _
  have hconv_err :
      |∑ j ∈ Finset.range (N + 1),
        w j * (iteratedDiscreteConv h fBar n j - f_n (meshNode γ N j))| ≤
        γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
          (N : ℝ) ^ (-(2 * p : ℤ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ j ∈ Finset.range (N + 1),
        |w j * (iteratedDiscreteConv h fBar n j - f_n (meshNode γ N j))| ≤
          w j * (trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
            (N : ℝ) ^ (-(2 * p : ℤ))) := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hwj : 0 ≤ w j := hw_nonneg j
      rw [abs_mul, abs_of_nonneg hwj]
      refine mul_le_mul_of_nonneg_left ?_ hwj
      have hlem1 := fNumConvErr_explicit hp hγ hf hf_nonneg hn hN hjN
      have hbar := le_convErrorC2Bar f p γ hjN (n := n)
      calc
        |iteratedDiscreteConv h fBar n j - f_n (meshNode γ N j)|
            ≤ (1 + meshNode γ N j) ^ (n - 2) * trapezoidalConvC1 p γ *
                convErrorC2 f p γ N n j * (N : ℝ) ^ (-(2 * p : ℤ)) := hlem1
        _ = trapezoidalConvC1 p γ *
              ((1 + meshNode γ N j) ^ (n - 2) * convErrorC2 f p γ N n j) *
              (N : ℝ) ^ (-(2 * p : ℤ)) := by ring
        _ ≤ trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
              (N : ℝ) ^ (-(2 * p : ℤ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbar hC1_nonneg) hNpow_nonneg
    calc
      ∑ j ∈ Finset.range (N + 1),
          |w j * (iteratedDiscreteConv h fBar n j - f_n (meshNode γ N j))|
          ≤ ∑ j ∈ Finset.range (N + 1),
              w j * (trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
                (N : ℝ) ^ (-(2 * p : ℤ))) := Finset.sum_le_sum hterm_le
      _ = γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
            (N : ℝ) ^ (-(2 * p : ℤ)) := by rw [← Finset.sum_mul, hw_sum]; ring
  have hquad_err :
      |(∫ x in (0 : ℝ)..γ, f_n x) -
          ∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)| ≤
        closedNewtonCotesErrorConst d γ *
          maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
          (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) := by
    have heval :
        (∑ j ∈ Finset.range (N + 1), w j * f_n (meshNode γ N j)) =
          compositeClosedNewtonCotesEval d γ N (sampleOnMesh f_n γ N) := by
      simpa [w, sampleOnMesh_apply] using
        (compositeClosedNewtonCotesEval_eq_sum_weights hdN γ (sampleOnMesh f_n γ N)).symm
    rw [heval]
    have hbound := abs_integral_sub_compositeClosedNewtonCotesEval_le hd hN hdN hγ hfn_cr
      (M := maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ)
      (fun x hx ↦ abs_iteratedDerivWithin_le_maxIteratedCausalConvDeriv hγ hr hf hx)
    refine hbound.trans_eq ?_
    rw [div_eq_mul_inv, ← zpow_natCast (N : ℝ) (closedNewtonCotesOrder d), ← zpow_neg]
  exact htri.trans (add_le_add hconv_err hquad_err)

/-- Existential-constant convergence bound for composite closed Newton--Cotes failure-probability
estimators on $C_0^{2p}([0, \gamma])$: there exist constants $C_1, C_3 > 0$ such that for all
non-negative $f \in C_0^{2p}([0, \gamma])$, $n \ge 2$, $N \ge 1$, and $d \mid N$,
$|\bar{\alpha}_N - \alpha| \le \gamma C_1 \overline{C}_2(n, \gamma) N^{-2p} +
C_3 \max_{x \in [0, \gamma]} |\frac{d^r}{dx^r} f^{*n}(x)| N^{-r}$. -/
theorem errorEstimate {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) :
    ∃ C₁ > 0, ∃ C₃ > 0, ∀ {f : ℝ → ℝ}, f ∈ c0Space p γ →
      (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) → ∀ {n N : ℕ}, 2 ≤ n → 1 ≤ N → d ∣ N →
      |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
          (sampleOnMesh f γ N) n N -
        failureProb f n γ| ≤
        γ * C₁ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
        C₃ * maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
          (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) :=
  ⟨trapezoidalConvC1 p γ, trapezoidalConvC1_pos p γ,
    closedNewtonCotesErrorConst d γ, closedNewtonCotesErrorConst_pos hd hγ,
    fun hf hf_nonneg _ _ hn hN hdN ↦
      errorEstimate_explicit hp hd hr hγ hw hf hf_nonneg hn hN hdN⟩

/-- Specialization of `errorEstimate_explicit` to the composite trapezoidal rule `trapezoidWeight`
($d = 1$, convergence order $r = 2$). -/
theorem errorEstimate_trapezoidWeight {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProb (trapezoidWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh f γ N) n N -
      failureProb f n γ| ≤
      γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
        (N : ℝ) ^ (-(2 * p : ℤ)) +
      closedNewtonCotesErrorConst 1 γ * maxIteratedCausalConvDeriv f 2 n γ *
        (N : ℝ) ^ (-2 : ℤ) := by
  have hw_eq : compositeClosedNewtonCotesWeight 1 γ N = trapezoidWeight (meshStep γ N) N :=
    funext (compositeClosedNewtonCotesWeight_one_eq_trapezoidWeight hN)
  have hord : closedNewtonCotesOrder 1 = 2 := closedNewtonCotesOrder_one
  have hmain := errorEstimate_explicit (d := 1) hp le_rfl (by omega) hγ
    closedNewtonCotesRule_weights_nonneg_one hf hf_nonneg hn hN (one_dvd N)
  simpa only [hw_eq, hord, Nat.cast_ofNat] using hmain

/-- Specialization of `errorEstimate_explicit` to the composite Simpson rule `simpsonWeight`
($d = 2$, convergence order $r = 4$, $2 \mid N$). -/
theorem errorEstimate_simpsonWeight {p : ℕ} (hp : 2 ≤ p) {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (h2 : 2 ∣ N) :
    |approxFailureProb (simpsonWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh f γ N) n N -
      failureProb f n γ| ≤
      γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
        (N : ℝ) ^ (-(2 * p : ℤ)) +
      closedNewtonCotesErrorConst 2 γ * maxIteratedCausalConvDeriv f 4 n γ *
        (N : ℝ) ^ (-4 : ℤ) := by
  have hw_eq : compositeClosedNewtonCotesWeight 2 γ N = simpsonWeight (meshStep γ N) N :=
    funext (compositeClosedNewtonCotesWeight_two_eq_simpsonWeight hN h2)
  have hord : closedNewtonCotesOrder 2 = 4 := closedNewtonCotesOrder_two
  have hmain := errorEstimate_explicit (d := 2) (by omega) (by decide) (by omega) hγ
    closedNewtonCotesRule_weights_nonneg_two hf hf_nonneg hn hN h2
  simpa only [hw_eq, hord, Nat.cast_ofNat] using hmain

/-- Specialization of `errorEstimate_explicit` to the composite Boole rule `booleWeight`
($d = 4$, convergence order $r = 6$, $4 \mid N$). -/
theorem errorEstimate_booleWeight {p : ℕ} (hp : 3 ≤ p) {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : f ∈ c0Space p γ) (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (h4 : 4 ∣ N) :
    |approxFailureProb (booleWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh f γ N) n N -
      failureProb f n γ| ≤
      γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
        (N : ℝ) ^ (-(2 * p : ℤ)) +
      closedNewtonCotesErrorConst 4 γ * maxIteratedCausalConvDeriv f 6 n γ *
        (N : ℝ) ^ (-6 : ℤ) := by
  have hw_eq : compositeClosedNewtonCotesWeight 4 γ N = booleWeight (meshStep γ N) N :=
    funext (compositeClosedNewtonCotesWeight_four_eq_booleWeight hN h4)
  have hord : closedNewtonCotesOrder 4 = 6 := closedNewtonCotesOrder_four
  have hmain := errorEstimate_explicit (d := 4) (by omega) (by decide) (by omega) hγ
    closedNewtonCotesRule_weights_nonneg_four hf hf_nonneg hn hN h4
  simpa only [hw_eq, hord, Nat.cast_ofNat] using hmain

end Papers.arxiv_2405_01465
