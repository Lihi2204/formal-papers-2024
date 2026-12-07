module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Oblapenko, Manuel Torrilhon,
   "Entropy-conservative high-order methods for high-enthalpy gas flows", arXiv:2403.16882 (v2),
   https://arxiv.org/abs/2403.16882v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2403_16882.Thermodynamics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Inverse Perturbation Estimates and Asymptotic Flux Error Analysis

Quantitative inverse-function perturbation estimates and asymptotic $O((\Delta T)^n)$ convergence
of the two-point entropy-conservative numerical flux under piecewise temperature-grid interpolation
(`arXiv:2403.16882v2`), proved under standard Lean axioms.

## Main declarations

- **Inverse-function perturbation estimates**: `strictMonoOn_of_deriv_ge`,
  `mul_abs_sub_le_abs_sub_of_deriv_ge`, `abs_sub_of_deriv_ge_of_interp_le`,
  `abs_invFunOn_sub_le`, `abs_invFunOn_sub_le_of_continuousOn`, `invFunOn_sub_isBigO`.
- **Asymptotic $O((\Delta T)^n)$ flux error bounds**: `ecFluxXCons_approxSolver_error_isBigO`,
  `ecFluxYCons_approxSolver_error_isBigO`, `ecFluxXCons_approxSolver_energy_error_isBigO`,
  `ecFluxYCons_approxSolver_energy_error_isBigO`, `ecFluxXCons_interp_error_isBigO`,
  `ecFluxYCons_interp_error_isBigO`, `ecFluxXCons_energy_interp_error_isBigO`,
  `ecFluxYCons_energy_interp_error_isBigO`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2403.16882v2`):
- Section 3.3, Lemma 1 (`\label{lemma-inverse}`, lines 475–487, Eqns. `\label{eq:mvt}` and (45)):
  mean-value bound $|f^{-1}(f_0) - p^{-1}(f_0)| \le (C_1 / A) (\Delta x)^n$ for an interpolant
  $p$ of a differentiable function $f$ satisfying $f'(x) \ge A > 0$.
- Section 3.3, Theorem 3 (lines 467–471 and proof lines 490–509, Eqn.
  `\label{eq:flux_error_source}`): $O((\Delta T)^n)$ accuracy of the numerical energy flux
  (`\ref{eq:flux-E_x}`) and full conservative flux vectors in the $x$ and $y$ directions when
  $\varepsilon_{\mathrm{int}}(T)$ and $c_v(T)$ are interpolated to order $(\Delta T)^n$ and
  $\eta(T)$ is integrated exactly from the interpolated $c_v(T)$.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2403_16882

noncomputable section

/-! ### 1. Inverse-Function Perturbation Estimates -/

/-- A function differentiable on a convex real set whose derivative is bounded below by a positive
constant is strictly increasing on that set. -/
theorem strictMonoOn_of_deriv_ge {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f x) (hf_low : ∀ x ∈ I, A ≤ deriv f x) :
    StrictMonoOn f I := by
  have hcont : ContinuousOn f I := fun x hx ↦ (hf_diff x hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos hI hcont (fun x hx ↦ ?_)
  exact lt_of_lt_of_le hA (hf_low x (interior_subset hx))

/-- Lower Lipschitz bound $A |x - y| \le |f(x) - f(y)|$ on a convex real set from a uniform lower
bound $A \le f'$ on the derivative. -/
theorem mul_abs_sub_le_abs_sub_of_deriv_ge {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f x)
    (hf_low : ∀ x ∈ I, A ≤ deriv f x) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    A * |x - y| ≤ |f x - f y| := by
  have aux : ∀ {u v : ℝ}, u ∈ I → v ∈ I → u < v → A * (v - u) ≤ f v - f u := by
    intro u v hu hv huv
    have hsub : Icc u v ⊆ I := by
      rw [← segment_eq_Icc huv.le]
      exact hI.segment_subset hu hv
    have hcont : ContinuousOn f (Icc u v) :=
      fun z hz ↦ (hf_diff z (hsub hz)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Ioo u v) :=
      fun z hz ↦ (hf_diff z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f huv hcont hdiff
    have hcI : c ∈ I := hsub (Ioo_subset_Icc_self hc)
    have hpos : 0 < v - u := sub_pos.mpr huv
    have hmul : A * (v - u) ≤ deriv f c * (v - u) :=
      mul_le_mul_of_nonneg_right (hf_low c hcI) hpos.le
    rwa [hslope, div_mul_cancel₀ _ hpos.ne'] at hmul
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hle := aux hx hy hlt
    have hpos : 0 < f y - f x := lt_of_lt_of_le (mul_pos hA (sub_pos.mpr hlt)) hle
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm, abs_of_pos hpos]
    exact hle
  · simp
  · have hle := aux hy hx hgt
    have hpos : 0 < f x - f y := lt_of_lt_of_le (mul_pos hA (sub_pos.mpr hgt)) hle
    rw [abs_of_pos (sub_pos.mpr hgt), abs_of_pos hpos]
    exact hle

/-- Pointwise quantitative inverse-error estimate: if $f$ is differentiable on a convex set $I$
with $f'(x) \ge A > 0$ and $|f(x) - p(x)| \le C_1 (\Delta x)^n$ on $I$, then any point
$\tilde{x}_0 \in I$ solving $p(\tilde{x}_0) = f(x_0)$ for $x_0 \in I$ satisfies
$|x_0 - \tilde{x}_0| \le (C_1 / A) (\Delta x)^n$. -/
theorem abs_sub_of_deriv_ge_of_interp_le {I : Set ℝ} (hI : Convex ℝ I) {f p : ℝ → ℝ}
    {A C₁ Δx : ℝ} {n : ℕ} (hA : 0 < A) (hf_diff : ∀ x ∈ I, DifferentiableAt ℝ f x)
    (hf_low : ∀ x ∈ I, A ≤ deriv f x) (hp_err : ∀ x ∈ I, |f x - p x| ≤ C₁ * Δx ^ n)
    {x₀ xTilde : ℝ} (hx₀ : x₀ ∈ I) (hxTilde : xTilde ∈ I) (hp : p xTilde = f x₀) :
    |x₀ - xTilde| ≤ (C₁ / A) * Δx ^ n := by
  have hmvt := mul_abs_sub_le_abs_sub_of_deriv_ge hI hA hf_diff hf_low hx₀ hxTilde
  have herr : |f x₀ - f xTilde| ≤ C₁ * Δx ^ n := by
    rw [← hp, abs_sub_comm]
    exact hp_err xTilde hxTilde
  have hprod : A * |x₀ - xTilde| ≤ C₁ * Δx ^ n := hmvt.trans herr
  rw [div_mul_eq_mul_div, le_div_iff₀' hA]
  exact hprod

private lemma invFunOn_eq_self_of_strictMonoOn {I : Set ℝ} {f : ℝ → ℝ} (hmono : StrictMonoOn f I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) : Function.invFunOn f I (f x₀) = x₀ := by
  have hex : ∃ x ∈ I, f x = f x₀ := ⟨x₀, hx₀, rfl⟩
  exact hmono.injOn (Function.invFunOn_mem hex) hx₀ (Function.invFunOn_eq hex)

/-- Quantitative error bound $|f^{-1}(f(x_0)) - p^{-1}(f(x_0))| \le (C_1 / A) (\Delta x)^n$ for
restricted inverses on $[a, b]$ when $f(x_0)$ lies in the image $p([a, b])$. -/
theorem abs_invFunOn_sub_le {a b A C₁ Δx : ℝ} {n : ℕ} {f p : ℝ → ℝ} {x₀ : ℝ}
    (hA : 0 < A) (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf_low : ∀ x ∈ Icc a b, A ≤ deriv f x)
    (hp_err : ∀ x ∈ Icc a b, |f x - p x| ≤ C₁ * Δx ^ n)
    (hx₀ : x₀ ∈ Icc a b) (hf₀ : f x₀ ∈ p '' Icc a b) :
    |Function.invFunOn f (Icc a b) (f x₀) - Function.invFunOn p (Icc a b) (f x₀)| ≤
      (C₁ / A) * Δx ^ n := by
  have hmono : StrictMonoOn f (Icc a b) :=
    strictMonoOn_of_deriv_ge (convex_Icc a b) hA hf_diff hf_low
  rw [invFunOn_eq_self_of_strictMonoOn hmono hx₀]
  rcases hf₀ with ⟨x', hx', hpx'⟩
  have hex : ∃ x ∈ Icc a b, p x = f x₀ := ⟨x', hx', hpx'⟩
  exact abs_sub_of_deriv_ge_of_interp_le (convex_Icc a b) hA hf_diff hf_low hp_err hx₀
    (Function.invFunOn_mem hex) (Function.invFunOn_eq hex)

/-- Quantitative inverse-error bound on $[a, b]$ for a continuous interpolant $p$ bracketing the
target value $p(a) \le f(x_0) \le p(b)$. -/
theorem abs_invFunOn_sub_le_of_continuousOn {a b A C₁ Δx : ℝ} {n : ℕ} {f p : ℝ → ℝ} {x₀ : ℝ}
    (hA : 0 < A) (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf_low : ∀ x ∈ Icc a b, A ≤ deriv f x) (hp_cont : ContinuousOn p (Icc a b))
    (hp_err : ∀ x ∈ Icc a b, |f x - p x| ≤ C₁ * Δx ^ n)
    (hx₀ : x₀ ∈ Icc a b) (hpa : p a ≤ f x₀) (hpb : f x₀ ≤ p b) :
    |Function.invFunOn f (Icc a b) (f x₀) - Function.invFunOn p (Icc a b) (f x₀)| ≤
      (C₁ / A) * Δx ^ n := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  have hf₀ : f x₀ ∈ p '' Icc a b := intermediate_value_Icc hab hp_cont ⟨hpa, hpb⟩
  exact abs_invFunOn_sub_le hA hf_diff hf_low hp_err hx₀ hf₀

private lemma tendsto_const_mul_pow_nhdsGT_zero (C : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun Δx : ℝ ↦ C * Δx ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun Δx : ℝ ↦ Δx ^ n) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ n)) :=
    (continuous_pow n).continuousAt
  rw [zero_pow (Nat.ne_of_gt hn)] at hpow
  have hmul : Tendsto (fun Δx : ℝ ↦ C * Δx ^ n) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) := hpow.const_mul C
  rw [mul_zero] at hmul
  exact tendsto_nhdsWithin_of_tendsto_nhds hmul

private lemma eventually_invFunOn_mem_and_eq {a b A : ℝ} {n : ℕ} {f : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    {x₀ : ℝ} (hA : 0 < A) (hn : 1 ≤ n)
    (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf_low : ∀ x ∈ Icc a b, A ≤ deriv f x)
    (hp_cont : ∀ᶠ Δx in 𝓝[>] 0, ContinuousOn (p Δx) (Icc a b))
    (hp_err : ∃ C₁, ∀ᶠ Δx in 𝓝[>] 0, ∀ x ∈ Icc a b, |f x - p Δx x| ≤ C₁ * Δx ^ n)
    (hx₀ : x₀ ∈ Ioo a b) :
    ∀ᶠ Δx in 𝓝[>] 0,
      Function.invFunOn (p Δx) (Icc a b) (f x₀) ∈ Icc a b ∧
        p Δx (Function.invFunOn (p Δx) (Icc a b) (f x₀)) = f x₀ := by
  have hab : a < b := hx₀.1.trans hx₀.2
  have hmono : StrictMonoOn f (Icc a b) :=
    strictMonoOn_of_deriv_ge (convex_Icc a b) hA hf_diff hf_low
  have hfa : f a < f x₀ :=
    hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx₀) hx₀.1
  have hfb : f x₀ < f b :=
    hmono (Ioo_subset_Icc_self hx₀) (right_mem_Icc.mpr hab.le) hx₀.2
  obtain ⟨C₁, hC₁⟩ := hp_err
  have hδ : 0 < min (f x₀ - f a) (f b - f x₀) :=
    lt_min (sub_pos.mpr hfa) (sub_pos.mpr hfb)
  have hsmall : ∀ᶠ Δx in 𝓝[>] 0, C₁ * Δx ^ n < min (f x₀ - f a) (f b - f x₀) :=
    (tendsto_const_mul_pow_nhdsGT_zero C₁ hn).eventually (Iio_mem_nhds hδ)
  filter_upwards [hp_cont, hC₁, hsmall] with Δx hcont herr hlt
  have hpa : p Δx a ≤ f x₀ := by
    have ha_err : p Δx a - f a ≤ C₁ * Δx ^ n :=
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact herr a (left_mem_Icc.mpr hab.le))
    linarith [hlt.trans_le (min_le_left _ _)]
  have hpb : f x₀ ≤ p Δx b := by
    have hb_err : f b - p Δx b ≤ C₁ * Δx ^ n :=
      (le_abs_self _).trans (herr b (right_mem_Icc.mpr hab.le))
    linarith [hlt.trans_le (min_le_right _ _)]
  have hex : ∃ x ∈ Icc a b, p Δx x = f x₀ :=
    intermediate_value_Icc hab.le hcont ⟨hpa, hpb⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- Asymptotic $O((\Delta x)^n)$ inverse-perturbation bound on $[a, b]$ at any interior point
$x_0 \in (a, b)$ as $\Delta x \to 0^+$. -/
theorem invFunOn_sub_isBigO {a b A : ℝ} {n : ℕ} {f : ℝ → ℝ} {p : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hA : 0 < A) (hn : 1 ≤ n) (hf_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf_low : ∀ x ∈ Icc a b, A ≤ deriv f x)
    (hp_cont : ∀ᶠ Δx in 𝓝[>] 0, ContinuousOn (p Δx) (Icc a b))
    (hp_err : ∃ C₁, ∀ᶠ Δx in 𝓝[>] 0, ∀ x ∈ Icc a b, |f x - p Δx x| ≤ C₁ * Δx ^ n)
    (hx₀ : x₀ ∈ Ioo a b) :
    (fun Δx ↦ Function.invFunOn f (Icc a b) (f x₀) -
      Function.invFunOn (p Δx) (Icc a b) (f x₀)) =O[𝓝[>] 0] (fun Δx ↦ Δx ^ n) := by
  have hinv := eventually_invFunOn_mem_and_eq hA hn hf_diff hf_low hp_cont hp_err hx₀
  obtain ⟨C₁, hC₁⟩ := hp_err
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C₁ / A|, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC₁, hinv] with Δx hΔx herr ⟨hmem, heq⟩
  have hΔx_pos : 0 < Δx := mem_Ioi.mp hΔx
  have hle : |Function.invFunOn f (Icc a b) (f x₀) -
      Function.invFunOn (p Δx) (Icc a b) (f x₀)| ≤ (C₁ / A) * Δx ^ n :=
    abs_invFunOn_sub_le hA hf_diff hf_low herr (Ioo_subset_Icc_self hx₀)
      ⟨Function.invFunOn (p Δx) (Icc a b) (f x₀), hmem, heq⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hΔx_pos n)]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hΔx_pos n).le)

/-! ### 2. Asymptotic $O((\Delta T)^n)$ Convergence of the Entropy-Conservative Flux -/

private lemma abs_lt_mem_nhds_zero {r : ℝ} (hr : 0 < r) :
    {y : ℝ | |y| < r} ∈ 𝓝 (0 : ℝ) :=
  Metric.mem_nhds_iff.mpr ⟨r, hr, fun y hy ↦ by simpa [Real.dist_eq] using hy⟩

private lemma deriv_diff_and_lower_of_hasDerivAt {Tmin Tmax A : ℝ} {εInt cv : ℝ → ℝ}
    (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) :
    (∀ T ∈ Icc Tmin Tmax, DifferentiableAt ℝ εInt T) ∧
      (∀ T ∈ Icc Tmin Tmax, A ≤ deriv εInt T) := by
  refine ⟨fun T hT ↦ (hderiv T hT).differentiableAt, fun T hT ↦ ?_⟩
  rw [(hderiv T hT).deriv]
  exact hcv_low T hT

private lemma isBigO_tendsto_zero {g : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hg : g =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [Asymptotics.isBigO_iff] at hg
  obtain ⟨C, hC⟩ := hg
  refine squeeze_zero_norm' hC ?_
  have hpow := tendsto_const_mul_pow_nhdsGT_zero C hn
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ΔT hΔT
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos (mem_Ioi.mp hΔT) n)]

private lemma eventually_abs_le_of_sub_isBigO {a : ℝ → ℝ} {a₀ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : (fun ΔT ↦ a ΔT - a₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    ∀ᶠ ΔT in 𝓝[>] 0, |a ΔT| ≤ |a₀| + 1 := by
  have htend : Tendsto (fun ΔT ↦ a ΔT - a₀) (𝓝[>] 0) (𝓝 0) := isBigO_tendsto_zero hn ha
  have hlt : ∀ᶠ ΔT in 𝓝[>] 0, |a ΔT - a₀| < 1 :=
    htend.eventually (abs_lt_mem_nhds_zero one_pos)
  filter_upwards [hlt] with ΔT hΔT
  have htri : |a ΔT| ≤ |a ΔT - a₀| + |a₀| := by
    simpa [sub_add_cancel] using abs_add_le (a ΔT - a₀) a₀
  linarith

private lemma isBigO_mul_of_eventually_le {a b : ℝ → ℝ} {M : ℝ} {n : ℕ}
    (ha : ∀ᶠ ΔT in 𝓝[>] 0, |a ΔT| ≤ M)
    (hb : b =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ a ΔT * b ΔT) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  rw [Asymptotics.isBigO_iff] at hb ⊢
  obtain ⟨C, hC⟩ := hb
  refine ⟨max M 0 * max C 0, ?_⟩
  filter_upwards [ha, hC] with ΔT haΔ hbΔ
  rw [Real.norm_eq_abs] at hbΔ ⊢
  rw [abs_mul]
  have hM : |a ΔT| ≤ max M 0 := haΔ.trans (le_max_left M 0)
  have hCb : |b ΔT| ≤ max C 0 * ‖ΔT ^ n‖ :=
    hbΔ.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  calc |a ΔT| * |b ΔT|
      ≤ max M 0 * (max C 0 * ‖ΔT ^ n‖) :=
        mul_le_mul hM hCb (abs_nonneg _) (le_max_right M 0)
    _ = max M 0 * max C 0 * ‖ΔT ^ n‖ := by ring

private lemma isBigO_mul_sub_mul {a b : ℝ → ℝ} {a₀ b₀ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : (fun ΔT ↦ a ΔT - a₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hb : (fun ΔT ↦ b ΔT - b₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ a ΔT * b ΔT - a₀ * b₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  have hb_bdd : ∀ᶠ ΔT in 𝓝[>] 0, |b ΔT| ≤ |b₀| + 1 := eventually_abs_le_of_sub_isBigO hn hb
  have h1 : (fun ΔT ↦ b ΔT * (a ΔT - a₀)) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) :=
    isBigO_mul_of_eventually_le hb_bdd ha
  have h2 : (fun ΔT ↦ a₀ * (b ΔT - b₀)) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) :=
    hb.const_mul_left a₀
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with ΔT
  ring

private lemma isBigO_inv_sub_inv {b : ℝ → ℝ} {b₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hb₀ : b₀ ≠ 0)
    (hb : (fun ΔT ↦ b ΔT - b₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ (b ΔT)⁻¹ - b₀⁻¹) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  have htend : Tendsto (fun ΔT ↦ b ΔT - b₀) (𝓝[>] 0) (𝓝 0) := isBigO_tendsto_zero hn hb
  have hhalf : 0 < |b₀| / 2 := half_pos (abs_pos.mpr hb₀)
  have hclose : ∀ᶠ ΔT in 𝓝[>] 0, |b ΔT - b₀| < |b₀| / 2 :=
    htend.eventually (abs_lt_mem_nhds_zero hhalf)
  have hfac : ∀ᶠ ΔT in 𝓝[>] 0, |(-(b ΔT * b₀)⁻¹)| ≤ 2 / |b₀| ^ 2 := by
    filter_upwards [hclose] with ΔT hΔT
    have htri : |b₀| ≤ |b₀ - b ΔT| + |b ΔT| := by
      simpa [sub_add_cancel] using abs_add_le (b₀ - b ΔT) (b ΔT)
    rw [abs_sub_comm] at htri
    have hlow : |b₀| / 2 ≤ |b ΔT| := by linarith
    have hb_pos : 0 < |b ΔT| := lt_of_lt_of_le hhalf hlow
    rw [abs_neg, abs_inv, abs_mul, inv_eq_one_div]
    have hprod_le : |b₀| ^ 2 / 2 ≤ |b ΔT| * |b₀| := by
      calc |b₀| ^ 2 / 2 = (|b₀| / 2) * |b₀| := by ring
        _ ≤ |b ΔT| * |b₀| := mul_le_mul_of_nonneg_right hlow (abs_nonneg b₀)
    have hsq_pos : 0 < |b₀| ^ 2 / 2 := div_pos (sq_pos_of_pos (abs_pos.mpr hb₀)) two_pos
    calc 1 / (|b ΔT| * |b₀|)
        ≤ 1 / (|b₀| ^ 2 / 2) := one_div_le_one_div_of_le hsq_pos hprod_le
      _ = 2 / |b₀| ^ 2 := by field_simp [hb₀]
  refine (isBigO_mul_of_eventually_le hfac hb).congr' ?_ EventuallyEq.rfl
  filter_upwards [hclose] with ΔT hΔT
  have htri : |b₀| ≤ |b₀ - b ΔT| + |b ΔT| := by
    simpa [sub_add_cancel] using abs_add_le (b₀ - b ΔT) (b ΔT)
  rw [abs_sub_comm] at htri
  have hb_ne : b ΔT ≠ 0 := abs_pos.mp (lt_of_lt_of_le hhalf (by linarith))
  field_simp [hb_ne, hb₀]
  ring

private lemma isBigO_div_sub_div {a b : ℝ → ℝ} {a₀ b₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hb₀ : b₀ ≠ 0)
    (ha : (fun ΔT ↦ a ΔT - a₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hb : (fun ΔT ↦ b ΔT - b₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ a ΔT / b ΔT - a₀ / b₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  simpa only [div_eq_mul_inv] using isBigO_mul_sub_mul hn ha (isBigO_inv_sub_inv hn hb₀ hb)

private lemma continuousOn_of_eventually_interp_le {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {cv : ℝ → ℝ} {cvInterp : ℝ → ℝ → ℝ}
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc a b))
    (hcv_err : ∃ Ccv, ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc a b, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n) :
    ContinuousOn cv (Icc a b) := by
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨Ccv, hCcv⟩ := hcv_err
  have hunif : TendstoUniformlyOn cvInterp cv (𝓝[>] 0) (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hsmall : ∀ᶠ ΔT in 𝓝[>] 0, Ccv * ΔT ^ n < ε :=
      (tendsto_const_mul_pow_nhdsGT_zero Ccv hn).eventually (Iio_mem_nhds hε)
    filter_upwards [hCcv, hsmall] with ΔT herr hlt T hT
    rw [Real.dist_eq]
    exact (herr T hT).trans_lt hlt
  exact hunif.continuousOn hcv_cont.frequently

private lemma entropyIntegral_interp_sub_isBigO {Tmin Tmax : ℝ} (hTmin : 0 < Tmin)
    {n : ℕ} (hn : 1 ≤ n) {cv : ℝ → ℝ} {cvInterp : ℝ → ℝ → ℝ}
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {TΔ : ℝ → ℝ} {T₀ : ℝ} (hT₀ : T₀ ∈ Icc Tmin Tmax)
    (hTΔ_mem : ∀ᶠ ΔT in 𝓝[>] 0, TΔ ΔT ∈ Icc Tmin Tmax)
    (hTΔ_err : (fun ΔT ↦ TΔ ΔT - T₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ entropyIntegral (cvInterp ΔT) Tmin (TΔ ΔT) - entropyIntegral cv Tmin T₀)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  have hcv_exact_cont : ContinuousOn cv (Icc Tmin Tmax) :=
    continuousOn_of_eventually_interp_le hn hcv_cont hcv_err
  have hquot_exact_cont : ContinuousOn (fun τ : ℝ ↦ cv τ / τ) (Icc Tmin Tmax) :=
    hcv_exact_cont.div continuousOn_id (fun τ hτ ↦ (lt_of_lt_of_le hTmin hτ.1).ne')
  obtain ⟨Mcv, hMcv⟩ := isCompact_Icc.exists_bound_of_continuousOn hcv_exact_cont
  obtain ⟨Ccv, hCcv⟩ := hcv_err
  have hpart1 : (fun ΔT ↦ entropyIntegral (cvInterp ΔT) Tmin (TΔ ΔT) -
      entropyIntegral cv Tmin (TΔ ΔT)) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(|Ccv| * (Tmax - Tmin)) / Tmin, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hcv_cont, hCcv, hTΔ_mem] with ΔT hΔT hcont herr hmem
    have hΔT_pos : 0 < ΔT := mem_Ioi.mp hΔT
    rw [entropyIntegral_apply, entropyIntegral_apply]
    have hsub : uIcc Tmin (TΔ ΔT) ⊆ Icc Tmin Tmax := by
      rw [uIcc_of_le hmem.1]
      exact Icc_subset_Icc_right hmem.2
    have hquot_interp_cont : ContinuousOn (fun τ : ℝ ↦ cvInterp ΔT τ / τ) (Icc Tmin Tmax) :=
      hcont.div continuousOn_id (fun τ hτ ↦ (lt_of_lt_of_le hTmin hτ.1).ne')
    have hint1 : IntervalIntegrable (fun τ : ℝ ↦ cvInterp ΔT τ / τ) volume Tmin (TΔ ΔT) :=
      (hquot_interp_cont.mono hsub).intervalIntegrable
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ cv τ / τ) volume Tmin (TΔ ΔT) :=
      (hquot_exact_cont.mono hsub).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbound : ∀ τ ∈ Ι Tmin (TΔ ΔT),
        ‖cvInterp ΔT τ / τ - cv τ / τ‖ ≤ (|Ccv| * ΔT ^ n) / Tmin := by
      intro τ hτ
      have hτIcc : τ ∈ Icc Tmin Tmax := hsub (uIoc_subset_uIcc hτ)
      have hτ_pos : 0 < τ := lt_of_lt_of_le hTmin hτIcc.1
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hτ_pos, abs_sub_comm]
      have hnum : |cv τ - cvInterp ΔT τ| ≤ |Ccv| * ΔT ^ n :=
        (herr τ hτIcc).trans
          (mul_le_mul_of_nonneg_right (le_abs_self Ccv) (pow_pos hΔT_pos n).le)
      exact (div_le_div_of_nonneg_right hnum hτ_pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg Ccv) (pow_pos hΔT_pos n).le)
          hTmin hτIcc.1)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [abs_of_nonneg (sub_nonneg.mpr hmem.1)] at hint_le
    rw [Real.norm_eq_abs (ΔT ^ n), abs_of_pos (pow_pos hΔT_pos n)]
    have hlen : TΔ ΔT - Tmin ≤ Tmax - Tmin := sub_le_sub_right hmem.2 Tmin
    calc ‖∫ τ in Tmin..TΔ ΔT, cvInterp ΔT τ / τ - cv τ / τ‖
        ≤ (|Ccv| * ΔT ^ n) / Tmin * (TΔ ΔT - Tmin) := hint_le
      _ ≤ (|Ccv| * ΔT ^ n) / Tmin * (Tmax - Tmin) :=
          mul_le_mul_of_nonneg_left hlen
            (div_nonneg (mul_nonneg (abs_nonneg Ccv) (pow_pos hΔT_pos n).le) hTmin.le)
      _ = (|Ccv| * (Tmax - Tmin)) / Tmin * ΔT ^ n := by ring
  have hpart2 : (fun ΔT ↦ entropyIntegral cv Tmin (TΔ ΔT) - entropyIntegral cv Tmin T₀)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
    have hlip : ∀ᶠ ΔT in 𝓝[>] 0,
        ‖entropyIntegral cv Tmin (TΔ ΔT) - entropyIntegral cv Tmin T₀‖ ≤
          (max Mcv 0 / Tmin) * ‖TΔ ΔT - T₀‖ := by
      filter_upwards [hTΔ_mem] with ΔT hmem
      rw [entropyIntegral_apply, entropyIntegral_apply]
      have hsub0 : uIcc Tmin T₀ ⊆ Icc Tmin Tmax := by
        rw [uIcc_of_le hT₀.1]
        exact Icc_subset_Icc_right hT₀.2
      have hsub1 : uIcc T₀ (TΔ ΔT) ⊆ Icc Tmin Tmax :=
        uIcc_subset_Icc hT₀ hmem
      have hint0 : IntervalIntegrable (fun τ : ℝ ↦ cv τ / τ) volume Tmin T₀ :=
        (hquot_exact_cont.mono hsub0).intervalIntegrable
      have hint1 : IntervalIntegrable (fun τ : ℝ ↦ cv τ / τ) volume T₀ (TΔ ΔT) :=
        (hquot_exact_cont.mono hsub1).intervalIntegrable
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
      have hdiff_eq : (∫ τ in Tmin..TΔ ΔT, cv τ / τ) - (∫ τ in Tmin..T₀, cv τ / τ) =
          ∫ τ in T₀..TΔ ΔT, cv τ / τ := by linarith
      rw [hdiff_eq]
      have hbound : ∀ τ ∈ Ι T₀ (TΔ ΔT), ‖cv τ / τ‖ ≤ max Mcv 0 / Tmin := by
        intro τ hτ
        have hτIcc : τ ∈ Icc Tmin Tmax := hsub1 (uIoc_subset_uIcc hτ)
        have hτ_pos : 0 < τ := lt_of_lt_of_le hTmin hτIcc.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hτ_pos]
        have hcv_le : |cv τ| ≤ max Mcv 0 := by
          rw [← Real.norm_eq_abs]
          exact (hMcv τ hτIcc).trans (le_max_left Mcv 0)
        exact (div_le_div_of_nonneg_right hcv_le hτ_pos.le).trans
          (div_le_div_of_nonneg_left (le_max_right Mcv 0) hTmin hτIcc.1)
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
    exact (Asymptotics.isBigO_iff.mpr ⟨max Mcv 0 / Tmin, hlip⟩).trans hTΔ_err
  refine (hpart1.add hpart2).congr' ?_ EventuallyEq.rfl
  filter_upwards with ΔT
  ring

private lemma exists_exact_temp_mem_Ioo {Tmin Tmax A : ℝ} (hTmax : Tmin < Tmax) (hA : 0 < A)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {e : ℝ}
    (he_low : εInt Tmin < e) (he_high : e < εInt Tmax) :
    ∃ T₀ ∈ Ioo Tmin Tmax, εInt T₀ = e ∧ Function.invFunOn εInt (Icc Tmin Tmax) e = T₀ := by
  obtain ⟨hf_diff, hf_low⟩ := deriv_diff_and_lower_of_hasDerivAt hderiv hcv_low
  have hcont : ContinuousOn εInt (Icc Tmin Tmax) :=
    fun T hT ↦ (hf_diff T hT).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn εInt (Icc Tmin Tmax) :=
    strictMonoOn_of_deriv_ge (convex_Icc Tmin Tmax) hA hf_diff hf_low
  obtain ⟨T₀, hT₀, hEq⟩ := intermediate_value_Icc hTmax.le hcont ⟨he_low.le, he_high.le⟩
  have hne_min : Tmin ≠ T₀ := fun h ↦ by subst h; exact he_low.ne hEq
  have hne_max : T₀ ≠ Tmax := fun h ↦ by subst h; exact he_high.ne' hEq
  refine ⟨T₀, ⟨lt_of_le_of_ne hT₀.1 hne_min, lt_of_le_of_ne hT₀.2 hne_max⟩, hEq, ?_⟩
  rw [← hEq]
  exact invFunOn_eq_self_of_strictMonoOn hmono hT₀

private lemma approxSolver_temp_sub_isBigO {Tmin Tmax A : ℝ} (hA : 0 < A) {n : ℕ}
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp : ℝ → ℝ → ℝ}
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {e T₀ : ℝ} (hT₀ : T₀ ∈ Icc Tmin Tmax) (hε₀ : εInt T₀ = e)
    (hmem : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT e ∈ Icc Tmin Tmax)
    (hres : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT e) - e) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ tempSolver ΔT e - T₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  obtain ⟨hf_diff, hf_low⟩ := deriv_diff_and_lower_of_hasDerivAt hderiv hcv_low
  obtain ⟨Cε, hCε⟩ := hε_err
  have hinterp_part : (fun ΔT ↦ εInt (tempSolver ΔT e) - εInterp ΔT (tempSolver ΔT e))
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|Cε|, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hCε, hmem] with ΔT hΔT herr hTΔ
    have hΔT_pos : 0 < ΔT := mem_Ioi.mp hΔT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hΔT_pos n)]
    exact (herr (tempSolver ΔT e) hTΔ).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cε) (pow_pos hΔT_pos n).le)
  have hsum : (fun ΔT ↦ εInt (tempSolver ΔT e) - εInt T₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
    refine (hinterp_part.add hres).congr' ?_ EventuallyEq.rfl
    filter_upwards with ΔT
    rw [hε₀]
    ring
  have hlip : ∀ᶠ ΔT in 𝓝[>] 0,
      ‖tempSolver ΔT e - T₀‖ ≤ (1 / A) * ‖εInt (tempSolver ΔT e) - εInt T₀‖ := by
    filter_upwards [hmem] with ΔT hTΔ
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hmvt := mul_abs_sub_le_abs_sub_of_deriv_ge (convex_Icc Tmin Tmax) hA hf_diff hf_low
      hTΔ hT₀
    rw [one_div_mul_eq_div, le_div_iff₀' hA]
    exact hmvt
  exact (Asymptotics.isBigO_iff.mpr ⟨1 / A, hlip⟩).trans hsum

private lemma approxSolver_pair_specs {Tmin Tmax A : ℝ} (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ}
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp : ℝ → ℝ → ℝ}
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    ∃ TL₀ TR₀, TL₀ ∈ Ioo Tmin Tmax ∧ TR₀ ∈ Ioo Tmin Tmax ∧
      εInt TL₀ = consSpecificInternalEnergy uL ∧
      εInt TR₀ = consSpecificInternalEnergy uR ∧
      Function.invFunOn εInt (Icc Tmin Tmax) (consSpecificInternalEnergy uL) = TL₀ ∧
      Function.invFunOn εInt (Icc Tmin Tmax) (consSpecificInternalEnergy uR) = TR₀ ∧
      ((fun ΔT ↦ tempSolver ΔT (consSpecificInternalEnergy uL) - TL₀)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) ∧
      ((fun ΔT ↦ tempSolver ΔT (consSpecificInternalEnergy uR) - TR₀)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) := by
  rw [mem_admissibleConsSet] at huL huR
  obtain ⟨TL₀, hTL₀_Ioo, hεTL₀, hinvL⟩ :=
    exists_exact_temp_mem_Ioo hTmax hA hderiv hcv_low huL.2.1 huL.2.2
  obtain ⟨TR₀, hTR₀_Ioo, hεTR₀, hinvR⟩ :=
    exists_exact_temp_mem_Ioo hTmax hA hderiv hcv_low huR.2.1 huR.2.2
  exact ⟨TL₀, TR₀, hTL₀_Ioo, hTR₀_Ioo, hεTL₀, hεTR₀, hinvL, hinvR,
    approxSolver_temp_sub_isBigO hA hderiv hcv_low hε_err
      (Ioo_subset_Icc_self hTL₀_Ioo) hεTL₀ hmemL hresL,
    approxSolver_temp_sub_isBigO hA hderiv hcv_low hε_err
      (Ioo_subset_Icc_self hTR₀_Ioo) hεTR₀ hmemR hresR⟩

private lemma arithMean_inv_approxSolver_sub_isBigO {Tmin Tmax A : ℝ} (hTmin : 0 < Tmin)
    (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp : ℝ → ℝ → ℝ}
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    let eL := consSpecificInternalEnergy uL
    let eR := consSpecificInternalEnergy uR
    let tempExact := Function.invFunOn εInt (Icc Tmin Tmax)
    (fun ΔT ↦ arithMean (1 / tempSolver ΔT eL) (1 / tempSolver ΔT eR) -
      arithMean (1 / tempExact eL) (1 / tempExact eR)) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  dsimp only
  obtain ⟨TL₀, TR₀, hTL₀_Ioo, hTR₀_Ioo, _, _, hinvL, hinvR, hTL_err, hTR_err⟩ :=
    approxSolver_pair_specs hTmax hA hderiv hcv_low hε_err huL huR hmemL hmemR hresL hresR
  rw [hinvL, hinvR]
  have hinvTL_err : (fun ΔT ↦ 1 / tempSolver ΔT (consSpecificInternalEnergy uL) - 1 / TL₀)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
    simpa only [one_div] using isBigO_inv_sub_inv hn (lt_trans hTmin hTL₀_Ioo.1).ne' hTL_err
  have hinvTR_err : (fun ΔT ↦ 1 / tempSolver ΔT (consSpecificInternalEnergy uR) - 1 / TR₀)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
    simpa only [one_div] using isBigO_inv_sub_inv hn (lt_trans hTmin hTR₀_Ioo.1).ne' hTR_err
  refine ((hinvTL_err.add hinvTR_err).const_mul_left (1 / 2)).congr' ?_ EventuallyEq.rfl
  filter_upwards with ΔT
  simp only [arithMean_apply]
  ring

private lemma slopeDiff_interp_sub_isBigO {Tmin Tmax A : ℝ} (hTmin : 0 < Tmin)
    (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    let eL := consSpecificInternalEnergy uL
    let eR := consSpecificInternalEnergy uR
    let tempExact := Function.invFunOn εInt (Icc Tmin Tmax)
    let TL := fun ΔT ↦ tempSolver ΔT eL
    let TR := fun ΔT ↦ tempSolver ΔT eR
    let TL₀ := tempExact eL
    let TR₀ := tempExact eR
    (fun ΔT ↦
      (entropySlope (entropyIntegral (cvInterp ΔT) Tmin) (cvInterp ΔT) (TL ΔT) (TR ΔT) -
          arithMean (1 / TL ΔT) (1 / TR ΔT) *
            energySlope (εInterp ΔT) (cvInterp ΔT) (TL ΔT) (TR ΔT)) -
        (entropySlope (entropyIntegral cv Tmin) cv TL₀ TR₀ -
          arithMean (1 / TL₀) (1 / TR₀) * energySlope εInt cv TL₀ TR₀))
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  dsimp only
  set eL := consSpecificInternalEnergy uL
  set eR := consSpecificInternalEnergy uR
  set tempExact := Function.invFunOn εInt (Icc Tmin Tmax)
  obtain ⟨TL₀, TR₀, hTL₀_Ioo, hTR₀_Ioo, hεTL₀, hεTR₀, hinvL, hinvR, hTL_err, hTR_err⟩ :=
    approxSolver_pair_specs hTmax hA hderiv hcv_low hε_err huL huR hmemL hmemR hresL hresR
  have harith_err := arithMean_inv_approxSolver_sub_isBigO hTmin hTmax hA hn hderiv hcv_low
    hε_err huL huR hmemL hmemR hresL hresR
  dsimp only at harith_err
  rw [hinvL, hinvR] at harith_err
  rw [show tempExact eL = TL₀ from hinvL, show tempExact eR = TR₀ from hinvR]
  by_cases he : eL = eR
  · have hT₀_eq : TL₀ = TR₀ := by rw [← hinvL, ← hinvR]; exact congrArg tempExact he
    refine (isBigO_zero (F := ℝ) (fun ΔT : ℝ ↦ ΔT ^ n) (𝓝[>] 0)).congr' ?_ EventuallyEq.rfl
    filter_upwards with ΔT
    rw [he, hT₀_eq]
    simp only [entropySlope_apply, energySlope_apply, dividedDiff_self, arithMean_self,
      one_div_mul_eq_div, sub_self]
  · have hTRL_ne : TR₀ ≠ TL₀ := fun hEq ↦ he (by dsimp only [eL, eR]; rw [← hεTL₀, ← hεTR₀, hEq])
    have hjump_err : (fun ΔT ↦ (tempSolver ΔT eR - tempSolver ΔT eL) - (TR₀ - TL₀))
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
      refine (hTR_err.sub hTL_err).congr' ?_ EventuallyEq.rfl
      filter_upwards with ΔT
      ring
    have hjump_ne : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT eR ≠ tempSolver ΔT eL := by
      have htend := isBigO_tendsto_zero hn hjump_err
      have hpos : 0 < |TR₀ - TL₀| := abs_pos.mpr (sub_ne_zero.mpr hTRL_ne)
      filter_upwards [htend.eventually (abs_lt_mem_nhds_zero hpos)] with ΔT hlt hEq
      rw [hEq, sub_self, zero_sub, abs_neg] at hlt
      exact lt_irrefl _ hlt
    have hηL_err := entropyIntegral_interp_sub_isBigO hTmin hn hcv_cont hcv_err
      (Ioo_subset_Icc_self hTL₀_Ioo) hmemL hTL_err
    have hηR_err := entropyIntegral_interp_sub_isBigO hTmin hn hcv_cont hcv_err
      (Ioo_subset_Icc_self hTR₀_Ioo) hmemR hTR_err
    have hη_num_err : (fun ΔT ↦
        (entropyIntegral (cvInterp ΔT) Tmin (tempSolver ΔT eR) -
          entropyIntegral (cvInterp ΔT) Tmin (tempSolver ΔT eL)) -
        (entropyIntegral cv Tmin TR₀ - entropyIntegral cv Tmin TL₀))
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
      refine (hηR_err.sub hηL_err).congr' ?_ EventuallyEq.rfl
      filter_upwards with ΔT
      ring
    have hs1_err : (fun ΔT ↦
        entropySlope (entropyIntegral (cvInterp ΔT) Tmin) (cvInterp ΔT)
          (tempSolver ΔT eL) (tempSolver ΔT eR) -
        entropySlope (entropyIntegral cv Tmin) cv TL₀ TR₀)
        =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
      have hquot := isBigO_div_sub_div hn (sub_ne_zero.mpr hTRL_ne) hη_num_err hjump_err
      refine hquot.congr' ?_ EventuallyEq.rfl
      filter_upwards [hjump_ne] with ΔT hne
      rw [entropySlope_apply, entropySlope_apply, dividedDiff_of_ne _ _ hne,
        dividedDiff_of_ne _ _ hTRL_ne]
    have hε_num_err : (fun ΔT ↦
        (εInterp ΔT (tempSolver ΔT eR) - εInterp ΔT (tempSolver ΔT eL)) -
        (εInt TR₀ - εInt TL₀)) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
      refine (hresR.sub hresL).congr' ?_ EventuallyEq.rfl
      filter_upwards with ΔT
      rw [hεTL₀, hεTR₀]
      ring
    have hs2_err : (fun ΔT ↦
        energySlope (εInterp ΔT) (cvInterp ΔT) (tempSolver ΔT eL) (tempSolver ΔT eR) -
        energySlope εInt cv TL₀ TR₀) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
      have hquot := isBigO_div_sub_div hn (sub_ne_zero.mpr hTRL_ne) hε_num_err hjump_err
      refine hquot.congr' ?_ EventuallyEq.rfl
      filter_upwards [hjump_ne] with ΔT hne
      rw [energySlope_apply, energySlope_apply, dividedDiff_of_ne _ _ hne,
        dividedDiff_of_ne _ _ hTRL_ne]
    have hprod_err := isBigO_mul_sub_mul hn harith_err hs2_err
    refine (hs1_err.sub hprod_err).congr' ?_ EventuallyEq.rfl
    filter_upwards with ΔT
    ring

private lemma pressureAvg_approxSolver_sub_isBigO (k m ρL ρR : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp : ℝ → ℝ → ℝ}
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    let eL := consSpecificInternalEnergy uL
    let eR := consSpecificInternalEnergy uR
    let tempExact := Function.invFunOn εInt (Icc Tmin Tmax)
    (fun ΔT ↦ pressureAvg k m ρL ρR (tempSolver ΔT eL) (tempSolver ΔT eR) -
      pressureAvg k m ρL ρR (tempExact eL) (tempExact eR))
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  dsimp only
  obtain ⟨TL₀, TR₀, hTL₀_Ioo, hTR₀_Ioo, _, _, hinvL, hinvR, _, _⟩ :=
    approxSolver_pair_specs hTmax hA hderiv hcv_low hε_err huL huR hmemL hmemR hresL hresR
  have harith_err := arithMean_inv_approxSolver_sub_isBigO hTmin hTmax hA hn hderiv hcv_low
    hε_err huL huR hmemL hmemR hresL hresR
  dsimp only at harith_err
  rw [hinvL, hinvR] at harith_err ⊢
  have harith_pos : 0 < arithMean (1 / TL₀) (1 / TR₀) := by
    rw [arithMean_apply]
    linarith [one_div_pos.mpr (lt_trans hTmin hTL₀_Ioo.1),
      one_div_pos.mpr (lt_trans hTmin hTR₀_Ioo.1)]
  have hconst_err : (fun _ : ℝ ↦ arithMean ρL ρR - arithMean ρL ρR)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
    simpa only [sub_self] using isBigO_zero (F := ℝ) (fun ΔT : ℝ ↦ ΔT ^ n) (𝓝[>] 0)
  have hdiv_err := isBigO_div_sub_div hn harith_pos.ne' hconst_err harith_err
  refine (hdiv_err.const_mul_left (k / m)).congr' ?_ EventuallyEq.rfl
  filter_upwards with ΔT
  simp only [pressureAvg_apply]
  ring

private lemma geomMeanSq_approxSolver_sub_isBigO {Tmin Tmax A : ℝ} (hTmin : 0 < Tmin)
    (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp : ℝ → ℝ → ℝ}
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    let eL := consSpecificInternalEnergy uL
    let eR := consSpecificInternalEnergy uR
    let tempExact := Function.invFunOn εInt (Icc Tmin Tmax)
    (fun ΔT ↦ geomMean (tempSolver ΔT eL) (tempSolver ΔT eR) ^ 2 -
      geomMean (tempExact eL) (tempExact eR) ^ 2)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  dsimp only
  obtain ⟨TL₀, TR₀, hTL₀_Ioo, hTR₀_Ioo, _, _, hinvL, hinvR, hTL_err, hTR_err⟩ :=
    approxSolver_pair_specs hTmax hA hderiv hcv_low hε_err huL huR hmemL hmemR hresL hresR
  rw [hinvL, hinvR]
  refine (isBigO_mul_sub_mul hn hTL_err hTR_err).congr' ?_ EventuallyEq.rfl
  filter_upwards [hmemL, hmemR] with ΔT hTL hTR
  rw [geomMean_sq (lt_of_lt_of_le hTmin hTL.1).le (lt_of_lt_of_le hTmin hTR.1).le,
    geomMean_sq (lt_trans hTmin hTL₀_Ioo.1).le (lt_trans hTmin hTR₀_Ioo.1).le]

/-- Full-vector $O((\Delta T)^n)$ convergence of the $x$-direction conservative numerical flux when
temperatures are recovered by an approximate nonlinear solver with $O((\Delta T)^n)$ energy
residual. -/
theorem ecFluxXCons_approxSolver_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  rw [Asymptotics.isBigO_pi]
  have hp_err := pressureAvg_approxSolver_sub_isBigO k m (uL 0) (uR 0) hTmin hTmax hA hn
    hderiv hcv_low hε_err huL huR hmemL hmemR hresL hresR
  have hgeo_err := geomMeanSq_approxSolver_sub_isBigO hTmin hTmax hA hn hderiv hcv_low hε_err
    huL huR hmemL hmemR hresL hresR
  have hslope_err := slopeDiff_interp_sub_isBigO hTmin hTmax hA hn hderiv hcv_low hcv_cont
    hε_err hcv_err huL huR hmemL hmemR hresL hresR
  intro i
  fin_cases i
  · change (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 0 -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 0) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    simpa only [exactECFluxXCons_apply, ecFluxXCons_zero, sub_self] using
      isBigO_zero (F := ℝ) (fun ΔT : ℝ ↦ ΔT ^ n) (𝓝[>] 0)
  · change (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 1 -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 1) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    refine hp_err.congr' ?_ EventuallyEq.rfl
    filter_upwards with ΔT
    simp only [exactECFluxXCons_apply, ecFluxXCons_one]
    ring
  · change (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 2 -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 2) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    simpa only [exactECFluxXCons_apply, ecFluxXCons_two, sub_self] using
      isBigO_zero (F := ℝ) (fun ΔT : ℝ ↦ ΔT ^ n) (𝓝[>] 0)
  · change (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 3 -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    set fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelX uL) (consVelX uR)
    have hcore := (isBigO_mul_sub_mul hn hgeo_err hslope_err).const_mul_left fRho
    have hmom := hp_err.const_mul_left (arithMean (consVelX uL) (consVelX uR))
    refine (hcore.add hmom).congr' ?_ EventuallyEq.rfl
    filter_upwards with ΔT
    simp only [exactECFluxXCons_apply, ecFluxXCons_three, ecEnergyFlux_apply]
    ring

/-- Full-vector $O((\Delta T)^n)$ convergence of the $y$-direction conservative numerical flux when
temperatures are recovered by an approximate nonlinear solver with $O((\Delta T)^n)$ energy
residual. -/
theorem ecFluxYCons_approxSolver_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  rw [Asymptotics.isBigO_pi]
  have hp_err := pressureAvg_approxSolver_sub_isBigO k m (uL 0) (uR 0) hTmin hTmax hA hn
    hderiv hcv_low hε_err huL huR hmemL hmemR hresL hresR
  have hgeo_err := geomMeanSq_approxSolver_sub_isBigO hTmin hTmax hA hn hderiv hcv_low hε_err
    huL huR hmemL hmemR hresL hresR
  have hslope_err := slopeDiff_interp_sub_isBigO hTmin hTmax hA hn hderiv hcv_low hcv_cont
    hε_err hcv_err huL huR hmemL hmemR hresL hresR
  intro i
  fin_cases i
  · change (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 0 -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 0) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    simpa only [exactECFluxYCons_apply, ecFluxYCons_zero, sub_self] using
      isBigO_zero (F := ℝ) (fun ΔT : ℝ ↦ ΔT ^ n) (𝓝[>] 0)
  · change (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 1 -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 1) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    simpa only [exactECFluxYCons_apply, ecFluxYCons_one, sub_self] using
      isBigO_zero (F := ℝ) (fun ΔT : ℝ ↦ ΔT ^ n) (𝓝[>] 0)
  · change (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 2 -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 2) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    refine hp_err.congr' ?_ EventuallyEq.rfl
    filter_upwards with ΔT
    simp only [exactECFluxYCons_apply, ecFluxYCons_two]
    ring
  · change (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 3 -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)
    set fRho := Real.logarithmicMean (uL 0) (uR 0) * arithMean (consVelY uL) (consVelY uR)
    have hcore := (isBigO_mul_sub_mul hn hgeo_err hslope_err).const_mul_left fRho
    have hmom := hp_err.const_mul_left (arithMean (consVelY uL) (consVelY uR))
    refine (hcore.add hmom).congr' ?_ EventuallyEq.rfl
    filter_upwards with ΔT
    simp only [exactECFluxYCons_apply, ecFluxYCons_three, ecEnergyFlux_apply]
    ring

/-- Energy-component $O((\Delta T)^n)$ convergence of the $x$-direction conservative numerical flux
under an approximate temperature solver with $O((\Delta T)^n)$ energy residual. -/
theorem ecFluxXCons_approxSolver_energy_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 3 -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) :=
  (Asymptotics.isBigO_pi.mp (ecFluxXCons_approxSolver_error_isBigO k m hTmin hTmax hA hn hderiv
    hcv_low hcv_cont hε_err hcv_err huL huR hmemL hmemR hresL hresR)) 3

/-- Energy-component $O((\Delta T)^n)$ convergence of the $y$-direction conservative numerical flux
under an approximate temperature solver with $O((\Delta T)^n)$ energy residual. -/
theorem ecFluxYCons_approxSolver_energy_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {tempSolver : ℝ → ℝ → ℝ} {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (hmemL : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uL) ∈ Icc Tmin Tmax)
    (hmemR : ∀ᶠ ΔT in 𝓝[>] 0, tempSolver ΔT (consSpecificInternalEnergy uR) ∈ Icc Tmin Tmax)
    (hresL : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uL)) -
      consSpecificInternalEnergy uL) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n))
    (hresR : (fun ΔT ↦ εInterp ΔT (tempSolver ΔT (consSpecificInternalEnergy uR)) -
      consSpecificInternalEnergy uR) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) :
    (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (tempSolver ΔT) uL uR 3 -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) :=
  (Asymptotics.isBigO_pi.mp (ecFluxYCons_approxSolver_error_isBigO k m hTmin hTmax hA hn hderiv
    hcv_low hcv_cont hε_err hcv_err huL huR hmemL hmemR hresL hresR)) 3

/-- Temperature inversion of a continuous $O((\Delta T)^n)$ energy interpolant via
`Function.invFunOn` stays inside $[T_{\min}, T_{\max}]$ and attains zero energy residual for
sufficiently small $\Delta T > 0$. -/
theorem invFunOn_interp_solver_props {Tmin Tmax A : ℝ} (hTmax : Tmin < Tmax) (hA : 0 < A)
    {n : ℕ} (hn : 1 ≤ n) {εInt cv : ℝ → ℝ}
    (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp : ℝ → ℝ → ℝ}
    (hε_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (εInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    {u : Fin 4 → ℝ} (hu : u ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (∀ᶠ ΔT in 𝓝[>] 0,
      Function.invFunOn (εInterp ΔT) (Icc Tmin Tmax) (consSpecificInternalEnergy u) ∈
        Icc Tmin Tmax) ∧
    ((fun ΔT ↦
      εInterp ΔT (Function.invFunOn (εInterp ΔT) (Icc Tmin Tmax) (consSpecificInternalEnergy u)) -
        consSpecificInternalEnergy u) =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n)) := by
  obtain ⟨hf_diff, hf_low⟩ := deriv_diff_and_lower_of_hasDerivAt hderiv hcv_low
  have hu' := (mem_admissibleConsSet _ _ _).mp hu
  obtain ⟨T₀, hT₀, hε₀, _⟩ := exists_exact_temp_mem_Ioo hTmax hA hderiv hcv_low hu'.2.1 hu'.2.2
  have hinv := eventually_invFunOn_mem_and_eq hA hn hf_diff hf_low hε_cont hε_err hT₀
  rw [hε₀] at hinv
  refine ⟨hinv.mono fun ΔT h ↦ h.1, ?_⟩
  refine (isBigO_zero (F := ℝ) (fun ΔT : ℝ ↦ ΔT ^ n) (𝓝[>] 0)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hinv] with ΔT h
  rw [h.2, sub_self]

/-- Full-vector $O((\Delta T)^n)$ convergence of the $x$-direction conservative numerical flux when
$\varepsilon_{\mathrm{int}}$ and $c_v$ are interpolated to order $(\Delta T)^n$, $\eta(T)$ is
integrated exactly from the interpolated $c_v$, and temperatures are inverted from the interpolated
energy. -/
theorem ecFluxXCons_interp_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hε_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (εInterp ΔT) (Icc Tmin Tmax))
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (Function.invFunOn (εInterp ΔT) (Icc Tmin Tmax)) uL uR -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  obtain ⟨hmemL, hresL⟩ := invFunOn_interp_solver_props hTmax hA hn hderiv hcv_low hε_cont
    hε_err huL
  obtain ⟨hmemR, hresR⟩ := invFunOn_interp_solver_props hTmax hA hn hderiv hcv_low hε_cont
    hε_err huR
  exact ecFluxXCons_approxSolver_error_isBigO k m hTmin hTmax hA hn hderiv hcv_low hcv_cont
    hε_err hcv_err huL huR hmemL hmemR hresL hresR

/-- Full-vector $O((\Delta T)^n)$ convergence of the $y$-direction conservative numerical flux when
$\varepsilon_{\mathrm{int}}$ and $c_v$ are interpolated to order $(\Delta T)^n$, $\eta(T)$ is
integrated exactly from the interpolated $c_v$, and temperatures are inverted from the interpolated
energy. -/
theorem ecFluxYCons_interp_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hε_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (εInterp ΔT) (Icc Tmin Tmax))
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (Function.invFunOn (εInterp ΔT) (Icc Tmin Tmax)) uL uR -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) := by
  obtain ⟨hmemL, hresL⟩ := invFunOn_interp_solver_props hTmax hA hn hderiv hcv_low hε_cont
    hε_err huL
  obtain ⟨hmemR, hresR⟩ := invFunOn_interp_solver_props hTmax hA hn hderiv hcv_low hε_cont
    hε_err huR
  exact ecFluxYCons_approxSolver_error_isBigO k m hTmin hTmax hA hn hderiv hcv_low hcv_cont
    hε_err hcv_err huL huR hmemL hmemR hresL hresR

/-- Energy-component $O((\Delta T)^n)$ convergence of the $x$-direction conservative numerical flux
under order-$(\Delta T)^n$ piecewise interpolation of $\varepsilon_{\mathrm{int}}(T)$ and $c_v(T)$
with exact entropy integration from the interpolated $c_v(T)$. -/
theorem ecFluxXCons_energy_interp_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hε_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (εInterp ΔT) (Icc Tmin Tmax))
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ exactECFluxXCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (Function.invFunOn (εInterp ΔT) (Icc Tmin Tmax)) uL uR 3 -
      exactECFluxXCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) :=
  (Asymptotics.isBigO_pi.mp (ecFluxXCons_interp_error_isBigO k m hTmin hTmax hA hn hderiv hcv_low
    hε_cont hcv_cont hε_err hcv_err huL huR)) 3

/-- Energy-component $O((\Delta T)^n)$ convergence of the $y$-direction conservative numerical flux
under order-$(\Delta T)^n$ piecewise interpolation of $\varepsilon_{\mathrm{int}}(T)$ and $c_v(T)$
with exact entropy integration from the interpolated $c_v(T)$. -/
theorem ecFluxYCons_energy_interp_error_isBigO (k m : ℝ) {Tmin Tmax A : ℝ}
    (hTmin : 0 < Tmin) (hTmax : Tmin < Tmax) (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n)
    {εInt cv : ℝ → ℝ} (hderiv : ∀ T ∈ Icc Tmin Tmax, HasDerivAt εInt (cv T) T)
    (hcv_low : ∀ T ∈ Icc Tmin Tmax, A ≤ cv T) {εInterp cvInterp : ℝ → ℝ → ℝ}
    (hε_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (εInterp ΔT) (Icc Tmin Tmax))
    (hcv_cont : ∀ᶠ ΔT in 𝓝[>] 0, ContinuousOn (cvInterp ΔT) (Icc Tmin Tmax))
    (hε_err : ∃ Cε,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |εInt T - εInterp ΔT T| ≤ Cε * ΔT ^ n)
    (hcv_err : ∃ Ccv,
      ∀ᶠ ΔT in 𝓝[>] 0, ∀ T ∈ Icc Tmin Tmax, |cv T - cvInterp ΔT T| ≤ Ccv * ΔT ^ n)
    {uL uR : Fin 4 → ℝ}
    (huL : uL ∈ admissibleConsSet (εInt Tmin) (εInt Tmax))
    (huR : uR ∈ admissibleConsSet (εInt Tmin) (εInt Tmax)) :
    (fun ΔT ↦ exactECFluxYCons k m (εInterp ΔT) (entropyIntegral (cvInterp ΔT) Tmin)
        (cvInterp ΔT) (Function.invFunOn (εInterp ΔT) (Icc Tmin Tmax)) uL uR 3 -
      exactECFluxYCons k m εInt (entropyIntegral cv Tmin) cv
        (Function.invFunOn εInt (Icc Tmin Tmax)) uL uR 3)
      =O[𝓝[>] 0] (fun ΔT : ℝ ↦ ΔT ^ n) :=
  (Asymptotics.isBigO_pi.mp (ecFluxYCons_interp_error_isBigO k m hTmin hTmax hA hn hderiv hcv_low
    hε_cont hcv_cont hε_err hcv_err huL huR)) 3

end

end Papers.arxiv_2403_16882

end
