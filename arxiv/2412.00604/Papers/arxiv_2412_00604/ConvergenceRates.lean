module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Beckett Y. Zhou, Tim
   Albring, Nicolas R. Gauger, "Windowing Regularization Techniques for Unsteady Aerodynamic
   Shape Optimization", arXiv:2412.00604, https://arxiv.org/abs/2412.00604, DOI:
   https://doi.org/10.2514/1.J059983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2412_00604.WindowingDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Convergence Rates of Windowed Time Averages (`arXiv:2412.00604`, Theorem 1)

This module proves Theorem 1 (Eq. (11)) and the concrete window convergence rate estimates
(`arXiv:2412.00604`, Sections 2 and 4.1) in Lean under standard Lean axioms:

1. **Zero-mean decomposition and iterated periodic antiderivatives**:
   - `periodicZeroMean h`: subtracts the unit-period average $\int_0^1 h(s)\,\mathrm{d}s$ from a
     $1$-periodic function $h$.
   - `periodicAntideriv φ` and `iteratedPeriodicAntideriv φ m`: constructs the unique $1$-periodic
     zero-mean $m$-fold antiderivative $\Phi_m$ of any continuous zero-mean $1$-periodic function
     $\varphi$, establishing `HasDerivAt (Φ_{m+1}) (Φ_m s) s`, $1$-periodicity, zero unit integral,
     and the uniform sup-norm bound $\|\Phi_m\|_\infty \le 2^m \|\varphi\|_\infty$.
2. **Rescaled integration-by-parts estimates**:
   - `abs_integral_mul_rescaled_le`: for any $C^l(\mathbb{R}, \mathbb{R})$ windowing function
     $w$ vanishing outside $(0, 1)$ with $C^{l+2}([0, 1])$ interior regularity, $l + 2$
     integrations by parts yield
     $\left|\int_0^1 w(x)\varphi(rx)\,\mathrm{d}x\right| \le C_w \|\varphi\|_\infty r^{-(l+2)}$
     for all $r > 0$.
3. **Theorem 1 (Eq. (11)) and concrete windows**:
   - `windowConvergenceOrder`: exact piecewise exponent $p(l)$ from Theorem 1 ($p = l + 1$ for
     even $l \ge 0$, $p = l + 2$ for odd $l$).
   - `windowedAverage_sub_periodAverage_le` and `windowedAverage_sub_periodAverage_isBigO`
     (Eq. (11)): proves $|J_w(\sigma, M) - J(\sigma)| \le C_w \|h\|_\infty k^{-p}$
     for $k = \lceil M / T \rceil$ periods and $M \ge T$.
   - `windowedAverage_sub_periodAverage_superpolynomial`: super-polynomial $\mathcal{O}(k^{-m})$
     convergence for every order $m \in \mathbb{N}$ when $w \in C^\infty(\mathbb{R}, \mathbb{R})$
     vanishes outside $(0, 1)$.
   - Concrete convergence rates for `squareWindow` ($p = 1$, explicit constant $4 \|h\|_\infty$),
     `hannWindow` ($p = 3$), `hannSquareWindow` ($p = 5$), and `bumpWindow` ($p = \infty$,
     super-polynomial of all orders).

## Main declarations

- `Papers.arxiv_2412_00604.periodicZeroMean`, `Papers.arxiv_2412_00604.periodicAntideriv`,
  `Papers.arxiv_2412_00604.iteratedPeriodicAntideriv`
- `Papers.arxiv_2412_00604.smoothWindowErrorConst`,
  `Papers.arxiv_2412_00604.abs_integral_mul_rescaled_le`
- `Papers.arxiv_2412_00604.windowConvergenceOrder`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_le`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_isBigO`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_superpolynomial`
- `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_squareWindow_le`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_hannWindow_isBigO`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_hannSquareWindow_isBigO`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_bumpWindow_isBigO`

## Source correspondence

- `arXiv:2412.00604v1` (Section 2 and Section 4.1):
  - Theorem 1, Eqs. (11), (13): `windowConvergenceOrder`,
    `windowedAverage_sub_periodAverage_le`, `windowedAverage_sub_periodAverage_isBigO`,
    `windowedAverage_sub_periodAverage_superpolynomial`.
  - Section 4.1 concrete window convergence rates:
    `windowedAverage_sub_periodAverage_squareWindow_le` ($w_{\mathrm{sq}}, p = 1$),
    `windowedAverage_sub_periodAverage_hannWindow_isBigO` ($w_h, p = 3$),
    `windowedAverage_sub_periodAverage_hannSquareWindow_isBigO` ($w_{\mathrm{hsq}}, p = 5$),
    `windowedAverage_sub_periodAverage_bumpWindow_isBigO` ($w_{\mathrm{bmp}}, p = \infty$).

See `README.md#formalization-notes` and `Papers/arxiv_2412_00604/ErrataCounterexamples.lean` for
notes on the piecewise interior smoothness hypothesis and super-polynomial $C^\infty$ rate in
Theorem 1.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2412_00604

/-! ### 1. Zero-Mean Periodic Functions and Iterated Periodic Antiderivatives -/

section PeriodicAntideriv

/-- Subtract the unit-period integral $\int_0^1 h(s)\,\mathrm{d}s$ from $h : \mathbb{R} \to
\mathbb{R}$ to form its zero-mean periodic fluctuation. -/
noncomputable def periodicZeroMean (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  h s - ∫ u in (0 : ℝ)..1, h u

/-- Definitional expansion of `periodicZeroMean`. -/
theorem periodicZeroMean_def (h : ℝ → ℝ) (s : ℝ) :
    periodicZeroMean h s = h s - ∫ u in (0 : ℝ)..1, h u :=
  rfl

/-- If $h$ is $1$-periodic, then `periodicZeroMean h` is also $1$-periodic. -/
theorem periodic_one_periodicZeroMean {h : ℝ → ℝ} (hh : Function.Periodic h 1) :
    Function.Periodic (periodicZeroMean h) 1 := fun s ↦ by
  simp only [periodicZeroMean, hh s]

/-- Continuity of `periodicZeroMean h` for continuous $h$. -/
theorem continuous_periodicZeroMean {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (periodicZeroMean h) :=
  hh.sub continuous_const

/-- The unit-period integral of `periodicZeroMean h` vanishes whenever $h$ is integrable on
$[0, 1]$. -/
theorem integral_periodicZeroMean {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) :
    (∫ s in (0 : ℝ)..1, periodicZeroMean h s) = 0 := by
  simp only [periodicZeroMean_def]
  rw [intervalIntegral.integral_sub hh intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, one_smul, sub_self]

/-- Sup-norm bound on `periodicZeroMean h`: if $|h(s)| \le B$ everywhere, then
$|\mathrm{periodicZeroMean}\,h\,(s)| \le 2 B$. -/
theorem abs_periodicZeroMean_le {h : ℝ → ℝ} {B : ℝ} (hB : ∀ s : ℝ, |h s| ≤ B) (s : ℝ) :
    |periodicZeroMean h s| ≤ 2 * B := by
  have hint_le : |∫ u in (0 : ℝ)..1, h u| ≤ B := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B) (f := h) (fun x _ ↦ hB x)
    simpa [Real.norm_eq_abs, abs_one] using h1
  calc |h s - ∫ u in (0 : ℝ)..1, h u|
      ≤ |h s| + |∫ u in (0 : ℝ)..1, h u| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB s) hint_le
    _ = 2 * B := by ring

/-- Unique zero-mean $1$-periodic antiderivative of a continuous $1$-periodic function $\varphi$:
$\Phi(\varphi)(s) = \int_0^s \varphi(t)\,\mathrm{d}t -
\int_0^1 \left(\int_0^u \varphi(t)\,\mathrm{d}t\right)\mathrm{d}u$. -/
noncomputable def periodicAntideriv (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, φ t) - ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..u, φ t

/-- Definitional expansion of `periodicAntideriv`. -/
theorem periodicAntideriv_def (φ : ℝ → ℝ) (s : ℝ) :
    periodicAntideriv φ s =
      (∫ t in (0 : ℝ)..s, φ t) - ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..u, φ t :=
  rfl

/-- Helper: primitive $F(s) = \int_0^s \varphi(t)\,\mathrm{d}t$ of a continuous function has
derivative $\varphi(s)$ everywhere. -/
private lemma hasDerivAt_integral_zero {φ : ℝ → ℝ} (hφ : Continuous φ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, φ t) (φ s) s :=
  intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 s)
    (hφ.stronglyMeasurableAtFilter (μ := volume) (l := 𝓝 s)) hφ.continuousAt

/-- For any continuous $\varphi : \mathbb{R} \to \mathbb{R}$, the derivative of
`periodicAntideriv φ` at every $s \in \mathbb{R}$ is $\varphi(s)$. -/
theorem hasDerivAt_periodicAntideriv {φ : ℝ → ℝ} (hφ : Continuous φ) (s : ℝ) :
    HasDerivAt (periodicAntideriv φ) (φ s) s := by
  let c : ℝ := ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..u, φ t
  have h1 := hasDerivAt_integral_zero hφ s
  have h2 := h1.sub_const c
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- If $\varphi$ is continuous, $1$-periodic, and has zero unit-period integral, then
`periodicAntideriv φ` is $1$-periodic. -/
theorem periodic_one_periodicAntideriv {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hper : Function.Periodic φ 1) (hint : (∫ s in (0 : ℝ)..1, φ s) = 0) :
    Function.Periodic (periodicAntideriv φ) 1 := by
  intro s
  simp only [periodicAntideriv_def, sub_left_inj]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hφ.intervalIntegrable (μ := volume) 0 s) (hφ.intervalIntegrable (μ := volume) s (s + 1))
  have hshift : (∫ t in s..(s + 1), φ t) = 0 := by
    rw [hper.intervalIntegral_add_eq s 0, zero_add, hint]
  rw [← hadj, hshift, add_zero]

/-- The unit-period integral of `periodicAntideriv φ` vanishes for any continuous $\varphi$. -/
theorem integral_periodicAntideriv {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ s in (0 : ℝ)..1, periodicAntideriv φ s) = 0 := by
  let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, φ t
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_integral_zero hφ s).continuousAt
  have hF_int : IntervalIntegrable F volume 0 1 := hF_cont.intervalIntegrable 0 1
  simp only [periodicAntideriv_def]
  rw [intervalIntegral.integral_sub hF_int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul]
  exact sub_self (∫ u in (0 : ℝ)..1, F u)

/-- Uniform sup-norm bound on `periodicAntideriv φ`: if $\varphi$ is continuous, $1$-periodic,
has zero integral on $[0, 1]$, and satisfies $|\varphi(s)| \le B$ everywhere, then
$|\mathrm{periodicAntideriv}\,\varphi\,(s)| \le 2 B$ for all $s \in \mathbb{R}$. -/
theorem abs_periodicAntideriv_le {φ : ℝ → ℝ} {B : ℝ} (hφ : Continuous φ)
    (hper : Function.Periodic φ 1) (hint : (∫ s in (0 : ℝ)..1, φ s) = 0)
    (hB : ∀ s : ℝ, |φ s| ≤ B) (s : ℝ) :
    |periodicAntideriv φ s| ≤ 2 * B := by
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (φ 0)) (hB 0)
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, φ t
  have hF_unit : ∀ x ∈ Icc (0 : ℝ) 1, |F x| ≤ B := by
    intro x hx
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := B) (f := φ) (fun t _ ↦ hB t)
    simp only [Real.norm_eq_abs, sub_zero] at hnorm
    have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    exact hnorm.trans (mul_le_of_le_one_right hB_nonneg habs)
  have hint_le : |∫ u in (0 : ℝ)..1, F u| ≤ B := by
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_zero hφ x).continuousAt
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hF_cont.abs.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const
      fun u hu ↦ hF_unit u hu
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs (f := F) zero_le_one).trans hmono
  have h_Icc : ∀ r ∈ Icc (0 : ℝ) 1, |periodicAntideriv φ r| ≤ 2 * B := by
    intro r hr
    calc |F r - ∫ u in (0 : ℝ)..1, F u|
        ≤ |F r| + |∫ u in (0 : ℝ)..1, F u| := abs_sub _ _
      _ ≤ B + B := add_le_add (hF_unit r hr) hint_le
      _ = 2 * B := by ring
  let n : ℤ := ⌊s⌋
  let r : ℝ := Int.fract s
  have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hper_Φ := periodic_one_periodicAntideriv hφ hper hint
  have hsub_eq : periodicAntideriv φ r = periodicAntideriv φ s := by
    have hsmul := hper_Φ.sub_zsmul_eq (x := s) (n := n)
    simpa [r, n, zsmul_eq_mul, mul_one] using hsmul
  rw [← hsub_eq]
  exact h_Icc r hr_mem

/-- $m$-fold iterated zero-mean $1$-periodic antiderivative of $\varphi : \mathbb{R} \to
\mathbb{R}$. -/
@[simp]
noncomputable def iteratedPeriodicAntideriv (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => φ
  | m + 1 => periodicAntideriv (iteratedPeriodicAntideriv φ m)

/-- Combined tower invariants for `iteratedPeriodicAntideriv φ m` when $\varphi$ is continuous,
$1$-periodic, has zero integral on $[0, 1]$, and satisfies $|\varphi| \le B$:
1. $1$-periodicity,
2. zero unit-period integral,
3. global continuity on $\mathbb{R}$,
4. `HasDerivAt (Φ_{m+1}) (Φ_m s) s` everywhere, and
5. uniform bound $|\Phi_m(s)| \le 2^m B$. -/
theorem iteratedPeriodicAntideriv_invariants {φ : ℝ → ℝ} {B : ℝ} (hφ : Continuous φ)
    (hper : Function.Periodic φ 1) (hint : (∫ s in (0 : ℝ)..1, φ s) = 0)
    (hB : ∀ s : ℝ, |φ s| ≤ B) (m : ℕ) :
    Function.Periodic (iteratedPeriodicAntideriv φ m) 1 ∧
      (∫ s in (0 : ℝ)..1, iteratedPeriodicAntideriv φ m s) = 0 ∧
      Continuous (iteratedPeriodicAntideriv φ m) ∧
      (∀ s : ℝ, HasDerivAt (iteratedPeriodicAntideriv φ (m + 1))
        (iteratedPeriodicAntideriv φ m s) s) ∧
      (∀ s : ℝ, |iteratedPeriodicAntideriv φ m s| ≤ 2 ^ m * B) := by
  induction m with
  | zero =>
    refine ⟨hper, hint, hφ, fun s ↦ hasDerivAt_periodicAntideriv hφ s, fun s ↦ ?_⟩
    simpa using hB s
  | succ m ih =>
    rcases ih with ⟨hm_per, hm_int, hm_cont, _, hm_bound⟩
    have hm1_per : Function.Periodic (iteratedPeriodicAntideriv φ (m + 1)) 1 :=
      periodic_one_periodicAntideriv hm_cont hm_per hm_int
    have hm1_int : (∫ s in (0 : ℝ)..1, iteratedPeriodicAntideriv φ (m + 1) s) = 0 :=
      integral_periodicAntideriv hm_cont
    have hm1_cont : Continuous (iteratedPeriodicAntideriv φ (m + 1)) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_periodicAntideriv hm_cont s).continuousAt
    have hm1_deriv : ∀ s : ℝ, HasDerivAt (iteratedPeriodicAntideriv φ (m + 2))
        (iteratedPeriodicAntideriv φ (m + 1) s) s :=
      fun s ↦ hasDerivAt_periodicAntideriv hm1_cont s
    have hm1_bound : ∀ s : ℝ, |iteratedPeriodicAntideriv φ (m + 1) s| ≤ 2 ^ (m + 1) * B := by
      intro s
      have h1 := abs_periodicAntideriv_le hm_cont hm_per hm_int hm_bound s
      calc |iteratedPeriodicAntideriv φ (m + 1) s|
          ≤ 2 * (2 ^ m * B) := h1
        _ = 2 ^ (m + 1) * B := by ring
    exact ⟨hm1_per, hm1_int, hm1_cont, hm1_deriv, hm1_bound⟩

end PeriodicAntideriv

/-! ### 2. Integration by Parts on `[0, 1]` and Rescaled Oscillatory Estimates -/

section RescaledIntegrationByParts

/-- Integration by parts on $[0, 1]$ for functions continuous on $[0, 1]$ with continuous
derivatives on $(0, 1)$. -/
private lemma integral_mul_deriv_of_continuousOn_Icc {u v u' v' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1)) (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1))
    (hu : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc (0 : ℝ) 1)) (hv' : ContinuousOn v' (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, u x * v' x) =
      u 1 * v 1 - u 0 * v 0 - ∫ x in (0 : ℝ)..1, u' x * v x := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ u t * v t) (u' x * v x + u x * v' x) x :=
    fun x hx ↦ (hu x hx).mul (hv x hx)
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ u' x * v x) volume 0 1 :=
    (hu'.mul hv_cont).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ u x * v' x) volume 0 1 :=
    (hu_cont.mul hv').intervalIntegrable_of_Icc zero_le_one
  have huv_cont : ContinuousOn (fun t : ℝ ↦ u t * v t) (Icc (0 : ℝ) 1) :=
    hu_cont.mul hv_cont
  have h0_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Icc_mem_nhdsGT zero_lt_one
  have h1_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Icc_mem_nhdsLT zero_lt_one
  have ht0 : Tendsto (fun t : ℝ ↦ u t * v t) (𝓝[>] (0 : ℝ)) (𝓝 (u 0 * v 0)) :=
    (huv_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_iff.mpr h0_nhds)
  have ht1 : Tendsto (fun t : ℝ ↦ u t * v t) (𝓝[<] (1 : ℝ)) (𝓝 (u 1 * v 1)) :=
    (huv_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_iff.mpr h1_nhds)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv (hi1.add hi2) ht0 ht1
  have hadd : (∫ x in (0 : ℝ)..1, u' x * v x + u x * v' x) =
      (∫ x in (0 : ℝ)..1, u' x * v x) + ∫ x in (0 : ℝ)..1, u x * v' x :=
    intervalIntegral.integral_add hi1 hi2
  linarith

/-- Rescaled derivative of `x ↦ f (r * x)` at `x : ℝ`. -/
private lemma hasDerivAt_comp_mul_left {f f' : ℝ → ℝ} {r x : ℝ}
    (hf : HasDerivAt f (f' (r * x)) (r * x)) :
    HasDerivAt (fun t : ℝ ↦ f (r * t)) (r * f' (r * x)) x := by
  have hmul : HasDerivAt (fun t : ℝ ↦ r * t) r x := by
    simpa using (hasDerivAt_id x).const_mul r
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (r * t)) (f' (r * x) * r) x := hf.comp x hmul
  simpa [mul_comm] using hcomp

/-- Helper relating `iteratedDerivWithin k` on `Icc 0 1` to `HasDerivAt` on `Ioo 0 1` when
`ContDiffOn ℝ N v (Icc 0 1)`. -/
private lemma hasDerivAt_iteratedDerivWithin_Ioo {v : ℝ → ℝ} {N k : ℕ}
    (hv : ContDiffOn ℝ N v (Icc (0 : ℝ) 1)) (hk : k + 1 ≤ N) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (iteratedDerivWithin k v (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (k + 1) v (Icc (0 : ℝ) 1) x) x := by
  have hcd : ContDiffOn ℝ (k + 1) v (Icc (0 : ℝ) 1) := hv.of_le (mod_cast hk)
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hk_lt : (k : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self k
  have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k v (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) x :=
    hcd.differentiableOn_iteratedDerivWithin hk_lt (uniqueDiffOn_Icc zero_lt_one) x hx_Icc
  have hd_within : HasDerivWithinAt (iteratedDerivWithin k v (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (k + 1) v (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x := by
    rw [iteratedDerivWithin_succ]
    exact hdiff.hasDerivWithinAt
  exact hd_within.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Continuity on `Icc 0 1` of `iteratedDerivWithin k v (Icc 0 1)` for `k ≤ N`. -/
private lemma continuousOn_iteratedDerivWithin_Icc {v : ℝ → ℝ} {N k : ℕ}
    (hv : ContDiffOn ℝ N v (Icc (0 : ℝ) 1)) (hk : k ≤ N) :
    ContinuousOn (iteratedDerivWithin k v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  hv.continuousOn_iteratedDerivWithin (mod_cast hk) (uniqueDiffOn_Icc zero_lt_one)

/-- Single integration-by-parts step for $\int_0^1 u(s)\,\Phi_m(rs)\,\mathrm{d}s$. -/
private lemma integral_mul_antideriv_step {u u' : ℝ → ℝ} {φ : ℝ → ℝ} {B : ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0) (hB : ∀ s : ℝ, |φ s| ≤ B)
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1))
    (hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1))
    (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..1, u x * iteratedPeriodicAntideriv φ m (r * x)) =
      r⁻¹ * (u 1 * iteratedPeriodicAntideriv φ (m + 1) r -
          u 0 * iteratedPeriodicAntideriv φ (m + 1) 0 -
        ∫ x in (0 : ℝ)..1, u' x * iteratedPeriodicAntideriv φ (m + 1) (r * x)) := by
  have hm_inv := iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB m
  have hm1_inv := iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB (m + 1)
  let V : ℝ → ℝ := fun x ↦ iteratedPeriodicAntideriv φ (m + 1) (r * x)
  let V' : ℝ → ℝ := fun x ↦ r * iteratedPeriodicAntideriv φ m (r * x)
  have hV_cont : ContinuousOn V (Icc (0 : ℝ) 1) :=
    (hm1_inv.2.2.1.comp (continuous_const.mul continuous_id)).continuousOn
  have hV'_cont : ContinuousOn V' (Icc (0 : ℝ) 1) :=
    (continuous_const.mul (hm_inv.2.2.1.comp (continuous_const.mul continuous_id))).continuousOn
  have hV_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt V (V' x) x := fun x _ ↦
    hasDerivAt_comp_mul_left (hm_inv.2.2.2.1 (r * x))
  have hibp := integral_mul_deriv_of_continuousOn_Icc hu_cont hV_cont hu_deriv hV_deriv
    hu'_cont hV'_cont
  have hlhs : (∫ x in (0 : ℝ)..1, u x * V' x) =
      r * ∫ x in (0 : ℝ)..1, u x * iteratedPeriodicAntideriv φ m (r * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [V']
    ring
  rw [hlhs] at hibp
  have hmul : ∫ x in (0 : ℝ)..1, u x * iteratedPeriodicAntideriv φ m (r * x) =
      r⁻¹ * (u 1 * V 1 - u 0 * V 0 - ∫ x in (0 : ℝ)..1, u' x * V x) := by
    rw [← hibp, inv_mul_cancel_left₀ hr]
  simpa [V, mul_one, mul_zero] using hmul

/-- Any $C^l(\mathbb{R}, \mathbb{R})$ function vanishing outside $(0, 1)$ has all derivatives of
order $j \le l$ equal to zero at both endpoints $0$ and $1$. -/
theorem iteratedDeriv_eq_zero_of_vanish_Ioo {l j : ℕ} {w : ℝ → ℝ}
    (hw_vanish : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) (hw_cd : ContDiff ℝ l w)
    (hj : j ≤ l) :
    iteratedDeriv j w 0 = 0 ∧ iteratedDeriv j w 1 = 0 := by
  have hcd : ContDiff ℝ j w := hw_cd.of_le (mod_cast hj)
  refine ⟨?_, ?_⟩
  · have h_eq_Iic : iteratedDerivWithin j w (Iic (0 : ℝ)) 0 = iteratedDeriv j w 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hcd.contDiffAt Set.self_mem_Iic
    have h_zero_Iic : iteratedDerivWithin j w (Iic (0 : ℝ)) 0 = 0 := by
      have hcongr := iteratedDerivWithin_congr (n := j)
        (fun y hy ↦ hw_vanish y fun h ↦ not_lt.mpr (Set.mem_Iic.mp hy) h.1) Set.self_mem_Iic
      rw [hcongr]
      cases j with
      | zero => simp
      | succ k => simp
    exact h_eq_Iic.symm.trans h_zero_Iic
  · have h_eq_Ici : iteratedDerivWithin j w (Ici (1 : ℝ)) 1 = iteratedDeriv j w 1 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hcd.contDiffAt Set.self_mem_Ici
    have h_zero_Ici : iteratedDerivWithin j w (Ici (1 : ℝ)) 1 = 0 := by
      have hcongr := iteratedDerivWithin_congr (n := j)
        (fun y hy ↦ hw_vanish y fun h ↦ not_lt.mpr (Set.mem_Ici.mp hy) h.2) Set.self_mem_Ici
      rw [hcongr]
      cases j with
      | zero => simp
      | succ k => simp
    exact h_eq_Ici.symm.trans h_zero_Ici

/-- When $v \in C^l(\mathbb{R}, \mathbb{R})$ vanishes outside $(0, 1)$, its inner derivatives
`iteratedDerivWithin j v (Icc 0 1)` vanish at `0` and `1` for every `j ≤ l`. -/
private lemma iteratedDerivWithin_eq_zero_of_vanish_Ioo {l j : ℕ} {w : ℝ → ℝ}
    (hw_vanish : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) (hw_cd : ContDiff ℝ l w)
    (hj : j ≤ l) :
    iteratedDerivWithin j w (Icc (0 : ℝ) 1) 0 = 0 ∧
      iteratedDerivWithin j w (Icc (0 : ℝ) 1) 1 = 0 := by
  have hcd : ContDiff ℝ j w := hw_cd.of_le (mod_cast hj)
  have hbd := iteratedDeriv_eq_zero_of_vanish_Ioo hw_vanish hw_cd hj
  refine ⟨?_, ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      hcd.contDiffAt (left_mem_Icc.mpr zero_le_one)]
    exact hbd.1
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      hcd.contDiffAt (right_mem_Icc.mpr zero_le_one)]
    exact hbd.2

/-- Recursive reduction by `m ≤ l + 1` boundary-vanishing integrations by parts on $[0, 1]$:
$\int_0^1 w(x)\varphi(rx)\,\mathrm{d}x = (-1)^m r^{-m}
\int_0^1 w^{[m]}_{[0,1]}(x)\Phi_m(rx)\,\mathrm{d}x$. -/
private lemma integral_mul_rescaled_reduction {l : ℕ} {w φ : ℝ → ℝ} {B : ℝ}
    (hw_vanish : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) (hw_cd : ContDiff ℝ l w)
    (hcd_Icc : ContDiffOn ℝ (l + 2) w (Icc (0 : ℝ) 1))
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0) (hB : ∀ s : ℝ, |φ s| ≤ B)
    {r : ℝ} (hr : r ≠ 0) :
    ∀ m : ℕ, m ≤ l + 1 →
      (∫ x in (0 : ℝ)..1, w x * φ (r * x)) =
        (-1 : ℝ) ^ m * (r⁻¹) ^ m *
          ∫ x in (0 : ℝ)..1,
            iteratedDerivWithin m w (Icc (0 : ℝ) 1) x * iteratedPeriodicAntideriv φ m (r * x)
  | 0, _ => by
    simp only [pow_zero, one_mul, iteratedPeriodicAntideriv]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp
  | m + 1, hm => by
    have ih := integral_mul_rescaled_reduction hw_vanish hw_cd hcd_Icc hφ_cont hφ_per hφ_int hB
      hr m (Nat.le_of_succ_le hm)
    have hstep := integral_mul_antideriv_step hφ_cont hφ_per hφ_int hB
      (u := iteratedDerivWithin m w (Icc (0 : ℝ) 1))
      (u' := iteratedDerivWithin (m + 1) w (Icc (0 : ℝ) 1))
      (continuousOn_iteratedDerivWithin_Icc hcd_Icc
        (Nat.le_trans (Nat.le_of_succ_le hm) (Nat.le_succ _)))
      (fun x hx ↦ hasDerivAt_iteratedDerivWithin_Ioo hcd_Icc
        (Nat.le_trans hm (Nat.le_succ _)) hx)
      (continuousOn_iteratedDerivWithin_Icc hcd_Icc (Nat.le_trans hm (Nat.le_succ _)))
      m hr
    have hbd := iteratedDerivWithin_eq_zero_of_vanish_Ioo hw_vanish hw_cd (Nat.lt_succ_iff.mp hm)
    rw [hbd.1, hbd.2, zero_mul, zero_mul, sub_zero, zero_sub] at hstep
    rw [ih, hstep]
    ring

/-- Explicit oscillatory integral bound constant for a $C^l(\mathbb{R})$ function that is
$C^{l+2}$ on $[0, 1]$:
$C_w(l) = 2^{l+2}\left(|w^{[l+1]}_{[0,1]}(1)| + |w^{[l+1]}_{[0,1]}(0)| +
\int_0^1 |w^{[l+2]}_{[0,1]}(x)|\,\mathrm{d}x\right)$. -/
noncomputable def smoothWindowErrorConst (l : ℕ) (w : ℝ → ℝ) : ℝ :=
  2 ^ (l + 2) * (|iteratedDerivWithin (l + 1) w (Icc (0 : ℝ) 1) 1| +
    |iteratedDerivWithin (l + 1) w (Icc (0 : ℝ) 1) 0| +
    ∫ x in (0 : ℝ)..1, |iteratedDerivWithin (l + 2) w (Icc (0 : ℝ) 1) x|)

/-- Nonnegativity of `smoothWindowErrorConst`. -/
theorem smoothWindowErrorConst_nonneg (l : ℕ) (w : ℝ → ℝ) :
    0 ≤ smoothWindowErrorConst l w := by
  dsimp [smoothWindowErrorConst]
  have hint : 0 ≤ ∫ x in (0 : ℝ)..1, |iteratedDerivWithin (l + 2) w (Icc (0 : ℝ) 1) x| :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ abs_nonneg _
  positivity

/-- Master oscillatory integral estimate: for any $C^l(\mathbb{R})$ function $w$ vanishing outside
$(0, 1)$ with $w|_{[0,1]} \in C^{l+2}([0, 1])$ and any continuous zero-mean $1$-periodic function
$\varphi$ bounded by $B$,
$\left|\int_0^1 w(x)\varphi(rx)\,\mathrm{d}x\right| \le C_w(l)\, B\, r^{-(l+2)}$
for all $r > 0$. -/
theorem abs_integral_mul_rescaled_le {l : ℕ} {w φ : ℝ → ℝ} {B : ℝ}
    (hw_vanish : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) (hw_cd : ContDiff ℝ l w)
    (hcd_Icc : ContDiffOn ℝ (l + 2) w (Icc (0 : ℝ) 1))
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0) (hB : ∀ s : ℝ, |φ s| ≤ B)
    {r : ℝ} (hr : 0 < r) :
    |∫ x in (0 : ℝ)..1, w x * φ (r * x)| ≤
      smoothWindowErrorConst l w * B * (r⁻¹) ^ (l + 2) := by
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (φ 0)) (hB 0)
  have hred := integral_mul_rescaled_reduction hw_vanish hw_cd hcd_Icc hφ_cont hφ_per hφ_int hB
    hr.ne' (l + 1) le_rfl
  let W : ℕ → ℝ → ℝ := fun k ↦ iteratedDerivWithin k w (Icc (0 : ℝ) 1)
  let Φ : ℕ → ℝ → ℝ := iteratedPeriodicAntideriv φ
  have hstep := integral_mul_antideriv_step hφ_cont hφ_per hφ_int hB
    (continuousOn_iteratedDerivWithin_Icc hcd_Icc (Nat.le_succ _))
    (fun x hx ↦ hasDerivAt_iteratedDerivWithin_Ioo hcd_Icc le_rfl hx)
    (continuousOn_iteratedDerivWithin_Icc hcd_Icc le_rfl)
    (l + 1) hr.ne'
  have hΦ_bound := (iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB (l + 2)).2.2.2.2
  have hb1 : |W (l + 1) 1 * Φ (l + 2) r| ≤ |W (l + 1) 1| * (2 ^ (l + 2) * B) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hΦ_bound r) (abs_nonneg _)
  have hb0 : |W (l + 1) 0 * Φ (l + 2) 0| ≤ |W (l + 1) 0| * (2 ^ (l + 2) * B) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hΦ_bound 0) (abs_nonneg _)
  have hb_int : |∫ x in (0 : ℝ)..1, W (l + 2) x * Φ (l + 2) (r * x)| ≤
      (∫ x in (0 : ℝ)..1, |W (l + 2) x|) * (2 ^ (l + 2) * B) := by
    have hW2_cont : ContinuousOn (fun x : ℝ ↦ |W (l + 2) x|) (Icc (0 : ℝ) 1) :=
      (continuousOn_iteratedDerivWithin_Icc hcd_Icc le_rfl).abs
    have hΦ_cont : Continuous (fun x : ℝ ↦ Φ (l + 2) (r * x)) :=
      (iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB (l + 2)).2.2.1.comp
        (continuous_const.mul continuous_id)
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ W (l + 2) x * Φ (l + 2) (r * x)) volume 0 1 :=
      ((continuousOn_iteratedDerivWithin_Icc hcd_Icc le_rfl).mul
        hΦ_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ |W (l + 2) x| * (2 ^ (l + 2) * B)) volume 0 1 :=
      (hW2_cont.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ))
      (b := 1) (f := fun x : ℝ ↦ W (l + 2) x * Φ (l + 2) (r * x)) zero_le_one
    have hmono : (∫ x in (0 : ℝ)..1, |W (l + 2) x * Φ (l + 2) (r * x)|) ≤
        ∫ x in (0 : ℝ)..1, |W (l + 2) x| * (2 ^ (l + 2) * B) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint1.abs hint2 fun x _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hΦ_bound (r * x)) (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const] at hmono
    exact hle.trans hmono
  have hinner : |∫ x in (0 : ℝ)..1, W (l + 1) x * Φ (l + 1) (r * x)| ≤
      r⁻¹ * (smoothWindowErrorConst l w * B) := by
    have hstep' : (∫ x in (0 : ℝ)..1, W (l + 1) x * Φ (l + 1) (r * x)) =
        r⁻¹ * (W (l + 1) 1 * Φ (l + 2) r - W (l + 1) 0 * Φ (l + 2) 0 -
          ∫ x in (0 : ℝ)..1, W (l + 2) x * Φ (l + 2) (r * x)) := hstep
    rw [hstep', abs_mul, abs_inv, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)
    have htri : |W (l + 1) 1 * Φ (l + 2) r - W (l + 1) 0 * Φ (l + 2) 0 -
        ∫ x in (0 : ℝ)..1, W (l + 2) x * Φ (l + 2) (r * x)| ≤
        |W (l + 1) 1 * Φ (l + 2) r| + |W (l + 1) 0 * Φ (l + 2) 0| +
          |∫ x in (0 : ℝ)..1, W (l + 2) x * Φ (l + 2) (r * x)| := by
      have h1 := abs_sub (W (l + 1) 1 * Φ (l + 2) r - W (l + 1) 0 * Φ (l + 2) 0)
        (∫ x in (0 : ℝ)..1, W (l + 2) x * Φ (l + 2) (r * x))
      have h2 := abs_sub (W (l + 1) 1 * Φ (l + 2) r) (W (l + 1) 0 * Φ (l + 2) 0)
      linarith
    have hconst_eq : (|W (l + 1) 1| + |W (l + 1) 0| + ∫ x in (0 : ℝ)..1, |W (l + 2) x|) *
        (2 ^ (l + 2) * B) = smoothWindowErrorConst l w * B := by
      dsimp [smoothWindowErrorConst, W]
      ring
    linarith
  have hred' : (∫ x in (0 : ℝ)..1, w x * φ (r * x)) =
      (-1 : ℝ) ^ (l + 1) * (r⁻¹) ^ (l + 1) *
        ∫ x in (0 : ℝ)..1, W (l + 1) x * Φ (l + 1) (r * x) := hred
  rw [hred', abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_inv,
    abs_of_pos hr]
  calc (r⁻¹) ^ (l + 1) * |∫ x in (0 : ℝ)..1, W (l + 1) x * Φ (l + 1) (r * x)|
      ≤ (r⁻¹) ^ (l + 1) * (r⁻¹ * (smoothWindowErrorConst l w * B)) :=
          mul_le_mul_of_nonneg_left hinner (pow_nonneg (inv_nonneg.mpr hr.le) _)
    _ = smoothWindowErrorConst l w * B * (r⁻¹) ^ (l + 2) := by
          rw [pow_succ]
          ring

end RescaledIntegrationByParts

/-! ### 3. Theorem 1 (Eq. (11)) and Concrete Windows -/

section TheoremOne

/-- Convergence order $p(l)$ from Theorem 1 (Section 2, Eq. (13)) for
a windowing function $w \in C^l(\mathbb{R}, \mathbb{R})$ ($l \in \mathbb{N}$):
$p(l) = l + 1$ when $l$ is even, and $p(l) = l + 2$ when $l$ is odd. -/
def windowConvergenceOrder (l : ℕ) : ℕ :=
  if l % 2 = 0 then l + 1 else l + 2

/-- For every $l \in \mathbb{N}$, `windowConvergenceOrder l ≤ l + 2`. -/
theorem windowConvergenceOrder_le_add_two (l : ℕ) :
    windowConvergenceOrder l ≤ l + 2 := by
  dsimp [windowConvergenceOrder]
  split_ifs <;> omega

/-- Exact decomposition of the windowing approximation error
$J_w(\sigma, M) - J(\sigma) = \int_0^1 w(u)\,\varphi\!\left(\frac{M}{T} u\right)\mathrm{d}u$
where $\varphi(s) = g(s T) - J(\sigma)$. -/
theorem windowedAverage_sub_periodAverage_eq (w g : ℝ → ℝ) {M T : ℝ}
    (hw : IsWindowFunction w) (hM : 0 < M) (hT : 0 < T)
    (h_int : IntervalIntegrable (fun u : ℝ ↦ w u * periodRescaled g T ((M / T) * u))
      volume 0 1) :
    windowedAverage w g M - periodAverage g 0 T =
      ∫ u in (0 : ℝ)..1, w u * periodicZeroMean (periodRescaled g T) ((M / T) * u) := by
  rw [windowedAverage_eq_periodRescaled w g hM hT, periodAverage_eq_unit_integral g hT]
  let J : ℝ := ∫ s in (0 : ℝ)..1, periodRescaled g T s
  have hint_const : IntervalIntegrable (fun u : ℝ ↦ w u * J) volume 0 1 :=
    hw.intervalIntegrable.mul_const J
  have hsub : (fun u : ℝ ↦ w u * periodicZeroMean (periodRescaled g T) ((M / T) * u)) =
      (fun u : ℝ ↦ w u * periodRescaled g T ((M / T) * u) - w u * J) := by
    ext u
    simp only [periodicZeroMean_def, J]
    ring
  rw [hsub, intervalIntegral.integral_sub h_int hint_const, intervalIntegral.integral_mul_const,
    hw.integral_eq_one, one_mul]

/-- Comparison between the inverse period count $k^{-1} = \lceil M / T \rceil^{-1}$ and
the continuous period ratio $(M / T)^{-1}$ for $M \ge T > 0$: $(M / T)^{-1} \le 2 k^{-1}$ and
$k \ge 1$. -/
theorem inv_ratio_le_two_inv_ceil {M T : ℝ} (hT : 0 < T) (hMT : T ≤ M) :
    (M / T)⁻¹ ≤ 2 * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ∧ 1 ≤ Nat.ceil (M / T) := by
  have h_one_le : (1 : ℝ) ≤ M / T := (one_le_div hT).mpr hMT
  have hk_pos : 0 < Nat.ceil (M / T) := Nat.ceil_pos.mpr (by positivity)
  have hk_real : ((Nat.ceil (M / T) : ℕ) : ℝ) < M / T + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk_le_two : ((Nat.ceil (M / T) : ℕ) : ℝ) ≤ 2 * (M / T) := by linarith
  have hk_cast_pos : (0 : ℝ) < (Nat.ceil (M / T) : ℕ) := Nat.cast_pos.mpr hk_pos
  have hinv : (2 * (M / T))⁻¹ ≤ ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ hk_cast_pos hk_le_two
  refine ⟨?_, hk_pos⟩
  calc (M / T)⁻¹
      = 2 * (2 * (M / T))⁻¹ := by ring
    _ ≤ 2 * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le_two

/-- **Theorem 1 (Section 2, Eq. (11))**:
For any $C^l(\mathbb{R}, \mathbb{R})$ windowing function $w$ vanishing outside $(0, 1)$ with
$w|_{[0,1]} \in C^{l+2}([0, 1])$ and any continuous $T$-periodic output $g : \mathbb{R} \to
\mathbb{R}$ bounded by $\|h\|_\infty \le B$, the windowed time average $J_w(\sigma, M)$ converges
to the period average $J(\sigma)$ as $M \to \infty$ with explicit order
$p = \mathrm{windowConvergenceOrder}(l)$ in the number of periods $k = \lceil M / T \rceil$:
$$|J_w(\sigma, M) - J(\sigma)| \le C_w \, B \, k^{-p} \qquad (\forall M \ge T).$$ -/
theorem windowedAverage_sub_periodAverage_le {l : ℕ} {w g : ℝ → ℝ} {T B : ℝ}
    (hw : IsSmoothWindow l w) (hcd_Icc : ContDiffOn ℝ (l + 2) w (Icc (0 : ℝ) 1))
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) :
    ∃ C > 0, ∀ M : ℝ, T ≤ M →
      let k : ℕ := Nat.ceil (M / T)
      |windowedAverage w g M - periodAverage g 0 T| ≤
        C * B * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := by
  let h : ℝ → ℝ := periodRescaled g T
  have hh_cont : Continuous h := hg_cont.comp (continuous_id.mul continuous_const)
  have hh_per : Function.Periodic h 1 := periodic_one_periodRescaled hg_per
  have hh_int : IntervalIntegrable h volume 0 1 := hh_cont.intervalIntegrable 0 1
  let φ : ℝ → ℝ := periodicZeroMean h
  have hφ_cont : Continuous φ := continuous_periodicZeroMean hh_cont
  have hφ_per : Function.Periodic φ 1 := periodic_one_periodicZeroMean hh_per
  have hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0 := integral_periodicZeroMean hh_int
  have hφ_bound : ∀ s : ℝ, |φ s| ≤ 2 * B := abs_periodicZeroMean_le hB
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hB 0)
  let C : ℝ := 2 * (smoothWindowErrorConst l w + 1) * 2 ^ (l + 2)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ smoothWindowErrorConst l w := smoothWindowErrorConst_nonneg l w
    positivity
  refine ⟨C, hC_pos, fun M hMT ↦ ?_⟩
  dsimp only
  let k : ℕ := Nat.ceil (M / T)
  have hM : 0 < M := lt_of_lt_of_le hT hMT
  have hMT_pos : 0 < M / T := div_pos hM hT
  have hw_cont : Continuous w := hw.contDiff.continuous
  have h_prod_int : IntervalIntegrable (fun u : ℝ ↦ w u * h ((M / T) * u)) volume 0 1 :=
    (hw_cont.mul (hh_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [windowedAverage_sub_periodAverage_eq w g hw.isWindowFunction hM hT h_prod_int]
  have h_osc := abs_integral_mul_rescaled_le
    (fun s hs ↦ hw.isWindowFunction.eq_zero_of_notMem_Ioo hs)
    hw.contDiff hcd_Icc hφ_cont hφ_per hφ_int hφ_bound hMT_pos
  obtain ⟨hr_le, hk_one⟩ := inv_ratio_le_two_inv_ceil hT hMT
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_one
  have hk_inv_nonneg : 0 ≤ ((k : ℝ)⁻¹) := inv_nonneg.mpr hk_pos.le
  have hk_inv_le_one : ((k : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hk_one)
  have hp_le : windowConvergenceOrder l ≤ l + 2 := windowConvergenceOrder_le_add_two l
  have hpow1 : ((M / T)⁻¹) ^ (l + 2) ≤ (2 * (k : ℝ)⁻¹) ^ (l + 2) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hMT_pos.le) hr_le (l + 2)
  have hpow2 : ((k : ℝ)⁻¹) ^ (l + 2) ≤ ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) :=
    pow_le_pow_of_le_one hk_inv_nonneg hk_inv_le_one hp_le
  have hconst_le : smoothWindowErrorConst l w * (2 * B) * (2 * (k : ℝ)⁻¹) ^ (l + 2) ≤
      C * B * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := by
    have h1 : smoothWindowErrorConst l w ≤ smoothWindowErrorConst l w + 1 :=
      le_add_of_nonneg_right zero_le_one
    calc smoothWindowErrorConst l w * (2 * B) * (2 * (k : ℝ)⁻¹) ^ (l + 2)
        = (2 * smoothWindowErrorConst l w * 2 ^ (l + 2)) * B * ((k : ℝ)⁻¹) ^ (l + 2) := by
          rw [mul_pow]
          ring
      _ ≤ (2 * (smoothWindowErrorConst l w + 1) * 2 ^ (l + 2)) * B * ((k : ℝ)⁻¹) ^ (l + 2) := by
          gcongr
      _ = C * B * ((k : ℝ)⁻¹) ^ (l + 2) := rfl
      _ ≤ C * B * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := by
          gcongr
  calc |∫ x in (0 : ℝ)..1, w x * φ ((M / T) * x)|
      ≤ smoothWindowErrorConst l w * (2 * B) * ((M / T)⁻¹) ^ (l + 2) := h_osc
    _ ≤ smoothWindowErrorConst l w * (2 * B) * (2 * (k : ℝ)⁻¹) ^ (l + 2) := by
          have hnn : 0 ≤ smoothWindowErrorConst l w * (2 * B) :=
            mul_nonneg (smoothWindowErrorConst_nonneg l w) (by positivity)
          exact mul_le_mul_of_nonneg_left hpow1 hnn
    _ ≤ C * B * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := hconst_le

/-- Asymptotic `IsBigO` formulation of Theorem 1 (Eq. (11)) as $M \to \infty$. -/
theorem windowedAverage_sub_periodAverage_isBigO {l : ℕ} {w g : ℝ → ℝ} {T B : ℝ}
    (hw : IsSmoothWindow l w) (hcd_Icc : ContDiffOn ℝ (l + 2) w (Icc (0 : ℝ) 1))
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) :
    (fun M : ℝ ↦ windowedAverage w g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder l)) := by
  obtain ⟨C, _, hC⟩ := windowedAverage_sub_periodAverage_le hw hcd_Icc hT hg_cont hg_per hB
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_ge_atTop T |>.mono fun M hMT ↦ ?_⟩
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  have hrhs_nonneg : 0 ≤ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder l) :=
    mul_nonneg hB_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  simpa [mul_assoc] using hC M hMT

/-- **Super-polynomial convergence of $C^\infty$ windows** (repaired $C^\infty$ clause of
Theorem 1): if $w \in C^\infty(\mathbb{R}, \mathbb{R})$ vanishes outside $(0, 1)$ with
$\int_0^1 w = 1$, then for **every** order $m \in \mathbb{N}$,
$$|J_w(\sigma, M) - J(\sigma)| \le C_{w,m} \, B \, k^{-m} \qquad (\forall M \ge T).$$ -/
theorem windowedAverage_sub_periodAverage_superpolynomial {w g : ℝ → ℝ} {T B : ℝ}
    (hw_win : IsWindowFunction w) (hw_smooth : ContDiff ℝ ∞ w)
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) (m : ℕ) :
    ∃ C > 0, ∀ M : ℝ, T ≤ M →
      let k : ℕ := Nat.ceil (M / T)
      |windowedAverage w g M - periodAverage g 0 T| ≤ C * B * ((k : ℝ)⁻¹) ^ m := by
  have hw_m : IsSmoothWindow m w := ⟨hw_win, hw_smooth.of_le (by simp)⟩
  have hcd_Icc : ContDiffOn ℝ (m + 2) w (Icc (0 : ℝ) 1) :=
    (hw_smooth.of_le (by simp)).contDiffOn
  obtain ⟨C, hC_pos, hC⟩ :=
    windowedAverage_sub_periodAverage_le hw_m hcd_Icc hT hg_cont hg_per hB
  refine ⟨C, hC_pos, fun M hMT ↦ ?_⟩
  have hk_one : 1 ≤ Nat.ceil (M / T) := (inv_ratio_le_two_inv_ceil hT hMT).2
  have hk_inv_le_one : ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hk_one)
  have hm_le : m ≤ windowConvergenceOrder m := by
    dsimp [windowConvergenceOrder]
    split_ifs <;> omega
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  have hpow : ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder m) ≤
      ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg _)) hk_inv_le_one hm_le
  have hmul_le := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC_pos.le hB_nonneg)
  exact (hC M hMT).trans hmul_le

/-! ### 4. Concrete Window Convergence Rates -/

/-- Helper: integral of a continuous $T$-periodic function over `[0, q * T]` is
`q * ∫ t in 0..T, g t`. -/
private lemma intervalIntegral_nat_mul_of_periodic {g : ℝ → ℝ} {T : ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g T) (q : ℕ) :
    (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) = (q : ℝ) * ∫ t in (0 : ℝ)..T, g t := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : (∫ t in (0 : ℝ)..(((q + 1 : ℕ) : ℝ) * T), g t) =
        (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) +
          ∫ t in ((q : ℝ) * T)..((q : ℝ) * T + T), g t := by
      have h_eq : (((q + 1 : ℕ) : ℝ) * T) = (q : ℝ) * T + T := by
        push_cast
        ring
      rw [h_eq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 ((q : ℝ) * T))
        (hg_cont.intervalIntegrable ((q : ℝ) * T) ((q : ℝ) * T + T))).symm
    have hshift : (∫ t in ((q : ℝ) * T)..((q : ℝ) * T + T), g t) = ∫ t in (0 : ℝ)..T, g t := by
      rw [hg_per.intervalIntegral_add_eq ((q : ℝ) * T) 0, zero_add]
    rw [hsplit, ih, hshift]
    push_cast
    ring

/-- Explicit $l = -1$ ($p = 1$) rate for the Square window $w_{\mathrm{sq}}$:
$|J_{w_{\mathrm{sq}}}(\sigma, M) - J(\sigma)| \le 4 \, B \, k^{-1}$ for all $M \ge T$. -/
theorem windowedAverage_sub_periodAverage_squareWindow_le {g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) {M : ℝ} (hMT : T ≤ M) :
    let k : ℕ := Nat.ceil (M / T)
    |windowedAverage squareWindow g M - periodAverage g 0 T| ≤ 4 * B * ((k : ℝ)⁻¹) ^ 1 := by
  dsimp only
  have hM : 0 < M := lt_of_lt_of_le hT hMT
  rw [windowedAverage_squareWindow_eq hM, unwindowedAverage_def,
    periodAverage_eq_of_periodic hg_per 0]
  let J : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, g t
  let q : ℕ := Nat.floor (M / T)
  have hq_le : (q : ℝ) * T ≤ M := by
    have := Nat.floor_le (div_nonneg hM.le hT.le)
    exact (le_div_iff₀ hT).mp this
  have hM_lt : M < ((q : ℝ) + 1) * T := by
    have := Nat.lt_floor_add_one (M / T)
    exact (div_lt_iff₀ hT).mp this
  have hint_split : (∫ t in (0 : ℝ)..M, g t) =
      (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) + ∫ t in ((q : ℝ) * T)..M, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 ((q : ℝ) * T))
      (hg_cont.intervalIntegrable ((q : ℝ) * T) M)).symm
  have hint_per : (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) = (q : ℝ) * ∫ t in (0 : ℝ)..T, g t :=
    intervalIntegral_nat_mul_of_periodic hg_cont hg_per q
  have hg_bound : ∀ t : ℝ, |g t - J| ≤ 2 * B := by
    intro t
    have ht_eq : periodRescaled g T (t / T) = g t := by
      rw [periodRescaled_def, div_mul_cancel₀ _ hT.ne']
    have hJ_eq : J = ∫ s in (0 : ℝ)..1, periodRescaled g T s := by
      rw [← periodAverage_eq_unit_integral g hT, periodAverage_def, zero_add]
    rw [← ht_eq, hJ_eq]
    exact abs_periodicZeroMean_le hB (t / T)
  have hdiff_eq : M⁻¹ * (∫ t in (0 : ℝ)..M, g t) - J =
      M⁻¹ * ∫ t in ((q : ℝ) * T)..M, (g t - J) := by
    rw [hint_split, hint_per]
    have hint_J : (∫ _ in ((q : ℝ) * T)..M, J) = (M - (q : ℝ) * T) * J := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable ((q : ℝ) * T) M)
      intervalIntegrable_const, hint_J]
    have hJT : (q : ℝ) * (∫ t in (0 : ℝ)..T, g t) = (q : ℝ) * T * J := by
      calc (q : ℝ) * ∫ t in (0 : ℝ)..T, g t
          = (q : ℝ) * (T * T⁻¹) * ∫ t in (0 : ℝ)..T, g t := by
            rw [mul_inv_cancel₀ hT.ne', mul_one]
        _ = (q : ℝ) * T * J := by
            dsimp [J]
            ring
    rw [hJT]
    field_simp [hM.ne']
    ring
  have hrem_le : |∫ t in ((q : ℝ) * T)..M, (g t - J)| ≤ T * (2 * B) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (q : ℝ) * T) (b := M)
      (C := 2 * B) (f := fun t ↦ g t - J) (fun t _ ↦ hg_bound t)
    have hB_nonneg : 0 ≤ 2 * B := by
      have := hB 0
      linarith [abs_nonneg (periodRescaled g T 0)]
    have habs_len : |M - (q : ℝ) * T| ≤ T := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc |∫ t in ((q : ℝ) * T)..M, (g t - J)|
        ≤ (2 * B) * |M - (q : ℝ) * T| := by simpa [Real.norm_eq_abs] using hnorm
      _ ≤ (2 * B) * T := mul_le_mul_of_nonneg_left habs_len hB_nonneg
      _ = T * (2 * B) := by ring
  obtain ⟨hr_le, _⟩ := inv_ratio_le_two_inv_ceil hT hMT
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  rw [hdiff_eq, abs_mul, abs_inv, abs_of_pos hM]
  calc M⁻¹ * |∫ t in ((q : ℝ) * T)..M, (g t - J)|
      ≤ M⁻¹ * (T * (2 * B)) := mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr hM.le)
    _ = (M / T)⁻¹ * (2 * B) := by
          rw [inv_div]
          ring
    _ ≤ (2 * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹) * (2 * B) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
    _ = 4 * B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1 := by ring

/-- Concrete rate for the Hann window $w_h \in C^1(\mathbb{R})$ (`hannWindow`): $p(1) = 3$, i.e.,
$\mathcal{O}(k^{-3})$ convergence as $M \to \infty$. -/
theorem windowedAverage_sub_periodAverage_hannWindow_isBigO {g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) :
    (fun M : ℝ ↦ windowedAverage hannWindow g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 3) := by
  simpa [windowConvergenceOrder] using
    windowedAverage_sub_periodAverage_isBigO isSmoothWindow_hannWindow
      (contDiffOn_hannWindow_Icc 3) hT hg_cont hg_per hB

/-- Concrete rate for the Hann-Square window $w_{\mathrm{hsq}} \in C^3(\mathbb{R})$
(`hannSquareWindow`): $p(3) = 5$, i.e., $\mathcal{O}(k^{-5})$ convergence as $M \to \infty$. -/
theorem windowedAverage_sub_periodAverage_hannSquareWindow_isBigO {g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) :
    (fun M : ℝ ↦ windowedAverage hannSquareWindow g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 5) := by
  simpa [windowConvergenceOrder] using
    windowedAverage_sub_periodAverage_isBigO isSmoothWindow_hannSquareWindow
      (contDiffOn_hannSquareWindow_Icc 5) hT hg_cont hg_per hB

/-- Concrete super-polynomial rate for the Bump window $w_{\mathrm{bmp}} \in C^\infty(\mathbb{R})$
(`bumpWindow`): $p = \infty$, i.e., $\mathcal{O}(k^{-m})$ convergence for every order
$m \in \mathbb{N}$. -/
theorem windowedAverage_sub_periodAverage_bumpWindow_isBigO {g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) (m : ℕ) :
    (fun M : ℝ ↦ windowedAverage bumpWindow g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m) := by
  obtain ⟨C, _, hC⟩ := windowedAverage_sub_periodAverage_superpolynomial
    (isSmoothWindow_bumpWindow 0).isWindowFunction contDiff_bumpWindow hT hg_cont hg_per hB m
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_ge_atTop T |>.mono fun M hMT ↦ ?_⟩
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  have hrhs_nonneg : 0 ≤ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m :=
    mul_nonneg hB_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  simpa [mul_assoc] using hC M hMT

end TheoremOne

end Papers.arxiv_2412_00604
