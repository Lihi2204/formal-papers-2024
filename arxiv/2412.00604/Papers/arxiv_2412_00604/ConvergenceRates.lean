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
     $1$-periodic function $h : \mathbb{R} \to E$.
   - `periodicAntideriv φ` and `iteratedPeriodicAntideriv φ m`: constructs the unique $1$-periodic
     zero-mean $m$-fold antiderivative $\Phi_m$ of any continuous zero-mean $1$-periodic
     Banach-space-valued function $\varphi : \mathbb{R} \to E$, establishing
     `HasDerivAt (Φ_{m+1}) (Φ_m s) s`, $1$-periodicity, zero unit integral, and the uniform
     sup-norm bound $\|\Phi_m(s)\| \le 2^m B$.
2. **Rescaled integration-by-parts and bounded-variation estimates**:
   - `norm_integral_smul_rescaled_piecewise_le`: for any $C^l(\mathbb{R}, \mathbb{R})$ windowing
     function $w$ vanishing outside $(0, 1)$ that is piecewise $C^{l+2}$ on $[0, 1]$
     (`PiecewiseContDiffOn (l + 2) w`), there exists $C_w > 0$ depending only on $l, w$ such that
     $\left\|\int_0^1 w(x)\,\varphi(rx)\,\mathrm{d}x\right\| \le C_w B r^{-(l+2)}$ for all
     Banach spaces $E$ and $r > 0$.
   - `norm_integral_smul_rescaled_bv_le`: for any bounded-variation window $w$ on $[0, 1]$
     (`BoundedVariationOn w (Icc 0 1)`), Jordan decomposition and Abel summation give
     $\left\|\int_0^1 w(x)\,\varphi(rx)\,\mathrm{d}x\right\| \le C_w B r^{-1}$ for all Banach
     spaces $E$ and $r > 0$.
3. **Theorem 1 (Eq. (11)) and concrete windows**:
   - `windowConvergenceOrder`, `windowConvergenceOrderInt`, `IsPiecewiseWindowOrder`: exact
     piecewise exponent $p(l)$ from Theorem 1 ($p = 1$ for $l = -1$, $p = l + 1$ for even
     $l \ge 0$, $p = l + 2$ for odd $l$).
   - `windowedAverage_sub_periodAverage_bv_le` and
     `windowedAverage_sub_periodAverage_piecewiseC1_le`: $l = -1$ ($p = 1$) convergence for all
     bounded-variation and piecewise-$C^1$ windows.
   - `windowedAverage_sub_periodAverage_le`, `windowedAverage_sub_periodAverage_int_le`, and
     `windowedAverage_sub_periodAverage_isBigO` (Eq. (11)): uniform $C_w$ dependent only on $l, w$
     with piecewise-$C^{l+2}$ regularity (`PiecewiseContDiffOn (l + 2) w`).
   - `windowedAverage_sub_periodAverage_superpolynomial`: super-polynomial $\mathcal{O}(k^{-m})$
     convergence for every order $m \in \mathbb{N}$ when $w \in C^\infty(\mathbb{R}, \mathbb{R})$
     vanishes outside $(0, 1)$.
   - Concrete rates for `squareWindow` ($p = 1$, explicit constant $4 \|h\|_\infty$),
     `hannWindow` ($p = 3$), `hannSquareWindow` ($p = 5$), and `bumpWindow` ($p = \infty$).

## Main declarations

- `Papers.arxiv_2412_00604.periodicZeroMean`, `Papers.arxiv_2412_00604.periodicAntideriv`,
  `Papers.arxiv_2412_00604.iteratedPeriodicAntideriv`
- `Papers.arxiv_2412_00604.norm_integral_smul_rescaled_piecewise_le`,
  `Papers.arxiv_2412_00604.norm_integral_smul_rescaled_bv_le`,
  `Papers.arxiv_2412_00604.abs_integral_mul_rescaled_le`
- `Papers.arxiv_2412_00604.windowConvergenceOrder`,
  `Papers.arxiv_2412_00604.windowConvergenceOrderInt`,
  `Papers.arxiv_2412_00604.IsPiecewiseWindowOrder`
- `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_bv_le`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_piecewiseC1_le`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_le`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_int_le`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_isBigO`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_superpolynomial`
- `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_squareWindow_le`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_hannWindow_isBigO`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_hannSquareWindow_isBigO`,
  `Papers.arxiv_2412_00604.windowedAverage_sub_periodAverage_bumpWindow_isBigO`

## Source correspondence

- `arXiv:2412.00604v1` (Section 2 and Section 4.1):
  - Theorem 1, Eqs. (11), (13): `windowConvergenceOrder`, `windowConvergenceOrderInt`,
    `windowedAverage_sub_periodAverage_bv_le`,
    `windowedAverage_sub_periodAverage_piecewiseC1_le`,
    `windowedAverage_sub_periodAverage_le`, `windowedAverage_sub_periodAverage_int_le`,
    `windowedAverage_sub_periodAverage_isBigO`,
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

public section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2412_00604

/-! ### 1. Zero-Mean Periodic Functions and Iterated Periodic Antiderivatives -/

section PeriodicAntideriv

/-- Subtract the unit-period integral $\int_0^1 h(s)\,\mathrm{d}s$ from $h : \mathbb{R} \to E$
to form its zero-mean periodic fluctuation. -/
@[expose] noncomputable def periodicZeroMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) (s : ℝ) : E :=
  h s - ∫ u in (0 : ℝ)..1, h u

/-- Definitional expansion of `periodicZeroMean`. -/
theorem periodicZeroMean_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) (s : ℝ) :
    periodicZeroMean h s = h s - ∫ u in (0 : ℝ)..1, h u :=
  rfl

/-- If $h$ is $1$-periodic, then `periodicZeroMean h` is also $1$-periodic. -/
theorem periodic_one_periodicZeroMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hh : Function.Periodic h 1) :
    Function.Periodic (periodicZeroMean h) 1 := fun s ↦ by
  simp only [periodicZeroMean, hh s]

/-- Continuity of `periodicZeroMean h` for continuous $h$. -/
theorem continuous_periodicZeroMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hh : Continuous h) :
    Continuous (periodicZeroMean h) :=
  hh.sub continuous_const

/-- The unit-period integral of `periodicZeroMean h` vanishes whenever $h$ is integrable on
$[0, 1]$. -/
theorem integral_periodicZeroMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E} (hh : IntervalIntegrable h volume 0 1) :
    (∫ s in (0 : ℝ)..1, periodicZeroMean h s) = 0 := by
  simp only [periodicZeroMean_def]
  rw [intervalIntegral.integral_sub hh intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, one_smul, sub_self]

/-- Sup-norm bound on `periodicZeroMean h`: if $\|h(s)\| \le B$ everywhere, then
$\|\mathrm{periodicZeroMean}\,h\,(s)\| \le 2 B$. -/
theorem norm_periodicZeroMean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} {B : ℝ} (hB : ∀ s : ℝ, ‖h s‖ ≤ B) (s : ℝ) :
    ‖periodicZeroMean h s‖ ≤ 2 * B := by
  have hint_le : ‖∫ u in (0 : ℝ)..1, h u‖ ≤ B := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B) (f := h) (fun x _ ↦ hB x)
    simpa [abs_one] using h1
  calc ‖h s - ∫ u in (0 : ℝ)..1, h u‖
      ≤ ‖h s‖ + ‖∫ u in (0 : ℝ)..1, h u‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hB s) hint_le
    _ = 2 * B := by ring

/-- Scalar specialization of `norm_periodicZeroMean_le`. -/
theorem abs_periodicZeroMean_le {h : ℝ → ℝ} {B : ℝ} (hB : ∀ s : ℝ, |h s| ≤ B) (s : ℝ) :
    |periodicZeroMean h s| ≤ 2 * B := by
  simpa [Real.norm_eq_abs] using norm_periodicZeroMean_le (h := h) hB s

/-- Unique zero-mean $1$-periodic antiderivative of a continuous $1$-periodic function
$\varphi : \mathbb{R} \to E$:
$\Phi(\varphi)(s) = \int_0^s \varphi(t)\,\mathrm{d}t -
\int_0^1 \left(\int_0^u \varphi(t)\,\mathrm{d}t\right)\mathrm{d}u$. -/
@[expose] noncomputable def periodicAntideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (s : ℝ) : E :=
  (∫ t in (0 : ℝ)..s, φ t) - ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..u, φ t

/-- Definitional expansion of `periodicAntideriv`. -/
theorem periodicAntideriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (s : ℝ) :
    periodicAntideriv φ s =
      (∫ t in (0 : ℝ)..s, φ t) - ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..u, φ t :=
  rfl

/-- Helper: primitive $F(s) = \int_0^s \varphi(t)\,\mathrm{d}t$ of a continuous function has
derivative $\varphi(s)$ everywhere. -/
private lemma hasDerivAt_integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} (hφ : Continuous φ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, φ t) (φ s) s :=
  intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 s)
    (hφ.stronglyMeasurableAtFilter (μ := volume) (l := 𝓝 s)) hφ.continuousAt

/-- For any continuous $\varphi : \mathbb{R} \to E$, the derivative of
`periodicAntideriv φ` at every $s \in \mathbb{R}$ is $\varphi(s)$. -/
theorem hasDerivAt_periodicAntideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} (hφ : Continuous φ) (s : ℝ) :
    HasDerivAt (periodicAntideriv φ) (φ s) s := by
  let c : E := ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..u, φ t
  have h1 := hasDerivAt_integral_zero hφ s
  have h2 := h1.sub_const c
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- If $\varphi$ is continuous, $1$-periodic, and has zero unit-period integral, then
`periodicAntideriv φ` is $1$-periodic. -/
theorem periodic_one_periodicAntideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} (hφ : Continuous φ)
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
theorem integral_periodicAntideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} (hφ : Continuous φ) :
    (∫ s in (0 : ℝ)..1, periodicAntideriv φ s) = 0 := by
  let F : ℝ → E := fun s ↦ ∫ t in (0 : ℝ)..s, φ t
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_integral_zero hφ s).continuousAt
  have hF_int : IntervalIntegrable F volume 0 1 := hF_cont.intervalIntegrable 0 1
  simp only [periodicAntideriv_def]
  rw [intervalIntegral.integral_sub hF_int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul]
  exact sub_self (∫ u in (0 : ℝ)..1, F u)

/-- Uniform sup-norm bound on `periodicAntideriv φ`: if $\varphi : \mathbb{R} \to E$ is
continuous, $1$-periodic, has zero integral on $[0, 1]$, and satisfies $\|\varphi(s)\| \le B$
everywhere, then $\|\mathrm{periodicAntideriv}\,\varphi\,(s)\| \le 2 B$ for all
$s \in \mathbb{R}$. -/
theorem norm_periodicAntideriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {B : ℝ} (hφ : Continuous φ)
    (hper : Function.Periodic φ 1) (hint : (∫ s in (0 : ℝ)..1, φ s) = 0)
    (hB : ∀ s : ℝ, ‖φ s‖ ≤ B) (s : ℝ) :
    ‖periodicAntideriv φ s‖ ≤ 2 * B := by
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (φ 0)) (hB 0)
  let F : ℝ → E := fun x ↦ ∫ t in (0 : ℝ)..x, φ t
  have hF_unit : ∀ x ∈ Icc (0 : ℝ) 1, ‖F x‖ ≤ B := by
    intro x hx
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := B) (f := φ) (fun t _ ↦ hB t)
    simp only [sub_zero] at hnorm
    have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    exact hnorm.trans (mul_le_of_le_one_right hB_nonneg habs)
  have hint_le : ‖∫ u in (0 : ℝ)..1, F u‖ ≤ B := by
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_zero hφ x).continuousAt
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hF_cont.norm.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const
      fun u hu ↦ hF_unit u hu
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    exact (intervalIntegral.norm_integral_le_integral_norm (f := F) zero_le_one).trans hmono
  have h_Icc : ∀ r ∈ Icc (0 : ℝ) 1, ‖periodicAntideriv φ r‖ ≤ 2 * B := by
    intro r hr
    calc ‖F r - ∫ u in (0 : ℝ)..1, F u‖
        ≤ ‖F r‖ + ‖∫ u in (0 : ℝ)..1, F u‖ := norm_sub_le _ _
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

/-- Scalar specialization of `norm_periodicAntideriv_le`. -/
theorem abs_periodicAntideriv_le {φ : ℝ → ℝ} {B : ℝ} (hφ : Continuous φ)
    (hper : Function.Periodic φ 1) (hint : (∫ s in (0 : ℝ)..1, φ s) = 0)
    (hB : ∀ s : ℝ, |φ s| ≤ B) (s : ℝ) :
    |periodicAntideriv φ s| ≤ 2 * B := by
  simpa [Real.norm_eq_abs] using norm_periodicAntideriv_le hφ hper hint hB s

/-- $m$-fold iterated zero-mean $1$-periodic antiderivative of $\varphi : \mathbb{R} \to E$. -/
@[simp]
noncomputable def iteratedPeriodicAntideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) : ℕ → ℝ → E
  | 0 => φ
  | m + 1 => periodicAntideriv (iteratedPeriodicAntideriv φ m)

/-- Combined tower invariants for `iteratedPeriodicAntideriv φ m` when $\varphi : \mathbb{R} \to E$
is continuous, $1$-periodic, has zero integral on $[0, 1]$, and satisfies $\|\varphi\| \le B$:
1. $1$-periodicity,
2. zero unit-period integral,
3. global continuity on $\mathbb{R}$,
4. `HasDerivAt (Φ_{m+1}) (Φ_m s) s` everywhere, and
5. uniform bound $\|\Phi_m(s)\| \le 2^m B$. -/
theorem iteratedPeriodicAntideriv_invariants {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {B : ℝ} (hφ : Continuous φ)
    (hper : Function.Periodic φ 1) (hint : (∫ s in (0 : ℝ)..1, φ s) = 0)
    (hB : ∀ s : ℝ, ‖φ s‖ ≤ B) (m : ℕ) :
    Function.Periodic (iteratedPeriodicAntideriv φ m) 1 ∧
      (∫ s in (0 : ℝ)..1, iteratedPeriodicAntideriv φ m s) = 0 ∧
      Continuous (iteratedPeriodicAntideriv φ m) ∧
      (∀ s : ℝ, HasDerivAt (iteratedPeriodicAntideriv φ (m + 1))
        (iteratedPeriodicAntideriv φ m s) s) ∧
      (∀ s : ℝ, ‖iteratedPeriodicAntideriv φ m s‖ ≤ 2 ^ m * B) := by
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
    have hm1_bound : ∀ s : ℝ, ‖iteratedPeriodicAntideriv φ (m + 1) s‖ ≤ 2 ^ (m + 1) * B := by
      intro s
      have h1 := norm_periodicAntideriv_le hm_cont hm_per hm_int hm_bound s
      calc ‖iteratedPeriodicAntideriv φ (m + 1) s‖
          ≤ 2 * (2 ^ m * B) := h1
        _ = 2 ^ (m + 1) * B := by ring
    exact ⟨hm1_per, hm1_int, hm1_cont, hm1_deriv, hm1_bound⟩

end PeriodicAntideriv

/-! ### 2. Integration by Parts on `[0, 1]` and Rescaled Oscillatory Estimates -/

section RescaledIntegrationByParts

/-- Integration by parts on $[a, b]$ for a scalar function $u$ and a Banach-space-valued
function $v$ continuous on $[a, b]$ with continuous derivatives on $(a, b)$. -/
private lemma integral_smul_deriv_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} {v v' : ℝ → E}
    (hu_cont : ContinuousOn u (Icc a b)) (hv_cont : ContinuousOn v (Icc a b))
    (hu : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc a b)) (hv' : ContinuousOn v' (Icc a b)) :
    (∫ x in a..b, u x • v' x) =
      u b • v b - u a • v a - ∫ x in a..b, u' x • v x := by
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun t : ℝ ↦ u t • v t) (u' x • v x + u x • v' x) x :=
    fun x hx ↦ by
      have hs : HasDerivAt (fun t : ℝ ↦ u t • v t) (u x • v' x + u' x • v x) x :=
        (hu x hx).smul (hv x hx)
      convert hs using 1
      abel
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ u' x • v x) volume a b :=
    (hu'.smul hv_cont).intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ u x • v' x) volume a b :=
    (hu_cont.smul hv').intervalIntegrable_of_Icc hab.le
  have huv_cont : ContinuousOn (fun t : ℝ ↦ u t • v t) (Icc a b) :=
    hu_cont.smul hv_cont
  have ht0 : Tendsto (fun t : ℝ ↦ u t • v t) (𝓝[>] a) (𝓝 (u a • v a)) :=
    (huv_cont a (left_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hab))
  have ht1 : Tendsto (fun t : ℝ ↦ u t • v t) (𝓝[<] b) (𝓝 (u b • v b)) :=
    (huv_cont b (right_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hab))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    hderiv (hi1.add hi2) ht0 ht1
  have hadd : (∫ x in a..b, u' x • v x + u x • v' x) =
      (∫ x in a..b, u' x • v x) + ∫ x in a..b, u x • v' x :=
    intervalIntegral.integral_add hi1 hi2
  rw [hadd] at hftc
  exact eq_sub_of_add_eq' hftc

/-- Rescaled derivative of `x ↦ f (r * x)` at `x : ℝ` for Banach-space-valued `f`. -/
private lemma hasDerivAt_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {r x : ℝ}
    (hf : HasDerivAt f (f' (r * x)) (r * x)) :
    HasDerivAt (fun t : ℝ ↦ f (r * t)) (r • f' (r * x)) x :=
  hf.scomp x (by simpa using (hasDerivAt_id x).const_mul r)

/-- Helper relating `iteratedDerivWithin k` on `Icc a b` to `HasDerivAt` on `Ioo a b` when
`ContDiffOn ℝ N v (Icc a b)`. -/
private lemma hasDerivAt_iteratedDerivWithin_Ioo_Icc {v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {N : ℕ∞} {k : ℕ} (hv : ContDiffOn ℝ N v (Icc a b)) (hk : ((k + 1 : ℕ) : ℕ∞) ≤ N) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    HasDerivAt (iteratedDerivWithin k v (Icc a b))
      (iteratedDerivWithin (k + 1) v (Icc a b) x) x := by
  have hcd : ContDiffOn ℝ (k + 1) v (Icc a b) := hv.of_le (mod_cast hk)
  have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hk_lt : (k : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self k
  have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k v (Icc a b)) (Icc a b) x :=
    hcd.differentiableOn_iteratedDerivWithin hk_lt (uniqueDiffOn_Icc hab) x hx_Icc
  have hd_within : HasDerivWithinAt (iteratedDerivWithin k v (Icc a b))
      (iteratedDerivWithin (k + 1) v (Icc a b) x) (Icc a b) x := by
    rw [iteratedDerivWithin_succ]
    exact hdiff.hasDerivWithinAt
  exact hd_within.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Continuity on `Icc a b` of `iteratedDerivWithin k v (Icc a b)` for `k ≤ N`. -/
private lemma continuousOn_iteratedDerivWithin_Icc_of_lt {v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {N : ℕ∞} {k : ℕ} (hv : ContDiffOn ℝ N v (Icc a b)) (hk : (k : ℕ∞) ≤ N) :
    ContinuousOn (iteratedDerivWithin k v (Icc a b)) (Icc a b) :=
  hv.continuousOn_iteratedDerivWithin (mod_cast hk) (uniqueDiffOn_Icc hab)

/-- Single integration-by-parts step for $\int_a^b u(s)\,\Phi_m(rs)\,\mathrm{d}s$. -/
private lemma integral_smul_antideriv_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) {u u' : ℝ → ℝ} {φ : ℝ → E} {B : ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0) (hB : ∀ s : ℝ, ‖φ s‖ ≤ B)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc a b))
    (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (∫ x in a..b, u x • iteratedPeriodicAntideriv φ m (r * x)) =
      r⁻¹ • (u b • iteratedPeriodicAntideriv φ (m + 1) (r * b) -
          u a • iteratedPeriodicAntideriv φ (m + 1) (r * a) -
        ∫ x in a..b, u' x • iteratedPeriodicAntideriv φ (m + 1) (r * x)) := by
  have hm_inv := iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB m
  have hm1_inv := iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB (m + 1)
  let V : ℝ → E := fun x ↦ iteratedPeriodicAntideriv φ (m + 1) (r * x)
  let V' : ℝ → E := fun x ↦ r • iteratedPeriodicAntideriv φ m (r * x)
  have hV_cont : ContinuousOn V (Icc a b) :=
    (hm1_inv.2.2.1.comp (continuous_const.mul continuous_id)).continuousOn
  have hV'_cont : ContinuousOn V' (Icc a b) :=
    (continuous_const.smul (hm_inv.2.2.1.comp (continuous_const.mul continuous_id))).continuousOn
  have hV_deriv : ∀ x ∈ Ioo a b, HasDerivAt V (V' x) x := fun x _ ↦
    hasDerivAt_comp_mul_left (hm_inv.2.2.2.1 (r * x))
  have hibp := integral_smul_deriv_of_continuousOn_Icc hab hu_cont hV_cont hu_deriv hV_deriv
    hu'_cont hV'_cont
  have hlhs : (∫ x in a..b, u x • V' x) =
      r • ∫ x in a..b, u x • iteratedPeriodicAntideriv φ m (r * x) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [V', smul_comm (u x) r]
  rw [hlhs] at hibp
  have hmul : ∫ x in a..b, u x • iteratedPeriodicAntideriv φ m (r * x) =
      r⁻¹ • (u b • V b - u a • V a - ∫ x in a..b, u' x • V x) := by
    rw [← hibp, inv_smul_smul₀ hr]
  simpa [V] using hmul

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

/-- Global reduction by `m ≤ l` boundary-vanishing integrations by parts on $[0, 1]$ using only
`ContDiff ℝ l w`. -/
private lemma integral_smul_rescaled_reduction_global {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {l : ℕ} {w : ℝ → ℝ} {φ : ℝ → E} {B : ℝ}
    (hw_vanish : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) (hw_cd : ContDiff ℝ l w)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0) (hB : ∀ s : ℝ, ‖φ s‖ ≤ B)
    {r : ℝ} (hr : r ≠ 0) :
    ∀ m : ℕ, m ≤ l →
      (∫ x in (0 : ℝ)..1, w x • φ (r * x)) =
        ((-1 : ℝ) ^ m * (r⁻¹) ^ m) •
          ∫ x in (0 : ℝ)..1, iteratedDeriv m w x • iteratedPeriodicAntideriv φ m (r * x)
  | 0, _ => by
    simp only [pow_zero, one_mul, one_smul, iteratedDeriv_zero, iteratedPeriodicAntideriv]
  | m + 1, hm => by
    have ih := integral_smul_rescaled_reduction_global hw_vanish hw_cd hφ_cont hφ_per hφ_int hB
      hr m (Nat.le_of_succ_le hm)
    have hcd_m : ContDiff ℝ m w := hw_cd.of_le (mod_cast Nat.le_of_succ_le hm)
    have hcd_m1 : ContDiff ℝ (m + 1) w := hw_cd.of_le (mod_cast hm)
    have hderiv_m : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w x) x := fun x _ ↦ by
      rw [iteratedDeriv_succ]
      exact (hcd_m1.differentiable_iteratedDeriv m
        (by exact_mod_cast Nat.lt_succ_self m) x).hasDerivAt
    have hstep := integral_smul_antideriv_step zero_lt_one hφ_cont hφ_per hφ_int hB
      (u := iteratedDeriv m w) (u' := iteratedDeriv (m + 1) w)
      (hcd_m.continuous_iteratedDeriv m le_rfl).continuousOn hderiv_m
      (hcd_m1.continuous_iteratedDeriv (m + 1) le_rfl).continuousOn m hr
    have hbd := iteratedDeriv_eq_zero_of_vanish_Ioo hw_vanish hw_cd (Nat.le_of_succ_le hm)
    rw [hbd.1, hbd.2, zero_smul, zero_smul, sub_zero, zero_sub] at hstep
    rw [ih, hstep]
    simp only [pow_succ]
    module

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

/-- Explicit piecewise oscillatory integral bound constant over a partition $p_0 < \dots < p_m$
with pieces $f_0, \dots, f_{m-1}$. -/
private noncomputable def piecewiseWindowErrorConst (l m : ℕ) (p : Fin (m + 1) → ℝ)
    (f : Fin m → ℝ → ℝ) : ℝ :=
  2 ^ (l + 2) * ∑ i : Fin m,
    (|iteratedDerivWithin (l + 1) (f i) (Icc (p i.castSucc) (p i.succ)) (p i.succ)| +
     |iteratedDerivWithin (l + 1) (f i) (Icc (p i.castSucc) (p i.succ)) (p i.castSucc)| +
     ∫ x in (p i.castSucc)..(p i.succ),
       |iteratedDerivWithin (l + 2) (f i) (Icc (p i.castSucc) (p i.succ)) x|)

private lemma piecewiseWindowErrorConst_nonneg (l m : ℕ) (p : Fin (m + 1) → ℝ)
    (hp : StrictMono p) (f : Fin m → ℝ → ℝ) :
    0 ≤ piecewiseWindowErrorConst l m p f := by
  dsimp [piecewiseWindowErrorConst]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  have hint : 0 ≤ ∫ x in (p i.castSucc)..(p i.succ),
      |iteratedDerivWithin (l + 2) (f i) (Icc (p i.castSucc) (p i.succ)) x| :=
    intervalIntegral.integral_nonneg (hp.monotone (Fin.castSucc_le_succ i)) fun _ _ ↦ abs_nonneg _
  positivity

/-- Helper: if `w` agrees with `f` on `Ioo a b`, `ContDiff ℝ l w`, and
`ContDiffOn ℝ (l + 2) f (Icc a b)`, then `iteratedDerivWithin l f (Icc a b)` agrees with
`iteratedDeriv l w` on `Icc a b`. -/
private lemma eqOn_iteratedDerivWithin_Icc_of_eqOn_Ioo {l : ℕ} {w f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hw : ContDiff ℝ l w) (hf : ContDiffOn ℝ ((l + 2 : ℕ) : ℕ∞) f (Icc a b))
    (heq : EqOn w f (Ioo a b)) :
    EqOn (iteratedDerivWithin l f (Icc a b)) (iteratedDeriv l w) (Icc a b) := by
  have hcont_f : ContinuousOn (iteratedDerivWithin l f (Icc a b)) (Icc a b) :=
    continuousOn_iteratedDerivWithin_Icc_of_lt hab hf (by exact_mod_cast (by omega : l ≤ l + 2))
  have hcont_w : Continuous (iteratedDeriv l w) := hw.continuous_iteratedDeriv l le_rfl
  have hEq_Ioo : EqOn (iteratedDerivWithin l f (Icc a b)) (iteratedDeriv l w) (Ioo a b) := by
    intro x hx
    have h1 : iteratedDerivWithin l f (Icc a b) x = iteratedDeriv l f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        ((hf.of_le (by exact_mod_cast (by omega : l ≤ l + 2))).contDiffAt
          (Icc_mem_nhds hx.1 hx.2))
        (Ioo_subset_Icc_self hx)
    have h2 : iteratedDeriv l f x = iteratedDeriv l w x := by
      have hcongr := iteratedDerivWithin_congr (n := l) (fun y hy ↦ (heq hy).symm) hx
      rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
        ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
      exact hcongr
    exact h1.trans h2
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax_eq | hax
  · rw [← hax_eq]
    exact tendsto_nhds_unique
      ((hcont_f a (left_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hab)))
      ((hcont_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun y hy ↦ (hEq_Ioo hy).symm))
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · rw [hxb_eq]
      exact tendsto_nhds_unique
        ((hcont_f b (right_mem_Icc.mpr hab.le)).mono_left
          (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hab)))
        ((hcont_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun y hy ↦ (hEq_Ioo hy).symm))
    · exact hEq_Ioo ⟨hax, hxb⟩

private lemma fin_sum_sub_telescope {E : Type*} [AddCommGroup E] {m : ℕ}
    (g : Fin (m + 1) → E) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' : ∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc) =
        g (Fin.last m).castSucc - g 0 := ih (fun i ↦ g i.castSucc)
    rw [ih', Fin.succ_last]
    abel

private lemma intervalIntegral_sum_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → ℝ) {F : ℝ → E} (hF : Continuous F) :
    (∑ i : Fin m, ∫ x in (p i.castSucc)..(p i.succ), F x) =
      ∫ x in (p 0)..(p (Fin.last m)), F x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' : ∑ i : Fin m, ∫ x in (p i.castSucc.castSucc)..(p i.castSucc.succ), F x =
        ∫ x in (p 0)..(p (Fin.last m).castSucc), F x := ih (fun i ↦ p i.castSucc)
    rw [ih']
    exact intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)

/-- Explicit piecewise oscillatory integral estimate with `piecewiseWindowErrorConst`. -/
private lemma norm_integral_smul_rescaled_piecewise_explicit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {l m : ℕ} {w : ℝ → ℝ} {p : Fin (m + 1) → ℝ}
    {f : Fin m → ℝ → ℝ} {φ : ℝ → E} {B : ℝ}
    (hw_vanish : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) (hw_cd : ContDiff ℝ l w)
    (hp_mono : StrictMono p) (hp0 : p 0 = 0) (hp1 : p (Fin.last m) = 1)
    (hpieces : ∀ i : Fin m, ContDiffOn ℝ ((l + 2 : ℕ) : ℕ∞) (f i) (Icc (p i.castSucc) (p i.succ)) ∧
      EqOn w (f i) (Ioo (p i.castSucc) (p i.succ)))
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0) (hB : ∀ s : ℝ, ‖φ s‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    ‖∫ x in (0 : ℝ)..1, w x • φ (r * x)‖ ≤
      piecewiseWindowErrorConst l m p f * B * (r⁻¹) ^ (l + 2) := by
  have hred := integral_smul_rescaled_reduction_global hw_vanish hw_cd hφ_cont hφ_per hφ_int hB
    hr.ne' l le_rfl
  let Φ : ℕ → ℝ → E := iteratedPeriodicAntideriv φ
  have hΦ_l_cont := (iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB l).2.2.1
  have hΦ_l2_cont := (iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB (l + 2)).2.2.1
  have hΦ_l2_bd := (iteratedPeriodicAntideriv_invariants hφ_cont hφ_per hφ_int hB (l + 2)).2.2.2.2
  have hsplit : (∫ x in (0 : ℝ)..1, iteratedDeriv l w x • Φ l (r * x)) =
      ∑ i : Fin m, ∫ x in (p i.castSucc)..(p i.succ), iteratedDeriv l w x • Φ l (r * x) := by
    have hmul_cont : Continuous (fun x : ℝ ↦ iteratedDeriv l w x • Φ l (r * x)) :=
      (hw_cd.continuous_iteratedDeriv l le_rfl).smul
        (hΦ_l_cont.comp (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ r * x)))
    have hsum := intervalIntegral_sum_fin p hmul_cont
    rw [hp0, hp1] at hsum; exact hsum.symm
  let F : Fin m → ℕ → ℝ → ℝ := fun i k ↦
    iteratedDerivWithin k (f i) (Icc (p i.castSucc) (p i.succ))
  have hpiece_eq : ∀ i : Fin m,
      (∫ x in (p i.castSucc)..(p i.succ), iteratedDeriv l w x • Φ l (r * x)) =
        r⁻¹ • (iteratedDeriv l w (p i.succ) • Φ (l + 1) (r * p i.succ) -
            iteratedDeriv l w (p i.castSucc) • Φ (l + 1) (r * p i.castSucc)) -
          (r⁻¹) ^ 2 • (F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ) -
            F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc) -
            ∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x)) := by
    intro i
    have hlt : p i.castSucc < p i.succ := hp_mono (Fin.castSucc_lt_succ (i := i))
    have heq_l : EqOn (F i l) (iteratedDeriv l w) (Icc (p i.castSucc) (p i.succ)) :=
      eqOn_iteratedDerivWithin_Icc_of_eqOn_Ioo hlt hw_cd (hpieces i).1 (hpieces i).2
    have hint_eq : (∫ x in (p i.castSucc)..(p i.succ), iteratedDeriv l w x • Φ l (r * x)) =
        ∫ x in (p i.castSucc)..(p i.succ), F i l x • Φ l (r * x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hlt.le] at hx; rw [heq_l hx]
    have hk_l : ((l : ℕ∞) ≤ ((l + 2 : ℕ) : ℕ∞)) := Nat.cast_le.mpr (by omega)
    have hk_l1 : (((l + 1 : ℕ) : ℕ∞) ≤ ((l + 2 : ℕ) : ℕ∞)) := Nat.cast_le.mpr (by omega)
    have hstep1 := integral_smul_antideriv_step hlt hφ_cont hφ_per hφ_int hB
      (u := F i l) (u' := F i (l + 1))
      (continuousOn_iteratedDerivWithin_Icc_of_lt hlt (hpieces i).1 hk_l)
      (fun x hx ↦ hasDerivAt_iteratedDerivWithin_Ioo_Icc hlt (hpieces i).1 hk_l1 hx)
      (continuousOn_iteratedDerivWithin_Icc_of_lt hlt (hpieces i).1 hk_l1)
      l hr.ne'
    have hstep2 := integral_smul_antideriv_step hlt hφ_cont hφ_per hφ_int hB
      (u := F i (l + 1)) (u' := F i (l + 2))
      (continuousOn_iteratedDerivWithin_Icc_of_lt hlt (hpieces i).1 hk_l1)
      (fun x hx ↦ hasDerivAt_iteratedDerivWithin_Ioo_Icc hlt (hpieces i).1 le_rfl hx)
      (continuousOn_iteratedDerivWithin_Icc_of_lt hlt (hpieces i).1 le_rfl)
      (l + 1) hr.ne'
    rw [hint_eq, hstep1, heq_l (right_mem_Icc.mpr hlt.le), heq_l (left_mem_Icc.mpr hlt.le)]
    change r⁻¹ • (iteratedDeriv l w (p i.succ) • Φ (l + 1) (r * p i.succ) -
        iteratedDeriv l w (p i.castSucc) • Φ (l + 1) (r * p i.castSucc) -
        ∫ x in (p i.castSucc)..(p i.succ), F i (l + 1) x • Φ (l + 1) (r * x)) = _
    rw [hstep2, smul_sub, ← smul_assoc, smul_eq_mul, ← sq]
  have hbd_tele : ∑ i : Fin m,
      (iteratedDeriv l w (p i.succ) • Φ (l + 1) (r * p i.succ) -
        iteratedDeriv l w (p i.castSucc) • Φ (l + 1) (r * p i.castSucc)) = 0 := by
    rw [fin_sum_sub_telescope (fun k ↦ iteratedDeriv l w (p k) • Φ (l + 1) (r * p k))]
    have hbd := iteratedDeriv_eq_zero_of_vanish_Ioo hw_vanish hw_cd le_rfl
    rw [hp0, hp1, hbd.1, hbd.2, zero_smul, zero_smul, sub_self]
  have hsum_piece : ∑ i : Fin m,
      ∫ x in (p i.castSucc)..(p i.succ), iteratedDeriv l w x • Φ l (r * x) =
      -((r⁻¹) ^ 2 • ∑ i : Fin m,
        (F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ) -
          F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc) -
          ∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x))) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hpiece_eq i,
      Finset.sum_sub_distrib (f := fun i : Fin m ↦
        r⁻¹ • (iteratedDeriv l w (p i.succ) • Φ (l + 1) (r * p i.succ) -
          iteratedDeriv l w (p i.castSucc) • Φ (l + 1) (r * p i.castSucc)))
        (g := fun i : Fin m ↦ (r⁻¹) ^ 2 • (F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ) -
          F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc) -
          ∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x))),
      ← Finset.smul_sum, ← Finset.smul_sum, hbd_tele, smul_zero, zero_sub]
  have hpiece_norm : ∀ i : Fin m,
      ‖F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ) -
          F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc) -
          ∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x)‖ ≤
        (|F i (l + 1) (p i.succ)| + |F i (l + 1) (p i.castSucc)| +
          ∫ x in (p i.castSucc)..(p i.succ), |F i (l + 2) x|) * (2 ^ (l + 2) * B) := by
    intro i
    have hlt : p i.castSucc < p i.succ := hp_mono (Fin.castSucc_lt_succ (i := i))
    have hb1 : ‖F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ)‖ ≤
        |F i (l + 1) (p i.succ)| * (2 ^ (l + 2) * B) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hΦ_l2_bd _) (abs_nonneg _)
    have hb0 : ‖F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc)‖ ≤
        |F i (l + 1) (p i.castSucc)| * (2 ^ (l + 2) * B) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hΦ_l2_bd _) (abs_nonneg _)
    have hb_int : ‖∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x)‖ ≤
        (∫ x in (p i.castSucc)..(p i.succ), |F i (l + 2) x|) * (2 ^ (l + 2) * B) := by
      have hF2 := continuousOn_iteratedDerivWithin_Icc_of_lt hlt (hpieces i).1 le_rfl
      have hΦ_r_cont : Continuous (fun x : ℝ ↦ Φ (l + 2) (r * x)) :=
        hΦ_l2_cont.comp (continuous_const.mul continuous_id)
      have hmono := intervalIntegral.integral_mono_on hlt.le
        (((hF2.smul hΦ_r_cont.continuousOn).intervalIntegrable_of_Icc (μ := volume) hlt.le).norm)
        ((hF2.abs.mul (continuousOn_const (c := 2 ^ (l + 2) * B))).intervalIntegrable_of_Icc
          (μ := volume) hlt.le) fun x _ ↦ by
          change ‖F i (l + 2) x • Φ (l + 2) (r * x)‖ ≤ |F i (l + 2) x| * (2 ^ (l + 2) * B)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hΦ_l2_bd (r * x)) (abs_nonneg _)
      simp only [Pi.mul_apply] at hmono
      rw [intervalIntegral.integral_mul_const] at hmono
      exact (intervalIntegral.norm_integral_le_integral_norm hlt.le).trans hmono
    calc ‖F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ) -
          F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc) -
          ∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x)‖
        ≤ ‖F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ) -
            F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc)‖ +
          ‖∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x)‖ :=
            norm_sub_le _ _
      _ ≤ ‖F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ)‖ +
          ‖F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc)‖ +
          ‖∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x)‖ := by
            linarith [norm_sub_le (F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ))
              (F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc))]
      _ ≤ _ := by linarith
  have hsum_norm :
      ‖∑ i : Fin m, (F i (l + 1) (p i.succ) • Φ (l + 2) (r * p i.succ) -
          F i (l + 1) (p i.castSucc) • Φ (l + 2) (r * p i.castSucc) -
          ∫ x in (p i.castSucc)..(p i.succ), F i (l + 2) x • Φ (l + 2) (r * x))‖ ≤
        piecewiseWindowErrorConst l m p f * B := by
    calc ‖∑ i : Fin m, _‖
        ≤ ∑ i : Fin m, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (|F i (l + 1) (p i.succ)| + |F i (l + 1) (p i.castSucc)| +
            ∫ x in (p i.castSucc)..(p i.succ), |F i (l + 2) x|) * (2 ^ (l + 2) * B) :=
            Finset.sum_le_sum fun i _ ↦ hpiece_norm i
      _ = piecewiseWindowErrorConst l m p f * B := by
            rw [← Finset.sum_mul]; dsimp [piecewiseWindowErrorConst, F]; ring
  dsimp [Φ] at hsplit hsum_piece
  rw [hred, hsplit, hsum_piece]
  simp only [smul_neg, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_inv, abs_of_pos hr]
  rw [← mul_assoc, show (r⁻¹) ^ l * (r⁻¹) ^ 2 = (r⁻¹) ^ (l + 2) by ring]
  calc (r⁻¹) ^ (l + 2) * ‖∑ i : Fin m, _‖
      ≤ (r⁻¹) ^ (l + 2) * (piecewiseWindowErrorConst l m p f * B) :=
        mul_le_mul_of_nonneg_left hsum_norm (pow_nonneg (inv_nonneg.mpr hr.le) _)
    _ = piecewiseWindowErrorConst l m p f * B * (r⁻¹) ^ (l + 2) := by ring

/-- **Piecewise smooth oscillatory integral estimate** (for any Banach space $E$):
for any $w \in C^l(\mathbb{R}, \mathbb{R})$ vanishing outside $(0, 1)$ that is piecewise
$C^{l+2}$ on $[0, 1]$ (`PiecewiseContDiffOn (l + 2) w`), there exists $C_w > 0$ depending only
on $l$ and $w$ such that for all Banach spaces $E$, continuous zero-mean $1$-periodic
$\varphi : \mathbb{R} \to E$ bounded by $B$, and $r > 0$,
$\left\|\int_0^1 w(x)\,\varphi(rx)\,\mathrm{d}x\right\| \le C_w \, B \, r^{-(l+2)}$. -/
theorem norm_integral_smul_rescaled_piecewise_le {l : ℕ} {w : ℝ → ℝ}
    (hw_vanish : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → w s = 0) (hw_cd : ContDiff ℝ l w)
    (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {φ : ℝ → E} {B : ℝ},
      Continuous φ → Function.Periodic φ 1 → (∫ s in (0 : ℝ)..1, φ s) = 0 →
      (∀ s : ℝ, ‖φ s‖ ≤ B) → ∀ {r : ℝ}, 0 < r →
      ‖∫ x in (0 : ℝ)..1, w x • φ (r * x)‖ ≤ C * B * (r⁻¹) ^ (l + 2) := by
  obtain ⟨m, p, f, _, hp_mono, hp0, hp1, hpieces⟩ := hpw
  refine ⟨piecewiseWindowErrorConst l m p f + 1,
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left
      (piecewiseWindowErrorConst_nonneg l m p hp_mono f)),
    fun {E} _ _ _ {φ} {B} hφ_cont hφ_per hφ_int hB {r} hr ↦ ?_⟩
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (φ 0)) (hB 0)
  have h0 := norm_integral_smul_rescaled_piecewise_explicit hw_vanish hw_cd hp_mono hp0 hp1
    (fun i ↦ ⟨by push_cast; exact (hpieces i).1, (hpieces i).2⟩) hφ_cont hφ_per hφ_int hB hr
  exact h0.trans (by gcongr; linarith)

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
  let p : Fin 2 → ℝ := ![0, 1]
  have hp_mono : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exact zero_lt_one
  have hconst_eq : piecewiseWindowErrorConst l 1 p (fun _ ↦ w) = smoothWindowErrorConst l w := by
    simp [piecewiseWindowErrorConst, smoothWindowErrorConst, p]
  have hpieces : ∀ i : Fin 1, ContDiffOn ℝ ((l + 2 : ℕ) : ℕ∞) w
      (Icc (p i.castSucc) (p i.succ)) ∧ EqOn w w (Ioo (p i.castSucc) (p i.succ)) := fun i ↦ by
    fin_cases i
    exact ⟨by simpa [p, Nat.cast_add] using hcd_Icc, fun _ _ ↦ rfl⟩
  have h := norm_integral_smul_rescaled_piecewise_explicit (E := ℝ) hw_vanish hw_cd hp_mono rfl rfl
    hpieces hφ_cont hφ_per hφ_int (fun s ↦ by simpa [Real.norm_eq_abs] using hB s) hr
  simpa [Real.norm_eq_abs, hconst_eq] using h

private lemma abel_summation_by_parts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (b : ℕ → E) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), a j • (b (j + 1) - b j) =
      a n • b (n + 1) - a 0 • b 0 -
        ∑ j ∈ Finset.range n, (a (j + 1) - a j) • b (j + 1) := by
  induction n with
  | zero => simp [smul_sub]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j ↦ (a (j + 1) - a j) • b (j + 1))]
    simp only [smul_sub, sub_smul]; abel

private lemma monotoneOn_integral_smul_rescaled_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → ℝ} (hf : MonotoneOn f (Icc (0 : ℝ) 1))
    {φ : ℝ → E} {B : ℝ} (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0) (hB : ∀ s : ℝ, ‖φ s‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    ‖∫ x in (0 : ℝ)..1, f x • φ (r * x)‖ ≤
      2 * (|f 1| + 2 * |f 0| + (f 1 - f 0)) * B * r⁻¹ := by
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (φ 0)) (hB 0)
  have hφ_r_cont : Continuous (fun x : ℝ ↦ φ (r * x)) :=
    hφ_cont.comp (continuous_const.mul continuous_id)
  have hfφ_int : IntervalIntegrable (fun x : ℝ ↦ f x • φ (r * x)) volume 0 1 :=
    (hf.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable.smul_continuousOn
      hφ_r_cont.continuousOn
  let M_bound : ℝ := 2 * (|f 1| + 2 * |f 0| + (f 1 - f 0)) * B * r⁻¹
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hdiff_nonneg : 0 ≤ f 1 - f 0 :=
    sub_nonneg.mpr (hf (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
  obtain ⟨N, hN_pos, hN_eps⟩ : ∃ N : ℕ, 1 ≤ N ∧ ((f 1 - f 0) * B) / (N : ℝ) < ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt (((f 1 - f 0) * B) / ε)
    refine ⟨max N 1, le_max_right _ _, ?_⟩
    have hN_cast : 0 < ((max N 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    exact (div_lt_iff₀ hN_cast).mpr (((div_lt_iff₀ hε).mp
      (hN.trans_le (Nat.cast_le.mpr (le_max_left _ _)))).trans_eq (by ring))
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let t : ℕ → ℝ := fun j ↦ (j : ℝ) / (N : ℝ)
  have ht_mono : Monotone t := fun _ _ hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN_cast_pos.le
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t N = 1 := by simp [t, hN_cast_pos.ne']
  have ht_mem : ∀ j ≤ N, t j ∈ Icc (0 : ℝ) 1 := fun j hj ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hN_cast_pos.le,
     (div_le_one hN_cast_pos).mpr (Nat.cast_le.mpr hj)⟩
  let sN : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.range N, if x ∈ Ico (t j) (t (j + 1)) then f (t j) else 0
  have hsN_eq : ∀ j ∈ Finset.range N, ∀ x ∈ Ioo (t j) (t (j + 1)), sN x = f (t j) := by
    intro j hj x hx
    dsimp only [sN]; rw [Finset.sum_eq_single j]
    · simp [hx.1.le, hx.2]
    · intro k _ hkj; split_ifs with hmem
      · exfalso; rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
        · have := ht_mono (Nat.succ_le_of_lt hlt); linarith [hmem.2, hx.1]
        · have := ht_mono (Nat.succ_le_of_lt hgt); linarith [hmem.1, hx.2]
      · rfl
    · exact fun hnot ↦ False.elim (hnot hj)
  have hsN_int_piece : ∀ j ∈ Finset.range N,
      IntervalIntegrable (fun x : ℝ ↦ sN x • φ (r * x)) volume (t j) (t (j + 1)) := by
    intro j hj
    have hle : t j ≤ t (j + 1) := ht_mono (Nat.le_succ j)
    have hconst_cont : Continuous (fun x : ℝ ↦ f (t j) • φ (r * x)) :=
      (continuous_const (y := f (t j))).smul hφ_r_cont
    refine (hconst_cont.intervalIntegrable (t j) (t (j + 1))).congr_ae ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
    have hnull : (volume : Measure ℝ) {t (j + 1)} = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hmem
    rw [uIoc_of_le hle] at hmem
    rw [hsN_eq j hj x ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ hx h)⟩]
  have hsN_int : IntervalIntegrable (fun x : ℝ ↦ sN x • φ (r * x)) volume 0 1 := by
    have hprefix : ∀ k ≤ N,
        IntervalIntegrable (fun x : ℝ ↦ sN x • φ (r * x)) volume (t 0) (t k) := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          exact (ih (Nat.le_of_succ_le hk)).trans (hsN_int_piece k (Finset.mem_range.mpr hk))
    simpa [ht0, htN] using hprefix N le_rfl
  let Φ : ℝ → E := periodicAntideriv φ
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ r⁻¹ • Φ (r * u)) (φ (r * x)) x := fun x ↦ by
    have h1 := hasDerivAt_comp_mul_left (hasDerivAt_periodicAntideriv hφ_cont (r * x))
    have h2 : HasDerivAt (fun u : ℝ ↦ r⁻¹ • Φ (r * u)) (r⁻¹ • r • φ (r * x)) x := h1.const_smul r⁻¹
    simpa [Φ, smul_smul, hr.ne'] using h2
  have hsN_piece_val : ∀ j ∈ Finset.range N,
      (∫ x in (t j)..(t (j + 1)), sN x • φ (r * x)) =
        f (t j) • (r⁻¹ • (Φ (r * t (j + 1)) - Φ (r * t j))) := by
    intro j hj
    have hle : t j ≤ t (j + 1) := ht_mono (Nat.le_succ j)
    have hcongr : (∫ x in (t j)..(t (j + 1)), sN x • φ (r * x)) =
        ∫ x in (t j)..(t (j + 1)), f (t j) • φ (r * x) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [hsN_eq j hj x hx]
    rw [hcongr, intervalIntegral.integral_smul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hΦ_deriv x)
        (hφ_r_cont.intervalIntegrable _ _)]
    simp [Φ, smul_sub]
  have hsN_sum : (∫ x in (0 : ℝ)..1, sN x • φ (r * x)) =
      r⁻¹ • ∑ j ∈ Finset.range N, f (t j) • (Φ (r * t (j + 1)) - Φ (r * t j)) := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := N)
      (f := fun x : ℝ ↦ sN x • φ (r * x)) (a := t) fun j hj ↦
        hsN_int_piece j (Finset.mem_range.mpr hj)
    rw [ht0, htN] at hsplit
    rw [← hsplit, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hsN_piece_val j hj, smul_comm]
  have hsN_bound : ‖∫ x in (0 : ℝ)..1, sN x • φ (r * x)‖ ≤ M_bound := by
    rw [hsN_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hN_pos)
    rw [Nat.succ_eq_add_one] at hn
    have habel := abel_summation_by_parts (fun j ↦ f (t j)) (fun j ↦ Φ (r * t j)) n
    have hΦ_bd : ∀ s : ℝ, ‖Φ s‖ ≤ 2 * B :=
      fun s ↦ norm_periodicAntideriv_le hφ_cont hφ_per hφ_int hB s
    have h_mono_j : ∀ j ∈ Finset.range n, 0 ≤ f (t (j + 1)) - f (t j) := fun j hj ↦ by
      have := Finset.mem_range.mp hj
      exact sub_nonneg.mpr (hf (ht_mem j (by omega)) (ht_mem (j + 1) (by omega))
        (ht_mono (Nat.le_succ j)))
    have han_mem : t n ∈ Icc (0 : ℝ) 1 := ht_mem n (by omega)
    have han_bd : |f (t n)| ≤ |f 1| + |f 0| := abs_le.mpr
      ⟨by linarith [hf (left_mem_Icc.mpr zero_le_one) han_mem han_mem.1, neg_abs_le (f 0),
          abs_nonneg (f 1)],
       by linarith [hf han_mem (right_mem_Icc.mpr zero_le_one) han_mem.2, le_abs_self (f 1),
          abs_nonneg (f 0)]⟩
    have han_sub_bd : f (t n) - f (t 0) ≤ f 1 - f 0 := by
      rw [ht0]; linarith [hf han_mem (right_mem_Icc.mpr zero_le_one) han_mem.2]
    have hsum_abs : ‖∑ j ∈ Finset.range N, f (t j) • (Φ (r * t (j + 1)) - Φ (r * t j))‖ ≤
        2 * (|f 1| + 2 * |f 0| + (f 1 - f 0)) * B := by
      rw [hn, habel]
      have htri : ‖f (t n) • Φ (r * t (n + 1)) - f (t 0) • Φ (r * t 0) -
          ∑ j ∈ Finset.range n, (f (t (j + 1)) - f (t j)) • Φ (r * t (j + 1))‖ ≤
          ‖f (t n) • Φ (r * t (n + 1))‖ + ‖f (t 0) • Φ (r * t 0)‖ +
          ∑ j ∈ Finset.range n, ‖(f (t (j + 1)) - f (t j)) • Φ (r * t (j + 1))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
      have hsum_terms : ∑ j ∈ Finset.range n, ‖(f (t (j + 1)) - f (t j)) • Φ (r * t (j + 1))‖ ≤
          (f (t n) - f (t 0)) * (2 * B) := calc
        ∑ j ∈ Finset.range n, ‖(f (t (j + 1)) - f (t j)) • Φ (r * t (j + 1))‖
            = ∑ j ∈ Finset.range n, (f (t (j + 1)) - f (t j)) * ‖Φ (r * t (j + 1))‖ :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h_mono_j j hj)]
        _ ≤ ∑ j ∈ Finset.range n, (f (t (j + 1)) - f (t j)) * (2 * B) :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hΦ_bd _) (h_mono_j j hj)
        _ = (f (t n) - f (t 0)) * (2 * B) := by
              rw [← Finset.sum_mul, Finset.sum_range_sub (fun j ↦ f (t j)) n]
      have ht1' : ‖f (t n) • Φ (r * t (n + 1))‖ ≤ (|f 1| + |f 0|) * (2 * B) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul han_bd (hΦ_bd _) (norm_nonneg _) (by positivity)
      have ht0' : ‖f (t 0) • Φ (r * t 0)‖ ≤ |f 0| * (2 * B) := by
        rw [norm_smul, Real.norm_eq_abs, ht0]
        exact mul_le_mul_of_nonneg_left (hΦ_bd _) (abs_nonneg _)
      have h2B : (f (t n) - f (t 0)) * (2 * B) ≤ (f 1 - f 0) * (2 * B) :=
        mul_le_mul_of_nonneg_right han_sub_bd (by positivity)
      linarith
    calc r⁻¹ * ‖∑ j ∈ Finset.range N, f (t j) • (Φ (r * t (j + 1)) - Φ (r * t j))‖
        ≤ r⁻¹ * (2 * (|f 1| + 2 * |f 0| + (f 1 - f 0)) * B) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hr.le)
      _ = M_bound := by dsimp [M_bound]; ring
  have herr_piece : ∀ j ∈ Finset.range N,
      ‖∫ x in (t j)..(t (j + 1)), (f x • φ (r * x) - sN x • φ (r * x))‖ ≤
        (f (t (j + 1)) - f (t j)) * B / (N : ℝ) := by
    intro j hj
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hle : t j ≤ t (j + 1) := ht_mono (Nat.le_succ j)
    have hcongr_int : (∫ x in (t j)..(t (j + 1)), (f x • φ (r * x) - sN x • φ (r * x))) =
        ∫ x in (t j)..(t (j + 1)), (f x - f (t j)) • φ (r * x) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [hsN_eq j hj x hx, sub_smul]
    rw [hcongr_int]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ ↦ (f x - f (t j)) • φ (r * x)) (a := t j) (b := t (j + 1))
      (C := (f (t (j + 1)) - f (t j)) * B) fun x hx ↦ by
        rw [uIoc_of_le hle] at hx
        have hx' := Ioc_subset_Icc_self hx
        have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨(ht_mem j hj_lt.le).1.trans hx'.1,
          hx'.2.trans (ht_mem (j + 1) hj_lt).2⟩
        have hlo : f (t j) ≤ f x := hf (ht_mem j hj_lt.le) hx_mem hx'.1
        have hhi : f x ≤ f (t (j + 1)) := hf hx_mem (ht_mem (j + 1) hj_lt) hx'.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo)]
        exact mul_le_mul (by linarith) (hB (r * x)) (norm_nonneg _)
          (sub_nonneg.mpr (hf (ht_mem j hj_lt.le) (ht_mem (j + 1) hj_lt) hle))
    have hlen : |t (j + 1) - t j| = (N : ℝ)⁻¹ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; dsimp [t]; push_cast
      field_simp [hN_cast_pos.ne']; ring
    rw [hlen] at hnorm; simpa [div_eq_mul_inv] using hnorm
  have herr_sum : ‖(∫ x in (0 : ℝ)..1, f x • φ (r * x)) -
      ∫ x in (0 : ℝ)..1, sN x • φ (r * x)‖ < ε := by
    rw [← intervalIntegral.integral_sub hfφ_int hsN_int]
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := N)
      (f := fun x : ℝ ↦ f x • φ (r * x) - sN x • φ (r * x)) (a := t) fun j hj ↦ by
        have hle : t j ≤ t (j + 1) := ht_mono (Nat.le_succ j)
        have hsub : uIcc (t j) (t (j + 1)) ⊆ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le hle, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc (ht_mem j (Nat.le_of_lt hj)).1 (ht_mem (j + 1) hj).2
        exact (hfφ_int.mono_set hsub).sub (hsN_int_piece j (Finset.mem_range.mpr hj))
    rw [ht0, htN] at hsplit; rw [← hsplit]
    calc ‖∑ j ∈ Finset.range N, ∫ x in (t j)..(t (j + 1)), _‖
        ≤ ∑ j ∈ Finset.range N, ‖∫ x in (t j)..(t (j + 1)), _‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, (f (t (j + 1)) - f (t j)) * B / (N : ℝ) :=
          Finset.sum_le_sum herr_piece
      _ = ((f 1 - f 0) * B) / (N : ℝ) := by
          simp_rw [← Finset.sum_div, ← Finset.sum_mul]
          rw [Finset.sum_range_sub (fun j ↦ f (t j)) N, ht0, htN]
      _ < ε := hN_eps
  linarith [norm_le_norm_sub_add (∫ x in (0 : ℝ)..1, f x • φ (r * x))
    (∫ x in (0 : ℝ)..1, sN x • φ (r * x))]

/-- Jordan decomposition on `[0, 1]` for any bounded-variation function `w`. -/
private lemma bv_jordan_decomposition {w : ℝ → ℝ} (hw_bv : BoundedVariationOn w (Icc (0 : ℝ) 1)) :
    let V : ℝ → ℝ := fun x ↦ (eVariationOn w (Icc (0 : ℝ) x)).toReal
    MonotoneOn V (Icc (0 : ℝ) 1) ∧ MonotoneOn (fun x ↦ V x - w x) (Icc (0 : ℝ) 1) := by
  intro V
  have hV_fin : ∀ x ∈ Icc (0 : ℝ) 1, eVariationOn w (Icc (0 : ℝ) x) ≠ ⊤ := fun x hx ↦
    ne_top_of_le_ne_top hw_bv (eVariationOn.mono w (fun _ hy ↦ ⟨hy.1, hy.2.trans hx.2⟩))
  refine ⟨fun _ _ _ hy hxy ↦
    ENNReal.toReal_mono (hV_fin _ hy) (eVariationOn.mono w (Icc_subset_Icc_right hxy)),
    fun x hx y hy hxy ↦ ?_⟩
  have hjoin := eVariationOn.Icc_add_Icc w (s := Icc (0 : ℝ) y) hx.1 hxy ⟨hx.1, hxy⟩
  have h1 : Icc (0 : ℝ) y ∩ Icc (0 : ℝ) x = Icc (0 : ℝ) x :=
    inter_eq_right.mpr (Icc_subset_Icc_right hxy)
  have h2 : Icc (0 : ℝ) y ∩ Icc x y = Icc x y :=
    inter_eq_right.mpr (Icc_subset_Icc_left hx.1)
  rw [h1, h2, inter_self] at hjoin
  have hxy_fin : eVariationOn w (Icc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top hw_bv (eVariationOn.mono w (Icc_subset_Icc hx.1 hy.2))
  have htoReal : V x + (eVariationOn w (Icc x y)).toReal = V y := by
    dsimp [V]; rw [← ENNReal.toReal_add (hV_fin x hx) hxy_fin, hjoin]
  have hed := ENNReal.toReal_mono hxy_fin
    (eVariationOn.edist_le w (right_mem_Icc.mpr hxy) (left_mem_Icc.mpr hxy))
  rw [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] at hed
  linarith [le_abs_self (w y - w x)]

/-- Any function of bounded variation on `[0, 1]` multiplied by a continuous function on `[0, 1]`
is interval-integrable on `[0, 1]` (via Jordan decomposition). -/
theorem intervalIntegrable_smul_of_bv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw_bv : BoundedVariationOn w (Icc (0 : ℝ) 1)) {ψ : ℝ → E}
    (hψ : ContinuousOn ψ (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun x : ℝ ↦ w x • ψ x) volume 0 1 := by
  let V : ℝ → ℝ := fun x ↦ (eVariationOn w (Icc (0 : ℝ) x)).toReal
  obtain ⟨hf1, hf2⟩ := bv_jordan_decomposition hw_bv
  have hψ' : ContinuousOn ψ (uIcc (0 : ℝ) 1) := by simpa [uIcc_of_le zero_le_one] using hψ
  have hi1 := (hf1.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
    (μ := volume).smul_continuousOn hψ'
  have hi2 := (hf2.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
    (μ := volume).smul_continuousOn hψ'
  have heq : (fun x : ℝ ↦ w x • ψ x) = fun x : ℝ ↦ V x • ψ x - (V x - w x) • ψ x := by
    ext x; rw [← sub_smul]; ring_nf
  rw [heq]; exact hi1.sub hi2

/-- **Bounded-variation oscillatory integral estimate** ($l = -1$ core estimate, for any Banach
space $E$): for any $w : \mathbb{R} \to \mathbb{R}$ of bounded variation on $[0, 1]$
(`BoundedVariationOn w (Icc 0 1)`), there exists $C_w > 0$ depending only on $w$ such that for all
Banach spaces $E$, continuous zero-mean $1$-periodic $\varphi : \mathbb{R} \to E$ bounded by $B$,
and $r > 0$,
$\left\|\int_0^1 w(x)\,\varphi(rx)\,\mathrm{d}x\right\| \le C_w \, B \, r^{-1}$. -/
theorem norm_integral_smul_rescaled_bv_le {w : ℝ → ℝ}
    (hw_bv : BoundedVariationOn w (Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {φ : ℝ → E} {B : ℝ},
      Continuous φ → Function.Periodic φ 1 → (∫ s in (0 : ℝ)..1, φ s) = 0 →
      (∀ s : ℝ, ‖φ s‖ ≤ B) → ∀ {r : ℝ}, 0 < r →
      ‖∫ x in (0 : ℝ)..1, w x • φ (r * x)‖ ≤ C * B * r⁻¹ := by
  let f₁ : ℝ → ℝ := fun x ↦ (eVariationOn w (Icc (0 : ℝ) x)).toReal
  let f₂ : ℝ → ℝ := fun x ↦ f₁ x - w x
  obtain ⟨hf₁_mono, hf₂_mono⟩ := bv_jordan_decomposition hw_bv
  let C1 : ℝ := 2 * (|f₁ 1| + 2 * |f₁ 0| + (f₁ 1 - f₁ 0))
  let C2 : ℝ := 2 * (|f₂ 1| + 2 * |f₂ 0| + (f₂ 1 - f₂ 0))
  refine ⟨C1 + C2 + 1, ?_, fun {E} _ _ _ {φ} {B} hφ_cont hφ_per hφ_int hB {r} hr ↦ ?_⟩
  · have := sub_nonneg.mpr
      (hf₁_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
    have := sub_nonneg.mpr
      (hf₂_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
    dsimp [C1, C2]; positivity
  · have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (φ 0)) (hB 0)
    have hφ_r_cont : Continuous (fun x : ℝ ↦ φ (r * x)) :=
      hφ_cont.comp (continuous_const.mul continuous_id)
    have hi1 := (hf₁_mono.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
      (μ := volume).smul_continuousOn hφ_r_cont.continuousOn
    have hi2 := (hf₂_mono.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
      (μ := volume).smul_continuousOn hφ_r_cont.continuousOn
    have hcongr : (∫ x in (0 : ℝ)..1, w x • φ (r * x)) =
        (∫ x in (0 : ℝ)..1, f₁ x • φ (r * x)) - ∫ x in (0 : ℝ)..1, f₂ x • φ (r * x) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [f₁, f₂]; rw [← sub_smul]; ring_nf
    have h1 := monotoneOn_integral_smul_rescaled_le hf₁_mono hφ_cont hφ_per hφ_int hB hr
    have h2 := monotoneOn_integral_smul_rescaled_le hf₂_mono hφ_cont hφ_per hφ_int hB hr
    rw [hcongr]
    calc ‖(∫ x in (0 : ℝ)..1, f₁ x • φ (r * x)) - ∫ x in (0 : ℝ)..1, f₂ x • φ (r * x)‖
        ≤ ‖∫ x in (0 : ℝ)..1, f₁ x • φ (r * x)‖ + ‖∫ x in (0 : ℝ)..1, f₂ x • φ (r * x)‖ :=
          norm_sub_le _ _
      _ ≤ C1 * B * r⁻¹ + C2 * B * r⁻¹ := add_le_add h1 h2
      _ = (C1 + C2) * B * r⁻¹ := by ring
      _ ≤ (C1 + C2 + 1) * B * r⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB_nonneg)
            (inv_nonneg.mpr hr.le)

end RescaledIntegrationByParts

/-! ### 3. Theorem 1 (Eq. (11)) and Concrete Windows -/

section TheoremOne

/-- Convergence order $p(l)$ from Theorem 1 (Section 2, Eq. (13)) for
a windowing function $w \in C^l(\mathbb{R}, \mathbb{R})$ ($l \in \mathbb{N}$):
$p(l) = l + 1$ when $l$ is even, and $p(l) = l + 2$ when $l$ is odd. -/
@[expose] def windowConvergenceOrder (l : ℕ) : ℕ :=
  if l % 2 = 0 then l + 1 else l + 2

/-- For every $l \in \mathbb{N}$, `windowConvergenceOrder l ≤ l + 2`. -/
theorem windowConvergenceOrder_le_add_two (l : ℕ) :
    windowConvergenceOrder l ≤ l + 2 := by
  dsimp [windowConvergenceOrder]
  split_ifs <;> omega

/-- Integer-indexed convergence order $p(l)$ from Theorem 1 (`main.tex` Eq. (13)) for
$-1 \le l \in \mathbb{Z}$: $p(-1) = 1$, $p(l) = l + 1$ for even $l \ge 0$, and $p(l) = l + 2$
for odd $l > 0$. -/
@[expose] def windowConvergenceOrderInt (l : ℤ) : ℕ :=
  if l < 0 then 1 else windowConvergenceOrder l.toNat

/-- Unified window regularity predicate for Theorem 1 (`-1 ≤ l : ℤ`):
for `0 ≤ l`, $w$ is a $C^l$ window that is piecewise $C^{l+2}$ on $[0, 1]$;
for `l = -1`, $w$ is a normalized window of bounded variation on $[0, 1]$ (including all
piecewise-$C^1$ windows via `PiecewiseContDiffOn.boundedVariationOn`). -/
@[expose] def IsPiecewiseWindowOrder (l : ℤ) (w : ℝ → ℝ) : Prop :=
  if 0 ≤ l then IsSmoothWindow l.toNat w ∧ PiecewiseContDiffOn (l.toNat + 2) w
  else l = -1 ∧ IsWindowFunction w ∧ BoundedVariationOn w (Icc (0 : ℝ) 1)

/-- Every normalized piecewise-$C^1$ window satisfies `IsPiecewiseWindowOrder (-1) w`. -/
theorem isPiecewiseWindowOrder_neg_one_of_piecewiseC1 {w : ℝ → ℝ}
    (hw : IsWindowFunction w) (hpw : PiecewiseContDiffOn 1 w) :
    IsPiecewiseWindowOrder (-1) w := by
  simp only [IsPiecewiseWindowOrder, show ¬(0 : ℤ) ≤ -1 by decide, ↓reduceIte]
  exact ⟨trivial, hw, hpw.boundedVariationOn⟩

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
    ext u; simp only [periodicZeroMean_def, J]; ring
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
  calc (M / T)⁻¹ = 2 * (2 * (M / T))⁻¹ := by ring
    _ ≤ 2 * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le_two

/-- **Theorem 1 ($l = -1$, bounded-variation window class)**:
for every normalized windowing function $w$ of bounded variation on $[0, 1]$, there exists $C_w > 0$
depending only on $w$ such that for all continuous $T$-periodic outputs $g$ bounded by
$\|h\|_\infty \le B$ and all $M \ge T > 0$,
$|J_w(\sigma, M) - J(\sigma)| \le C_w \, B \, k^{-1}$ with $k = \lceil M / T \rceil$. -/
theorem windowedAverage_sub_periodAverage_bv_le {w : ℝ → ℝ}
    (hw : IsWindowFunction w) (hw_bv : BoundedVariationOn w (Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ {g : ℝ → ℝ} {T B : ℝ},
      0 < T → Continuous g → Function.Periodic g T →
      (∀ s : ℝ, |periodRescaled g T s| ≤ B) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w g M - periodAverage g 0 T| ≤ C * B * ((k : ℝ)⁻¹) ^ 1 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_integral_smul_rescaled_bv_le hw_bv
  refine ⟨4 * C₀, by positivity, fun {g} {T} {B} hT hg_cont hg_per hB M hMT ↦ ?_⟩
  dsimp only
  let h : ℝ → ℝ := periodRescaled g T
  have hh_cont : Continuous h := hg_cont.comp (continuous_id.mul continuous_const)
  let φ : ℝ → ℝ := periodicZeroMean h
  have hφ_cont : Continuous φ := continuous_periodicZeroMean hh_cont
  have hφ_per : Function.Periodic φ 1 :=
    periodic_one_periodicZeroMean (periodic_one_periodRescaled hg_per)
  have hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0 :=
    integral_periodicZeroMean (hh_cont.intervalIntegrable 0 1)
  have hφ_bound : ∀ s : ℝ, ‖φ s‖ ≤ 2 * B := fun s ↦ by
    simpa [Real.norm_eq_abs] using abs_periodicZeroMean_le hB s
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hB 0)
  have hM : 0 < M := lt_of_lt_of_le hT hMT
  have hMT_pos : 0 < M / T := div_pos hM hT
  have h_prod_int : IntervalIntegrable (fun u : ℝ ↦ w u * h ((M / T) * u)) volume 0 1 := by
    simpa [smul_eq_mul] using intervalIntegrable_smul_of_bv hw_bv
      (hh_cont.comp (continuous_const.mul continuous_id)).continuousOn
  rw [windowedAverage_sub_periodAverage_eq w g hw hM hT h_prod_int]
  have h_osc := hC₀ hφ_cont hφ_per hφ_int hφ_bound hMT_pos
  obtain ⟨hr_le, _⟩ := inv_ratio_le_two_inv_ceil hT hMT
  calc |∫ x in (0 : ℝ)..1, w x * φ ((M / T) * x)|
      ≤ C₀ * (2 * B) * (M / T)⁻¹ := by simpa [Real.norm_eq_abs] using h_osc
    _ ≤ C₀ * (2 * B) * (2 * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
    _ = 4 * C₀ * B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1 := by ring

/-- **Theorem 1 ($l = -1$, general piecewise-$C^1$ window class)**:
for every normalized piecewise-$C^1$ windowing function $w$, $|J_w(\sigma, M) - J(\sigma)| \le
C_w B k^{-1}$ with a constant $C_w > 0$ depending only on $w$. -/
theorem windowedAverage_sub_periodAverage_piecewiseC1_le {w : ℝ → ℝ}
    (hw : IsWindowFunction w) (hpw : PiecewiseContDiffOn 1 w) :
    ∃ C > 0, ∀ {g : ℝ → ℝ} {T B : ℝ},
      0 < T → Continuous g → Function.Periodic g T →
      (∀ s : ℝ, |periodRescaled g T s| ≤ B) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w g M - periodAverage g 0 T| ≤ C * B * ((k : ℝ)⁻¹) ^ 1 :=
  windowedAverage_sub_periodAverage_bv_le hw hpw.boundedVariationOn

/-- Asymptotic `IsBigO` formulation of the $l = -1$ bounded-variation case of Theorem 1. -/
theorem windowedAverage_sub_periodAverage_bv_isBigO {w g : ℝ → ℝ} {T B : ℝ}
    (hw : IsWindowFunction w) (hw_bv : BoundedVariationOn w (Icc (0 : ℝ) 1))
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) :
    (fun M : ℝ ↦ windowedAverage w g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1) := by
  obtain ⟨C, _, hC⟩ := windowedAverage_sub_periodAverage_bv_le hw hw_bv
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_ge_atTop T |>.mono fun M hMT ↦ ?_⟩
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  have hrhs_nonneg : 0 ≤ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1 :=
    mul_nonneg hB_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) 1)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  simpa [mul_assoc] using hC hT hg_cont hg_per hB M hMT

/-- **Theorem 1 (Section 2, Eq. (11))**:
For any $C^l(\mathbb{R}, \mathbb{R})$ windowing function $w$ vanishing outside $(0, 1)$ that is
piecewise $C^{l+2}$ on $[0, 1]$ (`PiecewiseContDiffOn (l + 2) w`), there exists $C_w > 0$
depending only on $l$ and $w$ such that for all continuous $T$-periodic outputs
$g : \mathbb{R} \to \mathbb{R}$ bounded by $\|h\|_\infty \le B$ and all $M \ge T$, the windowed time
average $J_w(\sigma, M)$ converges to $J(\sigma)$ with explicit order
$p = \mathrm{windowConvergenceOrder}(l)$ in $k = \lceil M / T \rceil$:
$$|J_w(\sigma, M) - J(\sigma)| \le C_w \, B \, k^{-p} \qquad (\forall M \ge T).$$ -/
theorem windowedAverage_sub_periodAverage_le {l : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {g : ℝ → ℝ} {T B : ℝ},
      0 < T → Continuous g → Function.Periodic g T →
      (∀ s : ℝ, |periodRescaled g T s| ≤ B) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w g M - periodAverage g 0 T| ≤
          C * B * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_integral_smul_rescaled_piecewise_le
    (fun s hs ↦ hw.isWindowFunction.eq_zero_of_notMem_Ioo hs) hw.contDiff hpw
  refine ⟨2 * C₀ * 2 ^ (l + 2), by positivity, fun {g} {T} {B} hT hg_cont hg_per hB M hMT ↦ ?_⟩
  dsimp only
  let h : ℝ → ℝ := periodRescaled g T
  have hh_cont : Continuous h := hg_cont.comp (continuous_id.mul continuous_const)
  let φ : ℝ → ℝ := periodicZeroMean h
  have hφ_cont : Continuous φ := continuous_periodicZeroMean hh_cont
  have hφ_per : Function.Periodic φ 1 :=
    periodic_one_periodicZeroMean (periodic_one_periodRescaled hg_per)
  have hφ_int : (∫ s in (0 : ℝ)..1, φ s) = 0 :=
    integral_periodicZeroMean (hh_cont.intervalIntegrable 0 1)
  have hφ_bound : ∀ s : ℝ, ‖φ s‖ ≤ 2 * B := fun s ↦ by
    simpa [Real.norm_eq_abs] using abs_periodicZeroMean_le hB s
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hB 0)
  let k : ℕ := Nat.ceil (M / T)
  have hM : 0 < M := lt_of_lt_of_le hT hMT
  have hMT_pos : 0 < M / T := div_pos hM hT
  have h_prod_int : IntervalIntegrable (fun u : ℝ ↦ w u * h ((M / T) * u)) volume 0 1 :=
    (hw.contDiff.continuous.mul
      (hh_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [windowedAverage_sub_periodAverage_eq w g hw.isWindowFunction hM hT h_prod_int]
  have h_osc := hC₀ hφ_cont hφ_per hφ_int hφ_bound hMT_pos
  obtain ⟨hr_le, hk_one⟩ := inv_ratio_le_two_inv_ceil hT hMT
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_one
  have hk_inv_le_one : ((k : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk_one)
  have hpow1 : ((M / T)⁻¹) ^ (l + 2) ≤ (2 * (k : ℝ)⁻¹) ^ (l + 2) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hMT_pos.le) hr_le (l + 2)
  have hpow2 : ((k : ℝ)⁻¹) ^ (l + 2) ≤ ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hk_pos.le) hk_inv_le_one
      (windowConvergenceOrder_le_add_two l)
  calc |∫ x in (0 : ℝ)..1, w x * φ ((M / T) * x)|
      ≤ C₀ * (2 * B) * ((M / T)⁻¹) ^ (l + 2) := by simpa [Real.norm_eq_abs] using h_osc
    _ ≤ C₀ * (2 * B) * (2 * (k : ℝ)⁻¹) ^ (l + 2) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
    _ = (2 * C₀ * 2 ^ (l + 2)) * B * ((k : ℝ)⁻¹) ^ (l + 2) := by rw [mul_pow]; ring
    _ ≤ (2 * C₀ * 2 ^ (l + 2)) * B * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := by gcongr

/-- **Unified Theorem 1 for all integer differentiability orders `-1 ≤ l : ℤ`**:
combines the bounded-variation / piecewise-$C^1$ case (`l = -1`, $p = 1$) and the piecewise
$C^{l+2}$ smooth case (`l ≥ 0`, $p = \mathrm{windowConvergenceOrder}(l)$) in a single
statement with constant $C_w > 0$ independent of $g, T, B, M$. -/
theorem windowedAverage_sub_periodAverage_int_le {l : ℤ} {w : ℝ → ℝ}
    (hw : IsPiecewiseWindowOrder l w) :
    ∃ C > 0, ∀ {g : ℝ → ℝ} {T B : ℝ},
      0 < T → Continuous g → Function.Periodic g T →
      (∀ s : ℝ, |periodRescaled g T s| ≤ B) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w g M - periodAverage g 0 T| ≤
          C * B * ((k : ℝ)⁻¹) ^ (windowConvergenceOrderInt l) := by
  by_cases hl : 0 ≤ l
  · rw [IsPiecewiseWindowOrder, ite_eq_left_iff.mpr fun h ↦ absurd hl h] at hw
    have hnot : ¬ l < 0 := not_lt.mpr hl
    simpa [windowConvergenceOrderInt, hnot] using windowedAverage_sub_periodAverage_le hw.1 hw.2
  · rw [IsPiecewiseWindowOrder, ite_eq_right_iff.mpr fun h ↦ absurd h hl] at hw
    rcases hw with ⟨rfl, hw_win, hw_bv⟩
    simpa [windowConvergenceOrderInt] using windowedAverage_sub_periodAverage_bv_le hw_win hw_bv

/-- Asymptotic `IsBigO` formulation of Theorem 1 (Eq. (11)) as $M \to \infty$. -/
theorem windowedAverage_sub_periodAverage_isBigO {l : ℕ} {w g : ℝ → ℝ} {T B : ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w)
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) :
    (fun M : ℝ ↦ windowedAverage w g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder l)) := by
  obtain ⟨C, _, hC⟩ := windowedAverage_sub_periodAverage_le hw hpw
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_ge_atTop T |>.mono fun M hMT ↦ ?_⟩
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  have hrhs_nonneg : 0 ≤ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder l) :=
    mul_nonneg hB_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  simpa [mul_assoc] using hC hT hg_cont hg_per hB M hMT

/-- **Super-polynomial convergence of $C^\infty$ windows** (repaired $C^\infty$ clause of
Theorem 1): if $w \in C^\infty(\mathbb{R}, \mathbb{R})$ vanishes outside $(0, 1)$ with
$\int_0^1 w = 1$, then for **every** order $m \in \mathbb{N}$, there exists $C_{w,m} > 0$
depending only on $w, m$ such that for all $g, T, B$ and $M \ge T$,
$$|J_w(\sigma, M) - J(\sigma)| \le C_{w,m} \, B \, k^{-m} \qquad (\forall M \ge T).$$ -/
theorem windowedAverage_sub_periodAverage_superpolynomial {w : ℝ → ℝ}
    (hw_win : IsWindowFunction w) (hw_smooth : ContDiff ℝ ∞ w) (m : ℕ) :
    ∃ C > 0, ∀ {g : ℝ → ℝ} {T B : ℝ},
      0 < T → Continuous g → Function.Periodic g T →
      (∀ s : ℝ, |periodRescaled g T s| ≤ B) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w g M - periodAverage g 0 T| ≤ C * B * ((k : ℝ)⁻¹) ^ m := by
  have hw_m : IsSmoothWindow m w := ⟨hw_win, hw_smooth.of_le (by simp)⟩
  have hpw : PiecewiseContDiffOn (m + 2) w :=
    PiecewiseContDiffOn.of_contDiffOn (hw_smooth.of_le (by simp)).contDiffOn
  obtain ⟨C, hC_pos, hC⟩ := windowedAverage_sub_periodAverage_le hw_m hpw
  refine ⟨C, hC_pos, fun {g} {T} {B} hT hg_cont hg_per hB M hMT ↦ ?_⟩
  have hk_one : 1 ≤ Nat.ceil (M / T) := (inv_ratio_le_two_inv_ceil hT hMT).2
  have hk_inv_le_one : ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hk_one)
  have hm_le : m ≤ windowConvergenceOrder m := by
    dsimp [windowConvergenceOrder]; split_ifs <;> omega
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  have hpow : ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder m) ≤
      ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg _)) hk_inv_le_one hm_le
  exact (hC hT hg_cont hg_per hB M hMT).trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-! ### 4. Concrete Window Convergence Rates -/

private lemma intervalIntegral_nat_mul_of_periodic {g : ℝ → ℝ} {T : ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g T) (q : ℕ) :
    (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) = (q : ℝ) * ∫ t in (0 : ℝ)..T, g t := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : (∫ t in (0 : ℝ)..(((q + 1 : ℕ) : ℝ) * T), g t) =
        (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) +
          ∫ t in ((q : ℝ) * T)..((q : ℝ) * T + T), g t := by
      have h_eq : (((q + 1 : ℕ) : ℝ) * T) = (q : ℝ) * T + T := by push_cast; ring
      rw [h_eq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 ((q : ℝ) * T))
        (hg_cont.intervalIntegrable ((q : ℝ) * T) ((q : ℝ) * T + T))).symm
    have hshift : (∫ t in ((q : ℝ) * T)..((q : ℝ) * T + T), g t) = ∫ t in (0 : ℝ)..T, g t := by
      rw [hg_per.intervalIntegral_add_eq ((q : ℝ) * T) 0, zero_add]
    rw [hsplit, ih, hshift]; push_cast; ring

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
  have hq_le : (q : ℝ) * T ≤ M := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hM.le hT.le))
  have hM_lt : M < ((q : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (M / T))
  have hint_split : (∫ t in (0 : ℝ)..M, g t) =
      (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) + ∫ t in ((q : ℝ) * T)..M, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 ((q : ℝ) * T))
      (hg_cont.intervalIntegrable ((q : ℝ) * T) M)).symm
  have hint_per : (∫ t in (0 : ℝ)..((q : ℝ) * T), g t) = (q : ℝ) * ∫ t in (0 : ℝ)..T, g t :=
    intervalIntegral_nat_mul_of_periodic hg_cont hg_per q
  have hg_bound : ∀ t : ℝ, |g t - J| ≤ 2 * B := fun t ↦ by
    have ht_eq : periodRescaled g T (t / T) = g t := by
      rw [periodRescaled_def, div_mul_cancel₀ _ hT.ne']
    have hJ_eq : J = ∫ s in (0 : ℝ)..1, periodRescaled g T s := by
      rw [← periodAverage_eq_unit_integral g hT, periodAverage_def, zero_add]
    rw [← ht_eq, hJ_eq]; exact abs_periodicZeroMean_le hB (t / T)
  have hdiff_eq : M⁻¹ * (∫ t in (0 : ℝ)..M, g t) - J =
      M⁻¹ * ∫ t in ((q : ℝ) * T)..M, (g t - J) := by
    rw [hint_split, hint_per]
    have hint_J : (∫ _ in ((q : ℝ) * T)..M, J) = (M - (q : ℝ) * T) * J := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable ((q : ℝ) * T) M)
      intervalIntegrable_const, hint_J]
    have hJT : (q : ℝ) * (∫ t in (0 : ℝ)..T, g t) = (q : ℝ) * T * J := by
      calc (q : ℝ) * ∫ t in (0 : ℝ)..T, g t
          = (q : ℝ) * (T * T⁻¹) * ∫ t in (0 : ℝ)..T, g t := by rw [mul_inv_cancel₀ hT.ne', mul_one]
        _ = (q : ℝ) * T * J := by dsimp [J]; ring
    rw [hJT]; field_simp [hM.ne']; ring
  have hrem_le : |∫ t in ((q : ℝ) * T)..M, (g t - J)| ≤ T * (2 * B) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (q : ℝ) * T) (b := M)
      (C := 2 * B) (f := fun t ↦ g t - J) (fun t _ ↦ hg_bound t)
    have hB_nonneg : 0 ≤ 2 * B := by linarith [hB 0, abs_nonneg (periodRescaled g T 0)]
    have habs_len : |M - (q : ℝ) * T| ≤ T := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |∫ t in ((q : ℝ) * T)..M, (g t - J)|
        ≤ (2 * B) * |M - (q : ℝ) * T| := by simpa [Real.norm_eq_abs] using hnorm
      _ ≤ (2 * B) * T := mul_le_mul_of_nonneg_left habs_len hB_nonneg
      _ = T * (2 * B) := by ring
  obtain ⟨hr_le, _⟩ := inv_ratio_le_two_inv_ceil hT hMT
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  rw [hdiff_eq, abs_mul, abs_inv, abs_of_pos hM]
  calc M⁻¹ * |∫ t in ((q : ℝ) * T)..M, (g t - J)|
      ≤ M⁻¹ * (T * (2 * B)) := mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr hM.le)
    _ = (M / T)⁻¹ * (2 * B) := by rw [inv_div]; ring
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
      (PiecewiseContDiffOn.of_contDiffOn (contDiffOn_hannWindow_Icc 3)) hT hg_cont hg_per hB

/-- Concrete rate for the Hann-Square window $w_{\mathrm{hsq}} \in C^3(\mathbb{R})$
(`hannSquareWindow`): $p(3) = 5$, i.e., $\mathcal{O}(k^{-5})$ convergence as $M \to \infty$. -/
theorem windowedAverage_sub_periodAverage_hannSquareWindow_isBigO {g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) :
    (fun M : ℝ ↦ windowedAverage hannSquareWindow g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 5) := by
  simpa [windowConvergenceOrder] using
    windowedAverage_sub_periodAverage_isBigO isSmoothWindow_hannSquareWindow
      (PiecewiseContDiffOn.of_contDiffOn (contDiffOn_hannSquareWindow_Icc 5)) hT hg_cont hg_per hB

/-- Concrete super-polynomial rate for the Bump window $w_{\mathrm{bmp}} \in C^\infty(\mathbb{R})$
(`bumpWindow`): $p = \infty$, i.e., $\mathcal{O}(k^{-m})$ convergence for every order
$m \in \mathbb{N}$. -/
theorem windowedAverage_sub_periodAverage_bumpWindow_isBigO {g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hB : ∀ s : ℝ, |periodRescaled g T s| ≤ B) (m : ℕ) :
    (fun M : ℝ ↦ windowedAverage bumpWindow g M - periodAverage g 0 T) =O[atTop]
      (fun M : ℝ ↦ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m) := by
  obtain ⟨C, _, hC⟩ := windowedAverage_sub_periodAverage_superpolynomial
    (isSmoothWindow_bumpWindow 0).isWindowFunction contDiff_bumpWindow m
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_ge_atTop T |>.mono fun M hMT ↦ ?_⟩
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (periodRescaled g T 0)) (hB 0)
  have hrhs_nonneg : 0 ≤ B * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m :=
    mul_nonneg hB_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  simpa [mul_assoc] using hC hT hg_cont hg_per hB M hMT

end TheoremOne
end Papers.arxiv_2412_00604
