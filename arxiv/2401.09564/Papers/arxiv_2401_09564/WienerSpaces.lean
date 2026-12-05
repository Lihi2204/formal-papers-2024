module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alonso-Orán, Rafael
   Granero-Belinchón, "Well-posedness and decay for a nonlinear propagation wave model in
   atmospheric flows", arXiv:2401.09564, https://arxiv.org/abs/2401.09564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2401_09564.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fourier–Sine Series and Wiener-Like Spaces $\tilde{\mathcal{A}}^s(\Omega)$

This module formalizes Section 3 (`\label{sec:proof:thm2}`, `main.tex`:370–402) and Theorem 2
(`\label{thm2}`, `main.tex`:208–210) of Diego Alonso-Orán and Rafael Granero-Belinchón,
*Well-posedness and decay for a nonlinear propagation wave model in atmospheric flows*,
`arXiv:2401.09564v1`.

On the periodic channel domain $\Omega = \mathbb{T} \times (0, 1)$, functions satisfying horizontal
$2\pi$-periodicity and homogeneous Dirichlet boundary conditions at $y = 0, 1$ are represented by
the Fourier–sine series
$$u(x, y) = \sum_{n \in \mathbb{Z}} \sum_{m \ge 1} \hat{u}(n, m) e^{i n x} \sin(m \pi y),$$
and measured in the scale of Wiener-like Banach spaces
$$\tilde{\mathcal{A}}^s(\Omega) = \left\{ u : \|u\|_{\tilde{\mathcal{A}}^s} =
  \sum_{n \in \mathbb{Z}} \sum_{m \ge 1} (|n|^s + |m|^s) |\hat{u}(n, m)| < \infty \right\}.$$

## Main declarations

* `Papers.«arxiv-2401.09564».SineFourierMode`: the mode index lattice
  $\mathbb{Z} \times \mathbb{N}_+$.
* `Papers.«arxiv-2401.09564».sineFourierBasis`: the Fourier–sine basis mode
  $e^{i n x} \sin(m \pi y)$.
* `Papers.«arxiv-2401.09564».fourierSineSeries`: the Fourier–sine series synthesis operator.
* `Papers.«arxiv-2401.09564».wienerWeight`: the modal Wiener weight $|n|^s + m^s$.
* `Papers.«arxiv-2401.09564».MemWienerSpace`, `Papers.«arxiv-2401.09564».wienerNorm`:
  membership predicate and norm $\|\cdot\|_{\tilde{\mathcal{A}}^s}$ for the Wiener space
  $\tilde{\mathcal{A}}^s(\Omega)$.
* `Papers.«arxiv-2401.09564».wienerNorm_one_sq_le_zero_mul_two`: the Wiener space interpolation
  inequality $\|u\|_{\tilde{\mathcal{A}}^1}^2 \le \|u\|_{\tilde{\mathcal{A}}^0}
  \|u\|_{\tilde{\mathcal{A}}^2}$ (`main.tex`:395).
* `Papers.«arxiv-2401.09564».modalNonlocalT`: the modal multiplier $(n / m) \hat{u}(n, m)$ and its
  $\tilde{\mathcal{A}}^0 \leftarrow \tilde{\mathcal{A}}^1$ bound (`main.tex`:391).
* `Papers.«arxiv-2401.09564».wiener_evolution_step` and
  `Papers.«arxiv-2401.09564».wiener_global_dissipation_of_evol`: the a priori differential and
  integrated $\tilde{\mathcal{A}}^0 \cap L^1(0, \infty; \tilde{\mathcal{A}}^2)$ estimates of
  Theorem 2 (`\label{thm2}`, `main.tex`:208–210, 387–401).
-/

public section

namespace Papers.arxiv_2401_09564

open MeasureTheory Set Real intervalIntegral Topology BigOperators

/-! ### Fourier–Sine Basis Modes and Series Synthesis -/

/-- Mode index type $\mathbb{Z} \times \mathbb{N}_+$ for the Fourier–sine expansion on
$\Omega = \mathbb{T} \times (0, 1)$, representing $(n, m)$ with $n \in \mathbb{Z}$ and $m \ge 1$
(`main.tex`:375). -/
abbrev SineFourierMode : Type := ℤ × ℕ+

/-- The $(n, m)$ Fourier–sine basis function $e^{i n x} \sin(m \pi y)$ on the periodic strip
$\Omega = \mathbb{T} \times (0, 1)$ (`main.tex`:375). -/
noncomputable def sineFourierBasis (k : ℤ × ℕ+) (z : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ)) *
    (Real.sin ((k.2 : ℕ) * Real.pi * z.2) : ℂ)

theorem sineFourierBasis_def (k : ℤ × ℕ+) (z : ℝ × ℝ) :
    sineFourierBasis k z =
      Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ)) *
        (Real.sin ((k.2 : ℕ) * Real.pi * z.2) : ℂ) := by
  rfl

/-- Every Fourier–sine basis function has pointwise modulus at most $1$. -/
theorem norm_sineFourierBasis_le_one (k : ℤ × ℕ+) (z : ℝ × ℝ) :
    ‖sineFourierBasis k z‖ ≤ 1 := by
  rw [sineFourierBasis_def, norm_mul]
  have hexp :
      Complex.I * (k.1 : ℂ) * (z.1 : ℂ) = (((k.1 : ℝ) * z.1 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- Every Fourier–sine basis function is $2\pi$-periodic in the horizontal variable $x$. -/
theorem sineFourierBasis_xPeriodic (k : ℤ × ℕ+) (x y : ℝ) :
    sineFourierBasis k (x + 2 * Real.pi, y) = sineFourierBasis k (x, y) := by
  simp only [sineFourierBasis_def]
  congr 1
  have hsplit :
      Complex.I * (k.1 : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (k.1 : ℂ) * (x : ℂ) + (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every Fourier–sine basis function vanishes on the bottom boundary $y = 0$. -/
@[simp]
theorem sineFourierBasis_at_y_zero (k : ℤ × ℕ+) (x : ℝ) :
    sineFourierBasis k (x, 0) = 0 := by
  simp [sineFourierBasis_def]

/-- Every Fourier–sine basis function vanishes on the top boundary $y = 1$. -/
@[simp]
theorem sineFourierBasis_at_y_one (k : ℤ × ℕ+) (x : ℝ) :
    sineFourierBasis k (x, 1) = 0 := by
  rw [sineFourierBasis_def]
  simp [Real.sin_nat_mul_pi]

/-- Fourier–sine series synthesis on $\Omega = \mathbb{T} \times (0, 1)$ (`main.tex`:375):
$$u(x, y) = \sum_{n \in \mathbb{Z}} \sum_{m \ge 1} \hat{u}(n, m) e^{i n x} \sin(m \pi y).$$ -/
noncomputable def fourierSineSeries (uhat : ℤ × ℕ+ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ × ℕ+, uhat k * sineFourierBasis k z

theorem fourierSineSeries_def (uhat : ℤ × ℕ+ → ℂ) (z : ℝ × ℝ) :
    fourierSineSeries uhat z = ∑' k : ℤ × ℕ+, uhat k * sineFourierBasis k z := by
  rfl

@[simp]
theorem fourierSineSeries_zero (z : ℝ × ℝ) :
    fourierSineSeries (fun _ ↦ (0 : ℂ)) z = 0 := by
  simp [fourierSineSeries_def]

/-- The Fourier–sine series vanishes on the bottom boundary $y = 0$. -/
@[simp]
theorem fourierSineSeries_at_y_zero (uhat : ℤ × ℕ+ → ℂ) (x : ℝ) :
    fourierSineSeries uhat (x, 0) = 0 := by
  simp [fourierSineSeries_def]

/-- The Fourier–sine series vanishes on the top boundary $y = 1$. -/
@[simp]
theorem fourierSineSeries_at_y_one (uhat : ℤ × ℕ+ → ℂ) (x : ℝ) :
    fourierSineSeries uhat (x, 1) = 0 := by
  simp [fourierSineSeries_def]

/-- The Fourier–sine series is $2\pi$-periodic in the horizontal coordinate $x$. -/
theorem fourierSineSeries_xPeriodic (uhat : ℤ × ℕ+ → ℂ) (x y : ℝ) :
    fourierSineSeries uhat (x + 2 * Real.pi, y) = fourierSineSeries uhat (x, y) := by
  simp only [fourierSineSeries_def, sineFourierBasis_xPeriodic]

/-- The real part of any Fourier–sine series is $2\pi$-periodic in $x$. -/
theorem isXPeriodic_re_fourierSineSeries (uhat : ℤ × ℕ+ → ℂ) :
    IsXPeriodic (fun z ↦ (fourierSineSeries uhat z).re) := by
  rw [isXPeriodic_iff]
  intro x y
  rw [fourierSineSeries_xPeriodic]

/-- The real part of any Fourier–sine series satisfies the homogeneous Dirichlet boundary condition
on $\partial \Omega$. -/
theorem hasChannelDirichletBC_re_fourierSineSeries (uhat : ℤ × ℕ+ → ℂ) :
    HasChannelDirichletBC (fun z ↦ (fourierSineSeries uhat z).re) := by
  rw [hasChannelDirichletBC_iff]
  intro x
  simp

/-- Absolute summability of modal coefficients implies summability of the Fourier–sine series at
every point $z \in \mathbb{R} \times \mathbb{R}$. -/
theorem summable_fourierSineSeries_term {uhat : ℤ × ℕ+ → ℂ}
    (h : Summable fun k : ℤ × ℕ+ ↦ ‖uhat k‖) (z : ℝ × ℝ) :
    Summable fun k : ℤ × ℕ+ ↦ uhat k * sineFourierBasis k z := by
  refine Summable.of_norm_bounded h fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg (uhat k)) (norm_sineFourierBasis_le_one k z)

/-- Pointwise bound
$|\sum_{n, m} \hat{u}(n, m) e^{i n x} \sin(m \pi y)| \le \sum_{n, m} |\hat{u}(n, m)|$
for any absolutely summable Fourier–sine series. -/
theorem norm_fourierSineSeries_le_tsum_norm {uhat : ℤ × ℕ+ → ℂ}
    (h : Summable fun k : ℤ × ℕ+ ↦ ‖uhat k‖) (z : ℝ × ℝ) :
    ‖fourierSineSeries uhat z‖ ≤ ∑' k : ℤ × ℕ+, ‖uhat k‖ := by
  rw [fourierSineSeries_def]
  have hnorm : Summable fun k : ℤ × ℕ+ ↦ ‖uhat k * sineFourierBasis k z‖ := by
    refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_) h
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg (uhat k)) (norm_sineFourierBasis_le_one k z)
  calc
    ‖∑' k : ℤ × ℕ+, uhat k * sineFourierBasis k z‖ ≤
        ∑' k : ℤ × ℕ+, ‖uhat k * sineFourierBasis k z‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℤ × ℕ+, ‖uhat k‖ := by
      refine hnorm.tsum_le_tsum (fun k ↦ ?_) h
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg (uhat k)) (norm_sineFourierBasis_le_one k z)

/-! ### Wiener-Like Spaces $\tilde{\mathcal{A}}^s(\Omega)$ and Scale Embeddings -/

/-- The modal Wiener weight $w_s(n, m) = |n|^s + m^s$ for
$(n, m) \in \mathbb{Z} \times \mathbb{N}_+$ (`main.tex`:379). -/
noncomputable def wienerWeight (s : ℕ) (k : ℤ × ℕ+) : ℝ :=
  |(k.1 : ℝ)| ^ s + ((k.2 : ℕ) : ℝ) ^ s

theorem wienerWeight_def (s : ℕ) (k : ℤ × ℕ+) :
    wienerWeight s k = |(k.1 : ℝ)| ^ s + ((k.2 : ℕ) : ℝ) ^ s := by
  rfl

@[simp]
theorem wienerWeight_zero (k : ℤ × ℕ+) : wienerWeight 0 k = 2 := by
  rw [wienerWeight_def]
  norm_num

@[simp]
theorem wienerWeight_one (k : ℤ × ℕ+) :
    wienerWeight 1 k = |(k.1 : ℝ)| + ((k.2 : ℕ) : ℝ) := by
  rw [wienerWeight_def, pow_one, pow_one]

@[simp]
theorem wienerWeight_two (k : ℤ × ℕ+) :
    wienerWeight 2 k = (k.1 : ℝ) ^ 2 + ((k.2 : ℕ) : ℝ) ^ 2 := by
  rw [wienerWeight_def, sq_abs]

/-- Since $m \ge 1$ for every $k = (n, m) \in \mathbb{Z} \times \mathbb{N}_+$, we have
$1 \le m^s$ for all $s \in \mathbb{N}$. -/
theorem one_le_verticalMode_pow (s : ℕ) (k : ℤ × ℕ+) :
    (1 : ℝ) ≤ ((k.2 : ℕ) : ℝ) ^ s := by
  have hm : (1 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := by
    exact_mod_cast k.2.pos
  exact one_le_pow₀ hm

/-- Every modal Wiener weight satisfies $1 \le w_s(n, m)$. -/
theorem one_le_wienerWeight (s : ℕ) (k : ℤ × ℕ+) :
    1 ≤ wienerWeight s k := by
  rw [wienerWeight_def]
  have h1 : (0 : ℝ) ≤ |(k.1 : ℝ)| ^ s := by positivity
  have h2 : (1 : ℝ) ≤ ((k.2 : ℕ) : ℝ) ^ s := one_le_verticalMode_pow s k
  linarith

/-- For any nonzero horizontal mode $n \ne 0$, the Wiener weight satisfies $2 \le w_s(n, m)$. -/
theorem two_le_wienerWeight_of_ne_zero (s : ℕ) {k : ℤ × ℕ+} (hk : k.1 ≠ 0) :
    2 ≤ wienerWeight s k := by
  rw [wienerWeight_def]
  have hn : (1 : ℝ) ≤ |(k.1 : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k.1| := Int.one_le_abs hk
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|k.1| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hnp : (1 : ℝ) ≤ |(k.1 : ℝ)| ^ s := one_le_pow₀ hn
  have hmp : (1 : ℝ) ≤ ((k.2 : ℕ) : ℝ) ^ s := one_le_verticalMode_pow s k
  linarith

/-- Every modal Wiener weight is strictly positive. -/
theorem wienerWeight_pos (s : ℕ) (k : ℤ × ℕ+) :
    0 < wienerWeight s k :=
  lt_of_lt_of_le zero_lt_one (one_le_wienerWeight s k)

/-- Every modal Wiener weight is nonnegative. -/
theorem wienerWeight_nonneg (s : ℕ) (k : ℤ × ℕ+) :
    0 ≤ wienerWeight s k :=
  le_of_lt (wienerWeight_pos s k)

/-- Monotonicity of the modal Wiener weight $w_{s_1}(n, m) \le w_{s_2}(n, m)$ for
$1 \le s_1 \le s_2$. -/
theorem wienerWeight_mono {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) (k : ℤ × ℕ+) :
    wienerWeight s₁ k ≤ wienerWeight s₂ k := by
  rw [wienerWeight_def, wienerWeight_def]
  have hm : (1 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := by exact_mod_cast k.2.pos
  have hmp : ((k.2 : ℕ) : ℝ) ^ s₁ ≤ ((k.2 : ℕ) : ℝ) ^ s₂ :=
    pow_le_pow_right₀ hm hs
  have hnp : |(k.1 : ℝ)| ^ s₁ ≤ |(k.1 : ℝ)| ^ s₂ := by
    by_cases hk : k.1 = 0
    · have hs₁_ne : s₁ ≠ 0 := Nat.pos_iff_ne_zero.mp hs₁
      have hs₂_ne : s₂ ≠ 0 := Nat.pos_iff_ne_zero.mp (le_trans hs₁ hs)
      simp [hk, zero_pow hs₁_ne, zero_pow hs₂_ne]
    · have hn : (1 : ℝ) ≤ |(k.1 : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k.1| := Int.one_le_abs hk
        have h2 : ((1 : ℤ) : ℝ) ≤ ((|k.1| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs] using h2
      exact pow_le_pow_right₀ hn hs
  linarith

/-- Uniform domination $w_0(n, m) = 2 \le 2 w_s(n, m)$ for all $s \in \mathbb{N}$. -/
theorem wienerWeight_zero_le_two_mul (s : ℕ) (k : ℤ × ℕ+) :
    wienerWeight 0 k ≤ 2 * wienerWeight s k := by
  rw [wienerWeight_zero]
  have h := one_le_wienerWeight s k
  linarith

/-- Uniform scale bound $w_{s_1}(n, m) \le 2 w_{s_2}(n, m)$ for all $s_1 \le s_2$. -/
theorem wienerWeight_le_two_mul {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (k : ℤ × ℕ+) :
    wienerWeight s₁ k ≤ 2 * wienerWeight s₂ k := by
  rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁
  · exact wienerWeight_zero_le_two_mul s₂ k
  · have h1 := wienerWeight_mono hs₁ hs k
    have h2 := wienerWeight_nonneg s₂ k
    linarith

/-- Membership in the Wiener-like space $\tilde{\mathcal{A}}^s(\Omega)$ (`main.tex`:379):
$$\sum_{n \in \mathbb{Z}} \sum_{m \ge 1} (|n|^s + m^s) |\hat{u}(n, m)| < \infty.$$ -/
def MemWienerSpace (s : ℕ) (uhat : ℤ × ℕ+ → ℂ) : Prop :=
  Summable fun k : ℤ × ℕ+ ↦ wienerWeight s k * ‖uhat k‖

theorem memWienerSpace_def (s : ℕ) (uhat : ℤ × ℕ+ → ℂ) :
    MemWienerSpace s uhat = Summable fun k : ℤ × ℕ+ ↦ wienerWeight s k * ‖uhat k‖ := by
  rfl

@[simp]
theorem memWienerSpace_iff {s : ℕ} {uhat : ℤ × ℕ+ → ℂ} :
    MemWienerSpace s uhat ↔ Summable fun k : ℤ × ℕ+ ↦ wienerWeight s k * ‖uhat k‖ := by
  rfl

theorem memWienerSpace_zero_fn (s : ℕ) :
    MemWienerSpace s (fun _ ↦ (0 : ℂ)) := by
  rw [memWienerSpace_iff]
  simp

/-- The norm $\|u\|_{\tilde{\mathcal{A}}^s}$ on the Wiener-like space
$\tilde{\mathcal{A}}^s(\Omega)$ (`main.tex`:379):
$$\|u\|_{\tilde{\mathcal{A}}^s} = \sum_{n \in \mathbb{Z}} \sum_{m \ge 1}
  (|n|^s + m^s) |\hat{u}(n, m)|.$$ -/
noncomputable def wienerNorm (s : ℕ) (uhat : ℤ × ℕ+ → ℂ) : ℝ :=
  ∑' k : ℤ × ℕ+, wienerWeight s k * ‖uhat k‖

theorem wienerNorm_def (s : ℕ) (uhat : ℤ × ℕ+ → ℂ) :
    wienerNorm s uhat = ∑' k : ℤ × ℕ+, wienerWeight s k * ‖uhat k‖ := by
  rfl

@[simp]
theorem wienerNorm_zero_fn (s : ℕ) :
    wienerNorm s (fun _ ↦ (0 : ℂ)) = 0 := by
  simp [wienerNorm_def]

/-- The Wiener norm $\|\hat{u}\|_{\tilde{\mathcal{A}}^s}$ is always nonnegative. -/
theorem wienerNorm_nonneg (s : ℕ) (uhat : ℤ × ℕ+ → ℂ) :
    0 ≤ wienerNorm s uhat := by
  rw [wienerNorm_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (wienerWeight_nonneg s k) (norm_nonneg (uhat k))

/-- Scale inclusion $\tilde{\mathcal{A}}^{s_2}(\Omega) \subset \tilde{\mathcal{A}}^{s_1}(\Omega)$
whenever $s_1 \le s_2$ (`main.tex`:383–385). -/
theorem MemWienerSpace.mono {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {uhat : ℤ × ℕ+ → ℂ}
    (h : MemWienerSpace s₂ uhat) :
    MemWienerSpace s₁ uhat := by
  rw [memWienerSpace_iff] at h ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (wienerWeight_nonneg s₁ k) (norm_nonneg (uhat k)))
    (fun k ↦ ?_) (h.mul_left 2)
  calc
    wienerWeight s₁ k * ‖uhat k‖ ≤ (2 * wienerWeight s₂ k) * ‖uhat k‖ :=
      mul_le_mul_of_nonneg_right (wienerWeight_le_two_mul hs k) (norm_nonneg (uhat k))
    _ = 2 * (wienerWeight s₂ k * ‖uhat k‖) := by ring

/-- Every element of $\tilde{\mathcal{A}}^s(\Omega)$ has absolutely summable Fourier–sine
coefficients. -/
theorem MemWienerSpace.summable_norm {s : ℕ} {uhat : ℤ × ℕ+ → ℂ}
    (h : MemWienerSpace s uhat) :
    Summable fun k : ℤ × ℕ+ ↦ ‖uhat k‖ := by
  rw [memWienerSpace_iff] at h
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (uhat k)) (fun k ↦ ?_) h
  simpa using mul_le_mul_of_nonneg_right (one_le_wienerWeight s k) (norm_nonneg (uhat k))

/-- Norm monotonicity $\|\hat{u}\|_{\tilde{\mathcal{A}}^{s_1}} \le
\|\hat{u}\|_{\tilde{\mathcal{A}}^{s_2}}$ for $1 \le s_1 \le s_2$. -/
theorem wienerNorm_le_of_One_le {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂)
    {uhat : ℤ × ℕ+ → ℂ} (h : MemWienerSpace s₂ uhat) :
    wienerNorm s₁ uhat ≤ wienerNorm s₂ uhat := by
  have h1 : MemWienerSpace s₁ uhat := h.mono hs
  rw [memWienerSpace_iff] at h h1
  rw [wienerNorm_def, wienerNorm_def]
  exact h1.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (wienerWeight_mono hs₁ hs k) (norm_nonneg (uhat k))) h

/-- In particular, $\|\hat{u}\|_{\tilde{\mathcal{A}}^1} \le \|\hat{u}\|_{\tilde{\mathcal{A}}^2}$
for every $\hat{u} \in \tilde{\mathcal{A}}^2(\Omega)$. -/
theorem wienerNorm_one_le_two {uhat : ℤ × ℕ+ → ℂ} (h : MemWienerSpace 2 uhat) :
    wienerNorm 1 uhat ≤ wienerNorm 2 uhat :=
  wienerNorm_le_of_One_le le_rfl (by decide) h

/-- Scale bound $\|\hat{u}\|_{\tilde{\mathcal{A}}^0} \le 2 \|\hat{u}\|_{\tilde{\mathcal{A}}^s}$
for all $s \in \mathbb{N}$. -/
theorem wienerNorm_zero_le_two_mul {s : ℕ} {uhat : ℤ × ℕ+ → ℂ}
    (h : MemWienerSpace s uhat) :
    wienerNorm 0 uhat ≤ 2 * wienerNorm s uhat := by
  have h0 : MemWienerSpace 0 uhat := h.mono (Nat.zero_le s)
  rw [memWienerSpace_iff] at h h0
  rw [wienerNorm_def, wienerNorm_def, ← h.tsum_mul_left 2]
  refine h0.tsum_le_tsum (fun k ↦ ?_) (h.mul_left 2)
  calc
    wienerWeight 0 k * ‖uhat k‖ ≤ (2 * wienerWeight s k) * ‖uhat k‖ :=
      mul_le_mul_of_nonneg_right (wienerWeight_zero_le_two_mul s k) (norm_nonneg (uhat k))
    _ = 2 * (wienerWeight s k * ‖uhat k‖) := by ring

/-- Exact identity $\|\hat{u}\|_{\tilde{\mathcal{A}}^0} = 2 \sum_{n, m} |\hat{u}(n, m)|$. -/
theorem wienerNorm_zero_eq_two_mul_tsum {uhat : ℤ × ℕ+ → ℂ} :
    wienerNorm 0 uhat = 2 * ∑' k : ℤ × ℕ+, ‖uhat k‖ := by
  simp only [wienerNorm_def, wienerWeight_zero, tsum_mul_left]

/-- Sharp $L^\infty / C^0$ embedding bound (`main.tex`:383):
$$|u(x, y)| \le \frac{1}{2} \|\hat{u}\|_{\tilde{\mathcal{A}}^0} \le
  \|\hat{u}\|_{\tilde{\mathcal{A}}^0}.$$ -/
theorem norm_fourierSineSeries_le_half_wienerNorm_zero {uhat : ℤ × ℕ+ → ℂ}
    (h : MemWienerSpace 0 uhat) (z : ℝ × ℝ) :
    ‖fourierSineSeries uhat z‖ ≤ (1 / 2 : ℝ) * wienerNorm 0 uhat := by
  have hsum : Summable fun k : ℤ × ℕ+ ↦ ‖uhat k‖ := h.summable_norm
  have hbound := norm_fourierSineSeries_le_tsum_norm hsum z
  rw [wienerNorm_zero_eq_two_mul_tsum]
  linarith

/-- Embedding bound $\|u\|_{L^\infty} \le \|\hat{u}\|_{\tilde{\mathcal{A}}^0}$ (`main.tex`:383). -/
theorem norm_fourierSineSeries_le_wienerNorm_zero {uhat : ℤ × ℕ+ → ℂ}
    (h : MemWienerSpace 0 uhat) (z : ℝ × ℝ) :
    ‖fourierSineSeries uhat z‖ ≤ wienerNorm 0 uhat := by
  have hhalf := norm_fourierSineSeries_le_half_wienerNorm_zero h z
  have hnonneg := wienerNorm_nonneg 0 uhat
  linarith

/-! ### Wiener Space Interpolation Inequality and Nonlocal Multiplier Bounds -/

/-- Pointwise modal weight interpolation:
$$w_1(n, m)^2 = (|n| + m)^2 \le 2 (|n|^2 + m^2) = w_0(n, m) w_2(n, m).$$ -/
theorem wienerWeight_one_sq_le (k : ℤ × ℕ+) :
    wienerWeight 1 k ^ 2 ≤ wienerWeight 0 k * wienerWeight 2 k := by
  rw [wienerWeight_zero, wienerWeight_one, wienerWeight_two]
  have hsq : 0 ≤ (|(k.1 : ℝ)| - ((k.2 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
  have habs : |(k.1 : ℝ)| ^ 2 = (k.1 : ℝ) ^ 2 := sq_abs (k.1 : ℝ)
  nlinarith

/-- Elementary algebraic step for Cauchy–Schwarz on non-negative triples: if
$S_1^2 \le S_0 S_2$ and $u_1^2 \le u_0 u_2$ with $S_i, u_i \ge 0$, then
$(S_1 + u_1)^2 \le (S_0 + u_0)(S_2 + u_2)$. -/
private theorem cauchy_schwarz_add_step {S₀ S₁ S₂ u₀ u₁ u₂ : ℝ}
    (hS₀ : 0 ≤ S₀) (hS₂ : 0 ≤ S₂) (hu₀ : 0 ≤ u₀) (hu₂ : 0 ≤ u₂)
    (hS : S₁ ^ 2 ≤ S₀ * S₂) (hu : u₁ ^ 2 ≤ u₀ * u₂) :
    (S₁ + u₁) ^ 2 ≤ (S₀ + u₀) * (S₂ + u₂) := by
  have hprod : S₁ ^ 2 * u₁ ^ 2 ≤ (S₀ * S₂) * (u₀ * u₂) :=
    mul_le_mul hS hu (sq_nonneg u₁) (mul_nonneg hS₀ hS₂)
  have hdiff : 0 ≤ (S₀ * u₂ - u₀ * S₂) ^ 2 := sq_nonneg _
  have hsq : (2 * S₁ * u₁) ^ 2 ≤ (S₀ * u₂ + u₀ * S₂) ^ 2 := by
    calc
      (2 * S₁ * u₁) ^ 2 = 4 * (S₁ ^ 2 * u₁ ^ 2) := by ring
      _ ≤ 4 * ((S₀ * S₂) * (u₀ * u₂)) := by linarith
      _ ≤ (S₀ * u₂ + u₀ * S₂) ^ 2 := by linarith
  have hcross : 2 * S₁ * u₁ ≤ S₀ * u₂ + u₀ * S₂ :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  linarith

/-- Finite-sum Wiener interpolation inequality on any finite mode subset
$F \subset \mathbb{Z} \times \mathbb{N}_+$. -/
theorem finset_wienerNorm_one_sq_le (F : Finset (ℤ × ℕ+)) (uhat : ℤ × ℕ+ → ℂ) :
    (∑ k ∈ F, wienerWeight 1 k * ‖uhat k‖) ^ 2 ≤
      (∑ k ∈ F, wienerWeight 0 k * ‖uhat k‖) *
        (∑ k ∈ F, wienerWeight 2 k * ‖uhat k‖) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hS₀ : 0 ≤ ∑ k ∈ s, wienerWeight 0 k * ‖uhat k‖ :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (wienerWeight_nonneg 0 k) (norm_nonneg (uhat k))
    have hS₂ : 0 ≤ ∑ k ∈ s, wienerWeight 2 k * ‖uhat k‖ :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (wienerWeight_nonneg 2 k) (norm_nonneg (uhat k))
    have hu₀ : 0 ≤ wienerWeight 0 x * ‖uhat x‖ :=
      mul_nonneg (wienerWeight_nonneg 0 x) (norm_nonneg (uhat x))
    have hu₂ : 0 ≤ wienerWeight 2 x * ‖uhat x‖ :=
      mul_nonneg (wienerWeight_nonneg 2 x) (norm_nonneg (uhat x))
    have hux :
        (wienerWeight 1 x * ‖uhat x‖) ^ 2 ≤
          (wienerWeight 0 x * ‖uhat x‖) * (wienerWeight 2 x * ‖uhat x‖) := by
      calc
        (wienerWeight 1 x * ‖uhat x‖) ^ 2 = wienerWeight 1 x ^ 2 * ‖uhat x‖ ^ 2 := by ring
        _ ≤ (wienerWeight 0 x * wienerWeight 2 x) * ‖uhat x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (wienerWeight_one_sq_le x) (sq_nonneg ‖uhat x‖)
        _ = (wienerWeight 0 x * ‖uhat x‖) * (wienerWeight 2 x * ‖uhat x‖) := by ring
    exact cauchy_schwarz_add_step hu₀ hu₂ hS₀ hS₂ hux ih

/-- **Wiener space interpolation inequality** (`main.tex`:395):
$$\|u\|_{\tilde{\mathcal{A}}^1}^2 \le \|u\|_{\tilde{\mathcal{A}}^0} \|u\|_{\tilde{\mathcal{A}}^2}$$
for all $\hat{u} \in \tilde{\mathcal{A}}^2(\Omega)$. -/
theorem wienerNorm_one_sq_le_zero_mul_two {uhat : ℤ × ℕ+ → ℂ}
    (h2 : MemWienerSpace 2 uhat) :
    wienerNorm 1 uhat ^ 2 ≤ wienerNorm 0 uhat * wienerNorm 2 uhat := by
  have h0 : MemWienerSpace 0 uhat := h2.mono (by decide)
  have h1 : MemWienerSpace 1 uhat := h2.mono (by decide)
  rw [memWienerSpace_iff] at h0 h1 h2
  have hprod_nonneg : 0 ≤ wienerNorm 0 uhat * wienerNorm 2 uhat :=
    mul_nonneg (wienerNorm_nonneg 0 uhat) (wienerNorm_nonneg 2 uhat)
  have h_le_sqrt :
      wienerNorm 1 uhat ≤ Real.sqrt (wienerNorm 0 uhat * wienerNorm 2 uhat) := by
    rw [wienerNorm_def]
    refine h1.tsum_le_of_sum_le fun F ↦ ?_
    have hF0 :
        ∑ k ∈ F, wienerWeight 0 k * ‖uhat k‖ ≤ wienerNorm 0 uhat := by
      rw [wienerNorm_def]
      exact h0.sum_le_tsum F fun k _ ↦ mul_nonneg (wienerWeight_nonneg 0 k) (norm_nonneg (uhat k))
    have hF2 :
        ∑ k ∈ F, wienerWeight 2 k * ‖uhat k‖ ≤ wienerNorm 2 uhat := by
      rw [wienerNorm_def]
      exact h2.sum_le_tsum F fun k _ ↦ mul_nonneg (wienerWeight_nonneg 2 k) (norm_nonneg (uhat k))
    have hF_sq :
        (∑ k ∈ F, wienerWeight 1 k * ‖uhat k‖) ^ 2 ≤
          wienerNorm 0 uhat * wienerNorm 2 uhat := by
      refine le_trans (finset_wienerNorm_one_sq_le F uhat) ?_
      exact mul_le_mul hF0 hF2
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (wienerWeight_nonneg 2 k) (norm_nonneg (uhat k)))
        (wienerNorm_nonneg 0 uhat)
    exact Real.le_sqrt_of_sq_le hF_sq
  have h_sq :
      wienerNorm 1 uhat ^ 2 ≤ (Real.sqrt (wienerNorm 0 uhat * wienerNorm 2 uhat)) ^ 2 :=
    pow_le_pow_left₀ (wienerNorm_nonneg 1 uhat) h_le_sqrt 2
  rwa [Real.sq_sqrt hprod_nonneg] at h_sq

/-- The diagonal modal multiplier $(\widehat{Tu})(n, m) = \frac{n}{m} \hat{u}(n, m)$ introduced in
Section 3 (`main.tex`:391; see `README.md#formalization-notes` and
`Papers/arxiv-2401.09564/Counterexamples.lean` for the exact cosine vs. sine action of $T$). -/
noncomputable def modalNonlocalT (uhat : ℤ × ℕ+ → ℂ) (k : ℤ × ℕ+) : ℂ :=
  (((k.1 : ℝ) / (k.2 : ℕ) : ℝ) : ℂ) * uhat k

theorem modalNonlocalT_def (uhat : ℤ × ℕ+ → ℂ) (k : ℤ × ℕ+) :
    modalNonlocalT uhat k = (((k.1 : ℝ) / (k.2 : ℕ) : ℝ) : ℂ) * uhat k := by
  rfl

/-- Pointwise mode bound
$|(\widehat{Tu})(n, m)| \le |n| |\hat{u}(n, m)| \le w_1(n, m) |\hat{u}(n, m)|$
since $m \ge 1$. -/
theorem norm_modalNonlocalT_le_wienerWeight_one (uhat : ℤ × ℕ+ → ℂ) (k : ℤ × ℕ+) :
    ‖modalNonlocalT uhat k‖ ≤ wienerWeight 1 k * ‖uhat k‖ := by
  rw [modalNonlocalT_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hm_pos : (0 : ℝ) < ((k.2 : ℕ) : ℝ) := by exact_mod_cast k.2.pos
  have hm_ge_one : (1 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := by exact_mod_cast k.2.pos
  rw [abs_of_pos hm_pos]
  have hdiv : |(k.1 : ℝ)| / ((k.2 : ℕ) : ℝ) ≤ |(k.1 : ℝ)| :=
    div_le_self (abs_nonneg (k.1 : ℝ)) hm_ge_one
  have hw : |(k.1 : ℝ)| ≤ wienerWeight 1 k := by
    rw [wienerWeight_one]
    linarith
  exact mul_le_mul_of_nonneg_right (le_trans hdiv hw) (norm_nonneg (uhat k))

/-- If $\hat{u} \in \tilde{\mathcal{A}}^1(\Omega)$, then the modal multiplier $\widehat{Tu}$
belongs to $\tilde{\mathcal{A}}^0(\Omega)$ (`main.tex`:387–391). -/
theorem MemWienerSpace.modalNonlocalT {uhat : ℤ × ℕ+ → ℂ}
    (h1 : MemWienerSpace 1 uhat) :
    MemWienerSpace 0 (modalNonlocalT uhat) := by
  rw [memWienerSpace_iff] at h1 ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (wienerWeight_nonneg 0 k) (norm_nonneg _))
    (fun k ↦ ?_) (h1.mul_left 2)
  rw [wienerWeight_zero]
  exact mul_le_mul_of_nonneg_left (norm_modalNonlocalT_le_wienerWeight_one uhat k) (by positivity)

/-- Modal multiplier bound $\|\widehat{Tu}\|_{\tilde{\mathcal{A}}^0} \le
2 \|\hat{u}\|_{\tilde{\mathcal{A}}^1}$ (and $\sum_{n, m} |\widehat{Tu}(n, m)| \le
\|\hat{u}\|_{\tilde{\mathcal{A}}^1}$) (`main.tex`:387–391). -/
theorem wienerNorm_zero_modalNonlocalT_le_wienerNorm_one {uhat : ℤ × ℕ+ → ℂ}
    (h1 : MemWienerSpace 1 uhat) :
    wienerNorm 0 (modalNonlocalT uhat) ≤ 2 * wienerNorm 1 uhat := by
  have hT : MemWienerSpace 0 (modalNonlocalT uhat) := h1.modalNonlocalT
  rw [memWienerSpace_iff] at h1 hT
  rw [wienerNorm_def, wienerNorm_def, ← h1.tsum_mul_left 2]
  refine hT.tsum_le_tsum (fun k ↦ ?_) (h1.mul_left 2)
  rw [wienerWeight_zero]
  exact mul_le_mul_of_nonneg_left (norm_modalNonlocalT_le_wienerWeight_one uhat k) (by positivity)

/-- Direct $\ell^1$ bound $\sum_{n, m} |\frac{n}{m} \hat{u}(n, m)| \le
\|\hat{u}\|_{\tilde{\mathcal{A}}^1}$ (`main.tex`:387–391). -/
theorem tsum_norm_modalNonlocalT_le_wienerNorm_one {uhat : ℤ × ℕ+ → ℂ}
    (h1 : MemWienerSpace 1 uhat) :
    (∑' k : ℤ × ℕ+, ‖modalNonlocalT uhat k‖) ≤ wienerNorm 1 uhat := by
  have hbound := wienerNorm_zero_modalNonlocalT_le_wienerNorm_one h1
  rw [wienerNorm_zero_eq_two_mul_tsum] at hbound
  linarith

/-! ### Evolution and Global Dissipation Bounds in Wiener Spaces -/

/-- Nonlinear-to-dissipative Wiener interpolation bound (`main.tex`:387–399):
$$\|\hat{u}\|_{\tilde{\mathcal{A}}^0} \|\hat{u}\|_{\tilde{\mathcal{A}}^1} +
  \|\hat{u}\|_{\tilde{\mathcal{A}}^1}^2 \le
  2 \|\hat{u}\|_{\tilde{\mathcal{A}}^0} \|\hat{u}\|_{\tilde{\mathcal{A}}^2}.$$ -/
theorem wiener_nonlinear_term_le_two_zero_mul_two {uhat : ℤ × ℕ+ → ℂ}
    (h2 : MemWienerSpace 2 uhat) :
    wienerNorm 0 uhat * wienerNorm 1 uhat + wienerNorm 1 uhat ^ 2 ≤
      2 * wienerNorm 0 uhat * wienerNorm 2 uhat := by
  have h12 : wienerNorm 1 uhat ≤ wienerNorm 2 uhat := wienerNorm_one_le_two h2
  have h01 : wienerNorm 0 uhat * wienerNorm 1 uhat ≤ wienerNorm 0 uhat * wienerNorm 2 uhat :=
    mul_le_mul_of_nonneg_left h12 (wienerNorm_nonneg 0 uhat)
  have hinterp : wienerNorm 1 uhat ^ 2 ≤ wienerNorm 0 uhat * wienerNorm 2 uhat :=
    wienerNorm_one_sq_le_zero_mul_two h2
  linarith

/-- **Wiener evolution inequality** (`main.tex`:387–399): if the time derivative of the
$\tilde{\mathcal{A}}^0$ norm satisfies
$$\frac{d}{dt} \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0} \le
  \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0} \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^1} +
  \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^1}^2 - \mu \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^2},$$
then interpolation yields
$$\frac{d}{dt} \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0} \le
  2 \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0} \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^2} -
  \mu \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^2} =
  \left(2 \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0} - \mu\right)
  \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^2}.$$ -/
theorem wiener_evolution_step {uhat : ℝ → ℤ × ℕ+ → ℂ} {μ : ℝ} {t : ℝ}
    (h2 : MemWienerSpace 2 (uhat t))
    (hevol :
      deriv (fun s ↦ wienerNorm 0 (uhat s)) t ≤
        wienerNorm 0 (uhat t) * wienerNorm 1 (uhat t) +
          wienerNorm 1 (uhat t) ^ 2 - μ * wienerNorm 2 (uhat t)) :
    deriv (fun s ↦ wienerNorm 0 (uhat s)) t ≤
      (2 * wienerNorm 0 (uhat t) - μ) * wienerNorm 2 (uhat t) := by
  have hnl := wiener_nonlinear_term_le_two_zero_mul_two h2
  linarith

/-- Reverse triangle inequality for the $\tilde{\mathcal{A}}^0(\Omega)$ norm:
$|\|\hat{u}\|_{\tilde{\mathcal{A}}^0} - \|\hat{v}\|_{\tilde{\mathcal{A}}^0}| \le
\|\hat{u} - \hat{v}\|_{\tilde{\mathcal{A}}^0}$. -/
theorem abs_wienerNorm_zero_sub_le {uhat vhat : ℤ × ℕ+ → ℂ}
    (hu : MemWienerSpace 0 uhat) (hv : MemWienerSpace 0 vhat) :
    |wienerNorm 0 uhat - wienerNorm 0 vhat| ≤ wienerNorm 0 (fun k ↦ uhat k - vhat k) := by
  have hsub : MemWienerSpace 0 (fun k ↦ uhat k - vhat k) := by
    rw [memWienerSpace_iff] at hu hv ⊢
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (wienerWeight_nonneg 0 k) (norm_nonneg _))
      (fun k ↦ ?_) (hu.add hv)
    calc
      wienerWeight 0 k * ‖uhat k - vhat k‖
        ≤ wienerWeight 0 k * (‖uhat k‖ + ‖vhat k‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le (uhat k) (vhat k)) (wienerWeight_nonneg 0 k)
      _ = wienerWeight 0 k * ‖uhat k‖ + wienerWeight 0 k * ‖vhat k‖ := by ring
  rw [memWienerSpace_iff] at hu hv hsub
  have habs_sum : Summable fun k : ℤ × ℕ+ ↦ ‖wienerWeight 0 k * ‖uhat k‖ -
      wienerWeight 0 k * ‖vhat k‖‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsub
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (wienerWeight_nonneg 0 k)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (uhat k) (vhat k))
      (wienerWeight_nonneg 0 k)
  rw [wienerNorm_def, wienerNorm_def, wienerNorm_def, ← hu.tsum_sub hv, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm habs_sum).trans (habs_sum.tsum_le_tsum (fun k ↦ ?_) hsub)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (wienerWeight_nonneg 0 k)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (uhat k) (vhat k))
    (wienerWeight_nonneg 0 k)

/-- Strong $\tilde{\mathcal{A}}^0(\Omega)$-metric continuity on $[0, \infty)$ implies continuity
of the scalar norm $t \mapsto \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0}$ on $[0, \infty)$. -/
theorem continuousOn_wienerNorm_zero_of_diff {uhat : ℝ → ℤ × ℕ+ → ℂ}
    (hmem0 : ∀ t : ℝ, 0 ≤ t → MemWienerSpace 0 (uhat t))
    (hcont_diff : ∀ t₀ ∈ Ici (0 : ℝ),
      Filter.Tendsto (fun t ↦ wienerNorm 0 (fun k ↦ uhat t k - uhat t₀ k))
        (𝓝[Ici 0] t₀) (𝓝 0)) :
    ContinuousOn (fun t ↦ wienerNorm 0 (uhat t)) (Ici 0) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (hcont_diff t₀ ht₀)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Real.norm_eq_abs, abs_abs]
  exact abs_wienerNorm_zero_sub_le (hmem0 t ht) (hmem0 t₀ ht₀)

/-- Global $C([0, \infty), \tilde{\mathcal{A}}^0(\Omega)) \cap
L^1(0, \infty; \tilde{\mathcal{A}}^2(\Omega))$ regularity predicate for Theorem 2
(`\label{thm2}`, `main.tex`:208–210). -/
structure HasGlobalWienerA0L1A2Regularity (uhat : ℝ → ℤ × ℕ+ → ℂ) : Prop where
  /-- Membership in $\tilde{\mathcal{A}}^0(\Omega)$ at all times $t \ge 0$. -/
  mem_a0 : ∀ t : ℝ, 0 ≤ t → MemWienerSpace 0 (uhat t)
  /-- Membership in $\tilde{\mathcal{A}}^2(\Omega)$ for Lebesgue-a.e. $t > 0$ (guarding
  `wienerNorm 2` against divergent series). -/
  mem_a2_ae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), MemWienerSpace 2 (uhat t)
  /-- Continuity of $t \mapsto \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0}$ on $[0, \infty)$. -/
  continuous_a0 : ContinuousOn (fun t ↦ wienerNorm 0 (uhat t)) (Ici 0)
  /-- Strong $\tilde{\mathcal{A}}^0(\Omega)$-metric continuity:
  $\|\hat{u}(t) - \hat{u}(t_0)\|_{\tilde{\mathcal{A}}^0} \to 0$ as $t \to t_0$ in $[0, \infty)$. -/
  continuous_a0_diff : ∀ t₀ ∈ Ici (0 : ℝ),
    Filter.Tendsto (fun t ↦ wienerNorm 0 (fun k ↦ uhat t k - uhat t₀ k)) (𝓝[Ici 0] t₀) (𝓝 0)
  /-- Uniform bound on $\|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0}$ over $t \in [0, \infty)$. -/
  bdd_a0 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → wienerNorm 0 (uhat t) ≤ M
  /-- Uniform $L^1(0, \infty; \tilde{\mathcal{A}}^2(\Omega))$ dissipation bound over all finite
  horizons $[0, T]$. -/
  bdd_l1_a2 : ∃ B : ℝ, 0 ≤ B ∧
    (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ wienerNorm 2 (uhat t)) volume 0 T) ∧
    (∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, wienerNorm 2 (uhat t)) ≤ B)

/-- **Theorem 2 a priori global dissipation bound** (`\label{thm2}`, `main.tex`:208–210, 387–401):
if the initial data satisfies the smallness condition
$\|\hat{u}(0)\|_{\tilde{\mathcal{A}}^0} < \mu / 2$ and the solution satisfies the Wiener
evolution estimate on $[0, \infty)$, then $\|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0}$ is
monotonically non-increasing and for every $T \ge 0$,
$$\|\hat{u}(T)\|_{\tilde{\mathcal{A}}^0} +
  (\mu - 2 \|\hat{u}(0)\|_{\tilde{\mathcal{A}}^0})
  \int_0^T \|\hat{u}(t)\|_{\tilde{\mathcal{A}}^2} \, dt \le
  \|\hat{u}(0)\|_{\tilde{\mathcal{A}}^0},$$
so that $\hat{u} \in C([0, \infty), \tilde{\mathcal{A}}^0(\Omega)) \cap
L^1(0, \infty; \tilde{\mathcal{A}}^2(\Omega))$ with uniform $L^1(0, \infty; \tilde{\mathcal{A}}^2)$
bound
$\frac{\|\hat{u}(0)\|_{\tilde{\mathcal{A}}^0}}{\mu - 2 \|\hat{u}(0)\|_{\tilde{\mathcal{A}}^0}}$. -/
theorem wiener_global_dissipation_bound {uhat : ℝ → ℤ × ℕ+ → ℂ} {μ : ℝ}
    (hsmall : wienerNorm 0 (uhat 0) < μ / 2)
    (hmem2 : ∀ t : ℝ, 0 ≤ t → MemWienerSpace 2 (uhat t))
    (hcont0_diff : ∀ t₀ ∈ Ici (0 : ℝ),
      Filter.Tendsto (fun t ↦ wienerNorm 0 (fun k ↦ uhat t k - uhat t₀ k))
        (𝓝[Ici 0] t₀) (𝓝 0))
    (hdiff0 : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ (fun s ↦ wienerNorm 0 (uhat s)) t)
    (hint_deriv : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (deriv (fun s ↦ wienerNorm 0 (uhat s))) volume 0 T)
    (hint_a2 : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ wienerNorm 2 (uhat t)) volume 0 T)
    (hmono0 : ∀ t : ℝ, 0 ≤ t → wienerNorm 0 (uhat t) ≤ wienerNorm 0 (uhat 0))
    (hevol : ∀ t : ℝ, 0 ≤ t →
      deriv (fun s ↦ wienerNorm 0 (uhat s)) t ≤
        wienerNorm 0 (uhat t) * wienerNorm 1 (uhat t) +
          wienerNorm 1 (uhat t) ^ 2 - μ * wienerNorm 2 (uhat t)) :
    (∀ T : ℝ, 0 ≤ T →
      wienerNorm 0 (uhat T) +
        (μ - 2 * wienerNorm 0 (uhat 0)) * (∫ t in (0 : ℝ)..T, wienerNorm 2 (uhat t)) ≤
        wienerNorm 0 (uhat 0)) ∧
    (∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, wienerNorm 2 (uhat t)) ≤
        wienerNorm 0 (uhat 0) / (μ - 2 * wienerNorm 0 (uhat 0))) ∧
    HasGlobalWienerA0L1A2Regularity uhat := by
  have hmem0 : ∀ t : ℝ, 0 ≤ t → MemWienerSpace 0 (uhat t) :=
    fun t ht ↦ (hmem2 t ht).mono (Nat.zero_le 2)
  have hcont0 : ContinuousOn (fun t ↦ wienerNorm 0 (uhat t)) (Ici 0) :=
    continuousOn_wienerNorm_zero_of_diff hmem0 hcont0_diff
  have hgap : 0 < μ - 2 * wienerNorm 0 (uhat 0) := by linarith
  have hmain : ∀ T : ℝ, 0 ≤ T →
      wienerNorm 0 (uhat T) +
        (μ - 2 * wienerNorm 0 (uhat 0)) * (∫ t in (0 : ℝ)..T, wienerNorm 2 (uhat t)) ≤
        wienerNorm 0 (uhat 0) := by
    intro T hT
    have hftc :
        (∫ t in (0 : ℝ)..T, deriv (fun s ↦ wienerNorm 0 (uhat s)) t) =
          wienerNorm 0 (uhat T) - wienerNorm 0 (uhat 0) := by
      refine intervalIntegral.integral_deriv_eq_sub (fun t ht ↦ ?_) (hint_deriv T hT)
      rw [uIcc_of_le hT] at ht
      exact hdiff0 t ht.1
    have hpt : ∀ t ∈ Icc (0 : ℝ) T,
        deriv (fun s ↦ wienerNorm 0 (uhat s)) t ≤
          -(μ - 2 * wienerNorm 0 (uhat 0)) * wienerNorm 2 (uhat t) := by
      intro t ht
      have hstep := wiener_evolution_step (hmem2 t ht.1) (hevol t ht.1)
      have hm0 := hmono0 t ht.1
      have hw2 := wienerNorm_nonneg 2 (uhat t)
      have hmul :
          (2 * wienerNorm 0 (uhat t) - μ) * wienerNorm 2 (uhat t) ≤
            (2 * wienerNorm 0 (uhat 0) - μ) * wienerNorm 2 (uhat t) :=
        mul_le_mul_of_nonneg_right (by linarith) hw2
      linarith
    have hint_le :
        (∫ t in (0 : ℝ)..T, deriv (fun s ↦ wienerNorm 0 (uhat s)) t) ≤
          ∫ t in (0 : ℝ)..T, -(μ - 2 * wienerNorm 0 (uhat 0)) * wienerNorm 2 (uhat t) :=
      intervalIntegral.integral_mono_on hT (hint_deriv T hT)
        ((hint_a2 T hT).const_mul (-(μ - 2 * wienerNorm 0 (uhat 0)))) hpt
    rw [hftc, intervalIntegral.integral_const_mul] at hint_le
    linarith
  have hL1 : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, wienerNorm 2 (uhat t)) ≤
        wienerNorm 0 (uhat 0) / (μ - 2 * wienerNorm 0 (uhat 0)) := by
    intro T hT
    have hT_main := hmain T hT
    have hT_nonneg := wienerNorm_nonneg 0 (uhat T)
    rw [le_div_iff₀ hgap, mul_comm]
    linarith
  refine ⟨hmain, hL1, ?_⟩
  refine
    { mem_a0 := hmem0
      mem_a2_ae := ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hmem2 t (le_of_lt ht)
      continuous_a0 := hcont0
      continuous_a0_diff := hcont0_diff
      bdd_a0 := ⟨wienerNorm 0 (uhat 0), wienerNorm_nonneg 0 (uhat 0), hmono0⟩
      bdd_l1_a2 :=
        ⟨wienerNorm 0 (uhat 0) / (μ - 2 * wienerNorm 0 (uhat 0)),
          div_nonneg (wienerNorm_nonneg 0 (uhat 0)) (le_of_lt hgap),
          hint_a2,
          hL1⟩ }

/-! ### Smoothness Embedding $\tilde{\mathcal{A}}^s(\Omega) \subset C^s$ -/

private theorem opNorm_fst_le_one : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [ContinuousLinearMap.coe_fst', one_mul, Prod.norm_def]
  exact le_max_left ‖z.1‖ ‖z.2‖

private theorem opNorm_snd_le_one : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [ContinuousLinearMap.coe_snd', one_mul, Prod.norm_def]
  exact le_max_right ‖z.1‖ ‖z.2‖

private theorem contDiff_cexp_const_mul_ofReal (c : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private theorem hasDerivAt_cexp_const_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c
  simpa [mul_comm] using h1.cexp

private theorem iteratedDeriv_cexp_const_mul_ofReal (i : ℕ) (c : ℂ) (x : ℝ) :
    iteratedDeriv i (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) x =
      c ^ i * Complex.exp (c * (x : ℂ)) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv i (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
        fun t : ℝ ↦ c ^ i * Complex.exp (c * (t : ℂ)) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ c ^ i * Complex.exp (c * (t : ℂ)))
        (c ^ i * (c * Complex.exp (c * (x : ℂ)))) x :=
      (hasDerivAt_cexp_const_mul_ofReal c x).const_mul (c ^ i)
    rw [hd.deriv, pow_succ']
    ring

private theorem norm_iteratedFDeriv_cexp_int_mul (i : ℕ) (n : ℤ) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) x‖ =
      |(n : ℝ)| ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hfun : (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp ((Complex.I * (n : ℂ)) * (t : ℂ)) := by
    ext t
    ring_nf
  rw [hfun, iteratedDeriv_cexp_const_mul_ofReal]
  have hnorm_n : ‖(n : ℂ)‖ = |(n : ℝ)| := by
    have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
    rw [hn, Complex.norm_real, Real.norm_eq_abs]
  have hexp :
      Complex.I * (n : ℂ) * (x : ℂ) = (((n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, hnorm_n, hexp,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem norm_iteratedFDeriv_sin_const_mul_ofReal (i : ℕ) {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ (Real.sin (a * t) : ℂ)) y‖ ≤ a ^ i := by
  have hfun : (fun t : ℝ ↦ (Real.sin (a * t) : ℂ)) =
      ⇑Complex.ofRealLI ∘ (fun t : ℝ ↦ Real.sin (a * t)) := rfl
  have hcd : ContDiffAt ℝ i (fun t : ℝ ↦ Real.sin (a * t)) y :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [hfun, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hcd le_rfl]
  have hsmul : (fun t : ℝ ↦ Real.sin (a * t)) = fun t : ℝ ↦ Real.sin (a • t) := rfl
  rw [hsmul, iteratedFDeriv_comp_const_smul a Real.contDiff_sin, norm_smul, norm_pow,
    Real.norm_eq_abs, abs_of_nonneg ha, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (pow_nonneg ha i) (Real.abs_iteratedDeriv_sin_le_one i (a • y))

private theorem wiener_prod_weight_le {s j i : ℕ} (hi : i ≤ j) (hj : j ≤ s) (k : ℤ × ℕ+) :
    |(k.1 : ℝ)| ^ i * ((k.2 : ℕ) : ℝ) ^ (j - i) ≤ wienerWeight s k := by
  have ha : 0 ≤ |(k.1 : ℝ)| := abs_nonneg _
  have hb1 : (1 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := by exact_mod_cast k.2.pos
  have hb : 0 ≤ ((k.2 : ℕ) : ℝ) := by linarith
  rw [wienerWeight_def]
  rcases le_total |(k.1 : ℝ)| ((k.2 : ℕ) : ℝ) with hab | hba
  · have h1 : |(k.1 : ℝ)| ^ i ≤ ((k.2 : ℕ) : ℝ) ^ i := pow_le_pow_left₀ ha hab i
    calc
      |(k.1 : ℝ)| ^ i * ((k.2 : ℕ) : ℝ) ^ (j - i)
          ≤ ((k.2 : ℕ) : ℝ) ^ i * ((k.2 : ℕ) : ℝ) ^ (j - i) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hb _)
      _ = ((k.2 : ℕ) : ℝ) ^ (i + (j - i)) := (pow_add _ _ _).symm
      _ = ((k.2 : ℕ) : ℝ) ^ j := by rw [Nat.add_sub_of_le hi]
      _ ≤ ((k.2 : ℕ) : ℝ) ^ s := pow_le_pow_right₀ hb1 hj
      _ ≤ |(k.1 : ℝ)| ^ s + ((k.2 : ℕ) : ℝ) ^ s := by
        linarith [pow_nonneg ha s]
  · have ha1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := le_trans hb1 hba
    have h1 : ((k.2 : ℕ) : ℝ) ^ (j - i) ≤ |(k.1 : ℝ)| ^ (j - i) :=
      pow_le_pow_left₀ hb hba (j - i)
    calc
      |(k.1 : ℝ)| ^ i * ((k.2 : ℕ) : ℝ) ^ (j - i)
          ≤ |(k.1 : ℝ)| ^ i * |(k.1 : ℝ)| ^ (j - i) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg ha _)
      _ = |(k.1 : ℝ)| ^ (i + (j - i)) := (pow_add _ _ _).symm
      _ = |(k.1 : ℝ)| ^ j := by rw [Nat.add_sub_of_le hi]
      _ ≤ |(k.1 : ℝ)| ^ s := pow_le_pow_right₀ ha1 hj
      _ ≤ |(k.1 : ℝ)| ^ s + ((k.2 : ℕ) : ℝ) ^ s := by
        linarith [pow_nonneg hb s]

private theorem norm_iteratedFDeriv_sineFourierBasis_le {s j : ℕ} (hj : j ≤ s)
    (k : ℤ × ℕ+) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (sineFourierBasis k) z‖ ≤ (2 * Real.pi) ^ j * wienerWeight s k := by
  let f₁ : ℝ × ℝ → ℂ := fun w ↦ Complex.exp (Complex.I * (k.1 : ℂ) * (w.1 : ℂ))
  let f₂ : ℝ × ℝ → ℂ := fun w ↦ (Real.sin ((k.2 : ℕ) * Real.pi * w.2) : ℂ)
  have he₁ : ContDiff ℝ (j : WithTop ℕ∞)
      (fun t : ℝ ↦ Complex.exp (Complex.I * (k.1 : ℂ) * (t : ℂ))) :=
    contDiff_cexp_const_mul_ofReal (Complex.I * (k.1 : ℂ))
  have hf₁ : ContDiff ℝ (j : WithTop ℕ∞) f₁ :=
    he₁.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  have ha_nonneg : (0 : ℝ) ≤ ((k.2 : ℕ) : ℝ) * Real.pi := by positivity
  have he₂ : ContDiff ℝ (j : WithTop ℕ∞)
      (fun t : ℝ ↦ (Real.sin (((k.2 : ℕ) : ℝ) * Real.pi * t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hf₂ : ContDiff ℝ (j : WithTop ℕ∞) f₂ :=
    he₂.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  have hbd₁ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f₁ z‖ ≤ |(k.1 : ℝ)| ^ i := by
    intro i hi
    have hcmp := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right he₁ z
      (Nat.cast_le.mpr hi)
    dsimp only [ContinuousLinearMap.coe_fst'] at hcmp
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i (fun t : ℝ ↦ Complex.exp (Complex.I * (k.1 : ℂ) * (t : ℂ))) z.1)
      (fun _ : Fin i ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hprod : (∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) opNorm_fst_le_one
    calc
      ‖iteratedFDeriv ℝ i f₁ z‖
          = ‖(iteratedFDeriv ℝ i
              (fun t : ℝ ↦ Complex.exp (Complex.I * (k.1 : ℂ) * (t : ℂ)))
              z.1).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)‖ := by
        rw [← hcmp]; rfl
      _ ≤ ‖iteratedFDeriv ℝ i
            (fun t : ℝ ↦ Complex.exp (Complex.I * (k.1 : ℂ) * (t : ℂ))) z.1‖ *
            (∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖) := hnorm
      _ ≤ |(k.1 : ℝ)| ^ i * 1 := by
        rw [norm_iteratedFDeriv_cexp_int_mul]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = |(k.1 : ℝ)| ^ i := mul_one _
  have hbd₂ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f₂ z‖ ≤ (((k.2 : ℕ) : ℝ) * Real.pi) ^ i := by
    intro i hi
    have hcmp := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right he₂ z
      (Nat.cast_le.mpr hi)
    dsimp only [ContinuousLinearMap.coe_snd'] at hcmp
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i (fun t : ℝ ↦ (Real.sin (((k.2 : ℕ) : ℝ) * Real.pi * t) : ℂ)) z.2)
      (fun _ : Fin i ↦ ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hprod : (∏ _ : Fin i, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) opNorm_snd_le_one
    calc
      ‖iteratedFDeriv ℝ i f₂ z‖
          = ‖(iteratedFDeriv ℝ i
              (fun t : ℝ ↦ (Real.sin (((k.2 : ℕ) : ℝ) * Real.pi * t) : ℂ))
              z.2).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ)‖ := by
        rw [← hcmp]; rfl
      _ ≤ ‖iteratedFDeriv ℝ i
            (fun t : ℝ ↦ (Real.sin (((k.2 : ℕ) : ℝ) * Real.pi * t) : ℂ)) z.2‖ *
            (∏ _ : Fin i, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖) := hnorm
      _ ≤ (((k.2 : ℕ) : ℝ) * Real.pi) ^ i * 1 :=
        mul_le_mul (norm_iteratedFDeriv_sin_const_mul_ofReal i ha_nonneg z.2) hprod
          (by positivity) (by positivity)
      _ = (((k.2 : ℕ) : ℝ) * Real.pi) ^ i := mul_one _
  have hmul := norm_iteratedFDeriv_mul_le hf₁ hf₂ z (le_rfl : (j : WithTop ℕ∞) ≤ j)
  have hsum :
      ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ z‖ * ‖iteratedFDeriv ℝ (j - i) f₂ z‖ ≤
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (Real.pi ^ j * wienerWeight s k) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpi : Real.pi ^ (j - i) ≤ Real.pi ^ j :=
      pow_le_pow_right₀ (by linarith [Real.two_le_pi]) (Nat.sub_le j i)
    have h1 := hbd₁ i hij
    have h2 := hbd₂ (j - i) (Nat.sub_le j i)
    have hprod_le :
        ‖iteratedFDeriv ℝ i f₁ z‖ * ‖iteratedFDeriv ℝ (j - i) f₂ z‖ ≤
          Real.pi ^ j * wienerWeight s k := by
      calc
        ‖iteratedFDeriv ℝ i f₁ z‖ * ‖iteratedFDeriv ℝ (j - i) f₂ z‖
            ≤ |(k.1 : ℝ)| ^ i * (((k.2 : ℕ) : ℝ) * Real.pi) ^ (j - i) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = Real.pi ^ (j - i) * (|(k.1 : ℝ)| ^ i * ((k.2 : ℕ) : ℝ) ^ (j - i)) := by
          rw [mul_pow]; ring
        _ ≤ Real.pi ^ j * wienerWeight s k :=
          mul_le_mul hpi (wiener_prod_weight_le hij hj k) (by positivity) (by positivity)
    calc
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ z‖ * ‖iteratedFDeriv ℝ (j - i) f₂ z‖
          = (j.choose i : ℝ) *
              (‖iteratedFDeriv ℝ i f₁ z‖ * ‖iteratedFDeriv ℝ (j - i) f₂ z‖) :=
        mul_assoc _ _ _
      _ ≤ (j.choose i : ℝ) * (Real.pi ^ j * wienerWeight s k) :=
        mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
  have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    ‖iteratedFDeriv ℝ j (sineFourierBasis k) z‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ z‖ * ‖iteratedFDeriv ℝ (j - i) f₂ z‖ :=
      hmul
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Real.pi ^ j * wienerWeight s k) := hsum
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Real.pi ^ j * wienerWeight s k) :=
      (Finset.sum_mul _ _ _).symm
    _ = (2 * Real.pi) ^ j * wienerWeight s k := by
      rw [hchoose, mul_pow, mul_assoc]

private theorem contDiff_sineFourierBasis (k : ℤ × ℕ+) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sineFourierBasis k) := by
  refine ContDiff.mul ?_ ?_
  · exact (contDiff_cexp_const_mul_ofReal (Complex.I * (k.1 : ℂ))).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  · exact (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff

/-- **Wiener-space smoothness embedding**: every Fourier–sine series with coefficients in
$\tilde{\mathcal{A}}^s(\Omega)$ defines a $C^s(\mathbb{R}^2; \mathbb{C})$ function. -/
theorem contDiff_fourierSineSeries_of_memWienerSpace {s : ℕ} {uhat : ℤ × ℕ+ → ℂ}
    (hs : MemWienerSpace s uhat) :
    ContDiff ℝ s (fourierSineSeries uhat) := by
  rw [show (s : WithTop ℕ∞) = ((s : ℕ∞) : WithTop ℕ∞) from rfl]
  refine contDiff_tsum (v := fun j k ↦ (2 * Real.pi) ^ j * (wienerWeight s k * ‖uhat k‖))
    (fun k ↦ contDiff_const.mul (contDiff_sineFourierBasis k))
    (fun j _ ↦ hs.mul_left ((2 * Real.pi) ^ j))
    (fun j k z hj ↦ ?_)
  have hjs : j ≤ s := Nat.cast_le.mp hj
  have hsmul : (fun w : ℝ × ℝ ↦ uhat k * sineFourierBasis k w) = uhat k • sineFourierBasis k :=
    rfl
  rw [hsmul, iteratedFDeriv_const_smul_apply (contDiff_sineFourierBasis k).contDiffAt]
  calc
    ‖uhat k • iteratedFDeriv ℝ j (sineFourierBasis k) z‖
        ≤ ‖uhat k‖ * ‖iteratedFDeriv ℝ j (sineFourierBasis k) z‖ := norm_smul_le _ _
    _ ≤ ‖uhat k‖ * ((2 * Real.pi) ^ j * wienerWeight s k) :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_sineFourierBasis_le hjs k z) (norm_nonneg _)
    _ = (2 * Real.pi) ^ j * (wienerWeight s k * ‖uhat k‖) := by ring

/-- The real part of any Fourier–sine series with coefficients in $\tilde{\mathcal{A}}^s(\Omega)$
belongs to $C^s(\mathbb{R}^2; \mathbb{R})$. -/
theorem contDiff_re_fourierSineSeries_of_memWienerSpace {s : ℕ} {uhat : ℤ × ℕ+ → ℂ}
    (hs : MemWienerSpace s uhat) :
    ContDiff ℝ s (fun z ↦ (fourierSineSeries uhat z).re) :=
  Complex.reCLM.contDiff.comp (contDiff_fourierSineSeries_of_memWienerSpace hs)

/-! ### Vertical Derivatives and Boundary Curvature of $\tilde{\mathcal{A}}^s$ Series -/

/-- Termwise first vertical derivative $\partial_y (\mathrm{Re} u)$ for
$\hat{u} \in \tilde{\mathcal{A}}^1(\Omega)$. -/
theorem partY_re_fourierSineSeries_eq {uhat : ℤ × ℕ+ → ℂ} (h1 : MemWienerSpace 1 uhat)
    (z : ℝ × ℝ) :
    partY (fun w ↦ (fourierSineSeries uhat w).re) z =
      (∑' k : ℤ × ℕ+, uhat k * (Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ)) *
        (((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * z.2) : ℂ))).re := by
  let g : ℤ × ℕ+ → ℝ → ℂ := fun k y ↦ uhat k * sineFourierBasis k (z.1, y)
  let g' : ℤ × ℕ+ → ℝ → ℂ := fun k y ↦
    uhat k * (Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ)) *
      (((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y) : ℂ))
  let u : ℤ × ℕ+ → ℝ := fun k ↦ π * (wienerWeight 1 k * ‖uhat k‖)
  have hu : Summable u := h1.mul_left π
  have hg : ∀ k y, HasDerivAt (g k) (g' k y) y := by
    intro k y
    have hlin : HasDerivAt (fun t : ℝ ↦ ((k.2 : ℕ) : ℝ) * π * t) (((k.2 : ℕ) : ℝ) * π) y := by
      simpa using ((hasDerivAt_id y).const_mul (((k.2 : ℕ) : ℝ) * π))
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin (((k.2 : ℕ) : ℝ) * π * t) : ℂ))
        ((((k.2 : ℕ) : ℝ) * π * Real.cos (((k.2 : ℕ) : ℝ) * π * y) : ℝ) : ℂ) y := by
      have h' := hlin.sin.ofReal_comp
      convert h' using 1
      push_cast
      ring
    have hprod :=
      (hsin.const_mul (Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ)))).const_mul (uhat k)
    convert hprod using 1
    · ext t; simp only [g, sineFourierBasis_def]
    · simp only [g']; push_cast; rfl
  have hbd : ∀ k y, ‖g' k y‖ ≤ u k := by
    intro k y
    have hexp :
        Complex.I * (k.1 : ℂ) * (z.1 : ℂ) = (((k.1 : ℝ) * z.1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hnorm_exp : ‖Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ))‖ = 1 := by
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    have hnorm_rhs :
        ‖(((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y) : ℂ)‖ =
          |((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y)| := by
      have hcast :
          (((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y) : ℂ) =
            ((((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hm_le : ((k.2 : ℕ) : ℝ) ≤ wienerWeight 1 k := by
      rw [wienerWeight_one]
      linarith [abs_nonneg (k.1 : ℝ)]
    calc
      ‖g' k y‖ = ‖uhat k‖ * (‖Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ))‖ *
          ‖(((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y) : ℂ)‖) := by
        dsimp [g']
        rw [norm_mul, norm_mul]
      _ = ‖uhat k‖ * (1 * |((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y)|) := by
        rw [hnorm_exp, hnorm_rhs]
      _ ≤ ‖uhat k‖ * (((k.2 : ℕ) : ℝ) * π * 1) := by
        rw [one_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos Real.pi_pos]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = π * (((k.2 : ℕ) : ℝ) * ‖uhat k‖) := by ring
      _ ≤ π * (wienerWeight 1 k * ‖uhat k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)) (le_of_lt Real.pi_pos)
  have hg0 : Summable fun k ↦ g k 0 := by
    simp only [g, sineFourierBasis_at_y_zero, mul_zero, summable_zero]
  have htsum : HasDerivAt (fun y ↦ ∑' k, g k y) (∑' k, g' k z.2) z.2 :=
    hasDerivAt_tsum hu hg hbd hg0 z.2
  have hre : HasDerivAt (fun y ↦ (∑' k, g k y).re) (∑' k, g' k z.2).re z.2 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.2 htsum
  simpa [partY_def, fourierSineSeries_def, g, g'] using hre.deriv

/-- Termwise second vertical derivative $\partial_{yy} (\mathrm{Re} u)$ for
$\hat{u} \in \tilde{\mathcal{A}}^2(\Omega)$. -/
theorem partYY_re_fourierSineSeries_eq {uhat : ℤ × ℕ+ → ℂ} (h2 : MemWienerSpace 2 uhat)
    (z : ℝ × ℝ) :
    partYY (fun w ↦ (fourierSineSeries uhat w).re) z =
      (∑' k : ℤ × ℕ+, -((((k.2 : ℕ) * π) ^ 2 : ℝ) : ℂ) * (uhat k * sineFourierBasis k z)).re := by
  have h1 : MemWienerSpace 1 uhat := h2.mono (by decide)
  let g' : ℤ × ℕ+ → ℝ → ℂ := fun k y ↦
    uhat k * (Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ)) *
      (((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * y) : ℂ))
  let g'' : ℤ × ℕ+ → ℝ → ℂ := fun k y ↦
    -((((k.2 : ℕ) * π) ^ 2 : ℝ) : ℂ) * (uhat k * sineFourierBasis k (z.1, y))
  let u : ℤ × ℕ+ → ℝ := fun k ↦ π ^ 2 * (wienerWeight 2 k * ‖uhat k‖)
  have hu : Summable u := h2.mul_left (π ^ 2)
  have hg' : ∀ k y, HasDerivAt (g' k) (g'' k y) y := by
    intro k y
    have hlin : HasDerivAt (fun t : ℝ ↦ ((k.2 : ℕ) : ℝ) * π * t) (((k.2 : ℕ) : ℝ) * π) y := by
      simpa using ((hasDerivAt_id y).const_mul (((k.2 : ℕ) : ℝ) * π))
    have hcos : HasDerivAt
        (fun t : ℝ ↦ (((k.2 : ℕ) : ℝ) * π * Real.cos (((k.2 : ℕ) : ℝ) * π * t) : ℂ))
        ((-((((k.2 : ℕ) : ℝ) * π) ^ 2) * Real.sin (((k.2 : ℕ) : ℝ) * π * y) : ℝ) : ℂ) y := by
      have h' := (hlin.cos.const_mul (((k.2 : ℕ) : ℝ) * π)).ofReal_comp
      convert h' using 1
      · ext t; push_cast; rfl
      · congr 1; ring
    have hprod :=
      (hcos.const_mul (Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ)))).const_mul (uhat k)
    convert hprod using 1
    simp only [g'', sineFourierBasis_def]
    push_cast
    ring
  have hbd : ∀ k y, ‖g'' k y‖ ≤ u k := by
    intro k y
    have hm_le : ((k.2 : ℕ) : ℝ) ^ 2 ≤ wienerWeight 2 k := by
      rw [wienerWeight_two]
      linarith [sq_nonneg (k.1 : ℝ)]
    calc
      ‖g'' k y‖ = ‖-((((k.2 : ℕ) * π) ^ 2 : ℝ) : ℂ)‖ *
          ‖uhat k * sineFourierBasis k (z.1, y)‖ := norm_mul _ _
      _ = ((k.2 : ℕ) * π) ^ 2 * (‖uhat k‖ * ‖sineFourierBasis k (z.1, y)‖) := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul]
      _ ≤ ((k.2 : ℕ) * π) ^ 2 * (‖uhat k‖ * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (norm_sineFourierBasis_le_one k (z.1, y)) (norm_nonneg _)
      _ = π ^ 2 * (((k.2 : ℕ) : ℝ) ^ 2 * ‖uhat k‖) := by ring
      _ ≤ π ^ 2 * (wienerWeight 2 k * ‖uhat k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)) (sq_nonneg π)
  have hg0 : Summable fun k ↦ g' k 0 := by
    refine Summable.of_norm_bounded (h1.mul_left π) fun k ↦ ?_
    have hexp :
        Complex.I * (k.1 : ℂ) * (z.1 : ℂ) = (((k.1 : ℝ) * z.1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hnorm_exp : ‖Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ))‖ = 1 := by
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    have hnorm_rhs :
        ‖(((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * 0) : ℂ)‖ =
          ((k.2 : ℕ) : ℝ) * π := by
      have hcast :
          (((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * 0) : ℂ) =
            ((((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * 0) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, mul_zero, Real.cos_zero, mul_one,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt Real.pi_pos))]
    have hm_le : ((k.2 : ℕ) : ℝ) ≤ wienerWeight 1 k := by
      rw [wienerWeight_one]
      linarith [abs_nonneg (k.1 : ℝ)]
    calc
      ‖g' k 0‖ = ‖uhat k‖ * (‖Complex.exp (Complex.I * (k.1 : ℂ) * (z.1 : ℂ))‖ *
          ‖(((k.2 : ℕ) : ℝ) * π * Real.cos ((k.2 : ℕ) * π * 0) : ℂ)‖) := by
        dsimp [g']
        rw [norm_mul, norm_mul]
      _ = ‖uhat k‖ * (1 * (((k.2 : ℕ) : ℝ) * π)) := by
        rw [hnorm_exp, hnorm_rhs]
      _ = π * (((k.2 : ℕ) : ℝ) * ‖uhat k‖) := by ring
      _ ≤ π * (wienerWeight 1 k * ‖uhat k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)) (le_of_lt Real.pi_pos)
  have htsum : HasDerivAt (fun y ↦ ∑' k, g' k y) (∑' k, g'' k z.2) z.2 :=
    hasDerivAt_tsum hu hg' hbd hg0 z.2
  have hre : HasDerivAt (fun y ↦ (∑' k, g' k y).re) (∑' k, g'' k z.2).re z.2 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.2 htsum
  have hfun : (fun y ↦ partY (fun w ↦ (fourierSineSeries uhat w).re) (z.1, y)) =
      fun y ↦ (∑' k, g' k y).re := by
    ext y
    exact partY_re_fourierSineSeries_eq h1 (z.1, y)
  rw [partYY_def, partY_def, hfun]
  exact hre.deriv

/-- On the top boundary $y = 1$, the second vertical derivative
$\partial_{yy} (\mathrm{Re} u)$ vanishes for every
$\hat{u} \in \tilde{\mathcal{A}}^2(\Omega)$. -/
theorem partYY_re_fourierSineSeries_at_y_one_eq_zero {uhat : ℤ × ℕ+ → ℂ}
    (h2 : MemWienerSpace 2 uhat) (x : ℝ) :
    partYY (fun w ↦ (fourierSineSeries uhat w).re) (x, 1) = 0 := by
  rw [partYY_re_fourierSineSeries_eq h2 (x, 1)]
  simp

/-! ### Unconditional Wiener Global Dissipation Bound -/

/-- **Unconditional Theorem 2 a priori global dissipation bound**: removes the redundant
monotonicity assumption by deriving $\|\hat{u}(t)\|_{\tilde{\mathcal{A}}^0} \le
\|\hat{u}(0)\|_{\tilde{\mathcal{A}}^0}$ for all $t \ge 0$ via a bootstrap argument from the
smallness condition $\|\hat{u}(0)\|_{\tilde{\mathcal{A}}^0} < \mu / 2$. -/
theorem wiener_global_dissipation_of_evol {uhat : ℝ → ℤ × ℕ+ → ℂ} {μ : ℝ}
    (hsmall : wienerNorm 0 (uhat 0) < μ / 2)
    (hmem2 : ∀ t : ℝ, 0 ≤ t → MemWienerSpace 2 (uhat t))
    (hcont0_diff : ∀ t₀ ∈ Ici (0 : ℝ),
      Filter.Tendsto (fun t ↦ wienerNorm 0 (fun k ↦ uhat t k - uhat t₀ k))
        (𝓝[Ici 0] t₀) (𝓝 0))
    (hdiff0 : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ (fun s ↦ wienerNorm 0 (uhat s)) t)
    (hint_deriv : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (deriv (fun s ↦ wienerNorm 0 (uhat s))) volume 0 T)
    (hint_a2 : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ wienerNorm 2 (uhat t)) volume 0 T)
    (hevol : ∀ t : ℝ, 0 ≤ t →
      deriv (fun s ↦ wienerNorm 0 (uhat s)) t ≤
        wienerNorm 0 (uhat t) * wienerNorm 1 (uhat t) +
          wienerNorm 1 (uhat t) ^ 2 - μ * wienerNorm 2 (uhat t)) :
    (∀ T : ℝ, 0 ≤ T →
      wienerNorm 0 (uhat T) +
        (μ - 2 * wienerNorm 0 (uhat 0)) * (∫ t in (0 : ℝ)..T, wienerNorm 2 (uhat t)) ≤
        wienerNorm 0 (uhat 0)) ∧
    (∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, wienerNorm 2 (uhat t)) ≤
        wienerNorm 0 (uhat 0) / (μ - 2 * wienerNorm 0 (uhat 0))) ∧
    HasGlobalWienerA0L1A2Regularity uhat := by
  have hcont0 : ContinuousOn (fun t ↦ wienerNorm 0 (uhat t)) (Ici 0) :=
    continuousOn_wienerNorm_zero_of_diff (fun t ht ↦ (hmem2 t ht).mono (Nat.zero_le 2)) hcont0_diff
  have hmono0 : ∀ t : ℝ, 0 ≤ t → wienerNorm 0 (uhat t) ≤ wienerNorm 0 (uhat 0) := by
    intro t ht
    by_contra hgt
    push Not at hgt
    let E : ℝ → ℝ := fun s ↦ wienerNorm 0 (uhat s)
    let η : ℝ := min ((E t - E 0) / 2) ((μ / 2 - E 0) / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hη_t : E 0 + η ≤ E t := by
      have h1 : η ≤ (E t - E 0) / 2 := min_le_left _ _
      linarith
    have hη_mu : E 0 + η < μ / 2 := by
      have h1 : η ≤ (μ / 2 - E 0) / 2 := min_le_right _ _
      linarith
    let S : Set ℝ := Icc 0 t ∩ E ⁻¹' Ici (E 0 + η)
    have hS_ne : S.Nonempty := ⟨t, ⟨⟨ht, le_rfl⟩, hη_t⟩⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S :=
      (hcont0.mono (show Icc 0 t ⊆ Ici 0 from fun _ hs ↦ hs.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hanti : AntitoneOn E (Icc 0 s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀)
        (hcont0.mono (show Icc 0 s₀ ⊆ Ici 0 from fun _ hs ↦ hs.1))
        (fun s hs ↦ ?_)
        fun s hs ↦ ?_
      · rw [interior_Icc] at hs
        exact (hdiff0 s (le_of_lt hs.1)).differentiableWithinAt
      · rw [interior_Icc] at hs
        have hs_ge0 : 0 ≤ s := le_of_lt hs.1
        have hs_not : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
        have hs_Icc : s ∈ Icc 0 t := ⟨hs_ge0, le_trans (le_of_lt hs.2) hs₀_mem.1.2⟩
        have hEs_lt : E s < E 0 + η := by
          by_contra hge
          push Not at hge
          exact hs_not ⟨hs_Icc, hge⟩
        have hstep := wiener_evolution_step (hmem2 s hs_ge0) (hevol s hs_ge0)
        have hw2 := wienerNorm_nonneg 2 (uhat s)
        have hcoeff : 2 * E s - μ ≤ 0 := by linarith
        exact le_trans hstep (mul_nonpos_of_nonpos_of_nonneg hcoeff hw2)
    have hs₀_le : E s₀ ≤ E 0 := hanti ⟨le_rfl, hs₀_mem.1.1⟩ ⟨hs₀_mem.1.1, le_rfl⟩ hs₀_mem.1.1
    have hs₀_ge : E 0 + η ≤ E s₀ := hs₀_mem.2
    linarith
  exact wiener_global_dissipation_bound hsmall hmem2 hcont0_diff hdiff0 hint_deriv hint_a2
    hmono0 hevol

end Papers.arxiv_2401_09564
