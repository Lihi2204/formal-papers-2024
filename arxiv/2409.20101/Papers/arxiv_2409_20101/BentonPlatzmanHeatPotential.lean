module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Raghurama Rao, K. S. Shrinath, Ankit
   Ruhi, Veeredhi Vasudeva Rao, "A Flexible Velocity Boltzmann Scheme for Convection-Diffusion
   Equations", arXiv:2409.20101, https://arxiv.org/abs/2409.20101. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Benton--Platzman Heat-Equation Potential and Fourier--Bessel Calculus

Formalizes the Cole--Hopf heat-equation potential $\theta_\nu(x, t)$ and its Fourier--Bessel
calculus for Section 9, Test Case 7 (Sinusoidal wave problem) of `arXiv:2409.20101v1`
(`TV-KFDS_V1.1.tex`, lines 1949--1956) under standard Lean axioms on canonical `Real.besselI`,
`Mathlib.Analysis.Fourier.AddCircle`, and `TauCeti.PDE` carriers:

1. **Super-exponential decay and summability**: factorial decay of `Real.besselI n κ`, leading
   lower bound $I_m(\kappa) \ge (\kappa / 2)^m / m!$, and polynomial-weighted summability of
   `bentonCoeff`.
2. **Termwise Fourier--Bessel calculus**: reusable `bentonCosTerm`, `bentonSinTerm`,
   `bentonCosSeries`, and `bentonSinSeries` mode sums, joint continuity on
   $\mathbb{R} \times [0, \infty)$, spatial derivatives for $t \ge 0$, temporal derivatives for
   $t > 0$, exact heat equation $\partial_t \theta_\nu = \nu \partial_{xx} \theta_\nu$, and
   mixed-partial symmetry.
3. **Initial Fourier--Bessel identity and parabolic minimum principle**:
   $\theta_\nu(x, 0) = \exp(-\cos(\pi x)/(2\pi\nu))$, spatial $2$-periodicity, and strict global
   positivity $e^{-1/(2\pi\nu)} \le \theta_\nu(x, t)$ for all $\nu > 0$ and $t \ge 0$.

## Main declarations

* `Papers.arxiv_2409_20101.bentonCoeff`, `bentonHeatPotential`, `bentonCosTerm`,
  `bentonSinTerm`, `bentonCosSeries`, `bentonSinSeries`
* `Papers.arxiv_2409_20101.abs_besselI_natCast_le`, `summable_pow_mul_abs_bentonCoeff`,
  `summable_abs_besselI_natCast`, `besselI_nat_ge_leading`
* `Papers.arxiv_2409_20101.hasDerivAt_bentonHeatPotential_space`,
  `hasDerivAt_deriv_bentonHeatPotential_space`,
  `hasDerivAt_deriv_deriv_bentonHeatPotential_space`
* `Papers.arxiv_2409_20101.bentonHeatPotential_heat_eq`,
  `bentonHeatPotential_mixed_deriv_eq`, `bentonHeatPotential_zero_time`,
  `exp_neg_inv_le_bentonHeatPotential`, `bentonHeatPotential_pos`, `bentonHeatPotential_ne_zero`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  Section 9, Test Case 7 (lines 1949--1956, `\label{TC_7_VISC_KFDS}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_20101

open Filter Set Topology TauCeti.PDE
open scoped Real

/-! ### 1. Definitions and API -/

/-- Fourier--Bessel coefficient $a_n = (-1)^n I_n(1 / (2 \pi \nu))$ in the Benton--Platzman
sinusoidal Burgers solution. -/
def bentonCoeff (ν : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Real.besselI n (1 / (2 * Real.pi * ν))

/-- Definitional expansion of `bentonCoeff`. -/
theorem bentonCoeff_def (ν : ℝ) :
    bentonCoeff ν = fun n : ℕ ↦
      (-1 : ℝ) ^ n * Real.besselI (n : ℝ) (1 / (2 * Real.pi * ν)) := by rfl

/-- Pointwise evaluation of `bentonCoeff`. -/
@[simp, grind =]
theorem bentonCoeff_apply (ν : ℝ) (n : ℕ) :
    bentonCoeff ν n = (-1 : ℝ) ^ n * Real.besselI (n : ℝ) (1 / (2 * Real.pi * ν)) := by rfl

/-- Cole--Hopf heat-equation potential $\theta_\nu(x, t) = a_0 + 2 \sum_{n=1}^\infty a_n
\exp(-\nu n^2 \pi^2 t) \cos(n \pi x)$ for the sinusoidal initial datum $u(x, 0) = -\sin(\pi x)$. -/
def bentonHeatPotential (ν x t : ℝ) : ℝ :=
  bentonCoeff ν 0 +
    2 * ∑' n : ℕ,
      bentonCoeff ν (n + 1) * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.cos (((n : ℝ) + 1) * Real.pi * x)

/-- Definitional expansion of `bentonHeatPotential`. -/
theorem bentonHeatPotential_def (ν : ℝ) :
    bentonHeatPotential ν = fun x t ↦
      bentonCoeff ν 0 +
        2 * ∑' n : ℕ,
          bentonCoeff ν (n + 1) * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
            Real.cos (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- Pointwise evaluation of `bentonHeatPotential`. -/
@[simp, grind =]
theorem bentonHeatPotential_apply (ν x t : ℝ) :
    bentonHeatPotential ν x t =
      bentonCoeff ν 0 +
        2 * ∑' n : ℕ,
          bentonCoeff ν (n + 1) * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
            Real.cos (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- General $k$-weighted cosine Fourier--Bessel term
$(n + 1)^k a_{n+1} \exp(-\nu (n + 1)^2 \pi^2 t) \cos((n + 1) \pi x)$. -/
def bentonCosTerm (k : ℕ) (ν x t : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
    Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
    Real.cos (((n : ℝ) + 1) * Real.pi * x)

/-- Definitional expansion of `bentonCosTerm`. -/
theorem bentonCosTerm_def (k : ℕ) (ν x t : ℝ) :
    bentonCosTerm k ν x t = fun n : ℕ ↦
      ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.cos (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- Pointwise evaluation of `bentonCosTerm`. -/
@[simp, grind =]
theorem bentonCosTerm_apply (k : ℕ) (ν x t : ℝ) (n : ℕ) :
    bentonCosTerm k ν x t n =
      ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.cos (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- General $k$-weighted sine Fourier--Bessel term
$(n + 1)^k a_{n+1} \exp(-\nu (n + 1)^2 \pi^2 t) \sin((n + 1) \pi x)$. -/
def bentonSinTerm (k : ℕ) (ν x t : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
    Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
    Real.sin (((n : ℝ) + 1) * Real.pi * x)

/-- Definitional expansion of `bentonSinTerm`. -/
theorem bentonSinTerm_def (k : ℕ) (ν x t : ℝ) :
    bentonSinTerm k ν x t = fun n : ℕ ↦
      ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.sin (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- Pointwise evaluation of `bentonSinTerm`. -/
@[simp, grind =]
theorem bentonSinTerm_apply (k : ℕ) (ν x t : ℝ) (n : ℕ) :
    bentonSinTerm k ν x t n =
      ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.sin (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- General $k$-weighted cosine Fourier--Bessel series
$\sum_{n=0}^\infty \mathrm{bentonCosTerm}\,k$. -/
def bentonCosSeries (k : ℕ) (ν x t : ℝ) : ℝ :=
  ∑' n : ℕ, bentonCosTerm k ν x t n

/-- Definitional expansion of `bentonCosSeries`. -/
theorem bentonCosSeries_def (k : ℕ) (ν : ℝ) :
    bentonCosSeries k ν = fun x t ↦ ∑' n : ℕ, bentonCosTerm k ν x t n := by rfl

/-- Pointwise evaluation of `bentonCosSeries`. -/
@[simp, grind =]
theorem bentonCosSeries_apply (k : ℕ) (ν x t : ℝ) :
    bentonCosSeries k ν x t = ∑' n : ℕ, bentonCosTerm k ν x t n := by rfl

/-- General $k$-weighted sine Fourier--Bessel series
$\sum_{n=0}^\infty \mathrm{bentonSinTerm}\,k$. -/
def bentonSinSeries (k : ℕ) (ν x t : ℝ) : ℝ :=
  ∑' n : ℕ, bentonSinTerm k ν x t n

/-- Definitional expansion of `bentonSinSeries`. -/
theorem bentonSinSeries_def (k : ℕ) (ν : ℝ) :
    bentonSinSeries k ν = fun x t ↦ ∑' n : ℕ, bentonSinTerm k ν x t n := by rfl

/-- Pointwise evaluation of `bentonSinSeries`. -/
@[simp, grind =]
theorem bentonSinSeries_apply (k : ℕ) (ν x t : ℝ) :
    bentonSinSeries k ν x t = ∑' n : ℕ, bentonSinTerm k ν x t n := by rfl

/-! ### 2. Super-exponential decay and summability of Bessel coefficients -/

private lemma nat_factorial_mul_le_factorial_add (j n : ℕ) :
    j.factorial * n.factorial ≤ (j + n).factorial := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j n)
  rw [Nat.add_sub_cancel_left, mul_assoc] at hmul
  calc
    j.factorial * n.factorial = 1 * (j.factorial * n.factorial) := (one_mul _).symm
    _ ≤ (j + n).choose j * (j.factorial * n.factorial) :=
      Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.le_add_right j n))
    _ = (j + n).factorial := hmul

/-- Factorial decay estimate $|I_n(\kappa)| \le \frac{(|\kappa|/2)^n}{n!} e^{(|\kappa|/2)^2}$
for all $n \in \mathbb{N}$ and $\kappa \in \mathbb{R}$. -/
theorem abs_besselI_natCast_le (n : ℕ) (κ : ℝ) :
    |Real.besselI n κ| ≤ (|κ| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|κ| / 2) ^ 2) := by
  have hsum := Real.hasSum_besselI_natCast n κ
  have hexp0 : HasSum (fun j : ℕ ↦ ((|κ| / 2) ^ 2) ^ j / (j.factorial : ℝ))
      (Real.exp ((|κ| / 2) ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((|κ| / 2) ^ 2)
  have hexp := hexp0.mul_left ((|κ| / 2) ^ n / (n.factorial : ℝ))
  have hbound : ∀ j : ℕ,
      ‖(κ / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))‖ ≤
        (|κ| / 2) ^ n / (n.factorial : ℝ) * (((|κ| / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ) * ((j + n).factorial : ℝ))]
    have hfac : (n.factorial : ℝ) * (j.factorial : ℝ) ≤
        (j.factorial : ℝ) * ((j + n).factorial : ℝ) := by
      have h1 : ((j.factorial * n.factorial : ℕ) : ℝ) ≤ (((j + n).factorial : ℕ) : ℝ) :=
        Nat.cast_le.mpr (nat_factorial_mul_le_factorial_add j n)
      push_cast at h1
      have hj1 : (1 : ℝ) ≤ (j.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos j)
      calc
        (n.factorial : ℝ) * (j.factorial : ℝ) = (j.factorial : ℝ) * (n.factorial : ℝ) :=
          mul_comm _ _
        _ ≤ ((j + n).factorial : ℝ) := h1
        _ = 1 * ((j + n).factorial : ℝ) := (one_mul _).symm
        _ ≤ (j.factorial : ℝ) * ((j + n).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hj1 (by positivity)
    rw [show (|κ| / 2) ^ (2 * j + n) = (|κ| / 2) ^ n * ((|κ| / 2) ^ 2) ^ j by
      rw [pow_add, pow_mul]; ring]
    calc
      (|κ| / 2) ^ n * ((|κ| / 2) ^ 2) ^ j / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))
        ≤ (|κ| / 2) ^ n * ((|κ| / 2) ^ 2) ^ j / ((n.factorial : ℝ) * (j.factorial : ℝ)) := by
          gcongr
      _ = (|κ| / 2) ^ n / (n.factorial : ℝ) * (((|κ| / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by
          ring
  have hnorm_sum : Summable fun j : ℕ ↦
      ‖(κ / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))‖ :=
    .of_nonneg_of_le (fun j ↦ norm_nonneg _) hbound hexp.summable
  calc
    |Real.besselI n κ|
      = ‖∑' j : ℕ, (κ / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))‖ := by
        rw [← hsum.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' j : ℕ, ‖(κ / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, (|κ| / 2) ^ n / (n.factorial : ℝ) *
          (((|κ| / 2) ^ 2) ^ j / (j.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hbound hexp.summable
    _ = (|κ| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|κ| / 2) ^ 2) := hexp.tsum_eq

/-- Super-exponential summability of polynomial moments of `bentonCoeff`:
$\sum_{n=0}^\infty (n + 1)^k |a_{n+1}| < \infty$ for every $k \in \mathbb{N}$ and
$\nu \in \mathbb{R}$. -/
theorem summable_pow_mul_abs_bentonCoeff (k : ℕ) (ν : ℝ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| := by
  let κ : ℝ := 1 / (2 * Real.pi * ν)
  have hpow_sum : Summable fun n : ℕ ↦
      ((2 : ℝ) ^ k * (|κ| / 2)) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (summable_nat_add_iff 1 (f := fun m : ℕ ↦
      ((2 : ℝ) ^ k * (|κ| / 2)) ^ m / (m.factorial : ℝ))).mpr
      (Real.summable_pow_div_factorial _)
  refine (hpow_sum.mul_left (Real.exp ((|κ| / 2) ^ 2))).of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ ?_)
  have hcoef : |bentonCoeff ν (n + 1)| = |Real.besselI ((n + 1 : ℕ) : ℝ) κ| := by
    rw [bentonCoeff_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.cast_add, Nat.cast_one]
  have hcast : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
  have hpow : ((n : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ k) ^ (n + 1) := by
    calc
      ((n : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ (n + 1)) ^ k := by gcongr
      _ = ((2 : ℝ) ^ k) ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
  rw [hcoef]
  have hb := abs_besselI_natCast_le (n + 1) κ
  calc
    ((n : ℝ) + 1) ^ k * |Real.besselI ((n + 1 : ℕ) : ℝ) κ|
      ≤ ((2 : ℝ) ^ k) ^ (n + 1) *
          ((|κ| / 2) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) * Real.exp ((|κ| / 2) ^ 2)) := by
        gcongr
    _ = Real.exp ((|κ| / 2) ^ 2) *
          (((2 : ℝ) ^ k * (|κ| / 2)) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) := by
        rw [mul_pow]; ring

/-- Summability of $|I_n(\kappa)|$ over $n \in \mathbb{N}$ for every $\kappa \in \mathbb{R}$. -/
theorem summable_abs_besselI_natCast (κ : ℝ) :
    Summable fun n : ℕ ↦ |Real.besselI n κ| := by
  refine ((Real.summable_pow_div_factorial (|κ| / 2)).mul_left
    (Real.exp ((|κ| / 2) ^ 2))).of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
  linarith [abs_besselI_natCast_le n κ]

/-- Leading-term lower bound $(\kappa / 2)^m / m! \le I_m(\kappa)$ for $\kappa > 0$ and
$m \in \mathbb{N}$. -/
theorem besselI_nat_ge_leading {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    (κ / 2) ^ m / (m.factorial : ℝ) ≤ Real.besselI m κ := by
  have h := le_hasSum (Real.hasSum_besselI_natCast m κ) 0 (fun j _ ↦ by positivity)
  simpa using h

/-! ### 3. Unified Fourier--Bessel mode series, heat equation, and mixed derivatives -/

/-- Upper bound $\exp(-\nu (n + 1)^2 \pi^2 t) \le 1$ for $\nu \ge 0$ and $t \ge 0$. -/
theorem exp_decay_le_one {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [show 0 ≤ ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t by positivity]

private lemma norm_bentonCosTerm_le (k : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (x : ℝ)
    (n : ℕ) :
    ‖bentonCosTerm k ν x t n‖ ≤ ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| := by
  rw [Real.norm_eq_abs, bentonCosTerm, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k), abs_of_pos (Real.exp_pos _)]
  calc
    ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        |Real.cos (((n : ℝ) + 1) * Real.pi * x)|
      ≤ ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| * 1 * 1 := by
        gcongr; exacts [exp_decay_le_one hν ht n, Real.abs_cos_le_one _]
    _ = ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| := by ring

private lemma norm_bentonSinTerm_le (k : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (x : ℝ)
    (n : ℕ) :
    ‖bentonSinTerm k ν x t n‖ ≤ ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| := by
  rw [Real.norm_eq_abs, bentonSinTerm, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k), abs_of_pos (Real.exp_pos _)]
  calc
    ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        |Real.sin (((n : ℝ) + 1) * Real.pi * x)|
      ≤ ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| * 1 * 1 := by
        gcongr; exacts [exp_decay_le_one hν ht n, Real.abs_sin_le_one _]
    _ = ((n : ℝ) + 1) ^ k * |bentonCoeff ν (n + 1)| := by ring

/-- Summability of `bentonCosTerm k ν x t` for $\nu \ge 0$ and $t \ge 0$. -/
theorem summable_bentonCosTerm (k : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (x : ℝ) :
    Summable (bentonCosTerm k ν x t) :=
  .of_norm_bounded (summable_pow_mul_abs_bentonCoeff k ν) (norm_bentonCosTerm_le k hν ht x)

/-- Summability of `bentonSinTerm k ν x t` for $\nu \ge 0$ and $t \ge 0$. -/
theorem summable_bentonSinTerm (k : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (x : ℝ) :
    Summable (bentonSinTerm k ν x t) :=
  .of_norm_bounded (summable_pow_mul_abs_bentonCoeff k ν) (norm_bentonSinTerm_le k hν ht x)

/-- Spatial derivative of `bentonCosSeries k ν · t` for $\nu \ge 0$ and $t \ge 0$. -/
theorem hasDerivAt_bentonCosSeries_space (k : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (x : ℝ) :
    HasDerivAt (fun y ↦ bentonCosSeries k ν y t)
      (-Real.pi * bentonSinSeries (k + 1) ν x t) x := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ bentonCosTerm k ν y t n
  let g' : ℕ → ℝ → ℝ := fun n y ↦ -Real.pi * bentonSinTerm (k + 1) ν y t n
  have hsum := hasDerivAt_tsum (g := g) (g' := g') (y₀ := 0)
    ((summable_pow_mul_abs_bentonCoeff (k + 1) ν).mul_left Real.pi)
    (fun n y ↦ by
      have hcos := (Real.hasDerivAt_cos (((n : ℝ) + 1) * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul (((n : ℝ) + 1) * Real.pi))
      exact (hcos.const_mul _).congr_deriv (by
        dsimp only [g', bentonSinTerm]; rw [pow_succ]; ring))
    (fun n y ↦ by
      dsimp only [g']
      rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (norm_bentonSinTerm_le (k + 1) hν ht y n) Real.pi_pos.le)
    (summable_bentonCosTerm k hν ht 0) x
  simpa only [g, g', tsum_mul_left, bentonCosSeries, bentonSinSeries] using hsum

/-- Spatial derivative of `bentonSinSeries k ν · t` for $\nu \ge 0$ and $t \ge 0$. -/
theorem hasDerivAt_bentonSinSeries_space (k : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (x : ℝ) :
    HasDerivAt (fun y ↦ bentonSinSeries k ν y t)
      (Real.pi * bentonCosSeries (k + 1) ν x t) x := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ bentonSinTerm k ν y t n
  let g' : ℕ → ℝ → ℝ := fun n y ↦ Real.pi * bentonCosTerm (k + 1) ν y t n
  have hsum := hasDerivAt_tsum (g := g) (g' := g') (y₀ := 0)
    ((summable_pow_mul_abs_bentonCoeff (k + 1) ν).mul_left Real.pi)
    (fun n y ↦ by
      have hsin := (Real.hasDerivAt_sin (((n : ℝ) + 1) * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul (((n : ℝ) + 1) * Real.pi))
      exact (hsin.const_mul _).congr_deriv (by
        dsimp only [g', bentonCosTerm]; rw [pow_succ]; ring))
    (fun n y ↦ by
      dsimp only [g']
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (norm_bentonCosTerm_le (k + 1) hν ht y n) Real.pi_pos.le)
    (summable_bentonSinTerm k hν ht 0) x
  simpa only [g, g', tsum_mul_left, bentonCosSeries, bentonSinSeries] using hsum

/-- Temporal derivative of `bentonCosSeries k ν x ·` on $(0, \infty)$ for $\nu \ge 0$. -/
theorem hasDerivAt_bentonCosSeries_time (k : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ bentonCosSeries k ν x s)
      (-ν * Real.pi ^ 2 * bentonCosSeries (k + 2) ν x t) t := by
  let g : ℕ → ℝ → ℝ := fun n s ↦ bentonCosTerm k ν x s n
  let g' : ℕ → ℝ → ℝ := fun n s ↦ -ν * Real.pi ^ 2 * bentonCosTerm (k + 2) ν x s n
  have hsum := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (y₀ := 1)
    ((summable_pow_mul_abs_bentonCoeff (k + 2) ν).mul_left (ν * Real.pi ^ 2))
    isOpen_Ioi isPreconnected_Ioi
    (fun n s _ ↦ by
      have hexp := (Real.hasDerivAt_exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * s)).comp s
        ((hasDerivAt_id s).const_mul (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2))
      exact ((hexp.const_mul _).mul_const _).congr_deriv (by
        dsimp only [g', bentonCosTerm]; rw [pow_add]; ring))
    (fun n s hs ↦ by
      dsimp only [g']
      rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hν,
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_bentonCosTerm_le (k + 2) hν hs.le x n)
        (by positivity))
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (summable_bentonCosTerm k hν zero_le_one x) ht
  simpa only [g, g', tsum_mul_left, bentonCosSeries] using hsum

/-- Temporal derivative of `bentonSinSeries k ν x ·` on $(0, \infty)$ for $\nu \ge 0$. -/
theorem hasDerivAt_bentonSinSeries_time (k : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ bentonSinSeries k ν x s)
      (-ν * Real.pi ^ 2 * bentonSinSeries (k + 2) ν x t) t := by
  let g : ℕ → ℝ → ℝ := fun n s ↦ bentonSinTerm k ν x s n
  let g' : ℕ → ℝ → ℝ := fun n s ↦ -ν * Real.pi ^ 2 * bentonSinTerm (k + 2) ν x s n
  have hsum := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (y₀ := 1)
    ((summable_pow_mul_abs_bentonCoeff (k + 2) ν).mul_left (ν * Real.pi ^ 2))
    isOpen_Ioi isPreconnected_Ioi
    (fun n s _ ↦ by
      have hexp := (Real.hasDerivAt_exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * s)).comp s
        ((hasDerivAt_id s).const_mul (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2))
      exact ((hexp.const_mul _).mul_const _).congr_deriv (by
        dsimp only [g', bentonSinTerm]; rw [pow_add]; ring))
    (fun n s hs ↦ by
      dsimp only [g']
      rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hν,
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_bentonSinTerm_le (k + 2) hν hs.le x n)
        (by positivity))
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (summable_bentonSinTerm k hν zero_le_one x) ht
  simpa only [g, g', tsum_mul_left, bentonSinSeries] using hsum

/-- Joint continuity of `bentonCosSeries k ν` on $\mathbb{R} \times [0, \infty)$ for $\nu \ge 0$. -/
theorem continuousOn_bentonCosSeries (k : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bentonCosSeries k ν p.1 p.2) (univ ×ˢ Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hterm : ∀ n : ℕ, Continuous fun p : (univ ×ˢ Ici (0 : ℝ) : Set (ℝ × ℝ)) ↦
      bentonCosTerm k ν p.1.1 p.1.2 n := fun n ↦ by dsimp only [bentonCosTerm]; fun_prop
  exact continuous_tsum hterm (summable_pow_mul_abs_bentonCoeff k ν)
    (fun n p ↦ norm_bentonCosTerm_le k hν p.2.2 p.1.1 n)

/-- Joint continuity of `bentonSinSeries k ν` on $\mathbb{R} \times [0, \infty)$ for $\nu \ge 0$. -/
theorem continuousOn_bentonSinSeries (k : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bentonSinSeries k ν p.1 p.2) (univ ×ˢ Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hterm : ∀ n : ℕ, Continuous fun p : (univ ×ˢ Ici (0 : ℝ) : Set (ℝ × ℝ)) ↦
      bentonSinTerm k ν p.1.1 p.1.2 n := fun n ↦ by dsimp only [bentonSinTerm]; fun_prop
  exact continuous_tsum hterm (summable_pow_mul_abs_bentonCoeff k ν)
    (fun n p ↦ norm_bentonSinTerm_le k hν p.2.2 p.1.1 n)

/-- Representation of `bentonHeatPotential` via `bentonCosSeries 0`. -/
theorem bentonHeatPotential_eq_cosSeries (ν x t : ℝ) :
    bentonHeatPotential ν x t = bentonCoeff ν 0 + 2 * bentonCosSeries 0 ν x t := by
  rw [bentonHeatPotential_apply, bentonCosSeries]
  exact congrArg (fun s ↦ bentonCoeff ν 0 + 2 * s) (tsum_congr fun n ↦ by simp [bentonCosTerm])

/-- Explicit first spatial derivative of `bentonHeatPotential` for $\nu \ge 0$ and $t \ge 0$. -/
theorem hasDerivAt_bentonHeatPotential_space {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y ↦ bentonHeatPotential ν y t)
      (-2 * Real.pi * ∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.sin (((n : ℝ) + 1) * Real.pi * x)) x := by
  have h :=
    ((hasDerivAt_bentonCosSeries_space 0 hν ht x).const_mul 2).const_add (bentonCoeff ν 0)
  simp_rw [← bentonHeatPotential_eq_cosSeries] at h
  refine h.congr_deriv ?_
  rw [bentonSinSeries]
  simp_rw [bentonSinTerm, zero_add, pow_one]
  ring

/-- Explicit second spatial derivative of `bentonHeatPotential` for $\nu \ge 0$ and $t \ge 0$. -/
theorem hasDerivAt_deriv_bentonHeatPotential_space {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (deriv (fun y ↦ bentonHeatPotential ν y t))
      (-2 * Real.pi ^ 2 * bentonCosSeries 2 ν x t) x := by
  have heq : deriv (fun y ↦ bentonHeatPotential ν y t) =
      fun y ↦ -2 * Real.pi * bentonSinSeries 1 ν y t := by
    ext y
    have h :=
      ((hasDerivAt_bentonCosSeries_space 0 hν ht y).const_mul 2).const_add (bentonCoeff ν 0)
    simp_rw [← bentonHeatPotential_eq_cosSeries] at h
    rw [h.deriv]; ring
  rw [heq]
  exact ((hasDerivAt_bentonSinSeries_space 1 hν ht x).const_mul (-2 * Real.pi)).congr_deriv
    (by ring)

/-- Explicit third spatial derivative of `bentonHeatPotential` for $\nu \ge 0$ and $t \ge 0$. -/
theorem hasDerivAt_deriv_deriv_bentonHeatPotential_space {ν t : ℝ} (hν : 0 ≤ ν)
    (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (deriv (deriv (fun y ↦ bentonHeatPotential ν y t)))
      (2 * Real.pi ^ 3 * bentonSinSeries 3 ν x t) x := by
  have heq : deriv (deriv (fun y ↦ bentonHeatPotential ν y t)) =
      fun y ↦ -2 * Real.pi ^ 2 * bentonCosSeries 2 ν y t :=
    funext fun y ↦ (hasDerivAt_deriv_bentonHeatPotential_space hν ht y).deriv
  rw [heq]
  exact ((hasDerivAt_bentonCosSeries_space 2 hν ht x).const_mul (-2 * Real.pi ^ 2)).congr_deriv
    (by ring)

/-- Spatial differentiability of `bentonHeatPotential` for $\nu \ge 0$ and $t \ge 0$. -/
theorem differentiableAt_bentonHeatPotential_space {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ bentonHeatPotential ν y t) x :=
  (hasDerivAt_bentonHeatPotential_space hν ht x).differentiableAt

/-- Second spatial differentiability of `bentonHeatPotential` for $\nu \ge 0$ and $t \ge 0$. -/
theorem differentiableAt_deriv_bentonHeatPotential_space {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (x : ℝ) :
    DifferentiableAt ℝ (deriv (fun y ↦ bentonHeatPotential ν y t)) x :=
  (hasDerivAt_deriv_bentonHeatPotential_space hν ht x).differentiableAt

/-- Third spatial differentiability of `bentonHeatPotential` for $\nu \ge 0$ and $t \ge 0$. -/
theorem differentiableAt_deriv_deriv_bentonHeatPotential_space {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (x : ℝ) :
    DifferentiableAt ℝ (deriv (deriv (fun y ↦ bentonHeatPotential ν y t))) x :=
  (hasDerivAt_deriv_deriv_bentonHeatPotential_space hν ht x).differentiableAt

/-- Temporal differentiability of `bentonHeatPotential` on $(0, \infty)$ for $\nu \ge 0$. -/
theorem differentiableAt_bentonHeatPotential_time {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ bentonHeatPotential ν x s) t := by
  have h := ((hasDerivAt_bentonCosSeries_time 0 hν x ht).const_mul 2).const_add (bentonCoeff ν 0)
  simp_rw [← bentonHeatPotential_eq_cosSeries] at h
  exact h.differentiableAt

/-- Temporal differentiability of $\partial_x \theta_\nu$ on $(0, \infty)$ for $\nu \ge 0$. -/
theorem differentiableAt_deriv_space_bentonHeatPotential_time {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ bentonHeatPotential ν y s) x) t := by
  have h := (hasDerivAt_bentonSinSeries_time 1 hν x ht).const_mul (-2 * Real.pi)
  have heq : (fun s ↦ -2 * Real.pi * bentonSinSeries 1 ν x s) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun y ↦ bentonHeatPotential ν y s) x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hd := ((hasDerivAt_bentonCosSeries_space 0 hν hs.le x).const_mul 2).const_add
      (bentonCoeff ν 0)
    simp_rw [← bentonHeatPotential_eq_cosSeries] at hd
    rw [hd.deriv]; ring
  exact (h.congr_of_eventuallyEq heq.symm).differentiableAt

/-- Exact heat equation $\partial_t \theta_\nu = \nu \partial_{xx} \theta_\nu$ on
$\mathbb{R} \times (0, \infty)$ for $\nu \ge 0$. -/
theorem bentonHeatPotential_heat_eq {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ bentonHeatPotential ν x s) t =
      ν * deriv (deriv (fun y ↦ bentonHeatPotential ν y t)) x := by
  have ht_d := ((hasDerivAt_bentonCosSeries_time 0 hν x ht).const_mul 2).const_add
    (bentonCoeff ν 0)
  simp_rw [← bentonHeatPotential_eq_cosSeries] at ht_d
  rw [ht_d.deriv, (hasDerivAt_deriv_bentonHeatPotential_space hν ht.le x).deriv]
  ring

/-- Mixed partial derivative symmetry
$\partial_t \partial_x \theta_\nu(x, t) = \partial_x \partial_t \theta_\nu(x, t)$ on
$\mathbb{R} \times (0, \infty)$ for $\nu \ge 0$. -/
theorem bentonHeatPotential_mixed_deriv_eq {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ deriv (fun y ↦ bentonHeatPotential ν y s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ bentonHeatPotential ν y s) t) x := by
  have hxt_d := (hasDerivAt_bentonSinSeries_time 1 hν x ht).const_mul (-2 * Real.pi)
  have heq : (fun s ↦ -2 * Real.pi * bentonSinSeries 1 ν x s) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun y ↦ bentonHeatPotential ν y s) x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hd := ((hasDerivAt_bentonCosSeries_space 0 hν hs.le x).const_mul 2).const_add
      (bentonCoeff ν 0)
    simp_rw [← bentonHeatPotential_eq_cosSeries] at hd
    rw [hd.deriv]; ring
  have hxt := (hxt_d.congr_of_eventuallyEq heq.symm).deriv
  have heqx : (fun y ↦ deriv (fun s ↦ bentonHeatPotential ν y s) t) =
      fun y ↦ ν * deriv (deriv (fun z ↦ bentonHeatPotential ν z t)) y :=
    funext fun y ↦ bentonHeatPotential_heat_eq hν y ht
  rw [hxt, heqx,
    deriv_const_mul ν
      (hasDerivAt_deriv_deriv_bentonHeatPotential_space hν ht.le x).differentiableAt,
    (hasDerivAt_deriv_deriv_bentonHeatPotential_space hν ht.le x).deriv]
  ring

/-- Joint continuity of `bentonHeatPotential` on $\mathbb{R} \times [0, \infty)$. -/
theorem continuousOn_bentonHeatPotential {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bentonHeatPotential ν p.1 p.2) (univ ×ˢ Ici 0) := by
  have heq : (fun p : ℝ × ℝ ↦ bentonHeatPotential ν p.1 p.2) =
      fun p ↦ bentonCoeff ν 0 + 2 * bentonCosSeries 0 ν p.1 p.2 :=
    funext fun p ↦ bentonHeatPotential_eq_cosSeries ν p.1 p.2
  rw [heq]
  exact continuousOn_const.add (continuousOn_const.mul (continuousOn_bentonCosSeries 0 hν))

/-- Joint continuity of $\partial_x \theta_\nu$ on $\mathbb{R} \times [0, \infty)$. -/
theorem continuousOn_deriv_space_bentonHeatPotential {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ bentonHeatPotential ν y p.2) p.1)
      (univ ×ˢ Ici 0) := by
  refine ((continuousOn_bentonSinSeries 1 hν).const_mul (-2 * Real.pi)).congr ?_
  intro p hp
  have hd := ((hasDerivAt_bentonCosSeries_space 0 hν hp.2 p.1).const_mul 2).const_add
    (bentonCoeff ν 0)
  simp_rw [← bentonHeatPotential_eq_cosSeries] at hd
  dsimp only
  rw [hd.deriv]
  ring

/-- Joint continuity of $\partial_{xx} \theta_\nu$ on $\mathbb{R} \times [0, \infty)$. -/
theorem continuousOn_deriv_deriv_space_bentonHeatPotential {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ bentonHeatPotential ν y p.2)) p.1)
      (univ ×ˢ Ici 0) := by
  refine ((continuousOn_bentonCosSeries 2 hν).const_mul (-2 * Real.pi ^ 2)).congr ?_
  intro p hp
  dsimp only
  rw [(hasDerivAt_deriv_bentonHeatPotential_space hν hp.2 p.1).deriv]

/-! ### 4. Initial Fourier--Bessel expansion and parabolic minimum principle -/

/-- Sign-shift identity $\cos(\theta + n \pi) = (-1)^n \cos\theta$. -/
theorem cos_add_nat_mul_pi (θ : ℝ) (n : ℕ) :
    Real.cos (θ + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show θ + ((n : ℝ) + 1) * Real.pi = (θ + (n : ℝ) * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, ih, pow_succ']
    ring

private lemma hasSum_exp_mul_cos_fourier (κ θ : ℝ) :
    HasSum (fun k : ℤ ↦ Real.besselI k.natAbs κ * Real.cos ((k : ℝ) * θ))
      (Real.exp (κ * Real.cos θ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g : ℝ → ℂ := fun t ↦ (Real.exp (κ * Real.cos t) : ℂ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    simp only [g, Real.cos_add_two_pi]
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hg_per.lift,
      (QuotientAddGroup.isQuotientMap_mk
        (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr
        (by simpa only [Function.comp_def, hg_per.lift_coe] using hg_cont)⟩
  have hG_coe : ∀ t : ℝ, G (t : AddCircle (2 * Real.pi)) = g t := hg_per.lift_coe
  have hcoeff : ∀ k : ℤ, fourierCoeff G k = (Real.besselI k.natAbs κ : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral G k (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    have hint : ∫ t in (-Real.pi)..Real.pi,
        fourier (T := 2 * Real.pi) (-k) (t : AddCircle (2 * Real.pi)) •
          G (t : AddCircle (2 * Real.pi)) =
        ∫ t in (-Real.pi)..Real.pi,
          (Real.exp (κ * Real.cos t) : ℂ) *
            Complex.exp (((-k : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hG_coe, smul_eq_mul, fourier_coe_apply]
      dsimp only [g]; rw [mul_comm]; congr 2; push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    rw [hint, Real.integral_exp_mul_cos_mul_cexp κ (-k), Int.natAbs_neg, Complex.real_smul]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have hsum_coeff : Summable (fourierCoeff G) := by
    rw [show fourierCoeff G = fun k : ℤ ↦ (Real.besselI k.natAbs κ : ℂ) from funext hcoeff,
      summable_int_iff_summable_nat_and_neg]
    exact ⟨(summable_abs_besselI_natCast κ).of_norm_bounded fun n ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, Int.natAbs_natCast],
      (summable_abs_besselI_natCast κ).of_norm_bounded fun n ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, Int.natAbs_neg, Int.natAbs_natCast]⟩
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (θ : AddCircle (2 * Real.pi))
  rw [hG_coe] at hpt
  have hre := Complex.reCLM.hasSum hpt
  simp only [Complex.reCLM_apply, g, Complex.ofReal_re] at hre
  refine hre.congr_fun fun k ↦ ?_
  rw [hcoeff, smul_eq_mul, fourier_coe_apply]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ)) /
      ((2 * Real.pi : ℝ) : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma tsum_int_even_eq {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k) (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  let e : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ :=
    { toFun := Sum.elim (fun _ ↦ 0) (Sum.elim (fun n ↦ ((n + 1 : ℕ) : ℤ)) Int.negSucc)
      invFun := fun k ↦ match k with
        | 0 => Sum.inl ()
        | (n + 1 : ℕ) => Sum.inr (Sum.inl n)
        | Int.negSucc n => Sum.inr (Sum.inr n)
      left_inv := by rintro (⟨⟩ | n | n) <;> rfl
      right_inv := by intro k; rcases k with (_ | n) | n <;> rfl }
  have hsum_e : HasSum (f ∘ e) (∑' k : ℤ, f k) := (e.hasSum_iff).mpr hf.hasSum
  have hf_pos : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    hf.comp_injective fun a b h ↦ by omega
  have hf_neg : Summable fun n : ℕ ↦ f (Int.negSucc n) :=
    hf.comp_injective fun a b h ↦ by omega
  let g1 : Unit ⊕ (ℕ ⊕ ℕ) → ℝ := Sum.elim (fun _ : Unit ↦ f 0)
    (Sum.elim (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) (fun n : ℕ ↦ f (Int.negSucc n)))
  let g2 : ℕ ⊕ ℕ → ℝ :=
    Sum.elim (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) (fun n : ℕ ↦ f (Int.negSucc n))
  have hsum1 : HasSum g1 (f 0 + ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) +
      ∑' n : ℕ, f (Int.negSucc n))) :=
    HasSum.sum (f := g1) (by simp [g1]) (HasSum.sum (f := g2) hf_pos.hasSum hf_neg.hasSum)
  have hsum_eq : (f ∘ e) = g1 := by ext (⟨⟩ | n | n) <;> rfl
  rw [hsum_eq] at hsum_e
  have huniq := hsum_e.unique hsum1
  have hneg_eq : ∑' n : ℕ, f (Int.negSucc n) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    congr 1; ext n; rw [Int.negSucc_eq]
    have hcast : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hcast, heven]
  linarith

/-- Initial Fourier--Bessel identity:
$\theta_\nu(x, 0) = \exp(-\cos(\pi x) / (2\pi\nu))$ for all $\nu \in \mathbb{R}$ and
$x \in \mathbb{R}$. -/
theorem bentonHeatPotential_zero_time (ν x : ℝ) :
    bentonHeatPotential ν x 0 = Real.exp (-Real.cos (Real.pi * x) / (2 * Real.pi * ν)) := by
  let κ : ℝ := 1 / (2 * Real.pi * ν)
  let θ : ℝ := Real.pi * x + Real.pi
  have hsum := hasSum_exp_mul_cos_fourier κ θ
  have heven : ∀ k : ℤ,
      Real.besselI k.natAbs κ * Real.cos ((k : ℝ) * θ) =
        Real.besselI (-k).natAbs κ * Real.cos (((-k : ℤ) : ℝ) * θ) := fun k ↦ by
    rw [Int.natAbs_neg, Int.cast_neg, neg_mul, Real.cos_neg]
  have htsum :=
    hsum.tsum_eq.symm.trans (tsum_int_even_eq (fun k ↦ (heven k).symm) hsum.summable)
  rw [Real.cos_add_pi,
    show κ * -Real.cos (Real.pi * x) = -Real.cos (Real.pi * x) / (2 * Real.pi * ν)
      by dsimp only [κ]; ring] at htsum
  rw [htsum, bentonHeatPotential_apply]
  congr 1
  · simp [bentonCoeff_apply, κ]
  · congr 1
    refine tsum_congr fun n ↦ ?_
    rw [mul_zero, Real.exp_zero, mul_one, bentonCoeff_apply, Int.natAbs_natCast, Int.cast_natCast]
    have hmul : (((n + 1 : ℕ) : ℝ)) * θ =
        ((n : ℝ) + 1) * Real.pi * x + ((n + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp only [θ]; push_cast; ring
    rw [hmul, cos_add_nat_mul_pi]; push_cast; ring

/-- $2$-periodicity in space of `bentonHeatPotential`. -/
theorem bentonHeatPotential_add_two (ν x t : ℝ) :
    bentonHeatPotential ν (x + 2) t = bentonHeatPotential ν x t := by
  simp only [bentonHeatPotential_apply]
  congr 3; ext n
  rw [show ((n : ℝ) + 1) * Real.pi * (x + 2) =
      ((n : ℝ) + 1) * Real.pi * x + (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi]

private lemma bentonHeatPotential_sub_int_mul_two (ν x t : ℝ) (k : ℤ) :
    bentonHeatPotential ν (x - (k : ℝ) * 2) t = bentonHeatPotential ν x t := by
  have hnat : ∀ y : ℝ, ∀ n : ℕ, bentonHeatPotential ν (y + (n : ℝ) * 2) t =
      bentonHeatPotential ν y t := by
    intro y n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [show y + ((n : ℝ) + 1) * 2 = (y + (n : ℝ) * 2) + 2 by ring,
        bentonHeatPotential_add_two, ih]
  cases k with
  | ofNat n =>
    have h := hnat (x - (n : ℝ) * 2) n; rw [sub_add_cancel] at h; exact h.symm
  | negSucc n =>
    rw [Int.cast_negSucc]; push_cast
    rw [show x - (-((n : ℝ) + 1) * 2) = x + (((n + 1 : ℕ) : ℝ) * 2) by push_cast; ring]
    exact hnat x (n + 1)

private lemma second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀) (hf1 : ∀ y, DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (deriv f) x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  by_contra hlt; push Not at hlt
  have hderiv0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hev0 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h⁻¹ • (deriv f (x₀ + h) - deriv f x₀) ∈ Iio (0 : ℝ) :=
    Filter.mem_map.mp (hf2.hasDerivAt.tendsto_slope_zero_right (Iio_mem_nhds hlt))
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ * (deriv f (x₀ + h) - deriv f x₀) < 0 :=
    hev0.mono fun h hh ↦ by simpa only [smul_eq_mul, mem_Iio] using hh
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ0, hδ⟩ := hev
  obtain ⟨r, hr0, hr_min⟩ := Metric.eventually_nhds_iff.mp hmin
  let η : ℝ := min (δ / 2) (r / 2)
  have hη0 : 0 < η := lt_min (half_pos hδ0) (half_pos hr0)
  have hle_min : f x₀ ≤ f (x₀ + η) := hr_min (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη0]
    exact (min_le_right _ _).trans_lt (half_lt_self hr0))
  obtain ⟨c, hc, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope f (deriv f) (lt_add_of_pos_right _ hη0)
      (fun y _ ↦ (hf1 y).continuousAt.continuousWithinAt) (fun y _ ↦ (hf1 y).hasDerivAt)
  have hc_sub : 0 < c - x₀ := sub_pos.mpr hc.1
  have hslope_neg := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_sub]
    exact (sub_lt_iff_lt_add'.mpr hc.2).trans_le ((min_le_left _ _).trans (half_lt_self hδ0).le))
    hc_sub
  rw [show x₀ + (c - x₀) = c by ring, hderiv0, sub_zero] at hslope_neg
  have hderiv_neg : deriv f c < 0 := (mul_neg_iff.mp hslope_neg).elim
    (fun h ↦ h.2) (fun h ↦ absurd (inv_pos.mpr hc_sub) (not_lt.mpr h.1.le))
  have hlt_sub : (f (x₀ + η) - f x₀) / (x₀ + η - x₀) < 0 := by rw [← hc_eq]; exact hderiv_neg
  rw [add_sub_cancel_left] at hlt_sub
  have hf_lt : f (x₀ + η) - f x₀ < 0 := (div_neg_iff.mp hlt_sub).elim
    (fun h ↦ absurd hη0 (not_lt.mpr h.2.le)) (fun h ↦ h.1)
  linarith

private lemma deriv_nonpos_of_isMinOn_Icc_right {g : ℝ → ℝ} {T t₀ : ℝ}
    (ht0 : 0 < t₀) (htT : t₀ ≤ T) (hmin : IsMinOn g (Icc 0 T) t₀)
    (hg : DifferentiableAt ℝ g t₀) :
    deriv g t₀ ≤ 0 := by
  have hten : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 (deriv g t₀)) :=
    hg.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono _ (fun _ (hy : _ < t₀) ↦ ne_of_lt hy))
  refine le_of_tendsto hten ?_
  filter_upwards [Ico_mem_nhdsLT ht0] with y hy
  rw [slope, vsub_eq_sub, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr hy.2.le))
    (sub_nonneg.mpr (hmin ⟨hy.1, hy.2.le.trans htT⟩))

/-- **Parabolic minimum principle**: for all $\nu > 0$, $x \in \mathbb{R}$, and $t \ge 0$,
$\exp(-1 / (2 \pi \nu)) \le \theta_\nu(x, t)$. -/
theorem exp_neg_inv_le_bentonHeatPotential {ν : ℝ} (hν : 0 < ν) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (-1 / (2 * Real.pi * ν)) ≤ bentonHeatPotential ν x t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bentonHeatPotential_zero_time]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [Real.cos_le_one (Real.pi * x)]
  · by_contra hlt; push Not at hlt
    let m : ℝ := Real.exp (-1 / (2 * Real.pi * ν))
    let ε : ℝ := (m - bentonHeatPotential ν x t) / (2 * t)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let w : ℝ × ℝ → ℝ := fun p ↦ bentonHeatPotential ν p.1 p.2 + ε * p.2
    let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) t
    have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, ht⟩⟩
    have hK_sub : K ⊆ univ ×ˢ Ici (0 : ℝ) := by
      intro p hp; exact ⟨mem_univ _, hp.2.1⟩
    have hw_cont : ContinuousOn w K :=
      ((continuousOn_bentonHeatPotential hν.le).mono hK_sub).add
        (continuous_const.mul continuous_snd).continuousOn
    obtain ⟨⟨x₀, t₀⟩, hp₀, hp₀_min⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_ne hw_cont
    have hw_glob : ∀ y : ℝ, ∀ s ∈ Icc (0 : ℝ) t, w (x₀, t₀) ≤ w (y, s) := by
      intro y s hs
      let k : ℤ := ⌊(y + 1) / 2⌋
      have hk1 : (k : ℝ) ≤ (y + 1) / 2 := Int.floor_le _
      have hk2 : (y + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hper : w (y - (k : ℝ) * 2, s) = w (y, s) := by
        dsimp only [w]; rw [bentonHeatPotential_sub_int_mul_two ν y s k]
      exact hper ▸ hp₀_min ⟨⟨by linarith, by linarith⟩, hs⟩
    rcases eq_or_lt_of_le hp₀.2.1 with ht₀_zero | ht₀_pos
    · have h0 : m ≤ bentonHeatPotential ν x₀ 0 := by
        rw [bentonHeatPotential_zero_time]
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
        linarith [Real.cos_le_one (Real.pi * x₀)]
      have hmin_x : w (x₀, 0) ≤ w (x, t) := by
        have h1 := hw_glob x t ⟨ht, le_rfl⟩
        have ht0' : t₀ = 0 := ht₀_zero.symm
        rwa [ht0'] at h1
      dsimp only [w] at hmin_x
      rw [mul_zero, add_zero] at hmin_x
      have hεt : ε * t = (m - bentonHeatPotential ν x t) / 2 := by
        dsimp only [ε]; field_simp [ht_pos.ne']
      linarith
    · have hmin_x : IsLocalMin (fun y ↦ bentonHeatPotential ν y t₀) x₀ :=
        Filter.Eventually.of_forall fun y ↦ by
          have hle := hw_glob y t₀ hp₀.2; dsimp only [w] at hle; linarith
      have hxx_nonneg : 0 ≤ deriv (deriv (fun y ↦ bentonHeatPotential ν y t₀)) x₀ :=
        second_deriv_nonneg_of_isLocalMin hmin_x
          (fun y ↦ differentiableAt_bentonHeatPotential_space hν.le hp₀.2.1 y)
          (differentiableAt_deriv_bentonHeatPotential_space hν.le hp₀.2.1 x₀)
      have hd_t :=
        ((hasDerivAt_bentonCosSeries_time 0 hν.le x₀ ht₀_pos).const_mul 2).const_add
          (bentonCoeff ν 0)
      simp_rw [← bentonHeatPotential_eq_cosSeries] at hd_t
      have hd_w : HasDerivAt (fun s ↦ w (x₀, s))
          (deriv (fun s ↦ bentonHeatPotential ν x₀ s) t₀ + ε) t₀ := by
        have hd := hd_t.fun_add ((hasDerivAt_id' t₀).const_mul ε)
        simpa only [w, mul_one, hd_t.deriv] using hd
      have ht_nonpos := deriv_nonpos_of_isMinOn_Icc_right ht₀_pos hp₀.2.2
        (fun s hs ↦ hw_glob x₀ s hs) hd_w.differentiableAt
      rw [hd_w.deriv, bentonHeatPotential_heat_eq hν.le x₀ ht₀_pos] at ht_nonpos
      linarith [mul_nonneg hν.le hxx_nonneg]

/-- Strict positivity of `bentonHeatPotential` everywhere on $\mathbb{R} \times [0, \infty)$ for
$\nu > 0$. -/
theorem bentonHeatPotential_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < bentonHeatPotential ν x t :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_inv_le_bentonHeatPotential hν x ht)

/-- Nonvanishing of `bentonHeatPotential` on $\mathbb{R} \times [0, \infty)$ for $\nu > 0$. -/
theorem bentonHeatPotential_ne_zero {ν : ℝ} (hν : 0 < ν) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bentonHeatPotential ν x t ≠ 0 :=
  (bentonHeatPotential_pos hν x ht).ne'

end Papers.arxiv_2409_20101
