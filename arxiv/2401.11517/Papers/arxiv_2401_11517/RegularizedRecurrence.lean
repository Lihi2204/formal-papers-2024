module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Shoom, "Computation of the
   Schläfli Function", arXiv:2401.11517, https://arxiv.org/abs/2401.11517, DOI:
   https://doi.org/10.1109/tit.2024.3511134. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11517.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Branch-Point Expansions and Regularized ODE Recurrence for the Schläfli Function

This module formalizes the complex branch-point expansions, parity normalization factors,
regularized first-order differential recurrence, affine Chebyshev-interval shift, seed functions,
and integral-equation representation from Section 3 of A. A. Shoom, *Computation of the Schläfli
Function* (`arXiv:2401.11517`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_11517.puiseux_laurent_expansion_of_algebraic_branch`: existence and
  uniqueness of the convergent Puiseux--Laurent expansion of an order-$p$ algebraic branch on a
  punctured disk.
* `Papers.arxiv_2401_11517.complexShiftedWeightFn`,
  `Papers.arxiv_2401_11517.complexShiftedRegFn`,
  `Papers.arxiv_2401_11517.complexSchlafliFn`: complex analytic continuations of $G_n$, $Q_n$,
  and $f_n$, together with holomorphy on $\{w \in \mathbb{C} : -3/2 < \mathrm{Re}(w)\}$ and
  compatibility with the real functions on $[-1, +\infty)$ and $[n - 1, +\infty)$.
* `Papers.arxiv_2401_11517.isAlgebraicBranchOnAnnulus_complexSchlafliFn`,
  `Papers.arxiv_2401_11517.exists_hasSum_complexSchlafliFn_ball`: algebraic branch order and
  convergent fractional power-series expansion of $f_n(z)$ on $|z - n + 1| < 1$.
* `Papers.arxiv_2401_11517.schlafliFn_eq_even_reg`,
  `Papers.arxiv_2401_11517.schlafliFn_eq_odd_reg`: parity-dependent branch-point factorizations
  expressing $f_n(x)$ via $(x - n + 1)^{(n - 1)/2} q_n(x)$ on $[n - 1, +\infty)$.
* `Papers.arxiv_2401_11517.regularized_schlafli_ode`,
  `Papers.arxiv_2401_11517.shifted_regularized_ode`,
  `Papers.arxiv_2401_11517.shiftedRegFn_eq_integral`: first-order differential recurrence for
  $q_n$ and $Q_n$, plus the integral representation of $Q_n$ on $[-1, +\infty)$.
* `Papers.arxiv_2401_11517.regularized_schlafli_ode_unshifted_rhs_false_at_four`: compiling
  disproof of the unshifted right-hand side $g_n(x) q_{n-2}(x)$ at $n = 4, x = 4$.

## Source correspondence

* `main.tex` (`arXiv:2401.11517`, Section 3):
  - `THEOREM` `\label{2.0}` (`main.tex:159-165`):
    `puiseux_laurent_expansion_of_algebraic_branch`.
  - `\label{2.1}`, `\label{2.1a}` (`main.tex:166-174`):
    `isAlgebraicBranchOnAnnulus_complexSchlafliFn_two`,
    `exists_hasSum_complexSchlafliFn_two_ball_one`, `schlafliRegFn_two_of_one_lt`,
    `schlafliRegFn_two_one`, `continuousOn_schlafliRegFn_two`.
  - `\label{2.2}` (`main.tex:174-178`): `exists_hasSum_complexSchlafliFn_ball`,
    `isAlgebraicBranchOnAnnulus_complexSchlafliFn`.
  - `\label{2.3a}`, `\label{2.3b}` (`main.tex:179-183`): `schlafliFn_eq_even_reg`,
    `schlafliFn_eq_odd_reg`, `schlafliFn_eq_reg_mul`.
  - `\label{2.4}`, `\label{2.5}` (`main.tex:183-190`): `regularized_schlafli_ode`,
    `regularized_schlafli_ode_unshifted_rhs_false_at_four`.
  - `\label{2.8}`--`\label{2.12}` (`main.tex:202-221`): `affineShift_sub_two`,
    `shifted_regularized_ode`, `shiftedRegFn_two_of_gt_neg_one`,
    `shiftedRegFn_three_of_gt_neg_one`, `shiftedRegFn_eq_integral`.

## Formalization Notes

* In `\label{2.4}` (`main.tex:185` in `arXiv:2401.11517`), the right-hand side is printed as
  $g_n(x) q_{n-2}(x)$ instead of $g_n(x) q_{n-2}(x - 2)$ (the shift $x_{n-2} = x_n - 2$ is then
  correctly restored in `\label{2.9}`--`\label{2.10}`). Theorem
  `regularized_schlafli_ode` proves the corrected identity with $q_{n-2}(x - 2)$, while
  `regularized_schlafli_ode_unshifted_rhs_false_at_four` disproves the unshifted equation at
  $n = 4, x = 4$. See `README.md#formalization-notes` (Item 1).
-/

public section

namespace Papers.arxiv_2401_11517

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ### Puiseux--Laurent theorem and complex analytic continuations -/

/-- Every order-$p$ algebraic branch $f$ on a punctured disk $0 < |z - a| < r$ admits a unique
bi-infinite sequence of coefficients $c : \mathbb{Z} \to \mathbb{C}$ whose Puiseux--Laurent series
$\sum_{k \in \mathbb{Z}} c_k (z - a)^{k/p}$ converges to $f(z)$ throughout $0 < |z - a| < r$. -/
theorem puiseux_laurent_expansion_of_algebraic_branch {f : ℂ → ℂ} {a : ℂ} {r : ℝ} {p : ℕ}
    (hf : Complex.IsAlgebraicBranchOnAnnulus f a r p) :
    ∃! c : ℤ → ℂ, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r →
      HasSum (fun k : ℤ ↦ c k * (z - a) ^ ((k : ℂ) / (p : ℂ))) (f z) :=
  hf.existsUnique_hasSum

/-- Complex analytic continuation of the shifted ODE weight function
$G_n(w) = \frac{(n - 1)^2 \sqrt{n(n - 2)}}{(w + n) \sqrt{(w + n)^2 - 1}}$. -/
noncomputable def complexShiftedWeightFn (n : ℕ) (w : ℂ) : ℂ :=
  ((((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) : ℝ) : ℂ) /
    ((w + (n : ℂ)) * Complex.sqrt ((w + (n : ℂ)) ^ 2 - 1))

/-- Unapplied definitional unfolding of `complexShiftedWeightFn`. -/
theorem complexShiftedWeightFn_def (n : ℕ) :
    complexShiftedWeightFn n = fun w ↦
      ((((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) : ℝ) : ℂ) /
        ((w + (n : ℂ)) * Complex.sqrt ((w + (n : ℂ)) ^ 2 - 1)) := by rfl

@[simp, grind =]
theorem complexShiftedWeightFn_apply (n : ℕ) (w : ℂ) :
    complexShiftedWeightFn n w =
      ((((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) : ℝ) : ℂ) /
        ((w + (n : ℂ)) * Complex.sqrt ((w + (n : ℂ)) ^ 2 - 1)) := by rfl

/-- Complex analytic continuation of the shifted regularized Schläfli function $Q_n(w)$, defined
from the seed functions at $n \in \{2, 3\}$ and the recursive parametric integral representation
for $n \ge 4$. -/
noncomputable def complexShiftedRegFn : ℕ → ℂ → ℂ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 1
  | 2 => fun w ↦ Complex.arcsecReg (w + 2)
  | 3 => fun w ↦
      if w = -1 then 1
      else (2 * Complex.ofReal (Real.sqrt 3) / (w + 1)) *
        (Complex.arcsec (w + 3) - (Real.pi : ℂ) / 3)
  | p + 4 => fun w ↦
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
        (s ^ (((p : ℝ) + 1) / 2) : ℝ) •
          (complexShiftedWeightFn (p + 4) (-1 + (1 + w) * (s : ℂ)) *
            complexShiftedRegFn (p + 2) (-1 + (1 + w) * (s : ℂ)))

/-- Unapplied definitional unfolding of `complexShiftedRegFn` at $n = 0$. -/
theorem complexShiftedRegFn_zero_def : complexShiftedRegFn 0 = fun _ ↦ 1 := by rfl

/-- Unapplied definitional unfolding of `complexShiftedRegFn` at $n = 1$. -/
theorem complexShiftedRegFn_one_def : complexShiftedRegFn 1 = fun _ ↦ 1 := by rfl

/-- Unapplied definitional unfolding of `complexShiftedRegFn` at $n = 2$. -/
theorem complexShiftedRegFn_two_def :
    complexShiftedRegFn 2 = fun w ↦ Complex.arcsecReg (w + 2) := by rfl

/-- Unapplied definitional unfolding of `complexShiftedRegFn` at $n = 3$. -/
theorem complexShiftedRegFn_three_def :
    complexShiftedRegFn 3 = fun w ↦
      if w = -1 then 1
      else (2 * Complex.ofReal (Real.sqrt 3) / (w + 1)) *
        (Complex.arcsec (w + 3) - (Real.pi : ℂ) / 3) := by rfl

/-- Unapplied definitional unfolding of `complexShiftedRegFn` at $p + 4$. -/
theorem complexShiftedRegFn_add_four_def (p : ℕ) :
    complexShiftedRegFn (p + 4) = fun w ↦
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
        (s ^ (((p : ℝ) + 1) / 2) : ℝ) •
          (complexShiftedWeightFn (p + 4) (-1 + (1 + w) * (s : ℂ)) *
            complexShiftedRegFn (p + 2) (-1 + (1 + w) * (s : ℂ))) := by rfl

@[simp, grind =]
theorem complexShiftedRegFn_zero (w : ℂ) : complexShiftedRegFn 0 w = 1 := by rfl

@[simp, grind =]
theorem complexShiftedRegFn_one (w : ℂ) : complexShiftedRegFn 1 w = 1 := by rfl

@[simp, grind =]
theorem complexShiftedRegFn_two_apply (w : ℂ) :
    complexShiftedRegFn 2 w = Complex.arcsecReg (w + 2) := by rfl

@[simp, grind =]
theorem complexShiftedRegFn_three_apply (w : ℂ) :
    complexShiftedRegFn 3 w =
      if w = -1 then 1
      else (2 * Complex.ofReal (Real.sqrt 3) / (w + 1)) *
        (Complex.arcsec (w + 3) - (Real.pi : ℂ) / 3) := by rfl

@[simp, grind =]
theorem complexShiftedRegFn_add_four_apply (p : ℕ) (w : ℂ) :
    complexShiftedRegFn (p + 4) w =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
        (s ^ (((p : ℝ) + 1) / 2) : ℝ) •
          (complexShiftedWeightFn (p + 4) (-1 + (1 + w) * (s : ℂ)) *
            complexShiftedRegFn (p + 2) (-1 + (1 + w) * (s : ℂ))) := by rfl

/-- Recursive integral formula for `complexShiftedRegFn n w` when $n \ge 4$. -/
theorem complexShiftedRegFn_of_four_le {n : ℕ} (hn : 4 ≤ n) (w : ℂ) :
    complexShiftedRegFn n w =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
        (s ^ (((n : ℝ) - 3) / 2) : ℝ) •
          (complexShiftedWeightFn n (-1 + (1 + w) * (s : ℂ)) *
            complexShiftedRegFn (n - 2) (-1 + (1 + w) * (s : ℂ))) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [complexShiftedRegFn_add_four_apply,
    show ((p : ℝ) + 1) / 2 = (((p + 4 : ℕ) : ℝ) - 3) / 2 by push_cast; ring,
    show p + 4 - 2 = p + 2 by omega]

/-- Complex analytic continuation of the Schläfli function $f_n(z)$ near the branch point
$z = n - 1$. -/
noncomputable def complexSchlafliFn : ℕ → ℂ → ℂ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 1
  | 2 => fun z ↦ (1 / (Real.pi : ℂ)) * Complex.arcsec z
  | m + 3 => fun z ↦
      let n := m + 3
      (schlafliRegFactor n : ℂ) * (z - (n : ℂ) + 1) ^ (((n : ℂ) - 1) / 2) *
        complexShiftedRegFn n (z - (n : ℂ))

/-- Unapplied definitional unfolding of `complexSchlafliFn` at $n = 0$. -/
theorem complexSchlafliFn_zero_def : complexSchlafliFn 0 = fun _ ↦ 1 := by rfl

/-- Unapplied definitional unfolding of `complexSchlafliFn` at $n = 1$. -/
theorem complexSchlafliFn_one_def : complexSchlafliFn 1 = fun _ ↦ 1 := by rfl

/-- Unapplied definitional unfolding of `complexSchlafliFn` at $n = 2$. -/
theorem complexSchlafliFn_two_def :
    complexSchlafliFn 2 = fun z ↦ (1 / (Real.pi : ℂ)) * Complex.arcsec z := by rfl

/-- Unapplied definitional unfolding of `complexSchlafliFn` at $m + 3$. -/
theorem complexSchlafliFn_add_three_def (m : ℕ) :
    complexSchlafliFn (m + 3) = fun z ↦
      (schlafliRegFactor (m + 3) : ℂ) *
        (z - ((m + 3 : ℕ) : ℂ) + 1) ^ ((((m + 3 : ℕ) : ℂ) - 1) / 2) *
        complexShiftedRegFn (m + 3) (z - ((m + 3 : ℕ) : ℂ)) := by rfl

@[simp, grind =]
theorem complexSchlafliFn_zero (z : ℂ) : complexSchlafliFn 0 z = 1 := by rfl

@[simp, grind =]
theorem complexSchlafliFn_one (z : ℂ) : complexSchlafliFn 1 z = 1 := by rfl

@[simp, grind =]
theorem complexSchlafliFn_two_apply (z : ℂ) :
    complexSchlafliFn 2 z = (1 / (Real.pi : ℂ)) * Complex.arcsec z := by rfl

@[simp, grind =]
theorem complexSchlafliFn_add_three_apply (m : ℕ) (z : ℂ) :
    complexSchlafliFn (m + 3) z =
      (schlafliRegFactor (m + 3) : ℂ) *
        (z - ((m + 3 : ℕ) : ℂ) + 1) ^ ((((m + 3 : ℕ) : ℂ) - 1) / 2) *
        complexShiftedRegFn (m + 3) (z - ((m + 3 : ℕ) : ℂ)) := by rfl

/-! ### Normalization constants and parity ratios -/

/-- Evaluation of the branch-point normalization constant at $n = 2$: $C_2 = \sqrt{2} / \pi$. -/
theorem schlafliRegFactor_two : schlafliRegFactor 2 = Real.sqrt 2 / Real.pi := by
  rw [schlafliRegFactor_of_even (by decide)]; norm_num [Nat.factorial]; ring

/-- Evaluation of the branch-point normalization constant at $n = 3$:
$C_3 = \sqrt{3} / (6 \pi)$. -/
theorem schlafliRegFactor_three : schlafliRegFactor 3 = Real.sqrt 3 / (6 * Real.pi) := by
  rw [schlafliRegFactor_of_odd (by decide)]; norm_num [Nat.factorial]; ring

/-- Strict positivity of `schlafliRegFactor n` for all $n \ge 1$. -/
theorem schlafliRegFactor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < schlafliRegFactor n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rcases Nat.even_or_odd n with hev | hod
  · rw [schlafliRegFactor_of_even hev]
    have hhalf_pos : (0 : ℝ) < ((n / 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n / 2))
    have hpi_pos : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity
  · rw [schlafliRegFactor_of_odd hod]
    have hhalf_pos : (0 : ℝ) < (((n - 1) / 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos ((n - 1) / 2))
    have hpi_pos : 0 < Real.pi ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity

/-- Ratio identity relating consecutive same-parity normalization constants for $n \ge 4$:
$\frac{2 C_{n - 2}}{\pi C_n} = (n - 1)^2 \sqrt{n(n - 2)}$. -/
theorem schlafliRegFactor_ratio {n : ℕ} (hn : 4 ≤ n) :
    2 * schlafliRegFactor (n - 2) / (Real.pi * schlafliRegFactor n) =
      ((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ n)
  have hsqrt_mul : Real.sqrt ((n - 2 : ℕ) : ℝ) * Real.sqrt (n : ℝ) =
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) := by
    rw [hn_sub, ← Real.sqrt_mul (by linarith), mul_comm]
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub2 : m + 4 - 2 = m + 2 := by omega
  have hfac_step : ((m + 4).factorial : ℝ) =
      ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2)]; push_cast; ring
  have hfac2_ne : ((m + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
  rcases Nat.even_or_odd (m + 4) with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    obtain rfl : m = 2 * j := by omega
    rw [hsub2] at hsqrt_mul
    rw [hsub2, schlafliRegFactor_of_even ⟨j + 1, by ring⟩,
      schlafliRegFactor_of_even ⟨j + 2, by ring⟩,
      show (2 * j + 2) / 2 = j + 1 by omega, show (2 * j + 4) / 2 = j + 2 by omega,
      Nat.factorial_succ (j + 1), Nat.cast_mul, hfac_step,
      show (2 : ℝ) ^ (2 * j + 4) = 4 * (2 : ℝ) ^ (2 * j + 2) by
        rw [show 2 * j + 4 = (2 * j + 2) + 2 by omega, pow_add]; norm_num; ring,
      show Real.pi ^ (((2 * j + 4 : ℕ) : ℝ) / 2) =
        Real.pi * Real.pi ^ (((2 * j + 2 : ℕ) : ℝ) / 2) by
        rw [show (((2 * j + 4 : ℕ) : ℝ) / 2) = 1 + (((2 * j + 2 : ℕ) : ℝ) / 2) by push_cast; ring,
          Real.rpow_add Real.pi_pos, Real.rpow_one]]
    have hj_ne : ((j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
    have hj2_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpi_ne : Real.pi ^ (((2 * j + 2 : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hpow2_ne : (2 : ℝ) ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hpi0, hpi_ne, hpow2_ne, hj_ne, hj2_ne, hfac2_ne, hsqrt_ne]
    calc 2 * Real.sqrt ((2 * j + 2 : ℕ) : ℝ) *
            ((2 * j + 4 : ℕ) : ℝ) ^ 2 * ((2 * j + 3 : ℕ) : ℝ) ^ 2
        = (Real.sqrt ((2 * j + 2 : ℕ) : ℝ) * Real.sqrt ((2 * j + 4 : ℕ) : ℝ)) *
            Real.sqrt ((2 * j + 4 : ℕ) : ℝ) *
            (2 * ((2 * j + 4 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ) ^ 2) := by
          linear_combination -Real.sqrt ((2 * j + 2 : ℕ) : ℝ) *
            (2 * ((2 * j + 4 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ) ^ 2) * hsqrt_sq
      _ = _ := by rw [hsqrt_mul]; push_cast; ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    obtain rfl : m = 2 * j + 1 := by omega
    rw [hsub2] at hsqrt_mul
    rw [hsub2, schlafliRegFactor_of_odd ⟨j + 1, by ring⟩,
      schlafliRegFactor_of_odd ⟨j + 2, by ring⟩,
      show (2 * j + 1 + 2 - 1) / 2 = j + 1 by omega,
      show (2 * j + 1 + 4 - 1) / 2 = j + 2 by omega,
      Nat.factorial_succ (j + 1), Nat.cast_mul, hfac_step,
      show Real.pi ^ ((((2 * j + 1 + 4 : ℕ) : ℝ) - 1) / 2) =
        Real.pi * Real.pi ^ ((((2 * j + 1 + 2 : ℕ) : ℝ) - 1) / 2) by
        rw [show ((((2 * j + 1 + 4 : ℕ) : ℝ) - 1) / 2) =
          1 + ((((2 * j + 1 + 2 : ℕ) : ℝ) - 1) / 2) by push_cast; ring,
          Real.rpow_add Real.pi_pos, Real.rpow_one]]
    have hj_ne : ((j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
    have hj2_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpi_ne : Real.pi ^ ((((2 * j + 1 + 2 : ℕ) : ℝ) - 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hpi0, hpi_ne, hj_ne, hj2_ne, hfac2_ne, hsqrt_ne]
    calc 2 * Real.sqrt ((2 * j + 1 + 2 : ℕ) : ℝ) * ((2 * j + 1 + 4 : ℕ) : ℝ) *
            ((2 * j + 1 + 3 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)
        = (Real.sqrt ((2 * j + 1 + 2 : ℕ) : ℝ) * Real.sqrt ((2 * j + 1 + 4 : ℕ) : ℝ)) *
            Real.sqrt ((2 * j + 1 + 4 : ℕ) : ℝ) *
            (2 * ((2 * j + 1 + 3 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc (Real.sqrt ((2 * j + 1 + 2 : ℕ) : ℝ)), hsqrt_sq]; ring
      _ = _ := by rw [hsqrt_mul]; push_cast; ring

/-! ### Factorization and branch expansion of $f_2(z)$ -/

/-- Global complex factorization of `complexSchlafliFn 2` through `complexShiftedRegFn 2`. -/
theorem complexSchlafliFn_two_eq_reg_mul (z : ℂ) :
    complexSchlafliFn 2 z =
      (schlafliRegFactor 2 : ℂ) * (z - 1) ^ ((1 : ℂ) / 2) *
        complexShiftedRegFn 2 (z - 2) := by
  rw [complexSchlafliFn_two_apply, complexShiftedRegFn_two_apply, sub_add_cancel,
    schlafliRegFactor_two, Complex.arcsec_eq_sqrt_two_mul_sqrt_mul_arcsecReg]
  have hhalf : (z - 1) ^ ((1 : ℂ) / 2) = Complex.sqrt (z - 1) := by norm_num [Complex.sqrt]
  rw [hhalf]; push_cast; ring

/-- Uniform complex factorization of `complexSchlafliFn n` for all $n \ge 2$ and all
$z \in \mathbb{C}$. -/
theorem complexSchlafliFn_eq_reg_mul {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    complexSchlafliFn n z =
      (schlafliRegFactor n : ℂ) * (z - (n : ℂ) + 1) ^ (((n : ℂ) - 1) / 2) *
        complexShiftedRegFn n (z - (n : ℂ)) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [complexSchlafliFn_two_eq_reg_mul z]
    congr 2
    rw [show z - ((2 : ℕ) : ℂ) + 1 = z - 1 by push_cast; ring,
      show (((2 : ℕ) : ℂ) - 1) / 2 = (1 : ℂ) / 2 by push_cast; ring]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn3)
    exact complexSchlafliFn_add_three_apply m z

/-- `complexSchlafliFn 2` is an order-$2$ algebraic branch on the punctured unit disk
$0 < |z - 1| < 1$. -/
theorem isAlgebraicBranchOnAnnulus_complexSchlafliFn_two :
    Complex.IsAlgebraicBranchOnAnnulus (complexSchlafliFn 2) 1 1 2 := by
  obtain ⟨hp, hr, F, hF_diff, hF_eq⟩ :=
    Complex.isAlgebraicBranchOnAnnulus_iff.mp Complex.isAlgebraicBranchOnAnnulus_arcsec_one
  rw [Complex.isAlgebraicBranchOnAnnulus_iff]
  refine ⟨hp, hr, fun w ↦ (1 / (Real.pi : ℂ)) * F w, hF_diff.const_mul _, fun z hz0 hzr ↦ ?_⟩
  rw [complexSchlafliFn_two_apply, hF_eq z hz0 hzr]

/-- Convergent fractional power-series expansion of `complexSchlafliFn 2` on $|z - 1| < 1$:
$f_2(z) = \sum_{k = 0}^\infty c_k (z - 1)^{k + 1/2}$ with $c_0 = \sqrt{2} / \pi$. -/
theorem exists_hasSum_complexSchlafliFn_two_ball_one :
    ∃ c : ℕ → ℂ, c 0 = ((Real.sqrt 2 / Real.pi : ℝ) : ℂ) ∧
      ∀ z ∈ Metric.ball (1 : ℂ) 1,
        HasSum (fun k : ℕ ↦ c k * (z - 1) ^ ((k : ℂ) + 1 / 2)) (complexSchlafliFn 2 z) := by
  obtain ⟨a, ha0, ha⟩ := Complex.exists_hasSum_arcsec_ball_one
  refine ⟨fun k ↦ (1 / (Real.pi : ℂ)) * a k, by dsimp; rw [ha0]; push_cast; ring, fun z hz ↦ ?_⟩
  rw [complexSchlafliFn_two_apply]
  exact ((ha z hz).mul_left (1 / (Real.pi : ℂ))).congr_fun fun _ ↦ by ring

/-! ### Complex holomorphy of $G_n(w)$ and $Q_n(w)$ -/

private lemma complex_sqrt_ofReal_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (t : ℂ) = (Real.sqrt t : ℂ) := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht]; norm_num [Complex.sqrt]

private lemma complex_sqrt_ne_zero_of_ne_zero {w : ℂ} (hw : w ≠ 0) : Complex.sqrt w ≠ 0 := by
  intro h0
  have hsq := Complex.sq_sqrt w
  rw [h0, zero_pow two_ne_zero] at hsq
  exact hw hsq.symm

private lemma hasDerivAt_complex_sqrt_of_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt w)) w := by
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hs_ne : Complex.sqrt w ≠ 0 := complex_sqrt_ne_zero_of_ne_zero hw_ne
  refine ((hasDerivAt_id' w).cpow_const hw).congr_deriv ?_
  rw [mul_one, Complex.cpow_sub _ _ hw_ne, Complex.cpow_one]
  change (2⁻¹ : ℂ) * (Complex.sqrt w / w) = 1 / (2 * Complex.sqrt w)
  field_simp [hw_ne, hs_ne]
  exact Complex.sq_sqrt w

private lemma add_nat_sq_sub_one_mem_slitPlane {n : ℕ} (hn : 4 ≤ n) {w : ℂ} (hw : -2 < w.re) :
    (w + (n : ℂ)) ^ 2 - 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_re : 2 < (w + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith
  by_cases him : (w + (n : ℂ)).im = 0
  · left
    have hre : ((w + (n : ℂ)) ^ 2 - 1).re = (w + (n : ℂ)).re ^ 2 - 1 := by
      simp [sq, Complex.mul_re, him]
    rw [hre]; nlinarith
  · right
    have him2 : ((w + (n : ℂ)) ^ 2 - 1).im = 2 * (w + (n : ℂ)).re * (w + (n : ℂ)).im := by
      simp only [sq, Complex.sub_im, Complex.mul_im, Complex.one_im, sub_zero]; ring
    rw [him2]; exact mul_ne_zero (by linarith) him

private lemma differentiableOn_complexShiftedWeightFn_re_gt_neg_two {n : ℕ} (hn : 4 ≤ n) :
    DifferentiableOn ℂ (complexShiftedWeightFn n) {w : ℂ | -2 < w.re} := by
  intro w hw
  have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_re : 2 < (w + (n : ℂ)).re := by
    simp only [Set.mem_ofPred_eq] at hw
    simp only [Complex.add_re, Complex.natCast_re]; linarith
  have hu_ne : w + (n : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu_re; linarith
  have hslit := add_nat_sq_sub_one_mem_slitPlane hn hw
  have hsqrt_ne := complex_sqrt_ne_zero_of_ne_zero (Complex.slitPlane_ne_zero hslit)
  have hd_lin : DifferentiableAt ℂ (fun z : ℂ ↦ z + (n : ℂ)) w :=
    differentiableAt_id.add_const (n : ℂ)
  have hd_poly : HasDerivAt (fun z : ℂ ↦ (z + (n : ℂ)) ^ 2 - 1) (2 * (w + (n : ℂ)) * 1) w := by
    simpa using (((hasDerivAt_id w).add_const (n : ℂ)).pow 2).sub_const (1 : ℂ)
  have hd_sqrt : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sqrt ((z + (n : ℂ)) ^ 2 - 1)) w := by
    change DifferentiableAt ℂ (Complex.sqrt ∘ fun z : ℂ ↦ (z + (n : ℂ)) ^ 2 - 1) w
    exact ((hasDerivAt_complex_sqrt_of_mem_slitPlane hslit).comp w hd_poly).differentiableAt
  exact ((differentiableAt_const _).div (hd_lin.mul hd_sqrt)
    (mul_ne_zero hu_ne hsqrt_ne)).differentiableWithinAt

/-- Complex differentiability of `complexShiftedWeightFn n` ($n \ge 4$) on the half-plane
$\{w \in \mathbb{C} : -3/2 < \mathrm{Re}(w)\}$. -/
theorem differentiableOn_complexShiftedWeightFn_halfPlane {n : ℕ} (hn : 4 ≤ n) :
    DifferentiableOn ℂ (complexShiftedWeightFn n) {w : ℂ | -3 / 2 < w.re} :=
  (differentiableOn_complexShiftedWeightFn_re_gt_neg_two hn).mono fun _ hw ↦ by
    simp only [Set.mem_ofPred_eq] at hw ⊢; linarith

private lemma differentiableOn_arcsecReg_ball_one :
    DifferentiableOn ℂ Complex.arcsecReg (Metric.ball (1 : ℂ) 1) := by
  obtain ⟨a, ha0, ha⟩ := Complex.exists_hasSum_arcsec_ball_one
  let b : ℕ → ℂ := fun k ↦ a k / Complex.ofReal (Real.sqrt 2)
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b
  have hrt2_ne : Complex.ofReal (Real.sqrt 2) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hq_sum : ∀ y : ℂ, ‖y‖ < 1 → HasSum (fun k : ℕ ↦ q k (fun _ ↦ y))
      (Complex.arcsecReg (1 + y)) := by
    intro y hy
    have hz_ball : 1 + y ∈ Metric.ball (1 : ℂ) 1 := by simpa [dist_eq_norm] using hy
    rcases eq_or_ne y 0 with rfl | hy_ne
    · rw [add_zero, Complex.arcsecReg_one]
      have hb0 : b 0 = 1 := by dsimp [b]; rw [ha0, div_self hrt2_ne]
      have hterm : (fun k : ℕ ↦ q k (fun _ ↦ (0 : ℂ))) = fun k : ℕ ↦ if k = 0 then 1 else 0 := by
        ext k; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        rcases eq_or_ne k 0 with rfl | hk
        · simp [hb0]
        · simp [hk]
      rw [hterm]; exact hasSum_ite_eq 0 1
    · have hs := ha (1 + y) hz_ball
      rw [Complex.arcsec_eq_sqrt_two_mul_sqrt_mul_arcsecReg, add_sub_cancel_left] at hs
      have hsqrt_ne : Complex.sqrt y ≠ 0 := complex_sqrt_ne_zero_of_ne_zero hy_ne
      have hc_ne : Complex.ofReal (Real.sqrt 2) * Complex.sqrt y ≠ 0 := mul_ne_zero hrt2_ne hsqrt_ne
      have hs_div := hs.mul_left (Complex.ofReal (Real.sqrt 2) * Complex.sqrt y)⁻¹
      rw [inv_mul_cancel_left₀ hc_ne] at hs_div
      refine hs_div.congr_fun fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.cpow_add _ _ hy_ne,
        Complex.cpow_natCast]
      have hhalf : y ^ ((2 : ℂ)⁻¹) = Complex.sqrt y := by norm_num [Complex.sqrt]
      rw [one_div, hhalf]; dsimp [b]; field_simp [hrt2_ne, hsqrt_ne]
  have hq_rad : (1 : ℝ≥0∞) ≤ q.radius := by
    by_contra! hlt
    obtain ⟨r_enn, hr_gt, hr_lt⟩ := exists_between hlt
    lift r_enn to ℝ≥0 using (hr_lt.trans_le le_top).ne
    have hr_norm : ‖((r_enn : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r_enn.coe_nonneg]
      exact_mod_cast hr_lt
    have hsum_norm : Summable (fun k : ℕ ↦ ‖q k‖ * (r_enn : ℝ) ^ k) := by
      refine (hq_sum ((r_enn : ℝ) : ℂ) hr_norm).summable.norm.congr fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r_enn.coe_nonneg,
        FormalMultilinearSeries.ofScalars_norm]
    exact not_le_of_gt hr_gt (q.le_radius_of_summable hsum_norm)
  have heball0 : Metric.eball (0 : ℂ) (1 : ℝ≥0∞) = Metric.ball (0 : ℂ) 1 :=
    Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0))
  have hfp : HasFPowerSeriesOnBall Complex.arcsecReg q 1 1 :=
    ⟨hq_rad, zero_lt_one, fun {y} hy ↦ hq_sum y (by rw [heball0] at hy; simpa using hy)⟩
  have heball1 : Metric.eball (1 : ℂ) (1 : ℝ≥0∞) = Metric.ball (1 : ℂ) 1 :=
    Metric.eball_coe (x := (1 : ℂ)) (ε := (1 : ℝ≥0))
  exact heball1 ▸ hfp.analyticOnNhd.differentiableOn

private lemma differentiableOn_complexShiftedRegFn_three_re_gt_neg_two :
    DifferentiableOn ℂ (complexShiftedRegFn 3) {w : ℂ | -2 < w.re} := by
  let g : ℂ → ℂ := fun w ↦ 2 * Complex.ofReal (Real.sqrt 3) * Complex.arcsec (w + 3)
  let V : Set ℂ := {w : ℂ | -2 < w.re}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hneg1_mem : (-1 : ℂ) ∈ V := by simp [V]
  have hg_deriv : ∀ w ∈ V, HasDerivAt g
      (2 * Complex.ofReal (Real.sqrt 3) *
        (1 / ((w + 3) * Complex.sqrt ((w + 3) ^ 2 - 1)))) w := by
    intro w hw
    have hw_re : -2 < w.re := hw
    have hz_re : 1 < (w + 3).re := by
      have h3 : (3 : ℂ).re = 3 := by norm_num
      rw [Complex.add_re, h3]; linarith
    have hslit : (w + 3) - 1 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith))
    have hd_arc := (Complex.hasDerivAt_arcsec_of_re_pos (by linarith) hslit).comp w
      ((hasDerivAt_id w).add_const (3 : ℂ))
    rw [mul_one] at hd_arc
    exact hd_arc.const_mul (2 * Complex.ofReal (Real.sqrt 3))
  have hg_neg1 : g (-1) = 2 * Complex.ofReal (Real.sqrt 3) * ((Real.pi : ℂ) / 3) := by
    dsimp [g]
    rw [show (-1 : ℂ) + 3 = ((2 : ℝ) : ℂ) by norm_num, Complex.arcsec_ofReal (by norm_num),
      Real.arcsec_two, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hg_deriv_neg1 : deriv g (-1) = 1 := by
    refine (hg_deriv (-1) hneg1_mem).deriv.trans ?_
    rw [show ((-1 : ℂ) + 3) ^ 2 - 1 = ((3 : ℝ) : ℂ) by norm_num,
      show (-1 : ℂ) + 3 = 2 by norm_num, complex_sqrt_ofReal_nonneg (by positivity)]
    have hrt3_ne : Complex.ofReal (Real.sqrt 3) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hrt3_ne]
  have heq : complexShiftedRegFn 3 = dslope g (-1) := by
    ext w
    rcases eq_or_ne w (-1) with rfl | hw
    · rw [complexShiftedRegFn_three_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        dslope_same, hg_deriv_neg1]
    · rw [complexShiftedRegFn_three_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hw),
        dslope_of_ne g hw, slope_def_field, hg_neg1, sub_neg_eq_add]
      dsimp [g]; ring
  rw [heq]
  exact (Complex.differentiableOn_dslope (hV_open.mem_nhds hneg1_mem)).mpr
    fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt

private lemma differentiableOn_complexShiftedRegFn_step {p : ℕ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_re : ∀ w ∈ U, -2 < w.re)
    (hU_star : ∀ w ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, (-1 : ℂ) + (1 + w) * (s : ℂ) ∈ U)
    (hprev : DifferentiableOn ℂ (complexShiftedRegFn (p + 2)) U) :
    DifferentiableOn ℂ (complexShiftedRegFn (p + 4)) U := by
  let H : ℂ → ℂ := fun z ↦ complexShiftedWeightFn (p + 4) z * complexShiftedRegFn (p + 2) z
  have hH_diff : DifferentiableOn ℂ H U :=
    ((differentiableOn_complexShiftedWeightFn_re_gt_neg_two (by omega)).mono hU_re).mul hprev
  have hH_cont : ContinuousOn H U := hH_diff.continuousOn
  have hdH_cont : ContinuousOn (deriv H) U := (hH_diff.deriv hU_open).continuousOn
  let α : ℝ := ((p : ℝ) + 1) / 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ α) (Set.Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα_pos.le
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  intro w₀ hw₀
  obtain ⟨δ, hδ_pos, hK_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hw₀)
  let K : Set ℂ := Metric.closedBall w₀ δ
  have hK_nhds : K ∈ 𝓝 w₀ := Metric.closedBall_mem_nhds w₀ hδ_pos
  let ψ : ℂ × ℝ → ℂ := fun q ↦ (-1 : ℂ) + (1 + q.1) * (q.2 : ℂ)
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_maps : Set.MapsTo ψ (K ×ˢ Set.Icc (0 : ℝ) 1) U :=
    fun q hq ↦ hU_star q.1 (hK_sub hq.1) q.2 hq.2
  have hdH_comp_cont : ContinuousOn (fun q : ℂ × ℝ ↦ ‖deriv H (ψ q)‖) (K ×ˢ Set.Icc 0 1) :=
    (hdH_cont.comp hψ_cont.continuousOn hψ_maps).norm
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall w₀ δ).prod
    isCompact_Icc).exists_bound_of_continuousOn hdH_comp_cont
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  let F : ℂ → ℝ → ℂ := fun w s ↦ (s ^ α : ℝ) • H ((-1 : ℂ) + (1 + w) * (s : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w s ↦ (s ^ α : ℝ) • (deriv H ((-1 : ℂ) + (1 + w) * (s : ℂ)) * (s : ℂ))
  have hF_cont_K : ∀ w ∈ K, ContinuousOn (F w) (Set.Icc 0 1) := fun w hw ↦
    hrpow_cont.smul (hH_cont.comp (by fun_prop) fun s hs ↦ hU_star w (hK_sub hw) s hs)
  have hF'_cont_w₀ : ContinuousOn (F' w₀) (Set.Icc 0 1) :=
    hrpow_cont.smul ((hdH_cont.comp (by fun_prop)
      fun s hs ↦ hU_star w₀ hw₀ s hs).mul Complex.continuous_ofReal.continuousOn)
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) μ := by
    filter_upwards [hK_nhds] with w hw
    exact ((hF_cont_K w hw).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
  have hF_int : Integrable (F w₀) μ :=
    (hF_cont_K w₀ (Metric.mem_closedBall_self hδ_pos.le)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' w₀) μ :=
    (hF'_cont_w₀.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂μ, ∀ w ∈ K, ‖F' w s‖ ≤ M' := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs w hw ↦ ?_
    have hrpow_le : |s ^ α| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hs.1.le α)]
      exact Real.rpow_le_one hs.1.le hs.2 hα_pos.le
    have hs_norm : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1.le]; exact hs.2
    have hd_le : ‖deriv H (ψ (w, s))‖ ≤ M' := by
      have h1 := hM (w, s) ⟨hw, ⟨hs.1.le, hs.2⟩⟩
      rw [Real.norm_eq_abs, abs_norm] at h1
      exact h1.trans (le_max_left M 0)
    change ‖(s ^ α : ℝ) • (deriv H ((-1 : ℂ) + (1 + w) * (s : ℂ)) * (s : ℂ))‖ ≤ M'
    rw [norm_smul, Real.norm_eq_abs, norm_mul]
    calc |s ^ α| * (‖deriv H ((-1 : ℂ) + (1 + w) * (s : ℂ))‖ * ‖(s : ℂ)‖)
        ≤ 1 * (M' * 1) :=
          mul_le_mul hrpow_le (mul_le_mul hd_le hs_norm (norm_nonneg _) hM'_nonneg)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = M' := by ring
  have h_diff : ∀ᵐ s ∂μ, ∀ w ∈ K, HasDerivAt (F · s) (F' w s) w := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs w hw ↦ ?_
    have hmem : (-1 : ℂ) + (1 + w) * (s : ℂ) ∈ U := hU_star w (hK_sub hw) s ⟨hs.1.le, hs.2⟩
    have hdH := ((hH_diff _ hmem).differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
    have hd_aff : HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) + (1 + z) * (s : ℂ)) (s : ℂ) w := by
      simpa using (((hasDerivAt_id w).const_add (1 : ℂ)).mul_const (s : ℂ)).const_add (-1 : ℂ)
    exact (hdH.comp w hd_aff).const_smul (s ^ α)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hK_nhds hF_meas hF_int
    hF'_meas h_bound (integrable_const M') h_diff).2
  have hfn : complexShiftedRegFn (p + 4) = fun w ↦ (1 / 2 : ℂ) * ∫ s, F w s ∂μ := by
    ext w; rw [complexShiftedRegFn_add_four_apply, intervalIntegral.integral_of_le zero_le_one]
  rw [hfn]
  exact (hparam.const_mul (1 / 2 : ℂ)).differentiableAt.differentiableWithinAt

private lemma differentiableOn_complexShiftedRegFn_of_domain {U : Set ℂ} (hU_open : IsOpen U)
    (hU_re : ∀ w ∈ U, -2 < w.re)
    (hU_star : ∀ w ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, (-1 : ℂ) + (1 + w) * (s : ℂ) ∈ U)
    (hU_two : DifferentiableOn ℂ (complexShiftedRegFn 2) U) :
    ∀ n : ℕ, 2 ≤ n → DifferentiableOn ℂ (complexShiftedRegFn n) U := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn3
    · exact hU_two
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
      · exact differentiableOn_complexShiftedRegFn_three_re_gt_neg_two.mono hU_re
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn4)
        exact differentiableOn_complexShiftedRegFn_step hU_open hU_re hU_star
          (ih (p + 2) (by omega) (by omega))

/-- Complex differentiability of `complexShiftedRegFn n` ($n \ge 2$) on the open half-plane
$\{w \in \mathbb{C} : -3/2 < \mathrm{Re}(w)\}$. -/
theorem differentiableOn_complexShiftedRegFn_halfPlane {n : ℕ} (hn : 2 ≤ n) :
    DifferentiableOn ℂ (complexShiftedRegFn n) {w : ℂ | -3 / 2 < w.re} := by
  refine differentiableOn_complexShiftedRegFn_of_domain
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun w hw ↦ by simp only [Set.mem_ofPred_eq] at hw; linarith)
    (fun w hw s hs ↦ ?_) ?_ n hn
  · simp only [Set.mem_ofPred_eq] at hw ⊢
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rcases hs with ⟨hs0, hs1⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · have hprod : 0 < s * (w.re + 3 / 2) := mul_pos hs_pos (by linarith)
      linarith
  · intro w hw
    have h2 : (2 : ℂ).re = 2 := by norm_num
    have hmem : w + 2 ∈ {z : ℂ | 1 / 2 < z.re} := by
      simp only [Set.mem_ofPred_eq] at hw ⊢; rw [Complex.add_re, h2]; linarith
    exact (Complex.differentiableOn_arcsecReg_halfPlane (w + 2) hmem).comp w
      (differentiableWithinAt_id.add_const (2 : ℂ)) fun u hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu ⊢; rw [Complex.add_re, h2]; linarith

/-- Complex differentiability of `complexShiftedRegFn n` ($n \ge 2$) on the open unit disk
$B(-1, 1)$. -/
theorem differentiableOn_complexShiftedRegFn_ball_neg_one {n : ℕ} (hn : 2 ≤ n) :
    DifferentiableOn ℂ (complexShiftedRegFn n) (Metric.ball (-1 : ℂ) 1) := by
  refine differentiableOn_complexShiftedRegFn_of_domain Metric.isOpen_ball
    (fun w hw ↦ ?_) (fun w hw s hs ↦ ?_) ?_ n hn
  · rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
    have hre := (abs_lt.mp ((Complex.abs_re_le_norm (w + 1)).trans_lt hw)).1
    simp only [Complex.add_re, Complex.one_re] at hre; linarith
  · rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw ⊢
    rw [show (-1 : ℂ) + (1 + w) * (s : ℂ) + 1 = (w + 1) * (s : ℂ) by ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hs.2).trans_lt hw
  · intro w hw
    have hmem : w + 2 ∈ Metric.ball (1 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
      rwa [Metric.mem_ball, dist_eq_norm, show w + 2 - 1 = w + 1 by ring]
    exact (differentiableOn_arcsecReg_ball_one (w + 2) hmem).comp w
      (differentiableWithinAt_id.add_const (2 : ℂ)) fun u hu ↦ by
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hu
        rwa [Metric.mem_ball, dist_eq_norm, show u + 2 - 1 = u + 1 by ring]

/-! ### Real seeds, branch-point factorizations, and integral representation -/

private lemma schlafliFn_two_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    schlafliFn 2 x = Real.arcsec x / Real.pi := by
  rw [schlafliFn_of_ge_two_of_gt_neg_one le_rfl (by linarith),
    show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num,
    intervalIntegral.integral_congr (g := fun z ↦ 1 / (z * Real.sqrt (z ^ 2 - 1)))
      (fun z _ ↦ by rw [schlafliFn_zero]),
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hx
      (Real.continuousOn_arcsec_Ici.mono Set.Icc_subset_Ici_self)
      (fun _ hz ↦ Real.hasDerivAt_arcsec_of_one_lt hz.1)
      (fun z hz ↦ by
        have hz_pos : 0 < z := zero_lt_one.trans hz.1
        have hsq : 0 ≤ z ^ 2 - 1 := by nlinarith [hz.1]
        positivity),
    Real.arcsec_one, sub_zero]
  ring

private lemma schlafliFn_three_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    schlafliFn 3 x = Real.arcsec x / Real.pi - 1 / 3 := by
  rw [schlafliFn_of_ge_two_of_gt_neg_one (by decide) (by linarith),
    show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num,
    intervalIntegral.integral_congr (g := fun z ↦ 1 / (z * Real.sqrt (z ^ 2 - 1)))
      (fun z _ ↦ by rw [schlafliFn_one]),
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hx
      (Real.continuousOn_arcsec_Ici.mono fun z hz ↦ show (1 : ℝ) ≤ z by linarith [hz.1])
      (fun _ hz ↦ Real.hasDerivAt_arcsec_of_one_lt (by linarith [hz.1]))
      (fun z hz ↦ by
        have hz_pos : 0 < z := by linarith [hz.1]
        have hsq : 0 ≤ z ^ 2 - 1 := by nlinarith [hz.1]
        positivity),
    Real.arcsec_two]
  field_simp [Real.pi_ne_zero]

/-- Normalization $q_2(1) = 1$ at the branch point $x = 1$. -/
theorem schlafliRegFn_two_one : schlafliRegFn 2 1 = 1 := by
  have h := schlafliRegFn_self_sub_one 2; norm_num at h; exact h

/-- Defining formula $q_2(x) = \frac{\pi f_2(x)}{\sqrt{2}(x - 1)^{1/2}}$ for $x > 1$. -/
theorem schlafliRegFn_two_of_one_lt {x : ℝ} (hx : 1 < x) :
    schlafliRegFn 2 x = Real.pi * schlafliFn 2 x / (Real.sqrt 2 * (x - 1) ^ (1 / 2 : ℝ)) := by
  have hne : x ≠ ((2 : ℕ) : ℝ) - 1 := by norm_num; linarith
  rw [schlafliRegFn_of_ne 2 hne, schlafliRegFactor_two,
    show x - ((2 : ℕ) : ℝ) + 1 = x - 1 by push_cast; ring,
    show (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]

/-- Explicit seed formula $Q_2(y) = \mathrm{arcsec}(y + 2) / \sqrt{2 + 2y}$ for $y > -1$. -/
theorem shiftedRegFn_two_of_gt_neg_one {y : ℝ} (hy : -1 < y) :
    shiftedRegFn 2 y = Real.arcsec (y + 2) / Real.sqrt (2 + 2 * y) := by
  have hx : 1 < y + 2 := by linarith
  rw [shiftedRegFn_apply, show y + ((2 : ℕ) : ℝ) = y + 2 by push_cast; ring,
    schlafliRegFn_two_of_one_lt hx, schlafliFn_two_of_one_le hx.le,
    show y + 2 - 1 = y + 1 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul two_pos.le,
    show 2 * (y + 1) = 2 + 2 * y by ring]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]

/-- Explicit seed formula $Q_3(y) = \frac{2\sqrt{3}}{y + 1}(\mathrm{arcsec}(y + 3) - \pi / 3)$ for
$y > -1$. -/
theorem shiftedRegFn_three_of_gt_neg_one {y : ℝ} (hy : -1 < y) :
    shiftedRegFn 3 y = (2 * Real.sqrt 3 / (y + 1)) * (Real.arcsec (y + 3) - Real.pi / 3) := by
  have hy1_ne : y + 1 ≠ 0 := by linarith
  have hx_ne : y + ((3 : ℕ) : ℝ) ≠ ((3 : ℕ) : ℝ) - 1 := by norm_num; linarith
  rw [shiftedRegFn_apply, schlafliRegFn_of_ne 3 hx_ne,
    show y + ((3 : ℕ) : ℝ) = y + 3 by push_cast; ring,
    schlafliFn_three_of_two_le (by linarith), schlafliRegFactor_three,
    show y + 3 - ((3 : ℕ) : ℝ) + 1 = y + 1 by push_cast; ring,
    show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpi_ne, hrt3_ne, hy1_ne]
  rw [Real.sq_sqrt (by positivity)]; ring

/-- Uniform branch-point factorization
$f_n(x) = C_n (x - n + 1)^{(n - 1)/2} q_n(x)$ for $n \ge 2$ and $x \ge n - 1$. -/
theorem schlafliFn_eq_reg_mul {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 ≤ x) :
    schlafliFn n x =
      schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * schlafliRegFn n x := by
  have hn_re : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [schlafliFn_of_ge_two_of_gt_neg_one hn (by linarith),
      show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one],
      intervalIntegral.integral_same, mul_zero,
      show (n : ℝ) - 1 - (n : ℝ) + 1 = 0 by ring,
      Real.zero_rpow (by linarith), mul_zero, zero_mul]
  · rw [schlafliRegFn_of_ne n hgt.ne']
    have hfac_ne : schlafliRegFactor n ≠ 0 := (schlafliRegFactor_pos (by omega)).ne'
    have hrpow_ne : (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp [hfac_ne, hrpow_ne]

/-- Even-index branch-point factorization of $f_n(x)$ on $[n - 1, +\infty)$. -/
theorem schlafliFn_eq_even_reg {n : ℕ} (hn : 2 ≤ n) (hev : Even n) {x : ℝ}
    (hx : (n : ℝ) - 1 ≤ x) :
    schlafliFn n x =
      ((2 : ℝ) ^ n * Real.sqrt n * ((n / 2).factorial : ℝ) /
          (Real.pi ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) ^ 2))) *
        (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * schlafliRegFn n x := by
  rw [schlafliFn_eq_reg_mul hn hx, schlafliRegFactor_of_even hev]

/-- Odd-index branch-point factorization of $f_n(x)$ on $[n - 1, +\infty)$. -/
theorem schlafliFn_eq_odd_reg {n : ℕ} (hn : 2 ≤ n) (hod : Odd n) {x : ℝ}
    (hx : (n : ℝ) - 1 ≤ x) :
    schlafliFn n x =
      (Real.sqrt n /
          (Real.pi ^ (((n : ℝ) - 1) / 2) * (n.factorial : ℝ) *
            (((n - 1) / 2).factorial : ℝ))) *
        (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * schlafliRegFn n x := by
  rw [schlafliFn_eq_reg_mul hn hx, schlafliRegFactor_of_odd hod]

private lemma shiftedWeightFn_neg_one {n : ℕ} (hn : 4 ≤ n) :
    shiftedWeightFn n (-1) = (n : ℝ) - 1 := by
  have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hrt_ne : Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [shiftedWeightFn_apply, show (-1 : ℝ) + (n : ℝ) = (n : ℝ) - 1 by ring,
    show ((n : ℝ) - 1) ^ 2 - 1 = (n : ℝ) * ((n : ℝ) - 2) by ring]
  field_simp [hn1_ne, hrt_ne]

/-- Integral representation of the shifted regularized function $Q_n(y)$ for $n \ge 4$ and
$y \ge -1$:
$Q_n(y) = \frac{1}{2} \int_0^1 s^{(n - 3)/2} G_n(-1 + (1 + y)s)
Q_{n - 2}(-1 + (1 + y)s)\,\mathrm{d}s$. -/
theorem shiftedRegFn_eq_integral {n : ℕ} (hn : 4 ≤ n) {y : ℝ} (hy : -1 ≤ y) :
    shiftedRegFn n y =
      (1 / 2) * ∫ s in (0 : ℝ)..1,
        s ^ (((n : ℝ) - 3) / 2) *
          (shiftedWeightFn n (-1 + (1 + y) * s) * shiftedRegFn (n - 2) (-1 + (1 + y) * s)) := by
  have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ n)
  have hrt_ne : Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · rw [shiftedRegFn_neg_one]
    have hint_congr : (∫ s in (0 : ℝ)..1,
        s ^ (((n : ℝ) - 3) / 2) *
          (shiftedWeightFn n (-1 + (1 + (-1)) * s) *
            shiftedRegFn (n - 2) (-1 + (1 + (-1)) * s))) =
        ∫ s in (0 : ℝ)..1, s ^ (((n : ℝ) - 3) / 2) * ((n : ℝ) - 1) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show (-1 : ℝ) + (1 + (-1)) * s = -1 by ring, shiftedWeightFn_neg_one hn,
          shiftedRegFn_neg_one, mul_one]
    rw [hint_congr, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
      show ((n : ℝ) - 3) / 2 + 1 = ((n : ℝ) - 1) / 2 by ring]
    field_simp [hn1_ne]; ring
  · have hy1_pos : 0 < 1 + y := by linarith
    have hy1_ne : 1 + y ≠ 0 := hy1_pos.ne'
    rw [shiftedRegFn_apply, schlafliRegFn_of_ne n (by linarith),
      schlafliFn_of_ge_two_of_gt_neg_one (by omega) (by linarith),
      show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun z ↦ schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1)))
      hy1_ne ((n : ℝ) - 1)
    rw [mul_zero, zero_add, mul_one, show (1 + y) + ((n : ℝ) - 1) = y + (n : ℝ) by ring,
      smul_eq_mul] at hcomp
    have hint_sub : (∫ z in ((n : ℝ) - 1)..(y + (n : ℝ)),
        schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1))) =
        (1 + y) * ∫ s in (0 : ℝ)..1,
          schlafliFn (n - 2) ((1 + y) * s + ((n : ℝ) - 1) - 2) /
            (((1 + y) * s + ((n : ℝ) - 1)) *
              Real.sqrt (((1 + y) * s + ((n : ℝ) - 1)) ^ 2 - 1)) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hy1_ne, one_mul]
    let K : ℝ := schlafliRegFactor (n - 2) * (1 + y) ^ (((n : ℝ) - 3) / 2) /
      (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2)))
    have hint_congr : (∫ s in (0 : ℝ)..1,
        schlafliFn (n - 2) ((1 + y) * s + ((n : ℝ) - 1) - 2) /
          (((1 + y) * s + ((n : ℝ) - 1)) *
            Real.sqrt (((1 + y) * s + ((n : ℝ) - 1)) ^ 2 - 1))) =
        K * ∫ s in (0 : ℝ)..1,
          s ^ (((n : ℝ) - 3) / 2) *
            (shiftedWeightFn n (-1 + (1 + y) * s) *
              shiftedRegFn (n - 2) (-1 + (1 + y) * s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      let u : ℝ := -1 + (1 + y) * s
      have hz2_ge : ((n - 2 : ℕ) : ℝ) - 1 ≤ (1 + y) * s + ((n : ℝ) - 1) - 2 := by
        rw [hn_sub2]; nlinarith [hs.1]
      rw [schlafliFn_eq_reg_mul (by omega) hz2_ge,
        show (1 + y) * s + ((n : ℝ) - 1) - 2 - ((n - 2 : ℕ) : ℝ) + 1 = (1 + y) * s by
          rw [hn_sub2]; ring,
        show (((n - 2 : ℕ) : ℝ) - 1) / 2 = ((n : ℝ) - 3) / 2 by rw [hn_sub2]; ring,
        Real.mul_rpow hy1_pos.le hs.1,
        show (1 + y) * s + ((n : ℝ) - 1) - 2 = u + ((n - 2 : ℕ) : ℝ) by
          rw [hn_sub2]; dsimp [u]; ring,
        ← shiftedRegFn_apply (n - 2) u,
        show (1 + y) * s + ((n : ℝ) - 1) = u + (n : ℝ) by dsimp [u]; ring,
        shiftedWeightFn_apply]
      have hu_ge : -1 ≤ u := by dsimp [u]; nlinarith [hs.1]
      have hun_pos : 3 ≤ u + (n : ℝ) := by linarith
      have hden_ne : (u + (n : ℝ)) * Real.sqrt ((u + (n : ℝ)) ^ 2 - 1) ≠ 0 :=
        mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by nlinarith)).ne'
      dsimp only [K, u] at hden_ne ⊢
      field_simp [hn1_ne, hrt_ne, hden_ne]
    rw [hint_sub, hint_congr, show y + (n : ℝ) - (n : ℝ) + 1 = 1 + y by ring]
    have hrpow_step : (1 + y) * (1 + y) ^ (((n : ℝ) - 3) / 2) =
        (1 + y) ^ (((n : ℝ) - 1) / 2) := by
      rw [← Real.rpow_one_add' hy1_pos.le (by linarith)]; congr 1; ring
    have hfac_ne : schlafliRegFactor n ≠ 0 := (schlafliRegFactor_pos (by omega)).ne'
    have hrpow_ne : (1 + y) ^ (((n : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy1_pos _).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcoeff : (1 / Real.pi) * ((1 + y) * K) /
        (schlafliRegFactor n * (1 + y) ^ (((n : ℝ) - 1) / 2)) = 1 / 2 := by
      rw [show (1 + y) * K = schlafliRegFactor (n - 2) *
          ((1 + y) * (1 + y) ^ (((n : ℝ) - 3) / 2)) /
          (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) by dsimp [K]; ring,
        hrpow_step]
      have hratio := schlafliRegFactor_ratio hn
      field_simp [hpi_ne, hfac_ne, hrpow_ne, hn1_ne, hrt_ne] at hratio ⊢
      linarith
    rw [show 1 / Real.pi * ((1 + y) * (K * ∫ s in (0 : ℝ)..1,
          s ^ (((n : ℝ) - 3) / 2) *
            (shiftedWeightFn n (-1 + (1 + y) * s) *
              shiftedRegFn (n - 2) (-1 + (1 + y) * s)))) /
          (schlafliRegFactor n * (1 + y) ^ (((n : ℝ) - 1) / 2)) =
        ((1 / Real.pi) * ((1 + y) * K) /
          (schlafliRegFactor n * (1 + y) ^ (((n : ℝ) - 1) / 2))) *
          ∫ s in (0 : ℝ)..1,
            s ^ (((n : ℝ) - 3) / 2) *
              (shiftedWeightFn n (-1 + (1 + y) * s) *
                shiftedRegFn (n - 2) (-1 + (1 + y) * s)) by ring, hcoeff]

/-! ### Real-complex compatibility, complex series, continuity, and positivity -/

/-- Compatibility of `complexShiftedWeightFn n` with `shiftedWeightFn n` for $n \ge 2$ and real
$y \ge -1$. -/
theorem complexShiftedWeightFn_ofReal {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : -1 ≤ y) :
    complexShiftedWeightFn n (y : ℂ) = shiftedWeightFn n y := by
  rw [complexShiftedWeightFn_apply, shiftedWeightFn_apply]
  have hn_re : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show ((y : ℂ) + (n : ℂ)) ^ 2 - 1 = (((y + (n : ℝ)) ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    complex_sqrt_ofReal_nonneg (by nlinarith)]
  push_cast; rfl

/-- Compatibility of `complexShiftedRegFn n` with `shiftedRegFn n` for $n \ge 2$ and real
$y \ge -1$. -/
theorem complexShiftedRegFn_ofReal {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : -1 ≤ y) :
    complexShiftedRegFn n (y : ℂ) = shiftedRegFn n y := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn3
    · rcases eq_or_lt_of_le hy with rfl | hy_gt
      · rw [Complex.ofReal_neg, Complex.ofReal_one, complexShiftedRegFn_two_apply,
          show (-1 : ℂ) + 2 = 1 by norm_num, Complex.arcsecReg_one, shiftedRegFn_neg_one,
          Complex.ofReal_one]
      · rw [complexShiftedRegFn_two_apply, shiftedRegFn_two_of_gt_neg_one hy_gt,
          show (y : ℂ) + 2 = ((y + 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.arcsecReg_ofReal (by linarith),
          show y + 2 - 1 = y + 1 by ring, ← Complex.ofReal_mul, ← Real.sqrt_mul two_pos.le,
          show 2 * (y + 1) = 2 + 2 * y by ring]
        push_cast; rfl
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
      · rcases eq_or_lt_of_le hy with rfl | hy_gt
        · simp
        · have hy_ne : (y : ℂ) ≠ -1 := fun h ↦ by
            have hr := congr_arg Complex.re h
            simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hr; linarith
          rw [complexShiftedRegFn_three_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy_ne,
            shiftedRegFn_three_of_gt_neg_one hy_gt,
            show (y : ℂ) + 3 = ((y + 3 : ℝ) : ℂ) by push_cast; ring,
            Complex.arcsec_ofReal (by rw [abs_of_pos (by linarith)]; linarith)]
          push_cast; rfl
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn4)
        rw [complexShiftedRegFn_add_four_apply, shiftedRegFn_eq_integral (by omega) hy,
          show p + 4 - 2 = p + 2 by omega]
        have hint_congr : (∫ s in (0 : ℝ)..1,
            (s ^ (((p : ℝ) + 1) / 2) : ℝ) •
              (complexShiftedWeightFn (p + 4) (-1 + (1 + (y : ℂ)) * (s : ℂ)) *
                complexShiftedRegFn (p + 2) (-1 + (1 + (y : ℂ)) * (s : ℂ)))) =
            ∫ s in (0 : ℝ)..1,
              ((s ^ ((((p + 4 : ℕ) : ℝ) - 3) / 2) *
                (shiftedWeightFn (p + 4) (-1 + (1 + y) * s) *
                  shiftedRegFn (p + 2) (-1 + (1 + y) * s)) : ℝ) : ℂ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          let u : ℝ := -1 + (1 + y) * s
          have hu : -1 ≤ u := by dsimp [u]; nlinarith [hs.1]
          rw [show (-1 : ℂ) + (1 + (y : ℂ)) * (s : ℂ) = (u : ℂ) by dsimp [u]; push_cast; ring,
            complexShiftedWeightFn_ofReal (by omega) hu, ih (p + 2) (by omega) (by omega) hu,
            show ((p : ℝ) + 1) / 2 = (((p + 4 : ℕ) : ℝ) - 3) / 2 by push_cast; ring,
            Complex.real_smul]
          push_cast; rfl
        rw [hint_congr, intervalIntegral.integral_ofReal]; push_cast; rfl

@[simp, grind =]
theorem complexShiftedRegFn_neg_one (n : ℕ) : complexShiftedRegFn n (-1) = 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    have h := complexShiftedRegFn_ofReal (n := m + 2) (by omega) (y := -1) le_rfl
    simpa using h

/-- Compatibility of `complexSchlafliFn n` with `schlafliFn n` for $n \ge 2$ and real
$x \ge n - 1$. -/
theorem complexSchlafliFn_ofReal {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 ≤ x) :
    complexSchlafliFn n (x : ℂ) = schlafliFn n x := by
  rw [complexSchlafliFn_eq_reg_mul hn (x : ℂ), schlafliFn_eq_reg_mul hn hx,
    show (x : ℂ) - (n : ℂ) + 1 = ((x - (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    show (x : ℂ) - (n : ℂ) = ((x - (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    complexShiftedRegFn_ofReal hn (by linarith), shiftedRegFn_apply, sub_add_cancel,
    show (((n : ℂ) - 1) / 2) = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by linarith)]
  push_cast; rfl

private lemma exists_hasSum_ball_of_differentiableOn {f : ℂ → ℂ} {c : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball c 1)) :
    ∃ d : ℕ → ℂ, d 0 = f c ∧
      ∀ w ∈ Metric.ball c 1, HasSum (fun k : ℕ ↦ d k * (w - c) ^ k) (f w) := by
  let r₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hr₀_pos : 0 < r₀ := by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
  have hsub₀ : Metric.closedBall c r₀ ⊆ Metric.ball c 1 :=
    Metric.closedBall_subset_ball (show (r₀ : ℝ) < 1 by change (1 / 2 : ℝ) < 1; norm_num)
  have hp₀ : HasFPowerSeriesOnBall f (cauchyPowerSeries f c r₀) c r₀ :=
    (hf.mono hsub₀).hasFPowerSeriesOnBall hr₀_pos
  let p := cauchyPowerSeries f c r₀
  refine ⟨fun k ↦ p.coeff k, by dsimp [FormalMultilinearSeries.coeff]; exact hp₀.coeff_zero 1,
    fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  let r : ℝ≥0 := ⟨(‖w - c‖ + 1) / 2, by positivity⟩
  have hr_pos : 0 < r := by change (0 : ℝ) < (‖w - c‖ + 1) / 2; positivity
  have hr_lt : (r : ℝ) < 1 := by change (‖w - c‖ + 1) / 2 < 1; linarith
  have hw_lt : ‖w - c‖ < (r : ℝ) := by change ‖w - c‖ < (‖w - c‖ + 1) / 2; linarith
  have hpr : HasFPowerSeriesOnBall f (cauchyPowerSeries f c r) c r :=
    (hf.mono (Metric.closedBall_subset_ball hr_lt)).hasFPowerSeriesOnBall hr_pos
  have hex : HasFPowerSeriesOnBall f p c r := hp₀.exchange_radius hpr
  have hs := hex.hasSum (y := w - c) (by rw [Metric.eball_coe]; simpa using hw_lt)
  rw [add_sub_cancel] at hs
  exact hs.congr_fun fun k ↦ by rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-- Convergent fractional power-series expansion of `complexSchlafliFn n` ($n \ge 2$) on the unit
disk $|z - (n - 1)| < 1$:
$f_n(z) = \sum_{k = 0}^\infty c_k (z - n + 1)^{k + (n - 1)/2}$ with $c_0 = C_n$. -/
theorem exists_hasSum_complexSchlafliFn_ball {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℕ → ℂ, c 0 = (schlafliRegFactor n : ℂ) ∧
      ∀ z ∈ Metric.ball ((n : ℂ) - 1) 1,
        HasSum (fun k : ℕ ↦ c k * (z - (n : ℂ) + 1) ^ ((k : ℂ) + ((n : ℂ) - 1) / 2))
          (complexSchlafliFn n z) := by
  obtain ⟨d, hd0, hd⟩ := exists_hasSum_ball_of_differentiableOn
    (differentiableOn_complexShiftedRegFn_ball_neg_one hn)
  rw [complexShiftedRegFn_neg_one] at hd0
  refine ⟨fun k ↦ (schlafliRegFactor n : ℂ) * d k, by dsimp; rw [hd0, mul_one], fun z hz ↦ ?_⟩
  let u : ℂ := z - (n : ℂ) + 1
  have hn_re : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · have hterm_zero : ∀ k : ℕ,
        (schlafliRegFactor n : ℂ) * d k * u ^ ((k : ℂ) + ((n : ℂ) - 1) / 2) = 0 := by
      intro k
      have hexp_ne : (k : ℂ) + ((n : ℂ) - 1) / 2 ≠ 0 := fun h0 ↦ by
        have hr := congr_arg Complex.re h0
        have hdiv_re : (((n : ℂ) - 1) / 2).re = ((n : ℝ) - 1) / 2 := by
          rw [show ((n : ℂ) - 1) / 2 = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re]
        rw [Complex.add_re, Complex.natCast_re, hdiv_re, Complex.zero_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hu0, Complex.zero_cpow hexp_ne, mul_zero]
    have hf_zero : complexSchlafliFn n z = 0 := by
      rw [complexSchlafliFn_eq_reg_mul hn z]
      change (schlafliRegFactor n : ℂ) * u ^ (((n : ℂ) - 1) / 2) *
        complexShiftedRegFn n (z - (n : ℂ)) = 0
      have hexp_ne : ((n : ℂ) - 1) / 2 ≠ 0 := fun h0 ↦ by
        have hr := congr_arg Complex.re h0
        rw [show ((n : ℂ) - 1) / 2 = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re, Complex.zero_re] at hr
        linarith
      rw [hu0, Complex.zero_cpow hexp_ne, mul_zero, zero_mul]
    change HasSum (fun k : ℕ ↦
      (schlafliRegFactor n : ℂ) * d k * u ^ ((k : ℂ) + ((n : ℂ) - 1) / 2))
      (complexSchlafliFn n z)
    simp_rw [hterm_zero, hf_zero]
    exact hasSum_zero
  · have hw_ball : z - (n : ℂ) ∈ Metric.ball (-1 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      convert hz using 2; ring
    have hs := hd (z - (n : ℂ)) hw_ball
    rw [sub_neg_eq_add] at hs
    have hs_mul := hs.mul_left ((schlafliRegFactor n : ℂ) * u ^ (((n : ℂ) - 1) / 2))
    rw [complexSchlafliFn_eq_reg_mul hn z]
    change HasSum (fun k : ℕ ↦
      (schlafliRegFactor n : ℂ) * d k * u ^ ((k : ℂ) + ((n : ℂ) - 1) / 2))
      ((schlafliRegFactor n : ℂ) * u ^ (((n : ℂ) - 1) / 2) * complexShiftedRegFn n (z - (n : ℂ)))
    refine hs_mul.congr_fun fun k ↦ ?_
    change (schlafliRegFactor n : ℂ) * d k * u ^ ((k : ℂ) + ((n : ℂ) - 1) / 2) =
      (schlafliRegFactor n : ℂ) * u ^ (((n : ℂ) - 1) / 2) * (d k * u ^ k)
    rw [Complex.cpow_add _ _ hu_ne, Complex.cpow_natCast]; ring

/-- For every $n \ge 2$, `complexSchlafliFn n` is an algebraic branch on $0 < |z - (n - 1)| < 1$ of
order $2$ when $n$ is even and order $1$ when $n$ is odd. -/
theorem isAlgebraicBranchOnAnnulus_complexSchlafliFn {n : ℕ} (hn : 2 ≤ n) :
    Complex.IsAlgebraicBranchOnAnnulus (complexSchlafliFn n) ((n : ℂ) - 1) 1
      (if Even n then 2 else 1) := by
  by_cases hev : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, Complex.isAlgebraicBranchOnAnnulus_iff]
    refine ⟨two_pos, one_pos, fun w ↦
      (schlafliRegFactor n : ℂ) * w ^ (n - 1) * complexShiftedRegFn n (w ^ 2 - 1), ?_, ?_⟩
    · intro w hw
      have hw1 : 0 < ‖w‖ ∧ ‖w‖ < 1 := by simpa [Real.one_rpow] using hw
      have hw_sq_ball : w ^ 2 - 1 ∈ Metric.ball (-1 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, norm_pow]
        nlinarith [hw1.1]
      have hd_poly : DifferentiableWithinAt ℂ (fun u : ℂ ↦ u ^ 2 - 1)
          {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < (1 : ℝ) ^ (1 / ((2 : ℕ) : ℝ))} w :=
        ((differentiableAt_id.pow 2).sub_const (1 : ℂ)).differentiableWithinAt
      have hd_reg := (differentiableOn_complexShiftedRegFn_ball_neg_one hn (w ^ 2 - 1)
        hw_sq_ball).comp w hd_poly fun u (hu : u ∈ {u : ℂ | 0 < ‖u‖ ∧
          ‖u‖ < (1 : ℝ) ^ (1 / ((2 : ℕ) : ℝ))}) ↦ by
          have hu1 : 0 < ‖u‖ ∧ ‖u‖ < 1 := by simpa [Real.one_rpow] using hu
          rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, norm_pow]
          nlinarith [hu1.1]
      exact ((differentiableWithinAt_id.pow (n - 1)).const_mul _).mul hd_reg
    · intro z hz0 _
      dsimp only
      rw [complexSchlafliFn_eq_reg_mul hn z]
      have hza_ne : z - ((n : ℂ) - 1) ≠ 0 := norm_pos_iff.mp hz0
      have hpow : ((z - ((n : ℂ) - 1)) ^ ((1 : ℂ) / ((2 : ℕ) : ℂ))) ^ (n - 1) =
          (z - (n : ℂ) + 1) ^ (((n : ℂ) - 1) / 2) := by
        rw [← zpow_natCast, Complex.cpow_one_div_zpow hza_ne 2 ((n - 1 : ℕ) : ℤ),
          show z - (n : ℂ) + 1 = z - ((n : ℂ) - 1) by ring]
        congr 1
        rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
      have hsq : ((z - ((n : ℂ) - 1)) ^ ((1 : ℂ) / ((2 : ℕ) : ℂ))) ^ 2 - 1 = z - (n : ℂ) := by
        have hhalf : (z - ((n : ℂ) - 1)) ^ ((1 : ℂ) / ((2 : ℕ) : ℂ)) =
            Complex.sqrt (z - ((n : ℂ) - 1)) := by norm_num [Complex.sqrt]
        rw [hhalf, Complex.sq_sqrt]; ring
      rw [hpow, hsq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev, Complex.isAlgebraicBranchOnAnnulus_one_iff]
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
    refine ⟨one_pos, fun z hz ↦ ?_⟩
    have hw_ball : z - (n : ℂ) ∈ Metric.ball (-1 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm]; convert hz.2 using 2; ring
    have hexp : ((n : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
    have hd_fn : DifferentiableWithinAt ℂ
        (fun u : ℂ ↦ (schlafliRegFactor n : ℂ) * (u - (n : ℂ) + 1) ^ m *
          complexShiftedRegFn n (u - (n : ℂ)))
        {u : ℂ | 0 < ‖u - ((n : ℂ) - 1)‖ ∧ ‖u - ((n : ℂ) - 1)‖ < 1} z := by
      have hd_sub : DifferentiableWithinAt ℂ (fun u : ℂ ↦ u - (n : ℂ))
          {u : ℂ | 0 < ‖u - ((n : ℂ) - 1)‖ ∧ ‖u - ((n : ℂ) - 1)‖ < 1} z :=
        (differentiableAt_id.sub_const (n : ℂ)).differentiableWithinAt
      have hd_reg := (differentiableOn_complexShiftedRegFn_ball_neg_one hn (z - (n : ℂ))
        hw_ball).comp z hd_sub fun u (hu : u ∈ {u : ℂ | 0 < ‖u - ((n : ℂ) - 1)‖ ∧
          ‖u - ((n : ℂ) - 1)‖ < 1}) ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          convert hu.2 using 2
          ring
      exact (((differentiableWithinAt_id.sub_const (n : ℂ)).add_const 1).pow m |>.const_mul _).mul
        hd_reg
    exact hd_fn.congr
      (fun u _ ↦ by rw [complexSchlafliFn_eq_reg_mul hn u, hexp, Complex.cpow_natCast])
      (by rw [complexSchlafliFn_eq_reg_mul hn z, hexp, Complex.cpow_natCast])

/-- Continuity of `shiftedRegFn n` ($n \ge 2$) on $[-1, +\infty)$. -/
theorem continuousOn_shiftedRegFn {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (shiftedRegFn n) (Set.Ici (-1)) := by
  have hcomp : ContinuousOn (fun y : ℝ ↦ (complexShiftedRegFn n (y : ℂ)).re) (Set.Ici (-1)) :=
    Complex.continuous_re.continuousOn.comp
      ((differentiableOn_complexShiftedRegFn_halfPlane hn).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun y hy ↦ by
          simp only [Set.mem_Ici, Set.mem_ofPred_eq, Complex.ofReal_re] at hy ⊢; linarith)
      (Set.mapsTo_univ _ _)
  exact hcomp.congr fun y hy ↦ by
    dsimp only; rw [complexShiftedRegFn_ofReal hn hy, Complex.ofReal_re]

/-- Continuity of `schlafliRegFn n` ($n \ge 2$) on $[n - 1, +\infty)$. -/
theorem continuousOn_schlafliRegFn {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (schlafliRegFn n) (Set.Ici ((n : ℝ) - 1)) := by
  have hcomp : ContinuousOn (fun x : ℝ ↦ shiftedRegFn n (x - (n : ℝ)))
      (Set.Ici ((n : ℝ) - 1)) :=
    (continuousOn_shiftedRegFn hn).comp (continuousOn_id.sub continuousOn_const)
      fun x hx ↦ show -1 ≤ x - (n : ℝ) by linarith [Set.mem_Ici.mp hx]
  exact hcomp.congr fun x _ ↦ by dsimp only; rw [shiftedRegFn_apply, sub_add_cancel]

/-- Continuity of $q_2$ on $[1, +\infty)$. -/
theorem continuousOn_schlafliRegFn_two : ContinuousOn (schlafliRegFn 2) (Set.Ici 1) := by
  have h := continuousOn_schlafliRegFn (n := 2) le_rfl; norm_num at h; exact h

/-- Strict positivity of `shiftedRegFn n y` for $n \ge 2$ and $y \ge -1$. -/
theorem shiftedRegFn_pos {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : -1 ≤ y) :
    0 < shiftedRegFn n y := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn3
    · rcases eq_or_lt_of_le hy with rfl | hy_gt
      · simp
      · rw [shiftedRegFn_two_of_gt_neg_one hy_gt]
        have harc_pos : 0 < Real.arcsec (y + 2) := by
          rw [← Real.arcsec_one]
          exact Real.strictMonoOn_arcsec_Ici (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl)
            (show (1 : ℝ) ≤ y + 2 by linarith) (by linarith)
        have hden_pos : 0 < Real.sqrt (2 + 2 * y) := Real.sqrt_pos.mpr (by linarith)
        positivity
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
      · rcases eq_or_lt_of_le hy with rfl | hy_gt
        · simp
        · rw [shiftedRegFn_three_of_gt_neg_one hy_gt]
          have harc_gt : Real.pi / 3 < Real.arcsec (y + 3) := by
            rw [← Real.arcsec_two]
            exact Real.strictMonoOn_arcsec_Ici (show (1 : ℝ) ≤ 2 by norm_num)
              (show (1 : ℝ) ≤ y + 3 by linarith) (by linarith)
          have hsub_pos : 0 < Real.arcsec (y + 3) - Real.pi / 3 := sub_pos.mpr harc_gt
          have hcoef_pos : 0 < 2 * Real.sqrt 3 / (y + 1) := by
            have hy1 : 0 < y + 1 := by linarith
            positivity
          positivity
      · rw [shiftedRegFn_eq_integral hn4 hy]
        have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
        have hprod_pos : 0 < (n : ℝ) * ((n : ℝ) - 2) := by nlinarith
        let f : ℝ → ℝ := fun s ↦
          s ^ (((n : ℝ) - 3) / 2) *
            (shiftedWeightFn n (-1 + (1 + y) * s) * shiftedRegFn (n - 2) (-1 + (1 + y) * s))
        have hG_cont : ContinuousOn (shiftedWeightFn n) (Set.Ici (-1)) := by
          rw [shiftedWeightFn_def]
          refine continuousOn_const.div
            ((continuousOn_id.add continuousOn_const).mul
              (((continuousOn_id.add continuousOn_const).pow 2 |>.sub continuousOn_const).sqrt))
            fun u hu ↦ ?_
          have hun : 3 ≤ u + (n : ℝ) := by linarith [Set.mem_Ici.mp hu]
          exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by nlinarith)).ne'
        have haff_maps : Set.MapsTo (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc 0 1) (Set.Ici (-1)) :=
          fun s hs ↦ show -1 ≤ -1 + (1 + y) * s by nlinarith [hs.1]
        have haff_cont : ContinuousOn (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc 0 1) := by fun_prop
        have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
            ((hG_cont.comp haff_cont haff_maps).mul
              ((continuousOn_shiftedRegFn (by omega)).comp haff_cont haff_maps))
        have hf_nonneg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f s := fun s hs ↦ by
          let u : ℝ := -1 + (1 + y) * s
          have hu : -1 ≤ u := by dsimp [u]; nlinarith [hs.1.le]
          have hun : 3 ≤ u + (n : ℝ) := by linarith
          have hsq : 0 < (u + (n : ℝ)) ^ 2 - 1 := by nlinarith
          have hG_pos : 0 < shiftedWeightFn n u := by rw [shiftedWeightFn_apply]; positivity
          have hQ_pos : 0 < shiftedRegFn (n - 2) u := ih (n - 2) (by omega) (by omega) hu
          have hrpow_nn : 0 ≤ s ^ (((n : ℝ) - 3) / 2) := Real.rpow_nonneg hs.1.le _
          dsimp [f]; positivity
        have hf_one_pos : 0 < f 1 := by
          dsimp [f]
          rw [Real.one_rpow, one_mul, show -1 + (1 + y) * 1 = y by ring]
          have hun : 3 ≤ y + (n : ℝ) := by linarith
          have hsq : 0 < (y + (n : ℝ)) ^ 2 - 1 := by nlinarith
          have hG_pos : 0 < shiftedWeightFn n y := by rw [shiftedWeightFn_apply]; positivity
          have hQ_pos : 0 < shiftedRegFn (n - 2) y := ih (n - 2) (by omega) (by omega) hy
          positivity
        exact mul_pos (by norm_num) (intervalIntegral.integral_pos zero_lt_one hf_cont hf_nonneg
          ⟨1, Set.right_mem_Icc.mpr zero_le_one, hf_one_pos⟩)

/-- Strict positivity of `schlafliRegFn n x` for $n \ge 2$ and $x \ge n - 1$. -/
theorem schlafliRegFn_pos {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 ≤ x) :
    0 < schlafliRegFn n x := by
  have h := shiftedRegFn_pos hn (y := x - (n : ℝ)) (by linarith)
  rwa [shiftedRegFn_apply, sub_add_cancel] at h

/-! ### Regularized ODE, Erratum 1 disproof, and shifted ODE -/

private lemma continuousOn_schlafliFn_Ici {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (schlafliFn n) (Set.Ici ((n : ℝ) - 1)) := by
  have hn_re : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ((continuousOn_const.mul
    (((continuousOn_id.sub continuousOn_const).add continuousOn_const).rpow_const
      fun _ _ ↦ Or.inr (by linarith))).mul (continuousOn_schlafliRegFn hn)).congr
    fun _ hx ↦ schlafliFn_eq_reg_mul hn hx

private lemma hasDerivAt_schlafliFn_of_gt {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 < x) :
    HasDerivAt (schlafliFn n)
      ((1 / Real.pi) * (schlafliFn (n - 2) (x - 2) / (x * Real.sqrt (x ^ 2 - 1)))) x := by
  have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_sub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ n)
  let g : ℝ → ℝ := fun z ↦ schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1))
  have hg_cont : ContinuousOn g (Set.Ici ((n : ℝ) - 1)) := by
    refine ((continuousOn_schlafliFn_Ici (by omega)).comp
      (show Continuous fun z : ℝ ↦ z - 2 by fun_prop).continuousOn fun z hz ↦ ?_).div
      (continuousOn_id.mul ((continuousOn_id.pow 2 |>.sub continuousOn_const).sqrt)) fun z hz ↦ ?_
    · rw [Set.mem_Ici, hn_sub2]; linarith [Set.mem_Ici.mp hz]
    · have hz_ge : 3 ≤ z := by linarith [Set.mem_Ici.mp hz]
      exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hg_contAt : ContinuousAt g x :=
    hg_cont.continuousAt (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) Set.Ioi_subset_Ici_self)
  have hg_int : IntervalIntegrable g volume (((n - 1 : ℕ) : ℝ)) x := by
    rw [hn_sub1]
    exact (hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx.le
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hg_cont.mono Set.Ioi_subset_Ici_self) x hx
  have hev : schlafliFn n =ᶠ[𝓝 x]
      fun t ↦ (1 / Real.pi) * ∫ z in (((n - 1 : ℕ) : ℝ))..t, g z := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < x by linarith)] with t ht
    exact schlafliFn_of_ge_two_of_gt_neg_one (by omega) ht
  exact ((intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_contAt).const_mul
    (1 / Real.pi)).congr_of_eventuallyEq hev

/-- Regularized first-order differential recurrence for $q_n(x)$ ($n \ge 4$, $x \ge n - 1$):
$2(x - n + 1) q_n'(x) + (n - 1) q_n(x) = g_n(x) q_{n - 2}(x - 2)$. -/
theorem regularized_schlafli_ode {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : (n : ℝ) - 1 ≤ x) :
    2 * (x - (n : ℝ) + 1) * deriv (schlafliRegFn n) x + ((n : ℝ) - 1) * schlafliRegFn n x =
      schlafliWeightFn n x * schlafliRegFn (n - 2) (x - 2) := by
  have hn_re : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ n)
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have hq_right : schlafliRegFn (n - 2) ((n : ℝ) - 1 - 2) = 1 := by
      rw [show (n : ℝ) - 1 - 2 = ((n - 2 : ℕ) : ℝ) - 1 by rw [hn_sub2]; ring]
      exact schlafliRegFn_self_sub_one (n - 2)
    have hg_val : schlafliWeightFn n ((n : ℝ) - 1) = (n : ℝ) - 1 := by
      have h := shiftedWeightFn_neg_one hn
      rwa [shiftedWeightFn_apply, show (-1 : ℝ) + (n : ℝ) = (n : ℝ) - 1 by ring,
        ← schlafliWeightFn_apply] at h
    rw [show (n : ℝ) - 1 - (n : ℝ) + 1 = 0 by ring, mul_zero, zero_mul, zero_add,
      schlafliRegFn_self_sub_one, mul_one, hg_val, hq_right, mul_one]
  · have hu_pos : 0 < x - (n : ℝ) + 1 := by linarith
    have hC_ne : schlafliRegFactor n ≠ 0 := (schlafliRegFactor_pos (by omega)).ne'
    have hd_f := hasDerivAt_schlafliFn_of_gt hn hgt
    have hd_den : HasDerivAt
        (fun t : ℝ ↦ schlafliRegFactor n * (t - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2))
        (schlafliRegFactor n * ((((n : ℝ) - 1) / 2) * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2)))
        x := by
      refine ((((hasDerivAt_id x).sub_const (n : ℝ)).add_const 1).rpow_const
        (p := ((n : ℝ) - 1) / 2) (Or.inl hu_pos.ne') |>.const_mul (schlafliRegFactor n)).congr_deriv
        ?_
      dsimp only [id]
      rw [show ((n : ℝ) - 1) / 2 - 1 = ((n : ℝ) - 3) / 2 by ring]; ring
    have hden_ne : schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) ≠ 0 :=
      mul_ne_zero hC_ne (Real.rpow_pos_of_pos hu_pos _).ne'
    have hq_diff : DifferentiableAt ℝ (schlafliRegFn n) x := by
      have hev : schlafliRegFn n =ᶠ[𝓝 x] fun t ↦
          schlafliFn n t / (schlafliRegFactor n * (t - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht using schlafliRegFn_of_ne n ht.ne'
      exact (hd_f.differentiableAt.div hd_den.differentiableAt hden_ne).congr_of_eventuallyEq hev
    have hd_prod : HasDerivAt (schlafliFn n)
        (schlafliRegFactor n * ((((n : ℝ) - 1) / 2) * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2)) *
            schlafliRegFn n x +
          schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) *
            deriv (schlafliRegFn n) x) x := by
      have hev : schlafliFn n =ᶠ[𝓝 x] fun t ↦
          schlafliRegFactor n * (t - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * schlafliRegFn n t := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        exact schlafliFn_eq_reg_mul (by omega) ht.le
      exact (hd_den.mul hq_diff.hasDerivAt).congr_of_eventuallyEq hev
    have heq_deriv := hd_prod.unique hd_f
    have hx2_ge : ((n - 2 : ℕ) : ℝ) - 1 ≤ x - 2 := by rw [hn_sub2]; linarith
    rw [schlafliFn_eq_reg_mul (by omega) hx2_ge,
      show x - 2 - ((n - 2 : ℕ) : ℝ) + 1 = x - (n : ℝ) + 1 by rw [hn_sub2]; ring,
      show (((n - 2 : ℕ) : ℝ) - 1) / 2 = ((n : ℝ) - 3) / 2 by rw [hn_sub2]; ring,
      show (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) =
        (x - (n : ℝ) + 1) * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2) by
        rw [← Real.rpow_one_add' hu_pos.le (by linarith)]; congr 1; ring] at heq_deriv
    have hrpow3_ne : (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hu_pos _).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hx_sqrt_ne : x * Real.sqrt (x ^ 2 - 1) ≠ 0 :=
      mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by nlinarith)).ne'
    rw [schlafliWeightFn_apply, ← schlafliRegFactor_ratio hn]
    refine mul_left_cancel₀ (mul_ne_zero hC_ne hrpow3_ne) ?_
    calc schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2) *
            (2 * (x - (n : ℝ) + 1) * deriv (schlafliRegFn n) x +
              ((n : ℝ) - 1) * schlafliRegFn n x)
        = 2 * (schlafliRegFactor n * ((((n : ℝ) - 1) / 2) *
              (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2)) * schlafliRegFn n x +
            schlafliRegFactor n * ((x - (n : ℝ) + 1) *
              (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2)) * deriv (schlafliRegFn n) x) := by ring
      _ = 2 * (1 / Real.pi * (schlafliRegFactor (n - 2) *
            (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2) * schlafliRegFn (n - 2) (x - 2) /
            (x * Real.sqrt (x ^ 2 - 1)))) := by rw [heq_deriv]
      _ = schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 3) / 2) *
            (2 * schlafliRegFactor (n - 2) / (Real.pi * schlafliRegFactor n) /
              (x * Real.sqrt (x ^ 2 - 1)) * schlafliRegFn (n - 2) (x - 2)) := by
            field_simp [hpi_ne, hC_ne, hx_sqrt_ne]

/-- Compiling disproof of the unshifted right-hand side $g_n(x) q_{n - 2}(x)$ at $n = 4, x = 4$. -/
theorem regularized_schlafli_ode_unshifted_rhs_false_at_four :
    2 * ((4 : ℝ) - 4 + 1) * deriv (schlafliRegFn 4) 4 + ((4 : ℝ) - 1) * schlafliRegFn 4 4 ≠
      schlafliWeightFn 4 4 * schlafliRegFn 2 4 := by
  have hode := regularized_schlafli_ode (n := 4) le_rfl (x := (4 : ℝ)) (by norm_num)
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, show 4 - 2 = 2 from rfl,
    show (4 : ℝ) - 2 = 2 by ring] at hode
  rw [hode]
  intro heq
  have hg_pos : 0 < schlafliWeightFn 4 4 := by rw [schlafliWeightFn_apply]; positivity
  have hq_eq : schlafliRegFn 2 2 = schlafliRegFn 2 4 := mul_left_cancel₀ hg_pos.ne' heq
  have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by positivity)
  have hrt3_ne : Real.sqrt 3 ≠ 0 := hrt3_pos.ne'
  have hq2 : schlafliRegFn 2 2 = Real.pi / (3 * Real.sqrt 2) := by
    have h := shiftedRegFn_two_of_gt_neg_one (y := (0 : ℝ)) (by norm_num)
    rw [shiftedRegFn_apply, show (0 : ℝ) + ((2 : ℕ) : ℝ) = 2 by norm_num,
      show (0 : ℝ) + 2 = 2 by ring, show (2 : ℝ) + 2 * 0 = 2 by ring, Real.arcsec_two] at h
    rw [h]; field_simp [hrt2_ne]
  have hq4 : schlafliRegFn 2 4 = Real.arcsec 4 / (Real.sqrt 2 * Real.sqrt 3) := by
    have h := shiftedRegFn_two_of_gt_neg_one (y := (2 : ℝ)) (by norm_num)
    rw [shiftedRegFn_apply, show (2 : ℝ) + ((2 : ℕ) : ℝ) = 4 by norm_num,
      show (2 : ℝ) + 2 = 4 by ring, show (2 : ℝ) + 2 * 2 = 2 * 3 by ring,
      Real.sqrt_mul two_pos.le] at h
    exact h
  rw [hq2, hq4] at hq_eq
  have harc_eq : Real.arcsec 4 = Real.pi * Real.sqrt 3 / 3 := by
    field_simp [hrt2_ne, hrt3_ne] at hq_eq; linarith
  have harc_lt : Real.arcsec 4 < Real.pi / 2 := by
    rw [Real.arcsec_def, ← Real.arccos_zero]
    exact Real.strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)
  have hrt3_gt : (3 : ℝ) / 2 < Real.sqrt 3 := by
    have hsq : ((3 : ℝ) / 2) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    nlinarith
  nlinarith [Real.pi_pos]

/-- Shift compatibility $x_{n - 2}(y) = x_n(y) - 2$ for $n \ge 2$. -/
theorem affineShift_sub_two {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    affineShift (n - 2) y = affineShift n y - 2 := by
  rw [affineShift_apply, affineShift_apply, Nat.cast_sub hn]; ring

/-- Shifted first-order differential recurrence for $Q_n(y)$ ($n \ge 4$, $y \ge -1$):
$2(1 + y) Q_n'(y) + (n - 1) Q_n(y) = G_n(y) Q_{n - 2}(y)$. -/
theorem shifted_regularized_ode {n : ℕ} (hn : 4 ≤ n) {y : ℝ} (hy : -1 ≤ y) :
    2 * (1 + y) * deriv (shiftedRegFn n) y + ((n : ℝ) - 1) * shiftedRegFn n y =
      shiftedWeightFn n y * shiftedRegFn (n - 2) y := by
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · rw [add_neg_cancel, mul_zero, zero_mul, zero_add, shiftedRegFn_neg_one, mul_one,
      shiftedWeightFn_neg_one hn, shiftedRegFn_neg_one, mul_one]
  · have hderiv_comp : deriv (shiftedRegFn n) y = deriv (schlafliRegFn n) (y + (n : ℝ)) := by
      rw [show shiftedRegFn n = fun t ↦ schlafliRegFn n (t + (n : ℝ))
        from funext (shiftedRegFn_apply n), deriv_comp_add_const]
    have hode := regularized_schlafli_ode hn (x := y + (n : ℝ)) (by linarith)
    rw [hderiv_comp, shiftedRegFn_apply, shiftedWeightFn_apply, ← schlafliWeightFn_apply,
      shiftedRegFn_apply, ← affineShift_apply (n - 2) y, affineShift_sub_two (by omega : 2 ≤ n) y,
      affineShift_apply n y, show 2 * (1 + y) = 2 * (y + (n : ℝ) - (n : ℝ) + 1) by ring]
    exact hode

end Papers.arxiv_2401_11517
