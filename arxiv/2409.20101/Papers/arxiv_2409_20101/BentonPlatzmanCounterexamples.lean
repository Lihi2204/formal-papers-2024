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

public import Papers.arxiv_2409_20101.BentonPlatzmanSinusoidal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counterexamples for the Printed Benton--Platzman Denominator

Formalizes the printed denominator discrepancy in Section 9, Test Case 7 (Sinusoidal wave problem)
of `arXiv:2409.20101v1` (`TV-KFDS_V1.1.tex`, lines 1949--1956) under standard Lean axioms on
`BentonPlatzmanHeatPotential`, `BentonPlatzmanSinusoidal`, and `TauCeti.PDE` carriers:

1. **Printed definitions**: `bentonPrintedDenom` with the extraneous factor of $n$ inside the
   cosine series, and `bentonPrintedSol` dividing the exact numerator by `bentonPrintedDenom`.
2. **Strict denominator and value counterexamples**:
   `bentonHeatPotential ν 1 t < bentonPrintedDenom ν 1 t` for all $\nu > 0, t \ge 0$; failure of
   the initial condition $-\sin(\pi x)$ at $(\nu, x, t) = (0.1, 0.5, 0)$; and strict disagreement
   with `bentonExactSol` at Test Case 7 parameters $(\nu, x, t) = (0.1, 0.5, 2.55237)$.
3. **Failure of the viscous Burgers PDE**: via large-time asymptotic expansion of the Burgers
   residual at $x = 1/4$, `bentonPrintedSol ν` fails `IsClassicalViscousBurgersOn` on
   $(0, 1) \times (0, \infty)$ and $(-1, 1) \times (0, \infty)$, as well as
   `IsDirichletViscousBurgersOn` on $[0, 1] \times (0, \infty)$, for every $\nu > 0$.

## Main declarations

* `Papers.arxiv_2409_20101.bentonPrintedDenom`, `bentonPrintedSol`,
  `bentonPrintedDenom_eq_cosSeries`
* `Papers.arxiv_2409_20101.bentonHeatPotential_lt_bentonPrintedDenom_one`,
  `bentonPrintedSol_initial_counterexample`, `bentonPrintedSol_tc7_counterexample`
* `Papers.arxiv_2409_20101.not_isClassicalViscousBurgersOn_bentonPrintedSol`,
  `not_isClassicalViscousBurgersOn_bentonPrintedSol_symmetric`,
  `not_isDirichletViscousBurgersOn_bentonPrintedSol`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  Section 9, Test Case 7 (lines 1949--1956, `\label{TC_7_VISC_KFDS}`).

## Source discrepancies

* Section 9, Test Case 7, line 1953 (`arXiv:2409.20101v1`): the denominator prints
  $a_0 + 2 \sum_{n=1}^{\infty} n a_n \exp(-\nu n^2 \pi^2 t) \cos(n \pi x)$ with an extraneous
  factor of $n$ inside the sum (`bentonPrintedDenom`, `bentonPrintedSol`), rather than
  $a_0 + 2 \sum_{n=1}^{\infty} a_n \exp(-\nu n^2 \pi^2 t) \cos(n \pi x)$ (`bentonHeatPotential`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_20101

open Filter Set Topology TauCeti.PDE
open scoped Real

/-! ### 1. Definitions and API -/

/-- Printed denominator $a_0 + 2 \sum_{n=1}^\infty n a_n \exp(-\nu n^2 \pi^2 t) \cos(n \pi x)$
containing an extraneous factor of $n$. -/
def bentonPrintedDenom (ν x t : ℝ) : ℝ :=
  bentonCoeff ν 0 +
    2 * ∑' n : ℕ,
      ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.cos (((n : ℝ) + 1) * Real.pi * x)

/-- Definitional expansion of `bentonPrintedDenom`. -/
theorem bentonPrintedDenom_def (ν : ℝ) :
    bentonPrintedDenom ν = fun x t ↦
      bentonCoeff ν 0 +
        2 * ∑' n : ℕ,
          ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
            Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
            Real.cos (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- Pointwise evaluation of `bentonPrintedDenom`. -/
@[simp, grind =]
theorem bentonPrintedDenom_apply (ν x t : ℝ) :
    bentonPrintedDenom ν x t =
      bentonCoeff ν 0 +
        2 * ∑' n : ℕ,
          ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
            Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
            Real.cos (((n : ℝ) + 1) * Real.pi * x) := by rfl

/-- Printed sinusoidal formula obtained by dividing the exact numerator by `bentonPrintedDenom`. -/
def bentonPrintedSol (ν x t : ℝ) : ℝ :=
  4 * Real.pi * ν *
    (∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
      Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
      Real.sin (((n : ℝ) + 1) * Real.pi * x)) /
    bentonPrintedDenom ν x t

/-- Definitional expansion of `bentonPrintedSol`. -/
theorem bentonPrintedSol_def (ν : ℝ) :
    bentonPrintedSol ν = fun x t ↦
      4 * Real.pi * ν *
        (∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
          Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
          Real.sin (((n : ℝ) + 1) * Real.pi * x)) /
        bentonPrintedDenom ν x t := by rfl

/-- Pointwise evaluation of `bentonPrintedSol`. -/
@[simp, grind =]
theorem bentonPrintedSol_apply (ν x t : ℝ) :
    bentonPrintedSol ν x t =
      4 * Real.pi * ν *
        (∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
          Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
          Real.sin (((n : ℝ) + 1) * Real.pi * x)) /
        bentonPrintedDenom ν x t := by rfl

/-- Representation of `bentonPrintedDenom` via `bentonCosSeries 1`. -/
theorem bentonPrintedDenom_eq_cosSeries (ν x t : ℝ) :
    bentonPrintedDenom ν x t = bentonCoeff ν 0 + 2 * bentonCosSeries 1 ν x t := by
  rw [bentonPrintedDenom_apply, bentonCosSeries_apply]
  exact congrArg (fun s ↦ bentonCoeff ν 0 + 2 * s)
    (tsum_congr fun n ↦ by simp only [bentonCosTerm_apply, pow_one])

/-! ### 2. Denominator, initial-value, and Test Case 7 counterexamples -/

private lemma tsum_even_add_odd_zero {f : ℕ → ℝ} (hf : Summable f)
    (heven : ∀ m : ℕ, f (2 * m) = 0) :
    ∑' k : ℕ, f k = ∑' m : ℕ, f (2 * m + 1) := by
  have hse : Summable fun m : ℕ ↦ f (2 * m) := by simp_rw [heven]; exact summable_zero
  have hso : Summable fun m : ℕ ↦ f (2 * m + 1) := hf.comp_injective fun a b h ↦ by omega
  have hs := tsum_even_add_odd hse hso
  simp_rw [heven, tsum_zero, zero_add] at hs
  exact hs.symm

/-- For every $\nu > 0$ and $t \ge 0$, `bentonHeatPotential ν 1 t < bentonPrintedDenom ν 1 t`,
showing the extraneous factor of $n$ alters the denominator strictly. -/
theorem bentonHeatPotential_lt_bentonPrintedDenom_one {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    bentonHeatPotential ν 1 t < bentonPrintedDenom ν 1 t := by
  let κ : ℝ := 1 / (2 * Real.pi * ν)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hterm_eq : ∀ n : ℕ, bentonCosTerm 1 ν 1 t n - bentonCosTerm 0 ν 1 t n =
      (n : ℝ) * Real.besselI ((n + 1 : ℕ) : ℝ) κ *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) := fun n ↦ by
    rw [bentonCosTerm_apply, bentonCosTerm_apply, pow_one, pow_zero, one_mul, bentonCoeff_apply]
    have hcos : Real.cos (((n : ℝ) + 1) * Real.pi * 1) = (-1 : ℝ) ^ (n + 1) := by
      rw [show ((n : ℝ) + 1) * Real.pi * 1 = 0 + ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        cos_add_nat_mul_pi, Real.cos_zero, mul_one]
    have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [hcos, Nat.cast_add, Nat.cast_one]
    calc ((n : ℝ) + 1) * ((-1 : ℝ) ^ (n + 1) * Real.besselI ((n : ℝ) + 1) κ) *
            Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) * (-1 : ℝ) ^ (n + 1) -
          (-1 : ℝ) ^ (n + 1) * Real.besselI ((n : ℝ) + 1) κ *
            Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) * (-1 : ℝ) ^ (n + 1)
        = (n : ℝ) * Real.besselI ((n : ℝ) + 1) κ *
            Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
            ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) := by ring
      _ = _ := by rw [hsign, mul_one]
  have hsub : bentonPrintedDenom ν 1 t - bentonHeatPotential ν 1 t =
      2 * ∑' n : ℕ, (n : ℝ) * Real.besselI ((n + 1 : ℕ) : ℝ) κ *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) := by
    rw [bentonPrintedDenom_eq_cosSeries, bentonHeatPotential_eq_cosSeries]
    have hs1 := summable_bentonCosTerm 1 hν.le ht 1
    have hs0 := summable_bentonCosTerm 0 hν.le ht 1
    rw [show bentonCoeff ν 0 + 2 * bentonCosSeries 1 ν 1 t -
        (bentonCoeff ν 0 + 2 * bentonCosSeries 0 ν 1 t) =
        2 * (bentonCosSeries 1 ν 1 t - bentonCosSeries 0 ν 1 t) by ring,
      bentonCosSeries_apply, bentonCosSeries_apply, ← hs1.tsum_sub hs0]
    congr 1; exact tsum_congr hterm_eq
  have hsum_diff : Summable fun n : ℕ ↦ (n : ℝ) * Real.besselI ((n + 1 : ℕ) : ℝ) κ *
      Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) :=
    ((summable_bentonCosTerm 1 hν.le ht 1).sub (summable_bentonCosTerm 0 hν.le ht 1)).congr
      hterm_eq
  have hpos_term : 0 < (1 : ℝ) * Real.besselI ((1 + 1 : ℕ) : ℝ) κ *
      Real.exp (-ν * (((1 : ℝ) + 1) * Real.pi) ^ 2 * t) := by
    have hb := Real.besselI_pos (by norm_num : (-1 : ℝ) < ((1 + 1 : ℕ) : ℝ)) hκ
    positivity
  have hle_sum := hsum_diff.le_tsum 1 fun n _ ↦ by
    have hb := Real.besselI_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)] : (-1 : ℝ) < ((n + 1 : ℕ) : ℝ)) hκ
    positivity
  have hpos_sum : 0 < ∑' n : ℕ, (n : ℝ) * Real.besselI ((n + 1 : ℕ) : ℝ) κ *
      Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) :=
    lt_of_lt_of_le (by simpa using hpos_term) hle_sum
  linarith

private lemma geometric_even_coeff_bound (m : ℕ) :
    ((2 * (m + 1) + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (2 * (m + 1) + 2) /
        (((2 * (m + 1) + 2).factorial : ℕ) : ℝ) ≤
      (3 / 24 * (5 / 6 : ℝ) ^ 4) * (1 / 10 : ℝ) ^ m := by
  induction m with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
    have hf2 : (2 * (m + 2) + 2).factorial =
        (2 * m + 6) * (2 * m + 5) * (2 * (m + 1) + 2).factorial := by
      rw [show 2 * (m + 2) + 2 = (2 * m + 5) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 5 = (2 * m + 4) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 4 = 2 * (m + 1) + 2 by omega]; ring
    have hpow : (5 / 6 : ℝ) ^ (2 * (m + 2) + 2) =
        (5 / 6 : ℝ) ^ (2 * (m + 1) + 2) * (25 / 36 : ℝ) := by
      rw [show 2 * (m + 2) + 2 = (2 * (m + 1) + 2) + 2 by omega, pow_add]; norm_num
    have hstep :
        ((2 * (m + 2) + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (2 * (m + 2) + 2) /
            (((2 * (m + 2) + 2).factorial : ℕ) : ℝ) =
          (((2 * (m + 1) + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (2 * (m + 1) + 2) /
              (((2 * (m + 1) + 2).factorial : ℕ) : ℝ)) *
            ((25 / 36 : ℝ) * ((2 * m + 5 : ℕ) : ℝ) /
              (((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ))) := by
      rw [hf2, hpow]
      have h3 : (2 * (m + 1) + 1 : ℕ) = 2 * m + 3 := by omega
      have h5 : (2 * (m + 2) + 1 : ℕ) = 2 * m + 5 := by omega
      rw [h3, h5]; push_cast
      have hfac0 : (((2 * (m + 1) + 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hfac0]
    have hratio : (25 / 36 : ℝ) * ((2 * m + 5 : ℕ) : ℝ) /
        (((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ)) ≤ 1 / 10 := by
      have hm5 : (0 : ℝ) < ((2 * m + 5 : ℕ) : ℝ) := by positivity
      have hm6 : (6 : ℝ) ≤ ((2 * m + 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * m + 6)
      have hm3 : (3 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 3)
      have hcancel : (25 / 36 : ℝ) * ((2 * m + 5 : ℕ) : ℝ) /
          (((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ)) =
          (25 / 36 : ℝ) / (((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ)) := by
        field_simp [hm5.ne']
      rw [hcancel, div_le_iff₀ (by positivity)]; nlinarith
    calc ((2 * (m + 1 + 1) + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (2 * (m + 1 + 1) + 2) /
            (((2 * (m + 1 + 1) + 2).factorial : ℕ) : ℝ)
        ≤ ((3 / 24 * (5 / 6 : ℝ) ^ 4) * (1 / 10 : ℝ) ^ m) * (1 / 10 : ℝ) := by
          rw [show m + 1 + 1 = m + 2 from rfl, hstep]
          exact mul_le_mul ih hratio (by positivity) (by positivity)
      _ = (3 / 24 * (5 / 6 : ℝ) ^ 4) * (1 / 10 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma bentonPrintedDenom_lt_bentonHeatPotential_ten_half {t : ℝ} (ht : 0 ≤ t) :
    bentonPrintedDenom (1 / 10) (1 / 2) t < bentonHeatPotential (1 / 10) (1 / 2) t := by
  let ν : ℝ := 1 / 10
  let κ : ℝ := 1 / (2 * Real.pi * ν)
  have hν : (0 : ℝ) < ν := by norm_num
  have hκ_eq : κ = 5 / Real.pi := by dsimp only [κ, ν]; ring
  have hκ_lo : (3 / 4 : ℝ) < κ / 2 := by
    rw [hκ_eq, show (5 / Real.pi) / 2 = 5 / (2 * Real.pi) by ring, lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hκ_hi : κ / 2 < 5 / 6 := by
    rw [hκ_eq, show (5 / Real.pi) / 2 = 5 / (2 * Real.pi) by ring, div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have hκ_pos : 0 < κ := by linarith
  have hexp_bound : Real.exp ((κ / 2) ^ 2) < 3 := by
    have hsq : (κ / 2) ^ 2 < 1 := by nlinarith
    linarith [Real.exp_lt_exp.mpr hsq, Real.exp_one_lt_d9]
  have hI2_lo : (9 / 32 : ℝ) < Real.besselI 2 κ := by
    have hb := besselI_nat_ge_leading hκ_pos 2
    have hnum : (9 / 32 : ℝ) < (κ / 2) ^ 2 / (Nat.factorial 2 : ℝ) := by
      have : (9 / 16 : ℝ) < (κ / 2) ^ 2 := by nlinarith
      norm_num [Nat.factorial] at this ⊢; linarith
    exact hnum.trans_le hb
  let f : ℕ → ℝ := fun n ↦
    (n : ℝ) * bentonCoeff ν (n + 1) * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
      Real.cos (((n : ℝ) + 1) * Real.pi * (1 / 2))
  have hf_sum : Summable f :=
    ((summable_bentonCosTerm 1 hν.le ht (1 / 2)).sub
      (summable_bentonCosTerm 0 hν.le ht (1 / 2))).congr fun n ↦ by
      rw [bentonCosTerm_apply, bentonCosTerm_apply, pow_one, pow_zero, one_mul]; ring
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = -Real.besselI 2 κ * Real.exp (-ν * (2 * Real.pi) ^ 2 * t) := by
    dsimp only [f]
    rw [bentonCoeff_apply, show (1 : ℝ) / (2 * Real.pi * ν) = κ from rfl,
      show (((1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num
  have heven_zero : ∀ m : ℕ, f (2 * m + 2) = 0 := fun m ↦ by
    dsimp only [f]
    rw [show (((2 * m + 2 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2) =
        Real.pi / 2 + (m + 1 : ℕ) * Real.pi by push_cast; ring,
      cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]
  have htail_eq : ∑' n : ℕ, f (n + 2) = ∑' m : ℕ, f (2 * (m + 1) + 1) := by
    have h := tsum_even_add_odd_zero ((summable_nat_add_iff 2).mpr hf_sum) heven_zero
    rw [h]; exact tsum_congr fun m ↦ by rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
  let q : ℝ := Real.exp (-ν * (2 * Real.pi) ^ 2 * t)
  have hq_pos : 0 < q := Real.exp_pos _
  have hterm_tail : ∀ m : ℕ,
      |f (2 * (m + 1) + 1)| ≤ ((3 * (3 / 24 * (5 / 6 : ℝ) ^ 4)) * (1 / 10 : ℝ) ^ m) * q := by
    intro m; dsimp only [f]
    rw [bentonCoeff_apply, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (m + 1) + 1 : ℕ)),
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-ν * (((2 * (m + 1) + 1 : ℕ) + 1 : ℝ) * Real.pi) ^ 2 * t) ≤ q := by
      refine Real.exp_le_exp.mpr ?_
      have h2 : (2 : ℝ) ≤ ((2 * (m + 1) + 1 : ℕ) + 1 : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ 2 * (m + 1) + 2)
      have hsq : (2 : ℝ) ^ 2 ≤ (((2 * (m + 1) + 1 : ℕ) + 1 : ℝ)) ^ 2 := by nlinarith
      nlinarith [show 0 ≤ ν * Real.pi ^ 2 * t by positivity]
    have hb_le : |Real.besselI (((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) (1 / (2 * Real.pi * ν))| ≤
        (5 / 6 : ℝ) ^ (2 * (m + 1) + 2) / (((2 * (m + 1) + 2).factorial : ℕ) : ℝ) * 3 := by
      have hb := abs_besselI_natCast_le (2 * (m + 1) + 2) κ
      rw [abs_of_pos hκ_pos] at hb
      have hp : (κ / 2) ^ (2 * (m + 1) + 2) ≤ (5 / 6 : ℝ) ^ (2 * (m + 1) + 2) :=
        pow_le_pow_left₀ (by positivity) hκ_hi.le _
      rw [show (((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) = ((2 * (m + 1) + 2 : ℕ) : ℝ) by
        push_cast; ring, show (1 : ℝ) / (2 * Real.pi * ν) = κ from rfl]
      calc |Real.besselI ((2 * (m + 1) + 2 : ℕ) : ℝ) κ|
          ≤ (κ / 2) ^ (2 * (m + 1) + 2) / (((2 * (m + 1) + 2).factorial : ℕ) : ℝ) *
              Real.exp ((κ / 2) ^ 2) := hb
        _ ≤ (5 / 6 : ℝ) ^ (2 * (m + 1) + 2) / (((2 * (m + 1) + 2).factorial : ℕ) : ℝ) * 3 := by
            gcongr
    have hgb := geometric_even_coeff_bound m
    have hcos_le : |Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| ≤ 1 :=
      Real.abs_cos_le_one _
    have hmul_bdd : ((2 * (m + 1) + 1 : ℕ) : ℝ) *
          |Real.besselI (((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * (((2 * (m + 1) + 1 : ℕ) + 1 : ℝ) * Real.pi) ^ 2 * t) *
          |Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| ≤
        ((2 * (m + 1) + 1 : ℕ) : ℝ) *
          ((5 / 6 : ℝ) ^ (2 * (m + 1) + 2) / (((2 * (m + 1) + 2).factorial : ℕ) : ℝ) * 3) *
          q * 1 := by
      gcongr
    have hcast : ((2 * (m + 1) + 1 : ℕ) : ℝ) *
          |Real.besselI ((2 * (m + 1) + 1 + 1 : ℕ) : ℝ) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) *
          |Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| =
        ((2 * (m + 1) + 1 : ℕ) : ℝ) *
          |Real.besselI (((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) *
          |Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| := by
      push_cast; rfl
    calc ((2 * (m + 1) + 1 : ℕ) : ℝ) *
          |Real.besselI ((2 * (m + 1) + 1 + 1 : ℕ) : ℝ) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) *
          |Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))|
        ≤ ((2 * (m + 1) + 1 : ℕ) : ℝ) *
            ((5 / 6 : ℝ) ^ (2 * (m + 1) + 2) / (((2 * (m + 1) + 2).factorial : ℕ) : ℝ) * 3) *
            q * 1 := hcast.trans_le hmul_bdd
      _ = 3 * (((2 * (m + 1) + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (2 * (m + 1) + 2) /
            (((2 * (m + 1) + 2).factorial : ℕ) : ℝ)) * q := by ring
      _ ≤ ((3 * (3 / 24 * (5 / 6 : ℝ) ^ 4)) * (1 / 10 : ℝ) ^ m) * q := by
            have h3 := mul_le_mul_of_nonneg_left hgb (by norm_num : (0 : ℝ) ≤ 3)
            rw [← mul_assoc] at h3
            exact mul_le_mul_of_nonneg_right h3 hq_pos.le
  have hgeom : HasSum (fun m : ℕ ↦ ((3 * (3 / 24 * (5 / 6 : ℝ) ^ 4)) * (1 / 10 : ℝ) ^ m) * q)
      ((3 * (3 / 24 * (5 / 6 : ℝ) ^ 4)) * (1 - 1 / 10 : ℝ)⁻¹ * q) :=
    (((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 10 : ℝ) < 1)).mul_left
      (3 * (3 / 24 * (5 / 6 : ℝ) ^ 4))).mul_right q).congr_fun fun m ↦ by ring
  have hs_odd_abs : Summable fun m : ℕ ↦ f (2 * (m + 1) + 1) :=
    hf_sum.comp_injective fun a b h ↦ by omega
  have htail_le : ∑' m : ℕ, f (2 * (m + 1) + 1) ≤
      (3 * (3 / 24 * (5 / 6 : ℝ) ^ 4)) * (1 - 1 / 10 : ℝ)⁻¹ * q :=
    (hs_odd_abs.tsum_le_tsum (fun m ↦ (le_abs_self _).trans (hterm_tail m))
      hgeom.summable).trans_eq hgeom.tsum_eq
  have hsum_neg : ∑' n : ℕ, f n < 0 := by
    rw [hf_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf_sum).tsum_eq_zero_add,
      hf0, hf1, zero_add, htail_eq]
    have hcoeff_lt : (3 * (3 / 24 * (5 / 6 : ℝ) ^ 4)) * (1 - 1 / 10 : ℝ)⁻¹ < 9 / 32 := by norm_num
    nlinarith [hq_pos]
  have hdiff : bentonPrintedDenom ν (1 / 2) t - bentonHeatPotential ν (1 / 2) t =
      2 * ∑' n : ℕ, f n := by
    rw [bentonPrintedDenom_eq_cosSeries, bentonHeatPotential_eq_cosSeries]
    have hs1 := summable_bentonCosTerm 1 hν.le ht (1 / 2)
    have hs0 := summable_bentonCosTerm 0 hν.le ht (1 / 2)
    rw [show bentonCoeff ν 0 + 2 * bentonCosSeries 1 ν (1 / 2) t -
        (bentonCoeff ν 0 + 2 * bentonCosSeries 0 ν (1 / 2) t) =
        2 * (bentonCosSeries 1 ν (1 / 2) t - bentonCosSeries 0 ν (1 / 2) t) by ring,
      bentonCosSeries_apply, bentonCosSeries_apply, ← hs1.tsum_sub hs0]
    exact congrArg (2 * ·) (tsum_congr fun n ↦ by
      rw [bentonCosTerm_apply, bentonCosTerm_apply, pow_one, pow_zero, one_mul]; ring)
  linarith

/-- Rigorous counterexample at $\nu = 1/10, x = 1/2, t = 0$: the printed denominator differs
strictly from `bentonHeatPotential`, so `bentonPrintedSol` fails the sinusoidal initial condition
$u(x, 0) = -\sin(\pi x)$. -/
theorem bentonPrintedSol_initial_counterexample :
    bentonPrintedDenom (1 / 10) (1 / 2) 0 < bentonHeatPotential (1 / 10) (1 / 2) 0 ∧
      bentonPrintedSol (1 / 10) (1 / 2) 0 ≠ -Real.sin (Real.pi * (1 / 2)) := by
  have hden := bentonPrintedDenom_lt_bentonHeatPotential_ten_half (le_refl 0)
  refine ⟨hden, ?_⟩
  have hν : (0 : ℝ) < 1 / 10 := by norm_num
  have hex := bentonExactSol_zero_time hν (1 / 2)
  rw [bentonExactSol_eq hν.le (1 / 2) le_rfl] at hex
  have hnum_eq :
      4 * Real.pi * (1 / 10 : ℝ) *
          (∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff (1 / 10) (n + 1) *
            Real.exp (-(1 / 10 : ℝ) * (((n : ℝ) + 1) * Real.pi) ^ 2 * 0) *
            Real.sin (((n : ℝ) + 1) * Real.pi * (1 / 2))) =
        -Real.sin (Real.pi * (1 / 2)) * bentonHeatPotential (1 / 10) (1 / 2) 0 :=
    (div_eq_iff (bentonHeatPotential_pos hν (1 / 2) le_rfl).ne').mp hex
  have hsin : -Real.sin (Real.pi * (1 / 2)) = -1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  intro heq
  rw [bentonPrintedSol_apply, hnum_eq, hsin] at heq
  by_cases hd0 : bentonPrintedDenom (1 / 10) (1 / 2) 0 = 0
  · rw [hd0, div_zero] at heq; norm_num at heq
  · have hmul : -1 * bentonHeatPotential (1 / 10) (1 / 2) 0 =
        -1 * bentonPrintedDenom (1 / 10) (1 / 2) 0 := (div_eq_iff hd0).mp heq
    linarith

/-- Rigorous counterexample at the Test Case 7 parameters
$(\nu, x, t) = (0.1, 0.5, 2.55237)$: the printed solution differs strictly from `bentonExactSol`. -/
theorem bentonPrintedSol_tc7_counterexample :
    bentonPrintedSol (1 / 10) (1 / 2) (255237 / 100000) ≠
      bentonExactSol (1 / 10) (1 / 2) (255237 / 100000) := by
  let ν : ℝ := 1 / 10
  let t : ℝ := 255237 / 100000
  let κ : ℝ := 1 / (2 * Real.pi * ν)
  have hν : (0 : ℝ) < ν := by norm_num
  have ht : (0 : ℝ) ≤ t := by norm_num
  have hden := bentonPrintedDenom_lt_bentonHeatPotential_ten_half ht
  have hκ_eq : κ = 5 / Real.pi := by dsimp only [κ, ν]; ring
  have hκ_lo : (3 / 4 : ℝ) < κ / 2 := by
    rw [hκ_eq, show (5 / Real.pi) / 2 = 5 / (2 * Real.pi) by ring, lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hκ_hi : κ / 2 < 5 / 6 := by
    rw [hκ_eq, show (5 / Real.pi) / 2 = 5 / (2 * Real.pi) by ring, div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have hκ_pos : 0 < κ := by linarith
  have hI1_lo : (3 / 4 : ℝ) < Real.besselI 1 κ := by
    have hb := besselI_nat_ge_leading hκ_pos 1
    simp only [Nat.cast_one, pow_one, Nat.factorial_one, div_one] at hb
    exact hκ_lo.trans_le hb
  let q1 : ℝ := Real.exp (-ν * Real.pi ^ 2 * t)
  have hq1_pos : 0 < q1 := Real.exp_pos _
  have hexp_ratio : ∀ n : ℕ,
      Real.exp (-ν * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 * t) ≤ (1 / 64 : ℝ) * q1 := by
    intro n
    have hdiff_pow : (6 : ℝ) ≤ ν * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 * t := by
      have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have h3 : (3 : ℝ) ≤ ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 - 1) := by nlinarith
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      dsimp only [ν, t]; nlinarith
    have h2_6 : (64 : ℝ) ≤ Real.exp 6 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2e 6
        _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
        _ = Real.exp 6 := by norm_num
    have hinv : Real.exp (-(ν * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 * t)) ≤ 1 / 64 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (h2_6.trans (Real.exp_le_exp.mpr hdiff_pow))
    calc Real.exp (-ν * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 * t)
        = Real.exp (-(ν * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 * t)) * q1 := by
          dsimp only [q1]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 64 : ℝ) * q1 := mul_le_mul_of_nonneg_right hinv hq1_pos.le
  let s : ℕ → ℝ := fun n ↦ bentonSinTerm 1 ν (1 / 2) t n
  have hs_sum : Summable s := summable_bentonSinTerm 1 hν.le ht (1 / 2)
  have hs0 : s 0 = -Real.besselI 1 κ * q1 := by
    dsimp only [s, q1]
    rw [bentonSinTerm_apply, pow_one, bentonCoeff_apply,
      show (1 : ℝ) / (2 * Real.pi * ν) = κ from rfl,
      show (((0 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hs_tail : ∀ n : ℕ,
      s (n + 1) ≤
        (3 * (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ n / (n.factorial : ℝ))) * ((1 / 64 : ℝ) * q1) := by
    intro n
    refine (le_abs_self _).trans ?_
    dsimp only [s]
    rw [bentonSinTerm_apply, pow_one, bentonCoeff_apply, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1),
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_bound : Real.exp ((κ / 2) ^ 2) < 3 := by
      have hsq : (κ / 2) ^ 2 < 1 := by nlinarith
      linarith [Real.exp_lt_exp.mpr hsq, Real.exp_one_lt_d9]
    have hb_le : |Real.besselI (((n + 1 : ℕ) : ℝ) + 1) (1 / (2 * Real.pi * ν))| ≤
        (5 / 6 : ℝ) ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) * 3 := by
      have hb := abs_besselI_natCast_le (n + 2) κ
      rw [abs_of_pos hκ_pos] at hb
      have hp : (κ / 2) ^ (n + 2) ≤ (5 / 6 : ℝ) ^ (n + 2) :=
        pow_le_pow_left₀ (by positivity) hκ_hi.le _
      rw [show (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
        show (1 : ℝ) / (2 * Real.pi * ν) = κ from rfl]
      calc |Real.besselI ((n + 2 : ℕ) : ℝ) κ|
          ≤ (κ / 2) ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) * Real.exp ((κ / 2) ^ 2) := hb
        _ ≤ (5 / 6 : ℝ) ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) * 3 := by gcongr
    have hsin : |Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| ≤ 1 :=
      Real.abs_sin_le_one _
    have hexp_n : Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) ≤
        (1 / 64 : ℝ) * q1 := by
      rw [show -ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t =
          -ν * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 * t by ring]
      exact hexp_ratio n
    have hfac_cancel : (((n + 1 : ℕ) : ℝ) + 1) *
        ((5 / 6 : ℝ) ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) * 3) ≤
        3 * (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ n / (n.factorial : ℝ)) := by
      have h1 : (((n + 2).factorial : ℕ) : ℝ) =
          (((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ)) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [h1, show (5 / 6 : ℝ) ^ (n + 2) = (5 / 6 : ℝ) ^ 2 * (5 / 6 : ℝ) ^ n by
        rw [pow_add]; ring]
      have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hden_pos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) := by positivity
      have hdiv1 : (5 / 6 : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ≤ 5 / 6 := by
        calc (5 / 6 : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ≤ (5 / 6 : ℝ) ^ 2 / 1 := by gcongr
          _ ≤ 5 / 6 := by norm_num
      have hsimp : (((n + 1 : ℕ) : ℝ) + 1) *
          ((5 / 6 : ℝ) ^ 2 * (5 / 6 : ℝ) ^ n /
            ((((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) * 3) =
          3 * ((5 / 6 : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) * ((5 / 6 : ℝ) ^ n / (n.factorial : ℝ)) := by
        field_simp [hden_pos.ne']
      rw [hsimp]; gcongr
    have hprod_le : (((n + 1 : ℕ) : ℝ) + 1) *
          |Real.besselI (((n + 1 : ℕ) : ℝ) + 1) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) *
          |Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| ≤
        (((n + 1 : ℕ) : ℝ) + 1) *
          ((5 / 6 : ℝ) ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) * 3) *
          ((1 / 64 : ℝ) * q1) * 1 := by
      gcongr
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) *
          |Real.besselI ((n + 1 + 1 : ℕ) : ℝ) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) *
          |Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| =
        (((n + 1 : ℕ) : ℝ) + 1) *
          |Real.besselI (((n + 1 : ℕ) : ℝ) + 1) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) *
          |Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))| := by
      push_cast; rfl
    calc (((n + 1 : ℕ) : ℝ) + 1) *
          |Real.besselI ((n + 1 + 1 : ℕ) : ℝ) (1 / (2 * Real.pi * ν))| *
          Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) *
          |Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2))|
        = _ := hcast
      _ ≤ (((n + 1 : ℕ) : ℝ) + 1) *
            ((5 / 6 : ℝ) ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) * 3) *
            ((1 / 64 : ℝ) * q1) * 1 := hprod_le
      _ ≤ (3 * (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ n / (n.factorial : ℝ))) * ((1 / 64 : ℝ) * q1) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hfac_cancel (by positivity)
  have hexp_sum : HasSum (fun n : ℕ ↦
      (3 * (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ n / (n.factorial : ℝ))) * ((1 / 64 : ℝ) * q1))
      ((3 * (5 / 6 : ℝ) * Real.exp (5 / 6)) * ((1 / 64 : ℝ) * q1)) := by
    have h0 : HasSum (fun n : ℕ ↦ (5 / 6 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (5 / 6)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (5 / 6 : ℝ)
    exact ((h0.mul_left (3 * (5 / 6 : ℝ))).mul_right ((1 / 64 : ℝ) * q1)).congr_fun
      fun n ↦ by ring
  have hs_sum_tail : ∑' n : ℕ, s (n + 1) ≤ (3 * (5 / 6 : ℝ) * Real.exp (5 / 6)) *
      ((1 / 64 : ℝ) * q1) :=
    (((summable_nat_add_iff 1).mpr hs_sum).tsum_le_tsum hs_tail hexp_sum.summable).trans_eq
      hexp_sum.tsum_eq
  have he56 : Real.exp (5 / 6 : ℝ) ≤ 3 := by
    have h1 := Real.exp_le_exp.mpr (by norm_num : (5 / 6 : ℝ) ≤ 1)
    linarith [Real.exp_one_lt_d9]
  have hsum_neg : ∑' n : ℕ, s n < 0 := by
    rw [hs_sum.tsum_eq_zero_add, hs0]
    have hbd : (3 * (5 / 6 : ℝ) * Real.exp (5 / 6)) * (1 / 64 : ℝ) ≤ 15 / 128 := by nlinarith
    nlinarith [hq1_pos, hI1_lo]
  have hnum_ne : 4 * Real.pi * ν * ∑' n : ℕ, s n ≠ 0 := by
    have hneg : 4 * Real.pi * ν * ∑' n : ℕ, s n < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hsum_neg
    exact hneg.ne
  intro heq
  rw [bentonPrintedSol_apply, bentonExactSol_eq hν.le (1 / 2) ht] at heq
  have heq' : (4 * Real.pi * ν * ∑' n : ℕ, s n) / bentonPrintedDenom ν (1 / 2) t =
      (4 * Real.pi * ν * ∑' n : ℕ, s n) / bentonHeatPotential ν (1 / 2) t := by
    simpa only [s, bentonSinTerm_apply, pow_one] using heq
  by_cases hd0 : bentonPrintedDenom ν (1 / 2) t = 0
  · rw [hd0, div_zero] at heq'
    exact (div_ne_zero hnum_ne (bentonHeatPotential_pos hν (1 / 2) ht).ne') heq'.symm
  · have hpos := (bentonHeatPotential_pos hν (1 / 2) ht).ne'
    have h1 : (4 * Real.pi * ν * ∑' n : ℕ, s n) * bentonHeatPotential ν (1 / 2) t =
        (4 * Real.pi * ν * ∑' n : ℕ, s n) * bentonPrintedDenom ν (1 / 2) t := by
      have hdiv := (div_eq_iff hd0).mp heq'
      calc (4 * Real.pi * ν * ∑' n : ℕ, s n) * bentonHeatPotential ν (1 / 2) t
          = ((4 * Real.pi * ν * ∑' n : ℕ, s n) / bentonHeatPotential ν (1 / 2) t *
              bentonPrintedDenom ν (1 / 2) t) * bentonHeatPotential ν (1 / 2) t := by rw [← hdiv]
        _ = (4 * Real.pi * ν * ∑' n : ℕ, s n) * bentonPrintedDenom ν (1 / 2) t := by
            field_simp [hpos]
    have hdeq : bentonHeatPotential ν (1 / 2) t = bentonPrintedDenom ν (1 / 2) t :=
      mul_left_cancel₀ hnum_ne h1
    linarith [hden]

/-! ### 3. Large-time residual asymptotics and failure of the Burgers PDE -/

private lemma tendsto_bentonCosSeries_div_exp {c : ℕ → ℝ} (hc : Summable fun n ↦ |c n|)
    {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ ↦
        (∑' n : ℕ, c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t)) /
          Real.exp (-ν * Real.pi ^ 2 * t)) atTop (𝓝 (c 0)) := by
  let q : ℝ → ℝ := fun t ↦ Real.exp (-ν * Real.pi ^ 2 * t)
  have hrem : Tendsto (fun t : ℝ ↦
      (∑' n : ℕ, c (n + 1) * Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)) /
        q t) atTop (𝓝 0) := by
    let M : ℝ := ∑' n : ℕ, |c (n + 1)|
    have hexp_lim : Tendsto (fun t : ℝ ↦ M * Real.exp (-3 * ν * Real.pi ^ 2 * t))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by nlinarith [sq_pos_of_pos Real.pi_pos] : -3 * ν * Real.pi ^ 2 < 0)))
    have hexp_neg : Tendsto (fun t : ℝ ↦ -(M * Real.exp (-3 * ν * Real.pi ^ 2 * t)))
        atTop (𝓝 0) := by simpa only [neg_zero] using hexp_lim.neg
    have hbound : ∀ᶠ t in atTop,
        |(∑' n : ℕ, c (n + 1) *
            Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)) / q t| ≤
          M * Real.exp (-3 * ν * Real.pi ^ 2 * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hq : 0 < q t := Real.exp_pos _
      have hq_def : q t = Real.exp (-ν * Real.pi ^ 2 * t) := rfl
      have hterm_sum : Summable fun n : ℕ ↦
          c (n + 1) * Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) := by
        refine .of_norm_bounded ((summable_nat_add_iff 1).mpr hc) fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (exp_decay_le_one hν.le ht (n + 1))
      have h1 : |∑' n : ℕ, c (n + 1) *
            Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)| ≤
          ∑' n : ℕ, |c (n + 1)| * (Real.exp (-3 * ν * Real.pi ^ 2 * t) * q t) := by
        calc |∑' n : ℕ, c (n + 1) *
              Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)|
            ≤ ∑' n : ℕ, ‖c (n + 1) *
                Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)‖ :=
              norm_tsum_le_tsum_norm hterm_sum.norm
          _ ≤ ∑' n : ℕ, |c (n + 1)| * (Real.exp (-3 * ν * Real.pi ^ 2 * t) * q t) := by
              refine hterm_sum.norm.tsum_le_tsum (fun n ↦ ?_)
                (((summable_nat_add_iff 1).mpr hc).mul_right _)
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [hq_def, ← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
                exact_mod_cast (by omega : 2 ≤ n + 2)
              have hsq : (4 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
              have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
              have h4 : 4 * (ν * Real.pi ^ 2 * t) ≤
                  ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t := by
                have hvt : 0 ≤ ν * t := mul_nonneg hν.le ht
                calc 4 * (ν * Real.pi ^ 2 * t)
                    = (ν * t) * (4 * Real.pi ^ 2) := by ring
                  _ ≤ (ν * t) * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by gcongr
                  _ = ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t := by rw [mul_pow]; ring
              linarith
      rw [tsum_mul_right] at h1
      rw [abs_div, abs_of_pos hq]
      calc |∑' n : ℕ, c (n + 1) *
              Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)| / q t
          ≤ M * (Real.exp (-3 * ν * Real.pi ^ 2 * t) * q t) / q t := by gcongr
        _ = M * Real.exp (-3 * ν * Real.pi ^ 2 * t) := by field_simp [hq.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_neg hexp_lim
      (hbound.mono fun _ ht ↦ neg_le_of_abs_le ht)
      (hbound.mono fun _ ht ↦ le_of_abs_le ht)
  have heq : (fun t : ℝ ↦
      (∑' n : ℕ, c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t)) / q t) =ᶠ[atTop]
      fun t ↦ c 0 + (∑' n : ℕ, c (n + 1) *
        Real.exp (-ν * ((((n + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)) / q t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsum : Summable fun n : ℕ ↦ c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) := by
      refine .of_norm_bounded hc fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (exp_decay_le_one hν.le ht n)
    rw [hsum.tsum_eq_zero_add]
    have h0 : Real.exp (-ν * ((((0 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) = q t := by
      dsimp only [q]; congr 1; simp
    have hq0 : q t ≠ 0 := (Real.exp_pos _).ne'
    rw [h0, add_div, mul_div_cancel_right₀ _ hq0]
  rw [← add_zero (c 0)]
  exact (tendsto_const_nhds.add hrem).congr' heq.symm

private lemma tendsto_bentonSinSeries_div_exp_four {c : ℕ → ℝ} (hc : Summable fun n ↦ |c n|)
    (hc0 : c 0 = 0) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ ↦
        (∑' n : ℕ, c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t)) /
          (Real.exp (-ν * Real.pi ^ 2 * t)) ^ 4) atTop (𝓝 (c 1)) := by
  let q : ℝ → ℝ := fun t ↦ Real.exp (-ν * Real.pi ^ 2 * t)
  have hrem : Tendsto (fun t : ℝ ↦
      (∑' n : ℕ, c (n + 2) * Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)) /
        (q t) ^ 4) atTop (𝓝 0) := by
    let M : ℝ := ∑' n : ℕ, |c (n + 2)|
    have hexp_lim : Tendsto (fun t : ℝ ↦ M * Real.exp (-5 * ν * Real.pi ^ 2 * t))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by nlinarith [sq_pos_of_pos Real.pi_pos] : -5 * ν * Real.pi ^ 2 < 0)))
    have hexp_neg : Tendsto (fun t : ℝ ↦ -(M * Real.exp (-5 * ν * Real.pi ^ 2 * t)))
        atTop (𝓝 0) := by simpa only [neg_zero] using hexp_lim.neg
    have hbound : ∀ᶠ t in atTop,
        |(∑' n : ℕ, c (n + 2) *
            Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)) / (q t) ^ 4| ≤
          M * Real.exp (-5 * ν * Real.pi ^ 2 * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hq : 0 < (q t) ^ 4 := pow_pos (Real.exp_pos _) 4
      have hq4 : (q t) ^ 4 = Real.exp (-4 * ν * Real.pi ^ 2 * t) := by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hterm_sum : Summable fun n : ℕ ↦
          c (n + 2) * Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) := by
        refine .of_norm_bounded ((summable_nat_add_iff 2).mpr hc) fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (exp_decay_le_one hν.le ht (n + 2))
      have h1 : |∑' n : ℕ, c (n + 2) *
            Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)| ≤
          ∑' n : ℕ, |c (n + 2)| * (Real.exp (-5 * ν * Real.pi ^ 2 * t) * (q t) ^ 4) := by
        calc |∑' n : ℕ, c (n + 2) *
              Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)|
            ≤ ∑' n : ℕ, ‖c (n + 2) *
                Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)‖ :=
              norm_tsum_le_tsum_norm hterm_sum.norm
          _ ≤ ∑' n : ℕ, |c (n + 2)| * (Real.exp (-5 * ν * Real.pi ^ 2 * t) * (q t) ^ 4) := by
              refine hterm_sum.norm.tsum_le_tsum (fun n ↦ ?_)
                (((summable_nat_add_iff 2).mpr hc).mul_right _)
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [hq4, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) + 1 := by
                exact_mod_cast (by omega : 3 ≤ n + 3)
              have hsq : (9 : ℝ) ≤ (((n + 2 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
              have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
              have h9 : 9 * (ν * Real.pi ^ 2 * t) ≤
                  ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t := by
                have hvt : 0 ≤ ν * t := mul_nonneg hν.le ht
                calc 9 * (ν * Real.pi ^ 2 * t)
                    = (ν * t) * (9 * Real.pi ^ 2) := by ring
                  _ ≤ (ν * t) * ((((n + 2 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by gcongr
                  _ = ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t := by rw [mul_pow]; ring
              linarith
      rw [tsum_mul_right] at h1
      have hq4_ne : (q t) ^ 4 ≠ 0 := hq.ne'
      rw [abs_div, abs_of_pos hq]
      calc |∑' n : ℕ, c (n + 2) *
              Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)| / (q t) ^ 4
          ≤ M * (Real.exp (-5 * ν * Real.pi ^ 2 * t) * (q t) ^ 4) / (q t) ^ 4 := by gcongr
        _ = M * Real.exp (-5 * ν * Real.pi ^ 2 * t) := by
            rw [← mul_assoc, mul_div_cancel_right₀ _ hq4_ne]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_neg hexp_lim
      (hbound.mono fun _ ht ↦ neg_le_of_abs_le ht)
      (hbound.mono fun _ ht ↦ le_of_abs_le ht)
  have heq : (fun t : ℝ ↦
      (∑' n : ℕ, c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t)) / (q t) ^ 4) =ᶠ[atTop]
      fun t ↦ c 1 + (∑' n : ℕ, c (n + 2) *
        Real.exp (-ν * ((((n + 2 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t)) / (q t) ^ 4 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsum : Summable fun n : ℕ ↦ c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) := by
      refine .of_norm_bounded hc fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (exp_decay_le_one hν.le ht n)
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add,
      hc0, zero_mul, zero_add]
    have hq4 : Real.exp (-ν * ((((0 + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) = (q t) ^ 4 := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hq0 : (q t) ^ 4 ≠ 0 := pow_ne_zero 4 (Real.exp_pos _).ne'
    rw [show c (0 + 1) * Real.exp (-ν * ((((0 + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 * t) =
        c 1 * (q t) ^ 4 by rw [hq4], add_div, mul_div_cancel_right₀ _ hq0]
  rw [← add_zero (c 1)]
  exact (tendsto_const_nhds.add hrem).congr' heq.symm

private lemma bentonPrintedDenom_ge_half_eventually {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ t : ℝ in atTop, ∀ y : ℝ, 1 / 2 ≤ bentonPrintedDenom ν y t := by
  let M : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * |bentonCoeff ν (n + 1)|
  have hM_lim : Tendsto (fun t : ℝ ↦ M * Real.exp (-ν * Real.pi ^ 2 * t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by nlinarith [sq_pos_of_pos Real.pi_pos] : -ν * Real.pi ^ 2 < 0)))
  filter_upwards [hM_lim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop (0 : ℝ)] with t ht_bd ht y
  have ha0 : (1 : ℝ) ≤ bentonCoeff ν 0 := by
    rw [bentonCoeff_apply, pow_zero, one_mul, Nat.cast_zero]
    exact Real.one_le_besselI_zero_left _
  have hcos_bd : |bentonCosSeries 1 ν y t| ≤ M * Real.exp (-ν * Real.pi ^ 2 * t) := by
    have hs := summable_bentonCosTerm 1 hν.le ht y
    have hterm : ∀ n : ℕ, ‖bentonCosTerm 1 ν y t n‖ ≤
        ((n : ℝ) + 1) * |bentonCoeff ν (n + 1)| * Real.exp (-ν * Real.pi ^ 2 * t) := fun n ↦ by
      rw [Real.norm_eq_abs, bentonCosTerm_apply, pow_one, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) ≤
          Real.exp (-ν * Real.pi ^ 2 * t) := by
        refine Real.exp_le_exp.mpr ?_
        have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hmul : ν * Real.pi ^ 2 * t ≤ ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t := by
          have hvt : 0 ≤ ν * t := mul_nonneg hν.le ht
          calc ν * Real.pi ^ 2 * t
              = (ν * t) * (1 * Real.pi ^ 2) := by ring
            _ ≤ (ν * t) * (((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by gcongr
            _ = ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t := by rw [mul_pow]; ring
        linarith
      have hcos1 : |Real.cos (((n : ℝ) + 1) * Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
      calc ((n : ℝ) + 1) * |bentonCoeff ν (n + 1)| *
            Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
            |Real.cos (((n : ℝ) + 1) * Real.pi * y)|
          ≤ ((n : ℝ) + 1) * |bentonCoeff ν (n + 1)| * Real.exp (-ν * Real.pi ^ 2 * t) * 1 := by
            gcongr
        _ = ((n : ℝ) + 1) * |bentonCoeff ν (n + 1)| * Real.exp (-ν * Real.pi ^ 2 * t) := by ring
    have hsum_bd : Summable fun n : ℕ ↦
        ((n : ℝ) + 1) * |bentonCoeff ν (n + 1)| * Real.exp (-ν * Real.pi ^ 2 * t) := by
      simpa only [pow_one] using (summable_pow_mul_abs_bentonCoeff 1 ν).mul_right
        (Real.exp (-ν * Real.pi ^ 2 * t))
    have hM_eq : ∑' n : ℕ, ((n : ℝ) + 1) * |bentonCoeff ν (n + 1)| *
          Real.exp (-ν * Real.pi ^ 2 * t) = M * Real.exp (-ν * Real.pi ^ 2 * t) :=
      tsum_mul_right
    rw [bentonCosSeries_apply, ← Real.norm_eq_abs]
    exact ((norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hterm hsum_bd)).trans_eq
      hM_eq
  have ht_bd' : M * Real.exp (-ν * Real.pi ^ 2 * t) < 1 / 4 := ht_bd
  rw [bentonPrintedDenom_eq_cosSeries]
  linarith [(abs_le.mp hcos_bd).1, ht_bd']

private lemma bentonPrintedSol_residual_quarter_eq {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t)
    (hD_ne : ∀ y : ℝ, bentonPrintedDenom ν y t ≠ 0) :
    viscousBurgersResidual ν (bentonPrintedSol ν) (1 / 4) t =
      ((4 * Real.pi ^ 2 * ν * bentonCosSeries 2 ν (1 / 4) t) *
        bentonPrintedDenom ν (1 / 4) t -
        (4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) *
        (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t)) *
        ((4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) +
          2 * ν * (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t)) /
        (bentonPrintedDenom ν (1 / 4) t) ^ 3 := by
  have hsol : ∀ y s : ℝ, bentonPrintedSol ν y s =
      (4 * Real.pi * ν * bentonSinSeries 1 ν y s) / bentonPrintedDenom ν y s := fun y s ↦ by
    rw [bentonPrintedSol_apply, bentonSinSeries_apply]; simp_rw [bentonSinTerm_apply, pow_one]
  have hNx : ∀ y : ℝ, HasDerivAt (fun z ↦ 4 * Real.pi * ν * bentonSinSeries 1 ν z t)
      (4 * Real.pi ^ 2 * ν * bentonCosSeries 2 ν y t) y := fun y ↦
    ((hasDerivAt_bentonSinSeries_space 1 hν ht.le y).const_mul (4 * Real.pi * ν)).congr_deriv
      (by ring)
  have hNxx : HasDerivAt (fun z ↦ 4 * Real.pi ^ 2 * ν * bentonCosSeries 2 ν z t)
      (-4 * Real.pi ^ 3 * ν * bentonSinSeries 3 ν (1 / 4) t) (1 / 4) :=
    ((hasDerivAt_bentonCosSeries_space 2 hν ht.le (1 / 4)).const_mul
      (4 * Real.pi ^ 2 * ν)).congr_deriv (by ring)
  have hNt : HasDerivAt (fun s ↦ 4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) s)
      (-4 * Real.pi ^ 3 * ν ^ 2 * bentonSinSeries 3 ν (1 / 4) t) t :=
    ((hasDerivAt_bentonSinSeries_time 1 hν (1 / 4) ht).const_mul
      (4 * Real.pi * ν)).congr_deriv (by ring)
  have hDx : ∀ y : ℝ, HasDerivAt (fun z ↦ bentonPrintedDenom ν z t)
      (-2 * Real.pi * bentonSinSeries 2 ν y t) y := fun y ↦ by
    have hd := ((hasDerivAt_bentonCosSeries_space 1 hν ht.le y).const_mul 2).const_add
      (bentonCoeff ν 0)
    simp_rw [← bentonPrintedDenom_eq_cosSeries] at hd
    exact hd.congr_deriv (by ring)
  have hDxx : HasDerivAt (fun z ↦ -2 * Real.pi * bentonSinSeries 2 ν z t)
      (-2 * Real.pi ^ 2 * bentonCosSeries 3 ν (1 / 4) t) (1 / 4) :=
    ((hasDerivAt_bentonSinSeries_space 2 hν ht.le (1 / 4)).const_mul (-2 * Real.pi)).congr_deriv
      (by ring)
  have hDt : HasDerivAt (fun s ↦ bentonPrintedDenom ν (1 / 4) s)
      (-2 * ν * Real.pi ^ 2 * bentonCosSeries 3 ν (1 / 4) t) t := by
    have hd := ((hasDerivAt_bentonCosSeries_time 1 hν (1 / 4) ht).const_mul 2).const_add
      (bentonCoeff ν 0)
    simp_rw [← bentonPrintedDenom_eq_cosSeries] at hd
    exact hd.congr_deriv (by ring)
  have hut : HasDerivAt (fun s ↦ bentonPrintedSol ν (1 / 4) s)
      (((-4 * Real.pi ^ 3 * ν ^ 2 * bentonSinSeries 3 ν (1 / 4) t) *
          bentonPrintedDenom ν (1 / 4) t -
        (4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) *
          (-2 * ν * Real.pi ^ 2 * bentonCosSeries 3 ν (1 / 4) t)) /
        (bentonPrintedDenom ν (1 / 4) t) ^ 2) t :=
    (hNt.fun_div hDt (hD_ne (1 / 4))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hsol (1 / 4) s)
  have hux_fn : deriv (fun y ↦ bentonPrintedSol ν y t) =
      fun y ↦ ((4 * Real.pi ^ 2 * ν * bentonCosSeries 2 ν y t) * bentonPrintedDenom ν y t -
        (4 * Real.pi * ν * bentonSinSeries 1 ν y t) * (-2 * Real.pi * bentonSinSeries 2 ν y t)) /
        (bentonPrintedDenom ν y t) ^ 2 := by
    ext y
    exact ((hNx y).fun_div (hDx y) (hD_ne y) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ hsol z t)).deriv
  have hnum_x : HasDerivAt (fun y ↦
      (4 * Real.pi ^ 2 * ν * bentonCosSeries 2 ν y t) * bentonPrintedDenom ν y t -
        (4 * Real.pi * ν * bentonSinSeries 1 ν y t) * (-2 * Real.pi * bentonSinSeries 2 ν y t))
      ((-4 * Real.pi ^ 3 * ν * bentonSinSeries 3 ν (1 / 4) t) * bentonPrintedDenom ν (1 / 4) t -
        (4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) *
          (-2 * Real.pi ^ 2 * bentonCosSeries 3 ν (1 / 4) t)) (1 / 4) := by
    have h1 := hNxx.fun_mul (hDx (1 / 4))
    have h2 := (hNx (1 / 4)).fun_mul hDxx
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hden_x : HasDerivAt (fun y ↦ (bentonPrintedDenom ν y t) ^ 2)
      (2 * bentonPrintedDenom ν (1 / 4) t * (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t))
      (1 / 4) :=
    ((hDx (1 / 4)).pow 2).congr_deriv (by ring)
  have huxx : deriv (deriv (fun y ↦ bentonPrintedSol ν y t)) (1 / 4) =
      (((-4 * Real.pi ^ 3 * ν * bentonSinSeries 3 ν (1 / 4) t) * bentonPrintedDenom ν (1 / 4) t -
          (4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) *
            (-2 * Real.pi ^ 2 * bentonCosSeries 3 ν (1 / 4) t)) *
          (bentonPrintedDenom ν (1 / 4) t) ^ 2 -
        ((4 * Real.pi ^ 2 * ν * bentonCosSeries 2 ν (1 / 4) t) * bentonPrintedDenom ν (1 / 4) t -
          (4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) *
            (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t)) *
          (2 * bentonPrintedDenom ν (1 / 4) t * (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t))) /
        ((bentonPrintedDenom ν (1 / 4) t) ^ 2) ^ 2 := by
    rw [hux_fn]
    exact (hnum_x.fun_div hden_x (pow_ne_zero 2 (hD_ne (1 / 4)))).deriv
  rw [viscousBurgersResidual_apply, hut.deriv, huxx, hux_fn, hsol]
  field_simp [hD_ne (1 / 4)]; ring

private lemma tendsto_bentonCosSeries_quarter {k : ℕ} {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ ↦ bentonCosSeries k ν (1 / 4) t / Real.exp (-ν * Real.pi ^ 2 * t))
      atTop (𝓝 (bentonCoeff ν 1 * Real.cos (Real.pi / 4))) := by
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
    Real.cos (((n : ℝ) + 1) * Real.pi * (1 / 4))
  have hc : Summable fun n ↦ |c n| :=
    (summable_pow_mul_abs_bentonCoeff k ν).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ by
      dsimp only [c]; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  have h := tendsto_bentonCosSeries_div_exp hc hν
  have hc0 : c 0 = bentonCoeff ν 1 * Real.cos (Real.pi / 4) := by
    dsimp only [c]; rw [Nat.cast_zero, zero_add, one_pow, one_mul, zero_add]
    congr 2; ring
  have hs : ∀ t, (∑' n : ℕ, c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t)) =
      bentonCosSeries k ν (1 / 4) t := fun t ↦ by
    rw [bentonCosSeries_apply]
    refine tsum_congr fun n ↦ ?_
    dsimp only [c]; rw [bentonCosTerm_apply]; ring
  rw [hc0] at h
  exact h.congr fun t ↦ by rw [hs t]

private lemma tendsto_bentonSinSeries_quarter {k : ℕ} {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ ↦ bentonSinSeries k ν (1 / 4) t / Real.exp (-ν * Real.pi ^ 2 * t))
      atTop (𝓝 (bentonCoeff ν 1 * Real.sin (Real.pi / 4))) := by
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ k * bentonCoeff ν (n + 1) *
    Real.sin (((n : ℝ) + 1) * Real.pi * (1 / 4))
  have hc : Summable fun n ↦ |c n| :=
    (summable_pow_mul_abs_bentonCoeff k ν).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ by
      dsimp only [c]; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
  have h := tendsto_bentonCosSeries_div_exp hc hν
  have hc0 : c 0 = bentonCoeff ν 1 * Real.sin (Real.pi / 4) := by
    dsimp only [c]; rw [Nat.cast_zero, zero_add, one_pow, one_mul, zero_add]
    congr 2; ring
  have hs : ∀ t, (∑' n : ℕ, c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t)) =
      bentonSinSeries k ν (1 / 4) t := fun t ↦ by
    rw [bentonSinSeries_apply]
    refine tsum_congr fun n ↦ ?_
    dsimp only [c]; rw [bentonSinTerm_apply]; ring
  rw [hc0] at h
  exact h.congr fun t ↦ by rw [hs t]

/-- For every $\nu > 0$, `bentonPrintedSol ν` fails the classical viscous Burgers PDE on
$(0, 1) \times (0, \infty)$. -/
theorem not_isClassicalViscousBurgersOn_bentonPrintedSol {ν : ℝ} (hν : 0 < ν) :
    ¬ IsClassicalViscousBurgersOn ν (bentonPrintedSol ν) (Ioo 0 1) (Ioi 0) := by
  let κ : ℝ := 1 / (2 * Real.pi * ν)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hev_D := bentonPrintedDenom_ge_half_eventually hν
  have hres_eq : ∀ᶠ t : ℝ in atTop,
      viscousBurgersResidual ν (bentonPrintedSol ν) (1 / 4) t =
        ((4 * Real.pi ^ 2 * ν * bentonCosSeries 2 ν (1 / 4) t) *
          bentonPrintedDenom ν (1 / 4) t -
          (4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) *
          (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t)) *
          ((4 * Real.pi * ν * bentonSinSeries 1 ν (1 / 4) t) +
            2 * ν * (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t)) /
          (bentonPrintedDenom ν (1 / 4) t) ^ 3 := by
    filter_upwards [hev_D, eventually_gt_atTop (0 : ℝ)] with t htD ht
    exact bentonPrintedSol_residual_quarter_eq hν.le ht fun y ↦ by linarith [htD y]
  let q : ℝ → ℝ := fun t ↦ Real.exp (-ν * Real.pi ^ 2 * t)
  have hq_lim : Tendsto q atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by nlinarith [sq_pos_of_pos Real.pi_pos]))
  have hD_lim : Tendsto (fun t ↦ bentonPrintedDenom ν (1 / 4) t) atTop (𝓝 (bentonCoeff ν 0)) := by
    have heq : (fun t ↦ bentonPrintedDenom ν (1 / 4) t) =
        fun t ↦ bentonCoeff ν 0 + 2 * ((bentonCosSeries 1 ν (1 / 4) t / q t) * q t) := by
      ext t; rw [bentonPrintedDenom_eq_cosSeries, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    rw [heq]
    have hcos1 := (tendsto_bentonCosSeries_quarter (k := 1) hν).mul hq_lim
    rw [mul_zero] at hcos1
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hcos1)
  have hcos2_lim : Tendsto (fun t ↦ bentonCosSeries 2 ν (1 / 4) t / q t) atTop
      (𝓝 (bentonCoeff ν 1 * Real.cos (Real.pi / 4))) := tendsto_bentonCosSeries_quarter hν
  have hsin1_lim : Tendsto (fun t ↦ bentonSinSeries 1 ν (1 / 4) t / q t) atTop
      (𝓝 (bentonCoeff ν 1 * Real.sin (Real.pi / 4))) := tendsto_bentonSinSeries_quarter hν
  have hsin2_lim : Tendsto (fun t ↦ bentonSinSeries 2 ν (1 / 4) t) atTop (𝓝 0) := by
    have h := (tendsto_bentonSinSeries_quarter (k := 2) hν).mul hq_lim
    rw [mul_zero] at h
    exact h.congr fun t ↦ div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hdiff_lim : Tendsto (fun t ↦ (bentonSinSeries 1 ν (1 / 4) t -
      bentonSinSeries 2 ν (1 / 4) t) / (q t) ^ 4) atTop (𝓝 (-2 * bentonCoeff ν 2)) := by
    let c : ℕ → ℝ := fun n ↦
      (((n : ℝ) + 1) ^ 1 - ((n : ℝ) + 1) ^ 2) * bentonCoeff ν (n + 1) *
        Real.sin (((n : ℝ) + 1) * Real.pi * (1 / 4))
    have hc_sum : Summable fun n ↦ |c n| := by
      refine ((summable_pow_mul_abs_bentonCoeff 1 ν).add
        (summable_pow_mul_abs_bentonCoeff 2 ν)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun n ↦ ?_)
      dsimp only [c]; rw [abs_mul, abs_mul]
      have h1 : |((n : ℝ) + 1) ^ 1 - ((n : ℝ) + 1) ^ 2| ≤
          ((n : ℝ) + 1) ^ 1 + ((n : ℝ) + 1) ^ 2 := by
        calc |((n : ℝ) + 1) ^ 1 - ((n : ℝ) + 1) ^ 2|
            ≤ |((n : ℝ) + 1) ^ 1| + |((n : ℝ) + 1) ^ 2| := abs_sub _ _
          _ = ((n : ℝ) + 1) ^ 1 + ((n : ℝ) + 1) ^ 2 := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h2 : |Real.sin (((n : ℝ) + 1) * Real.pi * (1 / 4))| ≤ 1 := Real.abs_sin_le_one _
      calc |((n : ℝ) + 1) ^ 1 - ((n : ℝ) + 1) ^ 2| * |bentonCoeff ν (n + 1)| *
            |Real.sin (((n : ℝ) + 1) * Real.pi * (1 / 4))|
          ≤ (((n : ℝ) + 1) ^ 1 + ((n : ℝ) + 1) ^ 2) * |bentonCoeff ν (n + 1)| * 1 := by
            gcongr
        _ = ((n : ℝ) + 1) ^ 1 * |bentonCoeff ν (n + 1)| +
              ((n : ℝ) + 1) ^ 2 * |bentonCoeff ν (n + 1)| := by ring
    have h := tendsto_bentonSinSeries_div_exp_four hc_sum (by simp [c]) hν
    have hs : ∀ {t : ℝ}, 0 ≤ t →
        (∑' n : ℕ, c n * Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t)) =
          bentonSinSeries 1 ν (1 / 4) t - bentonSinSeries 2 ν (1 / 4) t := fun {t} ht ↦ by
      rw [bentonSinSeries_apply, bentonSinSeries_apply,
        ← (summable_bentonSinTerm 1 hν.le ht (1 / 4)).tsum_sub
          (summable_bentonSinTerm 2 hν.le ht (1 / 4))]
      refine tsum_congr fun n ↦ ?_
      dsimp only [c]; rw [bentonSinTerm_apply, bentonSinTerm_apply, pow_one]; ring
    have hc1 : c 1 = -2 * bentonCoeff ν 2 := by
      dsimp only [c]
      rw [show (((1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    rw [hc1] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hs ht]
  have ha0_pos : 0 < bentonCoeff ν 0 := by
    rw [bentonCoeff_apply, pow_zero, one_mul, Nat.cast_zero]
    exact Real.besselI_zero_left_pos _
  have ha1_neg : bentonCoeff ν 1 < 0 := by
    rw [bentonCoeff_apply, pow_one, Nat.cast_one]
    have hb := Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) hκ
    linarith
  have ha2_pos : 0 < bentonCoeff ν 2 := by
    rw [bentonCoeff_apply, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, Nat.cast_ofNat]
    exact Real.besselI_pos (by norm_num : (-1 : ℝ) < 2) hκ
  have hres_lim : Tendsto (fun t ↦ viscousBurgersResidual ν (bentonPrintedSol ν) (1 / 4) t /
      (q t) ^ 5) atTop
      (𝓝 ((4 * Real.pi ^ 2 * ν * (bentonCoeff ν 1 * Real.cos (Real.pi / 4)) * bentonCoeff ν 0 -
        (4 * Real.pi * ν * (bentonCoeff ν 1 * Real.sin (Real.pi / 4))) * (-2 * Real.pi * 0)) *
        (4 * Real.pi * ν * (-2 * bentonCoeff ν 2)) / (bentonCoeff ν 0) ^ 3)) := by
    have hf1 : Tendsto (fun t ↦
        ((4 * Real.pi ^ 2 * ν * (bentonCosSeries 2 ν (1 / 4) t / q t)) *
          bentonPrintedDenom ν (1 / 4) t -
          (4 * Real.pi * ν * (bentonSinSeries 1 ν (1 / 4) t / q t)) *
          (-2 * Real.pi * bentonSinSeries 2 ν (1 / 4) t)) *
          (4 * Real.pi * ν * ((bentonSinSeries 1 ν (1 / 4) t -
            bentonSinSeries 2 ν (1 / 4) t) / (q t) ^ 4)) /
          (bentonPrintedDenom ν (1 / 4) t) ^ 3) atTop
        (𝓝 ((4 * Real.pi ^ 2 * ν * (bentonCoeff ν 1 * Real.cos (Real.pi / 4)) * bentonCoeff ν 0 -
          (4 * Real.pi * ν * (bentonCoeff ν 1 * Real.sin (Real.pi / 4))) * (-2 * Real.pi * 0)) *
          (4 * Real.pi * ν * (-2 * bentonCoeff ν 2)) / (bentonCoeff ν 0) ^ 3)) :=
      (((((tendsto_const_nhds.mul hcos2_lim).mul hD_lim).sub
        ((tendsto_const_nhds.mul hsin1_lim).mul (tendsto_const_nhds.mul hsin2_lim))).mul
        (tendsto_const_nhds.mul hdiff_lim)).div (hD_lim.pow 3) (pow_ne_zero 3 ha0_pos.ne'))
    refine hf1.congr' ?_
    filter_upwards [hres_eq] with t ht
    rw [ht]
    have hq0 : q t ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hq0]; ring
  have hL_pos : 0 < (4 * Real.pi ^ 2 * ν * (bentonCoeff ν 1 * Real.cos (Real.pi / 4)) *
      bentonCoeff ν 0 - (4 * Real.pi * ν * (bentonCoeff ν 1 * Real.sin (Real.pi / 4))) *
        (-2 * Real.pi * 0)) *
      (4 * Real.pi * ν * (-2 * bentonCoeff ν 2)) / (bentonCoeff ν 0) ^ 3 := by
    have hcos4 : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have h1 : 4 * Real.pi ^ 2 * ν * (bentonCoeff ν 1 * Real.cos (Real.pi / 4)) *
        bentonCoeff ν 0 < 0 := by
      have hp1 : 0 < 4 * Real.pi ^ 2 * ν * bentonCoeff ν 0 :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hν) ha0_pos
      have hn1 : bentonCoeff ν 1 * Real.cos (Real.pi / 4) < 0 :=
        mul_neg_of_neg_of_pos ha1_neg hcos4
      nlinarith [mul_neg_of_pos_of_neg hp1 hn1]
    have h2 : 4 * Real.pi * ν * (-2 * bentonCoeff ν 2) < 0 := by
      have hp2 : 0 < 4 * Real.pi * ν := mul_pos (mul_pos (by norm_num) Real.pi_pos) hν
      have hn2 : -2 * bentonCoeff ν 2 < 0 := by linarith
      exact mul_neg_of_pos_of_neg hp2 hn2
    have hnum : 0 < (4 * Real.pi ^ 2 * ν * (bentonCoeff ν 1 * Real.cos (Real.pi / 4)) *
        bentonCoeff ν 0 - (4 * Real.pi * ν * (bentonCoeff ν 1 * Real.sin (Real.pi / 4))) *
          (-2 * Real.pi * 0)) *
        (4 * Real.pi * ν * (-2 * bentonCoeff ν 2)) := by
      rw [mul_zero, mul_zero, sub_zero]
      exact mul_pos_of_neg_of_neg h1 h2
    exact div_pos hnum (pow_pos ha0_pos 3)
  obtain ⟨t, ht_gt, ht_pos⟩ := ((hres_lim.eventually (Ioi_mem_nhds hL_pos)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hres_ne : viscousBurgersResidual ν (bentonPrintedSol ν) (1 / 4) t ≠ 0 := by
    intro hz
    have h0 : viscousBurgersResidual ν (bentonPrintedSol ν) (1 / 4) t / (q t) ^ 5 = 0 := by
      rw [hz, zero_div]
    have hpos : (0 : ℝ) < 0 := h0 ▸ ht_gt
    exact lt_irrefl 0 hpos
  intro hcls
  exact hres_ne (hcls.2 (1 / 4) (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1) t ht_pos).2.2.2

/-- For every $\nu > 0$, `bentonPrintedSol ν` fails the classical viscous Burgers PDE on
Test Case 7's full computational interval $(-1, 1) \times (0, \infty)$. -/
theorem not_isClassicalViscousBurgersOn_bentonPrintedSol_symmetric {ν : ℝ} (hν : 0 < ν) :
    ¬ IsClassicalViscousBurgersOn ν (bentonPrintedSol ν) (Ioo (-1) 1) (Ioi 0) :=
  fun h ↦ not_isClassicalViscousBurgersOn_bentonPrintedSol hν
    (h.mono (Ioo_subset_Ioo_left (by norm_num)) Subset.rfl)

/-- For every $\nu > 0$, `bentonPrintedSol ν` fails `IsDirichletViscousBurgersOn` on
$[0, 1] \times (0, \infty)$. -/
theorem not_isDirichletViscousBurgersOn_bentonPrintedSol {ν : ℝ} (hν : 0 < ν) :
    ¬ IsDirichletViscousBurgersOn ν (bentonPrintedSol ν) (Ioi 0) :=
  fun h ↦ not_isClassicalViscousBurgersOn_bentonPrintedSol hν h.1

end Papers.arxiv_2409_20101
