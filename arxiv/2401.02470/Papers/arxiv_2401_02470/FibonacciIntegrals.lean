module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2401_02470.LogIntegral

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fibonacci–Lucas Logarithmic Integrals and Concluding Odd-Harmonic Series

Formalizes Sections 6 and 7 of Adegoke, Frontczak, and Goy (*Combinatorial sums, series and
integrals involving odd harmonic numbers*, `arXiv:2401.02470v1`) under standard Lean axioms:
* `Theorem 26` (`Section 6`) and its `n = 0` specializations (`L884–885`), with a disproof at
  `m = 1` of the printed negative sign at `L889` and proof of the repaired positive identity;
* `Section 7`: reformulated Chen generating series (`HasSum`, endpoint `Tendsto`), `(1 - x^2)^n`
  substitution, all four trigonometric series (endpoint `Tendsto` and interior `HasSum`), and all
  four concluding numerical odd-harmonic series (`L923–926`).

## Source correspondence & errata

* Section 6 (`L862–890`): `Theorem 26` (`L865–880`) and special cases (`L882–890`).
  **Erratum (`L889`)**: prints $-\frac{m\pi}{\sqrt{5} F_{2m}} \ln\alpha$; the true value is
  $+\frac{m\pi}{\sqrt{5} F_{2m}} \ln\alpha$ for all $m \ge 1$.
* Section 7 (`L893–927`): general series (`L904`, `L908`), trigonometric versions (`L912–919`),
  and numerical evaluations (`L923–926`).
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology goldenRatio

/-! ### Private Integrability and Algebraic Helpers for Section 6 -/

private lemma integrableOn_log_div_sq_add_sq_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioi 0) := by
  have hcont : Continuous fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (n + 1) :=
    (continuous_const.add (continuous_pow 2)).pow (n + 1)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1))
      (volume.restrict (Ioi 0)) := (Real.measurable_log.div hcont.measurable).aestronglyMeasurable
  have hIoc : IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioc 0 1) := by
    have hlog_ioc : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).1
    refine (Integrable.const_mul hlog_ioc.norm (1 / a ^ (2 * (n + 1)))).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    have hden_pos : 0 ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hden_pos, Real.norm_eq_abs,
      div_eq_mul_inv, mul_comm, one_div]
    gcongr; rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg x]) _
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioi 1) := by
    have hr : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-3 / 2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    refine hr.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hx.le) (by positivity))]
    have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_self (Real.rpow_nonneg hx0.le (1 / 2 : ℝ))
      rw [Real.log_rpow hx0] at h1; linarith
    have hden : x ^ 2 ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := calc
      x ^ 2 = (x ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (x ^ 2) ^ (n + 1) := pow_le_pow_right₀ (by nlinarith) (by omega)
      _ ≤ (a ^ 2 + x ^ 2) ^ (n + 1) :=
          pow_le_pow_left₀ (sq_nonneg x) (by linarith [sq_nonneg a]) _
    calc Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)
        ≤ (2 * x ^ (1 / 2 : ℝ)) / x ^ 2 :=
          div_le_div₀ (by positivity) hlog_le (by positivity) hden
      _ = 2 * x ^ (-3 / 2 : ℝ) := by
          rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) by norm_cast, div_eq_mul_inv,
            ← Real.rpow_neg hx0.le, mul_assoc, ← Real.rpow_add hx0]; ring_nf
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hIoc.union hIoi

private lemma goldenRatio_inv_pow_two_mul_eq (k : ℕ) : (φ⁻¹) ^ (2 * k) = ψ ^ (2 * k) := by
  rw [Real.inv_goldenRatio, neg_pow, Even.neg_one_pow ⟨k, by omega⟩, one_mul]

private lemma pow_two_mul_sq_eq (a : ℝ) (m k : ℕ) :
    (a ^ (2 * (m * k))) ^ 2 = ((a ^ (2 * m)) ^ 2) ^ k := by
  rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring

private lemma coe_lucas_four_mul (k : ℕ) :
    (Int.lucas (4 * (k : ℤ)) : ℝ) = (φ ^ (2 * k)) ^ 2 + (φ⁻¹ ^ (2 * k)) ^ 2 := by
  rw [show 4 * (k : ℤ) = ((4 * k : ℕ) : ℤ) by push_cast; ring, coe_lucas_eq, zpow_natCast,
    zpow_natCast, show 4 * k = 2 * (2 * k) by omega, ← goldenRatio_inv_pow_two_mul_eq (2 * k),
    show φ ^ (2 * (2 * k)) = (φ ^ (2 * k)) ^ 2 by rw [mul_comm, pow_mul],
    show φ⁻¹ ^ (2 * (2 * k)) = (φ⁻¹ ^ (2 * k)) ^ 2 by rw [mul_comm, pow_mul]]

private lemma coe_fib_four_mul (k : ℕ) :
    (Int.fib (4 * (k : ℤ)) : ℝ) = ((φ ^ (2 * k)) ^ 2 - (φ⁻¹ ^ (2 * k)) ^ 2) / √5 := by
  rw [show 4 * (k : ℤ) = ((4 * k : ℕ) : ℤ) by push_cast; ring, Real.coe_intFib_eq, zpow_natCast,
    zpow_natCast, show 4 * k = 2 * (2 * k) by omega, ← goldenRatio_inv_pow_two_mul_eq (2 * k),
    show φ ^ (2 * (2 * k)) = (φ ^ (2 * k)) ^ 2 by rw [mul_comm, pow_mul],
    show φ⁻¹ ^ (2 * (2 * k)) = (φ⁻¹ ^ (2 * k)) ^ 2 by rw [mul_comm, pow_mul]]

private lemma quartic_lucas_factor (m : ℕ) (x : ℝ) :
    x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1 =
      (x ^ 2 + (φ ^ (2 * m)) ^ 2) * (x ^ 2 + (φ⁻¹ ^ (2 * m)) ^ 2) := by
  have hprod : (φ ^ (2 * m)) ^ 2 * (φ⁻¹ ^ (2 * m)) ^ 2 = 1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow, one_pow]
  rw [show (Int.lucas (4 * m) : ℝ) = (Int.lucas (4 * (m : ℤ)) : ℝ) by rfl, coe_lucas_four_mul]
  linear_combination -hprod

private lemma sum_choose_lucas_eq (m n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
        (Int.lucas (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j) =
      (x ^ 2 + (φ ^ (2 * m)) ^ 2) ^ (n + 1) + (x ^ 2 + (φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1) := by
  have h1 :
      ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
          (Int.lucas (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j) =
        ∑ j ∈ range (n + 2),
          ((x ^ 2) ^ j * ((φ ^ (2 * m)) ^ 2) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) +
            (x ^ 2) ^ j * ((φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1 - j) * ((n + 1).choose j : ℝ)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hidx : 4 * (m : ℤ) * ((n : ℤ) + 1 - (j : ℤ)) = 4 * ((m * (n + 1 - j) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
    rw [show (Int.lucas (4 * (m : ℤ) * ((n : ℤ) + 1 - (j : ℤ))) : ℝ) =
        ((φ ^ (2 * m)) ^ 2) ^ (n + 1 - j) + ((φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1 - j) by
      rw [hidx, coe_lucas_four_mul, pow_two_mul_sq_eq, pow_two_mul_sq_eq],
      show x ^ (2 * j) = (x ^ 2) ^ j by rw [pow_mul]]
    ring
  rw [h1, sum_add_distrib, ← add_pow (x ^ 2) ((φ ^ (2 * m)) ^ 2) (n + 1),
    ← add_pow (x ^ 2) ((φ⁻¹ ^ (2 * m)) ^ 2) (n + 1)]

private lemma sum_choose_fib_eq (m n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
        (Int.fib (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j) =
      ((x ^ 2 + (φ ^ (2 * m)) ^ 2) ^ (n + 1) - (x ^ 2 + (φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1)) / √5 := by
  have h1 :
      ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
          (Int.fib (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j) =
        (∑ j ∈ range (n + 2),
            (x ^ 2) ^ j * ((φ ^ (2 * m)) ^ 2) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) -
          ∑ j ∈ range (n + 2),
            (x ^ 2) ^ j * ((φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1 - j) * ((n + 1).choose j : ℝ)) / √5 := by
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    have hidx : 4 * (m : ℤ) * ((n : ℤ) + 1 - (j : ℤ)) = 4 * ((m * (n + 1 - j) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
    rw [show (Int.fib (4 * (m : ℤ) * ((n : ℤ) + 1 - (j : ℤ))) : ℝ) =
        (((φ ^ (2 * m)) ^ 2) ^ (n + 1 - j) - ((φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1 - j)) / √5 by
      rw [hidx, coe_fib_four_mul, pow_two_mul_sq_eq, pow_two_mul_sq_eq],
      show x ^ (2 * j) = (x ^ 2) ^ j by rw [pow_mul]]
    ring
  rw [h1, ← add_pow (x ^ 2) ((φ ^ (2 * m)) ^ 2) (n + 1),
    ← add_pow (x ^ 2) ((φ⁻¹ ^ (2 * m)) ^ 2) (n + 1)]

private lemma integral_log_div_goldenRatio_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.log x / ((φ ^ (2 * m)) ^ 2 + x ^ 2) ^ (n + 1) =
      π * (Nat.centralBinom n : ℝ) * (2 * (m : ℝ) * Real.log φ - Harmonic.oddHarmonic n 1) *
        ψ ^ (2 * m * (2 * n + 1)) / 2 ^ (2 * n + 1) := by
  have ha1 : 1 < φ ^ (2 * m) := one_lt_pow₀ Real.one_lt_goldenRatio (by omega)
  have h := integral_log_div_sq_add_sq_pow (zero_lt_one.trans ha1) n
  have hinv : (φ ^ (2 * m * (2 * n + 1)))⁻¹ = ψ ^ (2 * m * (2 * n + 1)) := by
    rw [← inv_pow, show 2 * m * (2 * n + 1) = 2 * (m * (2 * n + 1)) by ring,
      goldenRatio_inv_pow_two_mul_eq]
  have hphi : φ ^ (2 * m * (2 * n + 1)) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have h2pow : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
  rw [h, Real.log_pow, mul_pow, ← pow_mul]
  push_cast; field_simp [hphi, h2pow]; rw [← hinv]; field_simp [hphi]

private lemma integral_log_div_goldenRatio_inv_pow (m n : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.log x / ((φ⁻¹ ^ (2 * m)) ^ 2 + x ^ 2) ^ (n + 1) =
      π * (Nat.centralBinom n : ℝ) * (-(2 * (m : ℝ) * Real.log φ) - Harmonic.oddHarmonic n 1) *
        φ ^ (2 * m * (2 * n + 1)) / 2 ^ (2 * n + 1) := by
  have h := integral_log_div_sq_add_sq_pow (pow_pos (inv_pos.mpr Real.goldenRatio_pos) (2 * m)) n
  have hlog : Real.log (φ⁻¹ ^ (2 * m)) = -(2 * (m : ℝ) * Real.log φ) := by
    rw [inv_pow, Real.log_inv, Real.log_pow]; push_cast; ring
  have hden : (2 * φ⁻¹ ^ (2 * m)) ^ (2 * n + 1) =
      2 ^ (2 * n + 1) * (φ ^ (2 * m * (2 * n + 1)))⁻¹ := by rw [mul_pow, ← pow_mul, inv_pow]
  have hphi : φ ^ (2 * m * (2 * n + 1)) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have h2pow : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
  rw [h, hlog, hden]; field_simp [hphi, h2pow]

/-! ### Section 6: Theorem 26 and Special Cases -/

/-- **Theorem 26** (`Section 6`, Lucas case): for all integers $m \ge 1$ and $n \ge 0$,
$\int_0^\infty \frac{\sum_{j=0}^{n+1} \binom{n+1}{j} L_{4m(n+1-j)} x^{2j}}
{(x^4 + L_{4m} x^2 + 1)^{n+1}} \ln x\,dx =
-\binom{2n}{n} \frac{\pi}{2^{2n+1}} \left(2m \sqrt{5} F_{2m(2n+1)} \ln\varphi +
O_n L_{2m(2n+1)}\right)$. -/
theorem integral_sum_choose_mul_lucas_mul_log_div_pow (m n : ℕ) (hm : 1 ≤ m) :
    ∫ x in Ioi (0 : ℝ),
        (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
          (Int.lucas (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j)) /
          (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) ^ (n + 1) * Real.log x =
      -(Nat.centralBinom n : ℝ) * π / 2 ^ (2 * n + 1) *
        (2 * (m : ℝ) * √5 * (Int.fib (2 * m * (2 * n + 1)) : ℝ) * Real.log Real.goldenRatio +
          Harmonic.oddHarmonic n 1 * (Int.lucas (2 * m * (2 * n + 1)) : ℝ)) := by
  have ha₁ : 0 < φ ^ (2 * m) := pow_pos Real.goldenRatio_pos _
  have ha₂ : 0 < φ⁻¹ ^ (2 * m) := pow_pos (inv_pos.mpr Real.goldenRatio_pos) _
  have hsplit_fn :
      (fun x : ℝ ↦ (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
          (Int.lucas (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j)) /
          (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) ^ (n + 1) * Real.log x) =
        fun x : ℝ ↦ Real.log x / ((φ⁻¹ ^ (2 * m)) ^ 2 + x ^ 2) ^ (n + 1) +
          Real.log x / ((φ ^ (2 * m)) ^ 2 + x ^ 2) ^ (n + 1) := by
    ext x
    rw [sum_choose_lucas_eq, quartic_lucas_factor, mul_pow,
      add_comm ((φ⁻¹ ^ (2 * m)) ^ 2) (x ^ 2), add_comm ((φ ^ (2 * m)) ^ 2) (x ^ 2)]
    have hd1 : (x ^ 2 + (φ ^ (2 * m)) ^ 2) ^ (n + 1) ≠ 0 := by positivity
    have hd2 : (x ^ 2 + (φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1) ≠ 0 := by positivity
    field_simp [hd1, hd2]
  rw [hsplit_fn, integral_add (integrableOn_log_div_sq_add_sq_pow ha₂ n)
      (integrableOn_log_div_sq_add_sq_pow ha₁ n),
    integral_log_div_goldenRatio_inv_pow, integral_log_div_goldenRatio_pow hm]
  have hidx : 2 * (m : ℤ) * (2 * (n : ℤ) + 1) = ((2 * m * (2 * n + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hidx, Real.coe_intFib_eq, coe_lucas_eq, zpow_natCast, zpow_natCast]
  field_simp [show (2 : ℝ) ^ (2 * n + 1) ≠ 0 by positivity, show √5 ≠ 0 by positivity]; ring

/-- **Theorem 26** (`Section 6`, Fibonacci case): for all integers $m \ge 1$ and $n \ge 0$,
$\int_0^\infty \frac{\sum_{j=0}^{n+1} \binom{n+1}{j} F_{4m(n+1-j)} x^{2j}}
{(x^4 + L_{4m} x^2 + 1)^{n+1}} \ln x\,dx =
-\binom{2n}{n} \frac{\pi}{2^{2n+1}} \left(\frac{2m}{\sqrt{5}} L_{2m(2n+1)} \ln\varphi +
O_n F_{2m(2n+1)}\right)$. -/
theorem integral_sum_choose_mul_fib_mul_log_div_pow (m n : ℕ) (hm : 1 ≤ m) :
    ∫ x in Ioi (0 : ℝ),
        (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
          (Int.fib (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j)) /
          (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) ^ (n + 1) * Real.log x =
      -(Nat.centralBinom n : ℝ) * π / 2 ^ (2 * n + 1) *
        (2 * (m : ℝ) / √5 * (Int.lucas (2 * m * (2 * n + 1)) : ℝ) * Real.log Real.goldenRatio +
          Harmonic.oddHarmonic n 1 * (Int.fib (2 * m * (2 * n + 1)) : ℝ)) := by
  have ha₁ : 0 < φ ^ (2 * m) := pow_pos Real.goldenRatio_pos _
  have ha₂ : 0 < φ⁻¹ ^ (2 * m) := pow_pos (inv_pos.mpr Real.goldenRatio_pos) _
  have hsplit_fn :
      (fun x : ℝ ↦ (∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) *
          (Int.fib (4 * m * (n + 1 - j)) : ℝ) * x ^ (2 * j)) /
          (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) ^ (n + 1) * Real.log x) =
        fun x : ℝ ↦ (1 / √5) * (Real.log x / ((φ⁻¹ ^ (2 * m)) ^ 2 + x ^ 2) ^ (n + 1) -
          Real.log x / ((φ ^ (2 * m)) ^ 2 + x ^ 2) ^ (n + 1)) := by
    ext x
    rw [sum_choose_fib_eq, quartic_lucas_factor, mul_pow,
      add_comm ((φ⁻¹ ^ (2 * m)) ^ 2) (x ^ 2), add_comm ((φ ^ (2 * m)) ^ 2) (x ^ 2)]
    have hd1 : (x ^ 2 + (φ ^ (2 * m)) ^ 2) ^ (n + 1) ≠ 0 := by positivity
    have hd2 : (x ^ 2 + (φ⁻¹ ^ (2 * m)) ^ 2) ^ (n + 1) ≠ 0 := by positivity
    have hrt5 : √5 ≠ 0 := by positivity
    field_simp [hd1, hd2, hrt5]
  rw [hsplit_fn, integral_const_mul, integral_sub (integrableOn_log_div_sq_add_sq_pow ha₂ n)
      (integrableOn_log_div_sq_add_sq_pow ha₁ n),
    integral_log_div_goldenRatio_inv_pow, integral_log_div_goldenRatio_pow hm]
  have hidx : 2 * (m : ℤ) * (2 * (n : ℤ) + 1) = ((2 * m * (2 * n + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hidx, Real.coe_intFib_eq, coe_lucas_eq, zpow_natCast, zpow_natCast]
  field_simp [show (2 : ℝ) ^ (2 * n + 1) ≠ 0 by positivity, show √5 ≠ 0 by positivity]; ring

/-- Special case (`Section 6`): for all $m \ge 1$,
$\int_0^\infty \frac{2x^2 + L_{4m}}{x^4 + L_{4m} x^2 + 1} \ln x\,dx =
-m \sqrt{5} \pi F_{2m} \ln\varphi$. -/
theorem integral_two_mul_sq_add_lucas_mul_log_div (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in Ioi (0 : ℝ), (2 * x ^ 2 + (Int.lucas (4 * m) : ℝ)) /
        (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) * Real.log x =
      -(m : ℝ) * √5 * π * (Int.fib (2 * m) : ℝ) * Real.log Real.goldenRatio := by
  have h := integral_sum_choose_mul_lucas_mul_log_div_pow m 0 hm
  have hfn :
      (fun x : ℝ ↦ (∑ j ∈ range 2, ((1 : ℕ).choose j : ℝ) *
          (Int.lucas (4 * (m : ℤ) * ((0 : ℕ) + 1 - j)) : ℝ) * x ^ (2 * j)) /
          (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) ^ 1 * Real.log x) =
        fun x : ℝ ↦ (2 * x ^ 2 + (Int.lucas (4 * m) : ℝ)) /
          (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) * Real.log x := by
    ext x; rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_one_right,
      zero_add, sub_zero, sub_self, mul_one, mul_zero, pow_zero, pow_one, Int.lucas_zero,
      Int.cast_ofNat]; ring
  rw [show 0 + 2 = 2 by rfl, show 0 + 1 = 1 by rfl, hfn] at h
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, pow_one, Nat.centralBinom_zero,
    Nat.cast_one, Harmonic.oddHarmonic_zero_left] at h
  linarith

/-- Special case (`Section 6`): for all $m \ge 1$,
$\int_0^\infty \frac{\ln x}{x^4 + L_{4m} x^2 + 1}\,dx =
-\frac{m\pi}{\sqrt{5}\,F_{2m}} \ln\varphi$. -/
theorem integral_log_div_quartic_lucas (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in Ioi (0 : ℝ), Real.log x / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) =
      -(m : ℝ) * π / (√5 * (Int.fib (2 * m) : ℝ)) * Real.log Real.goldenRatio := by
  have h := integral_sum_choose_mul_fib_mul_log_div_pow m 0 hm
  have hfn :
      (fun x : ℝ ↦ (∑ j ∈ range 2, ((1 : ℕ).choose j : ℝ) *
          (Int.fib (4 * (m : ℤ) * ((0 : ℕ) + 1 - j)) : ℝ) * x ^ (2 * j)) /
          (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) ^ 1 * Real.log x) =
        fun x : ℝ ↦ (Int.fib (4 * m) : ℝ) *
          (Real.log x / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1)) := by
    ext x; rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_one_right,
      zero_add, sub_zero, sub_self, mul_one, mul_zero, pow_zero, pow_one, Int.fib_zero,
      Int.cast_zero]; ring
  rw [show 0 + 2 = 2 by rfl, show 0 + 1 = 1 by rfl, hfn, integral_const_mul] at h
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, pow_one, Nat.centralBinom_zero,
    Nat.cast_one, Harmonic.oddHarmonic_zero_left, zero_mul, add_zero] at h
  have hF4m : (Int.fib (4 * m) : ℝ) = (Int.fib (2 * m) : ℝ) * (Int.lucas (2 * m) : ℝ) := by
    have hz := Int.two_mul_fib_add (2 * m) (2 * m)
    rw [show (2 * m : ℤ) + (2 * m : ℤ) = 4 * (m : ℤ) by ring] at hz
    have hZ : Int.fib (4 * m) = Int.fib (2 * m) * Int.lucas (2 * m) := by linarith
    exact_mod_cast hZ
  have hF2m_ne : (Int.fib (2 * m) : ℝ) ≠ 0 :=
    mod_cast mt Int.fib_eq_zero.mp (by omega : ((2 * m : ℕ) : ℤ) ≠ 0)
  have hL2m_ne : (Int.lucas (2 * m) : ℝ) ≠ 0 :=
    mod_cast (lucas_even_pos ⟨m, by push_cast; ring⟩).ne'
  have hrt5 : √5 ≠ 0 := by positivity
  rw [hF4m] at h
  apply mul_left_cancel₀ hL2m_ne
  have hmul : (Int.lucas (2 * m) : ℝ) * ((Int.fib (2 * m) : ℝ) *
      ∫ x in Ioi (0 : ℝ), Real.log x / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1)) =
      (Int.lucas (2 * m) : ℝ) * (-(m : ℝ) * π / √5 * Real.log φ) := by
    rw [show (Int.lucas (2 * m) : ℝ) * ((Int.fib (2 * m) : ℝ) *
        ∫ x in Ioi (0 : ℝ), Real.log x / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1)) =
      (Int.fib (2 * m) : ℝ) * (Int.lucas (2 * m) : ℝ) *
        ∫ x in Ioi (0 : ℝ), Real.log x / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) by ring, h]
    field_simp [hrt5]
  field_simp [hF2m_ne, hrt5] at hmul ⊢
  exact hmul

/-- Repaired special case (`Section 6`): for all $m \ge 1$,
$\int_0^\infty \frac{x^2}{x^4 + L_{4m} x^2 + 1} \ln x\,dx =
\frac{m\pi}{\sqrt{5}\,F_{2m}} \ln\varphi$. -/
theorem integral_sq_div_quartic_lucas_mul_log (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) * Real.log x =
      (m : ℝ) * π / (√5 * (Int.fib (2 * m) : ℝ)) * Real.log Real.goldenRatio := by
  have ha₁ : 0 < φ ^ (2 * m) := pow_pos Real.goldenRatio_pos _
  have ha₂ : 0 < φ⁻¹ ^ (2 * m) := pow_pos (inv_pos.mpr Real.goldenRatio_pos) _
  have hi_sum : IntegrableOn (fun x : ℝ ↦ (2 * x ^ 2 + (Int.lucas (4 * m) : ℝ)) /
      (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) * Real.log x) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_log_div_sq_add_sq_pow ha₂ 0).add
      (integrableOn_log_div_sq_add_sq_pow ha₁ 0)) (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [zero_add, pow_one, Pi.add_apply]
    rw [quartic_lucas_factor, show (Int.lucas (4 * m) : ℝ) = (Int.lucas (4 * (m : ℤ)) : ℝ) by rfl,
      coe_lucas_four_mul, add_comm ((φ⁻¹ ^ (2 * m)) ^ 2) (x ^ 2),
      add_comm ((φ ^ (2 * m)) ^ 2) (x ^ 2)]
    have hd1 : x ^ 2 + (φ ^ (2 * m)) ^ 2 ≠ 0 := by positivity
    have hd2 : x ^ 2 + (φ⁻¹ ^ (2 * m)) ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]; ring
  have hi_log : IntegrableOn (fun x : ℝ ↦
      Real.log x / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1)) (Ioi 0) := by
    have hF4m_ne : (Int.fib (4 * m) : ℝ) ≠ 0 :=
      mod_cast mt Int.fib_eq_zero.mp (by omega : ((4 * m : ℕ) : ℤ) ≠ 0)
    refine IntegrableOn.congr_fun (((integrableOn_log_div_sq_add_sq_pow ha₂ 0).sub
      (integrableOn_log_div_sq_add_sq_pow ha₁ 0)).const_mul
        (1 / (√5 * (Int.fib (4 * m) : ℝ)))) (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [zero_add, pow_one, Pi.sub_apply]
    have hF : (Int.fib (4 * m) : ℝ) = ((φ ^ (2 * m)) ^ 2 - (φ⁻¹ ^ (2 * m)) ^ 2) / √5 := by
      simpa using coe_fib_four_mul m
    rw [quartic_lucas_factor, add_comm ((φ⁻¹ ^ (2 * m)) ^ 2) (x ^ 2),
      add_comm ((φ ^ (2 * m)) ^ 2) (x ^ 2)]
    have hd1 : x ^ 2 + (φ ^ (2 * m)) ^ 2 ≠ 0 := by positivity
    have hd2 : x ^ 2 + (φ⁻¹ ^ (2 * m)) ^ 2 ≠ 0 := by positivity
    have hrt5 : √5 ≠ 0 := by positivity
    field_simp [hd1, hd2, hrt5, hF4m_ne]; rw [hF]; field_simp [hrt5]; ring
  have hsplit :
      (fun x : ℝ ↦ x ^ 2 / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) * Real.log x) =
        fun x : ℝ ↦ (1 / 2) * ((2 * x ^ 2 + (Int.lucas (4 * m) : ℝ)) /
            (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1) * Real.log x -
          (Int.lucas (4 * m) : ℝ) *
            (Real.log x / (x ^ 4 + (Int.lucas (4 * m) : ℝ) * x ^ 2 + 1))) := by
    ext x; ring
  rw [hsplit, integral_const_mul, integral_sub hi_sum (hi_log.const_mul _), integral_const_mul,
    integral_two_mul_sq_add_lucas_mul_log_div m hm, integral_log_div_quartic_lucas m hm]
  have hnorm : (Int.lucas (4 * m) : ℝ) - 5 * (Int.fib (2 * m) : ℝ) ^ 2 = 2 := by
    exact_mod_cast lucas_four_mul_sub_five_mul_fib_two_mul_sq (m : ℤ)
  have hF2m_ne : (Int.fib (2 * m) : ℝ) ≠ 0 :=
    mod_cast mt Int.fib_eq_zero.mp (by omega : ((2 * m : ℕ) : ℤ) ≠ 0)
  have hrt5 : √5 ≠ 0 := by positivity
  field_simp [hF2m_ne, hrt5]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  linear_combination Real.log φ * hnorm

/-- **Erratum (`Section 6`)**: the printed negative sign fails at $m = 1$, where the integral
is strictly positive while the printed right-hand side is strictly negative. -/
theorem not_integral_sq_div_quartic_lucas_mul_log_printed :
    ∫ x in Ioi (0 : ℝ), x ^ 2 / (x ^ 4 + (Int.lucas 4 : ℝ) * x ^ 2 + 1) * Real.log x ≠
      -(1 : ℝ) * π / (√5 * (Int.fib 2 : ℝ)) * Real.log Real.goldenRatio := by
  have h := integral_sq_div_quartic_lucas_mul_log 1 le_rfl
  simp only [mul_one, one_mul, Nat.cast_one, Int.fib_two, Int.cast_one] at h ⊢
  rw [h]
  have hpos : 0 < π / √5 * Real.log Real.goldenRatio := by
    have hlog := Real.log_pos Real.one_lt_goldenRatio; have hpi := Real.pi_pos; positivity
  intro heq
  rw [show (-1 : ℝ) * π / √5 * Real.log φ = -(π / √5 * Real.log φ) by ring] at heq; linarith

/-! ### Section 7: Reformulations, Trigonometric Identities, and Numerical Series -/

private lemma hasSum_shift_one {f : ℕ → ℝ} {L : ℝ} (h0 : f 0 = 0) (hf : HasSum f L) :
    HasSum (fun n : ℕ ↦ f (n + 1)) L := by
  simpa [h0] using (hasSum_nat_add_iff' 1).mpr hf

private lemma tendsto_shift_one {f : ℕ → ℝ} {L : ℝ} (h0 : f 0 = 0)
    (hf : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, f n) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, f (n + 1)) atTop (𝓝 L) := by
  refine ((tendsto_add_atTop_iff_nat 1).mpr hf).congr fun N ↦ ?_
  rw [sum_range_succ', h0, add_zero]

/-- Reformulated Chen generating function (`Section 7`):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{4^n} x^n = -\frac{\ln\sqrt{1 - x}}{\sqrt{1 - x}}$
for $|x| < 1$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 4 ^ n * x ^ n)
      (-Real.log (Real.sqrt (1 - x)) / Real.sqrt (1 - x)) := by
  have hx4 : |x / 4| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have h := hasSum_centralBinom_mul_oddHarmonic_mul_pow hx4
  have h1x : 0 < 1 - x := by linarith [abs_lt.mp hx]
  rw [show -Real.log (1 - 4 * (x / 4)) / (2 * Real.sqrt (1 - 4 * (x / 4))) =
      -Real.log (Real.sqrt (1 - x)) / Real.sqrt (1 - x) by
    rw [show 1 - 4 * (x / 4) = 1 - x by ring, Real.log_sqrt h1x.le]; ring] at h
  exact h.congr_fun fun n ↦ by rw [div_pow]; ring

/-- Endpoint-inclusive form (`Section 7`):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{4^n} x^n = -\frac{\ln\sqrt{1 - x}}{\sqrt{1 - x}}$
for all $x \in [-1, 1)$. -/
theorem tendsto_sum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow {x : ℝ}
    (hx : x ∈ Set.Ico (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 4 ^ n * x ^ n)
      atTop (𝓝 (-Real.log (Real.sqrt (1 - x)) / Real.sqrt (1 - x))) := by
  have h := tendsto_sum_centralBinom_mul_oddHarmonic_mul_pow
    (x := x / 4) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1x : 0 < 1 - x := by linarith [hx.2]
  rw [show -Real.log (1 - 4 * (x / 4)) / (2 * Real.sqrt (1 - 4 * (x / 4))) =
      -Real.log (Real.sqrt (1 - x)) / Real.sqrt (1 - x) by
    rw [show 1 - 4 * (x / 4) = 1 - x by ring, Real.log_sqrt h1x.le]; ring] at h
  exact h.congr fun N ↦ sum_congr rfl fun n _ ↦ by rw [div_pow]; ring

/-- Reciprocal substitution (`Section 7`): for $0 < x$ with $|1 - x^2| < 1$
(i.e., $0 < x < \sqrt{2}$),
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{4^n} (1 - x^2)^n = -\frac{\ln x}{x}$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_one_sub_sq {x : ℝ}
    (hx0 : 0 < x) (hx : |1 - x ^ 2| < 1) :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 4 ^ n * (1 - x ^ 2) ^ n)
      (-Real.log x / x) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow hx
  rwa [show 1 - (1 - x ^ 2) = x ^ 2 by ring, Real.sqrt_sq hx0.le] at h

/-- Endpoint-inclusive reciprocal substitution (`Section 7`): for $0 < x$ with
$1 - x^2 \in [-1, 1)$ (i.e., $0 < x \le \sqrt{2}$),
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{4^n} (1 - x^2)^n = -\frac{\ln x}{x}$. -/
theorem tendsto_sum_centralBinom_mul_oddHarmonic_div_four_pow_mul_one_sub_sq {x : ℝ}
    (hx0 : 0 < x) (hx : 1 - x ^ 2 ∈ Set.Ico (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N,
          (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 4 ^ n * (1 - x ^ 2) ^ n)
      atTop (𝓝 (-Real.log x / x)) := by
  have h := tendsto_sum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow hx
  rwa [show 1 - (1 - x ^ 2) = x ^ 2 by ring, Real.sqrt_sq hx0.le] at h

private lemma cos_eq_one_sub_two_sin_sq (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

private lemma sqrt_one_sub_cos (x : ℝ) :
    Real.sqrt (1 - Real.cos x) = √2 * |Real.sin (x / 2)| := by
  rw [show 1 - Real.cos x = (√2 * |Real.sin (x / 2)|) ^ 2 by
    rw [cos_eq_one_sub_two_sin_sq, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; ring]
  exact Real.sqrt_sq (by positivity)

private lemma sqrt_one_add_cos (x : ℝ) :
    Real.sqrt (1 + Real.cos x) = √2 * |Real.cos (x / 2)| := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [show 1 + Real.cos x = (√2 * |Real.cos (x / 2)|) ^ 2 by
    rw [h, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; ring]
  exact Real.sqrt_sq (by positivity)

/-- First trigonometric series (`Section 7`, full domain $\sin(x/2) \ne 0$):
$\sum_{n=1}^\infty \binom{2n}{n} O_n \frac{\cos^n x}{4^n} =
-\frac{\ln(\sqrt{2} |\sin(x/2)|)}{\sqrt{2} |\sin(x/2)|}$. -/
theorem tendsto_sum_centralBinom_mul_oddHarmonic_mul_cos_div_four_pow {x : ℝ}
    (hx : Real.sin (x / 2) ≠ 0) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N, (Nat.centralBinom (n + 1) : ℝ) * Harmonic.oddHarmonic (n + 1) 1 *
          (Real.cos x ^ (n + 1) / 4 ^ (n + 1)))
      atTop (𝓝 (-Real.log (√2 * |Real.sin (x / 2)|) / (√2 * |Real.sin (x / 2)|))) := by
  have hsin_pos : 0 < Real.sin (x / 2) ^ 2 := sq_pos_of_ne_zero hx
  have h0 := tendsto_sum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow
    ⟨Real.neg_one_le_cos x, by linarith [cos_eq_one_sub_two_sin_sq x]⟩
  rw [sqrt_one_sub_cos] at h0
  exact (tendsto_shift_one (by simp) h0).congr fun N ↦ sum_congr rfl fun n _ ↦ by ring

/-- First trigonometric series (`Section 7`, interior $|\cos x| < 1$):
$\sum_{n=1}^\infty \binom{2n}{n} O_n \frac{\cos^n x}{4^n} =
-\frac{\ln(\sqrt{2} |\sin(x/2)|)}{\sqrt{2} |\sin(x/2)|}$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_cos_div_four_pow {x : ℝ}
    (hx : |Real.cos x| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * Harmonic.oddHarmonic (n + 1) 1 *
        (Real.cos x ^ (n + 1) / 4 ^ (n + 1)))
      (-Real.log (√2 * |Real.sin (x / 2)|) / (√2 * |Real.sin (x / 2)|)) := by
  have h0 := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow hx
  rw [sqrt_one_sub_cos] at h0
  exact (hasSum_shift_one (by simp) h0).congr_fun fun n ↦ by ring

/-- Second trigonometric series (`Section 7`, full domain $\cos(x/2) \ne 0$):
$\sum_{n=1}^\infty (-1)^{n-1} \binom{2n}{n} O_n \frac{\cos^n x}{4^n} =
\frac{\ln(\sqrt{2} |\cos(x/2)|)}{\sqrt{2} |\cos(x/2)|}$. -/
theorem tendsto_sum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_cos_div_four_pow {x : ℝ}
    (hx : Real.cos (x / 2) ≠ 0) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N, (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
          Harmonic.oddHarmonic (n + 1) 1 * (Real.cos x ^ (n + 1) / 4 ^ (n + 1)))
      atTop (𝓝 (Real.log (√2 * |Real.cos (x / 2)|) / (√2 * |Real.cos (x / 2)|))) := by
  have hcos_pos : 0 < Real.cos (x / 2) ^ 2 := sq_pos_of_ne_zero hx
  have hneg_lt : -Real.cos x < 1 := by
    have h := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h; linarith
  have h0 := (tendsto_sum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow
    ⟨neg_le_neg (Real.cos_le_one x), hneg_lt⟩).neg
  rw [sub_neg_eq_add, sqrt_one_add_cos, neg_div, neg_neg] at h0
  refine ((tendsto_add_atTop_iff_nat 1).mpr h0).congr fun N ↦ ?_
  rw [sum_range_succ']
  simp only [Harmonic.oddHarmonic_zero_left, mul_zero, zero_div, zero_mul, add_zero]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [neg_eq_neg_one_mul (Real.cos x), mul_pow, pow_succ (-1 : ℝ) n]; ring

/-- Second trigonometric series (`Section 7`, interior $|\cos x| < 1$):
$\sum_{n=1}^\infty (-1)^{n-1} \binom{2n}{n} O_n \frac{\cos^n x}{4^n} =
\frac{\ln(\sqrt{2} |\cos(x/2)|)}{\sqrt{2} |\cos(x/2)|}$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_cos_div_four_pow {x : ℝ}
    (hx : |Real.cos x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
        Harmonic.oddHarmonic (n + 1) 1 * (Real.cos x ^ (n + 1) / 4 ^ (n + 1)))
      (Real.log (√2 * |Real.cos (x / 2)|) / (√2 * |Real.cos (x / 2)|)) := by
  have h0 := (hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow (x := -Real.cos x)
    (by rwa [abs_neg])).neg
  rw [sub_neg_eq_add, sqrt_one_add_cos, neg_div, neg_neg] at h0
  refine (hasSum_shift_one (by simp) h0).congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul (Real.cos x), mul_pow, pow_succ (-1 : ℝ) n]; ring

/-- Third trigonometric series (`Section 7`): for all $x$ with $\sin x \ne 0$,
$\sum_{n=0}^\infty \binom{2n}{n} O_n \frac{\cos^{2n} x}{4^n} =
-\frac{\ln |\sin x|}{|\sin x|}$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_cos_sq_div_four_pow {x : ℝ}
    (hx : Real.sin x ≠ 0) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Real.cos x ^ (2 * n) / 4 ^ n))
      (-Real.log |Real.sin x| / |Real.sin x|) := by
  have hsin_pos : 0 < Real.sin x ^ 2 := sq_pos_of_ne_zero hx
  have hcos_lt : |Real.cos x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; linarith [Real.sin_sq_add_cos_sq x]
  have h0 := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow hcos_lt
  rw [show 1 - Real.cos x ^ 2 = Real.sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
    Real.sqrt_sq_eq_abs] at h0
  exact h0.congr_fun fun n ↦ by rw [pow_mul]; ring

/-- Fourth trigonometric series (`Section 7`): for all $x$ with $\cos x \ne 0$,
$\sum_{n=0}^\infty \binom{2n}{n} O_n \frac{\sin^{2n} x}{4^n} =
-\frac{\ln |\cos x|}{|\cos x|}$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_sin_sq_div_four_pow {x : ℝ}
    (hx : Real.cos x ≠ 0) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Real.sin x ^ (2 * n) / 4 ^ n))
      (-Real.log |Real.cos x| / |Real.cos x|) := by
  have hcos_pos : 0 < Real.cos x ^ 2 := sq_pos_of_ne_zero hx
  have hsin_lt : |Real.sin x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; linarith [Real.sin_sq_add_cos_sq x]
  have h0 := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow hsin_lt
  rw [show 1 - Real.sin x ^ 2 = Real.cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
    Real.sqrt_sq_eq_abs] at h0
  exact h0.congr_fun fun n ↦ by rw [pow_mul]; ring

/-- First concluding numerical series (`Section 7`):
$\sum_{n=1}^\infty \binom{2n}{n} \frac{O_n}{8^n} = \frac{\sqrt{2}}{2} \ln 2$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_eight_pow :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 8 ^ (n + 1)))
      (√2 / 2 * Real.log 2) := by
  have h0 := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow (x := 1 / 2) (by norm_num)
  have hsq : (1 - 1 / 2 : ℝ) = ((√2)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq, Real.sqrt_sq (by positivity), Real.log_inv, Real.log_sqrt (by norm_num),
    show -(-(Real.log 2 / 2)) / (√2)⁻¹ = √2 / 2 * Real.log 2 by rw [div_inv_eq_mul]; ring] at h0
  refine (hasSum_shift_one (by simp) h0).congr_fun fun n ↦ ?_
  rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow, one_div, inv_pow]; ring

/-- Second concluding numerical series (`Section 7`):
$\sum_{n=1}^\infty \binom{2n}{n} \left(\frac{3}{16}\right)^n O_n = 2 \ln 2$. -/
theorem hasSum_centralBinom_mul_three_sixteenths_pow_mul_oddHarmonic :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * (3 / 16 : ℝ) ^ (n + 1) *
        Harmonic.oddHarmonic (n + 1) 1)
      (2 * Real.log 2) := by
  have h0 := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow (x := 3 / 4) (by norm_num)
  rw [show (1 - 3 / 4 : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.log_inv,
    show -(-Real.log 2) / (2 : ℝ)⁻¹ = 2 * Real.log 2 by rw [div_inv_eq_mul]; ring] at h0
  refine (hasSum_shift_one (by simp) h0).congr_fun fun n ↦ ?_
  rw [show (3 / 16 : ℝ) = (3 / 4) / 4 by norm_num, div_pow]; ring

/-- Third concluding numerical series (`Section 7`):
$\sum_{n=1}^\infty \binom{2n}{n} \left(\frac{\sqrt{5}}{16\varphi}\right)^n O_n =
-\frac{2}{\varphi} \ln\left(\frac{\varphi}{2}\right)$. -/
theorem hasSum_centralBinom_mul_sqrt_five_div_sixteen_goldenRatio_pow_mul_oddHarmonic :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (√5 / (16 * Real.goldenRatio)) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1)
      (-(2 / Real.goldenRatio) * Real.log (Real.goldenRatio / 2)) := by
  have hlt : |√5 / (4 * Real.goldenRatio)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    have hrt5 : √5 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.one_lt_goldenRatio]
  have h0 := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow hlt
  have hsub : 1 - √5 / (4 * Real.goldenRatio) = (Real.goldenRatio / 2) ^ 2 := by
    rw [show Real.goldenRatio = (1 + √5) / 2 by rfl]; field_simp; ring_nf
    rw [show √5 ^ 3 = √5 ^ 2 * √5 by ring, Real.sq_sqrt (by norm_num)]; ring
  rw [hsub, Real.sqrt_sq (by positivity), show -Real.log (φ / 2) / (φ / 2) =
      -(2 / φ) * Real.log (φ / 2) by field_simp [Real.goldenRatio_ne_zero]] at h0
  refine (hasSum_shift_one (by simp) h0).congr_fun fun n ↦ ?_
  rw [show √5 / (16 * Real.goldenRatio) = (√5 / (4 * Real.goldenRatio)) / 4 by
    field_simp [Real.goldenRatio_ne_zero]; ring, div_pow]; ring

/-- Fourth concluding numerical series (`Section 7`):
$\sum_{n=1}^\infty \binom{2n}{n} \left(\frac{\sqrt{5}\varphi}{16}\right)^n O_n =
2\varphi \ln(2\varphi)$. -/
theorem hasSum_centralBinom_mul_sqrt_five_mul_goldenRatio_div_sixteen_pow_mul_oddHarmonic :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (√5 * Real.goldenRatio / 16) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1)
      (2 * Real.goldenRatio * Real.log (2 * Real.goldenRatio)) := by
  have hlt : |√5 * Real.goldenRatio / 4| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith [goldenRatio_add_two, Real.goldenRatio_lt_two]
  have h0 := hasSum_centralBinom_mul_oddHarmonic_div_four_pow_mul_pow hlt
  have hsub : 1 - √5 * Real.goldenRatio / 4 = (1 / (2 * Real.goldenRatio)) ^ 2 := by
    rw [show Real.goldenRatio = (1 + √5) / 2 by rfl]; field_simp; ring_nf
    rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, show √5 ^ 3 = √5 ^ 2 * √5 by ring,
      Real.sq_sqrt (by norm_num)]; ring
  rw [hsub, Real.sqrt_sq (by positivity), one_div, Real.log_inv,
    show -(-Real.log (2 * φ)) / (2 * φ)⁻¹ = 2 * φ * Real.log (2 * φ) by
      field_simp [Real.goldenRatio_ne_zero]] at h0
  refine (hasSum_shift_one (by simp) h0).congr_fun fun n ↦ ?_
  rw [show √5 * Real.goldenRatio / 16 = (√5 * Real.goldenRatio / 4) / 4 by ring, div_pow]; ring

end Papers.arxiv_2401_02470
