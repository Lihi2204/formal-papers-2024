module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Lommel functions, Pad\'e
   approximants and hypergeometric functions", arXiv:2406.19359v1,
   https://arxiv.org/abs/2406.19359v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import Papers.arxiv_2406_19359.AlgebraicKernels.DifferenceEqs
public import Papers.arxiv_2406_19359.AlgebraicKernels.GammaSeries
public import Papers.arxiv_2406_19359.AlgebraicKernels.HalfIntProd
public import Papers.arxiv_2406_19359.AlgebraicKernels.HalfIntKernel
public import Papers.arxiv_2406_19359.AlgebraicKernels.TrigHelpers
public import Papers.arxiv_2406_19359.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-! # Algebraic Hypergeometric Kernels, Difference Equations, and Padé Order Estimates (Section 3)
Formalizes Section 3 (`\label{pol}`–`\label{sc1}`, Eqs. (12)–(23), (28)–(32), (34), (39)–(41),
(43)) of Federico Zullo, *Lommel functions, Padé approximants and hypergeometric functions*
(`arXiv:2406.19359v1`). -/

public section
noncomputable section
open scoped Nat Real Topology Interval
open MeasureTheory Finset Polynomial Filter Asymptotics Hypergeometric Real
namespace Papers.arxiv_2406_19359

private lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← coe_evalRingHom, map_sum]
private lemma sinIntPolyA_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) :
    sinIntPolyA (C a * P) d = C a * sinIntPolyA P d := by
  simp only [sinIntPolyA_def, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  simp only [← mul_assoc, ← C_mul]
  congr 2; ring
private lemma sinIntPolyB_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) :
    sinIntPolyB (C a * P) d = C a * sinIntPolyB P d := by
  simp only [sinIntPolyB_def, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  simp only [← mul_assoc, ← C_mul]
  congr 2; ring
private lemma sinIntPolyC_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) :
    sinIntPolyC (C a * P) d = C a * sinIntPolyC P d := by
  simp only [sinIntPolyC_def, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  simp only [← mul_assoc, ← C_mul]
  congr 2; ring
private lemma deriv_sub_X_pow (k : ℕ) : derivative ((1 - X : ℝ[X]) ^ (k + 1)) = -C ((k + 1 : ℕ) : ℝ)
    * (1 - X) ^ k := by
  rw [derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X, zero_sub];
    ring
private lemma iter_deriv_C_mul (d : ℕ) (c : ℝ) (P : ℝ[X]) : derivative^[d] (C c * P) = C c *
    derivative^[d] P := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
    derivative_C_mul]
/-! ## Section 3.4: Padé approximation order estimates (Eqs. (28)–(32), (39)–(41), (43)) -/
private lemma deg_normEven_le (n : ℕ) : (normEvenLegendre n).natDegree ≤ 2 * n := by
  rw [normEvenLegendre_def]; exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_legendre])
private lemma odd_deriv_leg_zero (n j : ℕ) : (derivative^[2 * j + 1] (legendre (2 * n))).eval 0 = 0
    := by
  have h := congr_arg (eval (0 : ℝ)) (iterate_derivative_legendre_comp_neg (2 * n) (2 * j + 1)); rw
    [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C, pow_add, pow_mul, neg_one_sq, one_pow,
    one_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at h; linarith
private lemma odd_deriv_normEven_zero (n j : ℕ) : (derivative^[2 * j + 1] (normEvenLegendre n)).eval
    0 = 0 := by
  rw [normEvenLegendre_def, iter_deriv_C_mul, eval_mul, eval_C, odd_deriv_leg_zero, mul_zero]
private lemma integral_normEven_zero {n : ℕ} (hn : 1 ≤ n) : (∫ t in (0 : ℝ)..1, (normEvenLegendre
    n).eval t) = 0 := by
  have hode : ∀ t : ℝ, ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 1) * (legendre (2 * n)).eval t =
    (derivative ((X ^ 2 - 1) * derivative (legendre (2 * n)))).eval t := fun t =>
    (by have h0 := iterate_derivative_legendre_eval_ode (2 * n) 0 t; rw [zero_add,
          Function.iterate_zero_apply, Function.iterate_one, Nat.cast_zero, sub_zero, add_zero,
          Function.iterate_succ_apply' derivative 1, Function.iterate_one] at h0; rw
          [derivative_mul, derivative_sub, derivative_X_sq, derivative_one, sub_zero]; simp only
          [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X]; linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun t : ℝ => ((X ^ 2 - 1) * derivative (legendre (2 * n))).eval t)
    (fun t _ => ((X ^ 2 - 1) * derivative (legendre (2 * n))).hasDerivAt t)
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
  have h1 : (derivative (legendre (2 * n))).eval 0 = 0 := odd_deriv_leg_zero n 0
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, one_pow, sub_self, zero_mul, h1,
    mul_zero] at hftc
  have hL : (∫ t in (0 : ℝ)..1, (legendre (2 * n)).eval t) = 0 := by
    have hmul : ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 1) *
        (∫ t in (0 : ℝ)..1, (legendre (2 * n)).eval t) = 0 := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_congr fun t _ => hode t, hftc]
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  simp only [normEvenLegendre_eval, div_eq_inv_mul, intervalIntegral.integral_const_mul, hL,
    mul_zero]
/-- **Section 3, Eq. (28)**: Integral identity for $A_{0,2n}(z), B_{0,2n}(z), C_{0,2n}(z)$. -/
theorem polyABC0Even_eq_pow_mul_integral (n : ℕ) (z : ℝ) : (polyA0Even n).eval z - (polyB0Even
    n).eval z * cos z - (polyC0Even n).eval z * sin z = z ^ (2 * n + 1) * ∫ t in (0 : ℝ)..1, sin (z
    * t) * (normEvenLegendre n).eval t := by
  rw [polyA0Even_def, polyB0Even_def, polyC0Even_def, pow_mul_integral_sin_mul_poly
    (normEvenLegendre n) (2 * n) (deg_normEven_le n) z]
private lemma isBigO_pow_int (R : ℝ[X]) (m p : ℕ) (K : ℝ → ℝ → ℝ) (hK : ∀ z : ℝ, ∀ t ∈ Set.Ioc (0 :
    ℝ) 1, ‖K z t‖ ≤ ‖z ^ p‖) : (fun z : ℝ => z ^ m * ∫ t in (0 : ℝ)..1, K z t * R.eval t) =O[𝓝 0]
    (fun z : ℝ => z ^ (m + p)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t : ℝ => R.eval t)
    R.continuous.continuousOn; refine IsBigO.of_bound |M| (Eventually.of_forall fun z => ?_); rw
    [pow_add z m p, norm_mul, norm_mul, ← mul_assoc |M|, mul_comm |M| ‖z ^ m‖, mul_assoc]; refine
    mul_le_mul_of_nonneg_left ?_ (norm_nonneg _); have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖K z t *
    R.eval t‖ ≤ |M| * ‖z ^ p‖ :=
    (by rw [Set.uIoc_of_le zero_le_one]; intro t ht; rw [norm_mul, mul_comm |M|]; exact mul_le_mul
          (hK z t ht) ((hM t ⟨ht.1.le, ht.2⟩).trans (le_abs_self M)) (norm_nonneg _) (norm_nonneg
          _)); simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
private lemma isBigO_sinInt_rem (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) : (fun z : ℝ =>
    (sinIntPolyA R d).eval z - (sinIntPolyB R d).eval z * cos z - (sinIntPolyC R d).eval z * sin z)
    =O[𝓝 0] (fun z : ℝ => z ^ (d + 2)) := by
  simp_rw [← pow_mul_integral_sin_mul_poly R d hd]; refine isBigO_pow_int R (d + 1) 1 (fun z t =>
    sin (z * t)) fun z t ht => ?_; rw [pow_one, norm_eq_abs, norm_eq_abs]; exact
    abs_sin_le_abs.trans
    (by rw [abs_mul, abs_of_pos ht.1]; exact mul_le_of_le_one_right (abs_nonneg z) ht.2)
/-- **Section 3, Eq. (29)**: Combined Padé remainder estimate for $m = 0$. -/
theorem isBigO_polyABC0Even_remainder (n : ℕ) : (fun z : ℝ => (polyA0Even n).eval z - (polyB0Even
    n).eval z * cos z - (polyC0Even n).eval z * sin z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 2)) := by
  simp only [polyA0Even_def, polyB0Even_def, polyC0Even_def]; exact isBigO_sinInt_rem
    (normEvenLegendre n) (2 * n) (deg_normEven_le n)
private lemma leg_top_deriv_ne (n : ℕ) : (derivative^[2 * n] (legendre (2 * n))).eval 0 ≠ 0 := by
  have hcoeff : (legendre (2 * n)).coeff (2 * n) = (legendre (2 * n)).leadingCoeff :=
    (by rw [← coeff_natDegree, natDegree_legendre]); rw [← coeff_zero_eq_eval_zero,
    coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, hcoeff]; exact
    mul_ne_zero (Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero) (leadingCoeff_ne_zero.mpr
    (legendre_ne_zero (2 * n)))
private lemma leg_zero_ne (n : ℕ) : (legendre (2 * n)).eval 0 ≠ 0 := by
  have hstep : ∀ k ≤ n, (derivative^[2 * k] (legendre (2 * n))).eval 0 ≠ 0 → (legendre (2 * n)).eval
    0 ≠ 0 := by
    intro k; induction k with
    | zero => intro _ h; simpa using h
    | succ k ih =>
      intro hkn hk1; apply ih (Nat.le_of_succ_le hkn); intro hk0; have hode :=
        iterate_derivative_legendre_eval_ode (2 * n) (2 * k) 0; rw [show 2 * k + 2 = 2 * (k + 1)
        by omega, hk0] at hode; apply hk1; linarith
  exact hstep n le_rfl (leg_top_deriv_ne n)
private lemma polyA0_zero_ne (n : ℕ) : (polyA0Even n).eval 0 ≠ 0 := by
  rw [polyA0Even_def, sinIntPolyA_def, eval_sum, show 2 * n / 2 + 1 = n + 1 by omega,
    sum_range_succ]; have hlow : (∑ j ∈ range n, (C ((-1 : ℝ) ^ j * (derivative^[2 * j]
    (normEvenLegendre n)).eval 0) * X ^ (2 * n - 2 * j)).eval 0) = 0 := sum_eq_zero fun j hj =>
    (by have := mem_range.mp hj; simp [zero_pow (show 2 * n - 2 * j ≠ 0 by omega)]); rw [hlow,
    zero_add, Nat.sub_self, pow_zero, mul_one, eval_C, normEvenLegendre_def, iter_deriv_C_mul,
    eval_mul, eval_C]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) (mul_ne_zero (inv_ne_zero
    (leg_zero_ne n)) (leg_top_deriv_ne n))
private lemma isBigO_div_polyA0 (n k : ℕ) (f g : ℝ → ℝ) (hf : f =O[𝓝 0] (fun z : ℝ => z ^ k)) (heq :
    ∀ z, (polyA0Even n).eval z ≠ 0 → g z = ((polyA0Even n).eval z)⁻¹ * f z) : g =O[𝓝 0] (fun z : ℝ
    => z ^ k) := by
  have hinv : (fun z : ℝ => ((polyA0Even n).eval z)⁻¹) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (((polyA0Even n).continuous.continuousAt).inv₀ (polyA0_zero_ne
    n)).norm.isBoundedUnder_le.isBigO_const one_ne_zero; have h1 : (fun z : ℝ => ((polyA0Even
    n).eval z)⁻¹ * f z) =O[𝓝 0] (fun z : ℝ => z ^ k) := (by simpa only [one_mul] using hinv.mul hf);
    exact h1.congr' (eventually_nhds_iff.mpr ⟨{z : ℝ | (polyA0Even n).eval z ≠ 0}, fun z hz => (heq
    z hz).symm, isOpen_ne_fun (polyA0Even n).continuous continuous_const, polyA0_zero_ne n⟩)
    EventuallyEq.rfl
/-- **Section 3, Eq. (30)**: Divided Padé remainder estimate. -/
theorem isBigO_polyABC0Even_div_combination (n : ℕ) : (fun z : ℝ => (polyB0Even n).eval z /
    (polyA0Even n).eval z * cos z + (polyC0Even n).eval z / (polyA0Even n).eval z * sin z - 1) =O[𝓝
    0] (fun z : ℝ => z ^ (2 * n + 2)) :=
  isBigO_div_polyA0 n (2 * n + 2) _ _ (isBigO_polyABC0Even_remainder n).neg_left fun z hz =>
    by field_simp [hz]; ring
private lemma isBigO_cos_rem (n : ℕ) : (fun z : ℝ => (polyB0Even n).eval z * sin z - (polyC0Even
    n).eval z * cos z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 1)) := by
  simp_rw [polyB0Even_def, polyC0Even_def, ← pow_mul_integral_cos_mul_even_poly (normEvenLegendre n)
    (2 * n) (deg_normEven_le n) (odd_deriv_normEven_zero n)]; exact isBigO_pow_int (normEvenLegendre
    n) (2 * n + 1) 0 (fun z t => cos (z * t)) fun z t _ =>
    by simpa [norm_eq_abs] using abs_cos_le_one (z * t)
private lemma isBigO_cont_mul {f g : ℝ → ℝ} {k : ℕ} (hf : Continuous f) (hg : g =O[𝓝 0] (fun z : ℝ
    => z ^ k)) : (fun z : ℝ => f z * g z) =O[𝓝 0] (fun z : ℝ => z ^ k) := by
  simpa only [one_mul] using (hf.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero).mul
    hg
private lemma isBigO_sin_mul {g : ℝ → ℝ} {k : ℕ} (hg : g =O[𝓝 0] (fun z : ℝ => z ^ k)) : (fun z : ℝ
    => sin z * g z) =O[𝓝 0] (fun z : ℝ => z ^ (k + 1)) := by
  have hsin : sin =O[𝓝 0] (fun z : ℝ => z) := IsBigO.of_bound 1 (Eventually.of_forall fun z =>
    by simpa [norm_eq_abs] using (abs_sin_le_abs (x := z))); exact (hsin.mul hg).congr'
    EventuallyEq.rfl (Eventually.of_forall fun _ => (pow_succ' _ _).symm)
/-- **Section 3, Eq. (31a)**: Padé approximation order for $\cos z$. -/
theorem isBigO_polyB0Even_div_sub_cos (n : ℕ) : (fun z : ℝ => (polyB0Even n).eval z / (polyA0Even
    n).eval z - cos z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 2)) :=
  isBigO_div_polyA0 n (2 * n + 2) _ _ ((isBigO_sin_mul (isBigO_cos_rem n)).sub (isBigO_cont_mul
    continuous_cos (isBigO_polyABC0Even_remainder n))) fun z hz => by
      field_simp [hz]; linear_combination -(polyB0Even n).eval z * cos_sq_add_sin_sq z
private lemma abs_cos_sub_one (x : ℝ) : |cos x - 1| ≤ x ^ 2 := by
  have h1 : cos x - 1 = -2 * sin (x / 2) ^ 2 :=
    (by have h := cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h; linear_combination h
          + cos_sq_add_sin_sq (x / 2)); have h3 : sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 :=
    (by rw [← sq_abs (sin (x / 2)), ← sq_abs (x / 2)]; exact pow_le_pow_left₀ (abs_nonneg _)
          abs_sin_le_abs 2); rw [h1, abs_mul, abs_neg, abs_of_pos two_pos, abs_sq]; linarith
    [sq_nonneg x]
private lemma isBigO_cos_rem_pos {n : ℕ} (hn : 1 ≤ n) : (fun z : ℝ => (polyB0Even n).eval z * sin z
    - (polyC0Even n).eval z * cos z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 3)) := by
  have hsub (z : ℝ) : (∫ t in (0 : ℝ)..1, cos (z * t) * (normEvenLegendre n).eval t) = ∫ t in (0 :
    ℝ)..1, (cos (z * t) - 1) * (normEvenLegendre n).eval t :=
    (by have h1 : IntervalIntegrable (fun t => cos (z * t) * (normEvenLegendre n).eval t) volume 0 1
          := (Continuous.continuousOn (by fun_prop)).intervalIntegrable; have h2 :
          IntervalIntegrable (fun t => (normEvenLegendre n).eval t) volume 0 1 :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable; rw
          [intervalIntegral.integral_congr (fun t _ => by ring : ∀ t ∈ _, (cos (z * t) - 1) *
          (normEvenLegendre n).eval t = cos (z * t) * (normEvenLegendre n).eval t -
          (normEvenLegendre n).eval t), intervalIntegral.integral_sub h1 h2, integral_normEven_zero
          hn, sub_zero]); simp_rw [polyB0Even_def, polyC0Even_def, ←
    pow_mul_integral_cos_mul_even_poly (normEvenLegendre n) (2 * n) (deg_normEven_le n)
    (odd_deriv_normEven_zero n), hsub]; refine isBigO_pow_int (normEvenLegendre n) (2 * n + 1) 2
    (fun z t => cos (z * t) - 1) fun z t ht => ?_; rw [norm_eq_abs, norm_eq_abs, abs_sq]; exact
    (abs_cos_sub_one (z * t)).trans
    (by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg z) (by nlinarith [ht.1, ht.2]))
/-- **Section 3, Eq. (31b)**: Padé approximation order for $\sin z$ ($n \ge 1$). -/
theorem isBigO_polyC0Even_div_sub_sin {n : ℕ} (hn : 1 ≤ n) : (fun z : ℝ => (polyC0Even n).eval z /
    (polyA0Even n).eval z - sin z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 3)) :=
  isBigO_div_polyA0 n (2 * n + 3) _ _ ((isBigO_cont_mul continuous_cos (isBigO_cos_rem_pos
    hn)).neg_left.sub (isBigO_sin_mul (isBigO_polyABC0Even_remainder n))) fun z hz => by
      field_simp [hz]; linear_combination -(polyC0Even n).eval z * cos_sq_add_sin_sq z
/-- **Section 3, Eq. (32)**: Pythagorean polynomial relation for $A_{0,2n}, B_{0,2n}, C_{0,2n}$. -/
theorem isBigO_polyB0Even_sq_add_polyC0Even_sq (n : ℕ) : (fun z : ℝ => (polyB0Even n).eval z ^ 2 +
    (polyC0Even n).eval z ^ 2 - (polyA0Even n).eval z ^ 2) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 2)) :=
    by
  let E1 (z : ℝ) := (polyA0Even n).eval z - (polyB0Even n).eval z * cos z - (polyC0Even n).eval z *
    sin z; let E2 (z : ℝ) := (polyB0Even n).eval z * sin z - (polyC0Even n).eval z * cos z; have h1
    : (fun z => (E1 z - 2 * (polyA0Even n).eval z) * E1 z) =O[𝓝 0] (fun z => z ^ (2 * n + 2)) :=
    isBigO_cont_mul (by dsimp only [E1]; fun_prop) (isBigO_polyABC0Even_remainder n); have h2 : (fun
    z => E2 z * E2 z) =O[𝓝 0] (fun z => z ^ (2 * n + 2)) := ((isBigO_cos_rem n).mul (isBigO_cos_rem
    n)).trans ((isBigO_cont_mul (continuous_pow (2 * n)) (isBigO_refl _ _)).congr'
    (Eventually.of_forall fun z => by dsimp only; rw [← pow_add, show 2 * n + (2 * n + 2) = (2 * n +
    1) + (2 * n + 1) by omega, pow_add]) EventuallyEq.rfl); refine (h1.add h2).congr'
    (Eventually.of_forall fun z => ?_) EventuallyEq.rfl; dsimp only [E1, E2]; linear_combination
    ((polyB0Even n).eval z ^ 2 + (polyC0Even n).eval z ^ 2) * cos_sq_add_sin_sq z
private lemma deg_normOdd_le (n : ℕ) : (normOddKernelPoly n).natDegree ≤ 2 * n + 2 := by
  rw [normOddKernelPoly_def, show 2 * n + 2 = 1 + (2 * n + 1) by omega]; exact
    natDegree_normKernelPoly_le 1 (2 * n + 1)
/-- **Section 3, Eqs. (39)–(40)**: Odd kernel integral. -/
theorem polyABC1Odd_eq_pow_mul_integral (n : ℕ) (z : ℝ) : (polyA1Odd n).eval z - (polyB1Odd n).eval
    z * cos z - (polyC1Odd n).eval z * sin z = z ^ (2 * n + 3) * ∫ t in (0 : ℝ)..1, sin (z * t) *
    (normOddKernelPoly n).eval t := by
  rw [polyA1Odd_def, polyB1Odd_def, polyC1Odd_def, pow_mul_integral_sin_mul_poly (normOddKernelPoly
    n) (2 * n + 2) (deg_normOdd_le n) z]
/-- **Section 3, Eq. (41)**: Combined Padé remainder estimate for $m = 1$. -/
theorem isBigO_polyABC1Odd_remainder (n : ℕ) : (fun z : ℝ => (polyA1Odd n).eval z - (polyB1Odd
    n).eval z * cos z - (polyC1Odd n).eval z * sin z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 4)) := by
  simp only [polyA1Odd_def, polyB1Odd_def, polyC1Odd_def]; exact isBigO_sinInt_rem
    (normOddKernelPoly n) (2 * n + 2) (deg_normOdd_le n)
/-- **Section 3, Eq. (43)**: Sharp combined Padé order $O(z^{m+n+2})$ for
non-resonant $n \ne m + 2j + 1$. -/
theorem isBigO_polyABC_remainder (m n : ℕ) (hmn : ∀ j : ℕ, m + 2 * j + 1 ≠ n) :
    (fun z : ℝ => (polyA m n).eval z - (polyB m n).eval z * cos z - (polyC m n).eval z * sin z)
      =O[𝓝 0] (fun z : ℝ => z ^ (m + n + 2)) := by
  set c : ℝ := (hypergeomKernelPoly m n).eval 0
  have hc : c ≠ 0 := hypergeomKernelPoly_eval_zero_ne_zero m n hmn
  have hscale : C c * normKernelPoly m n = hypergeomKernelPoly m n := by
    rw [normKernelPoly_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  have hO := (isBigO_sinInt_rem (hypergeomKernelPoly m n) (m + n)
    (natDegree_hypergeomKernelPoly_le m n)).const_mul_left c⁻¹
  refine hO.congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  rw [polyA_def, polyB_def, polyC_def, ← hscale, sinIntPolyA_C_mul, sinIntPolyB_C_mul,
    sinIntPolyC_C_mul]
  simp only [eval_mul, eval_C]
  have halg : c⁻¹ * (c * (sinIntPolyA (normKernelPoly m n) (m + n)).eval z -
      c * (sinIntPolyB (normKernelPoly m n) (m + n)).eval z * cos z -
      c * (sinIntPolyC (normKernelPoly m n) (m + n)).eval z * sin z) =
      (c⁻¹ * c) * ((sinIntPolyA (normKernelPoly m n) (m + n)).eval z -
        (sinIntPolyB (normKernelPoly m n) (m + n)).eval z * cos z -
        (sinIntPolyC (normKernelPoly m n) (m + n)).eval z * sin z) := by ring
  rw [halg, inv_mul_cancel₀ hc, one_mul]
/-! ### Counterexample for uncoupled quotients in Eq. (43) at $(m, n) = (2, 0)$ -/
private lemma normPoly_two_zero : normKernelPoly 2 0 = (1 - X) ^ 2 := by
  rw [normKernelPoly_def, hypergeomKernelPoly_def]; simp [ascPochhammer_zero]
/-- Explicit evaluation $(A_{2,0}(z), B_{2,0}(z), C_{2,0}(z)) = (z^2 - 2, -2, 0)$. -/
theorem polyABC_two_zero_eval (z : ℝ) : (polyA 2 0).eval z = z ^ 2 - 2 ∧ (polyB 2 0).eval z = -2 ∧
    (polyC 2 0).eval z = 0 := by
  have hd1 : derivative ((1 - X : ℝ[X]) ^ 2) = -C (2 : ℝ) * (1 - X) :=
    (by simpa using deriv_sub_X_pow 1); have hd2 : derivative^[2] ((1 - X : ℝ[X]) ^ 2) = C (2 : ℝ)
    :=
    (by rw [Function.iterate_succ_apply', Function.iterate_one, hd1, ← C_neg, derivative_C_mul,
          derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg_one, ← C_neg, neg_neg]);
    simp only [polyA_def, polyB_def, polyC_def, normPoly_two_zero, sinIntPolyA_def, sinIntPolyB_def,
    sinIntPolyC_def, show 2 / 2 + 1 = 2 by rfl, show (2 + 1) / 2 = 1 by rfl, sum_range_succ,
    range_one, sum_singleton, mul_zero, zero_add, Function.iterate_zero_apply, Function.iterate_one,
    mul_one, hd1, hd2, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, eval_neg];
    exact ⟨by ring, by ring, by ring⟩
private lemma exists_pos_of_isBigO {f : ℝ → ℝ} {k : ℕ} (hO : f =O[𝓝 0] (fun z : ℝ => z ^ (k + 1))) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 / 2 ∧ |f z| < z ^ k / 2 := by
  obtain ⟨c, hc⟩ := hO.bound; obtain ⟨U, hU, hU_open, h0U⟩ := eventually_nhds_iff.mp hc; obtain ⟨ε,
    hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U; set z : ℝ := min (ε / 2) (min (1 / 2) (1 / (2
    * |c| + 2))); have hz_pos : 0 < z := lt_min (half_pos hε) (lt_min (by norm_num)
    (by positivity)); have hz_ε : z < ε := (min_le_left _ _).trans_lt (half_lt_self hε); have
    hz_half : z ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _); have h1 : (2 * |c| + 2) * z ≤
    1 := (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _)); have
    hbound := hU z (hball
    (by rw [Metric.mem_ball, dist_zero_right, norm_eq_abs, abs_of_pos hz_pos]; exact hz_ε)); rw
    [norm_eq_abs, norm_eq_abs, abs_pow, abs_of_pos hz_pos] at hbound
  have hcz : c * z ^ (k + 1) < z ^ k / 2 := by
    have hle : c * z ^ (k + 1) ≤ (|c| * z) * z ^ k := by
      calc c * z ^ (k + 1) ≤ |c| * z ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg hz_pos.le (k + 1))
        _ = (|c| * z) * z ^ k := by rw [pow_succ', ← mul_assoc]
    have hlt : 2 * ((|c| * z) * z ^ k) < z ^ k :=
      (by have : 2 * |c| * z < 1 := (by linarith); nlinarith [pow_pos hz_pos k]); linarith
  exact ⟨z, hz_pos, hz_half, hbound.trans_lt hcz⟩
/-- **Counterexample to uncoupled Eq. (43)**: $C_{2,0}/A_{2,0} - \sin z \ne O(z^5)$. -/
theorem not_isBigO_polyC_two_zero_div_sub_sin : ¬ ((fun z : ℝ => (polyC 2 0).eval z / (polyA 2
    0).eval z - sin z) =O[𝓝 0] (fun z : ℝ => z ^ (2 + 0 + 3))) := by
  intro hO; obtain ⟨z, hz_pos, hz_half, hlt⟩ := exists_pos_of_isBigO (k := 4) hO; obtain ⟨_, _, hC⟩
    := polyABC_two_zero_eval z; rw [hC, zero_div, zero_sub, abs_neg] at hlt; have hsin :=
    sin_gt_sub_cube hz_pos; have hz4 : z ^ 4 ≤ z :=
    (by have : z ^ 2 ≤ 1 := (by nlinarith); nlinarith [sq_nonneg z]); rw [abs_of_pos
    (by nlinarith [sq_nonneg z])] at hlt; nlinarith [sq_nonneg z]
/-- **Counterexample to uncoupled Eq. (43)**: $B_{2,0}/A_{2,0} - \cos z \ne O(z^4)$. -/
theorem not_isBigO_polyB_two_zero_div_sub_cos : ¬ ((fun z : ℝ => (polyB 2 0).eval z / (polyA 2
    0).eval z - cos z) =O[𝓝 0] (fun z : ℝ => z ^ (2 + 0 + 2))) := by
  intro hO; obtain ⟨z, hz_pos, hz_half, hlt⟩ := exists_pos_of_isBigO (k := 3) hO; obtain ⟨hA, hB, _⟩
    := polyABC_two_zero_eval z; rw [hA, hB] at hlt; have hcos : cos z ≤ 1 := cos_le_one z; have hdiv
    : 1 + z ^ 2 / 2 ≤ -2 / (z ^ 2 - 2) :=
    (by have h2 : 0 < 2 - z ^ 2 := (by nlinarith); rw [show -2 / (z ^ 2 - 2) = 2 / (2 - z ^ 2)
          by rw [div_eq_div_iff (by nlinarith) h2.ne']; ring, le_div_iff₀ h2]; nlinarith [pow_nonneg
          hz_pos.le 4]); have hz3 : z ^ 3 ≤ z ^ 2 := (by nlinarith [sq_nonneg z]); rw [abs_of_pos
    (by linarith [sq_pos_of_pos hz_pos])] at hlt; linarith

/-- **Sharpness of `n ≥ 1` in Section 3, Eq. (31b)**: at $n = 0$, $C_{0,0} = 0$, so
$C_{0,0}(z) / A_{0,0}(z) - \sin z = -\sin z \neq O(z^3)$. -/
theorem not_isBigO_polyC0Even_zero_div_sub_sin :
    ¬ ((fun z : ℝ => (polyC0Even 0).eval z / (polyA0Even 0).eval z - sin z) =O[𝓝 0]
      (fun z : ℝ => z ^ (2 * 0 + 3))) := by
  intro hO
  obtain ⟨z, hz_pos, hz_half, hlt⟩ := exists_pos_of_isBigO (k := 2) hO
  have hC0 : (polyC0Even 0).eval z = 0 := by simp [polyC0Even_def, sinIntPolyC_def]
  rw [hC0, zero_div, zero_sub, abs_neg] at hlt
  have hsin := sin_gt_sub_cube hz_pos
  have hz2 : z ^ 2 ≤ z := by nlinarith
  rw [abs_of_pos (by nlinarith [sq_nonneg z])] at hlt
  nlinarith [sq_nonneg z]

private lemma normOddKernelPoly_zero : normOddKernelPoly 0 = 1 - X ^ 2 := by
  have hhyp : hypergeomKernelPoly 1 1 = C (1 / 2 : ℝ) * (1 - X ^ 2) := by
    rw [hypergeomKernelPoly_def, sum_range_succ, range_one, sum_singleton]
    simp only [ascPochhammer_zero, ascPochhammer_succ_eval, eval_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul,
      div_one, add_zero, C_1]
    have hcoeff : (-1 : ℝ) * (1 + 1) / ((1 + 1) * 2) = -(1 / 2) := by norm_num
    rw [hcoeff, C_neg]
    have h1 : (1 : ℝ[X]) = C (1 / 2 : ℝ) + C (1 / 2 : ℝ) := by
      rw [← C_add]; norm_num
    linear_combination (1 - X) * h1
  have h0 : (hypergeomKernelPoly 1 1).eval 0 = 1 / 2 := by
    rw [hhyp]; simp
  rw [normOddKernelPoly_def, normKernelPoly_def, show 2 * 0 + 1 = 1 by rfl, h0, hhyp, ← mul_assoc,
    ← C_mul]
  norm_num

/-- **Counterexample to printed Section 3, Eq. (39)**: printed Eq. (39) caps the
antiderivative sum at $j = n$ instead of $j = n + 1$. At $n = 0$ and $z = \pi$,
$q_1(t) = 1 - t^2$ has degree $2$, so evaluating the printed $j = 0 \dots 0$ sum between $t = 0$
and $t = 1$ gives $\pi^2$, whereas $\pi^3 \int_0^1 \sin(\pi t) q_1(t)\,dt = \pi^2 + 4$. -/
theorem not_eq39_printed_zero :
    (∑ j ∈ range (0 + 1),
        ((-1 : ℝ) ^ (j + 1) * π ^ (2 * 0 + 2 - 2 * j) * cos (π * 1) *
            (derivative^[2 * j] (normOddKernelPoly 0)).eval 1 +
          (-1 : ℝ) ^ j * π ^ (2 * 0 + 1 - 2 * j) * sin (π * 1) *
            (derivative^[2 * j + 1] (normOddKernelPoly 0)).eval 1)) -
      (∑ j ∈ range (0 + 1),
        ((-1 : ℝ) ^ (j + 1) * π ^ (2 * 0 + 2 - 2 * j) * cos (π * 0) *
            (derivative^[2 * j] (normOddKernelPoly 0)).eval 0 +
          (-1 : ℝ) ^ j * π ^ (2 * 0 + 1 - 2 * j) * sin (π * 0) *
            (derivative^[2 * j + 1] (normOddKernelPoly 0)).eval 0)) ≠
      π ^ 3 * ∫ t in (0 : ℝ)..1, sin (π * t) * (normOddKernelPoly 0).eval t := by
  have hd1 : derivative (1 - X ^ 2 : ℝ[X]) = -C (2 : ℝ) * X := by
    simp [derivative_sub, derivative_pow]
  have hd2 : derivative^[2] (1 - X ^ 2 : ℝ[X]) = -C (2 : ℝ) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, ← C_neg, derivative_C_mul,
      derivative_X, mul_one, C_neg]
  have hRHS :
      π ^ 3 * ∫ t in (0 : ℝ)..1, sin (π * t) * (normOddKernelPoly 0).eval t = π ^ 2 + 4 := by
    have h := (polyABC1Odd_eq_pow_mul_integral 0 π).symm
    simp only [Nat.mul_zero, zero_add] at h
    rw [h]
    have hA : (polyA1Odd 0).eval π = π ^ 2 + 2 := by
      simp only [polyA1Odd_def, normOddKernelPoly_zero, sinIntPolyA_def,
        show (2 * 0 + 2) / 2 + 1 = 2 by rfl, sum_range_succ, range_one, sum_singleton,
        Function.iterate_zero_apply, mul_zero, mul_one, hd2, eval_add, eval_mul,
        eval_C, eval_pow, eval_sub, eval_one, eval_X, eval_neg]
      ring
    have hB : (polyB1Odd 0).eval π = 2 := by
      simp only [polyB1Odd_def, normOddKernelPoly_zero, sinIntPolyB_def,
        show (2 * 0 + 2) / 2 + 1 = 2 by rfl, sum_range_succ, range_one, sum_singleton,
        Function.iterate_zero_apply, mul_zero, mul_one, hd2, eval_add, eval_mul,
        eval_C, eval_pow, eval_sub, eval_one, eval_X, eval_neg]
      ring
    have hC : (polyC1Odd 0).eval π = 2 * π := by
      simp only [polyC1Odd_def, normOddKernelPoly_zero, sinIntPolyC_def,
        show (2 * 0 + 2 + 1) / 2 = 1 by rfl, range_one, sum_singleton, mul_zero, zero_add,
        Function.iterate_one, hd1, eval_mul, eval_C, eval_pow, eval_X, eval_neg]
      ring
    rw [hA, hB, hC, cos_pi, sin_pi]; ring
  rw [hRHS]
  simp only [range_one, sum_singleton, mul_zero, zero_add, mul_one, Function.iterate_zero_apply,
    Function.iterate_one, normOddKernelPoly_zero, hd1, cos_pi, sin_pi, cos_zero, sin_zero,
    eval_sub, eval_one, eval_pow, eval_X, eval_mul, eval_neg, eval_C]
  intro heq
  norm_num at heq

end Papers.arxiv_2406_19359
end
