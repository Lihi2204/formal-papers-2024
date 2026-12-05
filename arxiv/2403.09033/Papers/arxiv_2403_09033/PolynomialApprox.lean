module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Polynomial Approximations for Sublinear Property Estimation

This module provides the deterministic polynomial approximation engine supporting Sections 3.3 and
3.4 of Trinh and Yu (`arXiv:2403.09033`):

- **Coefficient majorant** `polyNorm P R = ∑_{i ≤ deg P} |P.coeff i| R^i`, submultiplicative under
  addition, multiplication, and composition, plus exact value/growth/norm bounds for
  `Polynomial.Chebyshev.T`;
- **Support-size indicator polynomial** `suppIndicatorPoly L a b` on `[a, b]` with exponential
  suppression `1 / T_L((b+a)/(b-a))` and bounded tail growth for `p ≥ b`;
- **Entropy Chebyshev polynomial** `xLogXPoly L` approximating `u * Real.log u` on `[0, 1]` to
  uniform error `≤ 1 / (2 L²)`, proved from `Complex.hasSum_taylorSeries_log`.
-/

open scoped BigOperators Polynomial
open Polynomial.Chebyshev

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Polynomial coefficient majorant `polyNorm` and Chebyshev bounds -/

/-- Weighted `ℓ₁` coefficient norm `∑_{i ≤ deg P} |P.coeff i| * R^i` of a real polynomial at
radius `R`. -/
noncomputable def polyNorm (P : ℝ[X]) (R : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * R ^ i

theorem polyNorm_eq_sum_of_natDegree_le {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) (R : ℝ) :
    polyNorm P R = ∑ i ∈ Finset.range (d + 1), |P.coeff i| * R ^ i := by
  unfold polyNorm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, zero_mul]

theorem polyNorm_nonneg (P : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ polyNorm P R :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR _)

theorem polyNorm_zero (R : ℝ) : polyNorm 0 R = 0 := by
  simp [polyNorm]

theorem polyNorm_C (c R : ℝ) : polyNorm (Polynomial.C c) R = |c| := by
  simp [polyNorm]

theorem polyNorm_X (R : ℝ) : polyNorm Polynomial.X R = R := by
  rw [polyNorm_eq_sum_of_natDegree_le (d := 1) Polynomial.natDegree_X_le]
  simp [Finset.sum_range_succ]

theorem polyNorm_smul (c : ℝ) (P : ℝ[X]) (R : ℝ) :
    polyNorm (c • P) R = |c| * polyNorm P R := by
  rw [polyNorm_eq_sum_of_natDegree_le (d := P.natDegree) (Polynomial.natDegree_smul_le c P),
    polyNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, abs_mul, mul_assoc]

theorem polyNorm_add_le (P Q : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyNorm (P + Q) R ≤ polyNorm P R + polyNorm Q R := by
  let d := max P.natDegree Q.natDegree
  rw [polyNorm_eq_sum_of_natDegree_le (d := d) (Polynomial.natDegree_add_le P Q),
    polyNorm_eq_sum_of_natDegree_le (d := d) (le_max_left _ _),
    polyNorm_eq_sum_of_natDegree_le (d := d) (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hR _)

theorem polyNorm_sub_le (P Q : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyNorm (P - Q) R ≤ polyNorm P R + polyNorm Q R := by
  rw [sub_eq_add_neg]
  refine (polyNorm_add_le P (-Q) hR).trans ?_
  have hneg : polyNorm (-Q) R = polyNorm Q R := by
    rw [show -Q = (-1 : ℝ) • Q by simp, polyNorm_smul]; simp
  rw [hneg]

theorem polyNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyNorm (∑ i ∈ s, f i) R ≤ ∑ i ∈ s, polyNorm (f i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyNorm_add_le _ _ hR).trans (add_le_add le_rfl ih)

theorem polyNorm_mul_le (P Q : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyNorm (P * Q) R ≤ polyNorm P R * polyNorm Q R := by
  let dP := P.natDegree
  let dQ := Q.natDegree
  rw [polyNorm_eq_sum_of_natDegree_le (d := dP + dQ) (Polynomial.natDegree_mul_le),
    polyNorm, polyNorm, Finset.sum_mul_sum]
  have hterm : ∀ k ∈ Finset.range (dP + dQ + 1),
      |(P * Q).coeff k| * R ^ k ≤
        ∑ x ∈ Finset.antidiagonal k, (|P.coeff x.1| * R ^ x.1) * (|Q.coeff x.2| * R ^ x.2) := by
    intro k _
    rw [Polynomial.coeff_mul]
    calc |∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2| * R ^ k
        ≤ (∑ x ∈ Finset.antidiagonal k, |P.coeff x.1 * Q.coeff x.2|) * R ^ k :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hR _)
      _ = ∑ x ∈ Finset.antidiagonal k, (|P.coeff x.1| * R ^ x.1) * (|Q.coeff x.2| * R ^ x.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          rw [abs_mul, ← hx, pow_add]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsub :
      ∑ k ∈ Finset.range (dP + dQ + 1),
          ∑ x ∈ Finset.antidiagonal k, (|P.coeff x.1| * R ^ x.1) * (|Q.coeff x.2| * R ^ x.2) =
        ∑ p ∈ (Finset.range (dP + dQ + 1)).biUnion Finset.antidiagonal,
          (|P.coeff p.1| * R ^ p.1) * (|Q.coeff p.2| * R ^ p.2) := by
    rw [Finset.sum_biUnion]
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_antidiagonal] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  rw [hsub, ← Finset.sum_product']
  have hzero : ∀ p ∈ (Finset.range (dP + dQ + 1)).biUnion Finset.antidiagonal,
      p ∉ Finset.range (dP + 1) ×ˢ Finset.range (dQ + 1) →
      (|P.coeff p.1| * R ^ p.1) * (|Q.coeff p.2| * R ^ p.2) = 0 := by
    intro p _ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
    rcases hp with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p :=
      P) (by omega), abs_zero, zero_mul, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p :=
      Q) (by omega), abs_zero, zero_mul, mul_zero]
  rw [← Finset.sum_subset_zero_on_sdiff
    (s₁ := Finset.range (dP + 1) ×ˢ Finset.range (dQ + 1))
    (s₂ := (Finset.range (dP + dQ + 1)).biUnion Finset.antidiagonal)]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_biUnion]
    exact ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩
  · intro p hp
    rw [Finset.mem_sdiff] at hp
    exact hzero p hp.1 hp.2
  · intro _ _; rfl

theorem polyNorm_pow_le (P : ℝ[X]) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    polyNorm (P ^ n) R ≤ polyNorm P R ^ n := by
  induction n with
  | zero => simp [polyNorm]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyNorm_mul_le _ _ hR).trans
      (mul_le_mul_of_nonneg_right ih (polyNorm_nonneg P hR))

theorem polyNorm_comp_le (P Q : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyNorm (P.comp Q) R ≤ polyNorm P (polyNorm Q R) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  have hsum : ∀ s : Finset ℕ,
      polyNorm (∑ i ∈ s, Polynomial.C (P.coeff i) * Q ^ i) R ≤
        ∑ i ∈ s, |P.coeff i| * polyNorm Q R ^ i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [polyNorm]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (polyNorm_add_le _ _ hR).trans (add_le_add ?_ ih)
      rw [Polynomial.C_mul', polyNorm_smul]
      exact mul_le_mul_of_nonneg_left (polyNorm_pow_le Q a hR) (abs_nonneg _)
  refine (hsum P.support).trans ?_
  unfold polyNorm
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (polyNorm_nonneg Q hR) _)
  intro i hi
  rw [Finset.mem_range]
  exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)

theorem polyNorm_mono (P : ℝ[X]) {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) :
    polyNorm P R₁ ≤ polyNorm P R₂ :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h12 i) (abs_nonneg _)

theorem abs_eval_le_polyNorm (P : ℝ[X]) {x R : ℝ} (hx : |x| ≤ R) :
    |P.eval x| ≤ polyNorm P R := by
  rw [Polynomial.eval_eq_sum_range, polyNorm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx i) (abs_nonneg _)

private lemma cosh_log_add_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.cosh (Real.log (x + Real.sqrt (x ^ 2 - 1))) = x := by
  have hsq_nn : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    have := Real.mul_self_sqrt hsq_nn
    nlinarith
  have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right hprod
  rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

private lemma cosh_le_one_add_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.cosh s ≤ 1 + s ^ 2 := by
  have hpos := Real.exp_bound (x := s) (n := 2) (by rw [abs_of_nonneg hs0]; exact hs1) (by norm_num)
  have hneg := Real.exp_bound (x := -s) (n := 2)
    (by rw [abs_neg, abs_of_nonneg hs0]; exact hs1) (by norm_num)
  have hsum1 : ∑ m ∈ Finset.range 2, s ^ m / (m.factorial : ℝ) = 1 + s := by
    norm_num [Finset.sum_range_succ]
  have hsum2 : ∑ m ∈ Finset.range 2, (-s) ^ m / (m.factorial : ℝ) = 1 - s := by
    norm_num [Finset.sum_range_succ]; ring
  rw [hsum1, abs_le] at hpos
  rw [hsum2, abs_le] at hneg
  have hrem : |s| ^ 2 * ((2 + 1 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ s ^ 2 := by
    rw [sq_abs]
    have : (2 + 1 : ℝ) / ((Nat.factorial 2 : ℝ) * 2) = 3 / 4 := by norm_num [Nat.factorial]
    rw [this]; nlinarith [sq_nonneg s]
  have hrem' : |-s| ^ 2 * ((2 + 1 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ s ^ 2 := by
    rwa [abs_neg]
  rw [Real.cosh_eq]
  linarith [hpos.2, hneg.2]

/-- On `[-1, 1]`, `|T_n(x)| ≤ 1`. -/
theorem chebyshevT_abs_eval_le_one (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(T ℝ n).eval x| ≤ 1 := by
  have hx' := abs_le.mp hx
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx'.1 hx'.2
  rw [← hcos, T_real_cos]
  exact Real.abs_cos_le_one _

/-- On `[1, ∞)`, `T_n` is positive and monotonically increasing. -/
theorem chebyshevT_eval_pos_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 < (T ℝ n).eval x := by
  rw [← cosh_log_add_sqrt hx, T_real_cosh]
  exact Real.cosh_pos _

private lemma cosh_mono_on_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hpos_ab : 0 < Real.exp a * Real.exp b := mul_pos (Real.exp_pos a) (Real.exp_pos b)
  have hprod_ge : 1 ≤ Real.exp a * Real.exp b := by nlinarith
  have hinv_le : (Real.exp a * Real.exp b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod_ge
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (1 - (Real.exp a * Real.exp b)⁻¹) := by
    field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne']; ring
  have hnn : 0 ≤ (Real.exp b - Real.exp a) * (1 - (Real.exp a * Real.exp b)⁻¹) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma one_le_cosh_real (s : ℝ) : 1 ≤ Real.cosh s := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp s, Real.add_one_le_exp (-s)]

private lemma chebyshevT_eval_neg_nat : ∀ (n : ℕ) (x : ℝ),
    (T ℝ n).eval (-x) = (-1 : ℝ) ^ n * (T ℝ n).eval x
  | 0, x => by simp
  | 1, x => by rw [show ((1 : ℕ) : ℤ) = 1 from rfl, T_one]; simp
  | n + 2, x => by
    have hrec : T ℝ ((n + 2 : ℕ) : ℤ) = 2 * Polynomial.X * T ℝ ((n + 1 : ℕ) : ℤ) - T ℝ n := by
      have h := T_add_two ℝ (n : ℤ); push_cast; exact h
    rw [hrec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      chebyshevT_eval_neg_nat (n + 1) x, chebyshevT_eval_neg_nat n x]
    rw [pow_succ, pow_succ]; ring

theorem chebyshevT_eval_mono_on_Ici (n : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (T ℝ n).eval x ≤ (T ℝ n).eval y := by
  have hy : 1 ≤ y := hx.trans hxy
  rw [← cosh_log_add_sqrt hx, ← cosh_log_add_sqrt hy, T_real_cosh, T_real_cosh,
    Int.cast_natCast]
  have hlog_le : Real.log (x + Real.sqrt (x ^ 2 - 1)) ≤ Real.log (y + Real.sqrt (y ^ 2 - 1)) := by
    apply Real.log_le_log (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)])
    have hsq : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
    linarith [Real.sqrt_le_sqrt hsq]
  have hlog_nn : 0 ≤ Real.log (x + Real.sqrt (x ^ 2 - 1)) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)])
  have hmul : (n : ℝ) * Real.log (x + Real.sqrt (x ^ 2 - 1)) ≤
      (n : ℝ) * Real.log (y + Real.sqrt (y ^ 2 - 1)) :=
    mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n)
  have hmul_nn : 0 ≤ (n : ℝ) * Real.log (x + Real.sqrt (x ^ 2 - 1)) :=
    mul_nonneg (Nat.cast_nonneg n) hlog_nn
  exact cosh_mono_on_nonneg hmul_nn hmul

/-- For `|x| ≥ 1`, `|T_n(x)| ≤ (2 |x|)^n`. -/
theorem chebyshevT_abs_eval_le_pow (n : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    |(T ℝ n).eval x| ≤ (2 * |x|) ^ n := by
  have hpos_case : ∀ y : ℝ, 1 ≤ y → |(T ℝ n).eval y| ≤ (2 * y) ^ n := fun y hy => by
    rw [abs_of_pos (chebyshevT_eval_pos_of_one_le n hy)]
    conv_lhs => rw [← cosh_log_add_sqrt hy, T_real_cosh, Int.cast_natCast, Real.cosh_eq]
    set u : ℝ := y + Real.sqrt (y ^ 2 - 1)
    have hu1 : 1 ≤ u := by linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
    have hu_pos : 0 < u := by linarith
    have hu_le : u ≤ 2 * y := by
      have hsq : Real.sqrt (y ^ 2 - 1) ≤ y := by
        calc Real.sqrt (y ^ 2 - 1) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = y := Real.sqrt_sq (by linarith)
      linarith
    have hexp1 : Real.exp ((n : ℝ) * Real.log u) = u ^ n := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hu_pos, Real.rpow_natCast]
    have hexp2 : Real.exp (-((n : ℝ) * Real.log u)) ≤ u ^ n := by
      rw [Real.exp_neg, hexp1]
      have h1 : 1 ≤ u ^ n := one_le_pow₀ hu1
      exact (inv_le_one_of_one_le₀ h1).trans h1
    have hpow : u ^ n ≤ (2 * y) ^ n := pow_le_pow_left₀ hu_pos.le hu_le n
    linarith
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact hpos_case x hx
  · rw [abs_of_neg hx0] at hx ⊢
    have hneg := chebyshevT_eval_neg_nat n (-x)
    rw [neg_neg] at hneg
    rw [hneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hpos_case (-x) hx

/-- Exponential growth of `T_n` outside `[-1, 1]`: for `0 < δ ≤ 2`,
`T_n(1 + δ) ≥ (1 / 2) * exp (n * √(δ / 2))`. -/
theorem chebyshevT_eval_ge_half_exp (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    (1 / 2 : ℝ) * Real.exp ((n : ℝ) * Real.sqrt (δ / 2)) ≤ (T ℝ n).eval (1 + δ) := by
  set s : ℝ := Real.sqrt (δ / 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    calc s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hcosh_le : Real.cosh s ≤ 1 + δ := by
    have h1 := cosh_le_one_add_sq hs0 hs1
    have hsq : s ^ 2 = δ / 2 := Real.sq_sqrt (by linarith)
    linarith
  have h1 : (T ℝ n).eval (Real.cosh s) ≤ (T ℝ n).eval (1 + δ) :=
    chebyshevT_eval_mono_on_Ici n (one_le_cosh_real s) hcosh_le
  rw [T_real_cosh, Int.cast_natCast, Real.cosh_eq] at h1
  have hpos : 0 < Real.exp (-((n : ℝ) * s)) := Real.exp_pos _
  linarith

/-- Coefficient majorant of `T_n` at radius `R ≥ 1`: `polyNorm (T ℝ n) R ≤ (2 R + 1)^n`. -/
theorem polyNorm_chebyshevT_le : ∀ (n : ℕ) {R : ℝ}, 1 ≤ R →
    polyNorm (T ℝ n) R ≤ (2 * R + 1) ^ n
  | 0, R, _ => by simp [polyNorm]
  | 1, R, hR => by
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, T_one, polyNorm_X, pow_one]; linarith
  | n + 2, R, hR => by
    have hrec : T ℝ ((n + 2 : ℕ) : ℤ) = 2 * Polynomial.X * T ℝ ((n + 1 : ℕ) : ℤ) - T ℝ n := by
      have h := T_add_two ℝ (n : ℤ)
      push_cast; exact h
    rw [hrec]
    have hR0 : 0 ≤ R := by linarith
    have ih1 := polyNorm_chebyshevT_le (n + 1) hR
    have ih0 := polyNorm_chebyshevT_le n hR
    have h2X : polyNorm (2 * Polynomial.X) R = 2 * R := by
      rw [show (2 : ℝ[X]) * Polynomial.X = (2 : ℝ) • Polynomial.X by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat], polyNorm_smul, polyNorm_X]
      norm_num
    have hle1 : polyNorm (2 * Polynomial.X * T ℝ ((n + 1 : ℕ) : ℤ)) R ≤
        2 * R * (2 * R + 1) ^ (n + 1) := by
      refine (polyNorm_mul_le _ _ hR0).trans ?_
      rw [h2X]
      exact mul_le_mul_of_nonneg_left ih1 (by linarith)
    have hpow_le : (2 * R + 1) ^ n ≤ (2 * R + 1) ^ (n + 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by linarith : 0 ≤ 2 * R + 1) n]
    refine (polyNorm_sub_le _ _ hR0).trans ?_
    calc polyNorm (2 * Polynomial.X * T ℝ ((n + 1 : ℕ) : ℤ)) R + polyNorm (T ℝ n) R
        ≤ 2 * R * (2 * R + 1) ^ (n + 1) + (2 * R + 1) ^ (n + 1) := by linarith
      _ = (2 * R + 1) ^ (n + 2) := by rw [pow_succ]; ring

/-! ### Part 2: Support-size indicator polynomial `suppIndicatorPoly` -/

/-- Shifted Chebyshev polynomial `P_L(p) = T_L((b + a - 2p) / (b - a)) / T_L((b + a) / (b - a))`
satisfying `P_L(0) = 1`, `|P_L(p)| ≤ 1 / T_L((b + a)/(b - a))` on `[a, b]`, and controlled tail
growth for `p ≥ b`. -/
noncomputable def suppIndicatorPoly (L : ℕ) (a b : ℝ) : ℝ[X] :=
  let u0 : ℝ := (b + a) / (b - a)
  (((T ℝ L).eval u0)⁻¹) •
    (T ℝ L).comp (Polynomial.C u0 - Polynomial.C (2 / (b - a)) * Polynomial.X)

theorem suppIndicatorPoly_natDegree_le (L : ℕ) (a b : ℝ) :
    (suppIndicatorPoly L a b).natDegree ≤ L := by
  unfold suppIndicatorPoly
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine Polynomial.natDegree_comp_le.trans ?_
  have hT : (T ℝ L).natDegree = L := by simp
  have hlin : (Polynomial.C ((b + a) / (b - a)) -
      Polynomial.C (2 / (b - a)) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  rw [hT]
  exact (Nat.mul_le_mul_left L hlin).trans (by simp)

theorem suppIndicatorPoly_eval_zero (L : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (suppIndicatorPoly L a b).eval 0 = 1 := by
  unfold suppIndicatorPoly
  have hu0 : 1 < (b + a) / (b - a) := by
    rw [one_lt_div (by linarith)]; linarith
  have hpos : 0 < (T ℝ L).eval ((b + a) / (b - a)) :=
    chebyshevT_eval_pos_of_one_le L hu0.le
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero, smul_eq_mul]
  exact inv_mul_cancel₀ hpos.ne'

theorem abs_suppIndicatorPoly_le_on_Icc (L : ℕ) {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hpa : a ≤ p) (hpb : p ≤ b) :
    |(suppIndicatorPoly L a b).eval p| ≤ ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ := by
  unfold suppIndicatorPoly
  have hu0 : 1 < (b + a) / (b - a) := by rw [one_lt_div (by linarith)]; linarith
  have hpos : 0 < (T ℝ L).eval ((b + a) / (b - a)) :=
    chebyshevT_eval_pos_of_one_le L hu0.le
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos]
  have harg : |(b + a) / (b - a) - 2 / (b - a) * p| ≤ 1 := by
    rw [show (b + a) / (b - a) - 2 / (b - a) * p = (b + a - 2 * p) / (b - a) by ring,
      abs_div, abs_of_pos (by linarith : 0 < b - a), div_le_one (by linarith), abs_le]
    constructor <;> linarith
  calc ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ *
        |(T ℝ L).eval ((b + a) / (b - a) - 2 / (b - a) * p)|
      ≤ ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (chebyshevT_abs_eval_le_one L harg) (by positivity)
    _ = ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ := mul_one _

theorem abs_suppIndicatorPoly_le_of_ge (L : ℕ) {a b p : ℝ} (ha : 0 < a) (h2a : 2 * a ≤ b)
    (hpb : b ≤ p) :
    |(suppIndicatorPoly L a b).eval p| ≤ (8 * p / b) ^ L := by
  unfold suppIndicatorPoly
  have hu0 : 1 < (b + a) / (b - a) := by rw [one_lt_div (by linarith)]; linarith
  have hge1 : 1 ≤ (T ℝ L).eval ((b + a) / (b - a)) := by
    calc (1 : ℝ) = (T ℝ L).eval 1 := (T_eval_one ℝ (L : ℤ)).symm
      _ ≤ (T ℝ L).eval ((b + a) / (b - a)) := chebyshevT_eval_mono_on_Ici L le_rfl hu0.le
  have hpos : 0 < (T ℝ L).eval ((b + a) / (b - a)) := by linarith
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos]
  set z : ℝ := (b + a) / (b - a) - 2 / (b - a) * p
  have hz_eq : z = (b + a - 2 * p) / (b - a) := by simp only [z]; ring
  have hz_le_neg1 : z ≤ -1 := by
    rw [hz_eq, div_le_iff₀ (by linarith : 0 < b - a)]; linarith
  have hz_abs_ge1 : 1 ≤ |z| := by rw [abs_of_neg (by linarith)]; linarith
  have hz_abs_le : |z| ≤ 4 * p / b := by
    rw [abs_of_neg (by linarith), hz_eq, ← neg_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hinv_le1 : ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  calc ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ * |(T ℝ L).eval z|
      ≤ 1 * |(T ℝ L).eval z| := mul_le_mul_of_nonneg_right hinv_le1 (abs_nonneg _)
    _ = |(T ℝ L).eval z| := one_mul _
    _ ≤ (2 * |z|) ^ L := chebyshevT_abs_eval_le_pow L hz_abs_ge1
    _ ≤ (8 * p / b) ^ L := pow_le_pow_left₀ (by positivity)
        (by linarith [show 2 * (4 * p / b) = 8 * p / b by ring]) L

theorem polyNorm_suppIndicatorPoly_le (L : ℕ) {a b : ℝ} (ha : 0 < a) (h2a : 2 * a ≤ b) :
    polyNorm (suppIndicatorPoly L a b) b ≤ 15 ^ L := by
  unfold suppIndicatorPoly
  have hba : 0 < b - a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hu0 : 1 < (b + a) / (b - a) := by rw [one_lt_div hba]; linarith
  have hge1 : 1 ≤ (T ℝ L).eval ((b + a) / (b - a)) := by
    calc (1 : ℝ) = (T ℝ L).eval 1 := (T_eval_one ℝ (L : ℤ)).symm
      _ ≤ (T ℝ L).eval ((b + a) / (b - a)) := chebyshevT_eval_mono_on_Ici L le_rfl hu0.le
  have hpos : 0 < (T ℝ L).eval ((b + a) / (b - a)) := by linarith
  rw [polyNorm_smul, abs_inv, abs_of_pos hpos]
  let Q : ℝ[X] := Polynomial.C ((b + a) / (b - a)) - Polynomial.C (2 / (b - a)) * Polynomial.X
  have hQ_le : polyNorm Q b ≤ 7 := by
    refine (polyNorm_sub_le _ _ hb0).trans ?_
    rw [polyNorm_C, Polynomial.C_mul', polyNorm_smul, polyNorm_X]
    have h1 : |(b + a) / (b - a)| ≤ 3 := by
      rw [abs_of_pos (div_pos (by linarith) hba), div_le_iff₀ hba]; linarith
    have h2 : |2 / (b - a)| * b ≤ 4 := by
      rw [abs_of_pos (div_pos (by norm_num) hba), div_mul_eq_mul_div, div_le_iff₀ hba]; linarith
    linarith
  have hcomp : polyNorm ((T ℝ L).comp Q) b ≤ 15 ^ L := by
    calc polyNorm ((T ℝ L).comp Q) b
        ≤ polyNorm (T ℝ L) (polyNorm Q b) := polyNorm_comp_le (T ℝ L) Q hb0
      _ ≤ polyNorm (T ℝ L) 7 := polyNorm_mono (T ℝ L) (polyNorm_nonneg Q hb0) hQ_le
      _ ≤ (2 * 7 + 1) ^ L := polyNorm_chebyshevT_le L (by norm_num)
      _ = 15 ^ L := by norm_num
  have hinv_le1 : ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  calc ((T ℝ L).eval ((b + a) / (b - a)))⁻¹ * polyNorm ((T ℝ L).comp Q) b
      ≤ 1 * 15 ^ L := mul_le_mul hinv_le1 hcomp (polyNorm_nonneg _ hb0) (by norm_num)
    _ = 15 ^ L := one_mul _

/-! ### Part 3: Entropy Chebyshev polynomial `xLogXPoly` on `[0, 1]` -/

private lemma sum_Icc_inv_mul_sq_sub_one (L : ℕ) (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 2 L, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) =
      1 / 4 - 1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    have hfac : ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 - 1) =
        (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by ring
    rw [hfac]
    field_simp [hk0, hk1, hk2]
    ring

private lemma sum_Icc_inv_mul_sub_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hk0, hk1]
    ring

private lemma summable_inv_mul_sub_one :
    Summable fun m : ℕ => if 2 ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) else 0 := by
  refine summable_of_sum_range_le (c := 1) (fun m => by
    split_ifs with hm
    · have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
      positivity
    · exact le_rfl) fun N => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hfilt : ∑ m ∈ Finset.range N,
        (if 2 ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) else 0) =
        ∑ m ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
    by_cases hN2 : 2 ≤ N
    · rw [sum_Icc_inv_mul_sub_one (N - 1) (by omega)]
      linarith [show (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) by positivity]
    · have hIcc : Finset.Icc 2 (N - 1) = ∅ := by
        ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [hIcc]

/-- Exact degree-`L` Chebyshev truncation approximating `u * Real.log u` on `[0, 1]`:
`(1/2 - log 2) + (3/4 - log 2) T_1(2u - 1) + ∑_{m=2}^L ((-1)^m / (m(m² - 1))) T_m(2u - 1)`. -/
noncomputable def xLogXPoly (L : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 - Real.log 2) +
    (3 / 4 - Real.log 2) • (T ℝ 1).comp (2 * Polynomial.X - 1) +
    ∑ m ∈ Finset.Icc 2 L,
      (((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) • (T ℝ m).comp (2 * Polynomial.X - 1))

theorem xLogXPoly_natDegree_le {L : ℕ} (hL : 1 ≤ L) :
    (xLogXPoly L).natDegree ≤ L := by
  unfold xLogXPoly
  have hlin : (2 * Polynomial.X - (1 : ℝ[X])).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have hTcomp : ∀ m : ℕ, ((T ℝ m).comp (2 * Polynomial.X - 1)).natDegree ≤ m := fun m => by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hT : (T ℝ m).natDegree = m := by simp
    rw [hT]
    exact (Nat.mul_le_mul_left m hlin).trans (by simp)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_smul_le _ _).trans ((hTcomp 1).trans hL)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    exact (Polynomial.natDegree_smul_le _ _).trans ((hTcomp m).trans hm.2)

theorem polyNorm_xLogXPoly_le {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 1 ≤ R) :
    polyNorm (xLogXPoly L) R ≤ 3 * (4 * R + 3) ^ L := by
  have hR0 : 0 ≤ R := by linarith
  let Q : ℝ[X] := 2 * Polynomial.X - 1
  have hlin : polyNorm Q R ≤ 2 * R + 1 := by
    refine (polyNorm_sub_le _ _ hR0).trans ?_
    have h2X : polyNorm (2 * Polynomial.X) R = 2 * R := by
      rw [show (2 : ℝ[X]) * Polynomial.X = (2 : ℝ) • Polynomial.X by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat], polyNorm_smul, polyNorm_X]
      norm_num
    have h1 : polyNorm (1 : ℝ[X]) R = 1 := by
      rw [show (1 : ℝ[X]) = Polynomial.C 1 by simp, polyNorm_C]; norm_num
    rw [h2X, h1]
  have hTcomp : ∀ m : ℕ, polyNorm ((T ℝ m).comp Q) R ≤ (4 * R + 3) ^ m := by
    intro m
    calc polyNorm ((T ℝ m).comp Q) R
        ≤ polyNorm (T ℝ m) (polyNorm Q R) := polyNorm_comp_le (T ℝ m) Q hR0
      _ ≤ polyNorm (T ℝ m) (2 * R + 1) :=
          polyNorm_mono (T ℝ m) (polyNorm_nonneg Q hR0) hlin
      _ ≤ (2 * (2 * R + 1) + 1) ^ m := polyNorm_chebyshevT_le m (by linarith)
      _ = (4 * R + 3) ^ m := by ring_nf
  have hbase : 1 ≤ 4 * R + 3 := by linarith
  have hlog2_lo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold xLogXPoly
  refine (polyNorm_add_le _ _ hR0).trans ?_
  have hhead : polyNorm (Polynomial.C (1 / 2 - Real.log 2) +
      (3 / 4 - Real.log 2) • (T ℝ 1).comp Q) R ≤
      1 + 1 * (4 * R + 3) ^ 1 := by
    refine (polyNorm_add_le _ _ hR0).trans (add_le_add ?_ ?_)
    · rw [polyNorm_C, abs_le]; constructor <;> linarith
    · rw [polyNorm_smul]
      have hcoef : |3 / 4 - Real.log 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hcoef (hTcomp 1) (polyNorm_nonneg _ hR0) (by norm_num)
  have htail : polyNorm (∑ m ∈ Finset.Icc 2 L,
      (((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) • (T ℝ m).comp Q)) R ≤
      (4 * R + 3) ^ L := by
    refine (polyNorm_sum_le _ _ hR0).trans ?_
    calc ∑ m ∈ Finset.Icc 2 L,
            polyNorm (((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) • (T ℝ m).comp Q) R
        ≤ ∑ m ∈ Finset.Icc 2 L,
            (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * (4 * R + 3) ^ L := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [polyNorm_smul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
          have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
          have hden : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by nlinarith
          rw [abs_of_pos hden]
          exact mul_le_mul_of_nonneg_left
            ((hTcomp m).trans (pow_le_pow_right₀ hbase hm.2)) (by positivity)
      _ = (∑ m ∈ Finset.Icc 2 L, 1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * (4 * R + 3) ^ L := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (4 * R + 3) ^ L := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sum_Icc_inv_mul_sq_sub_one L hL]
          linarith [show (0 : ℝ) ≤ 1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) by positivity]
      _ = (4 * R + 3) ^ L := one_mul _
  have hpow1 : (4 * R + 3) ^ 1 ≤ (4 * R + 3) ^ L := pow_le_pow_right₀ hbase hL
  have h1_le : (1 : ℝ) ≤ (4 * R + 3) ^ L := one_le_pow₀ hbase
  linarith

/-- Exact real-part log series for `r ∈ [0, 1)`:
`∑_{n ≥ 1} (-1)^{n-1} r^n cos(n θ) / n = (1/2) log(1 + 2 r cos θ + r²)`. -/
private lemma hasSum_real_log_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n)
      ((1 / 2 : ℝ) * Real.log (1 + 2 * r * Real.cos θ + r ^ 2)) := by
  let z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hnorm : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hcsum := Complex.hasSum_taylorSeries_log hnorm
  have hre := Complex.reCLM.hasSum hcsum
  simp only [Complex.reCLM_apply] at hre
  have h1z_norm : ‖(1 : ℂ) + z‖ ^ 2 = 1 + 2 * r * Real.cos θ + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    have hsc := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hlog_re : (Complex.log (1 + z)).re =
    (1 / 2 : ℝ) * Real.log (1 + 2 * r * Real.cos θ + r ^ 2) := by
    rw [Complex.log_re, ← h1z_norm, Real.log_pow]
    ring
  rw [hlog_re] at hre
  refine hre.congr_fun fun n => ?_
  have hzpow : (z ^ n).re = r ^ n * Real.cos (n * θ) := by
    simp only [z, mul_pow, ← Complex.exp_nat_mul]
    rw [← Complex.ofReal_pow,
      show (n : ℂ) * (θ * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
  rw [show (-1 : ℂ) ^ (n + 1) * z ^ n / (n : ℂ) =
    (((-1 : ℝ) ^ (n + 1) / (n : ℝ) : ℝ) : ℂ) * z ^ n by push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hzpow]
  ring

private noncomputable def xLogXSeriesTerm (θ r : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ m then
    (-1 : ℝ) ^ m * r ^ m *
      (1 / ((m : ℝ) * ((m : ℝ) - 1)) - r ^ 2 / ((m : ℝ) * ((m : ℝ) + 1))) / 2 *
      Real.cos (m * θ)
  else 0

private lemma abs_xLogXSeriesTerm_le (θ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    |xLogXSeriesTerm θ r m| ≤ if 2 ≤ m then 1 / ((m : ℝ) * ((m : ℝ) - 1)) else 0 := by
  simp only [xLogXSeriesTerm]
  split_ifs with hm
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hden1 : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith only [hm2]
    have hden2 : 0 < (m : ℝ) * ((m : ℝ) + 1) := by nlinarith only [hm2]
    have hdiff_nn : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) - r ^ 2 / ((m : ℝ) * ((m : ℝ) + 1)) := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
      have hle : r ^ 2 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
        rw [div_le_div_iff₀ hden2 hden1]; nlinarith only [hr2, hm2, hden1]
      linarith
    have hdiff_le : 1 / ((m : ℝ) * ((m : ℝ) - 1)) - r ^ 2 / ((m : ℝ) * ((m : ℝ) + 1)) ≤
        1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
      linarith [show 0 ≤ r ^ 2 / ((m : ℝ) * ((m : ℝ) + 1)) by positivity]
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hr0 m), abs_of_nonneg hdiff_nn,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrpow : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1
    have hcos1 : |Real.cos (m * θ)| ≤ 1 := Real.abs_cos_le_one _
    calc r ^ m * (1 / ((m : ℝ) * ((m : ℝ) - 1)) - r ^ 2 / ((m : ℝ) * ((m : ℝ) + 1))) / 2 *
          |Real.cos (m * θ)|
        ≤ 1 * (1 / ((m : ℝ) * ((m : ℝ) - 1))) / 2 * 1 := by gcongr
      _ ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by linarith
  · simp

private lemma xLogX_series_r (θ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) *
      Real.log ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) =
    (r ^ 2 / 2 - (1 + r ^ 2) / 2 * Real.log 2) +
      (r / 2 + r ^ 3 / 4 - r * Real.log 2) * Real.cos θ +
      ∑' m : ℕ, xLogXSeriesTerm θ r m := by
  set D : ℝ := 1 + 2 * r * Real.cos θ + r ^ 2
  have hD_pos : 0 < D := by
    have : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith [sq_nonneg (1 - r)]
  have hlogD : Real.log (D / 4) = Real.log D - 2 * Real.log 2 := by
    rw [Real.log_div hD_pos.ne' (by norm_num : (4 : ℝ) ≠ 0),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  rw [hlogD]
  have hbase := hasSum_real_log_cos hr0.le hr1 θ
  let f : ℕ → ℝ := fun n => (-1 : ℝ) ^ (n + 1) * r ^ n * Real.cos (n * θ) / n
  have hf0 : f 0 = 0 := by simp [f]
  have hmul1 : HasSum (fun n => ((1 + r ^ 2) / 2) * f n)
      (((1 + r ^ 2) / 2) * ((1 / 2) * Real.log D)) := hbase.mul_left _
  have hmul2 : HasSum (fun n => (r * Real.cos θ) * f n)
      ((r * Real.cos θ) * ((1 / 2) * Real.log D)) := hbase.mul_left _
  have hcomb := hmul1.add hmul2
  have hcomb_val : ((1 + r ^ 2) / 2) * ((1 / 2) * Real.log D) +
      (r * Real.cos θ) * ((1 / 2) * Real.log D) = (D / 4) * Real.log D := by
    simp only [D]; ring
  rw [hcomb_val] at hcomb
  have hcos_prod : ∀ n : ℕ, 1 ≤ n →
      (r * Real.cos θ) * f n =
        (-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / (2 * (n : ℝ)) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) +
        (-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / (2 * (n : ℝ)) * Real.cos (((n - 1 : ℕ) : ℝ) * θ) := by
    intro n hn
    simp only [f]
    have h1 : Real.cos θ * Real.cos ((n : ℝ) * θ) =
        (Real.cos (((n + 1 : ℕ) : ℝ) * θ) + Real.cos (((n - 1 : ℕ) : ℝ) * θ)) / 2 := by
      have hsum := Real.cos_add ((n : ℝ) * θ) θ
      have hsub := Real.cos_sub ((n : ℝ) * θ) θ
      have hadd_eq : (n : ℝ) * θ + θ = ((n + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      have hsub_eq : (n : ℝ) * θ - θ = ((n - 1 : ℕ) : ℝ) * θ := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      rw [hadd_eq] at hsum; rw [hsub_eq] at hsub; linarith
    rw [show r * Real.cos θ * ((-1 : ℝ) ^ (n + 1) * r ^ n * Real.cos ((n : ℝ) * θ) / (n : ℝ)) =
      (-1 : ℝ) ^ (n + 1) * (r ^ n * r) / (n : ℝ) * (Real.cos θ * Real.cos ((n : ℝ) * θ)) by ring,
      h1, ← pow_succ]; ring
  let u_part : ℕ → ℝ := fun n =>
    if 1 ≤ n then (-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / (2 * (n : ℝ)) *
      Real.cos (((n + 1 : ℕ) : ℝ) * θ) else 0
  let v_part : ℕ → ℝ := fun n =>
    if 1 ≤ n then (-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / (2 * (n : ℝ)) *
      Real.cos (((n - 1 : ℕ) : ℝ) * θ) else 0
  have hgeom : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0.le hr1
  have hu_summ : Summable u_part := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => r ^ n) hgeom fun n => ?_
    simp only [u_part, Real.norm_eq_abs]
    split_ifs with hn
    · rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hr0 _), abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
      have h1 : r ^ (n + 1) / (2 * (n : ℝ)) ≤ r ^ n := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ)), pow_succ]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [pow_pos hr0 n]
      calc r ^ (n + 1) / (2 * (n : ℝ)) * |Real.cos (((n + 1 : ℕ) : ℝ) * θ)|
          ≤ r ^ (n + 1) / (2 * (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ ≤ r ^ n := by linarith
    · simp [pow_nonneg hr0.le]
  have hv_summ : Summable v_part := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => r ^ n) hgeom fun n => ?_
    simp only [v_part, Real.norm_eq_abs]
    split_ifs with hn
    · rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hr0 _), abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
      have h1 : r ^ (n + 1) / (2 * (n : ℝ)) ≤ r ^ n := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ)), pow_succ]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [pow_pos hr0 n]
      calc r ^ (n + 1) / (2 * (n : ℝ)) * |Real.cos (((n - 1 : ℕ) : ℝ) * θ)|
          ≤ r ^ (n + 1) / (2 * (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ ≤ r ^ n := by linarith
    · simp [pow_nonneg hr0.le]
  have hmul2_eq : ∑' n, (r * Real.cos θ) * f n = (∑' n, u_part n) + ∑' n, v_part n := by
    rw [← hu_summ.tsum_add hv_summ]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, u_part, v_part]
    · have hn1 : 1 ≤ n := by omega
      simp only [u_part, v_part, hn1, ↓reduceIte]
      exact hcos_prod n hn1
  have ha1_summ : Summable fun m : ℕ => if 2 ≤ m then ((1 + r ^ 2) / 2) * f m else 0 :=
    (hmul1.summable.abs).of_norm_bounded fun m => by
      rw [Real.norm_eq_abs]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
  have ha2_summ : Summable fun m : ℕ => if 2 ≤ m then u_part (m - 1) else 0 := by
    rw [← summable_nat_add_iff 1]
    refine (hu_summ.abs).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs]
    by_cases hn : 2 ≤ n + 1
    · simp [hn]
    · simp [hn]
  have ha3_summ : Summable fun m : ℕ => if 2 ≤ m then v_part (m + 1) else 0 := by
    refine (((summable_nat_add_iff 1).mpr hv_summ).abs).of_norm_bounded fun m => ?_
    rw [Real.norm_eq_abs]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hu_shift : ∑' n, u_part n = ∑' m : ℕ, if 2 ≤ m then u_part (m - 1) else 0 := by
    rw [ha2_summ.tsum_eq_zero_add]
    simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u_part]
    · simp [show 2 ≤ n + 1 by omega]
  have hv_shift : ∑' n, v_part n = v_part 1 + v_part 2 +
      ∑' m : ℕ, if 2 ≤ m then v_part (m + 1) else 0 := by
    have h0 : v_part 0 = 0 := by simp [v_part]
    rw [hv_summ.tsum_eq_zero_add, h0, zero_add]
    have h1 : Summable fun n => v_part (n + 1) := (summable_nat_add_iff 1).mpr hv_summ
    rw [h1.tsum_eq_zero_add]
    have h2 : Summable fun n => v_part (n + 2) := (summable_nat_add_iff 2).mpr hv_summ
    rw [h2.tsum_eq_zero_add, ← add_assoc]
    congr 1
    rw [ha3_summ.tsum_eq_zero_add]
    simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add]
    have ha3' : Summable fun n : ℕ => if 2 ≤ n + 1 then v_part (n + 2) else 0 :=
      (summable_nat_add_iff 1).mpr ha3_summ
    rw [ha3'.tsum_eq_zero_add]
    simp only [show ¬ (2 ≤ 0 + 1) by omega, ↓reduceIte, zero_add]
    refine tsum_congr fun n => ?_
    simp [show 2 ≤ n + 2 by omega, add_assoc]
  have hf_split : ∑' n, ((1 + r ^ 2) / 2) * f n =
      ((1 + r ^ 2) / 2) * f 1 + ∑' m : ℕ, if 2 ≤ m then ((1 + r ^ 2) / 2) * f m else 0 := by
    have hs : Summable fun n => ((1 + r ^ 2) / 2) * f n := hmul1.summable
    rw [hs.tsum_eq_zero_add, hf0, mul_zero, zero_add]
    have hs1 : Summable fun n => ((1 + r ^ 2) / 2) * f (n + 1) := (summable_nat_add_iff 1).mpr hs
    rw [hs1.tsum_eq_zero_add]
    congr 1
    rw [ha1_summ.tsum_eq_zero_add]
    simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add]
    have ha1' : Summable fun n : ℕ => if 2 ≤ n + 1 then ((1 + r ^ 2) / 2) * f (n + 1) else 0 :=
      (summable_nat_add_iff 1).mpr ha1_summ
    rw [ha1'.tsum_eq_zero_add]
    simp only [show ¬ (2 ≤ 0 + 1) by omega, ↓reduceIte, zero_add]
    refine tsum_congr fun n => ?_
    simp [show 2 ≤ n + 2 by omega]
  have htsum_eq :
      (∑' m : ℕ, if 2 ≤ m then ((1 + r ^ 2) / 2) * f m else 0) +
      (∑' m : ℕ, if 2 ≤ m then u_part (m - 1) else 0) +
      (∑' m : ℕ, if 2 ≤ m then v_part (m + 1) else 0) = ∑' m : ℕ, xLogXSeriesTerm θ r m := by
    rw [← ha1_summ.tsum_add ha2_summ, ← (ha1_summ.add ha2_summ).tsum_add ha3_summ]
    refine tsum_congr fun m => ?_
    simp only [xLogXSeriesTerm]
    split_ifs with hm
    · have hm1 : 1 ≤ m - 1 := by omega
      have hm1' : 1 ≤ m + 1 := by omega
      have hmsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hmadd : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      have hmsub_add : m - 1 + 1 = m := by omega
      have hmadd_sub : m + 1 - 1 = m := by omega
      simp only [f, u_part, v_part, hm1, hm1', ↓reduceIte, hmsub_add, hmadd_sub, hmsub, hmadd]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hms0 : (m : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hma0 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hpow1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
      have hpow2 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_succ, pow_succ]; ring
      rw [hpow1, show m + 1 + 1 = m + 2 by omega, hpow2, pow_add]
      field_simp [hm0, hms0, hma0]; ring
    · simp
  have hDlogD : (D / 4) * Real.log D =
      (((1 + r ^ 2) / 2) * f 1 + v_part 1 + v_part 2) + ∑' m : ℕ, xLogXSeriesTerm θ r m := by
    rw [← hcomb.tsum_eq, hmul1.summable.tsum_add hmul2.summable, hmul2_eq, hf_split, hu_shift,
      hv_shift, ← htsum_eq]
    ring
  have hlow : ((1 + r ^ 2) / 2) * f 1 + v_part 1 + v_part 2 =
      r ^ 2 / 2 + (r / 2 + r ^ 3 / 4) * Real.cos θ := by
    simp [f, v_part]; ring
  rw [mul_sub, hDlogD, hlow]
  simp only [D]; ring

/-- Uniform Chebyshev approximation of `u * Real.log u` on `[0, 1]`:
for every `L ≥ 1` and `u ∈ [0, 1]`, `|u * Real.log u - (xLogXPoly L).eval u| ≤ 1 / (2 * L²)`. -/
theorem abs_xLogX_sub_eval_le {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u * Real.log u - (xLogXPoly L).eval u| ≤ 1 / (2 * (L : ℝ) ^ 2) := by
  set θ : ℝ := Real.arccos (2 * u - 1)
  have hcos : Real.cos θ = 2 * u - 1 := Real.cos_arccos (by linarith) (by linarith)
  have hu_eq : u = (1 + Real.cos θ) / 2 := by linarith
  have hpoly_eval : (xLogXPoly L).eval u =
      (1 / 2 - Real.log 2) + (3 / 4 - Real.log 2) * Real.cos θ +
      ∑ m ∈ Finset.Icc 2 L, ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ) := by
    unfold xLogXPoly
    have hsum_eval :
        (∑ m ∈ Finset.Icc 2 L,
          (((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) •
            (T ℝ m).comp (2 * Polynomial.X - 1))).eval u =
        ∑ m ∈ Finset.Icc 2 L,
          (((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) •
            (T ℝ m).comp (2 * Polynomial.X - 1)).eval u :=
      map_sum (Polynomial.evalRingHom u) _ (Finset.Icc 2 L)
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, hsum_eval]
    have hterm : ∀ m : ℕ, ((T ℝ m).comp (2 * Polynomial.X - 1)).eval u =
        Real.cos ((m : ℝ) * θ) := fun m => by
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, ← hcos, T_real_cos]
      simp
    simp only [Polynomial.eval_smul, smul_eq_mul, hterm]
    rw [show (T ℝ 1) = (T ℝ ((1 : ℕ) : ℤ)) from rfl, hterm 1, Nat.cast_one, one_mul]
  let a : ℝ → ℕ → ℝ := xLogXSeriesTerm θ
  have ha_bound : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ m : ℕ,
      |a r m| ≤ if 2 ≤ m then 1 / ((m : ℝ) * ((m : ℝ) - 1)) else 0 := fun r hr0 hr1 m =>
    abs_xLogXSeriesTerm_le θ hr0 hr1 m
  have ha_summ : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → Summable (a r) := fun r hr0 hr1 =>
    summable_inv_mul_sub_one.of_norm_bounded fun m => by
      simpa [Real.norm_eq_abs] using ha_bound r hr0 hr1 m
  have hseries_r : ∀ r : ℝ, 0 < r → r < 1 →
      ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) *
        Real.log ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) =
      (r ^ 2 / 2 - (1 + r ^ 2) / 2 * Real.log 2) +
        (r / 2 + r ^ 3 / 4 - r * Real.log 2) * Real.cos θ + ∑' m : ℕ, a r m :=
    fun r hr0 hr1 => xLogX_series_r θ hr0 hr1
  -- Now prove `|u * Real.log u - (xLogXPoly L).eval u| ≤ 1 / (2 * L²) + δ` for every `δ > 0`.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set M : ℕ := max (max L 2) (Nat.ceil (2 / δ) + 1)
  have hML : L ≤ M := le_trans (le_max_left L 2) (le_max_left _ _)
  have hM2 : 2 ≤ M := le_trans (le_max_right L 2) (le_max_left _ _)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hinvM_lt : 1 / (M : ℝ) < δ / 2 := by
    have hceil : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast le_max_right (max L 2) (Nat.ceil (2 / δ) + 1)
    rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 / δ < (M : ℝ) := by linarith
    have := (div_lt_iff₀ hδ).mp h2
    linarith
  have htail_r : ∀ r : ℝ, 0 < r → r < 1 →
      |(∑' m : ℕ, a r m) - ∑ m ∈ Finset.Icc 2 M, a r m| ≤ 1 / (M : ℝ) := by
    intro r hr0 hr1
    have hsplit : ∑' m : ℕ, a r m =
        (∑ m ∈ Finset.range (M + 1), a r m) + ∑' n : ℕ, a r (n + (M + 1)) :=
      ((ha_summ r hr0.le hr1.le).sum_add_tsum_nat_add (M + 1)).symm
    have hrange_eq : ∑ m ∈ Finset.range (M + 1), a r m = ∑ m ∈ Finset.Icc 2 M, a r m := by
      symm
      refine Finset.sum_subset (fun m hm => by
        rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega) fun m hm hnot => ?_
      rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
      have hm_lt : ¬ (2 ≤ m) := by omega
      simp [a, xLogXSeriesTerm, hm_lt]
    rw [hsplit, hrange_eq, add_sub_cancel_left]
    have htsum_abs : |∑' n : ℕ, a r (n + (M + 1))| ≤
        ∑' n : ℕ, (1 : ℝ) / (((n + (M + 1) : ℕ) : ℝ) * (((n + (M + 1) : ℕ) : ℝ) - 1)) := by
      have hs_tail : Summable fun n : ℕ =>
          (1 : ℝ) / (((n + (M + 1) : ℕ) : ℝ) * (((n + (M + 1) : ℕ) : ℝ) - 1)) := by
        have h := (summable_nat_add_iff (M + 1)).mpr summable_inv_mul_sub_one
        refine h.congr fun n => ?_
        simp [show 2 ≤ n + (M + 1) by omega]
      have hnorm := norm_tsum_le_tsum_norm (((summable_nat_add_iff (M + 1)).mpr
        (ha_summ r hr0.le hr1.le)).norm)
      simp only [Real.norm_eq_abs] at hnorm
      refine hnorm.trans (Summable.tsum_le_tsum (fun n => ?_)
        (((summable_nat_add_iff (M + 1)).mpr (ha_summ r hr0.le hr1.le)).abs) hs_tail)
      have hb := ha_bound r hr0.le hr1.le (n + (M + 1))
      simpa [show 2 ≤ n + (M + 1) by omega] using hb
    refine htsum_abs.trans ?_
    have htele_sum : ∑' n : ℕ,
        (1 : ℝ) / (((n + (M + 1) : ℕ) : ℝ) * (((n + (M + 1) : ℕ) : ℝ) - 1)) ≤ 1 / (M : ℝ) := by
      have hs_tail : Summable fun n : ℕ =>
          (1 : ℝ) / (((n + (M + 1) : ℕ) : ℝ) * (((n + (M + 1) : ℕ) : ℝ) - 1)) := by
        have h := (summable_nat_add_iff (M + 1)).mpr summable_inv_mul_sub_one
        refine h.congr fun n => ?_
        simp [show 2 ≤ n + (M + 1) by omega]
      refine hs_tail.tsum_le_of_sum_range_le fun K => ?_
      have hsum_eq : ∑ n ∈ Finset.range K,
          (1 : ℝ) / (((n + (M + 1) : ℕ) : ℝ) * (((n + (M + 1) : ℕ) : ℝ) - 1)) =
          1 / (M : ℝ) - 1 / ((M + K : ℕ) : ℝ) := by
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : ((M + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h2 : ((M + (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h3 : (((k + (M + 1) : ℕ) : ℝ)) = ((M + (k + 1) : ℕ) : ℝ) := by push_cast; ring
          have h4 : (((M + (k + 1) : ℕ) : ℝ) - 1) = ((M + k : ℕ) : ℝ) := by push_cast; ring
          rw [h3, h4]
          field_simp [h1, h2]; push_cast; ring
      rw [hsum_eq]
      linarith [show (0 : ℝ) ≤ 1 / ((M + K : ℕ) : ℝ) by positivity]
    exact htele_sum
  let g : ℝ → ℝ := fun r =>
    ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) * Real.log ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) -
    ((r ^ 2 / 2 - (1 + r ^ 2) / 2 * Real.log 2) +
      (r / 2 + r ^ 3 / 4 - r * Real.log 2) * Real.cos θ +
      ∑ m ∈ Finset.Icc 2 M, a r m)
  have hg_cont : Continuous g := by
    unfold g
    have hq : Continuous fun r : ℝ => (1 + 2 * r * Real.cos θ + r ^ 2) / 4 := by fun_prop
    have hlog : Continuous fun r : ℝ =>
        ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) * Real.log ((1 + 2 * r * Real.cos θ + r ^ 2) / 4) :=
      Real.continuous_mul_log.comp hq
    have hsum : Continuous fun r : ℝ => ∑ m ∈ Finset.Icc 2 M, a r m := by
      have hterm_cont : ∀ m : ℕ, Continuous fun r : ℝ => a r m := fun m => by
        simp only [a, xLogXSeriesTerm]; split_ifs <;> fun_prop
      have hgen : ∀ s : Finset ℕ, Continuous fun r : ℝ => ∑ m ∈ s, a r m := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert k s hk ih =>
          have heq : (fun r : ℝ => ∑ m ∈ insert k s, a r m) =
              fun r => a r k + ∑ m ∈ s, a r m := funext fun r => Finset.sum_insert hk
          rw [heq]; exact (hterm_cont k).add ih
      exact hgen (Finset.Icc 2 M)
    fun_prop
  have hg1 : g 1 = u * Real.log u -
      ((1 / 2 - Real.log 2) + (3 / 4 - Real.log 2) * Real.cos θ +
        ∑ m ∈ Finset.Icc 2 M, ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 -
          1))) * Real.cos (m * θ)) := by
    simp only [g]
    have hq1 : (1 + 2 * 1 * Real.cos θ + 1 ^ 2) / 4 = u := by linarith
    rw [hq1]
    have hlow1 : (1 ^ 2 / 2 - (1 + 1 ^ 2) / 2 * Real.log 2) +
        (1 / 2 + 1 ^ 3 / 4 - 1 * Real.log 2) * Real.cos θ =
        (1 / 2 - Real.log 2) + (3 / 4 - Real.log 2) * Real.cos θ := by ring
    rw [hlow1]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp only [a, xLogXSeriesTerm, hm.1, ↓reduceIte, one_pow, mul_one]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hms : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      linarith
    have hma : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (m : ℝ) ^ 2 - 1 = ((m : ℝ) - 1) * ((m : ℝ) + 1) := by ring
    rw [hfac]; field_simp [hm0, hms, hma]; ring
  have hcont_at := (Metric.continuousAt_iff.mp (hg_cont.continuousAt (x :=
    1))) (δ / 2) (by linarith)
  obtain ⟨η, hη_pos, hη⟩ := hcont_at
  set r : ℝ := max (1 / 2) (1 - η / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hdist_r : dist r 1 < η := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - η / 2 ≤ r := le_max_right _ _
    linarith
  have hgr_close : |g r - g 1| < δ / 2 := by
    simpa [Real.dist_eq] using hη hdist_r
  have hgr_eq : g r = (∑' m : ℕ, a r m) - ∑ m ∈ Finset.Icc 2 M, a r m := by
    simp only [g, hseries_r r hr0 hr1]; ring
  have hg1_bound : |g 1| ≤ δ := by
    have htri : |g 1| ≤ |g r - g 1| + |g r| := by
      have h1 := abs_add_le (g 1 - g r) (g r)
      rw [sub_add_cancel, abs_sub_comm (g 1) (g r)] at h1
      exact h1
    have hgr_le : |g r| ≤ 1 / (M : ℝ) := by rw [hgr_eq]; exact htail_r r hr0 hr1
    linarith only [htri, hgr_close, hgr_le, hinvM_lt]
  have hsum_split :
      ∑ m ∈ Finset.Icc 2 M, ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ) =
      (∑ m ∈ Finset.Icc 2 L, ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ)) +
      ∑ m ∈ Finset.Icc (L + 1) M,
        ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ) := by
    have hunion : Finset.Icc 2 M = Finset.Icc 2 L ∪ Finset.Icc (L + 1) M := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 2 L) (Finset.Icc (L + 1) M) := by
      rw [Finset.disjoint_left]
      intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hdiff_eq : u * Real.log u - (xLogXPoly L).eval u =
      g 1 + ∑ m ∈ Finset.Icc (L + 1) M,
        ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ) := by
    rw [hg1, hpoly_eval, hsum_split]; ring
  have hmid_bound :
      |∑ m ∈ Finset.Icc (L + 1) M,
        ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ)| ≤
      1 / (2 * (L : ℝ) ^ 2) := by
    calc |∑ m ∈ Finset.Icc (L + 1) M,
            ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ)|
        ≤ ∑ m ∈ Finset.Icc (L + 1) M,
            |((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos (m * θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc (L + 1) M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          have hden : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by nlinarith only [hm2]
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden]
          calc 1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) * |Real.cos (m * θ)|
              ≤ 1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ = 1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := mul_one _
      _ = (∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) -
            ∑ m ∈ Finset.Icc 2 L, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
          have hunion : Finset.Icc 2 M = Finset.Icc 2 L ∪ Finset.Icc (L + 1) M := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc 2 L) (Finset.Icc (L + 1) M) := by
            rw [Finset.disjoint_left]
            intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
          rw [hunion, Finset.sum_union hdisj]; ring
      _ = 1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) - 1 / (2 * (M : ℝ) * ((M : ℝ) + 1)) := by
          rw [sum_Icc_inv_mul_sq_sub_one M (by omega), sum_Icc_inv_mul_sq_sub_one L hL]; ring
      _ ≤ 1 / (2 * (L : ℝ) ^ 2) := by
          have h1 : 1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) ≤ 1 / (2 * (L : ℝ) ^ 2) := by
            have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hLpos]
          linarith [show (0 : ℝ) ≤ 1 / (2 * (M : ℝ) * ((M : ℝ) + 1)) by positivity]
  rw [hdiff_eq]
  exact (abs_add_le _ _).trans (by linarith only [hg1_bound, hmid_bound])

/-- Exact cosine evaluation of `xLogXPoly L` at `u = (1 - cos φ) / 2`. -/
theorem xLogXPoly_eval_half_one_sub_cos (L : ℕ) (φ : ℝ) :
    (xLogXPoly L).eval ((1 - Real.cos φ) / 2) =
      (1 / 2 - Real.log 2) + (-(3 / 4 - Real.log 2)) * Real.cos φ +
      ∑ m ∈ Finset.Icc 2 L,
        (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos ((m : ℝ) * φ) := by
  unfold xLogXPoly
  have hsum_eval :
      (∑ m ∈ Finset.Icc 2 L,
        (((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) •
          (T ℝ m).comp (2 * Polynomial.X - 1))).eval ((1 - Real.cos φ) / 2) =
      ∑ m ∈ Finset.Icc 2 L,
        (((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) •
          (T ℝ m).comp (2 * Polynomial.X - 1)).eval ((1 - Real.cos φ) / 2) :=
    map_sum (Polynomial.evalRingHom ((1 - Real.cos φ) / 2)) _ (Finset.Icc 2 L)
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, hsum_eval]
  have h2x : 2 * ((1 - Real.cos φ) / 2) - 1 = Real.cos (φ + Real.pi) := by
    rw [Real.cos_add_pi]; ring
  have hT : ∀ m : ℕ, ((T ℝ m).comp (2 * Polynomial.X - 1)).eval ((1 - Real.cos φ) / 2) =
      (-1 : ℝ) ^ m * Real.cos ((m : ℝ) * φ) := fun m => by
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one, h2x, T_real_cos]
    simp only [Int.cast_natCast, mul_add]
    rw [Real.cos_add_nat_mul_pi]
  have hT1 : ((T ℝ 1).comp (2 * Polynomial.X - 1)).eval ((1 - Real.cos φ) / 2) = -Real.cos φ := by
    have := hT 1; simpa using this
  simp only [Polynomial.eval_smul, smul_eq_mul, hT1]
  have hterm : ∀ m ∈ Finset.Icc 2 L,
      ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) *
          ((T ℝ m).comp (2 * Polynomial.X - 1)).eval ((1 - Real.cos φ) / 2) =
        (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos ((m : ℝ) * φ) := fun m _ => by
    rw [hT m]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc ((-1 : ℝ) ^ m / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) *
          ((-1 : ℝ) ^ m * Real.cos ((m : ℝ) * φ))
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) *
            Real.cos ((m : ℝ) * φ) := by ring
      _ = (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) * Real.cos ((m : ℝ) * φ) := by rw [hsq]
  rw [Finset.sum_congr rfl hterm]; ring

end

end Papers.arxiv_2403_09033
