module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Discrepancy
import Papers.arxiv_2412_06552.LinearZMod2
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Sparse Function Discrepancy Lower Bound (`claim:random_f_disc`)

Formalization of the random sparse Boolean function distribution `Ber(2^{-0.9 n})`, elementary MGF
concentration bounds, and the high-probability discrepancy lower bound `disc(f) ≥ 0.01 n`
(`claim:random_f_disc`) in Section 7 of `arXiv:2412.06552`.

## Main definitions

* `bernoulliBool`, `randFunProb`, `randBoolFunDist`: the random sparse function distribution
  `Ber(2^{-0.9 n})`.

## Main results

* `random_f_disc`: `Pr[disc(f) < 0.01 n] ≤ exp(-2^{0.03 n})` for `n ≥ 500`
  (`claim:random_f_disc`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section RandomSeparation

/-! ### Random Sparse Boolean Function Distribution and Elementary MGF Bounds -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `q ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliBool (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then (q : ℝ≥0∞) else ((1 - q : ℝ≥0) : ℝ≥0∞)) (by
    rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
      Finset.sum_pair (by decide : false ≠ true)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast tsub_add_cancel_of_le hq)

theorem bernoulliBool_true_toReal (q : ℝ≥0) (hq : q ≤ 1) :
    (bernoulliBool q hq true).toReal = (q : ℝ) := by
  simp [bernoulliBool]

theorem bernoulliBool_false_toReal (q : ℝ≥0) (hq : q ≤ 1) :
    (bernoulliBool q hq false).toReal = 1 - (q : ℝ) := by
  simp only [bernoulliBool, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.coe_toReal, NNReal.coe_sub hq, NNReal.coe_one]

/-- Sparse Bernoulli probability `2^{-0.9 n} ∈ [0, 1]` for `claim:random_f_disc` and
`claim:random_f_dprod`. -/
@[expose] noncomputable def randFunProb (n : ℕ) : ℝ≥0 :=
  ⟨(2 : ℝ) ^ (-(9 / 10 : ℝ) * (n : ℝ)), by positivity⟩

theorem randFunProb_le_one (n : ℕ) : randFunProb n ≤ 1 := by
  change (2 : ℝ) ^ (-(9 / 10 : ℝ) * (n : ℝ)) ≤ 1
  calc
    (2 : ℝ) ^ (-(9 / 10 : ℝ) * (n : ℝ))
      ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg n))
    _ = 1 := Real.rpow_zero 2

/-- Distribution over random Boolean functions `f : (Fin n → ZMod 2) → Bool` with
`f(x) ~ Ber(2^{-0.9 n})` independently for all `x`. -/
@[expose] noncomputable def randBoolFunDist (n : ℕ) : PMF ((Fin n → ZMod 2) → Bool) :=
  PMF.pi fun _ : Fin n → ZMod 2 => bernoulliBool (randFunProb n) (randFunProb_le_one n)

theorem randBoolFunDist_apply (n : ℕ) (f : (Fin n → ZMod 2) → Bool) :
    randBoolFunDist n f =
      ∏ x : Fin n → ZMod 2, bernoulliBool (randFunProb n) (randFunProb_le_one n) (f x) :=
  PMF.pi_apply _ f

theorem exp_le_one_add_add_two_sq {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hprod : Real.exp u * (1 - u) ≤ 1 := by
    calc
      Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 + u + 2 * u ^ 2) * (1 - u) := by
    nlinarith [sq_nonneg u]
  nlinarith

theorem exp_neg_le_one_sub_add_sq {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 := by
  have hlb : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at this
    norm_num at this
    linarith
  have hprod : Real.exp (-u) * (1 + u + u ^ 2 / 2) ≤ 1 := by
    calc
      Real.exp (-u) * (1 + u + u ^ 2 / 2) ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_left hlb (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 - u + u ^ 2) * (1 + u + u ^ 2 / 2) := by
    nlinarith [sq_nonneg u]
  have hpos : 0 < 1 + u + u ^ 2 / 2 := by positivity
  nlinarith

/-- Weighted Chernoff/MGF upper tail bound for `randBoolFunDist n`. -/
theorem randBoolFunDist_weighted_upper_tail (n : ℕ)
    (w : (Fin n → ZMod 2) → ℝ) {M W t lam : ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M) (hM : 0 < M)
    (hW : ∑ x : Fin n → ZMod 2, w x ≤ W) (hlam : 0 < lam) :
    (∑ f : (Fin n → ZMod 2) → Bool,
        if t ≤ ∑ x : Fin n → ZMod 2, w x * (if f x then (1 : ℝ) else 0) then
          (randBoolFunDist n f).toReal
        else 0) ≤
      Real.exp (-(lam * t / M) + (randFunProb n : ℝ) * (Real.exp lam - 1) * W / M) := by
  classical
  set q : ℝ := (randFunProb n : ℝ)
  have hq0 : 0 ≤ q := (randFunProb n).coe_nonneg
  have hpt : ∀ f : (Fin n → ZMod 2) → Bool,
      (if t ≤ ∑ x, w x * (if f x then (1 : ℝ) else 0) then (randBoolFunDist n f).toReal else 0) ≤
        (randBoolFunDist n f).toReal * Real.exp (-(lam * t / M)) *
          ∏ x : Fin n → ZMod 2, Real.exp ((lam / M) * (w x * if f x then (1 : ℝ) else 0)) := by
    intro f
    by_cases h : t ≤ ∑ x, w x * (if f x then (1 : ℝ) else 0)
    · simp only [h, ↓reduceIte]
      rw [← Real.exp_sum, ← Finset.mul_sum, mul_assoc, ← Real.exp_add]
      have harg : 0 ≤ -(lam * t / M) + lam / M * ∑ x, w x * (if f x then (1 : ℝ) else 0) := by
        have h1 : lam / M * t ≤ lam / M * ∑ x, w x * (if f x then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        have h2 : lam * t / M = lam / M * t := by ring
        linarith
      have hexp1 : 1 ≤ Real.exp (-(lam * t / M) + lam / M * ∑ x, w x * (if f x then 1 else 0)) :=
        Real.one_le_exp harg
      nlinarith [ENNReal.toReal_nonneg (a := randBoolFunDist n f)]
    · simp only [h, ↓reduceIte]
      refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) ?_
      exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hmgf :
      (∑ f : (Fin n → ZMod 2) → Bool,
          (randBoolFunDist n f).toReal *
            ∏ x : Fin n → ZMod 2, Real.exp ((lam / M) * (w x * if f x then (1 : ℝ) else 0))) =
        ∏ x : Fin n → ZMod 2, ((1 - q) + q * Real.exp (lam * (w x / M))) := by
    have hfac : ∀ f : (Fin n → ZMod 2) → Bool,
        (randBoolFunDist n f).toReal *
            ∏ x, Real.exp ((lam / M) * (w x * if f x then (1 : ℝ) else 0)) =
          ∏ x, (bernoulliBool (randFunProb n) (randFunProb_le_one n) (f x)).toReal *
            Real.exp ((lam / M) * (w x * if f x then (1 : ℝ) else 0)) := fun f => by
      simp only [randBoolFunDist, PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (x : Fin n → ZMod 2) (b : Bool) =>
      (bernoulliBool (randFunProb n) (randFunProb_le_one n) b).toReal *
        Real.exp ((lam / M) * (w x * if b then (1 : ℝ) else 0)))]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
      Finset.sum_pair (by decide : false ≠ true)]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero, mul_one,
      bernoulliBool_false_toReal, bernoulliBool_true_toReal]
    congr 2; congr 1; ring
  have hconv : ∀ x : Fin n → ZMod 2,
      (1 - q) + q * Real.exp (lam * (w x / M)) ≤ Real.exp (q * (Real.exp lam - 1) * (w x / M)) := by
    intro x
    set u : ℝ := w x / M
    have hu0 : 0 ≤ u := div_nonneg (hw0 x) hM.le
    have hu1 : u ≤ 1 := (div_le_one hM).mpr (hwM x)
    have hle_c : Real.exp (lam * u) ≤ (1 - u) * Real.exp 0 + u * Real.exp lam := by
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
        (show 0 ≤ 1 - u by linarith) hu0 (by linarith)
      simpa [smul_eq_mul, mul_comm] using hc
    rw [Real.exp_zero, mul_one] at hle_c
    have hlin : (1 - q) + q * Real.exp (lam * u) ≤ 1 + q * (Real.exp lam - 1) * u := by
      nlinarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (q * (Real.exp lam - 1) * u)])
  calc
    ∑ f, (if t ≤ ∑ x, w x * (if f x then (1 : ℝ) else 0) then (randBoolFunDist n f).toReal else 0)
      ≤ ∑ f, (randBoolFunDist n f).toReal * Real.exp (-(lam * t / M)) *
          ∏ x, Real.exp ((lam / M) * (w x * if f x then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun f _ => hpt f
    _ = Real.exp (-(lam * t / M)) *
          ∑ f, (randBoolFunDist n f).toReal *
            ∏ x, Real.exp ((lam / M) * (w x * if f x then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
    _ = Real.exp (-(lam * t / M)) *
          ∏ x, ((1 - q) + q * Real.exp (lam * (w x / M))) := by rw [hmgf]
    _ ≤ Real.exp (-(lam * t / M)) *
          ∏ x, Real.exp (q * (Real.exp lam - 1) * (w x / M)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hnn : ∀ x : Fin n → ZMod 2, 0 ≤ (1 - q) + q * Real.exp (lam * (w x / M)) := by
            intro x
            have hq1 : q ≤ 1 := randFunProb_le_one n
            have : 0 ≤ Real.exp (lam * (w x / M)) := (Real.exp_pos _).le
            nlinarith
          have hind : ∀ s : Finset (Fin n → ZMod 2),
              ∏ x ∈ s, ((1 - q) + q * Real.exp (lam * (w x / M))) ≤
                ∏ x ∈ s, Real.exp (q * (Real.exp lam - 1) * (w x / M)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hconv a) ih (Finset.prod_nonneg fun x _ => hnn x)
                (Real.exp_pos _).le
          exact hind Finset.univ
    _ = Real.exp (-(lam * t / M) + q * (Real.exp lam - 1) * (∑ x, w x) / M) := by
          rw [← Real.exp_sum, ← Real.exp_add]
          congr 1
          have hrew : ∑ x, q * (Real.exp lam - 1) * (w x / M) =
              q * (Real.exp lam - 1) * (∑ x, w x) / M := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew]
    _ ≤ Real.exp (-(lam * t / M) + q * (Real.exp lam - 1) * W / M) := by
          apply Real.exp_le_exp.mpr
          have he : 0 ≤ Real.exp lam - 1 := by linarith [Real.one_le_exp hlam.le]
          have hcoef : 0 ≤ q * (Real.exp lam - 1) / M := by positivity
          have h1 : q * (Real.exp lam - 1) * (∑ x, w x) / M =
              (q * (Real.exp lam - 1) / M) * ∑ x, w x := by ring
          have h2 : q * (Real.exp lam - 1) * W / M = (q * (Real.exp lam - 1) / M) * W := by ring
          rw [h1, h2]
          nlinarith

/-- Lower Chernoff/MGF tail bound on a subset `A` for `randBoolFunDist n`. -/
theorem randBoolFunDist_subset_lower_tail (n : ℕ)
    (A : Finset (Fin n → ZMod 2)) {t lam : ℝ} (hlam : 0 < lam) :
    (∑ f : (Fin n → ZMod 2) → Bool,
        if (∑ x ∈ A, if f x then (1 : ℝ) else 0) ≤ t then
          (randBoolFunDist n f).toReal
        else 0) ≤
      Real.exp (lam * t - (randFunProb n : ℝ) * (1 - Real.exp (-lam)) * (A.card : ℝ)) := by
  classical
  set q : ℝ := (randFunProb n : ℝ)
  have hq0 : 0 ≤ q := (randFunProb n).coe_nonneg
  have hq1 : q ≤ 1 := randFunProb_le_one n
  have hpt : ∀ f : (Fin n → ZMod 2) → Bool,
      (if (∑ x ∈ A, if f x then (1 : ℝ) else 0) ≤ t then (randBoolFunDist n f).toReal else 0) ≤
        (randBoolFunDist n f).toReal * Real.exp (lam * t) *
          ∏ x : Fin n → ZMod 2, Real.exp (-(lam * if x ∈ A ∧ f x = true then (1 : ℝ) else 0)) := by
    intro f
    by_cases h : (∑ x ∈ A, if f x then (1 : ℝ) else 0) ≤ t
    · simp only [h, ↓reduceIte]
      rw [← Real.exp_sum, mul_assoc, ← Real.exp_add]
      have hsum : (∑ x : Fin n → ZMod 2, -(lam * if x ∈ A ∧ f x = true then (1 : ℝ) else 0)) =
          -(lam * ∑ x ∈ A, if f x then (1 : ℝ) else 0) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        congr 2
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ A ∧ f x = true) =
            A.filter fun x => f x = true := by ext x; simp
        rw [hfilt, Finset.sum_filter]
      rw [hsum]
      have hexp1 : 1 ≤ Real.exp (lam * t + -(lam * ∑ x ∈ A, if f x then (1 : ℝ) else 0)) :=
        Real.one_le_exp (by nlinarith)
      nlinarith [ENNReal.toReal_nonneg (a := randBoolFunDist n f)]
    · simp only [h, ↓reduceIte]
      refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) ?_
      exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hmgf :
      (∑ f : (Fin n → ZMod 2) → Bool,
          (randBoolFunDist n f).toReal *
            ∏ x, Real.exp (-(lam * if x ∈ A ∧ f x = true then (1 : ℝ) else 0))) =
        ∏ x : Fin n → ZMod 2,
          if x ∈ A then (1 - q) + q * Real.exp (-lam) else 1 := by
    have hfac : ∀ f : (Fin n → ZMod 2) → Bool,
        (randBoolFunDist n f).toReal *
            ∏ x, Real.exp (-(lam * if x ∈ A ∧ f x = true then (1 : ℝ) else 0)) =
          ∏ x, (bernoulliBool (randFunProb n) (randFunProb_le_one n) (f x)).toReal *
            Real.exp (-(lam * if x ∈ A ∧ f x = true then (1 : ℝ) else 0)) := fun f => by
      simp only [randBoolFunDist, PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (x : Fin n → ZMod 2) (b : Bool) =>
      (bernoulliBool (randFunProb n) (randFunProb_le_one n) b).toReal *
        Real.exp (-(lam * if x ∈ A ∧ b = true then (1 : ℝ) else 0)))]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
      Finset.sum_pair (by decide : false ≠ true)]
    by_cases hxA : x ∈ A <;> simp [hxA, bernoulliBool_false_toReal, bernoulliBool_true_toReal, q]
  calc
    ∑ f, (if (∑ x ∈ A, if f x then (1 : ℝ) else 0) ≤ t then (randBoolFunDist n f).toReal else 0)
      ≤ Real.exp (lam * t) *
          ∑ f, (randBoolFunDist n f).toReal *
            ∏ x, Real.exp (-(lam * if x ∈ A ∧ f x = true then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun f _ => ?_
          linarith [hpt f]
    _ = Real.exp (lam * t) * ∏ x : Fin n → ZMod 2,
          if x ∈ A then (1 - q) + q * Real.exp (-lam) else 1 := by rw [hmgf]
    _ = Real.exp (lam * t) * ((1 - q) + q * Real.exp (-lam)) ^ A.card := by
          have hfilt : (Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ A) = A := by ext x; simp
          rw [← Finset.prod_filter, hfilt, Finset.prod_const]
    _ ≤ Real.exp (lam * t) * (Real.exp (-(q * (1 - Real.exp (-lam))))) ^ A.card := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine pow_le_pow_left₀ (by positivity) ?_ A.card
          have := Real.add_one_le_exp (-(q * (1 - Real.exp (-lam))))
          linarith
    _ = Real.exp (lam * t - q * (1 - Real.exp (-lam)) * (A.card : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-! ### High-Probability Discrepancy Lower Bound (`claim:random_f_disc`) -/

/-- Deterministic half of `claim:random_f_disc`: if every affine hyperplane `a ⬝ᵥ x = b` (`a ≠ 0`)
has `|N_1(H) - μ0| < δ μ0` with `μ0 = 2^{0.1 n - 1}` and `δ = 2^{-0.03 n}`, then
`disc(f) ≥ 0.01 n`. -/
private theorem disc_ge_of_good {n : ℕ} (hn : 500 ≤ n) (f : (Fin n → ZMod 2) → Bool)
    (hf : ∀ (a : Fin n → ZMod 2) (b : ZMod 2), a ≠ 0 →
      |(∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x = b),
          if f x then (1 : ℝ) else 0) - (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) - 1)| <
        (2 : ℝ) ^ (-(3 / 100 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) - 1)) :
    (1 / 100 : ℝ) * (n : ℝ) ≤ disc f := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set μ0 : ℝ := (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) - 1)
  set δ : ℝ := (2 : ℝ) ^ (-(3 / 100 : ℝ) * (n : ℝ))
  have hμ0_pos : 0 < μ0 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    have hexp : -(3 / 100 : ℝ) * (n : ℝ) ≤ -1 := by
      have hn500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn500]
    calc
      δ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
  set F1 : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => f x = true
  set F0 : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => f x = false
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]; intro x h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1; exact Bool.noConfusion e1
  have hunion : F0 ∪ F1 = Finset.univ := by
    ext x; simp only [F0, F1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f x <;> simp
  have hcard_sum : F0.card + F1.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  set a₀ : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have ha₀_ne : a₀ ≠ 0 := by intro h; have := congr_fun h ⟨0, by omega⟩; simp [a₀] at this
  have hF1_eq : (F1.card : ℝ) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a₀ x = 0),
        if f x then (1 : ℝ) else 0) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a₀ x = 1),
        if f x then (1 : ℝ) else 0) := by
    rw [← Finset.sum_union]
    · have hu : (Finset.univ.filter fun x : Fin n → ZMod 2 => dotProduct a₀ x = 0) ∪
          (Finset.univ.filter fun x : Fin n → ZMod 2 => dotProduct a₀ x = 1) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact zmod2_eq_zero_or_one _
      rw [hu, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [Finset.disjoint_left]; intro x h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact (by decide : (0 : ZMod 2) ≠ 1) e1
  have hF1_lo : 2 * (1 - δ) * μ0 < (F1.card : ℝ) := by
    have h0 := (abs_lt.mp (hf a₀ 0 ha₀_ne)).1
    have h1 := (abs_lt.mp (hf a₀ 1 ha₀_ne)).1
    linarith only [hF1_eq, h0, h1]
  have hF1_hi : (F1.card : ℝ) < 2 * (1 + δ) * μ0 := by
    have h0 := (abs_lt.mp (hf a₀ 0 ha₀_ne)).2
    have h1 := (abs_lt.mp (hf a₀ 1 ha₀_ne)).2
    linarith only [hF1_eq, h0, h1]
  have hF1_pos : (0 : ℝ) < (F1.card : ℝ) := by nlinarith only [hF1_lo, hδ_le_half, hμ0_pos]
  have h2μ0_le : 4 * μ0 ≤ (2 : ℝ) ^ n / 2 := by
    have h4 : (4 : ℝ) * μ0 = (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hrhs : (2 : ℝ) ^ n / 2 = (2 : ℝ) ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg_one,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
    rw [h4, hrhs]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hn500]
  have hF0_ge : (2 : ℝ) ^ n / 2 ≤ (F0.card : ℝ) := by
    have hsum_r : (F0.card : ℝ) + (F1.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard_sum
    nlinarith only [hsum_r, hF1_hi, hδ_le_half, hμ0_pos, h2μ0_le]
  have hF0_pos : (0 : ℝ) < (F0.card : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n / 2 := by positivity
    linarith only [hF0_ge, h2pos]
  let μf : PMF (Fin n → ZMod 2) :=
    PMF.ofFintype (fun x => ENNReal.ofReal (if f x then (2 * (F1.card : ℝ))⁻¹
      else (2 * (F0.card : ℝ))⁻¹)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity)]
      have hsum1 :
          (∑ x : Fin n → ZMod 2,
              if f x then (2 * (F1.card : ℝ))⁻¹ else (2 * (F0.card : ℝ))⁻¹) = 1 := by
        rw [← hunion, Finset.sum_union hdisj]
        have h0 : ∑ x ∈ F0, (if f x then (2 * (F1.card : ℝ))⁻¹ else (2 * (F0.card : ℝ))⁻¹) =
            1 / 2 := by
          have : ∀ x ∈ F0, (if f x then (2 * (F1.card : ℝ))⁻¹ else (2 * (F0.card : ℝ))⁻¹) =
              (2 * (F0.card : ℝ))⁻¹ := fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
          field_simp [hF0_pos.ne']
        have h1 : ∑ x ∈ F1, (if f x then (2 * (F1.card : ℝ))⁻¹ else (2 * (F0.card : ℝ))⁻¹) =
            1 / 2 := by
          have : ∀ x ∈ F1, (if f x then (2 * (F1.card : ℝ))⁻¹ else (2 * (F0.card : ℝ))⁻¹) =
              (2 * (F1.card : ℝ))⁻¹ := fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
          field_simp [hF1_pos.ne']
        linarith only [h0, h1]
      rw [hsum1, ENNReal.ofReal_one])
  have hcodim_bd : maxCodimOneBias f μf ≤ (2 : ℝ) ^ (-(1 / 100 : ℝ) * (n : ℝ) - 1) := by
    refine maxCodimOneBias_le_iff.mpr ?_
    rintro S ⟨a, b, ha, rfl⟩
    set H : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => dotProduct a x = b
    set Hc : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => dotProduct a x = b + 1
    have hdisjH : Disjoint H Hc := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1
      exact (by decide : (0 : ZMod 2) ≠ 1) (add_left_cancel ((add_zero b).trans e1))
    have hunionH : H ∪ Hc = Finset.univ := by
      ext x; simp only [H, Hc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases zmod2_eq_zero_or_one (dotProduct a x) with hx | hx <;>
        rcases zmod2_eq_zero_or_one b with hb | hb <;> rw [hx, hb] <;> decide
    have hH_card : H.card = 2 ^ (n - 1) := by
      have hex_a : ∃ i₀ : Fin n, a i₀ = 1 := by
        by_contra! hall
        apply ha; ext i
        exact (zmod2_eq_zero_or_one (a i)).resolve_right (hall i)
      obtain ⟨i₀, hi₀⟩ := hex_a
      have hbijH : H.card = Hc.card := by
        refine Finset.card_bij (fun x _ => x + Pi.single i₀ 1) ?_ ?_ ?_
        · intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [dotProduct_add, (Finset.mem_filter.mp hx).2, dotProduct_single, hi₀, mul_one]
        · intro x₁ _ x₂ _ h; exact add_right_cancel h
        · intro y hy
          refine ⟨y + Pi.single i₀ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [dotProduct_add, (Finset.mem_filter.mp hy).2, dotProduct_single, hi₀, mul_one,
              add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
          · rw [add_assoc, zmod2_add_self, add_zero]
      have htot : H.card + Hc.card = 2 ^ n := by
        rw [← Finset.card_union_of_disjoint hdisjH, hunionH, Finset.card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    set N1H : ℝ := ∑ x ∈ H, if f x then (1 : ℝ) else 0
    set N1Hc : ℝ := ∑ x ∈ Hc, if f x then (1 : ℝ) else 0
    have hN1H : |N1H - μ0| < δ * μ0 := hf a b ha
    have hN1Hc : |N1Hc - μ0| < δ * μ0 := hf a (b + 1) ha
    have hN1_sum : (F1.card : ℝ) = N1H + N1Hc := by
      rw [← Finset.sum_union hdisjH, hunionH, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    set N0H : ℝ := ∑ x ∈ H, if f x = false then (1 : ℝ) else 0
    have hN0H_eq : N0H = (2 : ℝ) ^ (n - 1) - N1H := by
      have hadd : N0H + N1H = (H.card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have : ∀ x ∈ H, ((if f x = false then (1 : ℝ) else 0) +
            (if f x then (1 : ℝ) else 0)) = 1 := fun x _ => by cases f x <;> simp
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hHc : (H.card : ℝ) = (2 : ℝ) ^ (n - 1) := by exact_mod_cast hH_card
      linarith only [hadd, hHc]
    have hbias_eq : bias f μf (ParityTree.parityHyperplane a b) =
        |N0H / (2 * (F0.card : ℝ)) - N1H / (2 * (F1.card : ℝ))| := by
      rw [bias_eq]
      congr 1
      have hmem : ∀ x : Fin n → ZMod 2,
          (x ∈ ParityTree.parityHyperplane a b) ↔ x ∈ H := fun x => by
        simp [H, ParityTree.mem_parityHyperplane]
      have hsum_H :
          (∑ x : Fin n → ZMod 2,
              if x ∈ ParityTree.parityHyperplane a b then
                signBool (f x) * (μf x).toReal
              else 0) =
            ∑ x ∈ H, signBool (f x) * (μf x).toReal := by
        simp_rw [hmem, ← Finset.sum_filter]
        congr 1; ext x; simp
      have hpt : ∀ x ∈ H,
          signBool (f x) * (μf x).toReal =
            (if f x = false then (1 : ℝ) else 0) / (2 * (F0.card : ℝ)) -
            (if f x then (1 : ℝ) else 0) / (2 * (F1.card : ℝ)) := fun x _ => by
        cases hfx : f x
        · simp only [signBool_false, one_mul, μf, PMF.ofFintype_apply, hfx,
            Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_ofReal (by positivity :
              0 ≤ (2 * (F0.card : ℝ))⁻¹), div_eq_mul_inv]
          ring
        · simp only [signBool_true, μf, PMF.ofFintype_apply, hfx, ↓reduceIte,
            Bool.true_eq_false, ENNReal.toReal_ofReal (by positivity :
              0 ≤ (2 * (F1.card : ℝ))⁻¹), div_eq_mul_inv]
          ring
      refine (Finset.sum_congr (by ext; simp) fun _ _ => by split_ifs <;> rfl).trans
        (hsum_H.trans ?_)
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have hnum_common : |2 * N1H - (F1.card : ℝ)| ≤ 2 * δ * μ0 := by
      have hrew : 2 * N1H - (F1.card : ℝ) = (N1H - μ0) - (N1Hc - μ0) := by linarith only [hN1_sum]
      rw [hrew]
      calc
        |(N1H - μ0) - (N1Hc - μ0)| ≤ |N1H - μ0| + |N1Hc - μ0| := abs_sub _ _
        _ ≤ δ * μ0 + δ * μ0 := by linarith only [hN1H, hN1Hc]
        _ = 2 * δ * μ0 := by ring
    have hterm1 : |N1H / (2 * (F1.card : ℝ)) - 1 / 4| ≤ δ := by
      have hrew : N1H / (2 * (F1.card : ℝ)) - 1 / 4 =
          (2 * N1H - (F1.card : ℝ)) / (4 * (F1.card : ℝ)) := by
        field_simp [hF1_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (F1.card : ℝ)),
        div_le_iff₀ (by positivity)]
      have hμ_le : μ0 ≤ (F1.card : ℝ) := by nlinarith only [hF1_lo, hδ_le_half, hμ0_pos]
      nlinarith only [hnum_common, hμ_le, hδ_pos]
    have hterm0 : |N0H / (2 * (F0.card : ℝ)) - 1 / 4| ≤ δ := by
      have hsum_r : (F0.card : ℝ) + (F1.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard_sum
      have h2pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hrew_num : 2 * N0H - (F0.card : ℝ) = (F1.card : ℝ) - 2 * N1H := by
        linarith only [hN0H_eq, hsum_r, h2pow]
      have hnum : |2 * N0H - (F0.card : ℝ)| ≤ 2 * δ * μ0 := by
        rw [hrew_num, abs_sub_comm]; exact hnum_common
      have hrew : N0H / (2 * (F0.card : ℝ)) - 1 / 4 =
          (2 * N0H - (F0.card : ℝ)) / (4 * (F0.card : ℝ)) := by
        field_simp [hF0_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (F0.card : ℝ)),
        div_le_iff₀ (by positivity)]
      nlinarith only [hnum, hF0_ge, h2μ0_le, hδ_pos, hμ0_pos]
    rw [hbias_eq]
    have htri : |N0H / (2 * (F0.card : ℝ)) - N1H / (2 * (F1.card : ℝ))| ≤ 2 * δ := by
      have hrew : N0H / (2 * (F0.card : ℝ)) - N1H / (2 * (F1.card : ℝ)) =
          (N0H / (2 * (F0.card : ℝ)) - 1 / 4) - (N1H / (2 * (F1.card : ℝ)) - 1 / 4) := by ring
      rw [hrew]
      exact (abs_sub _ _).trans ((add_le_add hterm0 hterm1).trans_eq (by ring))
    refine htri.trans ?_
    have h2δ : 2 * δ = (2 : ℝ) ^ (-(3 / 100 : ℝ) * (n : ℝ) + 1) := by
      dsimp only [δ]
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-(3 / 100 : ℝ) * (n : ℝ)) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(3 / 100 : ℝ) * (n : ℝ)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [h2δ]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hn500]
  have hchar := disc_characterisation f μf
  have hmb_le : maxBias f μf ≤ (2 : ℝ) ^ (-(1 / 100 : ℝ) * (n : ℝ)) := by
    have h2pow : 2 * (2 : ℝ) ^ (-(1 / 100 : ℝ) * (n : ℝ) - 1) =
        (2 : ℝ) ^ (-(1 / 100 : ℝ) * (n : ℝ)) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-(1 / 100 : ℝ) * (n : ℝ) - 1) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 100 : ℝ) * (n : ℝ) - 1) by rw [Real.rpow_one]]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    exact hchar.2.1.trans (hchar.2.2.trans
      ((mul_le_mul_of_nonneg_left hcodim_bd (by norm_num)).trans_eq h2pow))
  have hdisc_ge : (1 / 100 : ℝ) * (n : ℝ) ≤ discDist f μf := by
    rw [discDist_eq]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (maxBias_pos f μf) hmb_le
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith only [hlog]
  exact hdisc_ge.trans (discDist_le_disc f μf)

/-- **Claim (`claim:random_f_disc`)**: For every `n ≥ 500`, a random sparse function
`f ~ randBoolFunDist n` satisfies `disc(f) ≥ 0.01 n` with probability at least
`1 - exp(-2^{0.03 n})`. -/
theorem random_f_disc (n : ℕ) (hn : 500 ≤ n) :
    (∑ f : (Fin n → ZMod 2) → Bool,
        if disc f < (1 / 100 : ℝ) * (n : ℝ) then (randBoolFunDist n f).toReal else 0) ≤
      Real.exp (-(2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ))) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set q : ℝ := (randFunProb n : ℝ)
  set μ0 : ℝ := (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) - 1)
  set δ : ℝ := (2 : ℝ) ^ (-(3 / 100 : ℝ) * (n : ℝ))
  have hq_eq : q = (2 : ℝ) ^ (-(9 / 10 : ℝ) * (n : ℝ)) := rfl
  have hμ0_pos : 0 < μ0 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    have hexp : -(3 / 100 : ℝ) * (n : ℝ) ≤ -1 := by
      have : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      δ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
  -- For any `A` of cardinality `2^{n - 1}`, `Pr[|N_1(A) - μ0| ≥ δ μ0] ≤ 2 * exp(-δ^2 μ0 / 8)`.
  have hhalf_tail : ∀ A : Finset (Fin n → ZMod 2), A.card = 2 ^ (n - 1) →
      (∑ f : (Fin n → ZMod 2) → Bool,
          if δ * μ0 ≤ |(∑ x ∈ A, if f x then (1 : ℝ) else 0) - μ0| then
            (randBoolFunDist n f).toReal
          else 0) ≤
        2 * Real.exp (-(δ ^ 2 * μ0 / 8)) := by
    intro A hA
    have hAq : (A.card : ℝ) * q = μ0 := by
      rw [hA, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hq_eq,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; ring
    have hup :
        (∑ f : (Fin n → ZMod 2) → Bool,
            if (1 + δ) * μ0 ≤ ∑ x ∈ A, if f x then (1 : ℝ) else 0 then
              (randBoolFunDist n f).toReal
            else 0) ≤ Real.exp (-(δ ^ 2 * μ0 / 8)) := by
      have hw := randBoolFunDist_weighted_upper_tail n
        (fun x => if x ∈ A then (1 : ℝ) else 0)
        (M := 1) (W := (A.card : ℝ)) (t := (1 + δ) * μ0) (lam := δ / 4)
        (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
        (by norm_num) (by rw [← Finset.sum_filter]; simp) (by positivity)
      have hsum_eq : ∀ f : (Fin n → ZMod 2) → Bool,
          (∑ x : Fin n → ZMod 2, (if x ∈ A then (1 : ℝ) else 0) * if f x then (1 : ℝ) else 0) =
            ∑ x ∈ A, if f x then (1 : ℝ) else 0 := fun f => by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun x => x ∈ A) = A := by ext x; simp
        have : ∀ x : Fin n → ZMod 2,
            (if x ∈ A then (1 : ℝ) else 0) * (if f x then (1 : ℝ) else 0) =
              if x ∈ A then (if f x then (1 : ℝ) else 0) else 0 := fun x => by split_ifs <;> ring
        simp_rw [this, ← Finset.sum_filter, hfilt]
      simp_rw [hsum_eq] at hw
      refine hw.trans (Real.exp_le_exp.mpr ?_)
      have hexp := exp_le_one_add_add_two_sq (show 0 ≤ δ / 4 by positivity) (by linarith)
      have hqW : q * (A.card : ℝ) = μ0 := by rw [mul_comm]; exact hAq
      have hrew : -((δ / 4) * ((1 + δ) * μ0) / 1) +
          q * (Real.exp (δ / 4) - 1) * (A.card : ℝ) / 1 =
          -(δ / 4) * (1 + δ) * μ0 + (Real.exp (δ / 4) - 1) * μ0 := by
        rw [div_one, div_one, show q * (Real.exp (δ / 4) - 1) * (A.card : ℝ) =
          (Real.exp (δ / 4) - 1) * (q * (A.card : ℝ)) by ring, hqW]; ring
      rw [hrew]
      nlinarith
    have hlo :
        (∑ f : (Fin n → ZMod 2) → Bool,
            if (∑ x ∈ A, if f x then (1 : ℝ) else 0) ≤ (1 - δ) * μ0 then
              (randBoolFunDist n f).toReal
            else 0) ≤ Real.exp (-(δ ^ 2 * μ0 / 8)) := by
      have hw := randBoolFunDist_subset_lower_tail n A (t := (1 - δ) * μ0) (lam := δ / 2)
        (by positivity)
      refine hw.trans (Real.exp_le_exp.mpr ?_)
      have hexp := exp_neg_le_one_sub_add_sq (show 0 ≤ δ / 2 by positivity)
      have hqW : q * (A.card : ℝ) = μ0 := by rw [mul_comm]; exact hAq
      have hrew : (δ / 2) * ((1 - δ) * μ0) - q * (1 - Real.exp (-(δ / 2))) * (A.card : ℝ) =
          (δ / 2) * (1 - δ) * μ0 - (1 - Real.exp (-(δ / 2))) * μ0 := by
        rw [show q * (1 - Real.exp (-(δ / 2))) * (A.card : ℝ) =
          (1 - Real.exp (-(δ / 2))) * (q * (A.card : ℝ)) by ring, hqW]; ring
      rw [hrew]
      nlinarith
    have hunion :
        (∑ f : (Fin n → ZMod 2) → Bool,
            if δ * μ0 ≤ |(∑ x ∈ A, if f x then (1 : ℝ) else 0) - μ0| then
              (randBoolFunDist n f).toReal
            else 0) ≤
          (∑ f, if (1 + δ) * μ0 ≤ ∑ x ∈ A, if f x then (1 : ℝ) else 0 then
              (randBoolFunDist n f).toReal else 0) +
          (∑ f, if (∑ x ∈ A, if f x then (1 : ℝ) else 0) ≤ (1 - δ) * μ0 then
              (randBoolFunDist n f).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases h : δ * μ0 ≤ |(∑ x ∈ A, if f x then (1 : ℝ) else 0) - μ0|
      · simp only [h, ↓reduceIte]
        rcases le_abs.mp h with h1 | h2
        · have h1' : (1 + δ) * μ0 ≤ ∑ x ∈ A, if f x then (1 : ℝ) else 0 := by linarith
          simp only [h1', ↓reduceIte]
          split_ifs <;> linarith [ENNReal.toReal_nonneg (a := randBoolFunDist n f)]
        · have h2' : (∑ x ∈ A, if f x then (1 : ℝ) else 0) ≤ (1 - δ) * μ0 := by linarith
          simp only [h2', ↓reduceIte]
          split_ifs <;> linarith [ENNReal.toReal_nonneg (a := randBoolFunDist n f)]
      · simp only [h, ↓reduceIte]
        split_ifs <;> linarith [ENNReal.toReal_nonneg (a := randBoolFunDist n f)]
    linarith
  let Good (f : (Fin n → ZMod 2) → Bool) : Prop :=
    ∀ (a : Fin n → ZMod 2) (b : ZMod 2), a ≠ 0 →
      |(∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x = b),
          if f x then (1 : ℝ) else 0) - μ0| < δ * μ0
  have hgood_disc : ∀ f : (Fin n → ZMod 2) → Bool, Good f → (1 / 100 : ℝ) * (n : ℝ) ≤ disc f :=
    fun f hf => disc_ge_of_good hn f hf
  -- Union bound over all `(a, b)` with `a ≠ 0` (at most `2 * 2^n` halfspaces)
  have hunion :
      (∑ f : (Fin n → ZMod 2) → Bool,
          if disc f < (1 / 100 : ℝ) * (n : ℝ) then (randBoolFunDist n f).toReal else 0) ≤
        ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ b : ZMod 2,
          ∑ f : (Fin n → ZMod 2) → Bool,
            if δ * μ0 ≤ |(∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x = b),
                if f x then (1 : ℝ) else 0) - μ0| then
              (randBoolFunDist n f).toReal
            else 0 := by
    let term : (Fin n → ZMod 2) → ZMod 2 → ((Fin n → ZMod 2) → Bool) → ℝ := fun a b f =>
      if δ * μ0 ≤ |(∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x = b),
          if f x then (1 : ℝ) else 0) - μ0| then
        (randBoolFunDist n f).toReal else 0
    have hterm_nn : ∀ a b f, 0 ≤ term a b f := fun a b f => by
      dsimp only [term]; split_ifs <;> positivity
    have hswap :
        (∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ b : ZMod 2,
            ∑ f : (Fin n → ZMod 2) → Bool, term a b f) =
          ∑ f : (Fin n → ZMod 2) → Bool,
            ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ b : ZMod 2, term a b f := by
      have h1 : ∀ a : Fin n → ZMod 2,
          (∑ b : ZMod 2, ∑ f : (Fin n → ZMod 2) → Bool, term a b f) =
            ∑ f : (Fin n → ZMod 2) → Bool, ∑ b : ZMod 2, term a b f := fun a => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    change _ ≤ ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ b : ZMod 2,
      ∑ f : (Fin n → ZMod 2) → Bool, term a b f
    rw [hswap]
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases hlt : disc f < (1 / 100 : ℝ) * (n : ℝ)
    · simp only [hlt, ↓reduceIte]
      have hng : ¬Good f := fun hg => not_lt_of_ge (hgood_disc f hg) hlt
      simp only [Good] at hng
      push Not at hng
      obtain ⟨a, b, ha, hbad⟩ := hng
      have ha_mem : a ∈ Finset.univ.erase (0 : Fin n → ZMod 2) :=
        Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      calc
        (randBoolFunDist n f).toReal
          = term a b f := by simp only [term, hbad, ↓reduceIte]
        _ ≤ ∑ b' : ZMod 2, term a b' f :=
              Finset.single_le_sum (fun b' _ => hterm_nn a b' f) (Finset.mem_univ b)
        _ ≤ ∑ a' ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ b' : ZMod 2, term a' b' f :=
              Finset.single_le_sum
                (fun a' _ => Finset.sum_nonneg fun b' _ => hterm_nn a' b' f) ha_mem
    · simp only [hlt, ↓reduceIte]
      exact Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => hterm_nn a' b' f
  have hterm_bd : ∀ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∀ b : ZMod 2,
      (∑ f : (Fin n → ZMod 2) → Bool,
          if δ * μ0 ≤ |(∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x = b),
              if f x then (1 : ℝ) else 0) - μ0| then
            (randBoolFunDist n f).toReal else 0) ≤
        2 * Real.exp (-(δ ^ 2 * μ0 / 8)) := by
    intro a ha b
    have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
    apply hhalf_tail
    have hex_a : ∃ i₀ : Fin n, a i₀ = 1 := by
      by_contra! hall
      apply ha_ne; ext i
      exact (zmod2_eq_zero_or_one (a i)).resolve_right (hall i)
    obtain ⟨i₀, hi₀⟩ := hex_a
    set H := Finset.univ.filter fun x : Fin n → ZMod 2 => dotProduct a x = b
    set Hc := Finset.univ.filter fun x : Fin n → ZMod 2 => dotProduct a x = b + 1
    have hdisjH : Disjoint H Hc := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1
      exact (by decide : (0 : ZMod 2) ≠ 1) (add_left_cancel ((add_zero b).trans e1))
    have hunionH : H ∪ Hc = Finset.univ := by
      ext x; simp only [H, Hc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases zmod2_eq_zero_or_one (dotProduct a x) with hx | hx <;>
        rcases zmod2_eq_zero_or_one b with hb | hb <;> rw [hx, hb] <;> decide
    have hbijH : H.card = Hc.card := by
      refine Finset.card_bij (fun x _ => x + Pi.single i₀ 1) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dotProduct_add, (Finset.mem_filter.mp hx).2, dotProduct_single, hi₀, mul_one]
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        refine ⟨y + Pi.single i₀ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [dotProduct_add, (Finset.mem_filter.mp hy).2, dotProduct_single, hi₀, mul_one,
            add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
        · rw [add_assoc, zmod2_add_self, add_zero]
    have htot : H.card + Hc.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisjH, hunionH, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  -- Numeric comparison: `4 * 2^n * exp(-δ^2 μ0 / 8) ≤ exp(-2^{0.03 n})` for `n ≥ 500`
  have hsum_bd :
      (∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ b : ZMod 2,
          ∑ f : (Fin n → ZMod 2) → Bool,
            if δ * μ0 ≤ |(∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x = b),
                if f x then (1 : ℝ) else 0) - μ0| then
              (randBoolFunDist n f).toReal else 0) ≤
        4 * (2 : ℝ) ^ n * Real.exp (-(δ ^ 2 * μ0 / 8)) := by
    have h1 :
        (∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ b : ZMod 2,
            ∑ f : (Fin n → ZMod 2) → Bool,
              if δ * μ0 ≤ |(∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x = b),
                  if f x then (1 : ℝ) else 0) - μ0| then
                (randBoolFunDist n f).toReal else 0) ≤
          ∑ _a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ _b : ZMod 2,
            (2 * Real.exp (-(δ ^ 2 * μ0 / 8))) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b _ => hterm_bd a ha b
    refine h1.trans ?_
    calc
      ∑ _a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∑ _b : ZMod 2,
          (2 * Real.exp (-(δ ^ 2 * μ0 / 8)))
        = ((Finset.univ.erase (0 : Fin n → ZMod 2)).card : ℝ) *
            (2 * (2 * Real.exp (-(δ ^ 2 * μ0 / 8)))) := by
            simp [ZMod.card]
      _ ≤ (2 : ℝ) ^ n * (2 * (2 * Real.exp (-(δ ^ 2 * μ0 / 8)))) := by
            have hle : (Finset.univ.erase (0 : Fin n → ZMod 2)).card ≤ 2 ^ n := by
              calc (Finset.univ.erase (0 : Fin n → ZMod 2)).card
                ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_erase_le
              _ = 2 ^ n := by simp [ZMod.card]
            have hle_r : ((Finset.univ.erase (0 : Fin n → ZMod 2)).card : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast hle
            gcongr
      _ = 4 * (2 : ℝ) ^ n * Real.exp (-(δ ^ 2 * μ0 / 8)) := by ring
  refine hunion.trans (hsum_bd.trans ?_)
  have hexp_val : δ ^ 2 * μ0 / 8 = (2 : ℝ) ^ ((4 / 100 : ℝ) * (n : ℝ) - 4) := by
    have hδ2 : δ ^ 2 = (2 : ℝ) ^ (-(6 / 100 : ℝ) * (n : ℝ)) := by
      rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hδ2, show μ0 = (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) - 1) from rfl,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv,
      show (8 : ℝ)⁻¹ = (2 : ℝ) ^ (-3 : ℝ) by norm_num [Real.rpow_neg],
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hdom : (2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ)) + ((n : ℝ) + 2) ≤
      (2 : ℝ) ^ ((4 / 100 : ℝ) * (n : ℝ) - 4) := by
    have hge2 : 2 * (2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ)) ≤
        (2 : ℝ) ^ ((4 / 100 : ℝ) * (n : ℝ) - 4) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlin : (n : ℝ) + 2 ≤ (2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ)) := by
      have hn500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsplit : (2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ)) =
          32768 * (2 : ℝ) ^ ((3 / 100 : ℝ) * ((n : ℝ) - 500)) := by
        rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have := exp_le_one_add_add_two_sq (u := 1 / 2) (by norm_num) (by norm_num)
          norm_num at this; exact this
        rw [← Real.log_exp (1 / 2 : ℝ)]
        exact Real.log_le_log (Real.exp_pos _) hlt
      have h2x : 1 + (3 / 200 : ℝ) * ((n : ℝ) - 500) ≤
          (2 : ℝ) ^ ((3 / 100 : ℝ) * ((n : ℝ) - 500)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : 1 + Real.log 2 * ((3 / 100 : ℝ) * ((n : ℝ) - 500)) ≤
            Real.exp (Real.log 2 * ((3 / 100 : ℝ) * ((n : ℝ) - 500))) := by
          linarith [Real.add_one_le_exp (Real.log 2 * ((3 / 100 : ℝ) * ((n : ℝ) - 500)))]
        have h2 : (3 / 200 : ℝ) * ((n : ℝ) - 500) ≤
            Real.log 2 * ((3 / 100 : ℝ) * ((n : ℝ) - 500)) := by nlinarith
        linarith
      rw [hsplit]
      nlinarith
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) h2e
  have h4pow : 4 * (2 : ℝ) ^ n ≤ Real.exp ((n : ℝ) + 2) := by
    have h4 : 4 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 2) := by
      rw [pow_add]; norm_num; ring
    rw [h4, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  calc
    4 * (2 : ℝ) ^ n * Real.exp (-(δ ^ 2 * μ0 / 8))
      ≤ Real.exp ((n : ℝ) + 2) * Real.exp (-(2 : ℝ) ^ ((4 / 100 : ℝ) * (n : ℝ) - 4)) := by
          rw [hexp_val]; gcongr
    _ = Real.exp (((n : ℝ) + 2) - (2 : ℝ) ^ ((4 / 100 : ℝ) * (n : ℝ) - 4)) := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
    _ ≤ Real.exp (-(2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ))) := by
          apply Real.exp_le_exp.mpr; linarith


end RandomSeparation

end Papers.arxiv_2412_06552
