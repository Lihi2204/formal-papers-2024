module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selime Beyza Özçevik and Abdullah Dertli, "Hyperbolic Jacobsthal Spinor Sequences and Their
Mathematical Properties", arXiv:2403.14632v1, https://arxiv.org/abs/2403.14632v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2403_14632.Preliminaries

/-!
# Hyperbolic Jacobsthal Spinor Sequence

This module formalizes Section 3 (first half, lines 122--349) of *Hyperbolic Jacobsthal Spinor
Sequences and Their Mathematical Properties* (`arXiv:2403.14632`), defining the hyperbolic
Jacobsthal spinor sequence `hsj R : ℕ → HyperbolicSpinor R` via the quaternion-to-spinor
isomorphism `quatToSpinor`, establishing injectivity, non-surjectivity, conjugates and mates,
the Binet formula, formal and analytic generating functions, finite sum identities, symmetric
index sum/difference identities on `ℕ` and `ℤ`, adjacent sum identity, and even/odd-index sum
identities.

It also provides shared `LinearRecurrence.orderTwo` generating-function and convergent real-series
lemmas (`orderTwo_denomPoly`, `orderTwo_numeratorPoly`, `real_orderTwo_summable`,
`real_orderTwo_tsum_eq`, `spinor_orderTwo_powerSeries_mul`, `spinor_orderTwo_tsum_eq`) reused
by the companion Jacobsthal--Lucas and polynomial spinor modules.

## Main declarations

- `HyperbolicSpinor.hsj`: hyperbolic Jacobsthal spinor $HSJ_n = \mathrm{quatToSpinor}(SJQ_n)$.
- `HyperbolicSpinor.hsj_injective`, `HyperbolicSpinor.hsj_not_surjective`,
  `HyperbolicSpinor.not_mem_span_hsj`: injectivity over `[CharZero R]` and non-surjectivity over
  `[Nontrivial R]`.
- `HyperbolicSpinor.hsjQuatConj`, `HyperbolicSpinor.spinorConjBar_hsj`,
  `HyperbolicSpinor.spinorConj_hsj`, `HyperbolicSpinor.spinorMate_hsj`: conjugate and mate
  formulas (Definition 3.1).
- `HyperbolicSpinor.spinorA`, `HyperbolicSpinor.spinorB`, `HyperbolicSpinor.three_smul_hsj`,
  `HyperbolicSpinor.hsj_binet`: Binet formula for `hsj` (Theorem 3.2, repaired).
- `HyperbolicSpinor.hsj_powerSeries_mul`, `HyperbolicSpinor.hsj_powerSeries_eq_mul_inv`,
  `HyperbolicSpinor.hsj_summable_real`, `HyperbolicSpinor.hsj_tsum_real`: formal power series
  and real-analytic generating functions for `hsj` (Theorem 3.3, repaired).
- `HyperbolicSpinor.two_smul_sum_hsj_range`, `HyperbolicSpinor.sum_hsj_range`,
  `HyperbolicSpinor.two_smul_sum_hsj_Icc`, `HyperbolicSpinor.sum_hsj_Icc`: telescoping sum
  identities (Theorem 3.4).
- `HyperbolicSpinor.jacobsthalInt`, `HyperbolicSpinor.hsjZ`,
  `HyperbolicSpinor.hsj_add_add_hsj_sub`, `HyperbolicSpinor.hsj_add_sub_hsj_sub`,
  `HyperbolicSpinor.hsjZ_add_add_hsjZ_sub`, `HyperbolicSpinor.hsjZ_add_sub_hsjZ_sub`: symmetric
  index sum and difference identities on `ℕ` and `ℤ` (Theorem 3.5, (1) repaired, (2) verbatim).
- `HyperbolicSpinor.hsj_succ_add_hsj`: adjacent sum identity (Theorem 3.6, repaired).
- `HyperbolicSpinor.three_smul_sum_hsj_even`, `HyperbolicSpinor.sum_hsj_even`,
  `HyperbolicSpinor.three_smul_sum_hsj_odd`, `HyperbolicSpinor.sum_hsj_odd`: even and odd partial
  sums (Theorem 3.7).

## Source correspondence

- `main.tex`, Section 3 (lines 122--349): Definition 3.1,
  Theorem 3.2 (`\label{hjsbinet}`), Theorem 3.3 (`\label{hjsgf}`), Theorem 3.4 (`\label{hjssum1}`),
  Theorem 3.5, Theorem 3.6, and Theorem 3.7.
-/

@[expose] public section

open scoped PowerSeries
open Polynomial

namespace Papers.arxiv_2403_14632

namespace HyperbolicSpinor

/-! ### 1. Reusable second-order generating function and convergent real-series helpers -/

section GeneratingHelpers

/-- Explicit reciprocal characteristic polynomial:
`(orderTwo p q).denomPoly = 1 - C p * X + C q * X ^ 2`. -/
theorem orderTwo_denomPoly {A : Type*} [CommRing A] (p q : A) :
    (LinearRecurrence.orderTwo p q).denomPoly = 1 - C p * X + C q * X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · have h := LinearRecurrence.denomPoly_coeff_of_pos (LinearRecurrence.orderTwo p q) (k := 1)
      (by omega) (by simp)
    have hidx : (⟨(LinearRecurrence.orderTwo p q).order - 1, by simp⟩ :
        Fin (LinearRecurrence.orderTwo p q).order) = 1 :=
      Fin.ext (by simp [LinearRecurrence.orderTwo_order])
    rw [h, hidx, LinearRecurrence.orderTwo_coeffs_one]
    simp [coeff_one]
  · have h := LinearRecurrence.denomPoly_coeff_of_pos (LinearRecurrence.orderTwo p q) (k := 2)
      (by omega) (by simp)
    have hidx : (⟨(LinearRecurrence.orderTwo p q).order - 2, by simp⟩ :
        Fin (LinearRecurrence.orderTwo p q).order) = 0 :=
      Fin.ext (by simp [LinearRecurrence.orderTwo_order])
    rw [h, hidx, LinearRecurrence.orderTwo_coeffs_zero]
    simp [coeff_one]
  · have h := LinearRecurrence.denomPoly_coeff_of_gt (LinearRecurrence.orderTwo p q)
      (k := k + 3) (by simp)
    simp [h, coeff_one]

/-- Explicit linear numerator polynomial:
`(orderTwo p q).numeratorPoly u = C (u 0) + C (u 1 - p * u 0) * X`. -/
theorem orderTwo_numeratorPoly {A : Type*} [CommRing A] (p q : A) (u : ℕ → A) :
    (LinearRecurrence.orderTwo p q).numeratorPoly u = C (u 0) + C (u 1 - p * u 0) * X := by
  ext k
  rcases k with _ | _ | k
  · rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), orderTwo_denomPoly]
    simp [sub_mul, add_mul]
  · rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), orderTwo_denomPoly]
    simp only [coe_add, coe_sub, coe_one, coe_mul, coe_C, coe_X, coe_pow, sub_mul, add_mul,
      one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    rw [mul_comm PowerSeries.X (PowerSeries.mk u), PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    simp [coeff_C]
  · rw [LinearRecurrence.coeff_numeratorPoly_of_le _ _ (by simp)]
    simp

/-- Formal power-series generating-function equation for any `HyperbolicSpinor R` sequence solving
`LinearRecurrence.orderTwo (algebraMap R (HyperbolicSpinor R) p) (algebraMap R _ q)`. -/
theorem spinor_orderTwo_powerSeries_mul {R : Type*} [CommRing R] {p q : R}
    {u : ℕ → HyperbolicSpinor R}
    (hu : (LinearRecurrence.orderTwo (algebraMap R (HyperbolicSpinor R) p)
      (algebraMap R (HyperbolicSpinor R) q)).IsSolution u) :
    (1 - PowerSeries.C (algebraMap R (HyperbolicSpinor R) p) * PowerSeries.X +
        PowerSeries.C (algebraMap R (HyperbolicSpinor R) q) * PowerSeries.X ^ 2) *
        PowerSeries.mk u =
      PowerSeries.C (u 0) + PowerSeries.C (u 1 - p • u 0) * PowerSeries.X := by
  have h := (LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly _ u).mp hu
  rw [orderTwo_denomPoly, orderTwo_numeratorPoly] at h
  simpa only [coe_add, coe_sub, coe_one, coe_mul, coe_C, coe_X, coe_pow, Algebra.smul_def] using h

/-- Absolute summability of `fun n ↦ t ^ n * u n` for any real sequence `u` solving
`LinearRecurrence.orderTwo p q` whenever `|p * t| + |q| * t ^ 2 < 1`. -/
theorem real_orderTwo_summable {p q t : ℝ} {u : ℕ → ℝ}
    (hu : (LinearRecurrence.orderTwo p q).IsSolution u)
    (ht : |p * t| + |q| * t ^ 2 < 1) :
    Summable (fun n : ℕ ↦ t ^ n * u n) := by
  have hrec_eq := (LinearRecurrence.isSolution_orderTwo_iff p q).mp hu
  by_cases h0 : |p * t| + |q| * t ^ 2 = 0
  · have hpt : p * t = 0 := by
      have hb : 0 ≤ |q| * t ^ 2 := by positivity
      exact abs_eq_zero.mp (by linarith [abs_nonneg (p * t)])
    have hqt : |q| * t ^ 2 = 0 := by
      have hb : 0 ≤ |q| * t ^ 2 := by positivity
      linarith [abs_nonneg (p * t)]
    have hbound : ∀ n : ℕ, |t ^ (n + 2) * u (n + 2)| ≤ 0 := by
      intro n
      have hrec : t ^ (n + 2) * u (n + 2) =
          (p * t) * (t ^ (n + 1) * u (n + 1)) - q * t ^ 2 * (t ^ n * u n) := by
        rw [hrec_eq n]; ring
      rw [hrec, hpt, zero_mul, zero_sub, abs_neg, abs_mul, abs_mul, abs_sq, hqt, zero_mul]
    rw [← summable_nat_add_iff 2]
    refine Summable.of_norm_bounded summable_zero fun n ↦ ?_
    simpa [Real.norm_eq_abs] using hbound n
  · set r : ℝ := Real.sqrt (|p * t| + |q| * t ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    have hr_lt : r < 1 := by
      rw [Real.sqrt_lt' one_pos]
      simpa using ht
    have hr_sq : r ^ 2 = |p * t| + |q| * t ^ 2 := Real.sq_sqrt (by positivity)
    set C : ℝ := max |u 0| (|t * u 1| / r)
    have hC : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
    have hle : ∀ n : ℕ, |t ^ n * u n| ≤ C * r ^ n := by
      intro n
      induction n using Nat.twoStepInduction with
      | zero => simp [C]
      | one =>
        simp only [pow_one]
        rw [← div_le_iff₀ hr_pos]
        exact le_max_right _ _
      | more n ih0 ih1 =>
        have hrec : t ^ (n + 2) * u (n + 2) =
            (p * t) * (t ^ (n + 1) * u (n + 1)) - q * t ^ 2 * (t ^ n * u n) := by
          rw [hrec_eq n]; ring
        calc
          |t ^ (n + 2) * u (n + 2)|
            = |(p * t) * (t ^ (n + 1) * u (n + 1)) - q * t ^ 2 * (t ^ n * u n)| := by rw [hrec]
          _ ≤ |(p * t) * (t ^ (n + 1) * u (n + 1))| + |q * t ^ 2 * (t ^ n * u n)| :=
                abs_sub _ _
          _ = |p * t| * |t ^ (n + 1) * u (n + 1)| + |q * t ^ 2| * |t ^ n * u n| := by
                rw [abs_mul (p * t), abs_mul (q * t ^ 2)]
          _ ≤ |p * t| * (C * r ^ (n + 1)) + (|q| * t ^ 2) * (C * r ^ n) := by
                have hqt2 : |q * t ^ 2| = |q| * t ^ 2 := by rw [abs_mul, abs_sq]
                rw [hqt2]
                gcongr
          _ = C * r ^ n * (|p * t| * r + |q| * t ^ 2) := by ring
          _ ≤ C * r ^ n * (|p * t| * 1 + |q| * t ^ 2) := by
                have hnn : 0 ≤ C * r ^ n := by positivity
                gcongr
          _ = C * r ^ (n + 2) := by
                rw [mul_one, ← hr_sq]
                ring
    exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left C)
      fun n ↦ by simpa [Real.norm_eq_abs] using hle n

/-- Closed-form `tsum` identity for any summable real sequence solving
`LinearRecurrence.orderTwo p q`. -/
theorem real_orderTwo_tsum_eq {p q t : ℝ} {u : ℕ → ℝ}
    (hu : (LinearRecurrence.orderTwo p q).IsSolution u)
    (hs : Summable (fun n : ℕ ↦ t ^ n * u n)) :
    (1 - p * t + q * t ^ 2) * ∑' n : ℕ, t ^ n * u n = u 0 + t * (u 1 - p * u 0) := by
  have hrec_eq := (LinearRecurrence.isSolution_orderTwo_iff p q).mp hu
  have hs0 : Summable (fun n : ℕ ↦ t ^ n * u n) := hs
  have hs1 : Summable (fun n : ℕ ↦ t ^ (n + 1) * u (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hS1 : ∑' n : ℕ, t ^ n * u n = u 0 + ∑' n : ℕ, t ^ (n + 1) * u (n + 1) := by
    have h := hs0.sum_add_tsum_nat_add 1
    simpa [Finset.sum_range_one] using h.symm
  have hS2 : ∑' n : ℕ, t ^ n * u n = u 0 + t * u 1 + ∑' n : ℕ, t ^ (n + 2) * u (n + 2) := by
    have h := hs0.sum_add_tsum_nat_add 2
    simpa [Finset.sum_range_succ, Finset.sum_range_one, add_assoc] using h.symm
  have htail :
      ∑' n : ℕ, t ^ (n + 2) * u (n + 2) =
        p * t * ∑' n : ℕ, t ^ (n + 1) * u (n + 1) - q * t ^ 2 * ∑' n : ℕ, t ^ n * u n := by
    have hterm : (fun n : ℕ ↦ t ^ (n + 2) * u (n + 2)) =
        (fun n : ℕ ↦ p * t * (t ^ (n + 1) * u (n + 1)) - q * t ^ 2 * (t ^ n * u n)) := by
      funext n
      rw [hrec_eq n]
      ring
    rw [hterm, Summable.tsum_sub (hs1.mul_left (p * t)) (hs0.mul_left (q * t ^ 2)),
      tsum_mul_left, tsum_mul_left]
  calc
    (1 - p * t + q * t ^ 2) * ∑' n : ℕ, t ^ n * u n
      = (∑' n : ℕ, t ^ n * u n) - p * t * (∑' n : ℕ, t ^ n * u n) +
          q * t ^ 2 * (∑' n : ℕ, t ^ n * u n) := by ring
    _ = (u 0 + t * u 1 + ∑' n : ℕ, t ^ (n + 2) * u (n + 2)) -
          p * t * (u 0 + ∑' n : ℕ, t ^ (n + 1) * u (n + 1)) +
          q * t ^ 2 * (∑' n : ℕ, t ^ n * u n) := by
          nth_rw 1 [hS2]
          nth_rw 1 [hS1]
    _ = u 0 + t * (u 1 - p * u 0) +
          (∑' n : ℕ, t ^ (n + 2) * u (n + 2) -
            (p * t * ∑' n : ℕ, t ^ (n + 1) * u (n + 1) - q * t ^ 2 * ∑' n : ℕ, t ^ n * u n)) := by
          ring
    _ = u 0 + t * (u 1 - p * u 0) := by rw [htail, sub_self, add_zero]

/-- Real-analytic coordinate summability and `tsum` identity for any `HyperbolicSpinor ℝ`
sequence satisfying `u (n + 2) = p • u (n + 1) - q • u n` with `|p * t| + |q| * t ^ 2 < 1`. -/
theorem spinor_orderTwo_tsum_eq {p q t : ℝ} {u : ℕ → HyperbolicSpinor ℝ}
    (hu : ∀ n : ℕ, u (n + 2) = p • u (n + 1) - q • u n)
    (ht : |p * t| + |q| * t ^ 2 < 1) :
    (∀ i : Fin 2,
      Summable (fun n : ℕ ↦ (t ^ n • u n i).re) ∧
      Summable (fun n : ℕ ↦ (t ^ n • u n i).im)) ∧
    (fun i : Fin 2 ↦
      (⟨∑' n : ℕ, (t ^ n • u n i).re, ∑' n : ℕ, (t ^ n • u n i).im⟩ : SplitComplex ℝ)) =
      (1 - p * t + q * t ^ 2)⁻¹ • (u 0 + t • (u 1 - p • u 0)) := by
  have hden_pos : 0 < 1 - p * t + q * t ^ 2 := by
    have habs : |p * t - q * t ^ 2| ≤ |p * t| + |q| * t ^ 2 := by
      calc
        |p * t - q * t ^ 2| ≤ |p * t| + |q * t ^ 2| := abs_sub _ _
        _ = |p * t| + |q| * t ^ 2 := by rw [abs_mul q, abs_sq]
    have hlt := (abs_lt.mp (habs.trans_lt ht)).2
    linarith
  have hsol_re : ∀ i : Fin 2, (LinearRecurrence.orderTwo p q).IsSolution (fun n ↦ (u n i).re) := by
    intro i
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro n
    have hn := congrArg QuadraticAlgebra.re (congrFun (hu n) i)
    simpa [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_smul, smul_eq_mul] using hn
  have hsol_im : ∀ i : Fin 2, (LinearRecurrence.orderTwo p q).IsSolution (fun n ↦ (u n i).im) := by
    intro i
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro n
    have hn := congrArg QuadraticAlgebra.im (congrFun (hu n) i)
    simpa [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_smul, smul_eq_mul] using hn
  have hsum : ∀ i : Fin 2,
      Summable (fun n : ℕ ↦ (t ^ n • u n i).re) ∧
      Summable (fun n : ℕ ↦ (t ^ n • u n i).im) := by
    intro i
    refine ⟨?_, ?_⟩
    · simpa [QuadraticAlgebra.re_smul, smul_eq_mul] using real_orderTwo_summable (hsol_re i) ht
    · simpa [QuadraticAlgebra.im_smul, smul_eq_mul] using real_orderTwo_summable (hsol_im i) ht
  refine ⟨hsum, ?_⟩
  refine funext fun i ↦ QuadraticAlgebra.ext ?_ ?_
  · have hs := real_orderTwo_summable (hsol_re i) ht
    have hts := real_orderTwo_tsum_eq (hsol_re i) hs
    have hre : (∑' n : ℕ, (t ^ n • u n i).re) = ∑' n : ℕ, t ^ n * (u n i).re := by
      simp [QuadraticAlgebra.re_smul, smul_eq_mul]
    rw [hre]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ hden_pos.ne']
    linarith [hts]
  · have hs := real_orderTwo_summable (hsol_im i) ht
    have hts := real_orderTwo_tsum_eq (hsol_im i) hs
    have him : (∑' n : ℕ, (t ^ n • u n i).im) = ∑' n : ℕ, t ^ n * (u n i).im := by
      simp [QuadraticAlgebra.im_smul, smul_eq_mul]
    rw [him]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ hden_pos.ne']
    linarith [hts]

end GeneratingHelpers

/-! ### 2. Hyperbolic Jacobsthal spinor sequence and Definition 3.1 -/

section HSJDef

/-- The $n$-th hyperbolic Jacobsthal spinor
$HSJ_n = f(SJQ_n) = [J_n + j J_{n+3}, -J_{n+1} + j J_{n+2}]^T$. -/
def hsj (R : Type*) [CommRing R] (n : ℕ) : HyperbolicSpinor R :=
  quatToSpinor R (splitJacobsthalQuat R n)

/-- The hyperbolic Jacobsthal spinor $HSJ_n^* = f(SJQ_n^*)$ corresponding to the quaternion
conjugate $SJQ_n^*$. -/
def hsjQuatConj (R : Type*) [CommRing R] (n : ℕ) : HyperbolicSpinor R :=
  quatToSpinor R (star (splitJacobsthalQuat R n))

/-- The coefficient spinor $A = [1 + 8j, -2 + 4j]^T$ in the Binet formula for $HSJ_n$. -/
def spinorA (R : Type*) [CommRing R] : HyperbolicSpinor R :=
  ![⟨1, 8⟩, ⟨-2, 4⟩]

/-- The coefficient spinor $B = [1 - j, 1 + j]^T$ in the Binet formula for $HSJ_n$. -/
def spinorB (R : Type*) [CommRing R] : HyperbolicSpinor R :=
  ![⟨1, -1⟩, ⟨1, 1⟩]

section HSJLemmas

variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `HyperbolicSpinor.hsj`. -/
theorem hsj_def (n : ℕ) :
    hsj R n = quatToSpinor R (splitJacobsthalQuat R n) := rfl

/-- Explicit coordinate presentation of `hsj R n`. -/
theorem hsj_eq (n : ℕ) :
    hsj R n =
      ![⟨jacobsthal R n, jacobsthal R (n + 3)⟩,
        ⟨-jacobsthal R (n + 1), jacobsthal R (n + 2)⟩] := by
  rw [hsj_def, quatToSpinor_apply, re_splitJacobsthalQuat, imI_splitJacobsthalQuat,
    imJ_splitJacobsthalQuat, imK_splitJacobsthalQuat]

@[simp, grind =]
theorem hsj_zero_coord (n : ℕ) :
    hsj R n 0 = ⟨jacobsthal R n, jacobsthal R (n + 3)⟩ := by
  rw [hsj_eq]; rfl

@[simp, grind =]
theorem hsj_one_coord (n : ℕ) :
    hsj R n 1 = ⟨-jacobsthal R (n + 1), jacobsthal R (n + 2)⟩ := by
  rw [hsj_eq]; rfl

/-- Initial term $HSJ_0 = [3j, -1 + j]^T$. -/
theorem hsj_zero : hsj R 0 = ![⟨0, 3⟩, ⟨-1, 1⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsj R 0 0 = ⟨0, 3⟩
    rw [hsj_zero_coord, jacobsthal_zero, show (0 : ℕ) + 3 = 1 + 2 by omega, jacobsthal_add_two,
      jacobsthal_two, jacobsthal_one]
    exact QuadraticAlgebra.ext rfl (by simp; norm_num)
  · change hsj R 0 1 = ⟨-1, 1⟩
    rw [hsj_one_coord, jacobsthal_one, jacobsthal_two]

/-- Second term $HSJ_1 = [1 + 5j, -1 + 3j]^T$. -/
theorem hsj_one : hsj R 1 = ![⟨1, 5⟩, ⟨-1, 3⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsj R 1 0 = ⟨1, 5⟩
    have h3 : jacobsthal R 3 = 3 := by
      rw [show (3 : ℕ) = 1 + 2 by omega, jacobsthal_add_two, jacobsthal_two, jacobsthal_one]
      ring
    have h4 : jacobsthal R 4 = 5 := by
      change jacobsthal R (2 + 2) = 5
      rw [jacobsthal_add_two, h3, jacobsthal_two]
      ring
    rw [hsj_zero_coord, jacobsthal_one, h4]
  · change hsj R 1 1 = ⟨-1, 3⟩
    have h3 : jacobsthal R 3 = 3 := by
      rw [show (3 : ℕ) = 1 + 2 by omega, jacobsthal_add_two, jacobsthal_two, jacobsthal_one]
      ring
    rw [hsj_one_coord, jacobsthal_two, h3]

/-- Third term $HSJ_2 = [1 + 11j, -3 + 5j]^T$. -/
theorem hsj_two : hsj R 2 = ![⟨1, 11⟩, ⟨-3, 5⟩] := by
  refine funext fun i ↦ ?_
  have h3 : jacobsthal R 3 = 3 := by
    rw [show (3 : ℕ) = 1 + 2 by omega, jacobsthal_add_two, jacobsthal_two, jacobsthal_one]
    ring
  have h4 : jacobsthal R 4 = 5 := by
    change jacobsthal R (2 + 2) = 5
    rw [jacobsthal_add_two, h3, jacobsthal_two]
    ring
  have h5 : jacobsthal R 5 = 11 := by
    change jacobsthal R (3 + 2) = 11
    rw [jacobsthal_add_two, h4, h3]
    ring
  fin_cases i
  · change hsj R 2 0 = ⟨1, 11⟩
    rw [hsj_zero_coord, jacobsthal_two, h5]
  · change hsj R 2 1 = ⟨-3, 5⟩
    rw [hsj_one_coord, h3, h4]

/-- Second-order linear recurrence for hyperbolic Jacobsthal spinors:
$HSJ_{n+2} = HSJ_{n+1} + 2 \cdot HSJ_n$. -/
theorem hsj_add_two (n : ℕ) :
    hsj R (n + 2) = hsj R (n + 1) + (2 : R) • hsj R n := by
  rw [hsj_def, hsj_def, hsj_def, splitJacobsthalQuat_add_two, map_add, map_smul, add_comm]

/-- `hsj R` solves `LinearRecurrence.orderTwo 1 (-2)` in `HyperbolicSpinor R`. -/
theorem isSolution_orderTwo_hsj :
    (LinearRecurrence.orderTwo (1 : HyperbolicSpinor R) (-2)).IsSolution (hsj R) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  rw [hsj_add_two, one_mul, neg_mul, sub_neg_eq_add, two_mul]
  module

/-- Over any characteristic-zero commutative ring `R`, the hyperbolic Jacobsthal spinor sequence
`n ↦ hsj R n` is injective. -/
theorem hsj_injective [CharZero R] : Function.Injective (hsj R) := by
  intro m n h
  apply jacobsthal_pair_injective (R := R)
  have h0 := congrArg (fun φ : HyperbolicSpinor R ↦ (φ 0).re) h
  have h1 := congrArg (fun φ : HyperbolicSpinor R ↦ -(φ 1).re) h
  simp only [hsj_zero_coord, hsj_one_coord, neg_neg] at h0 h1
  exact Prod.ext h0 h1

/-- Over any nontrivial commutative ring `R`, the spinor `![0, QuadraticAlgebra.omega]` does not
lie in the `R`-linear span of `{hsj R n | n : ℕ}`. -/
theorem not_mem_span_hsj [Nontrivial R] :
    (![0, QuadraticAlgebra.omega] : HyperbolicSpinor R) ∉
      Submodule.span R (Set.range (hsj R)) := by
  have hset :
      Set.range (hsj R) =
        Set.range (fun n : ℕ ↦
          quatToSpinor R ⟨jacobsthal R n, jacobsthal R (n + 1),
            jacobsthal R (n + 2), jacobsthal R (n + 3)⟩) := by
    ext φ
    simp [hsj_def, splitJacobsthalQuat_def]
  rw [hset]
  exact not_mem_span_quatToSpinor_orderTwo isSolution_orderTwo_jacobsthal

/-- Over any nontrivial commutative ring `R`, the hyperbolic Jacobsthal spinor sequence `hsj R` is
not surjective onto `HyperbolicSpinor R`. -/
theorem hsj_not_surjective [Nontrivial R] : ¬ Function.Surjective (hsj R) := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj ![0, QuadraticAlgebra.omega]
  apply not_mem_span_hsj (R := R)
  rw [← hn]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- Definitional unfolding of `HyperbolicSpinor.hsjQuatConj`. -/
theorem hsjQuatConj_def (n : ℕ) :
    hsjQuatConj R n = quatToSpinor R (star (splitJacobsthalQuat R n)) := rfl

/-- Explicit coordinate formula for $HSJ_n^*$. -/
theorem hsjQuatConj_eq (n : ℕ) :
    hsjQuatConj R n =
      ![⟨jacobsthal R n, -jacobsthal R (n + 3)⟩,
        ⟨jacobsthal R (n + 1), -jacobsthal R (n + 2)⟩] := by
  rw [hsjQuatConj_def, quatToSpinor_apply]
  refine funext fun i ↦ ?_
  fin_cases i
  · change (quatToSpinor R (star (splitJacobsthalQuat R n))) 0 =
      ⟨jacobsthal R n, -jacobsthal R (n + 3)⟩
    simp [quatToSpinor_apply]
  · change (quatToSpinor R (star (splitJacobsthalQuat R n))) 1 =
      ⟨jacobsthal R (n + 1), -jacobsthal R (n + 2)⟩
    simp [quatToSpinor_apply]

/-- Ordinary hyperbolic conjugate $\overline{HSJ_n}$. -/
theorem spinorConjBar_hsj (n : ℕ) :
    spinorConjBar (hsj R n) =
      ![⟨jacobsthal R n, -jacobsthal R (n + 3)⟩,
        ⟨-jacobsthal R (n + 1), -jacobsthal R (n + 2)⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorConjBar (hsj R n) 0 = ⟨jacobsthal R n, -jacobsthal R (n + 3)⟩
    rw [spinorConjBar_apply, hsj_zero_coord, SplitComplex.star_mk]
  · change spinorConjBar (hsj R n) 1 = ⟨-jacobsthal R (n + 1), -jacobsthal R (n + 2)⟩
    rw [spinorConjBar_apply, hsj_one_coord, SplitComplex.star_mk]

/-- Hyperbolic Jacobsthal spinor conjugate $\widetilde{HSJ_n} = j C \overline{HSJ_n}$. -/
theorem spinorConj_hsj (n : ℕ) :
    spinorConj (hsj R n) =
      ![⟨-jacobsthal R (n + 2), -jacobsthal R (n + 1)⟩,
        ⟨jacobsthal R (n + 3), -jacobsthal R n⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorConj (hsj R n) 0 = ⟨-jacobsthal R (n + 2), -jacobsthal R (n + 1)⟩
    rw [spinorConj_zero, hsj_one_coord, SplitComplex.star_mk]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · change spinorConj (hsj R n) 1 = ⟨jacobsthal R (n + 3), -jacobsthal R n⟩
    rw [spinorConj_one, hsj_zero_coord, SplitComplex.star_mk]
    exact QuadraticAlgebra.ext (by simp) (by simp)

/-- Mate $\check{HSJ_n} = -C \overline{HSJ_n}$ of the hyperbolic Jacobsthal spinor. -/
theorem spinorMate_hsj (n : ℕ) :
    spinorMate (hsj R n) =
      ![⟨jacobsthal R (n + 1), jacobsthal R (n + 2)⟩,
        ⟨jacobsthal R n, -jacobsthal R (n + 3)⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorMate (hsj R n) 0 = ⟨jacobsthal R (n + 1), jacobsthal R (n + 2)⟩
    rw [spinorMate_zero, hsj_one_coord, SplitComplex.star_mk]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · change spinorMate (hsj R n) 1 = ⟨jacobsthal R n, -jacobsthal R (n + 3)⟩
    rw [spinorMate_one, hsj_zero_coord, SplitComplex.star_mk]

/-- Definitional unfolding of `HyperbolicSpinor.spinorA`. -/
theorem spinorA_def : spinorA R = ![⟨1, 8⟩, ⟨-2, 4⟩] := rfl

/-- Definitional unfolding of `HyperbolicSpinor.spinorB`. -/
theorem spinorB_def : spinorB R = ![⟨1, -1⟩, ⟨1, 1⟩] := rfl

@[simp, grind =]
theorem spinorA_zero : spinorA R 0 = ⟨1, 8⟩ := rfl

@[simp, grind =]
theorem spinorA_one : spinorA R 1 = ⟨-2, 4⟩ := rfl

@[simp, grind =]
theorem spinorB_zero : spinorB R 0 = ⟨1, -1⟩ := rfl

@[simp, grind =]
theorem spinorB_one : spinorB R 1 = ⟨1, 1⟩ := rfl

end HSJLemmas

end HSJDef

/-! ### 3. Binet formula (Theorem 3.2, repaired) -/

section Binet

/-- Division-free Binet formula for hyperbolic Jacobsthal spinors over any commutative ring `R`:
$3 \cdot HSJ_n = 2^n A - (-1)^n B$ where $A = [1+8j, -2+4j]^T$ and $B = [1-j, 1+j]^T$. -/
theorem three_smul_hsj {R : Type*} [CommRing R] (n : ℕ) :
    (3 : R) • hsj R n = (2 : R) ^ n • spinorA R - (-1 : R) ^ n • spinorB R := by
  refine funext fun i ↦ ?_
  have h0 := three_mul_jacobsthal_eq (R := R) n
  have h1 := three_mul_jacobsthal_eq (R := R) (n + 1)
  have h2 := three_mul_jacobsthal_eq (R := R) (n + 2)
  have h3 := three_mul_jacobsthal_eq (R := R) (n + 3)
  fin_cases i
  · change (3 : R) • hsj R n 0 = ((2 : R) ^ n • spinorA R - (-1 : R) ^ n • spinorB R) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsj_zero_coord, Pi.sub_apply, Pi.smul_apply, spinorA_zero, spinorB_zero,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub, smul_eq_mul]
      rw [h0]; ring
    · simp only [hsj_zero_coord, Pi.sub_apply, Pi.smul_apply, spinorA_zero, spinorB_zero,
        QuadraticAlgebra.im_smul, QuadraticAlgebra.im_sub, smul_eq_mul]
      rw [h3]; ring
  · change (3 : R) • hsj R n 1 = ((2 : R) ^ n • spinorA R - (-1 : R) ^ n • spinorB R) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsj_one_coord, Pi.sub_apply, Pi.smul_apply, spinorA_one, spinorB_one,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub, smul_eq_mul]
      rw [mul_neg, h1]; ring
    · simp only [hsj_one_coord, Pi.sub_apply, Pi.smul_apply, spinorA_one, spinorB_one,
        QuadraticAlgebra.im_smul, QuadraticAlgebra.im_sub, smul_eq_mul]
      rw [h2]; ring

/-- Binet formula for hyperbolic Jacobsthal spinors over a field `K` with `3 ≠ 0`:
$HSJ_n = \frac{1}{3} (2^n [1+8j, -2+4j]^T - (-1)^n [1-j, 1+j]^T)$. -/
theorem hsj_binet {K : Type*} [Field K] [NeZero (3 : K)] (n : ℕ) :
    hsj K n = (3 : K)⁻¹ • ((2 : K) ^ n • spinorA K - (-1 : K) ^ n • spinorB K) := by
  rw [← three_smul_hsj, inv_smul_smul₀ (NeZero.ne (3 : K))]

/-- Counterexample to the coefficient $[1+8j, 4j]^T$ in the Binet formula for $HSJ_n$: at $n = 0$
over `ℝ`, the expression has second component $-1/3 + j \neq -1 + j = HSJ_0[1]$. -/
theorem hsj_binet_paper_counterexample :
    let spinorAPaper : HyperbolicSpinor ℝ := ![⟨1, 8⟩, ⟨0, 4⟩]
    (3 : ℝ)⁻¹ • ((2 : ℝ) ^ 0 • spinorAPaper - (-1 : ℝ) ^ 0 • spinorB ℝ) ≠ hsj ℝ 0 := by
  dsimp only
  intro h
  have h1re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 1).re) h
  simp only [pow_zero, one_smul, Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_one, spinorB_one,
    hsj_zero, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub, smul_eq_mul] at h1re
  norm_num at h1re

end Binet

/-! ### 4. Formal and analytic generating functions (Theorem 3.3, repaired) -/

section GeneratingFunction

private lemma hsj_one_sub_hsj_zero {R : Type*} [CommRing R] :
    hsj R 1 - hsj R 0 = ![⟨1, 2⟩, ⟨0, 2⟩] := by
  rw [hsj_one, hsj_zero]
  refine funext fun i ↦ ?_
  fin_cases i <;> exact QuadraticAlgebra.ext (by simp) (by simp; ring)

/-- Polynomial numerator equation for the formal power series generating function of `hsj R`:
$(1 - X - 2 X^2) \sum_{n=0}^{\infty} HSJ_n X^n = [3j, -1+j]^T + X[1+2j, 2j]^T$. -/
theorem hsj_powerSeries_mul {R : Type*} [CommRing R] :
    (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 : (HyperbolicSpinor R)⟦X⟧) *
        PowerSeries.mk (hsj R) =
      PowerSeries.C ![⟨0, 3⟩, ⟨-1, 1⟩] + PowerSeries.C ![⟨1, 2⟩, ⟨0, 2⟩] * PowerSeries.X := by
  have hsol : (LinearRecurrence.orderTwo (algebraMap R (HyperbolicSpinor R) 1)
      (algebraMap R (HyperbolicSpinor R) (-2))).IsSolution (hsj R) := by
    simpa only [map_one, map_neg, map_ofNat] using isSolution_orderTwo_hsj (R := R)
  have h := spinor_orderTwo_powerSeries_mul hsol
  have hlin :
      1 - PowerSeries.C (algebraMap R (HyperbolicSpinor R) 1) * PowerSeries.X +
          PowerSeries.C (algebraMap R (HyperbolicSpinor R) (-2)) * PowerSeries.X ^ 2 =
        (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 : (HyperbolicSpinor R)⟦X⟧) := by
    simp only [map_one, map_neg, map_ofNat, one_mul, neg_mul]
    ring
  rw [hlin, one_smul, hsj_one_sub_hsj_zero, hsj_zero] at h
  exact h

/-- Explicit inverse formal power series formula for `PowerSeries.mk (hsj R)` via
`LinearRecurrence.mk_eq_coe_numeratorPoly_mul_inv`. -/
theorem hsj_powerSeries_eq_mul_inv {R : Type*} [CommRing R] :
    PowerSeries.mk (hsj R) =
      ((Polynomial.C ![⟨0, 3⟩, ⟨-1, 1⟩] +
          Polynomial.C ![⟨1, 2⟩, ⟨0, 2⟩] * Polynomial.X :
          (HyperbolicSpinor R)[X]) : (HyperbolicSpinor R)⟦X⟧) *
        ↑((LinearRecurrence.orderTwo (1 : HyperbolicSpinor R)
          (-2)).isUnit_coe_denomPoly.unit⁻¹) := by
  have h := LinearRecurrence.mk_eq_coe_numeratorPoly_mul_inv (isSolution_orderTwo_hsj (R := R))
  rw [orderTwo_numeratorPoly, one_mul, hsj_one_sub_hsj_zero, hsj_zero] at h
  exact h

/-- Coordinate summability of the real power series $\sum_{n=0}^{\infty} x^n HSJ_n$ for
$|x| < 1/2$. -/
theorem hsj_summable_real {x : ℝ} (hx : |x| < 1 / 2) (i : Fin 2) :
    Summable (fun n : ℕ ↦ (x ^ n • hsj ℝ n i).re) ∧
    Summable (fun n : ℕ ↦ (x ^ n • hsj ℝ n i).im) := by
  have hrec : ∀ n : ℕ, hsj ℝ (n + 2) = (1 : ℝ) • hsj ℝ (n + 1) - (-2 : ℝ) • hsj ℝ n := by
    intro n
    rw [hsj_add_two, one_smul, neg_smul, sub_neg_eq_add]
  have hbound : |(1 : ℝ) * x| + |(-2 : ℝ)| * x ^ 2 < 1 := by
    have h2 : x ^ 2 < (1 / 2) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    norm_num
    nlinarith [abs_nonneg x]
  exact (spinor_orderTwo_tsum_eq hrec hbound).1 i

/-- Convergent real-analytic generating function for `hsj ℝ` on the disk $|x| < 1/2$:
$\sum_{n=0}^{\infty} x^n HSJ_n = \frac{1}{1 - x - 2x^2} ([3j, -1+j]^T + x[1+2j, 2j]^T)$. -/
theorem hsj_tsum_real {x : ℝ} (hx : |x| < 1 / 2) :
    (fun i : Fin 2 ↦
      (⟨∑' n : ℕ, (x ^ n • hsj ℝ n i).re,
        ∑' n : ℕ, (x ^ n • hsj ℝ n i).im⟩ : SplitComplex ℝ)) =
      (1 - x - 2 * x ^ 2)⁻¹ • (![⟨0, 3⟩, ⟨-1, 1⟩] + x • ![⟨1, 2⟩, ⟨0, 2⟩]) := by
  have hrec : ∀ n : ℕ, hsj ℝ (n + 2) = (1 : ℝ) • hsj ℝ (n + 1) - (-2 : ℝ) • hsj ℝ n := by
    intro n
    rw [hsj_add_two, one_smul, neg_smul, sub_neg_eq_add]
  have hbound : |(1 : ℝ) * x| + |(-2 : ℝ)| * x ^ 2 < 1 := by
    have h2 : x ^ 2 < (1 / 2) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    norm_num
    nlinarith [abs_nonneg x]
  have hts := (spinor_orderTwo_tsum_eq hrec hbound).2
  have hden : 1 - (1 : ℝ) * x + (-2 : ℝ) * x ^ 2 = 1 - x - 2 * x ^ 2 := by ring
  rwa [hden, one_smul, hsj_one_sub_hsj_zero, hsj_zero] at hts

/-- Counterexample to the generating-function numerator $x[3j, -1+2j]^T - [1+8j, -2+4j]^T$ for
$HSJ_n$: at $x = 0$ over `ℝ`, the expression evaluates to $-[1+8j, -2+4j]^T \neq HSJ_0$. -/
theorem hsj_gf_paper_counterexample :
    let x : ℝ := 0
    (1 - x - 2 * x ^ 2)⁻¹ • (x • (![⟨0, 3⟩, ⟨-1, 2⟩] : HyperbolicSpinor ℝ) - spinorA ℝ) ≠
      hsj ℝ 0 := by
  dsimp only
  intro h
  have h0re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re) h
  simp only [mul_zero, sq, sub_zero, inv_one, one_smul, zero_smul, zero_sub, Pi.neg_apply,
    spinorA_zero, hsj_zero, Matrix.cons_val_zero, QuadraticAlgebra.re_neg] at h0re
  norm_num at h0re

end GeneratingFunction

/-! ### 5. Finite sums, symmetric index, adjacent sum, and parity sums (Theorems 3.4--3.7) -/

section Identities

/-- Division-free telescoping sum identity over any commutative ring `R`:
$2 \sum_{s=0}^t HSJ_{n+s} = HSJ_{n+t+2} - HSJ_{n+1}$. -/
theorem two_smul_sum_hsj_range {R : Type*} [CommRing R] (n t : ℕ) :
    (2 : R) • ∑ s ∈ Finset.range (t + 1), hsj R (n + s) =
      hsj R (n + t + 2) - hsj R (n + 1) := by
  have hstep (k : ℕ) : (2 : R) • hsj R k = hsj R (k + 2) - hsj R (k + 1) := by
    rw [hsj_add_two]; module
  rw [Finset.smul_sum]
  calc
    ∑ s ∈ Finset.range (t + 1), (2 : R) • hsj R (n + s)
      = ∑ s ∈ Finset.range (t + 1), (hsj R (n + (s + 1) + 1) - hsj R (n + s + 1)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hstep (n + s), show n + (s + 1) + 1 = n + s + 2 by omega]
    _ = hsj R (n + (t + 1) + 1) - hsj R (n + 0 + 1) :=
          Finset.sum_range_sub (fun s ↦ hsj R (n + s + 1)) (t + 1)
    _ = hsj R (n + t + 2) - hsj R (n + 1) := by
          simp only [add_zero]
          rw [show n + (t + 1) + 1 = n + t + 2 by omega]

/-- Telescoping sum identity over any field `K` with `2 ≠ 0`:
$\sum_{s=0}^t HSJ_{n+s} = \frac{1}{2} (HSJ_{n+t+2} - HSJ_{n+1})$. -/
theorem sum_hsj_range {K : Type*} [Field K] [NeZero (2 : K)] (n t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), hsj K (n + s) =
      (2 : K)⁻¹ • (hsj K (n + t + 2) - hsj K (n + 1)) := by
  rw [← two_smul_sum_hsj_range, inv_smul_smul₀ (NeZero.ne (2 : K))]

/-- Division-free partial sum identity from index $1$ over any commutative ring `R`:
$2 \sum_{s=1}^n HSJ_s = HSJ_{n+2} - HSJ_2$. -/
theorem two_smul_sum_hsj_Icc {R : Type*} [CommRing R] (n : ℕ) :
    (2 : R) • ∑ s ∈ Finset.Icc 1 n, hsj R s = hsj R (n + 2) - hsj R 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsum :
        ∑ s ∈ Finset.Icc 1 (m + 1), hsj R s =
          ∑ s ∈ Finset.range (m + 1), hsj R (1 + s) := by
      refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        omega
      · intro s hs
        rw [Finset.mem_range] at hs
        exact ⟨1 + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs
        rw [Finset.mem_Icc] at hs
        rw [show 1 + (s - 1) = s by omega]
    rw [hsum, two_smul_sum_hsj_range 1 m]
    rw [show 1 + m + 2 = m + 1 + 2 by omega]

/-- Partial sum identity from index $1$ over any field `K` with `2 ≠ 0`:
$\sum_{s=1}^n HSJ_s = \frac{1}{2} (HSJ_{n+2} - HSJ_2)$. -/
theorem sum_hsj_Icc {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, hsj K s = (2 : K)⁻¹ • (hsj K (n + 2) - hsj K 2) := by
  rw [← two_smul_sum_hsj_Icc, inv_smul_smul₀ (NeZero.ne (2 : K))]

private lemma neg_one_pow_add_add_sub {R : Type*} [CommRing R] {n r : ℕ} (hrn : r ≤ n) :
    (-1 : R) ^ (n + r) + (-1 : R) ^ (n - r) = 2 * (-1 : R) ^ (n - r) := by
  have h1 : n + r = (n - r) + 2 * r := by omega
  rw [h1, pow_add, pow_mul]
  norm_num
  ring

private lemma neg_one_pow_add_sub_sub {R : Type*} [CommRing R] {n r : ℕ} (hrn : r ≤ n) :
    (-1 : R) ^ (n + r) - (-1 : R) ^ (n - r) = 0 := by
  have h1 : n + r = (n - r) + 2 * r := by omega
  rw [h1, pow_add, pow_mul]
  norm_num

/-- Division-free symmetric index sum identity on `ℕ`: for $r \le n$ over any commutative ring `R`,
$3 (HSJ_{n+r} + HSJ_{n-r}) = (2^{n-r} + 2^{n+r}) A - 2 (-1)^{n-r} B$. -/
theorem three_smul_hsj_add_add_sub {R : Type*} [CommRing R] {n r : ℕ} (hrn : r ≤ n) :
    (3 : R) • (hsj R (n + r) + hsj R (n - r)) =
      ((2 : R) ^ (n - r) + (2 : R) ^ (n + r)) • spinorA R -
        (2 * (-1 : R) ^ (n - r)) • spinorB R := by
  rw [smul_add, three_smul_hsj (n + r), three_smul_hsj (n - r)]
  have hneg := neg_one_pow_add_add_sub (R := R) hrn
  calc
    ((2 : R) ^ (n + r) • spinorA R - (-1 : R) ^ (n + r) • spinorB R) +
        ((2 : R) ^ (n - r) • spinorA R - (-1 : R) ^ (n - r) • spinorB R)
      = ((2 : R) ^ (n - r) + (2 : R) ^ (n + r)) • spinorA R -
          ((-1 : R) ^ (n + r) + (-1 : R) ^ (n - r)) • spinorB R := by module
    _ = ((2 : R) ^ (n - r) + (2 : R) ^ (n + r)) • spinorA R -
          (2 * (-1 : R) ^ (n - r)) • spinorB R := by rw [hneg]

/-- Symmetric index sum identity on `ℕ` over a field `K` with `3 ≠ 0`: for $r \le n$,
$HSJ_{n+r} + HSJ_{n-r} = \frac{1}{3} ((2^{n-r} + 2^{n+r}) A - 2 (-1)^{n-r} B)$. -/
theorem hsj_add_add_hsj_sub {K : Type*} [Field K] [NeZero (3 : K)] {n r : ℕ} (hrn : r ≤ n) :
    hsj K (n + r) + hsj K (n - r) =
      (3 : K)⁻¹ •
        (((2 : K) ^ (n - r) + (2 : K) ^ (n + r)) • spinorA K -
          (2 * (-1 : K) ^ (n - r)) • spinorB K) := by
  rw [← three_smul_hsj_add_add_sub hrn, inv_smul_smul₀ (NeZero.ne (3 : K))]

/-- Division-free symmetric index difference identity on `ℕ`: for $r \le n$ over any commutative
ring `R`, $3 (HSJ_{n+r} - HSJ_{n-r}) = 2^{n-r} (2^{2r} - 1) A$. -/
theorem three_smul_hsj_add_sub_sub {R : Type*} [CommRing R] {n r : ℕ} (hrn : r ≤ n) :
    (3 : R) • (hsj R (n + r) - hsj R (n - r)) =
      ((2 : R) ^ (n - r) * ((2 : R) ^ (2 * r) - 1)) • spinorA R := by
  rw [smul_sub, three_smul_hsj (n + r), three_smul_hsj (n - r)]
  have hneg := neg_one_pow_add_sub_sub (R := R) hrn
  have h2 : (2 : R) ^ (n + r) - (2 : R) ^ (n - r) =
      (2 : R) ^ (n - r) * ((2 : R) ^ (2 * r) - 1) := by
    have hidx : n + r = (n - r) + 2 * r := by omega
    rw [hidx, pow_add]
    ring
  calc
    ((2 : R) ^ (n + r) • spinorA R - (-1 : R) ^ (n + r) • spinorB R) -
        ((2 : R) ^ (n - r) • spinorA R - (-1 : R) ^ (n - r) • spinorB R)
      = ((2 : R) ^ (n + r) - (2 : R) ^ (n - r)) • spinorA R -
          ((-1 : R) ^ (n + r) - (-1 : R) ^ (n - r)) • spinorB R := by module
    _ = ((2 : R) ^ (n - r) * ((2 : R) ^ (2 * r) - 1)) • spinorA R := by
          rw [hneg, zero_smul, sub_zero, h2]

/-- Symmetric index difference identity on `ℕ` over a field `K` with `3 ≠ 0`: for $r \le n$,
$HSJ_{n+r} - HSJ_{n-r} = \frac{1}{3} 2^{n-r} (2^{2r} - 1) A$. -/
theorem hsj_add_sub_hsj_sub {K : Type*} [Field K] [NeZero (3 : K)] {n r : ℕ} (hrn : r ≤ n) :
    hsj K (n + r) - hsj K (n - r) =
      (3 : K)⁻¹ • (((2 : K) ^ (n - r) * ((2 : K) ^ (2 * r) - 1)) • spinorA K) := by
  rw [← three_smul_hsj_add_sub_sub hrn, inv_smul_smul₀ (NeZero.ne (3 : K))]

/-- Integer-indexed Jacobsthal sequence $J_n = (2^n - (-1)^n)/3$ for $n \in \mathbb{Z}$ over a
field `K` (satisfying `jacobsthalInt K n = jacobsthal K n` on `ℕ` when `3 ≠ 0`). -/
def jacobsthalInt (K : Type*) [Field K] (n : ℤ) : K :=
  ((2 : K) ^ n - (-1 : K) ^ n) / 3

/-- Definitional unfolding of `HyperbolicSpinor.jacobsthalInt`. -/
theorem jacobsthalInt_def {K : Type*} [Field K] (n : ℤ) :
    jacobsthalInt K n = ((2 : K) ^ n - (-1 : K) ^ n) / 3 := rfl

/-- On nonnegative integer indices, `jacobsthalInt K n` agrees with `jacobsthal K n`. -/
theorem jacobsthalInt_natCast {K : Type*} [Field K] [NeZero (3 : K)] (n : ℕ) :
    jacobsthalInt K (n : ℤ) = jacobsthal K n := by
  rw [jacobsthalInt_def, zpow_natCast, zpow_natCast, ← three_mul_jacobsthal_eq]
  field_simp [NeZero.ne (3 : K)]

/-- Integer-indexed hyperbolic Jacobsthal spinor $HSJ_n$ for all $n \in \mathbb{Z}$ over a field
`K` (satisfying the Binet formula when `2 ≠ 0` and `3 ≠ 0`). -/
def hsjZ (K : Type*) [Field K] (n : ℤ) : HyperbolicSpinor K :=
  ![⟨jacobsthalInt K n, jacobsthalInt K (n + 3)⟩,
    ⟨-jacobsthalInt K (n + 1), jacobsthalInt K (n + 2)⟩]

/-- Definitional unfolding of `HyperbolicSpinor.hsjZ`. -/
theorem hsjZ_def {K : Type*} [Field K] (n : ℤ) :
    hsjZ K n =
      ![⟨jacobsthalInt K n, jacobsthalInt K (n + 3)⟩,
        ⟨-jacobsthalInt K (n + 1), jacobsthalInt K (n + 2)⟩] := rfl

@[simp, grind =]
theorem hsjZ_zero_coord {K : Type*} [Field K] (n : ℤ) :
    hsjZ K n 0 = ⟨jacobsthalInt K n, jacobsthalInt K (n + 3)⟩ := rfl

@[simp, grind =]
theorem hsjZ_one_coord {K : Type*} [Field K] (n : ℤ) :
    hsjZ K n 1 = ⟨-jacobsthalInt K (n + 1), jacobsthalInt K (n + 2)⟩ := rfl

/-- On nonnegative integer indices, `hsjZ K (n : ℤ)` agrees with `hsj K n`. -/
theorem hsjZ_natCast {K : Type*} [Field K] [NeZero (3 : K)] (n : ℕ) :
    hsjZ K (n : ℤ) = hsj K n := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjZ K (n : ℤ) 0 = hsj K n 0
    rw [hsjZ_zero_coord, hsj_zero_coord, jacobsthalInt_natCast,
      show (n : ℤ) + 3 = ((n + 3 : ℕ) : ℤ) by omega, jacobsthalInt_natCast]
  · change hsjZ K (n : ℤ) 1 = hsj K n 1
    rw [hsjZ_one_coord, hsj_one_coord,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega,
      jacobsthalInt_natCast, jacobsthalInt_natCast]

/-- Binet formula for the integer-indexed hyperbolic Jacobsthal spinor `hsjZ K n` for all
$n \in \mathbb{Z}$. -/
theorem hsjZ_binet {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)] (n : ℤ) :
    hsjZ K n = (3 : K)⁻¹ • ((2 : K) ^ n • spinorA K - (-1 : K) ^ n • spinorB K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  have hz1 : (2 : K) ^ (n + 1) = 2 * (2 : K) ^ n := by rw [zpow_add₀ h2, zpow_one]; ring
  have hz2 : (2 : K) ^ (n + 2) = 4 * (2 : K) ^ n := by
    rw [zpow_add₀ h2, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]; norm_num; ring
  have hz3 : (2 : K) ^ (n + 3) = 8 * (2 : K) ^ n := by
    rw [zpow_add₀ h2, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; norm_num; ring
  have hn1 : (-1 : K) ^ (n + 1) = -(-1 : K) ^ n := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hn2 : (-1 : K) ^ (n + 2) = (-1 : K) ^ n := by
    rw [zpow_add₀ (by norm_num), show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]; norm_num
  have hn3 : (-1 : K) ^ (n + 3) = -(-1 : K) ^ n := by
    rw [zpow_add₀ (by norm_num), show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; norm_num
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjZ K n 0 =
        ((3 : K)⁻¹ • ((2 : K) ^ n • spinorA K - (-1 : K) ^ n • spinorB K)) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjZ_zero_coord, jacobsthalInt_def, Pi.smul_apply, Pi.sub_apply, spinorA_zero,
        spinorB_zero, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub, smul_eq_mul]
      field_simp [h3]
    · simp only [hsjZ_zero_coord, jacobsthalInt_def, Pi.smul_apply, Pi.sub_apply, spinorA_zero,
        spinorB_zero, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_sub, smul_eq_mul]
      rw [hz3, hn3]
      field_simp [h3]
  · change hsjZ K n 1 =
        ((3 : K)⁻¹ • ((2 : K) ^ n • spinorA K - (-1 : K) ^ n • spinorB K)) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjZ_one_coord, jacobsthalInt_def, Pi.smul_apply, Pi.sub_apply, spinorA_one,
        spinorB_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub, smul_eq_mul]
      rw [hz1, hn1]
      field_simp [h3]
      ring
    · simp only [hsjZ_one_coord, jacobsthalInt_def, Pi.smul_apply, Pi.sub_apply, spinorA_one,
        spinorB_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_sub, smul_eq_mul]
      rw [hz2, hn2]
      field_simp [h3]

/-- Integer-indexed symmetric index sum identity for all $n, r \in \mathbb{Z}$ over a field `K`
with `2 ≠ 0` and `3 ≠ 0`. -/
theorem hsjZ_add_add_hsjZ_sub {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)] (n r : ℤ) :
    hsjZ K (n + r) + hsjZ K (n - r) =
      (3 : K)⁻¹ •
        (((2 : K) ^ (n - r) + (2 : K) ^ (n + r)) • spinorA K -
          (2 * (-1 : K) ^ (n - r)) • spinorB K) := by
  rw [hsjZ_binet (n + r), hsjZ_binet (n - r)]
  have hneg : (-1 : K) ^ (n + r) + (-1 : K) ^ (n - r) = 2 * (-1 : K) ^ (n - r) := by
    have hidx : n + r = (n - r) + 2 * r := by ring
    rw [hidx, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
    ring
  calc
    (3 : K)⁻¹ • ((2 : K) ^ (n + r) • spinorA K - (-1 : K) ^ (n + r) • spinorB K) +
        (3 : K)⁻¹ • ((2 : K) ^ (n - r) • spinorA K - (-1 : K) ^ (n - r) • spinorB K)
      = (3 : K)⁻¹ •
          (((2 : K) ^ (n - r) + (2 : K) ^ (n + r)) • spinorA K -
            ((-1 : K) ^ (n + r) + (-1 : K) ^ (n - r)) • spinorB K) := by module
    _ = (3 : K)⁻¹ •
          (((2 : K) ^ (n - r) + (2 : K) ^ (n + r)) • spinorA K -
            (2 * (-1 : K) ^ (n - r)) • spinorB K) := by rw [hneg]

/-- Integer-indexed symmetric index difference identity for all $n, r \in \mathbb{Z}$ over a field
`K` with `2 ≠ 0` and `3 ≠ 0`. -/
theorem hsjZ_add_sub_hsjZ_sub {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)] (n r : ℤ) :
    hsjZ K (n + r) - hsjZ K (n - r) =
      (3 : K)⁻¹ • (((2 : K) ^ (n - r) * ((2 : K) ^ (2 * r) - 1)) • spinorA K) := by
  rw [hsjZ_binet (n + r), hsjZ_binet (n - r)]
  have h2 : (2 : K) ^ (n + r) - (2 : K) ^ (n - r) =
      (2 : K) ^ (n - r) * ((2 : K) ^ (2 * r) - 1) := by
    have hidx : n + r = (n - r) + 2 * r := by ring
    rw [hidx, zpow_add₀ (NeZero.ne (2 : K))]
    ring
  have hneg : (-1 : K) ^ (n + r) - (-1 : K) ^ (n - r) = 0 := by
    have hidx : n + r = (n - r) + 2 * r := by ring
    rw [hidx, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  calc
    (3 : K)⁻¹ • ((2 : K) ^ (n + r) • spinorA K - (-1 : K) ^ (n + r) • spinorB K) -
        (3 : K)⁻¹ • ((2 : K) ^ (n - r) • spinorA K - (-1 : K) ^ (n - r) • spinorB K)
      = (3 : K)⁻¹ •
          (((2 : K) ^ (n + r) - (2 : K) ^ (n - r)) • spinorA K -
            ((-1 : K) ^ (n + r) - (-1 : K) ^ (n - r)) • spinorB K) := by module
    _ = (3 : K)⁻¹ • (((2 : K) ^ (n - r) * ((2 : K) ^ (2 * r) - 1)) • spinorA K) := by
          rw [hneg, zero_smul, sub_zero, h2]

/-- Counterexamples to the symmetric sum formula for $HSJ_{n+r} + HSJ_{n-r}$: at $n = 1, r = 1$
over `ℝ`, the transposed vector $[8+j, 2+4j]^T$ differs from $HSJ_2 + HSJ_0$; and at $n = 2,
r = 2$ over `ℝ`, using $(-1)^{n-1}$ in place of $(-1)^{n-r}$ with the corrected `spinorA ℝ`
differs from $HSJ_4 + HSJ_0$. -/
theorem hsj_add_paper_counterexample :
    (let n : ℕ := 1
     let r : ℕ := 1
     let spinorWrong : HyperbolicSpinor ℝ := ![⟨8, 1⟩, ⟨2, 4⟩]
     (3 : ℝ)⁻¹ •
         (((2 : ℝ) ^ (n - r) + (2 : ℝ) ^ (n + r)) • spinorWrong -
           (2 * (-1 : ℝ) ^ (n - 1)) • spinorB ℝ) ≠
       hsj ℝ (n + r) + hsj ℝ (n - r)) ∧
    (let n : ℕ := 2
     let r : ℕ := 2
     (3 : ℝ)⁻¹ •
         (((2 : ℝ) ^ (n - r) + (2 : ℝ) ^ (n + r)) • spinorA ℝ -
           (2 * (-1 : ℝ) ^ (n - 1)) • spinorB ℝ) ≠
       hsj ℝ (n + r) + hsj ℝ (n - r)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    intro h
    have h0re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re) h
    simp only [Nat.sub_self, pow_zero, Nat.reduceAdd, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, Matrix.cons_val_zero, spinorB_zero, hsj_zero_coord, jacobsthal_two,
      jacobsthal_zero, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add,
      smul_eq_mul] at h0re
    norm_num at h0re
  · dsimp only
    intro h
    have h0re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re) h
    have hrep := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re)
      (hsj_add_add_hsj_sub (K := ℝ) (n := 2) (r := 2) le_rfl)
    simp only [Nat.reduceSub, pow_one, Nat.reduceAdd, Nat.sub_self, pow_zero, Pi.smul_apply,
      Pi.sub_apply, spinorA_zero, spinorB_zero, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_sub,
      smul_eq_mul] at h0re hrep
    linarith

/-- Adjacent sum identity: $HSJ_{n+1} + HSJ_n = 2^n [1+8j, -2+4j]^T$ for all
$n \in \mathbb{N}$. -/
theorem hsj_succ_add_hsj {R : Type*} [CommRing R] (n : ℕ) :
    hsj R (n + 1) + hsj R n = (2 : R) ^ n • spinorA R := by
  have h0 := jacobsthal_succ_add_jacobsthal (R := R) n
  have h1 := jacobsthal_succ_add_jacobsthal (R := R) (n + 1)
  have h2 := jacobsthal_succ_add_jacobsthal (R := R) (n + 2)
  have h3 := jacobsthal_succ_add_jacobsthal (R := R) (n + 3)
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsj R (n + 1) 0 + hsj R n 0 = ((2 : R) ^ n • spinorA R) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsj_zero_coord, Pi.smul_apply, spinorA_zero,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [h0]; ring
    · simp only [hsj_zero_coord, Pi.smul_apply, spinorA_zero,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [h3]; ring
  · change hsj R (n + 1) 1 + hsj R n 1 = ((2 : R) ^ n • spinorA R) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsj_one_coord, Pi.smul_apply, spinorA_one,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [show -jacobsthal R (n + 1 + 1) + -jacobsthal R (n + 1) =
        -(jacobsthal R (n + 1 + 1) + jacobsthal R (n + 1)) by ring, h1]
      ring
    · simp only [hsj_one_coord, Pi.smul_apply, spinorA_one,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [h2]; ring

/-- Counterexample to the vector $[1+8j, 4j]^T$ in the adjacent sum $HSJ_{n+1} + HSJ_n$: at
$n = 1$ over `ℝ`, the second component has real part
$0 \neq -4 = (HSJ_2 + HSJ_1)[1].\mathrm{re}$. -/
theorem hsj_succ_add_paper_counterexample :
    let spinorAPaper : HyperbolicSpinor ℝ := ![⟨1, 8⟩, ⟨0, 4⟩]
    (2 : ℝ) ^ 1 • spinorAPaper ≠ hsj ℝ 2 + hsj ℝ 1 := by
  dsimp only
  intro h
  have h1re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 1).re) h
  simp only [pow_one, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_one, hsj_two, hsj_one,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, smul_eq_mul] at h1re
  norm_num at h1re

private lemma hsj_four_sub_two_hsj_three {R : Type*} [CommRing R] :
    hsj R 4 - (2 : R) • hsj R 3 = -spinorB R := by
  have h3 : hsj R 3 = hsj R 2 + (2 : R) • hsj R 1 := hsj_add_two 1
  have h4 : hsj R 4 = hsj R 3 + (2 : R) • hsj R 2 := hsj_add_two 2
  rw [h4, h3, hsj_two, hsj_one, spinorB_def]
  refine funext fun i ↦ ?_
  fin_cases i
  · exact QuadraticAlgebra.ext (by simp; ring) (by simp; ring)
  · exact QuadraticAlgebra.ext (by simp; ring) (by simp; ring)

/-- Division-free even-index partial sum identity over any commutative ring `R`:
$3 \sum_{i=1}^n HSJ_{2i} = 2 HSJ_{2n+1} + HSJ_2 - (2n + 1) HSJ_3 + n HSJ_4$. -/
theorem three_smul_sum_hsj_even {R : Type*} [CommRing R] (n : ℕ) :
    (3 : R) • ∑ i ∈ Finset.Icc 1 n, hsj R (2 * i) =
      (2 : R) • hsj R (2 * n + 1) +
        (hsj R 2 - ((2 * (n : R) + 1) • hsj R 3) + (n : R) • hsj R 4) := by
  induction n with
  | zero =>
    have hrec := hsj_add_two (R := R) 1
    have h2 : (2 : R) • hsj R 1 + hsj R 2 - hsj R 3 = 0 := by
      rw [show (1 + 2 : ℕ) = 3 by rfl] at hrec
      rw [hrec]
      module
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, smul_zero,
      mul_zero, zero_add, Nat.cast_zero, one_smul, zero_smul, add_zero]
    rw [show (2 : R) • hsj R 1 + (hsj R 2 - hsj R 3) =
        (2 : R) • hsj R 1 + hsj R 2 - hsj R 3 by module, h2]
  | succ k ih =>
    have hsplit :
        ∑ i ∈ Finset.Icc 1 (k + 1), hsj R (2 * i) =
          ∑ i ∈ Finset.Icc 1 k, hsj R (2 * i) + hsj R (2 * (k + 1)) := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      rw [add_comm]
    have hbinet_step :
        (3 : R) • hsj R (2 * (k + 1)) =
          (2 : R) • hsj R (2 * (k + 1) + 1) - (2 : R) • hsj R (2 * k + 1) +
            (hsj R 4 - (2 : R) • hsj R 3) := by
      have hdiff :
          hsj R (2 * (k + 1) + 1) - hsj R (2 * k + 1) =
            hsj R (2 * k + 2) + hsj R (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, hsj_add_two]
        module
      have hA :
          (2 : R) • hsj R (2 * (k + 1) + 1) - (2 : R) • hsj R (2 * k + 1) =
            (4 * (2 : R) ^ (2 * k)) • spinorA R := by
        rw [← smul_sub, hdiff, hsj_succ_add_hsj (2 * k + 1), smul_smul]
        congr 1
        rw [pow_succ']
        ring
      have hb : (-1 : R) ^ (2 * (k + 1)) = 1 := by
        rw [pow_mul]
        norm_num
      have h2k : (2 : R) ^ (2 * (k + 1)) = 4 * (2 : R) ^ (2 * k) := by
        rw [mul_add, mul_one, pow_add]
        norm_num
        ring
      rw [three_smul_hsj (2 * (k + 1)), h2k, hb, one_smul, hA, hsj_four_sub_two_hsj_three]
      module
    rw [hsplit, smul_add, ih, hbinet_step]
    push_cast
    module

/-- Even-index partial sum identity over a field `K` with `3 ≠ 0`:
$\sum_{i=1}^n HSJ_{2i} = \frac{2}{3} HSJ_{2n+1} +
\frac{1}{3} (HSJ_2 - (2n + 1) HSJ_3 + n HSJ_4)$. -/
theorem sum_hsj_even {K : Type*} [Field K] [NeZero (3 : K)] (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, hsj K (2 * i) =
      ((2 : K) / 3) • hsj K (2 * n + 1) +
        (3 : K)⁻¹ • (hsj K 2 - ((2 * (n : K) + 1) • hsj K 3) + (n : K) • hsj K 4) := by
  apply smul_right_injective (HyperbolicSpinor K) (NeZero.ne (3 : K))
  dsimp only
  rw [three_smul_sum_hsj_even, smul_add, smul_smul, smul_inv_smul₀ (NeZero.ne (3 : K)),
    mul_div_cancel₀ _ (NeZero.ne (3 : K))]

/-- Division-free odd-index partial sum identity over any commutative ring `R`:
$3 \sum_{i=1}^n HSJ_{2i-1} = 2 HSJ_{2n} - (n HSJ_4 - 2n HSJ_3 + 2 HSJ_0)$. -/
theorem three_smul_sum_hsj_odd {R : Type*} [CommRing R] (n : ℕ) :
    (3 : R) • ∑ i ∈ Finset.Icc 1 n, hsj R (2 * i - 1) =
      (2 : R) • hsj R (2 * n) -
        ((n : R) • hsj R 4 - (2 * (n : R)) • hsj R 3 + (2 : R) • hsj R 0) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ∑ i ∈ Finset.Icc 1 (k + 1), hsj R (2 * i - 1) =
          ∑ i ∈ Finset.Icc 1 k, hsj R (2 * i - 1) + hsj R (2 * (k + 1) - 1) := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      rw [add_comm]
    have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hbinet_step :
        (3 : R) • hsj R (2 * k + 1) =
          (2 : R) • hsj R (2 * (k + 1)) - (2 : R) • hsj R (2 * k) -
            (hsj R 4 - (2 : R) • hsj R 3) := by
      have hdiff :
          hsj R (2 * (k + 1)) - hsj R (2 * k) =
            hsj R (2 * k + 1) + hsj R (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, hsj_add_two]
        module
      have hA :
          (2 : R) • hsj R (2 * (k + 1)) - (2 : R) • hsj R (2 * k) =
            (2 * (2 : R) ^ (2 * k)) • spinorA R := by
        rw [← smul_sub, hdiff, hsj_succ_add_hsj (2 * k), smul_smul]
      have hb : (-1 : R) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      have h2k : (2 : R) ^ (2 * k + 1) = 2 * (2 : R) ^ (2 * k) := by
        rw [pow_succ']
      rw [three_smul_hsj (2 * k + 1), h2k, hb, neg_one_smul, sub_neg_eq_add, hA,
        hsj_four_sub_two_hsj_three]
      module
    rw [hsplit, hidx, smul_add, ih, hbinet_step]
    push_cast
    module

/-- Odd-index partial sum identity over a field `K` with `3 ≠ 0`:
$\sum_{i=1}^n HSJ_{2i-1} = \frac{2}{3} HSJ_{2n} -
\frac{1}{3} (n HSJ_4 - 2n HSJ_3 + 2 HSJ_0)$. -/
theorem sum_hsj_odd {K : Type*} [Field K] [NeZero (3 : K)] (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, hsj K (2 * i - 1) =
      ((2 : K) / 3) • hsj K (2 * n) -
        (3 : K)⁻¹ • ((n : K) • hsj K 4 - (2 * (n : K)) • hsj K 3 + (2 : K) • hsj K 0) := by
  apply smul_right_injective (HyperbolicSpinor K) (NeZero.ne (3 : K))
  dsimp only
  rw [three_smul_sum_hsj_odd, smul_sub, smul_smul, smul_inv_smul₀ (NeZero.ne (3 : K)),
    mul_div_cancel₀ _ (NeZero.ne (3 : K))]

end Identities

end HyperbolicSpinor

end Papers.arxiv_2403_14632
