module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selime Beyza Özçevik and Abdullah Dertli, "Hyperbolic Jacobsthal Spinor Sequences and Their
Mathematical Properties", arXiv:2403.14632v1, https://arxiv.org/abs/2403.14632v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_14632.JacobsthalSpinor

/-!
# Hyperbolic Jacobsthal--Lucas Spinor Sequence

This module formalizes Section 3 (second half, lines 351--500) of *Hyperbolic Jacobsthal Spinor
Sequences and Their Mathematical Properties* (`arXiv:2403.14632`), defining the hyperbolic
Jacobsthal--Lucas spinor sequence `hsjl R : ℕ → HyperbolicSpinor R` via the quaternion-to-spinor
isomorphism `quatToSpinor`, establishing injectivity, non-surjectivity, conjugates and mates
(Definition 3.8), the Binet formula (Theorem 3.9), formal and analytic generating functions
(Theorem 3.10, repaired), finite sum identity (Theorem 3.11), adjacent sum and symmetric-index
difference identities on `ℕ` and `ℤ` (Theorem 3.12, (2) repaired), combined `HSJL`--`HSJ` identities
(Theorem 3.13), and the mixed `HSJ`--`JL` product identity (Theorem 3.14).

## Main declarations

- `HyperbolicSpinor.hsjl`: hyperbolic Jacobsthal--Lucas spinor
  $HSJL_n = \chi(SJLQ_n) = [JL_n + j JL_{n+3}, -JL_{n+1} + j JL_{n+2}]^T$.
- `HyperbolicSpinor.hsjl_injective`, `HyperbolicSpinor.hsjl_not_surjective`,
  `HyperbolicSpinor.not_mem_span_hsjl`: injectivity over `[CharZero R]` and non-surjectivity over
  `[Nontrivial R]`.
- `HyperbolicSpinor.hsjlQuatConj`, `HyperbolicSpinor.spinorConjBar_hsjl`,
  `HyperbolicSpinor.spinorConj_hsjl`, `HyperbolicSpinor.spinorMate_hsjl`: conjugate and mate
  formulas (Definition 3.8).
- `HyperbolicSpinor.hsjl_binet`: Binet formula $HSJL_n = 2^n A + (-1)^n B$ (Theorem 3.9).
- `HyperbolicSpinor.hsjl_powerSeries_mul`, `HyperbolicSpinor.hsjl_powerSeries_eq_mul_inv`,
  `HyperbolicSpinor.hsjl_summable_real`, `HyperbolicSpinor.hsjl_tsum_real`: formal power series
  and real-analytic generating functions for `hsjl` (Theorem 3.10, repaired).
- `HyperbolicSpinor.two_smul_sum_hsjl_range`, `HyperbolicSpinor.sum_hsjl_range`: telescoping sum
  identity (Theorem 3.11).
- `HyperbolicSpinor.hsjl_succ_add_hsjl`, `HyperbolicSpinor.hsjl_add_sub_hsjl_sub`,
  `HyperbolicSpinor.jacobsthalLucasInt`, `HyperbolicSpinor.hsjlZ`,
  `HyperbolicSpinor.hsjlZ_succ_add_hsjlZ`, `HyperbolicSpinor.hsjlZ_add_sub_hsjlZ_sub`: adjacent
  sum and symmetric-index difference identities on `ℕ` and `ℤ` (Theorem 3.12, (2) repaired).
- `HyperbolicSpinor.hsjl_add_hsj`, `HyperbolicSpinor.hsjl_add_three_smul_hsj`: linear relations
  between `hsjl` and `hsj` (Theorem 3.13).
- `HyperbolicSpinor.hsj_mul_jacobsthalLucas_add_succ`,
  `HyperbolicSpinor.hsj_mul_jacobsthalLucas_add`: mixed product identity
  $HSJ_n JL_n + 2 HSJ_{n-1} JL_{n-1} = HSJL_{2n-1}$ (Theorem 3.14).

## Source correspondence

- `main.tex`, Section 3 (lines 351--500): Definition 3.8,
  Theorem 3.9, Theorem 3.10, Theorem 3.11, Theorem 3.12, Theorem 3.13, and Theorem 3.14.
-/

@[expose] public section

open scoped PowerSeries
open Polynomial

namespace Papers.arxiv_2403_14632

namespace HyperbolicSpinor

/-! ### 1. Hyperbolic Jacobsthal--Lucas spinor sequence and Definition 3.8 -/

section HSJLDef

/-- The $n$-th hyperbolic Jacobsthal--Lucas spinor
$HSJL_n = \chi(SJLQ_n) = [JL_n + j JL_{n+3}, -JL_{n+1} + j JL_{n+2}]^T$. -/
def hsjl (R : Type*) [CommRing R] (n : ℕ) : HyperbolicSpinor R :=
  quatToSpinor R (splitJacobsthalLucasQuat R n)

/-- The hyperbolic Jacobsthal--Lucas spinor $HSJL_n^* = \chi(SJLQ_n^*)$ corresponding to the
quaternion conjugate $SJLQ_n^*$. -/
def hsjlQuatConj (R : Type*) [CommRing R] (n : ℕ) : HyperbolicSpinor R :=
  quatToSpinor R (star (splitJacobsthalLucasQuat R n))

section HSJLLemmas

variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `HyperbolicSpinor.hsjl`. -/
theorem hsjl_def (n : ℕ) :
    hsjl R n = quatToSpinor R (splitJacobsthalLucasQuat R n) := rfl

/-- Explicit coordinate presentation of `hsjl R n`. -/
theorem hsjl_eq (n : ℕ) :
    hsjl R n =
      ![⟨jacobsthalLucas R n, jacobsthalLucas R (n + 3)⟩,
        ⟨-jacobsthalLucas R (n + 1), jacobsthalLucas R (n + 2)⟩] := by
  rw [hsjl_def, quatToSpinor_apply, re_splitJacobsthalLucasQuat, imI_splitJacobsthalLucasQuat,
    imJ_splitJacobsthalLucasQuat, imK_splitJacobsthalLucasQuat]

@[simp, grind =]
theorem hsjl_zero_coord (n : ℕ) :
    hsjl R n 0 = ⟨jacobsthalLucas R n, jacobsthalLucas R (n + 3)⟩ := by
  rw [hsjl_eq]; rfl

@[simp, grind =]
theorem hsjl_one_coord (n : ℕ) :
    hsjl R n 1 = ⟨-jacobsthalLucas R (n + 1), jacobsthalLucas R (n + 2)⟩ := by
  rw [hsjl_eq]; rfl

private lemma jacobsthalLucas_two : jacobsthalLucas R 2 = 5 := by
  rw [jacobsthalLucas_add_two 0, jacobsthalLucas_one, jacobsthalLucas_zero]
  ring

private lemma jacobsthalLucas_three : jacobsthalLucas R 3 = 7 := by
  rw [show (3 : ℕ) = 1 + 2 by omega, jacobsthalLucas_add_two, jacobsthalLucas_two,
    jacobsthalLucas_one]
  ring

private lemma jacobsthalLucas_four : jacobsthalLucas R 4 = 17 := by
  change jacobsthalLucas R (2 + 2) = 17
  rw [jacobsthalLucas_add_two, jacobsthalLucas_three, jacobsthalLucas_two]
  ring

private lemma jacobsthalLucas_five : jacobsthalLucas R 5 = 31 := by
  change jacobsthalLucas R (3 + 2) = 31
  rw [jacobsthalLucas_add_two, jacobsthalLucas_four, jacobsthalLucas_three]
  ring

/-- Initial term $HSJL_0 = [2 + 7j, -1 + 5j]^T$. -/
theorem hsjl_zero : hsjl R 0 = ![⟨2, 7⟩, ⟨-1, 5⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjl R 0 0 = ⟨2, 7⟩
    rw [hsjl_zero_coord, jacobsthalLucas_zero, jacobsthalLucas_three]
  · change hsjl R 0 1 = ⟨-1, 5⟩
    rw [hsjl_one_coord, jacobsthalLucas_one, jacobsthalLucas_two]

/-- Second term $HSJL_1 = [1 + 17j, -5 + 7j]^T$. -/
theorem hsjl_one : hsjl R 1 = ![⟨1, 17⟩, ⟨-5, 7⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjl R 1 0 = ⟨1, 17⟩
    rw [hsjl_zero_coord, jacobsthalLucas_one, jacobsthalLucas_four]
  · change hsjl R 1 1 = ⟨-5, 7⟩
    rw [hsjl_one_coord, jacobsthalLucas_two, jacobsthalLucas_three]

/-- Third term $HSJL_2 = [5 + 31j, -7 + 17j]^T$. -/
theorem hsjl_two : hsjl R 2 = ![⟨5, 31⟩, ⟨-7, 17⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjl R 2 0 = ⟨5, 31⟩
    rw [hsjl_zero_coord, jacobsthalLucas_two, jacobsthalLucas_five]
  · change hsjl R 2 1 = ⟨-7, 17⟩
    rw [hsjl_one_coord, jacobsthalLucas_three, jacobsthalLucas_four]

/-- Second-order linear recurrence for hyperbolic Jacobsthal--Lucas spinors:
$HSJL_{n+2} = HSJL_{n+1} + 2 \cdot HSJL_n$. -/
theorem hsjl_add_two (n : ℕ) :
    hsjl R (n + 2) = hsjl R (n + 1) + (2 : R) • hsjl R n := by
  rw [hsjl_def, hsjl_def, hsjl_def, splitJacobsthalLucasQuat_add_two, map_add, map_smul,
    add_comm]

/-- `hsjl R` solves `LinearRecurrence.orderTwo 1 (-2)` in `HyperbolicSpinor R`. -/
theorem isSolution_orderTwo_hsjl :
    (LinearRecurrence.orderTwo (1 : HyperbolicSpinor R) (-2)).IsSolution (hsjl R) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  rw [hsjl_add_two, one_mul, neg_mul, sub_neg_eq_add, two_mul]
  module

/-- Over any characteristic-zero commutative ring `R`, the hyperbolic Jacobsthal--Lucas spinor
sequence `n ↦ hsjl R n` is injective. -/
theorem hsjl_injective [CharZero R] : Function.Injective (hsjl R) := by
  intro m n h
  apply jacobsthalLucas_pair_injective (R := R)
  have h0 := congrArg (fun φ : HyperbolicSpinor R ↦ (φ 0).re) h
  have h1 := congrArg (fun φ : HyperbolicSpinor R ↦ -(φ 1).re) h
  simp only [hsjl_zero_coord, hsjl_one_coord, neg_neg] at h0 h1
  exact Prod.ext h0 h1

/-- Over any nontrivial commutative ring `R`, the spinor `![0, QuadraticAlgebra.omega]` does not
lie in the `R`-linear span of `{hsjl R n | n : ℕ}`. -/
theorem not_mem_span_hsjl [Nontrivial R] :
    (![0, QuadraticAlgebra.omega] : HyperbolicSpinor R) ∉
      Submodule.span R (Set.range (hsjl R)) := by
  have hset :
      Set.range (hsjl R) =
        Set.range (fun n : ℕ ↦
          quatToSpinor R ⟨jacobsthalLucas R n, jacobsthalLucas R (n + 1),
            jacobsthalLucas R (n + 2), jacobsthalLucas R (n + 3)⟩) := by
    ext φ
    simp [hsjl_def, splitJacobsthalLucasQuat_def]
  rw [hset]
  exact not_mem_span_quatToSpinor_orderTwo isSolution_orderTwo_jacobsthalLucas

/-- Over any nontrivial commutative ring `R`, the hyperbolic Jacobsthal--Lucas spinor sequence
`hsjl R` is not surjective onto `HyperbolicSpinor R`. -/
theorem hsjl_not_surjective [Nontrivial R] : ¬ Function.Surjective (hsjl R) := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj ![0, QuadraticAlgebra.omega]
  apply not_mem_span_hsjl (R := R)
  rw [← hn]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- Definitional unfolding of `HyperbolicSpinor.hsjlQuatConj`. -/
theorem hsjlQuatConj_def (n : ℕ) :
    hsjlQuatConj R n = quatToSpinor R (star (splitJacobsthalLucasQuat R n)) := rfl

/-- Explicit coordinate formula for $HSJL_n^*$. -/
theorem hsjlQuatConj_eq (n : ℕ) :
    hsjlQuatConj R n =
      ![⟨jacobsthalLucas R n, -jacobsthalLucas R (n + 3)⟩,
        ⟨jacobsthalLucas R (n + 1), -jacobsthalLucas R (n + 2)⟩] := by
  rw [hsjlQuatConj_def, quatToSpinor_apply]
  refine funext fun i ↦ ?_
  fin_cases i
  · change (quatToSpinor R (star (splitJacobsthalLucasQuat R n))) 0 =
      ⟨jacobsthalLucas R n, -jacobsthalLucas R (n + 3)⟩
    simp [quatToSpinor_apply]
  · change (quatToSpinor R (star (splitJacobsthalLucasQuat R n))) 1 =
      ⟨jacobsthalLucas R (n + 1), -jacobsthalLucas R (n + 2)⟩
    simp [quatToSpinor_apply]

/-- Ordinary hyperbolic conjugate $\overline{HSJL_n}$. -/
theorem spinorConjBar_hsjl (n : ℕ) :
    spinorConjBar (hsjl R n) =
      ![⟨jacobsthalLucas R n, -jacobsthalLucas R (n + 3)⟩,
        ⟨-jacobsthalLucas R (n + 1), -jacobsthalLucas R (n + 2)⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorConjBar (hsjl R n) 0 = ⟨jacobsthalLucas R n, -jacobsthalLucas R (n + 3)⟩
    rw [spinorConjBar_apply, hsjl_zero_coord, SplitComplex.star_mk]
  · change spinorConjBar (hsjl R n) 1 =
        ⟨-jacobsthalLucas R (n + 1), -jacobsthalLucas R (n + 2)⟩
    rw [spinorConjBar_apply, hsjl_one_coord, SplitComplex.star_mk]

/-- Hyperbolic Jacobsthal--Lucas spinor conjugate $\widetilde{HSJL_n} = j C \overline{HSJL_n}$. -/
theorem spinorConj_hsjl (n : ℕ) :
    spinorConj (hsjl R n) =
      ![⟨-jacobsthalLucas R (n + 2), -jacobsthalLucas R (n + 1)⟩,
        ⟨jacobsthalLucas R (n + 3), -jacobsthalLucas R n⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorConj (hsjl R n) 0 =
        ⟨-jacobsthalLucas R (n + 2), -jacobsthalLucas R (n + 1)⟩
    rw [spinorConj_zero, hsjl_one_coord, SplitComplex.star_mk]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · change spinorConj (hsjl R n) 1 = ⟨jacobsthalLucas R (n + 3), -jacobsthalLucas R n⟩
    rw [spinorConj_one, hsjl_zero_coord, SplitComplex.star_mk]
    exact QuadraticAlgebra.ext (by simp) (by simp)

/-- Mate $\check{HSJL_n} = -C \overline{HSJL_n}$ of the hyperbolic Jacobsthal--Lucas spinor. -/
theorem spinorMate_hsjl (n : ℕ) :
    spinorMate (hsjl R n) =
      ![⟨jacobsthalLucas R (n + 1), jacobsthalLucas R (n + 2)⟩,
        ⟨jacobsthalLucas R n, -jacobsthalLucas R (n + 3)⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorMate (hsjl R n) 0 = ⟨jacobsthalLucas R (n + 1), jacobsthalLucas R (n + 2)⟩
    rw [spinorMate_zero, hsjl_one_coord, SplitComplex.star_mk]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · change spinorMate (hsjl R n) 1 = ⟨jacobsthalLucas R n, -jacobsthalLucas R (n + 3)⟩
    rw [spinorMate_one, hsjl_zero_coord, SplitComplex.star_mk]

end HSJLLemmas

end HSJLDef

/-! ### 2. Binet formula (Theorem 3.9) -/

section Binet

/-- Binet formula for hyperbolic Jacobsthal--Lucas spinors over any commutative ring `R`:
$HSJL_n = 2^n [1+8j, -2+4j]^T + (-1)^n [1-j, 1+j]^T$. -/
theorem hsjl_binet {R : Type*} [CommRing R] (n : ℕ) :
    hsjl R n = (2 : R) ^ n • spinorA R + (-1 : R) ^ n • spinorB R := by
  refine funext fun i ↦ ?_
  have h0 := jacobsthalLucas_eq (R := R) n
  have h1 := jacobsthalLucas_eq (R := R) (n + 1)
  have h2 := jacobsthalLucas_eq (R := R) (n + 2)
  have h3 := jacobsthalLucas_eq (R := R) (n + 3)
  fin_cases i
  · change hsjl R n 0 = ((2 : R) ^ n • spinorA R + (-1 : R) ^ n • spinorB R) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjl_zero_coord, Pi.add_apply, Pi.smul_apply, spinorA_zero, spinorB_zero,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [h0]; ring
    · simp only [hsjl_zero_coord, Pi.add_apply, Pi.smul_apply, spinorA_zero, spinorB_zero,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [h3]; ring
  · change hsjl R n 1 = ((2 : R) ^ n • spinorA R + (-1 : R) ^ n • spinorB R) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjl_one_coord, Pi.add_apply, Pi.smul_apply, spinorA_one, spinorB_one,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [h1]; ring
    · simp only [hsjl_one_coord, Pi.add_apply, Pi.smul_apply, spinorA_one, spinorB_one,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [h2]; ring

end Binet

/-! ### 3. Formal and analytic generating functions (Theorem 3.10, repaired) -/

section GeneratingFunction

private lemma hsjl_one_sub_hsjl_zero {R : Type*} [CommRing R] :
    hsjl R 1 - hsjl R 0 = ![⟨-1, 10⟩, ⟨-4, 2⟩] := by
  rw [hsjl_one, hsjl_zero]
  refine funext fun i ↦ ?_
  fin_cases i <;> exact QuadraticAlgebra.ext (by simp; ring) (by simp; ring)

/-- Polynomial numerator equation for the formal power series generating function of `hsjl R`:
$(1 - X - 2 X^2) \sum_{n=0}^{\infty} HSJL_n X^n = [2+7j, -1+5j]^T + X[-1+10j, -4+2j]^T$. -/
theorem hsjl_powerSeries_mul {R : Type*} [CommRing R] :
    (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 : (HyperbolicSpinor R)⟦X⟧) *
        PowerSeries.mk (hsjl R) =
      PowerSeries.C ![⟨2, 7⟩, ⟨-1, 5⟩] + PowerSeries.C ![⟨-1, 10⟩, ⟨-4, 2⟩] * PowerSeries.X := by
  have hsol : (LinearRecurrence.orderTwo (algebraMap R (HyperbolicSpinor R) 1)
      (algebraMap R (HyperbolicSpinor R) (-2))).IsSolution (hsjl R) := by
    simpa only [map_one, map_neg, map_ofNat] using isSolution_orderTwo_hsjl (R := R)
  have h := spinor_orderTwo_powerSeries_mul hsol
  have hlin :
      1 - PowerSeries.C (algebraMap R (HyperbolicSpinor R) 1) * PowerSeries.X +
          PowerSeries.C (algebraMap R (HyperbolicSpinor R) (-2)) * PowerSeries.X ^ 2 =
        (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 : (HyperbolicSpinor R)⟦X⟧) := by
    simp only [map_one, map_neg, map_ofNat, one_mul, neg_mul]
    ring
  rw [hlin, one_smul, hsjl_one_sub_hsjl_zero, hsjl_zero] at h
  exact h

/-- Explicit inverse formal power series formula for `PowerSeries.mk (hsjl R)` via
`LinearRecurrence.mk_eq_coe_numeratorPoly_mul_inv`. -/
theorem hsjl_powerSeries_eq_mul_inv {R : Type*} [CommRing R] :
    PowerSeries.mk (hsjl R) =
      ((Polynomial.C ![⟨2, 7⟩, ⟨-1, 5⟩] +
          Polynomial.C ![⟨-1, 10⟩, ⟨-4, 2⟩] * Polynomial.X :
          (HyperbolicSpinor R)[X]) : (HyperbolicSpinor R)⟦X⟧) *
        ↑((LinearRecurrence.orderTwo (1 : HyperbolicSpinor R)
          (-2)).isUnit_coe_denomPoly.unit⁻¹) := by
  have h := LinearRecurrence.mk_eq_coe_numeratorPoly_mul_inv (isSolution_orderTwo_hsjl (R := R))
  rw [orderTwo_numeratorPoly, one_mul, hsjl_one_sub_hsjl_zero, hsjl_zero] at h
  exact h

private lemma real_hsjl_rec (n : ℕ) :
    hsjl ℝ (n + 2) = (1 : ℝ) • hsjl ℝ (n + 1) - (-2 : ℝ) • hsjl ℝ n := by
  rw [hsjl_add_two, one_smul, neg_smul, sub_neg_eq_add]

private lemma real_orderTwo_bound_of_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    |(1 : ℝ) * x| + |(-2 : ℝ)| * x ^ 2 < 1 := by
  have h2 : x ^ 2 < (1 / 2) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  norm_num
  nlinarith [abs_nonneg x]

/-- Coordinate summability of the real power series $\sum_{n=0}^{\infty} x^n HSJL_n$ for
$|x| < 1/2$. -/
theorem hsjl_summable_real {x : ℝ} (hx : |x| < 1 / 2) (i : Fin 2) :
    Summable (fun n : ℕ ↦ (x ^ n • hsjl ℝ n i).re) ∧
    Summable (fun n : ℕ ↦ (x ^ n • hsjl ℝ n i).im) :=
  (spinor_orderTwo_tsum_eq real_hsjl_rec (real_orderTwo_bound_of_lt_half hx)).1 i

/-- Convergent real-analytic generating function for `hsjl ℝ` on the disk $|x| < 1/2$:
$\sum_{n=0}^{\infty} x^n HSJL_n = \frac{1}{1 - x - 2x^2} ([2+7j, -1+5j]^T + x[-1+10j, -4+2j]^T)$. -/
theorem hsjl_tsum_real {x : ℝ} (hx : |x| < 1 / 2) :
    (fun i : Fin 2 ↦
      (⟨∑' n : ℕ, (x ^ n • hsjl ℝ n i).re,
        ∑' n : ℕ, (x ^ n • hsjl ℝ n i).im⟩ : SplitComplex ℝ)) =
      (1 - x - 2 * x ^ 2)⁻¹ • (![⟨2, 7⟩, ⟨-1, 5⟩] + x • ![⟨-1, 10⟩, ⟨-4, 2⟩]) := by
  have hts := (spinor_orderTwo_tsum_eq real_hsjl_rec (real_orderTwo_bound_of_lt_half hx)).2
  have hden : 1 - (1 : ℝ) * x + (-2 : ℝ) * x ^ 2 = 1 - x - 2 * x ^ 2 := by ring
  rwa [hden, one_smul, hsjl_one_sub_hsjl_zero, hsjl_zero] at hts

/-- Counterexample to the generating-function numerator
$x[2+7j, -1+5j]^T - 3[1+8j, -2+4j]^T$ for $HSJL_n$: at $x = 0$ over `ℝ`, the expression evaluates
to $-3[1+8j, -2+4j]^T \neq HSJL_0$. -/
theorem hsjl_gf_paper_counterexample :
    let x : ℝ := 0
    (1 - x - 2 * x ^ 2)⁻¹ •
        (x • (![⟨2, 7⟩, ⟨-1, 5⟩] : HyperbolicSpinor ℝ) - (3 : ℝ) • spinorA ℝ) ≠
      hsjl ℝ 0 := by
  dsimp only
  intro h
  have h0re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re) h
  simp only [mul_zero, sq, sub_zero, inv_one, one_smul, zero_smul, zero_sub, Pi.neg_apply,
    Pi.smul_apply, spinorA_zero, hsjl_zero, Matrix.cons_val_zero, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.re_smul, smul_eq_mul] at h0re
  norm_num at h0re

end GeneratingFunction

/-! ### 4. Finite sum, symmetric index, combined, and mixed identities (Theorems 3.11--3.14) -/

section Identities

/-- Division-free telescoping sum identity over any commutative ring `R`:
$2 \sum_{s=0}^t HSJL_{n+s} = HSJL_{n+t+2} - HSJL_{n+1}$. -/
theorem two_smul_sum_hsjl_range {R : Type*} [CommRing R] (n t : ℕ) :
    (2 : R) • ∑ s ∈ Finset.range (t + 1), hsjl R (n + s) =
      hsjl R (n + t + 2) - hsjl R (n + 1) := by
  have hstep (k : ℕ) : (2 : R) • hsjl R k = hsjl R (k + 2) - hsjl R (k + 1) := by
    rw [hsjl_add_two]; module
  rw [Finset.smul_sum]
  calc
    ∑ s ∈ Finset.range (t + 1), (2 : R) • hsjl R (n + s)
      = ∑ s ∈ Finset.range (t + 1), (hsjl R (n + (s + 1) + 1) - hsjl R (n + s + 1)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hstep (n + s), show n + (s + 1) + 1 = n + s + 2 by omega]
    _ = hsjl R (n + (t + 1) + 1) - hsjl R (n + 0 + 1) :=
          Finset.sum_range_sub (fun s ↦ hsjl R (n + s + 1)) (t + 1)
    _ = hsjl R (n + t + 2) - hsjl R (n + 1) := by
          simp only [add_zero]
          rw [show n + (t + 1) + 1 = n + t + 2 by omega]

/-- Telescoping sum identity over any field `K` with `2 ≠ 0`:
$\sum_{s=0}^t HSJL_{n+s} = \frac{1}{2} (HSJL_{n+t+2} - HSJL_{n+1})$. -/
theorem sum_hsjl_range {K : Type*} [Field K] [NeZero (2 : K)] (n t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), hsjl K (n + s) =
      (2 : K)⁻¹ • (hsjl K (n + t + 2) - hsjl K (n + 1)) := by
  rw [← two_smul_sum_hsjl_range, inv_smul_smul₀ (NeZero.ne (2 : K))]

/-- Adjacent sum identity: $HSJL_{n+1} + HSJL_n = 3 \cdot 2^n [1+8j, -2+4j]^T$ for all
$n \in \mathbb{N}$ over any commutative ring `R`. -/
theorem hsjl_succ_add_hsjl {R : Type*} [CommRing R] (n : ℕ) :
    hsjl R (n + 1) + hsjl R n = (3 * (2 : R) ^ n) • spinorA R := by
  rw [hsjl_binet (n + 1), hsjl_binet n]
  have hneg : (-1 : R) ^ (n + 1) + (-1 : R) ^ n = 0 := by rw [pow_succ]; ring
  calc
    ((2 : R) ^ (n + 1) • spinorA R + (-1 : R) ^ (n + 1) • spinorB R) +
        ((2 : R) ^ n • spinorA R + (-1 : R) ^ n • spinorB R)
      = ((2 : R) ^ (n + 1) + (2 : R) ^ n) • spinorA R +
          ((-1 : R) ^ (n + 1) + (-1 : R) ^ n) • spinorB R := by module
    _ = (3 * (2 : R) ^ n) • spinorA R := by
          rw [hneg, zero_smul, add_zero, pow_succ]
          congr 1
          ring

/-- Symmetric index difference identity on `ℕ`: for $r \le n$ over any commutative ring `R`,
$HSJL_{n+r} - HSJL_{n-r} = 2^{n-r}(2^{2r} - 1)[1+8j, -2+4j]^T$. -/
theorem hsjl_add_sub_hsjl_sub {R : Type*} [CommRing R] {n r : ℕ} (hrn : r ≤ n) :
    hsjl R (n + r) - hsjl R (n - r) =
      ((2 : R) ^ (n - r) * ((2 : R) ^ (2 * r) - 1)) • spinorA R := by
  rw [hsjl_binet (n + r), hsjl_binet (n - r)]
  have hneg : (-1 : R) ^ (n + r) - (-1 : R) ^ (n - r) = 0 := by
    have hidx : n + r = (n - r) + 2 * r := by omega
    rw [hidx, pow_add, pow_mul]
    norm_num
  have h2 : (2 : R) ^ (n + r) - (2 : R) ^ (n - r) =
      (2 : R) ^ (n - r) * ((2 : R) ^ (2 * r) - 1) := by
    have hidx : n + r = (n - r) + 2 * r := by omega
    rw [hidx, pow_add]
    ring
  calc
    ((2 : R) ^ (n + r) • spinorA R + (-1 : R) ^ (n + r) • spinorB R) -
        ((2 : R) ^ (n - r) • spinorA R + (-1 : R) ^ (n - r) • spinorB R)
      = ((2 : R) ^ (n + r) - (2 : R) ^ (n - r)) • spinorA R +
          ((-1 : R) ^ (n + r) - (-1 : R) ^ (n - r)) • spinorB R := by module
    _ = ((2 : R) ^ (n - r) * ((2 : R) ^ (2 * r) - 1)) • spinorA R := by
          rw [hneg, zero_smul, add_zero, h2]

/-- Integer-indexed Jacobsthal--Lucas sequence $JL_n = 2^n + (-1)^n$ for $n \in \mathbb{Z}$ over a
field `K` (agreeing with `jacobsthalLucas K n` on `ℕ`). -/
def jacobsthalLucasInt (K : Type*) [Field K] (n : ℤ) : K :=
  (2 : K) ^ n + (-1 : K) ^ n

/-- Definitional unfolding of `HyperbolicSpinor.jacobsthalLucasInt`. -/
theorem jacobsthalLucasInt_def {K : Type*} [Field K] (n : ℤ) :
    jacobsthalLucasInt K n = (2 : K) ^ n + (-1 : K) ^ n := rfl

/-- On nonnegative integer indices, `jacobsthalLucasInt K n` agrees with `jacobsthalLucas K n`. -/
theorem jacobsthalLucasInt_natCast {K : Type*} [Field K] (n : ℕ) :
    jacobsthalLucasInt K (n : ℤ) = jacobsthalLucas K n := by
  rw [jacobsthalLucasInt_def, zpow_natCast, zpow_natCast, jacobsthalLucas_eq]

/-- Integer-indexed hyperbolic Jacobsthal--Lucas spinor $HSJL_n$ for all $n \in \mathbb{Z}$ over a
field `K` (satisfying the Binet formula when `2 ≠ 0`). -/
def hsjlZ (K : Type*) [Field K] (n : ℤ) : HyperbolicSpinor K :=
  ![⟨jacobsthalLucasInt K n, jacobsthalLucasInt K (n + 3)⟩,
    ⟨-jacobsthalLucasInt K (n + 1), jacobsthalLucasInt K (n + 2)⟩]

/-- Definitional unfolding of `HyperbolicSpinor.hsjlZ`. -/
theorem hsjlZ_def {K : Type*} [Field K] (n : ℤ) :
    hsjlZ K n =
      ![⟨jacobsthalLucasInt K n, jacobsthalLucasInt K (n + 3)⟩,
        ⟨-jacobsthalLucasInt K (n + 1), jacobsthalLucasInt K (n + 2)⟩] := rfl

@[simp, grind =]
theorem hsjlZ_zero_coord {K : Type*} [Field K] (n : ℤ) :
    hsjlZ K n 0 = ⟨jacobsthalLucasInt K n, jacobsthalLucasInt K (n + 3)⟩ := rfl

@[simp, grind =]
theorem hsjlZ_one_coord {K : Type*} [Field K] (n : ℤ) :
    hsjlZ K n 1 = ⟨-jacobsthalLucasInt K (n + 1), jacobsthalLucasInt K (n + 2)⟩ := rfl

/-- On nonnegative integer indices, `hsjlZ K (n : ℤ)` agrees with `hsjl K n`. -/
theorem hsjlZ_natCast {K : Type*} [Field K] (n : ℕ) :
    hsjlZ K (n : ℤ) = hsjl K n := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjlZ K (n : ℤ) 0 = hsjl K n 0
    rw [hsjlZ_zero_coord, hsjl_zero_coord, jacobsthalLucasInt_natCast,
      show (n : ℤ) + 3 = ((n + 3 : ℕ) : ℤ) by omega, jacobsthalLucasInt_natCast]
  · change hsjlZ K (n : ℤ) 1 = hsjl K n 1
    rw [hsjlZ_one_coord, hsjl_one_coord,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega,
      jacobsthalLucasInt_natCast, jacobsthalLucasInt_natCast]

/-- Binet formula for the integer-indexed hyperbolic Jacobsthal--Lucas spinor `hsjlZ K n` for all
$n \in \mathbb{Z}$. -/
theorem hsjlZ_binet {K : Type*} [Field K] [NeZero (2 : K)] (n : ℤ) :
    hsjlZ K n = (2 : K) ^ n • spinorA K + (-1 : K) ^ n • spinorB K := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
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
  · change hsjlZ K n 0 = ((2 : K) ^ n • spinorA K + (-1 : K) ^ n • spinorB K) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjlZ_zero_coord, jacobsthalLucasInt_def, Pi.add_apply, Pi.smul_apply,
        spinorA_zero, spinorB_zero, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
      ring
    · simp only [hsjlZ_zero_coord, jacobsthalLucasInt_def, Pi.add_apply, Pi.smul_apply,
        spinorA_zero, spinorB_zero, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [hz3, hn3]
      ring
  · change hsjlZ K n 1 = ((2 : K) ^ n • spinorA K + (-1 : K) ^ n • spinorB K) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjlZ_one_coord, jacobsthalLucasInt_def, Pi.add_apply, Pi.smul_apply,
        spinorA_one, spinorB_one, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [hz1, hn1]
      ring
    · simp only [hsjlZ_one_coord, jacobsthalLucasInt_def, Pi.add_apply, Pi.smul_apply,
        spinorA_one, spinorB_one, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [hz2, hn2]
      ring

/-- Integer-indexed adjacent sum identity for all $n \in \mathbb{Z}$ over a field `K` with
`2 ≠ 0`. -/
theorem hsjlZ_succ_add_hsjlZ {K : Type*} [Field K] [NeZero (2 : K)] (n : ℤ) :
    hsjlZ K (n + 1) + hsjlZ K n = (3 * (2 : K) ^ n) • spinorA K := by
  rw [hsjlZ_binet (n + 1), hsjlZ_binet n]
  have h2 : (2 : K) ^ (n + 1) = 2 * (2 : K) ^ n := by
    rw [zpow_add₀ (NeZero.ne (2 : K)), zpow_one]; ring
  have hneg : (-1 : K) ^ (n + 1) = -(-1 : K) ^ n := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  calc
    ((2 : K) ^ (n + 1) • spinorA K + (-1 : K) ^ (n + 1) • spinorB K) +
        ((2 : K) ^ n • spinorA K + (-1 : K) ^ n • spinorB K)
      = ((2 : K) ^ (n + 1) + (2 : K) ^ n) • spinorA K +
          ((-1 : K) ^ (n + 1) + (-1 : K) ^ n) • spinorB K := by module
    _ = (3 * (2 : K) ^ n) • spinorA K := by
          rw [h2, hneg, neg_add_cancel, zero_smul, add_zero]
          congr 1
          ring

/-- Integer-indexed symmetric difference identity for all $n, r \in \mathbb{Z}$ over a field `K`
with `2 ≠ 0`. -/
theorem hsjlZ_add_sub_hsjlZ_sub {K : Type*} [Field K] [NeZero (2 : K)] (n r : ℤ) :
    hsjlZ K (n + r) - hsjlZ K (n - r) =
      ((2 : K) ^ (n - r) * ((2 : K) ^ (2 * r) - 1)) • spinorA K := by
  rw [hsjlZ_binet (n + r), hsjlZ_binet (n - r)]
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
    ((2 : K) ^ (n + r) • spinorA K + (-1 : K) ^ (n + r) • spinorB K) -
        ((2 : K) ^ (n - r) • spinorA K + (-1 : K) ^ (n - r) • spinorB K)
      = ((2 : K) ^ (n + r) - (2 : K) ^ (n - r)) • spinorA K +
          ((-1 : K) ^ (n + r) - (-1 : K) ^ (n - r)) • spinorB K := by module
    _ = ((2 : K) ^ (n - r) * ((2 : K) ^ (2 * r) - 1)) • spinorA K := by
          rw [hneg, zero_smul, add_zero, h2]

/-- Counterexample to the formula $3 \cdot 2^{n-1}[1+8j, -2+4j]^T$ for $HSJL_{n+r} - HSJL_{n-r}$:
at $n = 2, r = 2$ over `ℝ`, the expression has first real part
$6 \neq 15 = (HSJL_4 - HSJL_0)[0].\mathrm{re}$. -/
theorem hsjl_sub_paper_counterexample :
    let n : ℕ := 2
    let r : ℕ := 2
    (3 * (2 : ℝ) ^ (n - 1)) • spinorA ℝ ≠ hsjl ℝ (n + r) - hsjl ℝ (n - r) := by
  dsimp only
  intro h
  have h0re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re) h
  have hsub := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re)
    (hsjl_add_sub_hsjl_sub (R := ℝ) (n := 2) (r := 2) le_rfl)
  simp only [Nat.reduceSub, pow_one, Pi.smul_apply, spinorA_zero, QuadraticAlgebra.re_smul,
    smul_eq_mul, Nat.reduceAdd, Nat.sub_self, pow_zero, Nat.reduceMul] at h0re hsub
  linarith

/-- Linear relation $HSJL_n + HSJ_n = 2 HSJ_{n+1}$ for all $n \in \mathbb{N}$ over any commutative
ring `R`. -/
theorem hsjl_add_hsj {R : Type*} [CommRing R] (n : ℕ) :
    hsjl R n + hsj R n = (2 : R) • hsj R (n + 1) := by
  refine funext fun i ↦ ?_
  have h0 := jacobsthalLucas_add_jacobsthal (R := R) n
  have h1 := jacobsthalLucas_add_jacobsthal (R := R) (n + 1)
  have h2 := jacobsthalLucas_add_jacobsthal (R := R) (n + 2)
  have h3 := jacobsthalLucas_add_jacobsthal (R := R) (n + 3)
  fin_cases i
  · change hsjl R n 0 + hsj R n 0 = ((2 : R) • hsj R (n + 1)) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjl_zero_coord, hsj_zero_coord, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul]
      exact h0
    · simp only [hsjl_zero_coord, hsj_zero_coord, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul]
      exact h3
  · change hsjl R n 1 + hsj R n 1 = ((2 : R) • hsj R (n + 1)) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjl_one_coord, hsj_one_coord, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul]
      linear_combination -h1
    · simp only [hsjl_one_coord, hsj_one_coord, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul]
      exact h2

/-- Linear relation $HSJL_n + 3 HSJ_n = 2^{n+1} [1+8j, -2+4j]^T$ for all $n \in \mathbb{N}$ over
any commutative ring `R`. -/
theorem hsjl_add_three_smul_hsj {R : Type*} [CommRing R] (n : ℕ) :
    hsjl R n + (3 : R) • hsj R n = (2 : R) ^ (n + 1) • spinorA R := by
  rw [hsjl_binet, three_smul_hsj]
  calc
    ((2 : R) ^ n • spinorA R + (-1 : R) ^ n • spinorB R) +
        ((2 : R) ^ n • spinorA R - (-1 : R) ^ n • spinorB R)
      = ((2 : R) ^ n + (2 : R) ^ n) • spinorA R := by module
    _ = (2 : R) ^ (n + 1) • spinorA R := by
          congr 1
          ring

private lemma hsj_mul_jacobsthalLucas_add_succ_int (n : ℕ) :
    jacobsthalLucas ℤ (n + 1) • hsj ℤ (n + 1) +
        (2 : ℤ) • (jacobsthalLucas ℤ n • hsj ℤ n) =
      hsjl ℤ (2 * n + 1) := by
  have h3 :
      (3 : ℤ) • (jacobsthalLucas ℤ (n + 1) • hsj ℤ (n + 1) +
          (2 : ℤ) • (jacobsthalLucas ℤ n • hsj ℤ n)) =
        (3 : ℤ) • hsjl ℤ (2 * n + 1) := by
    rw [smul_add, smul_comm (3 : ℤ), smul_comm (3 : ℤ) (2 : ℤ), smul_comm (3 : ℤ)]
    rw [three_smul_hsj (n + 1), three_smul_hsj n, hsjl_binet (2 * n + 1)]
    rw [jacobsthalLucas_eq (n + 1), jacobsthalLucas_eq n]
    have hA :
        ((2 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 1)) * (2 : ℤ) ^ (n + 1) +
            2 * (((2 : ℤ) ^ n + (-1 : ℤ) ^ n) * (2 : ℤ) ^ n) =
          3 * (2 : ℤ) ^ (2 * n + 1) := by
      have hpow1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
      have hneg1 : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by ring
      have hpow2 : (2 : ℤ) ^ (2 * n + 1) = 2 * ((2 : ℤ) ^ n) ^ 2 := by
        rw [pow_succ, two_mul, pow_add]; ring
      rw [hpow1, hneg1, hpow2]
      ring
    have hB :
        -((2 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 1)) * (-1 : ℤ) ^ (n + 1) -
            2 * (((2 : ℤ) ^ n + (-1 : ℤ) ^ n) * (-1 : ℤ) ^ n) =
          3 * (-1 : ℤ) ^ (2 * n + 1) := by
      have hpow1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
      have hneg1 : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by ring
      have hsq : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hodd : (-1 : ℤ) ^ (2 * n + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      rw [hpow1, hneg1, hodd]
      linear_combination -3 * hsq
    calc
      ((2 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 1)) •
            ((2 : ℤ) ^ (n + 1) • spinorA ℤ - (-1 : ℤ) ^ (n + 1) • spinorB ℤ) +
          (2 : ℤ) • (((2 : ℤ) ^ n + (-1 : ℤ) ^ n) •
            ((2 : ℤ) ^ n • spinorA ℤ - (-1 : ℤ) ^ n • spinorB ℤ))
        = (((2 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 1)) * (2 : ℤ) ^ (n + 1) +
            2 * (((2 : ℤ) ^ n + (-1 : ℤ) ^ n) * (2 : ℤ) ^ n)) • spinorA ℤ +
          (-((2 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 1)) * (-1 : ℤ) ^ (n + 1) -
            2 * (((2 : ℤ) ^ n + (-1 : ℤ) ^ n) * (-1 : ℤ) ^ n)) • spinorB ℤ := by module
      _ = (3 * (2 : ℤ) ^ (2 * n + 1)) • spinorA ℤ +
            (3 * (-1 : ℤ) ^ (2 * n + 1)) • spinorB ℤ := by rw [hA, hB]
      _ = (3 : ℤ) • ((2 : ℤ) ^ (2 * n + 1) • spinorA ℤ +
            (-1 : ℤ) ^ (2 * n + 1) • spinorB ℤ) := by module
  refine funext fun i ↦ QuadraticAlgebra.ext ?_ ?_
  · have hre := congrArg (fun φ : HyperbolicSpinor ℤ ↦ (φ i).re) h3
    simp only [Pi.smul_apply, QuadraticAlgebra.re_smul, smul_eq_mul] at hre
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hre
  · have him := congrArg (fun φ : HyperbolicSpinor ℤ ↦ (φ i).im) h3
    simp only [Pi.smul_apply, QuadraticAlgebra.im_smul, smul_eq_mul] at him
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) him

/-- Mixed scalar-spinor identity (shifted form) for all $n \in \mathbb{N}$ over any commutative
ring `R`: $JL_{n+1} HSJ_{n+1} + 2 JL_n HSJ_n = HSJL_{2n+1}$. -/
theorem hsj_mul_jacobsthalLucas_add_succ {R : Type*} [CommRing R] (n : ℕ) :
    jacobsthalLucas R (n + 1) • hsj R (n + 1) + (2 : R) • (jacobsthalLucas R n • hsj R n) =
      hsjl R (2 * n + 1) := by
  have hint := hsj_mul_jacobsthalLucas_add_succ_int n
  refine funext fun i ↦ ?_
  fin_cases i
  · change (jacobsthalLucas R (n + 1) • hsj R (n + 1) +
        (2 : R) • (jacobsthalLucas R n • hsj R n)) 0 = hsjl R (2 * n + 1) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · have hre := congrArg (fun φ : HyperbolicSpinor ℤ ↦ ((φ 0).re : R)) hint
      simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
        smul_eq_mul, hsj_zero_coord, hsjl_zero_coord, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat] at hre ⊢
      simpa only [← jacobsthal_eq_intCast, ← jacobsthalLucas_eq_intCast] using hre
    · have him := congrArg (fun φ : HyperbolicSpinor ℤ ↦ ((φ 0).im : R)) hint
      simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
        smul_eq_mul, hsj_zero_coord, hsjl_zero_coord, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat] at him ⊢
      simpa only [← jacobsthal_eq_intCast, ← jacobsthalLucas_eq_intCast] using him
  · change (jacobsthalLucas R (n + 1) • hsj R (n + 1) +
        (2 : R) • (jacobsthalLucas R n • hsj R n)) 1 = hsjl R (2 * n + 1) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · have hre := congrArg (fun φ : HyperbolicSpinor ℤ ↦ ((φ 1).re : R)) hint
      simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
        smul_eq_mul, hsj_one_coord, hsjl_one_coord, Int.cast_add, Int.cast_mul, Int.cast_neg,
        Int.cast_ofNat] at hre ⊢
      simpa only [← jacobsthal_eq_intCast, ← jacobsthalLucas_eq_intCast] using hre
    · have him := congrArg (fun φ : HyperbolicSpinor ℤ ↦ ((φ 1).im : R)) hint
      simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
        smul_eq_mul, hsj_one_coord, hsjl_one_coord, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat] at him ⊢
      simpa only [← jacobsthal_eq_intCast, ← jacobsthalLucas_eq_intCast] using him

/-- Mixed scalar-spinor identity for $n \ge 1$ over any commutative ring `R`:
$JL_n HSJ_n + 2 JL_{n-1} HSJ_{n-1} = HSJL_{2n-1}$. -/
theorem hsj_mul_jacobsthalLucas_add {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    jacobsthalLucas R n • hsj R n + (2 : R) • (jacobsthalLucas R (n - 1) • hsj R (n - 1)) =
      hsjl R (2 * n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
    hsj_mul_jacobsthalLucas_add_succ (R := R) m

end Identities

end HyperbolicSpinor

end Papers.arxiv_2403_14632
