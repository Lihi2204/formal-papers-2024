module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_11744.BlockEncoding
import Papers.arxiv_2407_11744.FejerRiesz

/-!
# Quantum Signal Processing (QSP) Phase Angle Extraction

This module proves Gilyén, Su, Low, and Wiebe (2019), Theorem 3 (QSP phase extraction in both the
signal-rotation `W(x)` and reflection `R(x)` conventions), the reflection-convention real-polynomial
realization theorem (`qsp_real_poly_reflection`), and the `SU(2)` perturbation bound
`‖qspRSeq d Ψ x - qspRSeq d Ψ 0‖ ≤ 2 * d * |x|` (used in `PowerMethodRefutation.lean`).
-/

public section

namespace Papers.arxiv_2407_11744

open Polynomial Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

/-! ### `SU(2)` Signal-Processing Primitives -/

/-- Phase rotation `Z_φ = diag(e^{i φ}, e^{-i φ})`. -/
noncomputable def qspZ (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (φ * Complex.I), 0; 0, Complex.exp (-(φ * Complex.I))]

/-- Signal-rotation operator `W(x) = [[x, i √(1 - x²)], [i √(1 - x²), x]]`. -/
noncomputable def qspW (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ);
     Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ), (x : ℂ)]

/-- Reflection-convention signal operator `R(x) = [[x, √(1 - x²)], [√(1 - x²), -x]]`. -/
noncomputable def qspR (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), (Real.sqrt (1 - x ^ 2) : ℂ);
     (Real.sqrt (1 - x ^ 2) : ℂ), -(x : ℂ)]

/-- QSP product in the `W(x)` convention: `Z_{Φ 0} W(x) Z_{Φ 1} ⋯ W(x) Z_{Φ d}`. -/
noncomputable def qspWSeq : ∀ (d : ℕ), (Fin (d + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, Φ, _ => qspZ (Φ 0)
  | d + 1, Φ, x => qspZ (Φ 0) * qspW x * qspWSeq d (fun i ↦ Φ i.succ) x

/-- QSP product in the reflection `R(x)` convention: `Z_{Ψ 0} R(x) Z_{Ψ 1} ⋯ R(x) Z_{Ψ d}`. -/
noncomputable def qspRSeq : ∀ (d : ℕ), (Fin (d + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, Ψ, _ => qspZ (Ψ 0)
  | d + 1, Ψ, x => qspZ (Ψ 0) * qspR x * qspRSeq d (fun i ↦ Ψ i.succ) x

theorem qspZ_mul_qspZ (α β : ℝ) : qspZ α * qspZ β = qspZ (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · congr 1; ring
  · congr 1; ring

theorem qspZ_zero : qspZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qspZ]

theorem qspZ_conjTranspose (φ : ℝ) : (qspZ φ)ᴴ = qspZ (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspZ, conjTranspose_apply, ← Complex.exp_conj]

theorem qspZ_mem_unitary (φ : ℝ) : qspZ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, qspZ_conjTranspose, qspZ_mul_qspZ,
    add_neg_cancel, qspZ_zero]

theorem qspW_mem_unitary {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspW x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : ((Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) = (1 - x ^ 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; rfl
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspW, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · linear_combination (-(Complex.I * Complex.I)) * hsq - (1 - (x : ℂ) ^ 2) * Complex.I_mul_I
  · ring
  · ring
  · linear_combination (-(Complex.I * Complex.I)) * hsq - (1 - (x : ℂ) ^ 2) * Complex.I_mul_I

theorem qspR_mem_unitary {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspR x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : ((Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) = (1 - x ^ 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; rfl
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspR, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · linear_combination hsq
  · ring
  · ring
  · linear_combination hsq

theorem qspRSeq_mem_unitary (d : ℕ) (Ψ : Fin (d + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspRSeq d Ψ x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction d with
  | zero => exact qspZ_mem_unitary (Ψ 0)
  | succ d ih =>
    simpa [qspRSeq] using
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (qspZ_mem_unitary (Ψ 0)) (qspR_mem_unitary hx))
        (ih (fun i ↦ Ψ i.succ))

theorem qspRSeq_zero_apply_zero_zero (Φ : Fin 1 → ℝ) (x : ℝ) :
    qspRSeq 0 Φ x 0 0 = Complex.exp (Φ 0 * Complex.I) := by
  simp [qspRSeq, qspZ]

theorem qspRSeq_zero_apply_one_zero (Φ : Fin 1 → ℝ) (x : ℝ) :
    qspRSeq 0 Φ x 1 0 = 0 := by
  simp [qspRSeq, qspZ]

theorem qspRSeq_succ_apply_zero_zero (n : ℕ) (Φ : Fin (n + 2) → ℝ) (x : ℝ) :
    qspRSeq (n + 1) Φ x 0 0 =
      Complex.exp (Φ 0 * Complex.I) *
        ((x : ℂ) * qspRSeq n (fun i ↦ Φ i.succ) x 0 0 +
          (Real.sqrt (1 - x ^ 2) : ℂ) * qspRSeq n (fun i ↦ Φ i.succ) x 1 0) := by
  simp [qspRSeq, qspZ, qspR, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem qspRSeq_succ_apply_one_zero (n : ℕ) (Φ : Fin (n + 2) → ℝ) (x : ℝ) :
    qspRSeq (n + 1) Φ x 1 0 =
      Complex.exp (-(Φ 0 * Complex.I)) *
        ((Real.sqrt (1 - x ^ 2) : ℂ) * qspRSeq n (fun i ↦ Φ i.succ) x 0 0 -
          (x : ℂ) * qspRSeq n (fun i ↦ Φ i.succ) x 1 0) := by
  simp [qspRSeq, qspZ, qspR, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Reflection convention conjugation: negating all phases conjugates every entry of `qspRSeq`. -/
theorem qspRSeq_neg_phases (d : ℕ) (Ψ : Fin (d + 1) → ℝ) (x : ℝ) (i j : Fin 2) :
    qspRSeq d (-Ψ) x i j = star (qspRSeq d Ψ x i j) := by
  induction d generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;>
      simp [qspRSeq, qspZ, ← Complex.exp_conj]
  | succ d ih =>
    have hZ : ∀ a b : Fin 2, qspZ (-Ψ 0) a b = star (qspZ (Ψ 0) a b) := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [qspZ, ← Complex.exp_conj]
    have hR : ∀ a b : Fin 2, qspR x a b = star (qspR x a b) := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [qspR]
    simp only [qspRSeq, Pi.neg_apply, Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htail : qspRSeq d (fun m ↦ -Ψ m.succ) x k j =
        star (qspRSeq d (fun m ↦ Ψ m.succ) x k j) := ih (fun m ↦ Ψ m.succ) k j
    rw [htail]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hZ i l]
    conv_lhs => rw [hR l k]

/-- Relation between `W(x)` and `R(x)`: `W(x) = i • (Z_{-π/4} R(x) Z_{-π/4})`. -/
theorem qspW_eq_I_smul_qspR (x : ℝ) :
    qspW x = Complex.I • (qspZ (-(Real.pi / 4)) * qspR x * qspZ (-(Real.pi / 4))) := by
  have hexp1 : Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I)) *
      Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I)) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : -((Real.pi : ℂ) / 4 * Complex.I) + -((Real.pi : ℂ) / 4 * Complex.I) =
        -((Real.pi / 2 : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hexp2 : Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I)) *
      Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp3 : Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) *
      Complex.exp (-((Real.pi : ℂ) / 4 * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp4 : Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) *
      Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) = Complex.I := by
    rw [← Complex.exp_add]
    have harg : (Real.pi : ℂ) / 4 * Complex.I + (Real.pi : ℂ) / 4 * Complex.I =
        (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspW, qspR, qspZ]
  · linear_combination -(Complex.I * (x : ℂ)) * hexp1 + (x : ℂ) * Complex.I_mul_I
  · linear_combination -(Real.sqrt (1 - x ^ 2) : ℂ) * hexp2
  · linear_combination -(Real.sqrt (1 - x ^ 2) : ℂ) * hexp3
  · linear_combination (Complex.I * (x : ℂ)) * hexp4 + (x : ℂ) * Complex.I_mul_I

private theorem qspZ_mul_qspRSeq (d : ℕ) (α : ℝ) (Ψ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspZ α * qspRSeq d Ψ x = qspRSeq d (Function.update Ψ 0 (α + Ψ 0)) x := by
  cases d with
  | zero =>
    simp [qspRSeq, qspZ_mul_qspZ]
  | succ d =>
    simp only [qspRSeq, ← Matrix.mul_assoc, qspZ_mul_qspZ, Function.update_self]
    have hfun : (fun i : Fin (d + 1) ↦ Function.update Ψ 0 (α + Ψ 0) i.succ) =
        (fun i : Fin (d + 1) ↦ Ψ i.succ) := by
      funext i
      exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
    rw [hfun]

/-- Phase conversion from the `W(x)` convention to the reflection `R(x)` convention. -/
private theorem exists_qspRSeq_of_qspWSeq (d : ℕ) (Φ : Fin (d + 1) → ℝ) :
    ∃ Ψ : Fin (d + 1) → ℝ, ∀ x : ℝ,
      qspWSeq d Φ x = (Complex.I ^ d) • qspRSeq d Ψ x := by
  induction d with
  | zero =>
    exact ⟨Φ, fun x ↦ by simp [qspWSeq, qspRSeq]⟩
  | succ d ih =>
    obtain ⟨Ψ', hΨ'⟩ := ih (fun i ↦ Φ i.succ)
    let Ψ₁ : Fin (d + 1) → ℝ := Function.update Ψ' 0 (-(Real.pi / 4) + Ψ' 0)
    let Ψ : Fin (d + 2) → ℝ := Fin.cons (Φ 0 - Real.pi / 4) Ψ₁
    refine ⟨Ψ, fun x ↦ ?_⟩
    have hcons0 : Ψ 0 = Φ 0 - Real.pi / 4 := by simp [Ψ]
    have hconss : (fun i : Fin (d + 1) ↦ Ψ i.succ) = Ψ₁ := by funext i; simp [Ψ]
    calc qspWSeq (d + 1) Φ x
        = qspZ (Φ 0) * qspW x * qspWSeq d (fun i ↦ Φ i.succ) x := rfl
      _ = qspZ (Φ 0) * (Complex.I • (qspZ (-(Real.pi / 4)) * qspR x * qspZ (-(Real.pi / 4)))) *
            ((Complex.I ^ d) • qspRSeq d Ψ' x) := by rw [qspW_eq_I_smul_qspR, hΨ']
      _ = (Complex.I ^ (d + 1)) •
            ((qspZ (Φ 0) * qspZ (-(Real.pi / 4))) * qspR x *
              (qspZ (-(Real.pi / 4)) * qspRSeq d Ψ' x)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, pow_succ]
      _ = (Complex.I ^ (d + 1)) • qspRSeq (d + 1) Ψ x := by
            rw [qspZ_mul_qspZ, qspZ_mul_qspRSeq]
            simp [qspRSeq, hcons0, hconss, Ψ₁, sub_eq_add_neg]

/-! ### QSP Phase Extraction (Gilyén et al. Theorem 3) -/

/-- Coefficientwise complex conjugation of a polynomial in `ℂ[X]`. -/
private noncomputable def conjPoly (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

private theorem eval_conjPoly_ofReal (P : ℂ[X]) (x : ℝ) :
    (conjPoly P).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [conjPoly, Polynomial.map_add, eval_add, star_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a =>
    simp [conjPoly, Polynomial.map_monomial, Complex.conj_ofReal]

private theorem coeff_conjPoly (P : ℂ[X]) (k : ℕ) : (conjPoly P).coeff k = star (P.coeff k) := by
  simp [conjPoly, Polynomial.coeff_map]

private theorem natDegree_conjPoly_le (P : ℂ[X]) : (conjPoly P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_map_le

private theorem eval_conjPoly_neg {P : ℂ[X]} {d : ℕ}
    (hpar : ∀ x : ℝ, P.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ d * P.eval (x : ℂ)) (x : ℝ) :
    (conjPoly P).eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ d * (conjPoly P).eval (x : ℂ) := by
  rw [eval_conjPoly_ofReal, eval_conjPoly_ofReal, hpar x, star_mul', star_pow, star_neg, star_one,
    mul_comm]

private theorem cpoly_eq_of_eval_Icc {p q : ℂ[X]}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval (x : ℂ) = q.eval (x : ℂ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  obtain ⟨z, ⟨x, hxI, rfl⟩, hznot⟩ := hinf.exists_notMem_finset (p - q).roots.toFinset
  have hroot : (x : ℂ) ∈ (p - q).roots := by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, h x hxI, sub_self]
  exact hznot (Multiset.mem_toFinset.mpr hroot)

private theorem coeff_comp_neg_X_complex (P : ℂ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℂ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : ℂ[X]) = C (-1) * X by simp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; simp [Polynomial.coeff_monomial]; ring
    · simp [Polynomial.coeff_monomial, Ne.symm h]

private theorem cpoly_coeff_zero_of_parity {P : ℂ[X]} {d : ℕ}
    (hpar : ∀ x : ℝ, P.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ d * P.eval (x : ℂ))
    {k : ℕ} (hk : k % 2 ≠ d % 2) : P.coeff k = 0 := by
  have hcomp : P.comp (-X) = C ((-1 : ℂ) ^ d) * P := by
    refine cpoly_eq_of_eval_Icc fun x _ ↦ ?_
    simp [Polynomial.eval_comp, ← Complex.ofReal_neg, hpar x]
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff k) hcomp
  rw [coeff_comp_neg_X_complex, Polynomial.coeff_C_mul] at hcoeff
  have hdiff : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ d) := by
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1 <;>
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · omega
    · conv_lhs => rw [neg_one_pow_eq_pow_mod_two, hk0]
      conv_rhs => rw [neg_one_pow_eq_pow_mod_two, hd1]
      norm_num
    · conv_lhs => rw [neg_one_pow_eq_pow_mod_two, hk1]
      conv_rhs => rw [neg_one_pow_eq_pow_mod_two, hd0]
      norm_num
    · omega
  rw [hdiff] at hcoeff
  have h2 : (2 : ℂ) * ((-1 : ℂ) ^ d * P.coeff k) = 0 := by linear_combination -hcoeff
  have h1 : (-1 : ℂ) ^ d * P.coeff k = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d (by norm_num))

/-- **QSP Phase Angle Extraction** (Gilyén et al. 2019, Theorem 3):
any pair of complex polynomials `(P, Q)` of degrees `≤ d` and `≤ d - 1` with parities `d mod 2`
and `(d - 1) mod 2` satisfying `‖P(x)‖² + (1 - x²) ‖Q(x)‖² = 1` on `[-1, 1]` is realized by a
length-`(d + 1)` sequence of `SU(2)` QSP phases. -/
theorem qsp_phase_extraction :
    ∀ (d : ℕ) (P Q : ℂ[X]),
      P.natDegree ≤ d →
      (d = 0 → Q = 0) →
      (1 ≤ d → Q.natDegree ≤ d - 1 ∧
        ∀ x : ℝ, Q.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ (d - 1) * Q.eval (x : ℂ)) →
      (∀ x : ℝ, P.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ d * P.eval (x : ℂ)) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) →
      ∃ Φ : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        qspWSeq d Φ x =
          !![P.eval (x : ℂ),
             Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ);
             Complex.I * star (Q.eval (x : ℂ)) * (Real.sqrt (1 - x ^ 2) : ℂ),
             star (P.eval (x : ℂ))] := by
  intro d
  induction d with
  | zero =>
    intro P Q hPdeg hQ0 _ _ hnorm
    have hQ : Q = 0 := hQ0 rfl
    have hPc : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hPdeg
    have hnorm0 : ‖P.coeff 0‖ = 1 := by
      have h0 := hnorm 0 ⟨by norm_num, by norm_num⟩
      rw [hPc, hQ] at h0
      simp only [eval_C, eval_zero, norm_zero, sq, mul_zero, add_zero] at h0
      nlinarith [norm_nonneg (P.coeff 0)]
    set φ : ℝ := Complex.arg (P.coeff 0)
    have hexp : Complex.exp (φ * Complex.I) = P.coeff 0 := by
      have := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
      rw [hnorm0, Complex.ofReal_one, one_mul] at this
      exact this
    refine ⟨fun _ ↦ φ, fun x _ ↦ ?_⟩
    rw [hPc, hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [qspWSeq, qspZ, hexp, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        eval_C, eval_zero, mul_zero, zero_mul, star_zero, RCLike.star_def, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← hexp, ← Complex.exp_conj]
    simp [mul_comm]
  | succ d ih =>
    intro P Q hPdeg _ hQinfo hPpar hnorm
    obtain ⟨hQdeg, hQpar⟩ := hQinfo (Nat.succ_pos d)
    simp only [Nat.add_sub_cancel] at hQdeg hQpar
    -- Polynomial normalization identity in ℂ[X]
    have hpoly_norm : P * conjPoly P + (1 - X ^ 2) * (Q * conjPoly Q) = 1 := by
      refine cpoly_eq_of_eval_Icc fun x hx ↦ ?_
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_conjPoly_ofReal]
      have h1 : P.eval (x : ℂ) * star (P.eval (x : ℂ)) = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2 : Q.eval (x : ℂ) * star (Q.eval (x : ℂ)) = ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, h2]
      have hn := hnorm x hx
      have hcast : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [hn]; simp
      simpa using hcast
    -- Extract leading coefficient equality ‖p‖ = ‖q‖
    set p : ℂ := P.coeff (d + 1)
    set q : ℂ := Q.coeff d
    have hnorm_pq : ‖p‖ = ‖q‖ := by
      have hc := congrArg (fun R : ℂ[X] ↦ R.coeff (2 * d + 2)) hpoly_norm
      simp only [Polynomial.coeff_add, Polynomial.coeff_one,
        show (2 * d + 2 = 0) = False by simp, ↓reduceIte] at hc
      have hP_top : (P * conjPoly P).coeff (2 * d + 2) = p * star p := by
        rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single ((d + 1, d + 1) : ℕ × ℕ)]
        · rw [coeff_conjPoly]
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : d + 1 < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg ha), zero_mul]
          · have hb : d + 1 < ab.2 := by
              by_contra hnb
              exact hne (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (natDegree_conjPoly_le P |>.trans hPdeg) hb), mul_zero]
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
      have hQ_top : ((1 - X ^ 2) * (Q * conjPoly Q)).coeff (2 * d + 2) = -(q * star q) := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub]
        have hdegQQ : (Q * conjPoly Q).natDegree ≤ 2 * d :=
          (Polynomial.natDegree_mul_le).trans (by
            have := natDegree_conjPoly_le Q; omega)
        have hzero : (Q * conjPoly Q).coeff (2 * d + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hshift : (X ^ 2 * (Q * conjPoly Q)).coeff (2 * d + 2) =
            (Q * conjPoly Q).coeff (2 * d) := by
          rw [Polynomial.coeff_X_pow_mul']
          simp
        rw [hzero, hshift, zero_sub]
        congr 1
        rw [Polynomial.coeff_mul, Finset.sum_eq_single ((d, d) : ℕ × ℕ)]
        · rw [coeff_conjPoly]
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : d < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg ha), zero_mul]
          · have hb : d < ab.2 := by
              by_contra hnb
              exact hne (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (natDegree_conjPoly_le Q |>.trans hQdeg) hb), mul_zero]
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
      rw [hP_top, hQ_top] at hc
      have h1 : p * star p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2 : q * star q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, h2] at hc
      have hsq : ‖p‖ ^ 2 = ‖q‖ ^ 2 := by
        have hsub : ((‖p‖ ^ 2 - ‖q‖ ^ 2 : ℝ) : ℂ) = 0 := by
          rw [Complex.ofReal_sub]; linear_combination hc
        linarith [Complex.ofReal_eq_zero.mp hsub]
      nlinarith [norm_nonneg p, norm_nonneg q]
    -- Choose φ₀ so that e^{-i φ₀} p = e^{i φ₀} star q
    have hexists_φ : ∃ φ : ℝ,
        Complex.exp (-(φ * Complex.I)) * p = Complex.exp (φ * Complex.I) * star q := by
      by_cases hq0 : q = 0
      · have hp0 : p = 0 := by
          have : ‖p‖ = 0 := by rw [hnorm_pq, hq0, norm_zero]
          exact norm_eq_zero.mp this
        exact ⟨0, by simp [hp0, hq0]⟩
      · set z : ℂ := p / star q
        have hsq0 : star q ≠ 0 := by simpa using hq0
        have hznorm : ‖z‖ = 1 := by
          simp only [z, norm_div, norm_star, hnorm_pq]
          exact div_self (norm_ne_zero_iff.mpr hq0)
        set φ : ℝ := Complex.arg z / 2
        refine ⟨φ, ?_⟩
        have hexp2 : Complex.exp (φ * Complex.I) * Complex.exp (φ * Complex.I) = z := by
          rw [← Complex.exp_add]
          have harg : (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I =
              (Complex.arg z : ℂ) * Complex.I := by
            simp only [φ]; push_cast; ring
          rw [harg]
          have := Complex.norm_mul_exp_arg_mul_I z
          rwa [hznorm, Complex.ofReal_one, one_mul] at this
        have hinv : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
          rw [← Complex.exp_add]; simp
        have hmul : Complex.exp (φ * Complex.I) * Complex.exp (φ * Complex.I) * star q = p := by
          rw [hexp2]; exact div_mul_cancel₀ p hsq0
        calc Complex.exp (-(φ * Complex.I)) * p
            = Complex.exp (-(φ * Complex.I)) *
                (Complex.exp (φ * Complex.I) * Complex.exp (φ * Complex.I) * star q) := by
              rw [hmul]
          _ = (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I)) *
                (Complex.exp (φ * Complex.I) * star q) := by ring
          _ = Complex.exp (φ * Complex.I) * star q := by rw [hinv, one_mul]
    obtain ⟨φ, hφ⟩ := hexists_φ
    have hφ_star : Complex.exp (-(φ * Complex.I)) * q = Complex.exp (φ * Complex.I) * star p := by
      have hs := congrArg star hφ
      simp only [star_mul', star_star] at hs
      have h1 : star (Complex.exp (-(φ * Complex.I))) = Complex.exp (φ * Complex.I) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
      have h2 : star (Complex.exp (φ * Complex.I)) = Complex.exp (-(φ * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
      rw [h1, h2] at hs
      exact hs.symm
    -- Reduced polynomials P', Q' corresponding to W(x)ᴴ * Z(-φ) * M(x)
    set eM : ℂ := Complex.exp (-(φ * Complex.I))
    set eP : ℂ := Complex.exp (φ * Complex.I)
    let P' : ℂ[X] := C eM * X * P + C eP * (1 - X ^ 2) * conjPoly Q
    let Q' : ℂ[X] := C eM * X * Q - C eP * conjPoly P
    have hP'_deg : P'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      have h1 : (C eM * X * P).coeff k = if k = 0 then 0 else eM * P.coeff (k - 1) := by
        cases k with
        | zero => simp [mul_assoc]
        | succ m => simp [mul_assoc, coeff_X_mul]
      have h2 : (C eP * (1 - X ^ 2) * conjPoly Q).coeff k =
          eP * star (Q.coeff k) - (if k < 2 then 0 else eP * star (Q.coeff (k - 2))) := by
        rw [mul_sub, mul_one, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_conjPoly]
        congr 1
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        by_cases hk2 : k < 2
        · simp [show ¬(2 ≤ k) by omega, hk2]
        · simp [show 2 ≤ k by omega, hk2, coeff_conjPoly]
      simp only [P', Polynomial.coeff_add, h1, h2]
      by_cases hk1 : k = d + 1
      · subst hk1
        have hP_d : P.coeff d = 0 := cpoly_coeff_zero_of_parity hPpar (by omega)
        have hQ_d1 : Q.coeff (d + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp [hP_d, hQ_d1]
        · have hQ_dm1 : Q.coeff (d - 1) = 0 := cpoly_coeff_zero_of_parity hQpar (by omega)
          have hsub : d + 1 - 2 = d - 1 := by omega
          simp [hP_d, hQ_d1, show ¬(d + 1 < 2) by omega, hsub, hQ_dm1]
      · by_cases hk2 : k = d + 2
        · subst hk2
          have hQ_d2 : Q.coeff (d + 2) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hQ_d2, star_zero, mul_zero, show ¬(d + 2 < 2) by omega,
            zero_sub]
          have hsub1 : d + 2 - 1 = d + 1 := by omega
          rw [hsub1]
          exact sub_eq_zero.mpr hφ
        · have hgt : d + 2 < k := by omega
          have hPk : P.coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQk : Q.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQk2 : Q.coeff (k - 2) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [show k ≠ 0 by omega, show ¬(k < 2) by omega, hPk, hQk, hQk2]
    have hQ'_deg : ∀ k : ℕ, d ≤ k → Q'.coeff k = 0 := by
      intro k hk
      have h1 : (C eM * X * Q).coeff k = if k = 0 then 0 else eM * Q.coeff (k - 1) := by
        cases k with
        | zero => simp [mul_assoc]
        | succ m => simp [mul_assoc, coeff_X_mul]
      simp only [Q', Polynomial.coeff_sub, h1, Polynomial.coeff_C_mul, coeff_conjPoly]
      by_cases hkd : k = d
      · subst k
        have hP_d : P.coeff d = 0 := cpoly_coeff_zero_of_parity hPpar (by omega)
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp [hP_d]
        · have hQ_dm1 : Q.coeff (d - 1) = 0 := cpoly_coeff_zero_of_parity hQpar (by omega)
          simp [show d ≠ 0 by omega, hP_d, hQ_dm1]
      · by_cases hkd1 : k = d + 1
        · subst k
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact sub_eq_zero.mpr hφ_star
        · have hPk : P.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQk : Q.coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [show k ≠ 0 by omega, hPk, hQk]
    have hQ'_zero : d = 0 → Q' = 0 := by
      intro hd0; subst hd0; ext k; exact hQ'_deg k (Nat.zero_le k)
    have hQ'_info : 1 ≤ d → Q'.natDegree ≤ d - 1 ∧
        ∀ x : ℝ, Q'.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ (d - 1) * Q'.eval (x : ℂ) := by
      intro hd1
      refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hQ'_deg k (by omega),
        fun x ↦ ?_⟩
      simp only [Q', eval_sub, eval_mul, eval_C, eval_X, Complex.ofReal_neg]
      have hQneg : Q.eval (-(x : ℂ)) = (-1 : ℂ) ^ d * Q.eval (x : ℂ) := by
        simpa [Complex.ofReal_neg] using hQpar x
      have hPneg : (conjPoly P).eval (-(x : ℂ)) =
          (-1 : ℂ) ^ (d + 1) * (conjPoly P).eval (x : ℂ) := by
        simpa [Complex.ofReal_neg] using eval_conjPoly_neg hPpar x
      rw [hQneg, hPneg]
      have hpow1 : (-1 : ℂ) ^ (d + 1) = (-1 : ℂ) ^ (d - 1) := by
        rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; norm_num
      have hpow2 : -((-1 : ℂ) ^ d) = (-1 : ℂ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hpow1]; linear_combination (eM * (x : ℂ) * Q.eval (x : ℂ)) * hpow2
    have hP'_par : ∀ x : ℝ, P'.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ d * P'.eval (x : ℂ) := by
      intro x
      simp only [P', eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X,
        Complex.ofReal_neg, neg_sq]
      have hPneg : P.eval (-(x : ℂ)) = (-1 : ℂ) ^ (d + 1) * P.eval (x : ℂ) := by
        simpa [Complex.ofReal_neg] using hPpar x
      have hQneg : (conjPoly Q).eval (-(x : ℂ)) = (-1 : ℂ) ^ d * (conjPoly Q).eval (x : ℂ) := by
        simpa [Complex.ofReal_neg] using eval_conjPoly_neg hQpar x
      rw [hPneg, hQneg, pow_succ]; ring
    -- Matrix factorization: M'(x) = W(x)ᴴ * Z(-φ) * M(x)
    have hstep_mat : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (qspW x)ᴴ * qspZ (-φ) *
          !![P.eval (x : ℂ),
             Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ);
             Complex.I * star (Q.eval (x : ℂ)) * (Real.sqrt (1 - x ^ 2) : ℂ),
             star (P.eval (x : ℂ))] =
          !![P'.eval (x : ℂ),
             Complex.I * Q'.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ);
             Complex.I * star (Q'.eval (x : ℂ)) * (Real.sqrt (1 - x ^ 2) : ℂ),
             star (P'.eval (x : ℂ))] := by
      intro x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq : ((Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) =
          (1 - (x : ℂ) ^ 2) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; rfl
      have hsM : star eM = eP := by
        simp only [eM, eP, Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
      have hsP : star eP = eM := by
        simp only [eM, eP, Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
      have hP'e : P'.eval (x : ℂ) = eM * (x : ℂ) * P.eval (x : ℂ) +
          eP * (1 - (x : ℂ) ^ 2) * star (Q.eval (x : ℂ)) := by
        simp [P', eval_conjPoly_ofReal]
      have hQ'e : Q'.eval (x : ℂ) = eM * (x : ℂ) * Q.eval (x : ℂ) - eP * star (P.eval (x : ℂ)) := by
        simp [Q', eval_conjPoly_ofReal]
      have hP'es : star (P'.eval (x : ℂ)) = eP * (x : ℂ) * star (P.eval (x : ℂ)) +
          eM * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
        rw [hP'e]; simp [hsM, hsP]
      have hQ'es : star (Q'.eval (x : ℂ)) =
          eP * (x : ℂ) * star (Q.eval (x : ℂ)) - eM * P.eval (x : ℂ) := by
        rw [hQ'e]; simp [hsM, hsP]
      ext i j
      fin_cases i <;> fin_cases j
      · suffices (x : ℂ) * Complex.exp (-(↑φ * Complex.I)) * P.eval (x : ℂ) +
            -(Complex.I * ↑(Real.sqrt (1 - x ^ 2)) * Complex.exp (↑φ * Complex.I) *
              (Complex.I * (starRingEnd ℂ) (Q.eval (x : ℂ)) * ↑(Real.sqrt (1 - x ^ 2)))) =
            P'.eval (x : ℂ) by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, qspW, qspZ] using this
        rw [hP'e]; simp only [eM, eP, Complex.star_def]
        linear_combination (-(Complex.I * Complex.I) * Complex.exp (φ * Complex.I) *
            (starRingEnd ℂ) (Q.eval (x : ℂ))) * hsq -
          (Complex.exp (φ * Complex.I) * (1 - (x : ℂ) ^ 2) *
            (starRingEnd ℂ) (Q.eval (x : ℂ))) * Complex.I_mul_I
      · suffices (x : ℂ) * Complex.exp (-(↑φ * Complex.I)) *
              (Complex.I * Q.eval (x : ℂ) * ↑(Real.sqrt (1 - x ^ 2))) +
            -(Complex.I * ↑(Real.sqrt (1 - x ^ 2)) * Complex.exp (↑φ * Complex.I) *
              (starRingEnd ℂ) (P.eval (x : ℂ))) =
            Complex.I * Q'.eval (x : ℂ) * ↑(Real.sqrt (1 - x ^ 2)) by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, qspW, qspZ] using this
        rw [hQ'e]; simp only [eM, eP, Complex.star_def]; ring
      · suffices -(Complex.I * ↑(Real.sqrt (1 - x ^ 2)) * Complex.exp (-(↑φ * Complex.I)) *
              P.eval (x : ℂ)) +
            (x : ℂ) * Complex.exp (↑φ * Complex.I) *
              (Complex.I * (starRingEnd ℂ) (Q.eval (x : ℂ)) * ↑(Real.sqrt (1 - x ^ 2))) =
            Complex.I * (starRingEnd ℂ) (Q'.eval (x : ℂ)) * ↑(Real.sqrt (1 - x ^ 2)) by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, qspW, qspZ] using this
        rw [← Complex.star_def, hQ'es]; simp only [eM, eP, Complex.star_def]; ring
      · suffices -(Complex.I * ↑(Real.sqrt (1 - x ^ 2)) * Complex.exp (-(↑φ * Complex.I)) *
              (Complex.I * Q.eval (x : ℂ) * ↑(Real.sqrt (1 - x ^ 2)))) +
            (x : ℂ) * Complex.exp (↑φ * Complex.I) * (starRingEnd ℂ) (P.eval (x : ℂ)) =
            (starRingEnd ℂ) (P'.eval (x : ℂ)) by
          simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, qspW, qspZ] using this
        rw [← Complex.star_def, hP'es]; simp only [eM, eP, Complex.star_def]
        linear_combination (-(Complex.I * Complex.I) * Complex.exp (-(φ * Complex.I)) *
            Q.eval (x : ℂ)) * hsq -
          (Complex.exp (-(φ * Complex.I)) * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ)) * Complex.I_mul_I
    have hnorm' : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 = 1 := by
      intro x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      let M : Matrix (Fin 2) (Fin 2) ℂ :=
        !![P.eval (x : ℂ), Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ);
           Complex.I * star (Q.eval (x : ℂ)) * (Real.sqrt (1 - x ^ 2) : ℂ), star (P.eval (x : ℂ))]
      have hM_unit : Mᴴ * M = 1 := by
        have hsq : ((Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) =
            (1 - (x : ℂ) ^ 2) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; rfl
        have hn : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [hnorm x hx]; simp
        have hPsq : (starRingEnd ℂ) (P.eval (x : ℂ)) * P.eval (x : ℂ) =
            ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hQsq : Q.eval (x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ)) =
            ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hn' : ↑(‖P.eval (x : ℂ)‖ ^ 2) + (1 - (x : ℂ) ^ 2) * ↑(‖Q.eval (x : ℂ)‖ ^ 2) = 1 := by
          simpa using hn
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
        · linear_combination hPsq +
            (-(Complex.I * Complex.I) * Q.eval (x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))) * hsq -
            ((1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))) *
              Complex.I_mul_I + (1 - (x : ℂ) ^ 2) * hQsq + hn'
        · ring
        · ring
        · linear_combination hPsq +
            (-(Complex.I * Complex.I) * Q.eval (x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))) * hsq -
            ((1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) * (starRingEnd ℂ) (Q.eval (x : ℂ))) *
              Complex.I_mul_I + (1 - (x : ℂ) ^ 2) * hQsq + hn'
      let M' : Matrix (Fin 2) (Fin 2) ℂ := (qspW x)ᴴ * qspZ (-φ) * M
      have hM'_unit : M'ᴴ * M' = 1 := by
        have hW : qspW x * (qspW x)ᴴ = 1 := mem_unitaryGroup_iff.mp (qspW_mem_unitary hx)
        have hZ : (qspZ (-φ))ᴴ * qspZ (-φ) = 1 :=
          mem_unitaryGroup_iff'.mp (qspZ_mem_unitary (-φ))
        calc M'ᴴ * M' = Mᴴ * ((qspZ (-φ))ᴴ * ((qspW x * (qspW x)ᴴ) * qspZ (-φ))) * M := by
              simp only [M', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = Mᴴ * ((qspZ (-φ))ᴴ * qspZ (-φ)) * M := by rw [hW, one_mul]
          _ = Mᴴ * M := by rw [hZ, mul_one]
          _ = 1 := hM_unit
      have h00 := congrFun (congrFun hM'_unit 0) 0
      dsimp only [M', M] at h00
      rw [hstep_mat x hx] at h00
      simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.star_def, RingHomCompTriple.comp_apply,
        RingHom.id_apply] at h00
      have hsq : ((Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) =
          (1 - (x : ℂ) ^ 2) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; rfl
      have hP'sq : (starRingEnd ℂ) (P'.eval (x : ℂ)) * P'.eval (x : ℂ) =
          ((‖P'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hQ'sq : Q'.eval (x : ℂ) * (starRingEnd ℂ) (Q'.eval (x : ℂ)) =
          ((‖Q'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hrew : ((‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow x]
        linear_combination -hP'sq - (1 - (x : ℂ) ^ 2) * hQ'sq -
          (-(Complex.I * Complex.I) * Q'.eval (x : ℂ) * (starRingEnd ℂ) (Q'.eval (x : ℂ))) * hsq +
          ((1 - (x : ℂ) ^ 2) * Q'.eval (x : ℂ) * (starRingEnd ℂ) (Q'.eval (x : ℂ))) *
            Complex.I_mul_I + h00
      exact Complex.ofReal_injective (by simpa using hrew)
    obtain ⟨Φ', hΦ'⟩ := ih P' Q' hP'_deg hQ'_zero hQ'_info hP'_par hnorm'
    refine ⟨Fin.cons φ Φ', fun x hx ↦ ?_⟩
    have hcons0 : (Fin.cons φ Φ' : Fin (d + 2) → ℝ) 0 = φ := rfl
    have hconss : (fun i : Fin (d + 1) ↦ (Fin.cons φ Φ' : Fin (d + 2) → ℝ) i.succ) = Φ' := by
      funext i; rfl
    rw [qspWSeq, hcons0, hconss, hΦ' x hx, ← hstep_mat x hx]
    have hW : qspW x * (qspW x)ᴴ = 1 := mem_unitaryGroup_iff.mp (qspW_mem_unitary hx)
    have hZ : qspZ φ * qspZ (-φ) = 1 := by rw [qspZ_mul_qspZ, add_neg_cancel, qspZ_zero]
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![P.eval (x : ℂ), Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ);
         Complex.I * star (Q.eval (x : ℂ)) * (Real.sqrt (1 - x ^ 2) : ℂ),
         star (P.eval (x : ℂ))]
    calc qspZ φ * qspW x * ((qspW x)ᴴ * qspZ (-φ) * M)
        = qspZ φ * (qspW x * (qspW x)ᴴ) * qspZ (-φ) * M := by
          simp only [Matrix.mul_assoc]
      _ = (qspZ φ * qspZ (-φ)) * M := by rw [hW, mul_one]
      _ = M := by rw [hZ, one_mul]

private theorem eval_map_ofReal (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.map_monomial, Complex.coe_algebraMap]

/-- **Real-Polynomial Reflection-Convention QSP Theorem**:
for every real polynomial `P` of degree at most `d`, parity `d mod 2`, and `|P(x)| ≤ 1` on
`[-1, 1]`, there exists a phase sequence `Ψ : Fin (d + 1) → ℝ` such that for all `x ∈ [-1, 1]`,
`((qspRSeq d Ψ x) 0 0 + (qspRSeq d (-Ψ) x) 0 0) / 2 = P(x)`. -/
theorem qsp_real_poly_reflection {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d)
    (hpar : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ∃ Ψ : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ((qspRSeq d Ψ x 0 0 + qspRSeq d (-Ψ) x 0 0) / 2 = ((P.eval x : ℝ) : ℂ)) ∧
      (qspRSeq d Ψ x 0 0).re = P.eval x := by
  obtain ⟨A, B, hAdeg, hApar, hB0, hBinfo, hnorm_poly⟩ := qsp_real_completion hdeg hpar hbdd
  let Pc : ℂ[X] :=
    C (Complex.I ^ d) * (P.map (algebraMap ℝ ℂ) + C Complex.I * A.map (algebraMap ℝ ℂ))
  let Qc : ℂ[X] := C (Complex.I ^ d) * B.map (algebraMap ℝ ℂ)
  have hPc_deg : Pc.natDegree ≤ d := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans ?_)
    refine max_le ((Polynomial.natDegree_map_le).trans hdeg) ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_map_le).trans hAdeg)
  have hQc0 : d = 0 → Qc = 0 := fun hd0 ↦ by simp [Qc, hB0 hd0]
  have hQc_info : 1 ≤ d → Qc.natDegree ≤ d - 1 ∧
      ∀ x : ℝ, Qc.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ (d - 1) * Qc.eval (x : ℂ) := by
    intro hd1
    obtain ⟨hBdeg, hBpar⟩ := hBinfo hd1
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_map_le).trans hBdeg),
      fun x ↦ ?_⟩
    simp only [Qc, eval_mul, eval_C, eval_map_ofReal, hBpar x]
    push_cast; ring
  have hPc_par : ∀ x : ℝ, Pc.eval ((-x : ℝ) : ℂ) = (-1 : ℂ) ^ d * Pc.eval (x : ℂ) := by
    intro x
    simp only [Pc, eval_mul, eval_add, eval_C, eval_map_ofReal, hpar x, hApar x]
    push_cast; ring
  have hnorm_c : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖Pc.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Qc.eval (x : ℂ)‖ ^ 2 = 1 := by
    intro x _
    have hPe : Pc.eval (x : ℂ) =
        Complex.I ^ d * (((P.eval x : ℝ) : ℂ) + Complex.I * ((A.eval x : ℝ) : ℂ)) := by
      simp only [Pc, eval_mul, eval_add, eval_C, eval_map_ofReal]
    have hQe : Qc.eval (x : ℂ) = Complex.I ^ d * ((B.eval x : ℝ) : ℂ) := by
      simp only [Qc, eval_mul, eval_C, eval_map_ofReal]
    have hId : ‖Complex.I ^ d‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
    rw [hPe, hQe, norm_mul, norm_mul, hId, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    have hPA : ‖((P.eval x : ℝ) : ℂ) + Complex.I * ((A.eval x : ℝ) : ℂ)‖ ^ 2 =
        (P.eval x) ^ 2 + (A.eval x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hPA]
    have hev := congrArg (Polynomial.eval x) hnorm_poly
    simpa [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X] using hev
  obtain ⟨Φ, hΦ⟩ := qsp_phase_extraction d Pc Qc hPc_deg hQc0 hQc_info hPc_par hnorm_c
  obtain ⟨Ψ, hΨ⟩ := exists_qspRSeq_of_qspWSeq d Φ
  refine ⟨Ψ, fun x hx ↦ ?_⟩
  have h00 : qspRSeq d Ψ x 0 0 = ((P.eval x : ℝ) : ℂ) + Complex.I * ((A.eval x : ℝ) : ℂ) := by
    have h1 := congrFun (congrFun (hΨ x) 0) 0
    rw [hΦ x hx] at h1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Pc, eval_mul, eval_add, eval_C, eval_map_ofReal] at h1
    have hId0 : Complex.I ^ d ≠ 0 := pow_ne_zero d Complex.I_ne_zero
    exact mul_left_cancel₀ hId0 h1.symm
  have hre : (qspRSeq d Ψ x 0 0).re = P.eval x := by
    rw [h00]; simp
  refine ⟨?_, hre⟩
  rw [qspRSeq_neg_phases, h00]
  simp [Complex.conj_I]
  ring

/-! ### `SU(2)` Perturbation Bound & Odd-Parity Zero-Signal Property -/

/-- At `x = 0`, an odd-degree reflection QSP sequence has vanishing `(0, 0)` entry. -/
theorem qspRSeq_zero_entry_zero_of_odd {d : ℕ} (hodd : Odd d) (Ψ : Fin (d + 1) → ℝ) :
    qspRSeq d Ψ 0 0 0 = 0 := by
  have haux : ∀ (n : ℕ) (Φ : Fin (n + 1) → ℝ),
      (Even n → qspRSeq n Φ 0 0 1 = 0 ∧ qspRSeq n Φ 0 1 0 = 0) ∧
      (Odd n → qspRSeq n Φ 0 0 0 = 0 ∧ qspRSeq n Φ 0 1 1 = 0) := by
    intro n
    induction n with
    | zero =>
      intro Φ
      refine ⟨fun _ ↦ by simp [qspRSeq, qspZ], fun h ↦ absurd h (by decide)⟩
    | succ n ih =>
      intro Φ
      have hR0 : qspR 0 = !![0, 1; 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [qspR]
      obtain ⟨he, ho⟩ := ih (fun i ↦ Φ i.succ)
      constructor
      · intro hne
        have hno : Odd n := by
          obtain ⟨k, hk⟩ := hne
          exact ⟨k - 1, by omega⟩
        obtain ⟨h00, h11⟩ := ho hno
        simp [qspRSeq, qspZ, hR0, Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
      · intro hno
        have hne : Even n := by
          obtain ⟨k, hk⟩ := hno
          exact ⟨k, by omega⟩
        obtain ⟨h01, h10⟩ := he hne
        simp [qspRSeq, qspZ, hR0, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  exact ((haux d Ψ).2 hodd).1

/-- Operator-norm Lipschitz bound for `qspR`: `‖qspR x - qspR 0‖ ≤ 2 * |x|` for `x ∈ [-1, 1]`. -/
theorem l2_opNorm_qspR_sub_zero_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖qspR x - qspR 0‖ ≤ 2 * |x| := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_gap : |Real.sqrt (1 - x ^ 2) - 1| ≤ |x| := by
    have hge0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
    have hle1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    rw [abs_of_nonpos (by linarith), neg_sub]
    have hprod : (1 - Real.sqrt (1 - x ^ 2)) * (1 + Real.sqrt (1 - x ^ 2)) = x ^ 2 := by
      nlinarith [Real.sq_sqrt h1x]
    have hle_x2 : 1 - Real.sqrt (1 - x ^ 2) ≤ x ^ 2 := by nlinarith
    have hxabs : |x| ≤ 1 := abs_le.mpr hx
    have hx2_le : x ^ 2 ≤ |x| := by
      rw [← sq_abs x]; nlinarith [abs_nonneg x]
    linarith
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hM : qspR x - qspR 0 =
      !![(x : ℂ), (Real.sqrt (1 - x ^ 2) - 1 : ℂ);
         (Real.sqrt (1 - x ^ 2) - 1 : ℂ), -(x : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qspR]
  have hsq : ‖toEuclideanCLM (𝕜 := ℂ) (qspR x - qspR 0) v‖ ^ 2 ≤ (2 * |x| * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM, hM, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_mul]
    have hn0 : ‖(x : ℂ) * v.ofLp 0 + (Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 1‖ ≤
        |x| * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) := by
      calc ‖(x : ℂ) * v.ofLp 0 + (Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 1‖
          ≤ ‖(x : ℂ) * v.ofLp 0‖ + ‖(Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 1‖ := norm_add_le _ _
        _ = |x| * ‖v.ofLp 0‖ + |Real.sqrt (1 - x ^ 2) - 1| * ‖v.ofLp 1‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show (Real.sqrt (1 - x ^ 2) - 1 : ℂ) = ((Real.sqrt (1 - x ^ 2) - 1 : ℝ) : ℂ) by
                push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |x| * ‖v.ofLp 0‖ + |x| * ‖v.ofLp 1‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hsqrt_gap (norm_nonneg _))
        _ = |x| * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) := by ring
    have hn1 : ‖(Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 0 + -((x : ℂ) * v.ofLp 1)‖ ≤
        |x| * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) := by
      calc ‖(Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 0 + -((x : ℂ) * v.ofLp 1)‖
          ≤ ‖(Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 0‖ + ‖-((x : ℂ) * v.ofLp 1)‖ :=
            norm_add_le _ _
        _ = |Real.sqrt (1 - x ^ 2) - 1| * ‖v.ofLp 0‖ + |x| * ‖v.ofLp 1‖ := by
            rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show (Real.sqrt (1 - x ^ 2) - 1 : ℂ) = ((Real.sqrt (1 - x ^ 2) - 1 : ℝ) : ℂ) by
                push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |x| * ‖v.ofLp 0‖ + |x| * ‖v.ofLp 1‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hsqrt_gap (norm_nonneg _)) le_rfl
        _ = |x| * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) := by ring
    have hcs : (‖v.ofLp 0‖ + ‖v.ofLp 1‖) ^ 2 ≤ 2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v.ofLp 0‖ - ‖v.ofLp 1‖)]
    have h0sq : ‖(x : ℂ) * v.ofLp 0 + (Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 1‖ ^ 2 ≤
        |x| ^ 2 * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hn0 2
    have h1sq : ‖(Real.sqrt (1 - x ^ 2) - 1 : ℂ) * v.ofLp 0 + -((x : ℂ) * v.ofLp 1)‖ ^ 2 ≤
        |x| ^ 2 * (‖v.ofLp 0‖ + ‖v.ofLp 1‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hnorm_v : ‖v‖ ^ 2 = ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [sq_nonneg |x|, hnorm_v]
  have h1 : 0 ≤ 2 * |x| * ‖v‖ := by positivity
  nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℂ) (qspR x - qspR 0) v)]

private theorem l2_opNorm_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 :=
  l2_opNorm_le_one_of_mem_unitaryGroup hU

/-- **QSP `SU(2)` Perturbation Bound**: for any degree `d`, phase sequence `Ψ`, and `x ∈ [-1, 1]`,
`‖qspRSeq d Ψ x - qspRSeq d Ψ 0‖ ≤ 2 * d * |x|`. -/
theorem l2_opNorm_qspRSeq_sub_zero_le (d : ℕ) (Ψ : Fin (d + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖qspRSeq d Ψ x - qspRSeq d Ψ 0‖ ≤ 2 * (d : ℝ) * |x| := by
  induction d with
  | zero => simp [qspRSeq]
  | succ d ih =>
    have hdecomp : qspRSeq (d + 1) Ψ x - qspRSeq (d + 1) Ψ 0 =
        qspZ (Ψ 0) * (qspR x - qspR 0) * qspRSeq d (fun i ↦ Ψ i.succ) x +
        qspZ (Ψ 0) * qspR 0 *
          (qspRSeq d (fun i ↦ Ψ i.succ) x - qspRSeq d (fun i ↦ Ψ i.succ) 0) := by
      simp only [qspRSeq, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hdecomp]
    have hZ : ‖qspZ (Ψ 0)‖ ≤ 1 := l2_opNorm_le_one_of_unitary (qspZ_mem_unitary _)
    have hR0 : ‖qspR 0‖ ≤ 1 :=
      l2_opNorm_le_one_of_unitary (qspR_mem_unitary ⟨by norm_num, by norm_num⟩)
    have hSx : ‖qspRSeq d (fun i ↦ Ψ i.succ) x‖ ≤ 1 :=
      l2_opNorm_le_one_of_unitary (qspRSeq_mem_unitary d _ hx)
    have ht1 : ‖qspZ (Ψ 0) * (qspR x - qspR 0) * qspRSeq d (fun i ↦ Ψ i.succ) x‖ ≤ 2 * |x| := by
      calc ‖qspZ (Ψ 0) * (qspR x - qspR 0) * qspRSeq d (fun i ↦ Ψ i.succ) x‖
          ≤ ‖qspZ (Ψ 0) * (qspR x - qspR 0)‖ * ‖qspRSeq d (fun i ↦ Ψ i.succ) x‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖qspZ (Ψ 0)‖ * ‖qspR x - qspR 0‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) hSx (norm_nonneg _) (by positivity)
        _ ≤ (1 * (2 * |x|)) * 1 := by
            refine mul_le_mul_of_nonneg_right ?_ zero_le_one
            exact mul_le_mul hZ (l2_opNorm_qspR_sub_zero_le hx) (norm_nonneg _) zero_le_one
        _ = 2 * |x| := by ring
    have ht2 : ‖qspZ (Ψ 0) * qspR 0 *
          (qspRSeq d (fun i ↦ Ψ i.succ) x - qspRSeq d (fun i ↦ Ψ i.succ) 0)‖ ≤
        2 * (d : ℝ) * |x| := by
      calc ‖qspZ (Ψ 0) * qspR 0 *
              (qspRSeq d (fun i ↦ Ψ i.succ) x - qspRSeq d (fun i ↦ Ψ i.succ) 0)‖
          ≤ ‖qspZ (Ψ 0) * qspR 0‖ *
              ‖qspRSeq d (fun i ↦ Ψ i.succ) x - qspRSeq d (fun i ↦ Ψ i.succ) 0‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖qspZ (Ψ 0)‖ * ‖qspR 0‖) * (2 * (d : ℝ) * |x|) :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) (ih (fun i ↦ Ψ i.succ)) (norm_nonneg _)
              (by positivity)
        _ ≤ (1 * 1) * (2 * (d : ℝ) * |x|) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul hZ hR0 (norm_nonneg _) zero_le_one
        _ = 2 * (d : ℝ) * |x| := by ring
    calc ‖qspZ (Ψ 0) * (qspR x - qspR 0) * qspRSeq d (fun i ↦ Ψ i.succ) x +
            qspZ (Ψ 0) * qspR 0 *
              (qspRSeq d (fun i ↦ Ψ i.succ) x - qspRSeq d (fun i ↦ Ψ i.succ) 0)‖
        ≤ ‖qspZ (Ψ 0) * (qspR x - qspR 0) * qspRSeq d (fun i ↦ Ψ i.succ) x‖ +
          ‖qspZ (Ψ 0) * qspR 0 *
              (qspRSeq d (fun i ↦ Ψ i.succ) x - qspRSeq d (fun i ↦ Ψ i.succ) 0)‖ :=
          norm_add_le _ _
      _ ≤ 2 * |x| + 2 * (d : ℝ) * |x| := add_le_add ht1 ht2
      _ = 2 * ((d + 1 : ℕ) : ℝ) * |x| := by push_cast; ring

/-- For any odd-degree reflection QSP sequence, the `(0, 0)` amplitude at `x ∈ [-1, 1]` is bounded
by `2 * d * |x|` (fundamental degree barrier for amplifying exponentially small singular values). -/
theorem norm_qspRSeq_zero_zero_le_of_odd {d : ℕ} (hodd : Odd d) (Ψ : Fin (d + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖qspRSeq d Ψ x 0 0‖ ≤ 2 * (d : ℝ) * |x| := by
  have h0 : qspRSeq d Ψ 0 0 0 = 0 := qspRSeq_zero_entry_zero_of_odd hodd Ψ
  have hentry : ‖(qspRSeq d Ψ x - qspRSeq d Ψ 0) 0 0‖ ≤ ‖qspRSeq d Ψ x - qspRSeq d Ψ 0‖ := by
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℂ))
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e0, Fin.sum_univ_two]
      nlinarith [norm_nonneg e0]
    have hmul : ‖(qspRSeq d Ψ x - qspRSeq d Ψ 0) 0 0‖ ≤
        ‖toEuclideanCLM (𝕜 := ℂ) (qspRSeq d Ψ x - qspRSeq d Ψ 0) e0‖ := by
      have hcomp :=
        PiLp.norm_apply_le (toEuclideanCLM (𝕜 := ℂ) (qspRSeq d Ψ x - qspRSeq d Ψ 0) e0) 0
      simpa [e0, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        hcomp
    calc ‖(qspRSeq d Ψ x - qspRSeq d Ψ 0) 0 0‖
        ≤ ‖toEuclideanCLM (𝕜 := ℂ) (qspRSeq d Ψ x - qspRSeq d Ψ 0) e0‖ := hmul
      _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (qspRSeq d Ψ x - qspRSeq d Ψ 0)‖ * ‖e0‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖qspRSeq d Ψ x - qspRSeq d Ψ 0‖ := by rw [he0, mul_one, ← Matrix.cstar_norm_def]
  rw [Matrix.sub_apply, h0, sub_zero] at hentry
  exact hentry.trans (l2_opNorm_qspRSeq_sub_zero_le d Ψ hx)

end Papers.arxiv_2407_11744
