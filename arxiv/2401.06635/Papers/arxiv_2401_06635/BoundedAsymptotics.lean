module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles, Karolina Kropielnicka, "An
   elementary approach to splittings of unbounded operators", arXiv:2401.06635v1,
   https://arxiv.org/abs/2401.06635v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06635.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Bounded-Operator Symmetry and Taylor Asymptotics

Time-reversal symmetry of Strang splitting, failure of symmetry for palindromic Lie--Trotter
splitting, and classical Taylor error expansions for bounded operators on a real Banach space.

## Main declarations

* `Papers.arxiv_2401_06635.boundedStrangOp_comp_neg`,
  `Papers.arxiv_2401_06635.boundedStrangOp_neg_comp`: time-symmetry
  `Y_S(A, B; t) ∘ Y_S(A, B; -t) = id`.
* `Papers.arxiv_2401_06635.exists_boundedPalindromicLieTrotterOp_not_symmetric`: explicit
  two-dimensional counterexample showing `Y_PLT(A, B; 1) ∘ Y_PLT(A, B; -1) ≠ id`.
* `Papers.arxiv_2401_06635.boundedLieTrotterError_taylor_bound`,
  `Papers.arxiv_2401_06635.boundedLieTrotterError_isBigO`: `O(t^3)` remainder bound around
  `(t^2 / 2) [A, B]`.
* `Papers.arxiv_2401_06635.boundedPalindromicLieTrotterError_taylor_bound`,
  `Papers.arxiv_2401_06635.boundedPalindromicLieTrotterError_isBigO`: `O(t^4)` remainder bound
  around `(t^3 / 12) [A - B, [A, B]]`.
* `Papers.arxiv_2401_06635.boundedStrangError_taylor_bound`,
  `Papers.arxiv_2401_06635.boundedStrangError_isBigO`: `O(t^4)` remainder bound around
  `-(t^3 / 24) [A + 2B, [A, B]]`.

## Source correspondence

* `Paper1.tex` (`arXiv:2401.06635v1`, Section 1, line 106 and Eqs. `(1.6)`--`(1.8)`).
-/

public section

noncomputable section

open Asymptotics Filter Topology NormedSpace

namespace Papers.arxiv_2401_06635

/-! ### 1. Group Symmetry and Palindromy of Bounded Splittings -/

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Reversed-time adjoint identity for bounded Lie--Trotter splitting:
`Y_LT(A, B; t) ∘ Y_LT(B, A; -t) = id`. -/
theorem boundedLieTrotterOp_comp_neg (A B : E →L[ℝ] E) (t : ℝ) :
    (boundedLieTrotterOp A B t).comp (boundedLieTrotterOp B A (-t)) =
      ContinuousLinearMap.id ℝ E := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, boundedLieTrotterOp_apply,
    ContinuousLinearMap.id_apply]
  rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, exp_zero,
    one_apply_eq_self, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel,
    zero_smul, exp_zero, one_apply_eq_self]

/-- Reversed-time adjoint identity in opposite order:
`Y_LT(B, A; -t) ∘ Y_LT(A, B; t) = id`. -/
theorem boundedLieTrotterOp_neg_comp (A B : E →L[ℝ] E) (t : ℝ) :
    (boundedLieTrotterOp B A (-t)).comp (boundedLieTrotterOp A B t) =
      ContinuousLinearMap.id ℝ E := by
  simpa only [neg_neg] using boundedLieTrotterOp_comp_neg B A (-t)

omit [CompleteSpace E] in
/-- Palindromy of bounded palindromic Lie--Trotter splitting: swapping `A` and `B` leaves
`boundedPalindromicLieTrotterOp` unchanged. -/
theorem boundedPalindromicLieTrotterOp_comm (A B : E →L[ℝ] E) (t : ℝ) :
    boundedPalindromicLieTrotterOp A B t = boundedPalindromicLieTrotterOp B A t := by
  ext x
  simp only [boundedPalindromicLieTrotterOp_apply, add_comm]

/-- Decomposition of bounded Strang splitting as two half-step Lie--Trotter splittings for all
real step sizes `t : ℝ`. -/
theorem boundedStrangOp_eq_comp_boundedLieTrotterOp (A B : E →L[ℝ] E) (t : ℝ) :
    boundedStrangOp A B t =
      (boundedLieTrotterOp A B (t / 2)).comp (boundedLieTrotterOp B A (t / 2)) := by
  ext x
  simp only [boundedStrangOp_apply, ContinuousLinearMap.comp_apply, boundedLieTrotterOp_apply]
  rw [← ContinuousLinearMap.exp_add_smul_apply, add_halves]

/-- Time-reversal symmetry of bounded Strang splitting:
`Y_S(A, B; t) ∘ Y_S(A, B; -t) = id`. -/
theorem boundedStrangOp_comp_neg (A B : E →L[ℝ] E) (t : ℝ) :
    (boundedStrangOp A B t).comp (boundedStrangOp A B (-t)) = ContinuousLinearMap.id ℝ E := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, boundedStrangOp_apply,
    ContinuousLinearMap.id_apply]
  rw [← ContinuousLinearMap.exp_add_smul_apply]
  have h1 : t / 2 + -t / 2 = 0 := by ring
  rw [h1, zero_smul, exp_zero, one_apply_eq_self,
    ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, exp_zero,
    one_apply_eq_self, ← ContinuousLinearMap.exp_add_smul_apply, h1, zero_smul,
    exp_zero, one_apply_eq_self]

/-- Time-reversal symmetry of bounded Strang splitting in opposite order:
`Y_S(A, B; -t) ∘ Y_S(A, B; t) = id`. -/
theorem boundedStrangOp_neg_comp (A B : E →L[ℝ] E) (t : ℝ) :
    (boundedStrangOp A B (-t)).comp (boundedStrangOp A B t) = ContinuousLinearMap.id ℝ E := by
  simpa only [neg_neg] using boundedStrangOp_comp_neg A B (-t)

end Symmetry

/-! ### 2. Non-Symmetry of Palindromic Lie--Trotter Splitting -/

section Counterexample

private theorem exp_smul_of_mul_self_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hP : P * P = P) (s : ℝ) :
    exp (s • P) = 1 + (Real.exp s - 1) • P := by
  have hpow : ∀ k : ℕ, P ^ (k + 1) = P := by
    intro k
    induction k with
    | zero => exact pow_one P
    | succ k ih => rw [pow_succ, ih, hP]
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (s • P) ^ n) (exp (s • P)) :=
    exp_series_hasSum_exp' (𝕂 := ℝ) (s • P)
  have htail : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℝ)⁻¹) • (s • P) ^ (k + 1))
      (exp (s • P) - 1) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (s • P) ^ n) 1]
    simpa [Finset.sum_range_one] using hsum
  have hscalar : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) * s ^ n) (Real.exp s) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using exp_series_hasSum_exp' (𝕂 := ℝ) s
  have hscalar_tail : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℝ)⁻¹) * s ^ (k + 1))
      (Real.exp s - 1) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) * s ^ n) 1]
    simpa [Finset.sum_range_one] using hscalar
  have hsmul : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℝ)⁻¹) • (s • P) ^ (k + 1))
      ((Real.exp s - 1) • P) := by
    convert hscalar_tail.smul_const P using 1
    ext k
    rw [smul_pow, hpow k, smul_smul]
  exact sub_eq_iff_eq_add'.mp (htail.unique hsmul)

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private def planeE0 : Plane2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private def planeE1 : Plane2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private def proj0Op : Plane2 →L[ℝ] Plane2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight planeE0

private def swapOp : Plane2 →L[ℝ] Plane2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight planeE1 +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight planeE0

/-- The palindromic Lie--Trotter splitting is not time-symmetric in general: even though
`Y_PLT(A, B; t) = Y_PLT(B, A; t)`, there exist operators `A, B` on `ℝ^2` with
`Y_PLT(A, B; 1) ∘ Y_PLT(A, B; -1) ≠ id`. -/
theorem exists_boundedPalindromicLieTrotterOp_not_symmetric :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (boundedPalindromicLieTrotterOp A B 1).comp (boundedPalindromicLieTrotterOp A B (-1)) ≠
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨proj0Op, swapOp, fun h ↦ ?_⟩
  let +nondep : NormedAlgebra ℚ (Plane2 →L[ℝ] Plane2) := .restrictScalars ℚ ℝ _
  have he0_0 : planeE0 0 = 1 := by simp [planeE0]
  have he0_1 : planeE0 1 = 0 := by simp [planeE0]
  have he1_0 : planeE1 0 = 0 := by simp [planeE1]
  have he1_1 : planeE1 1 = 1 := by simp [planeE1]
  have hA_mul : proj0Op * proj0Op = proj0Op := by
    ext x
    simp [proj0Op, he0_0]
  have hB_e0 : swapOp planeE0 = planeE1 := by
    simp [swapOp, he0_0, he0_1]
  have hB_e1 : swapOp planeE1 = planeE0 := by
    simp [swapOp, he1_0, he1_1]
  have hB_sq : swapOp * swapOp = 1 := by
    ext x i
    fin_cases i <;> simp [swapOp, he0_0, he0_1, he1_0, he1_1]
  have hexpA (s : ℝ) : exp (s • proj0Op) = 1 + (Real.exp s - 1) • proj0Op :=
    exp_smul_of_mul_self_eq hA_mul s
  have hexpA_e0 (s : ℝ) : exp (s • proj0Op) planeE0 = Real.exp s • planeE0 := by
    rw [hexpA]
    simp only [add_apply, one_apply_eq_self, smul_apply, proj0Op,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, he0_0, one_smul]
    module
  have hexpA_e1 (s : ℝ) : exp (s • proj0Op) planeE1 = planeE1 := by
    rw [hexpA]
    simp [proj0Op, he1_0]
  let Pplus : Plane2 →L[ℝ] Plane2 := (1 / 2 : ℝ) • (1 + swapOp)
  let Pminus : Plane2 →L[ℝ] Plane2 := (1 / 2 : ℝ) • (1 - swapOp)
  have hPp_sq : Pplus * Pplus = Pplus := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hB2x : swapOp (swapOp x) = x := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : Plane2 →L[ℝ] Plane2 ↦ T x) hB_sq
    simp only [Pplus, mul_apply_eq_comp, smul_apply, add_apply, one_apply_eq_self, map_add,
      map_smul, hB2x]
    module
  have hPm_sq : Pminus * Pminus = Pminus := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hB2x : swapOp (swapOp x) = x := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : Plane2 →L[ℝ] Plane2 ↦ T x) hB_sq
    simp only [Pminus, mul_apply_eq_comp, smul_apply, sub_apply, one_apply_eq_self, map_sub,
      map_smul, hB2x]
    module
  have hcomm_Pm (s : ℝ) : Commute (s • Pplus) ((-s) • Pminus) := by
    rw [Commute, SemiconjBy]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [Pplus, Pminus, mul_apply_eq_comp, smul_apply, add_apply, sub_apply,
      one_apply_eq_self, map_add, map_sub, map_smul]
    module
  have hexpB (s : ℝ) :
      exp (s • swapOp) =
        ((Real.exp s + Real.exp (-s)) / 2) • (1 : Plane2 →L[ℝ] Plane2) +
          ((Real.exp s - Real.exp (-s)) / 2) • swapOp := by
    have hs : s • swapOp = s • Pplus + (-s) • Pminus := by
      dsimp [Pplus, Pminus]
      module
    rw [hs, exp_add_of_commute (hcomm_Pm s), exp_smul_of_mul_self_eq hPp_sq s,
      exp_smul_of_mul_self_eq hPm_sq (-s)]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hB2x : swapOp (swapOp x) = x := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : Plane2 →L[ℝ] Plane2 ↦ T x) hB_sq
    simp only [Pplus, Pminus, mul_apply_eq_comp, add_apply, smul_apply, sub_apply,
      one_apply_eq_self, map_add, map_sub, map_smul, hB2x]
    module
  have hexpB_e0 (s : ℝ) :
      exp (s • swapOp) planeE0 =
        ((Real.exp s + Real.exp (-s)) / 2) • planeE0 +
          ((Real.exp s - Real.exp (-s)) / 2) • planeE1 := by
    rw [hexpB]
    simp [hB_e0]
  have hexpB_e1 (s : ℝ) :
      exp (s • swapOp) planeE1 =
        ((Real.exp s - Real.exp (-s)) / 2) • planeE0 +
          ((Real.exp s + Real.exp (-s)) / 2) • planeE1 := by
    rw [hexpB]
    simp only [add_apply, smul_apply, one_apply_eq_self, hB_e1]
    module
  have hPLT_e0 (s : ℝ) :
      boundedPalindromicLieTrotterOp proj0Op swapOp s planeE0 =
        (Real.exp s * ((Real.exp s + Real.exp (-s)) / 2)) • planeE0 +
          (((Real.exp s + 1) / 2) * ((Real.exp s - Real.exp (-s)) / 2)) • planeE1 := by
    simp only [boundedPalindromicLieTrotterOp_apply, hexpB_e0, hexpA_e0, map_add, map_smul,
      hexpA_e1]
    module
  have hPLT_e1 (s : ℝ) :
      boundedPalindromicLieTrotterOp proj0Op swapOp s planeE1 =
        (((Real.exp s + 1) / 2) * ((Real.exp s - Real.exp (-s)) / 2)) • planeE0 +
          ((Real.exp s + Real.exp (-s)) / 2) • planeE1 := by
    simp only [boundedPalindromicLieTrotterOp_apply, hexpB_e1, hexpA_e1, map_add, map_smul,
      hexpA_e0]
    module
  have hcomp := congrArg (fun T : Plane2 →L[ℝ] Plane2 ↦ (T planeE0) 0) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hPLT_e0, hPLT_e1,
    map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, he1_0, mul_one,
    mul_zero, add_zero, neg_neg] at hcomp
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos_diff : 0 < Real.exp 1 - Real.exp (-1) := by
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hpos_quad : 0 < Real.exp 1 + Real.exp (-1) - 2 := by
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    nlinarith [sq_pos_of_pos (sub_pos.mpr h1)]
  nlinarith [sq_pos_of_pos hpos_diff]

end Counterexample

/-! ### 3. Cubic Taylor Truncation and Remainder Bounds -/

section TaylorHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def cubicTrunc (X : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  1 + t • X + (t ^ 2 / 2) • X ^ 2 + (t ^ 3 / 6) • X ^ 3

private theorem norm_exp_smul_sub_cubicTrunc_le (X : E →L[ℝ] E) {t : ℝ} (ht : |t| ≤ 1) :
    ‖exp (t • X) - cubicTrunc X t‖ ≤ (‖X‖ ^ 4 * Real.exp ‖X‖) * |t| ^ 4 := by
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • X) ^ n) (exp (t • X)) :=
    exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)
  have htail : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 4) : ℝ)⁻¹) • (t • X) ^ (k + 4))
      (exp (t • X) - cubicTrunc X t) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • X) ^ n) 4]
    convert hsum using 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, inv_one,
      pow_zero, pow_one, smul_pow, smul_smul, cubicTrunc]
    module
  have hdom : Summable fun k : ℕ ↦
      (|t| ^ 4 * ‖X‖ ^ 4) * (((Nat.factorial k : ℝ)⁻¹) * ‖X‖ ^ k) :=
    ((exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).summable.mul_left (|t| ^ 4 * ‖X‖ ^ 4)).congr
      fun k ↦ by simp [smul_eq_mul]
  have hterm : ∀ k : ℕ, ‖((Nat.factorial (k + 4) : ℝ)⁻¹) • (t • X) ^ (k + 4)‖ ≤
      (|t| ^ 4 * ‖X‖ ^ 4) * (((Nat.factorial k : ℝ)⁻¹) * ‖X‖ ^ k) := by
    intro k
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_pow, norm_smul, norm_pow,
      Real.norm_eq_abs]
    have ht_pow : |t| ^ (k + 4) ≤ |t| ^ 4 := by
      rw [pow_add, mul_comm]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht)
    have hX_pow : ‖X ^ (k + 4)‖ ≤ ‖X‖ ^ 4 * ‖X‖ ^ k := by
      rw [← pow_add, add_comm]
      exact norm_pow_le' X (by omega)
    have hfac : ((Nat.factorial (k + 4) : ℝ)⁻¹) ≤ ((Nat.factorial k : ℝ)⁻¹) :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    calc
      ((Nat.factorial (k + 4) : ℝ)⁻¹) * (|t| ^ (k + 4) * ‖X ^ (k + 4)‖)
        ≤ ((Nat.factorial k : ℝ)⁻¹) * (|t| ^ 4 * (‖X‖ ^ 4 * ‖X‖ ^ k)) := by gcongr
      _ = (|t| ^ 4 * ‖X‖ ^ 4) * (((Nat.factorial k : ℝ)⁻¹) * ‖X‖ ^ k) := by ring
  calc
    ‖exp (t • X) - cubicTrunc X t‖
      ≤ ∑' k : ℕ, ‖((Nat.factorial (k + 4) : ℝ)⁻¹) • (t • X) ^ (k + 4)‖ := by
        rw [← htail.tsum_eq]
        exact norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
    _ ≤ ∑' k : ℕ, (|t| ^ 4 * ‖X‖ ^ 4) * (((Nat.factorial k : ℝ)⁻¹) * ‖X‖ ^ k) :=
        (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hdom
    _ = (|t| ^ 4 * ‖X‖ ^ 4) * ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) * ‖X‖ ^ k) := tsum_mul_left
    _ = (‖X‖ ^ 4 * Real.exp ‖X‖) * |t| ^ 4 := by
        have hexp : (∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) * ‖X‖ ^ k)) = Real.exp ‖X‖ := by
          simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
            (exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).tsum_eq
        rw [hexp]
        ring

private def cubicTruncBound (X : E →L[ℝ] E) : ℝ :=
  ‖(1 : E →L[ℝ] E)‖ + ‖X‖ + ‖X ^ 2‖ / 2 + ‖X ^ 3‖ / 6

omit [CompleteSpace E] in
private theorem norm_cubicTrunc_le (X : E →L[ℝ] E) {t : ℝ} (ht : |t| ≤ 1) :
    ‖cubicTrunc X t‖ ≤ cubicTruncBound X := by
  have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  have ht3 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  calc
    ‖cubicTrunc X t‖
      ≤ ‖(1 : E →L[ℝ] E)‖ + ‖t • X‖ + ‖(t ^ 2 / 2) • X ^ 2‖ + ‖(t ^ 3 / 6) • X ^ 3‖ := by
        simpa only [cubicTrunc] using norm_add₄_le
    _ = ‖(1 : E →L[ℝ] E)‖ + |t| * ‖X‖ + (|t| ^ 2 / 2) * ‖X ^ 2‖ + (|t| ^ 3 / 6) * ‖X ^ 3‖ := by
        simp [norm_smul, norm_pow, Real.norm_eq_abs]
    _ ≤ cubicTruncBound X := by
        dsimp [cubicTruncBound]
        nlinarith [norm_nonneg X, norm_nonneg (X ^ 2), norm_nonneg (X ^ 3)]

omit [CompleteSpace E] in
private theorem norm_mul_sub_mul_le {U U₀ V V₀ : E →L[ℝ] E} {cU cV mU mV r : ℝ}
    (hcU : 0 ≤ cU) (hr : 0 ≤ r) (hU : ‖U - U₀‖ ≤ cU * r) (hV : ‖V - V₀‖ ≤ cV * r)
    (hmU : ‖U₀‖ ≤ mU) (hmV : ‖V‖ ≤ mV) (hmU0 : 0 ≤ mU) :
    ‖U * V - U₀ * V₀‖ ≤ (cU * mV + mU * cV) * r := by
  have hdecomp : U * V - U₀ * V₀ = (U - U₀) * V + U₀ * (V - V₀) := by
    rw [sub_mul, mul_sub]
    abel
  have h1 : ‖(U - U₀) * V‖ ≤ (cU * r) * mV :=
    (norm_mul_le _ _).trans (mul_le_mul hU hmV (norm_nonneg _) (mul_nonneg hcU hr))
  have h2 : ‖U₀ * (V - V₀)‖ ≤ mU * (cV * r) :=
    (norm_mul_le _ _).trans (mul_le_mul hmU hV (norm_nonneg _) hmU0)
  rw [hdecomp]
  linarith [norm_add_le ((U - U₀) * V) (U₀ * (V - V₀))]

omit [CompleteSpace E] in
private theorem norm_poly4_le (P₄ P₅ P₆ : E →L[ℝ] E) {t : ℝ} (ht : |t| ≤ 1) :
    ‖t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆‖ ≤ (‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 4 := by
  have ht5 : |t| ^ 5 ≤ |t| ^ 4 := by
    rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, pow_one]
    exact mul_le_of_le_one_right (by positivity) ht
  have ht6 : |t| ^ 6 ≤ |t| ^ 4 := by
    rw [show (6 : ℕ) = 4 + 2 by norm_num, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht)
  calc
    ‖t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆‖
      ≤ ‖t ^ 4 • P₄‖ + ‖t ^ 5 • P₅‖ + ‖t ^ 6 • P₆‖ := norm_add₃_le
    _ = |t| ^ 4 * ‖P₄‖ + |t| ^ 5 * ‖P₅‖ + |t| ^ 6 * ‖P₆‖ := by
        simp [norm_smul, norm_pow, Real.norm_eq_abs]
    _ ≤ |t| ^ 4 * ‖P₄‖ + |t| ^ 4 * ‖P₅‖ + |t| ^ 4 * ‖P₆‖ := by gcongr
    _ = (‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 4 := by ring

omit [CompleteSpace E] in
private theorem add_pow_two_noncomm (A B : E →L[ℝ] E) :
    (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by
  rw [pow_two, add_mul, mul_add, mul_add, ← pow_two, ← pow_two]
  abel

omit [CompleteSpace E] in
private theorem add_pow_three_noncomm (A B : E →L[ℝ] E) :
    (A + B) ^ 3 =
      A ^ 3 + A ^ 2 * B + A * B * A + B * A ^ 2 +
        A * B ^ 2 + B * A * B + B ^ 2 * A + B ^ 3 := by
  noncomm_ring

end TaylorHelpers

/-! ### 4. Asymptotic Error Expansions (Equations 1.6--1.8) -/

section AsymptoticExpansions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Equation (1.6) of `Paper1.tex`**: the bounded Lie--Trotter splitting error satisfies
`‖E_LT(A, B; t) - (t^2 / 2) [A, B]‖ ≤ C |t|^3` for `|t| ≤ 1`. -/
theorem boundedLieTrotterError_taylor_bound (A B : E →L[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖boundedLieTrotterError A B t - (t ^ 2 / 2) • commutatorOp A B‖ ≤ C * |t| ^ 3 := by
  let cA := ‖A‖ ^ 4 * Real.exp ‖A‖
  let cB := ‖B‖ ^ 4 * Real.exp ‖B‖
  let cAB := ‖A + B‖ ^ 4 * Real.exp ‖A + B‖
  let mA := cubicTruncBound A
  let mB := cubicTruncBound B + cB
  let P₃ := (1 / 6 : ℝ) • A ^ 3 + (1 / 2 : ℝ) • (A ^ 2 * B) + (1 / 2 : ℝ) • (A * B ^ 2) +
    (1 / 6 : ℝ) • B ^ 3 - (1 / 6 : ℝ) • (A + B) ^ 3
  let P₄ := (1 / 4 : ℝ) • (A ^ 2 * B ^ 2) + (1 / 6 : ℝ) • (A ^ 3 * B) +
    (1 / 6 : ℝ) • (A * B ^ 3)
  let P₅ := (1 / 12 : ℝ) • (A ^ 3 * B ^ 2) + (1 / 12 : ℝ) • (A ^ 2 * B ^ 3)
  let P₆ := (1 / 36 : ℝ) • (A ^ 3 * B ^ 3)
  let C := (cA * mB + mA * cB) + cAB + (‖P₃‖ + ‖P₄‖ + ‖P₅‖ + ‖P₆‖)
  refine ⟨C, by dsimp [C, cA, cB, cAB, mA, mB, cubicTruncBound]; positivity, fun t ht ↦ ?_⟩
  have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, pow_one]
    exact mul_le_of_le_one_right (by positivity) ht
  have hexpA := norm_exp_smul_sub_cubicTrunc_le A ht
  have hexpB := norm_exp_smul_sub_cubicTrunc_le B ht
  have hexpAB := norm_exp_smul_sub_cubicTrunc_le (A + B) ht
  have hmA : 0 ≤ mA := by dsimp [mA, cubicTruncBound]; positivity
  have hmB : 0 ≤ mB := by dsimp [mB, cB, cubicTruncBound]; positivity
  have hB_norm : ‖exp (t • B)‖ ≤ mB := by
    have h1 := norm_sub_norm_le (exp (t • B)) (cubicTrunc B t)
    have h2 := norm_cubicTrunc_le B ht
    have h4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    dsimp [mB]
    nlinarith [show 0 ≤ cB by dsimp [cB]; positivity]
  have hprod : ‖exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t‖ ≤
      (cA * mB + mA * cB) * |t| ^ 3 :=
    (norm_mul_sub_mul_le (by positivity) (by positivity) hexpA hexpB
      (norm_cubicTrunc_le A ht) hB_norm hmA).trans (by gcongr)
  have halg :
      cubicTrunc A t * cubicTrunc B t - cubicTrunc (A + B) t -
          (t ^ 2 / 2) • commutatorOp A B =
        t ^ 3 • P₃ + (t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆) := by
    rw [cubicTrunc, cubicTrunc, cubicTrunc, add_pow_two_noncomm, add_pow_three_noncomm]
    ext x
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two, pow_three',
      P₃, P₄, P₅, P₆, sub_apply, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      commutatorOp_apply]
    module
  have hrem : ‖t ^ 3 • P₃ + (t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆)‖ ≤
      (‖P₃‖ + ‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 3 := by
    calc
      ‖t ^ 3 • P₃ + (t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆)‖
        ≤ ‖t ^ 3 • P₃‖ + ‖t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆‖ := norm_add_le _ _
      _ ≤ |t| ^ 3 * ‖P₃‖ + (‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 4 := by
          rw [norm_smul, norm_pow, Real.norm_eq_abs]
          gcongr
          exact norm_poly4_le P₄ P₅ P₆ ht
      _ ≤ |t| ^ 3 * ‖P₃‖ + (‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 3 := by gcongr
      _ = (‖P₃‖ + ‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 3 := by ring
  have hsplit :
      boundedLieTrotterError A B t - (t ^ 2 / 2) • commutatorOp A B =
        (exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t) -
          (exp (t • (A + B)) - cubicTrunc (A + B) t) +
          (cubicTrunc A t * cubicTrunc B t - cubicTrunc (A + B) t -
            (t ^ 2 / 2) • commutatorOp A B) := by
    ext x
    simp only [sub_apply, add_apply, smul_apply, boundedLieTrotterError_apply, mul_apply_eq_comp]
    abel
  rw [hsplit, halg]
  calc
    ‖(exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t) -
        (exp (t • (A + B)) - cubicTrunc (A + B) t) +
        (t ^ 3 • P₃ + (t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆))‖
      ≤ ‖exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t‖ +
          ‖exp (t • (A + B)) - cubicTrunc (A + B) t‖ +
          ‖t ^ 3 • P₃ + (t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆)‖ := by
        exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (cA * mB + mA * cB) * |t| ^ 3 + cAB * |t| ^ 3 +
          (‖P₃‖ + ‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 3 := by
        gcongr
        exact hexpAB.trans (by gcongr)
    _ = C * |t| ^ 3 := by dsimp [C]; ring

/-- Asymptotic `O(t^3)` form of Equation (1.6) for `boundedLieTrotterError`. -/
theorem boundedLieTrotterError_isBigO (A B : E →L[ℝ] E) :
    (fun t ↦ boundedLieTrotterError A B t - (t ^ 2 / 2) • commutatorOp A B) =O[nhds 0]
      fun t ↦ t ^ 3 := by
  obtain ⟨C, _, hC⟩ := boundedLieTrotterError_taylor_bound A B
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simpa [Real.norm_eq_abs] using hC t ht.le

/-- **Equation (1.7) of `Paper1.tex`**: the bounded palindromic Lie--Trotter splitting error
satisfies `‖E_PLT(A, B; t) - (t^3 / 12) [A - B, [A, B]]‖ ≤ C |t|^4` for `|t| ≤ 1`. -/
theorem boundedPalindromicLieTrotterError_taylor_bound (A B : E →L[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖boundedPalindromicLieTrotterError A B t -
        (t ^ 3 / 12) • commutatorOp (A - B) (commutatorOp A B)‖ ≤ C * |t| ^ 4 := by
  let cA := ‖A‖ ^ 4 * Real.exp ‖A‖
  let cB := ‖B‖ ^ 4 * Real.exp ‖B‖
  let cAB := ‖A + B‖ ^ 4 * Real.exp ‖A + B‖
  let mA := cubicTruncBound A
  let mB := cubicTruncBound B
  let mA' := mA + cA
  let mB' := mB + cB
  let P₄ := (1 / 8 : ℝ) • (A ^ 2 * B ^ 2 + B ^ 2 * A ^ 2) +
    (1 / 12 : ℝ) • (A ^ 3 * B + A * B ^ 3 + B ^ 3 * A + B * A ^ 3)
  let P₅ := (1 / 24 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3 + B ^ 3 * A ^ 2 + B ^ 2 * A ^ 3)
  let P₆ := (1 / 72 : ℝ) • (A ^ 3 * B ^ 3 + B ^ 3 * A ^ 3)
  let C := (1 / 2 : ℝ) * ((cA * mB' + mA * cB) + (cB * mA' + mB * cA)) +
    cAB + (‖P₄‖ + ‖P₅‖ + ‖P₆‖)
  refine ⟨C, by
    dsimp [C, cA, cB, cAB, mA, mB, mA', mB', cubicTruncBound]; positivity, fun t ht ↦ ?_⟩
  have hexpA := norm_exp_smul_sub_cubicTrunc_le A ht
  have hexpB := norm_exp_smul_sub_cubicTrunc_le B ht
  have hexpAB := norm_exp_smul_sub_cubicTrunc_le (A + B) ht
  have hmA : 0 ≤ mA := by dsimp [mA, cubicTruncBound]; positivity
  have hmB : 0 ≤ mB := by dsimp [mB, cubicTruncBound]; positivity
  have hmA' : 0 ≤ mA' := by dsimp [mA', cA]; positivity
  have hmB' : 0 ≤ mB' := by dsimp [mB', cB]; positivity
  have hA_norm : ‖exp (t • A)‖ ≤ mA' := by
    have h1 := norm_sub_norm_le (exp (t • A)) (cubicTrunc A t)
    have h2 := norm_cubicTrunc_le A ht
    have h4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    dsimp [mA']
    nlinarith [show 0 ≤ cA by dsimp [cA]; positivity]
  have hB_norm : ‖exp (t • B)‖ ≤ mB' := by
    have h1 := norm_sub_norm_le (exp (t • B)) (cubicTrunc B t)
    have h2 := norm_cubicTrunc_le B ht
    have h4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    dsimp [mB']
    nlinarith [show 0 ≤ cB by dsimp [cB]; positivity]
  have hprodAB := norm_mul_sub_mul_le (by positivity) (by positivity) hexpA hexpB
    (norm_cubicTrunc_le A ht) hB_norm hmA
  have hprodBA := norm_mul_sub_mul_le (by positivity) (by positivity) hexpB hexpA
    (norm_cubicTrunc_le B ht) hA_norm hmB
  have halg :
      (1 / 2 : ℝ) • (cubicTrunc A t * cubicTrunc B t + cubicTrunc B t * cubicTrunc A t) -
          cubicTrunc (A + B) t -
          (t ^ 3 / 12) • commutatorOp (A - B) (commutatorOp A B) =
        t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆ := by
    rw [cubicTrunc, cubicTrunc, cubicTrunc, add_pow_two_noncomm, add_pow_three_noncomm]
    ext x
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two, pow_three',
      P₄, P₅, P₆, sub_apply, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      commutatorOp_apply, map_sub]
    module
  have hsplit :
      boundedPalindromicLieTrotterError A B t -
          (t ^ 3 / 12) • commutatorOp (A - B) (commutatorOp A B) =
        (1 / 2 : ℝ) • ((exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t) +
            (exp (t • B) * exp (t • A) - cubicTrunc B t * cubicTrunc A t)) -
          (exp (t • (A + B)) - cubicTrunc (A + B) t) +
          ((1 / 2 : ℝ) • (cubicTrunc A t * cubicTrunc B t + cubicTrunc B t * cubicTrunc A t) -
            cubicTrunc (A + B) t -
            (t ^ 3 / 12) • commutatorOp (A - B) (commutatorOp A B)) := by
    ext x
    simp only [sub_apply, add_apply, smul_apply, boundedPalindromicLieTrotterError_apply,
      mul_apply_eq_comp]
    module
  rw [hsplit, halg]
  have hmid :
      ‖(1 / 2 : ℝ) • ((exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t) +
          (exp (t • B) * exp (t • A) - cubicTrunc B t * cubicTrunc A t))‖ ≤
        ((1 / 2 : ℝ) * ((cA * mB' + mA * cB) + (cB * mA' + mB * cA))) * |t| ^ 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (1 / 2 : ℝ) * ‖(exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t) +
          (exp (t • B) * exp (t • A) - cubicTrunc B t * cubicTrunc A t)‖
        ≤ (1 / 2 : ℝ) * (‖exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t‖ +
            ‖exp (t • B) * exp (t • A) - cubicTrunc B t * cubicTrunc A t‖) := by
          gcongr
          exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ((cA * mB' + mA * cB) * |t| ^ 4 + (cB * mA' + mB * cA) * |t| ^ 4) := by
          gcongr
      _ = ((1 / 2 : ℝ) * ((cA * mB' + mA * cB) + (cB * mA' + mB * cA))) * |t| ^ 4 := by ring
  calc
    ‖(1 / 2 : ℝ) • ((exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t) +
        (exp (t • B) * exp (t • A) - cubicTrunc B t * cubicTrunc A t)) -
        (exp (t • (A + B)) - cubicTrunc (A + B) t) +
        (t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆)‖
      ≤ ‖(1 / 2 : ℝ) • ((exp (t • A) * exp (t • B) - cubicTrunc A t * cubicTrunc B t) +
          (exp (t • B) * exp (t • A) - cubicTrunc B t * cubicTrunc A t))‖ +
          ‖exp (t • (A + B)) - cubicTrunc (A + B) t‖ +
          ‖t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆‖ := by
        exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ ((1 / 2 : ℝ) * ((cA * mB' + mA * cB) + (cB * mA' + mB * cA))) * |t| ^ 4 +
          cAB * |t| ^ 4 + (‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 4 := by
        gcongr
        exact norm_poly4_le P₄ P₅ P₆ ht
    _ = C * |t| ^ 4 := by dsimp [C]; ring

/-- Asymptotic `O(t^4)` form of Equation (1.7) for `boundedPalindromicLieTrotterError`. -/
theorem boundedPalindromicLieTrotterError_isBigO (A B : E →L[ℝ] E) :
    (fun t ↦ boundedPalindromicLieTrotterError A B t -
      (t ^ 3 / 12) • commutatorOp (A - B) (commutatorOp A B)) =O[nhds 0] fun t ↦ t ^ 4 := by
  obtain ⟨C, _, hC⟩ := boundedPalindromicLieTrotterError_taylor_bound A B
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simpa [Real.norm_eq_abs] using hC t ht.le

/-- **Equation (1.8) of `Paper1.tex`**: the bounded Strang splitting error satisfies
`‖E_S(A, B; t) - (-(t^3 / 24)) [A + 2B, [A, B]]‖ ≤ C |t|^4` for `|t| ≤ 1`. -/
theorem boundedStrangError_taylor_bound (A B : E →L[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖boundedStrangError A B t -
        (-(t ^ 3 / 24)) • commutatorOp (A + (2 : ℝ) • B) (commutatorOp A B)‖ ≤ C * |t| ^ 4 := by
  let cA2 := (‖A‖ ^ 4 * Real.exp ‖A‖) / 16
  let cB := ‖B‖ ^ 4 * Real.exp ‖B‖
  let cAB := ‖A + B‖ ^ 4 * Real.exp ‖A + B‖
  let mA := cubicTruncBound A
  let mB := cubicTruncBound B
  let mA' := mA + cA2
  let mB' := mB + cB
  let cBA := cB * mA' + mB * cA2
  let mBA := mB' * mA'
  let P₄ := (7 / 192 : ℝ) • (A ^ 3 * A) +
    (1 / 16 : ℝ) • (A ^ 2 * B ^ 2 + B ^ 2 * A ^ 2) +
    (1 / 8 : ℝ) • (A * B ^ 2 * A) +
    (1 / 12 : ℝ) • (A * B ^ 3 + B ^ 3 * A) +
    (1 / 48 : ℝ) • (A ^ 3 * B + B * A ^ 3) +
    (1 / 16 : ℝ) • (A ^ 2 * B * A + A * B * A ^ 2)
  let P₅ := (1 / 48 : ℝ) • (A ^ 2 * B ^ 3 + B ^ 3 * A ^ 2) +
    (1 / 24 : ℝ) • (A * B ^ 3 * A) +
    (1 / 96 : ℝ) • (A ^ 3 * B ^ 2 + B ^ 2 * A ^ 3) +
    (1 / 32 : ℝ) • (A ^ 2 * B ^ 2 * A + A * B ^ 2 * A ^ 2) +
    (1 / 96 : ℝ) • (A ^ 3 * B * A + A * B * A ^ 3) +
    (1 / 64 : ℝ) • (A ^ 2 * B * A ^ 2) +
    (1 / 192 : ℝ) • (A ^ 3 * A ^ 2)
  let P₆ := (1 / 288 : ℝ) • (A ^ 3 * B ^ 3 + B ^ 3 * A ^ 3) +
    (1 / 96 : ℝ) • (A ^ 2 * B ^ 3 * A + A * B ^ 3 * A ^ 2) +
    (1 / 192 : ℝ) • (A ^ 3 * B ^ 2 * A + A * B ^ 2 * A ^ 3) +
    (1 / 128 : ℝ) • (A ^ 2 * B ^ 2 * A ^ 2) +
    (1 / 384 : ℝ) • (A ^ 3 * B * A ^ 2 + A ^ 2 * B * A ^ 3) +
    (1 / 2304 : ℝ) • (A ^ 3 * A ^ 3)
  let P₇ := (1 / 576 : ℝ) • (A ^ 3 * B ^ 3 * A + A * B ^ 3 * A ^ 3) +
    (1 / 384 : ℝ) • (A ^ 2 * B ^ 3 * A ^ 2) +
    (1 / 768 : ℝ) • (A ^ 3 * B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2 * A ^ 3) +
    (1 / 2304 : ℝ) • (A ^ 3 * B * A ^ 3)
  let P₈ := (1 / 2304 : ℝ) • (A ^ 3 * B ^ 3 * A ^ 2 + A ^ 2 * B ^ 3 * A ^ 3) +
    (1 / 4608 : ℝ) • (A ^ 3 * B ^ 2 * A ^ 3)
  let P₉ := (1 / 13824 : ℝ) • (A ^ 3 * B ^ 3 * A ^ 3)
  let C := (cA2 * mBA + mA * cBA) + cAB +
    (‖P₄‖ + ‖P₅‖ + ‖P₆‖ + ‖P₇‖ + ‖P₈‖ + ‖P₉‖)
  refine ⟨C, by
    dsimp [C, cA2, cB, cAB, mA, mB, mA', mB', cBA, mBA, cubicTruncBound]; positivity, fun t ht ↦ ?_⟩
  have ht2 : |t / 2| ≤ 1 := by
    rw [abs_div, abs_two]
    linarith
  have hexpA2 : ‖exp ((t / 2) • A) - cubicTrunc A (t / 2)‖ ≤ cA2 * |t| ^ 4 := by
    have h := norm_exp_smul_sub_cubicTrunc_le A ht2
    rw [abs_div, abs_two, div_pow] at h
    convert h using 1
    dsimp [cA2]
    ring
  have hexpB := norm_exp_smul_sub_cubicTrunc_le B ht
  have hexpAB := norm_exp_smul_sub_cubicTrunc_le (A + B) ht
  have hmA : 0 ≤ mA := by dsimp [mA, cubicTruncBound]; positivity
  have hmB : 0 ≤ mB := by dsimp [mB, cubicTruncBound]; positivity
  have hmA' : 0 ≤ mA' := by dsimp [mA', cA2]; positivity
  have hmB' : 0 ≤ mB' := by dsimp [mB', cB]; positivity
  have hA2_norm : ‖exp ((t / 2) • A)‖ ≤ mA' := by
    have h1 := norm_sub_norm_le (exp ((t / 2) • A)) (cubicTrunc A (t / 2))
    have h2 := norm_cubicTrunc_le A ht2
    have h4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    dsimp [mA']
    nlinarith [show 0 ≤ cA2 by dsimp [cA2]; positivity]
  have hB_norm : ‖exp (t • B)‖ ≤ mB' := by
    have h1 := norm_sub_norm_le (exp (t • B)) (cubicTrunc B t)
    have h2 := norm_cubicTrunc_le B ht
    have h4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    dsimp [mB']
    nlinarith [show 0 ≤ cB by dsimp [cB]; positivity]
  have hBA_norm : ‖exp (t • B) * exp ((t / 2) • A)‖ ≤ mBA :=
    (norm_mul_le _ _).trans (mul_le_mul hB_norm hA2_norm (norm_nonneg _) hmB')
  have hprodBA : ‖exp (t • B) * exp ((t / 2) • A) - cubicTrunc B t * cubicTrunc A (t / 2)‖ ≤
      cBA * |t| ^ 4 :=
    norm_mul_sub_mul_le (by positivity) (by positivity) hexpB hexpA2
      (norm_cubicTrunc_le B ht) hA2_norm hmB
  have hprodABA :
      ‖exp ((t / 2) • A) * (exp (t • B) * exp ((t / 2) • A)) -
          cubicTrunc A (t / 2) * (cubicTrunc B t * cubicTrunc A (t / 2))‖ ≤
        (cA2 * mBA + mA * cBA) * |t| ^ 4 :=
    norm_mul_sub_mul_le (by positivity) (by positivity) hexpA2 hprodBA
      (norm_cubicTrunc_le A ht2) hBA_norm hmA
  have halg :
      cubicTrunc A (t / 2) * (cubicTrunc B t * cubicTrunc A (t / 2)) - cubicTrunc (A + B) t -
          (-(t ^ 3 / 24)) • commutatorOp (A + (2 : ℝ) • B) (commutatorOp A B) =
        (t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆) +
          (t ^ 7 • P₇ + t ^ 8 • P₈ + t ^ 9 • P₉) := by
    rw [cubicTrunc, cubicTrunc, cubicTrunc, add_pow_two_noncomm, add_pow_three_noncomm]
    ext x
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two, pow_three',
      P₄, P₅, P₆, P₇, P₈, P₉, sub_apply, add_apply, smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, commutatorOp_apply, map_add, map_sub, map_smul]
    module
  have hhi : ‖t ^ 7 • P₇ + t ^ 8 • P₈ + t ^ 9 • P₉‖ ≤ (‖P₇‖ + ‖P₈‖ + ‖P₉‖) * |t| ^ 4 := by
    have h1 := norm_poly4_le P₇ P₈ P₉ ht
    have ht7 : |t| ^ 7 ≤ |t| ^ 4 := by
      rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht)
    calc
      ‖t ^ 7 • P₇ + t ^ 8 • P₈ + t ^ 9 • P₉‖
        = ‖t ^ 3 • (t ^ 4 • P₇ + t ^ 5 • P₈ + t ^ 6 • P₉)‖ := by
          congr 1
          simp only [smul_add, smul_smul]
          ring_nf
      _ = |t| ^ 3 * ‖t ^ 4 • P₇ + t ^ 5 • P₈ + t ^ 6 • P₉‖ := by
          rw [norm_smul, norm_pow, Real.norm_eq_abs]
      _ ≤ |t| ^ 3 * ((‖P₇‖ + ‖P₈‖ + ‖P₉‖) * |t| ^ 4) := by gcongr
      _ = (‖P₇‖ + ‖P₈‖ + ‖P₉‖) * |t| ^ 7 := by ring
      _ ≤ (‖P₇‖ + ‖P₈‖ + ‖P₉‖) * |t| ^ 4 := by gcongr
  have hsplit :
      boundedStrangError A B t -
          (-(t ^ 3 / 24)) • commutatorOp (A + (2 : ℝ) • B) (commutatorOp A B) =
        (exp ((t / 2) • A) * (exp (t • B) * exp ((t / 2) • A)) -
            cubicTrunc A (t / 2) * (cubicTrunc B t * cubicTrunc A (t / 2))) -
          (exp (t • (A + B)) - cubicTrunc (A + B) t) +
          (cubicTrunc A (t / 2) * (cubicTrunc B t * cubicTrunc A (t / 2)) - cubicTrunc (A + B) t -
            (-(t ^ 3 / 24)) • commutatorOp (A + (2 : ℝ) • B) (commutatorOp A B)) := by
    ext x
    simp only [sub_apply, add_apply, smul_apply, boundedStrangError_apply, mul_apply_eq_comp]
    abel
  rw [hsplit, halg]
  calc
    ‖(exp ((t / 2) • A) * (exp (t • B) * exp ((t / 2) • A)) -
        cubicTrunc A (t / 2) * (cubicTrunc B t * cubicTrunc A (t / 2))) -
        (exp (t • (A + B)) - cubicTrunc (A + B) t) +
        ((t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆) +
          (t ^ 7 • P₇ + t ^ 8 • P₈ + t ^ 9 • P₉))‖
      ≤ ‖exp ((t / 2) • A) * (exp (t • B) * exp ((t / 2) • A)) -
          cubicTrunc A (t / 2) * (cubicTrunc B t * cubicTrunc A (t / 2))‖ +
          ‖exp (t • (A + B)) - cubicTrunc (A + B) t‖ +
          (‖t ^ 4 • P₄ + t ^ 5 • P₅ + t ^ 6 • P₆‖ +
            ‖t ^ 7 • P₇ + t ^ 8 • P₈ + t ^ 9 • P₉‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · exact norm_sub_le _ _
        · exact norm_add_le _ _
    _ ≤ (cA2 * mBA + mA * cBA) * |t| ^ 4 + cAB * |t| ^ 4 +
          ((‖P₄‖ + ‖P₅‖ + ‖P₆‖) * |t| ^ 4 + (‖P₇‖ + ‖P₈‖ + ‖P₉‖) * |t| ^ 4) := by
        gcongr
        exact norm_poly4_le P₄ P₅ P₆ ht
    _ = C * |t| ^ 4 := by dsimp [C]; ring

/-- Asymptotic `O(t^4)` form of Equation (1.8) for `boundedStrangError`. -/
theorem boundedStrangError_isBigO (A B : E →L[ℝ] E) :
    (fun t ↦ boundedStrangError A B t -
      (-(t ^ 3 / 24)) • commutatorOp (A + (2 : ℝ) • B) (commutatorOp A B)) =O[nhds 0]
      fun t ↦ t ^ 4 := by
  obtain ⟨C, _, hC⟩ := boundedStrangError_taylor_bound A B
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simpa [Real.norm_eq_abs] using hC t ht.le

end AsymptoticExpansions

end Papers.arxiv_2401_06635

end
