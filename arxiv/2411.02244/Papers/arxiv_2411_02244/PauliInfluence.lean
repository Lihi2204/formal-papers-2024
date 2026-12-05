module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Lvzhou Li, Jingquan Luo,
   "Tolerant Quantum Junta Testing", arXiv:2411.02244, https://arxiv.org/abs/2411.02244.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02244.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Spectrum, Operator Distance, and Qubit Influence (`arXiv:2411.02244`, Sections 2.3–2.4)

This module develops the Hilbert-Schmidt / Pauli-basis analysis of `n`-qubit operators and
proves the core distance–influence relations of `arXiv:2411.02244`:

## Main results

* `pauli_expansion`, `hsInner_eq_sum_pauliCoeff`, `frobeniusNorm_sq_div_eq_sum_pauliCoeff`,
  `sum_norm_sq_pauliCoeff_eq_one_of_unitary`: orthonormality, completeness, and Parseval's
  identity for the `n`-qubit Pauli basis (`main.tex` Section 2.4).
* `operatorDist_eq_sqrt_one_sub_norm_hsInner`, `operatorDist_nonneg`, `operatorDist_le_one`,
  `operatorDist_eq_zero_iff`: properties of the normalized phase-invariant Frobenius metric
  (`main.tex` Section 2.3).
* `isQuantumKJunta_iff_exists_card_eq`: equivalence between `|T| ≤ k` and `|T| = k` in
  `Definition definition:quantum k-junta` whenever `k ≤ n`.
* `lemma_properties_of_influence` (`main.tex` Lemma `lemma:properties of influence`):
  monotonicity and subadditivity of qubit influence.
* `lemma_close_to_k_juntas` (`main.tex` Lemma `lemma:close to k-juntas`):
  `ε`-closeness to a junta on `T` implies `Inf_U[Tᶜ] ≤ 2 ε²`.
* `lemma_far_from_k_juntas` (`main.tex` Lemma `lemma:far from k-juntas`, Wang 2011):
  `ε`-farness from every quantum `k`-junta implies `Inf_U[Tᶜ] > ε² / 2` for every `|T| ≤ k`,
  proved unconditionally via partial trace and polar decomposition.
-/

public section

namespace Papers.arxiv_2411_02244

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### 1. Hilbert-Schmidt Inner Product and Frobenius Norm -/

/-- Conjugate symmetry of `hsInner`: `star ⟨A, B⟩ = ⟨B, A⟩`. -/
theorem hsInner_conj_symm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    star (hsInner A B) = hsInner B A := by
  rw [hsInner_eq_trace, hsInner_eq_trace, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Explicit entry sum formula for `hsInner A B`. -/
theorem hsInner_eq_sum {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner A B = ∑ i : ι, ∑ j : ι, star (A j i) * B j i := by
  rw [hsInner_eq_trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Self-inner product `⟨A, A⟩` has real part `∑ i j, ‖A i j‖²`. -/
theorem hsInner_self_re {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (hsInner A A).re = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  rw [hsInner_eq_sum, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Nonnegativity of `(hsInner A A).re`. -/
theorem hsInner_self_re_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ (hsInner A A).re := by
  rw [hsInner_self_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Square of `frobeniusNorm A` equals `(hsInner A A).re`. -/
theorem frobeniusNorm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A ^ 2 = (hsInner A A).re := by
  rw [frobeniusNorm_eq_sqrt, Real.sq_sqrt (hsInner_self_re_nonneg A)]

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ frobeniusNorm A := by
  rw [frobeniusNorm_eq_sqrt]
  exact Real.sqrt_nonneg _

/-- `frobeniusNorm A = 0` iff `A = 0`. -/
theorem frobeniusNorm_eq_zero_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 = 0 := by
      rw [← hsInner_self_re, ← frobeniusNorm_sq, h, zero_pow two_ne_zero]
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg ‖A a b‖)).mp hsq i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖A i b‖)).mp h1 j
      (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl
    rw [frobeniusNorm_eq_sqrt, hsInner_self_re]
    simp

/-- For a unitary matrix `U`, `⟨U, U⟩ = |ι|`. -/
theorem hsInner_self_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    hsInner U U = (Fintype.card ι : ℂ) := by
  rw [hsInner_eq_trace, ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp hU,
    Matrix.trace_one]

/-- Squared Frobenius norm of `e^{iθ} A - B`. -/
theorem frobeniusNorm_phase_sub_sq {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (θ : ℝ) :
    frobeniusNorm (Complex.exp (Complex.I * θ) • A - B) ^ 2 =
      frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 -
        2 * (Complex.exp (Complex.I * θ) * hsInner B A).re := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq]
  rw [hsInner_eq_trace, hsInner_eq_trace, hsInner_eq_trace, hsInner_eq_trace]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  have hunit : star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have hzero : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  rw [hunit, one_smul]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re]
  have hconj : (star (Complex.exp (Complex.I * θ)) * (Aᴴ * B).trace).re =
      (Complex.exp (Complex.I * θ) * (Bᴴ * A).trace).re := by
    have hst : star (Complex.exp (Complex.I * θ) * (Bᴴ * A).trace) =
        star (Complex.exp (Complex.I * θ)) * (Aᴴ * B).trace := by
      rw [star_mul, ← hsInner_eq_trace, hsInner_conj_symm, hsInner_eq_trace, mul_comm]
    rw [← hst, Complex.star_def, Complex.conj_re]
  rw [hconj]
  ring

/-- Existence of a phase `θ ∈ [0, 2π)` aligning a complex number `z` to `‖z‖`. -/
private lemma exists_phase_mul_eq_norm (z : ℂ) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), Complex.exp (Complex.I * θ) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    refine ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
  · have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
    by_cases hnonpos : z.arg ≤ 0
    · refine ⟨-z.arg, ⟨by linarith, by linarith⟩, ?_⟩
      calc Complex.exp (Complex.I * ↑(-z.arg)) * z
          = Complex.exp (Complex.I * ↑(-z.arg)) *
              ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z‖ : ℂ) * (Complex.exp (Complex.I * ↑(-z.arg)) *
              Complex.exp (z.arg * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) * Complex.exp (Complex.I * ↑(-z.arg) + z.arg * Complex.I) := by
              rw [← Complex.exp_add]
        _ = (‖z‖ : ℂ) := by
              have h0 : Complex.I * (↑(-z.arg) : ℂ) + (z.arg : ℂ) * Complex.I = 0 := by
                push_cast; ring
              rw [h0, Complex.exp_zero, mul_one]
    · push Not at hnonpos
      refine ⟨2 * Real.pi - z.arg, ⟨by linarith, by linarith⟩, ?_⟩
      calc Complex.exp (Complex.I * ↑(2 * Real.pi - z.arg)) * z
          = Complex.exp (Complex.I * ↑(2 * Real.pi - z.arg)) *
              ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z‖ : ℂ) * (Complex.exp (Complex.I * ↑(2 * Real.pi - z.arg)) *
              Complex.exp (z.arg * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) *
              Complex.exp (Complex.I * ↑(2 * Real.pi - z.arg) + z.arg * Complex.I) := by
              rw [← Complex.exp_add]
        _ = (‖z‖ : ℂ) := by
              have h0 : Complex.I * (↑(2 * Real.pi - z.arg) : ℂ) + (z.arg : ℂ) * Complex.I =
                  2 * Real.pi * Complex.I := by
                push_cast; ring
              rw [h0, Complex.exp_two_pi_mul_I, mul_one]

/-- Exact closed form for `operatorDist A B` on any nonempty finite Hilbert space. -/
theorem operatorDist_eq_sqrt {ι : Type*} [Fintype ι] [Nonempty ι] (A B : Matrix ι ι ℂ) :
    operatorDist A B =
      Real.sqrt ((frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * ‖hsInner A B‖) /
        (2 * (Fintype.card ι : ℝ))) := by
  have hN : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hnorm_symm : ‖hsInner B A‖ = ‖hsInner A B‖ := by
    rw [← hsInner_conj_symm, Complex.star_def, Complex.norm_conj]
  have hge : ∀ θ : ℝ,
      Real.sqrt ((frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * ‖hsInner A B‖) /
        (2 * (Fintype.card ι : ℝ))) ≤
      (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ *
        frobeniusNorm (Complex.exp (Complex.I * θ) • A - B) := by
    intro θ
    have hre : (Complex.exp (Complex.I * θ) * hsInner B A).re ≤ ‖hsInner A B‖ := by
      calc (Complex.exp (Complex.I * θ) * hsInner B A).re
          ≤ ‖Complex.exp (Complex.I * θ) * hsInner B A‖ := Complex.re_le_norm _
        _ = ‖Complex.exp (Complex.I * θ)‖ * ‖hsInner B A‖ := norm_mul _ _
        _ = 1 * ‖hsInner A B‖ := by
              rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, hnorm_symm]
        _ = ‖hsInner A B‖ := one_mul _
    have hsq_le : frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * ‖hsInner A B‖ ≤
        frobeniusNorm (Complex.exp (Complex.I * θ) • A - B) ^ 2 := by
      rw [frobeniusNorm_phase_sub_sq]; linarith
    have hrhs_eq : (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ *
        frobeniusNorm (Complex.exp (Complex.I * θ) • A - B) =
        Real.sqrt (frobeniusNorm (Complex.exp (Complex.I * θ) • A - B) ^ 2 /
          (2 * (Fintype.card ι : ℝ))) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (frobeniusNorm_nonneg _), div_eq_inv_mul]
    rw [hrhs_eq]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsq_le hN.le)
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_phase_mul_eq_norm (hsInner B A)
  have hatt : (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ *
      frobeniusNorm (Complex.exp (Complex.I * θ₀) • A - B) =
      Real.sqrt ((frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * ‖hsInner A B‖) /
        (2 * (Fintype.card ι : ℝ))) := by
    have hsq : frobeniusNorm (Complex.exp (Complex.I * θ₀) • A - B) ^ 2 =
        frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * ‖hsInner A B‖ := by
      rw [frobeniusNorm_phase_sub_sq, hθ₀_eq, Complex.ofReal_re, hnorm_symm]
    rw [← hsq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (frobeniusNorm_nonneg _), div_eq_inv_mul]
  rw [operatorDist_eq_sInf]
  have hbdd : BddBelow ((fun θ : ℝ => (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ *
      frobeniusNorm (Complex.exp (Complex.I * θ) • A - B)) '' Set.Ico 0 (2 * Real.pi)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobeniusNorm_nonneg _)
  apply le_antisymm
  · exact csInf_le hbdd ⟨θ₀, hθ₀_mem, hatt⟩
  · exact le_csInf ⟨_, ⟨θ₀, hθ₀_mem, rfl⟩⟩ (by rintro _ ⟨θ, _, rfl⟩; exact hge θ)

/-- Nonnegativity of `operatorDist`. -/
theorem operatorDist_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (A B : Matrix ι ι ℂ) :
    0 ≤ operatorDist A B := by
  rw [operatorDist_eq_sqrt]
  exact Real.sqrt_nonneg _

/-- Exact relation `dist(U, V) = √(1 - |⟨U, V⟩| / N)` for unitaries (`main.tex` Section 2.3). -/
theorem operatorDist_eq_sqrt_one_sub_norm_hsInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (U V : Matrix.unitaryGroup ι ℂ) :
    operatorDist U.1 V.1 = Real.sqrt (1 - ‖hsInner U.1 V.1‖ / (Fintype.card ι : ℝ)) := by
  rw [operatorDist_eq_sqrt, frobeniusNorm_sq, frobeniusNorm_sq,
    hsInner_self_of_mem_unitaryGroup U.2, hsInner_self_of_mem_unitaryGroup V.2]
  simp only [Complex.natCast_re]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  field_simp [hN]
  ring

/-- `operatorDist U V ≤ 1` for any two unitaries (`main.tex` Section 2.3). -/
theorem operatorDist_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix.unitaryGroup ι ℂ) : operatorDist U.1 V.1 ≤ 1 := by
  rw [operatorDist_eq_sqrt_one_sub_norm_hsInner]
  have h0 : 0 ≤ ‖hsInner U.1 V.1‖ / (Fintype.card ι : ℝ) := by positivity
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one

/-- `operatorDist A B = 0` iff `A` and `B` agree up to a global phase `e^{iθ}` (`main.tex`
Section 2.3). -/
theorem operatorDist_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (A B : Matrix ι ι ℂ) :
    operatorDist A B = 0 ↔
      ∃ θ ∈ Set.Ico 0 (2 * Real.pi), Complex.exp (Complex.I * θ) • A = B := by
  have hN : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hnorm_symm : ‖hsInner B A‖ = ‖hsInner A B‖ := by
    rw [← hsInner_conj_symm, Complex.star_def, Complex.norm_conj]
  constructor
  · intro h
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_phase_mul_eq_norm (hsInner B A)
    refine ⟨θ₀, hθ₀_mem, ?_⟩
    have hsq : frobeniusNorm (Complex.exp (Complex.I * θ₀) • A - B) ^ 2 =
        frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * ‖hsInner A B‖ := by
      rw [frobeniusNorm_phase_sub_sq, hθ₀_eq, Complex.ofReal_re, hnorm_symm]
    rw [operatorDist_eq_sqrt, ← hsq, Real.sqrt_eq_zero (div_nonneg (sq_nonneg _) hN.le)] at h
    have hfn : frobeniusNorm (Complex.exp (Complex.I * θ₀) • A - B) = 0 := by
      have : frobeniusNorm (Complex.exp (Complex.I * θ₀) • A - B) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h).resolve_right hN.ne'
      exact sq_eq_zero_iff.mp this
    exact sub_eq_zero.mp ((frobeniusNorm_eq_zero_iff _).mp hfn)
  · rintro ⟨θ, hθ_mem, hEq⟩
    apply le_antisymm _ (operatorDist_nonneg A B)
    rw [operatorDist_eq_sInf]
    have hbdd : BddBelow ((fun φ : ℝ => (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ *
        frobeniusNorm (Complex.exp (Complex.I * φ) • A - B)) '' Set.Ico 0 (2 * Real.pi)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨φ, _, rfl⟩
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobeniusNorm_nonneg _)
    refine csInf_le hbdd ⟨θ, hθ_mem, ?_⟩
    dsimp only
    rw [hEq, sub_self, (frobeniusNorm_eq_zero_iff 0).mpr rfl, mul_zero]

/-! ### 2. Pauli Basis Orthonormality, Completeness, and Parseval's Identity -/

/-- Case-splitting helper on `Fin 4` producing literal `0, 1, 2, 3 : Fin 4`. -/
private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (a : Fin 4) : P a := by
  rcases a with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | _ + 4, hn => omega

/-- Every single-qubit Pauli matrix `σ_a` is Hermitian. -/
theorem pauliMatrix_isHermitian (a : Fin 4) : (pauliMatrix a).IsHermitian := by
  refine fin4_cases (P := fun a => (pauliMatrix a).IsHermitian) ?_ ?_ ?_ ?_ a
  · rw [pauliMatrix_zero]; exact Matrix.isHermitian_one
  · rw [pauliMatrix_one]; exact Cslib.Quantum.pauliX_isHermitian
  · rw [pauliMatrix_two]
    ext b c
    cases b <;> cases c <;>
      simp [pauliY_apply, Matrix.conjTranspose_apply]
  · rw [pauliMatrix_three]; exact Cslib.Quantum.pauliZ_isHermitian

/-- Trace orthogonality of single-qubit Pauli matrices: `Tr(σ_a σ_b) = 2 δ_{ab}`. -/
theorem trace_pauliMatrix_mul (a b : Fin 4) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  have htr : ∀ A B : Matrix Bool Bool ℂ,
      (A * B).trace = A false false * B false false + A false true * B true false +
        A true false * B false true + A true true * B true true := by
    intro A B
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool]
    ring
  rw [htr]
  refine fin4_cases (P := fun a =>
      pauliMatrix a false false * pauliMatrix b false false +
        pauliMatrix a false true * pauliMatrix b true false +
        pauliMatrix a true false * pauliMatrix b false true +
        pauliMatrix a true true * pauliMatrix b true true =
      if a = b then 2 else 0) ?_ ?_ ?_ ?_ a <;>
    refine fin4_cases (P := fun b =>
      pauliMatrix _ false false * pauliMatrix b false false +
        pauliMatrix _ false true * pauliMatrix b true false +
        pauliMatrix _ true false * pauliMatrix b false true +
        pauliMatrix _ true true * pauliMatrix b true true =
      if _ = b then 2 else 0) ?_ ?_ ?_ ?_ b <;>
    simp [pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two, pauliMatrix_three,
      pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply] <;> norm_num

/-- Single-qubit Pauli completeness identity: `∑_p σ_p(a, b) σ_p(d, c) = 2 δ_{a=c ∧ b=d}`. -/
private lemma sum_pauliMatrix_mul_swap (a b c d : Bool) :
    ∑ p : Fin 4, pauliMatrix p a b * pauliMatrix p d c =
      if a = c ∧ b = d then 2 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Fin.sum_univ_four, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two,
      pauliMatrix_three, pauliY_apply, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliZ_apply] <;> ring

/-- Non-identity single-qubit Pauli matrices are traceless. -/
theorem trace_pauliMatrix_of_ne_zero {a : Fin 4} (ha : a ≠ 0) :
    (pauliMatrix a).trace = 0 := by
  have h := trace_pauliMatrix_mul 0 a
  simp only [pauliMatrix_zero, Matrix.one_mul] at h
  rw [h]
  split_ifs with h0
  · exact absurd h0.symm ha
  · rfl

/-- Every `n`-qubit Pauli string `σ_x` is Hermitian. -/
theorem pauliString_isHermitian {n : ℕ} (x : Fin n → Fin 4) :
    (pauliString x).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, pauliString_apply, pauliString_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hH := congrFun (congrFun (pauliMatrix_isHermitian (x i)).eq (a i)) (b i)
  simpa [Matrix.conjTranspose_apply] using hH

/-- Hilbert-Schmidt orthogonality of `n`-qubit Pauli strings:
`⟨σ_x, σ_y⟩ = 2^n δ_{x, y}` (`main.tex` Section 2.4). -/
theorem hsInner_pauliString {n : ℕ} (x y : Fin n → Fin 4) :
    hsInner (pauliString x) (pauliString y) = if x = y then (2 ^ n : ℂ) else 0 := by
  rw [hsInner_eq_trace, (pauliString_isHermitian x).eq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pauliString_apply]
  have hprod_sum :
      (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) *
            (∏ i : Fin n, pauliMatrix (y i) (b i) (a i))) =
      ∏ i : Fin n, ∑ a : Bool, ∑ b : Bool, pauliMatrix (x i) a b * pauliMatrix (y i) b a := by
    have hstep1 : ∀ a : Fin n → Bool,
        (∑ b : Fin n → Bool, (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) *
            (∏ i : Fin n, pauliMatrix (y i) (b i) (a i))) =
        ∏ i : Fin n, ∑ b : Bool, pauliMatrix (x i) (a i) b * pauliMatrix (y i) b (a i) := by
      intro a
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun i b =>
        pauliMatrix (x i) (a i) b * pauliMatrix (y i) b (a i)).symm
    simp_rw [hstep1]
    exact (Fintype.prod_sum fun i a =>
      ∑ b : Bool, pauliMatrix (x i) a b * pauliMatrix (y i) b a).symm
  rw [hprod_sum]
  have hcoord : ∀ i : Fin n,
      (∑ a : Bool, ∑ b : Bool, pauliMatrix (x i) a b * pauliMatrix (y i) b a) =
        if x i = y i then (2 : ℂ) else 0 := by
    intro i
    have h := trace_pauliMatrix_mul (x i) (y i)
    simpa [Matrix.trace, Matrix.mul_apply] using h
  simp_rw [hcoord]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Pauli expansion `A = ∑_x Â(x) σ_x` for every `n`-qubit operator `A` (`main.tex`
Section 2.4). -/
theorem pauli_expansion {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ x : Fin n → Fin 4, pauliCoeff A x • pauliString x := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliCoeff_eq, hsInner_eq_trace,
    (pauliString_isHermitian _).eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    pauliString_apply]
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have hswap :
      (∑ x : Fin n → Fin 4,
          (∑ d : Fin n → Bool, ∑ c : Fin n → Bool,
            (∏ i : Fin n, pauliMatrix (x i) (d i) (c i)) * A c d) *
          (∏ i : Fin n, pauliMatrix (x i) (a i) (b i))) =
      ∑ d : Fin n → Bool, ∑ c : Fin n → Bool, A c d *
        (∑ x : Fin n → Fin 4,
          (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) *
            (∏ i : Fin n, pauliMatrix (x i) (d i) (c i))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hswap]
  have hinner : ∀ d c : Fin n → Bool,
      (∑ x : Fin n → Fin 4,
          (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) *
            (∏ i : Fin n, pauliMatrix (x i) (d i) (c i))) =
        if a = c ∧ b = d then (2 ^ n : ℂ) else 0 := by
    intro d c
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i p => pauliMatrix p (a i) (b i) * pauliMatrix p (d i) (c i))]
    simp_rw [sum_pauliMatrix_mul_swap]
    by_cases h : a = c ∧ b = d
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin n, ¬ (a i = c i ∧ b i = d i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hinner]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [and_self, ↓reduceIte]
      rw [mul_comm (A a b), inv_mul_cancel_left₀ h2ne]
    · intro c _ hca
      simp only [hca.symm, false_and, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro d _ hdb
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne : ¬ (a = c ∧ b = d) := fun h => hdb h.2.symm
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Hilbert-Schmidt inner product in the Pauli basis:
`⟨A, B⟩ = 2^n ∑_x star(Â(x)) B̂(x)` (`main.tex` Section 2.4). -/
theorem hsInner_eq_sum_pauliCoeff {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    hsInner A B = (2 ^ n : ℂ) * ∑ x : Fin n → Fin 4, star (pauliCoeff A x) * pauliCoeff B x := by
  conv_lhs => rw [pauli_expansion A, pauli_expansion B]
  rw [hsInner_eq_trace, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrow : (∑ y : Fin n → Fin 4,
      pauliCoeff B y * ((pauliString x)ᴴ * pauliString y).trace) =
      pauliCoeff B x * (2 ^ n : ℂ) := by
    simp_rw [← hsInner_eq_trace, hsInner_pauliString]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [Ne.symm hyx]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hrow]
  ring

/-- Parseval's identity in the Pauli basis: `2⁻ⁿ ‖A‖_F² = ∑_x |Â(x)|²` (`main.tex`
Section 2.4). -/
theorem frobeniusNorm_sq_div_eq_sum_pauliCoeff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    frobeniusNorm A ^ 2 / (2 ^ n : ℝ) = ∑ x : Fin n → Fin 4, ‖pauliCoeff A x‖ ^ 2 := by
  have h := congrArg Complex.re (hsInner_eq_sum_pauliCoeff A A)
  rw [← frobeniusNorm_sq] at h
  have hcast : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum] at h
  have hterm : ∀ x : Fin n → Fin 4, (star (pauliCoeff A x) * pauliCoeff A x).re =
      ‖pauliCoeff A x‖ ^ 2 := by
    intro x
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hterm] at h
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [h, mul_div_cancel_left₀ _ h2pos.ne']

/-- For any `n`-qubit unitary `U`, `∑_x |Û(x)|² = 1` (`main.tex` Section 2.4). -/
theorem sum_norm_sq_pauliCoeff_eq_one_of_unitary {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∑ x : Fin n → Fin 4, ‖pauliCoeff U.1 x‖ ^ 2 = 1 := by
  rw [← frobeniusNorm_sq_div_eq_sum_pauliCoeff, frobeniusNorm_sq,
    hsInner_self_of_mem_unitaryGroup U.2, Complex.natCast_re]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard]
  have h2ne : (2 ^ n : ℝ) ≠ 0 := by positivity
  push_cast
  exact div_self h2ne

/-! ### 3. Properties of Influence (`main.tex` Lemma `lemma:properties of influence`) -/

/-- Nonnegativity of qubit influence. -/
theorem influence_nonneg {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (S : Finset (Fin n)) : 0 ≤ influence U S := by
  rw [influence_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Influence of the empty set is `0`. -/
@[simp] theorem influence_empty {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    influence U ∅ = 0 := by
  rw [influence_eq_sum]
  simp

/-- Influence of any subset on a unitary is at most `1`. -/
theorem influence_le_one {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (S : Finset (Fin n)) : influence U.1 S ≤ 1 := by
  rw [influence_eq_sum, ← sum_norm_sq_pauliCoeff_eq_one_of_unitary U]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _

/-- Complement identity for unitary influence:
`Inf_U[Tᶜ] = 1 - ∑_{supp(x) ⊆ T} |Û(x)|²`. -/
theorem influence_compl_eq_one_sub {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (T : Finset (Fin n)) :
    influence U.1 Tᶜ =
      1 - ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 4 => pauliSupport x ⊆ T),
        ‖pauliCoeff U.1 x‖ ^ 2 := by
  rw [influence_eq_sum]
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin 4))
    (fun x => pauliSupport x ⊆ T) (fun x => ‖pauliCoeff U.1 x‖ ^ 2)
  rw [sum_norm_sq_pauliCoeff_eq_one_of_unitary U] at hsum
  have hfilt : Finset.univ.filter (fun x : Fin n → Fin 4 => ¬ pauliSupport x ⊆ T) =
      Finset.univ.filter (fun x : Fin n → Fin 4 => (pauliSupport x ∩ Tᶜ).Nonempty) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_subset,
      Finset.Nonempty, Finset.mem_inter, Finset.mem_compl]
  rw [← hfilt]
  linarith

/-- **Monotonicity of influence** (`main.tex` Lemma `lemma:properties of influence`, item 1):
if `S ⊆ T`, then `Inf_U[S] ≤ Inf_U[T]`. -/
theorem influence_mono {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {S T : Finset (Fin n)} (hST : S ⊆ T) : influence U S ≤ influence U T := by
  rw [influence_eq_sum, influence_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨_, i, hi⟩
  rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Finset.mem_inter.mpr ⟨hi1, hST hi2⟩⟩

/-- **Subadditivity of influence** (`main.tex` Lemma `lemma:properties of influence`, item 2):
`Inf_U[S ∪ T] ≤ Inf_U[S] + Inf_U[T]`. -/
theorem influence_union_le {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (S T : Finset (Fin n)) : influence U (S ∪ T) ≤ influence U S + influence U T := by
  rw [influence_eq_sum, influence_eq_sum, influence_eq_sum]
  let A := Finset.univ.filter (fun x : Fin n → Fin 4 => (pauliSupport x ∩ S).Nonempty)
  let B := Finset.univ.filter (fun x : Fin n → Fin 4 => (pauliSupport x ∩ T).Nonempty)
  have hsub : Finset.univ.filter (fun x : Fin n → Fin 4 => (pauliSupport x ∩ (S ∪ T)).Nonempty) ⊆
      A ∪ B := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, i, hi⟩
    rcases Finset.mem_inter.mp hi with ⟨hix, hiST⟩
    rcases Finset.mem_union.mp hiST with hiS | hiT
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Finset.mem_inter.mpr ⟨hix, hiS⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Finset.mem_inter.mpr ⟨hix, hiT⟩⟩)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x => ‖pauliCoeff U x‖ ^ 2)
    fun _ _ _ => sq_nonneg _
  have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => ‖pauliCoeff U x‖ ^ 2)
  have h3 : 0 ≤ ∑ x ∈ A ∩ B, ‖pauliCoeff U x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Combined statement of `main.tex` Lemma `lemma:properties of influence`. -/
theorem lemma_properties_of_influence {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (S T : Finset (Fin n)) :
    (S ⊆ T → influence U.1 S ≤ influence U.1 T) ∧
      influence U.1 (S ∪ T) ≤ influence U.1 S + influence U.1 T :=
  ⟨fun h => influence_mono U.1 h, influence_union_le U.1 S T⟩

/-- Finite union subadditivity of influence by induction. -/
theorem influence_biUnion_le {n : ℕ} {ι : Type*} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (s : Finset ι) (f : ι → Finset (Fin n)) :
    influence U (s.biUnion f) ≤ ∑ i ∈ s, influence U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (influence_union_le U (f a) (s.biUnion f)).trans (add_le_add_right ih _)

/-! ### 4. Quantum Juntas in the Pauli Basis and `lemma:close to k-juntas` -/

/-- `tensorWithIdCompl T` preserves unitarity. -/
theorem tensorWithIdCompl_mem_unitaryGroup {n : ℕ} (T : Finset (Fin n))
    {V : Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ}
    (hV : V ∈ Matrix.unitaryGroup ({i : Fin n // i ∈ T} → Bool) ℂ) :
    tensorWithIdCompl T V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hsplit : ∀ z : Fin n → Bool,
      (tensorWithIdCompl T V)ᴴ x z * tensorWithIdCompl T V z y =
        if (∀ i ∉ T, z i = x i) ∧ (∀ i ∉ T, z i = y i) then
          Vᴴ (fun i => x i.1) (fun i => z i.1) * V (fun i => z i.1) (fun i => y i.1)
        else 0 := by
    intro z
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, tensorWithIdCompl_apply,
      tensorWithIdCompl_apply]
    by_cases h1 : ∀ i ∉ T, z i = x i <;> by_cases h2 : ∀ i ∉ T, z i = y i
    · simp only [eq_true h1, eq_true h2, and_self, ↓reduceIte]
    · simp only [eq_true h1, eq_false h2, and_false, ↓reduceIte, mul_zero]
    · simp only [eq_false h1, eq_true h2, false_and, ↓reduceIte, star_zero, zero_mul]
    · simp only [eq_false h1, eq_false h2, and_self, ↓reduceIte, mul_zero]
  simp_rw [hsplit]
  by_cases hout : ∀ i ∉ T, x i = y i
  · let e := qubitSplitEquiv T
    have hsum := Fintype.sum_equiv e
      (fun z : Fin n → Bool =>
        if (∀ i ∉ T, z i = x i) ∧ (∀ i ∉ T, z i = y i) then
          Vᴴ (fun i => x i.1) (fun i => z i.1) * V (fun i => z i.1) (fun i => y i.1)
        else 0)
      (fun p => if p.2 = (fun i => x i.1) ∧ p.2 = (fun i => y i.1) then
        Vᴴ (fun i => x i.1) p.1 * V p.1 (fun i => y i.1) else 0) (by
        intro z
        have h1 : (∀ i ∉ T, z i = x i) ↔ (e z).2 = fun i => x i.1 := by
          rw [show (e z).2 = fun i : {i : Fin n // i ∉ T} => z i.1 from
            congrArg Prod.snd (qubitSplitEquiv_apply T z)]
          exact ⟨fun h => funext fun i => h i.1 i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩
        have h2 : (∀ i ∉ T, z i = y i) ↔ (e z).2 = fun i => y i.1 := by
          rw [show (e z).2 = fun i : {i : Fin n // i ∉ T} => z i.1 from
            congrArg Prod.snd (qubitSplitEquiv_apply T z)]
          exact ⟨fun h => funext fun i => h i.1 i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩
        have hfst : (e z).1 = fun i : {i : Fin n // i ∈ T} => z i.1 :=
          congrArg Prod.fst (qubitSplitEquiv_apply T z)
        rw [hfst]
        by_cases ha : (e z).2 = fun i => x i.1 <;> by_cases hb : (e z).2 = fun i => y i.1
        · simp only [eq_true ha, eq_true hb, eq_true (h1.mpr ha), eq_true (h2.mpr hb),
            and_self, ↓reduceIte]
        · simp only [eq_true ha, eq_false hb, eq_false (mt h2.mp hb), and_false, ↓reduceIte]
        · simp only [eq_false ha, eq_true hb, eq_false (mt h1.mp ha), false_and, ↓reduceIte]
        · simp only [eq_false ha, eq_false hb, eq_false (mt h1.mp ha), false_and, ↓reduceIte])
    rw [hsum, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (fun i : {i : Fin n // i ∉ T} => x i.1)]
    · have hxy_out : (fun i : {i : Fin n // i ∉ T} => x i.1) = fun i => y i.1 :=
        funext fun i => hout i.1 i.2
      simp only [hxy_out, and_self, ↓reduceIte]
      have hmul : (∑ a : {i : Fin n // i ∈ T} → Bool,
          Vᴴ (fun i => x i.1) a * V a (fun i => y i.1)) =
          (Vᴴ * V) (fun i => x i.1) (fun i => y i.1) := (Matrix.mul_apply).symm
      rw [hmul, ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp hV,
        Matrix.one_apply]
      have hiff : ((fun i : {i : Fin n // i ∈ T} => x i.1) = fun i => y i.1) ↔ x = y := by
        constructor
        · intro h; funext i
          by_cases hi : i ∈ T
          · exact congrFun h ⟨i, hi⟩
          · exact hout i hi
        · intro h; subst h; rfl
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, mt hiff.mp hxy]
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hxy : x ≠ y := fun h => hout (by subst h; intro _ _; rfl)
    simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hnot : ¬ ((∀ i ∉ T, z i = x i) ∧ (∀ i ∉ T, z i = y i)) := by
      rintro ⟨h1, h2⟩
      exact hout fun i hi => (h1 i hi).symm.trans (h2 i hi)
    simp [hnot]

/-- A quantum junta on `T` is also a quantum junta on any superset `T' ⊇ T`. -/
theorem IsQuantumJuntaOn.mono {n : ℕ} {T T' : Finset (Fin n)} (hsub : T ⊆ T')
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsQuantumJuntaOn T U) :
    IsQuantumJuntaOn T' U := by
  obtain ⟨V, hV⟩ := isQuantumJuntaOn_iff.mp hU
  let W : Matrix ({i : Fin n // i ∈ T'} → Bool) ({i : Fin n // i ∈ T'} → Bool) ℂ :=
    Matrix.of fun a b =>
      if ∀ i : {i : Fin n // i ∈ T'}, i.1 ∉ T → a i = b i then
        V.1 (fun i => a ⟨i.1, hsub i.2⟩) (fun i => b ⟨i.1, hsub i.2⟩)
      else 0
  have hW_eq : tensorWithIdCompl T' W = tensorWithIdCompl T V.1 := by
    ext x y
    rw [tensorWithIdCompl_apply, tensorWithIdCompl_apply]
    dsimp only [W, Matrix.of_apply]
    have hiff : ((∀ i ∉ T', x i = y i) ∧ ∀ i : {i : Fin n // i ∈ T'}, i.1 ∉ T → x i.1 = y i.1) ↔
        (∀ i ∉ T, x i = y i) := by
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases hi' : i ∈ T'
        · exact h2 ⟨i, hi'⟩ hi
        · exact h1 i hi'
      · intro h
        exact ⟨fun i hi' => h i (fun hi => hi' (hsub hi)), fun i hi => h i.1 hi⟩
    by_cases h1 : ∀ i ∉ T', x i = y i <;>
      by_cases h2 : ∀ i : {i : Fin n // i ∈ T'}, i.1 ∉ T → x i.1 = y i.1
    · simp only [eq_true h1, eq_true h2, eq_true (hiff.mp ⟨h1, h2⟩), ↓reduceIte]
    · have hnot : ¬ ∀ i ∉ T, x i = y i := fun h => h2 (hiff.mpr h).2
      simp only [eq_true h1, eq_false h2, eq_false hnot, ↓reduceIte]
    · have hnot : ¬ ∀ i ∉ T, x i = y i := fun h => h1 (hiff.mpr h).1
      simp only [eq_false h1, eq_false hnot, ↓reduceIte]
    · have hnot : ¬ ∀ i ∉ T, x i = y i := fun h => h1 (hiff.mpr h).1
      simp only [eq_false h1, eq_false hnot, ↓reduceIte]
  have hW_unit : W ∈ Matrix.unitaryGroup ({i : Fin n // i ∈ T'} → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    let extA : Fin n → Bool := fun i => if h : i ∈ T' then a ⟨i, h⟩ else false
    let extB : Fin n → Bool := fun i => if h : i ∈ T' then b ⟨i, h⟩ else false
    have hUU_mat : (U.1)ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
    have hUU := congrFun (congrFun hUU_mat extA) extB
    rw [Matrix.mul_apply, hV, ← hW_eq] at hUU
    have hsum : (∑ z : Fin n → Bool,
        (tensorWithIdCompl T' W)ᴴ extA z * tensorWithIdCompl T' W z extB) =
        (Wᴴ * W) a b := by
      let e := qubitSplitEquiv T'
      have heq := Fintype.sum_equiv e
        (fun z : Fin n → Bool =>
          (tensorWithIdCompl T' W)ᴴ extA z * tensorWithIdCompl T' W z extB)
        (fun p => if p.2 = (fun _ => false) then Wᴴ a p.1 * W p.1 b else 0) (by
          intro z
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
            tensorWithIdCompl_apply, tensorWithIdCompl_apply]
          have hfst : (e z).1 = fun i : {i : Fin n // i ∈ T'} => z i.1 :=
            congrArg Prod.fst (qubitSplitEquiv_apply T' z)
          have hsnd : (e z).2 = fun i : {i : Fin n // i ∉ T'} => z i.1 :=
            congrArg Prod.snd (qubitSplitEquiv_apply T' z)
          have ha_eq : (fun i : {i : Fin n // i ∈ T'} => extA i.1) = a := by
            funext ⟨i, hi⟩; simp [extA, hi]
          have hb_eq : (fun i : {i : Fin n // i ∈ T'} => extB i.1) = b := by
            funext ⟨i, hi⟩; simp [extB, hi]
          have hiff : (∀ i ∉ T', z i = extA i) ↔ (e z).2 = fun _ => false := by
            rw [hsnd]
            constructor
            · intro h; funext ⟨i, hi⟩; simpa [extA, hi] using h i hi
            · intro h i hi
              have := congrFun h ⟨i, hi⟩
              simpa [extA, hi] using this
          have hiffB : (∀ i ∉ T', z i = extB i) ↔ (e z).2 = fun _ => false := by
            rw [hsnd]
            constructor
            · intro h; funext ⟨i, hi⟩; simpa [extB, hi] using h i hi
            · intro h i hi
              have := congrFun h ⟨i, hi⟩
              simpa [extB, hi] using this
          rw [hfst]
          by_cases hz : (e z).2 = fun _ => false
          · simp only [eq_true (hiff.mpr hz), eq_true (hiffB.mpr hz), eq_true hz, ↓reduceIte,
              ha_eq, hb_eq]
          · simp only [eq_false (mt hiff.mp hz), eq_false (mt hiffB.mp hz), eq_false hz,
              ↓reduceIte, mul_zero])
      rw [heq, Fintype.sum_prod_type_right, Finset.sum_eq_single (fun _ => false)]
      · simp [Matrix.mul_apply]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Matrix.one_apply] at hUU
    have hab_iff : extA = extB ↔ a = b := by
      constructor
      · intro h; funext ⟨i, hi⟩
        have := congrFun h i
        simpa [extA, extB, hi] using this
      · intro h; subst h; rfl
    rw [Matrix.star_eq_conjTranspose, hUU, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [extA, extB]
    · simp [hab, mt hab_iff.mp hab]
  exact isQuantumJuntaOn_iff.mpr ⟨⟨W, hW_unit⟩, hV.trans hW_eq.symm⟩

/-- Equivalence of `IsQuantumKJunta k U` with `∃ T, |T| = k ∧ IsQuantumJuntaOn T U` whenever
`k ≤ n` (`main.tex` Definition `definition:quantum k-junta`). -/
theorem isQuantumKJunta_iff_exists_card_eq {n k : ℕ} (hkn : k ≤ n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsQuantumKJunta k U ↔ ∃ T : Finset (Fin n), T.card = k ∧ IsQuantumJuntaOn T U := by
  rw [isQuantumKJunta_iff]
  constructor
  · rintro ⟨T, hTk, hT⟩
    obtain ⟨T', hsub, hcard⟩ := Finset.exists_superset_card_eq hTk
      (by simpa [Fintype.card_fin] using hkn)
    exact ⟨T', hcard, hT.mono hsub⟩
  · rintro ⟨T, hcard, hT⟩
    exact ⟨T, hcard.le, hT⟩

/-- Every Pauli coefficient of `V_T ⊗ I_{Tᶜ}` outside `supp(x) ⊆ T` vanishes. -/
theorem pauliCoeff_tensorWithIdCompl_eq_zero {n : ℕ} (T : Finset (Fin n))
    (V : Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ)
    {x : Fin n → Fin 4} (hx : ¬ pauliSupport x ⊆ T) :
    pauliCoeff (tensorWithIdCompl T V) x = 0 := by
  rw [Finset.subset_iff] at hx
  push Not at hx
  obtain ⟨i₀, hi₀_supp, hi₀_notT⟩ := hx
  have hxi₀ : x i₀ ≠ 0 := mem_pauliSupport_iff.mp hi₀_supp
  rw [pauliCoeff_eq]
  suffices htr : hsInner (pauliString x) (tensorWithIdCompl T V) = 0 by
    rw [htr, mul_zero]
  rw [hsInner_eq_trace, (pauliString_isHermitian x).eq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pauliString_apply, tensorWithIdCompl_apply]
  let e := qubitSplitEquiv T
  have hsum :
      (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) *
            if ∀ i ∉ T, b i = a i then
              V (fun i => b i.1) (fun i => a i.1) else 0) =
      ∑ aT : {i : Fin n // i ∈ T} → Bool,
        ∑ bT : {i : Fin n // i ∈ T} → Bool,
          V bT aT * (∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (aT i) (bT i)) *
          (∑ c : {i : Fin n // i ∉ T} → Bool,
            ∏ i : {i : Fin n // i ∉ T}, pauliMatrix (x i.1) (c i) (c i)) := by
    have hinner_b : ∀ a : Fin n → Bool,
        (∑ b : Fin n → Bool, (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) *
            if ∀ i ∉ T, b i = a i then V (fun i => b i.1) (fun i => a i.1) else 0) =
        ∑ bT : {i : Fin n // i ∈ T} → Bool,
          V bT (fun i => a i.1) *
            (∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (a i.1) (bT i)) *
            (∏ i : {i : Fin n // i ∉ T}, pauliMatrix (x i.1) (a i.1) (a i.1)) := by
      intro a
      have heq := Fintype.sum_equiv e
        (fun b : Fin n → Bool => (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) *
          if ∀ i ∉ T, b i = a i then V (fun i => b i.1) (fun i => a i.1) else 0)
        (fun p => if p.2 = fun i => a i.1 then
          V p.1 (fun i => a i.1) *
            (∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (a i.1) (p.1 i)) *
            (∏ i : {i : Fin n // i ∉ T}, pauliMatrix (x i.1) (a i.1) (a i.1)) else 0) (by
          intro b
          have hfst : (e b).1 = fun i : {i : Fin n // i ∈ T} => b i.1 :=
            congrArg Prod.fst (qubitSplitEquiv_apply T b)
          have hsnd : (e b).2 = fun i : {i : Fin n // i ∉ T} => b i.1 :=
            congrArg Prod.snd (qubitSplitEquiv_apply T b)
          have hiff : (∀ i ∉ T, b i = a i) ↔ (e b).2 = fun i => a i.1 := by
            rw [hsnd]
            exact ⟨fun h => funext fun i => h i.1 i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩
          rw [hfst]
          by_cases h : (e b).2 = fun i => a i.1
          · have h1 := hiff.mpr h
            simp only [eq_true h, eq_true h1, ↓reduceIte]
            have hprod : (∏ i : Fin n, pauliMatrix (x i) (a i) (b i)) =
                (∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (a i.1) (b i.1)) *
                  (∏ i : {i : Fin n // i ∉ T}, pauliMatrix (x i.1) (a i.1) (a i.1)) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ T)]
              congr 1
              · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
                  (fun _ _ => rfl)
              · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
                  (fun i hi => by rw [h1 i (Finset.mem_filter.mp hi).2])
            rw [hprod]; ring
          · simp [h, mt hiff.mp h])
      rw [heq, Fintype.sum_prod_type_right, Finset.sum_eq_single (fun i => a i.1)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner_b]
    have heqA := Fintype.sum_equiv e
      (fun a : Fin n → Bool => ∑ bT : {i : Fin n // i ∈ T} → Bool,
          V bT (fun i => a i.1) *
            (∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (a i.1) (bT i)) *
            (∏ i : {i : Fin n // i ∉ T}, pauliMatrix (x i.1) (a i.1) (a i.1)))
      (fun p => ∑ bT : {i : Fin n // i ∈ T} → Bool,
          V bT p.1 * (∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (p.1 i) (bT i)) *
            (∏ i : {i : Fin n // i ∉ T}, pauliMatrix (x i.1) (p.2 i) (p.2 i))) (by
        intro a
        have hfst : (e a).1 = fun i : {i : Fin n // i ∈ T} => a i.1 :=
          congrArg Prod.fst (qubitSplitEquiv_apply T a)
        have hsnd : (e a).2 = fun i : {i : Fin n // i ∉ T} => a i.1 :=
          congrArg Prod.snd (qubitSplitEquiv_apply T a)
        rw [hfst, hsnd])
    rw [heqA, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun aT _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bT _ => ?_
    rw [Finset.mul_sum]
  rw [hsum]
  have hzero : (∑ c : {i : Fin n // i ∉ T} → Bool,
      ∏ i : {i : Fin n // i ∉ T}, pauliMatrix (x i.1) (c i) (c i)) = 0 := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin n // i ∉ T}) (b : Bool) =>
      pauliMatrix (x i.1) b b)]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hi₀_notT⟩) ?_
    simpa [Matrix.trace] using trace_pauliMatrix_of_ne_zero hxi₀
  simp [hzero]

/-- **Lemma `lemma:close to k-juntas`** (`main.tex:317-341`): if a unitary `U` is `ε`-close
to a quantum junta on `T`, then `Inf_U[Tᶜ] ≤ 2 ε²`. -/
theorem lemma_close_to_k_juntas {n : ℕ} {T : Finset (Fin n)} {ε : ℝ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hclose : IsCloseToQuantumJuntaOn T ε U) :
    influence U.1 Tᶜ ≤ 2 * ε ^ 2 := by
  obtain ⟨V, hVT, hdist⟩ := isCloseToQuantumJuntaOn_iff.mp hclose
  obtain ⟨VT, hVeq⟩ := isQuantumJuntaOn_iff.mp hVT
  have hε0 : 0 ≤ ε := (operatorDist_nonneg U.1 V.1).trans hdist
  by_cases hε1 : 1 ≤ ε
  · have hle1 : influence U.1 Tᶜ ≤ 1 := influence_le_one U Tᶜ
    nlinarith
  · push Not at hε1
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
    have hdist_eq := operatorDist_eq_sqrt_one_sub_norm_hsInner U V
    rw [hcard] at hdist_eq
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    have hinner : hsInner U.1 V.1 = (2 ^ n : ℂ) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 4 => pauliSupport x ⊆ T),
          star (pauliCoeff U.1 x) * pauliCoeff V.1 x := by
      rw [hsInner_eq_sum_pauliCoeff]
      congr 1
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      have hnot : ¬ pauliSupport x ⊆ T := by simpa using hx
      have hVz : pauliCoeff V.1 x = 0 := hVeq ▸ pauliCoeff_tensorWithIdCompl_eq_zero T VT.1 hnot
      rw [hVz, mul_zero]
    have hnorm_inner : ‖hsInner U.1 V.1‖ / (2 ^ n : ℝ) =
        ‖∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 4 => pauliSupport x ⊆ T),
          star (pauliCoeff U.1 x) * pauliCoeff V.1 x‖ := by
      rw [hinner, norm_mul, show ‖(2 ^ n : ℂ)‖ = (2 ^ n : ℝ) by
        rw [show (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg h2pos.le], mul_div_cancel_left₀ _ h2pos.ne']
    let S := Finset.univ.filter (fun x : Fin n → Fin 4 => pauliSupport x ⊆ T)
    have hCS : ‖∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x‖ ^ 2 ≤
        ∑ x ∈ S, ‖pauliCoeff U.1 x‖ ^ 2 := by
      have h1 : ‖∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x‖ ≤
          ∑ x ∈ S, ‖pauliCoeff U.1 x‖ * ‖pauliCoeff V.1 x‖ := by
        refine (norm_sum_le S _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul, Complex.star_def, Complex.norm_conj]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun x => ‖pauliCoeff U.1 x‖) (fun x => ‖pauliCoeff V.1 x‖)
      have hVsum : ∑ x ∈ S, ‖pauliCoeff V.1 x‖ ^ 2 ≤ 1 := by
        rw [← sum_norm_sq_pauliCoeff_eq_one_of_unitary V]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
      have hU0 : 0 ≤ ∑ x ∈ S, ‖pauliCoeff U.1 x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm_nn := norm_nonneg (∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x)
      calc ‖∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x‖ ^ 2
          ≤ (∑ x ∈ S, ‖pauliCoeff U.1 x‖ * ‖pauliCoeff V.1 x‖) ^ 2 :=
            sq_le_sq' (by linarith) h1
        _ ≤ (∑ x ∈ S, ‖pauliCoeff U.1 x‖ ^ 2) * (∑ x ∈ S, ‖pauliCoeff V.1 x‖ ^ 2) := h2
        _ ≤ (∑ x ∈ S, ‖pauliCoeff U.1 x‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hVsum hU0
        _ = ∑ x ∈ S, ‖pauliCoeff U.1 x‖ ^ 2 := mul_one _
    have hrad : 0 ≤ 1 - ‖hsInner U.1 V.1‖ / (2 ^ n : ℝ) := by
      have hle1 : ‖∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x‖ ≤ 1 := by
        have hUle1 : ∑ x ∈ S, ‖pauliCoeff U.1 x‖ ^ 2 ≤ 1 := by
          rw [← sum_norm_sq_pauliCoeff_eq_one_of_unitary U]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
        nlinarith [norm_nonneg (∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x)]
      rw [hnorm_inner]; linarith
    have hsq_dist : 1 - ‖∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x‖ ≤ ε ^ 2 := by
      rw [← hnorm_inner, ← Real.sq_sqrt hrad, ← hdist_eq]
      exact sq_le_sq' (by linarith [operatorDist_nonneg U.1 V.1]) hdist
    have h1sub : 1 - ε ^ 2 ≤ ‖∑ x ∈ S, star (pauliCoeff U.1 x) * pauliCoeff V.1 x‖ := by linarith
    have h1sub_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have hsq_ge : (1 - ε ^ 2) ^ 2 ≤ ∑ x ∈ S, ‖pauliCoeff U.1 x‖ ^ 2 :=
      (sq_le_sq' (by linarith) h1sub).trans hCS
    rw [influence_compl_eq_one_sub]
    nlinarith [sq_nonneg (ε ^ 2)]

/-! ### 5. Partial Trace, Polar Decomposition, and `lemma:far from k-juntas` (Wang 2011) -/

/-- Normalized partial trace of `U` over `Tᶜ`: `A_T = 2^{-|Tᶜ|} Tr_{Tᶜ}(U)`. -/
private noncomputable def avgBlock {n : ℕ} (T : Finset (Fin n))
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ :=
  Matrix.of fun a b =>
    ((2 ^ Tᶜ.card : ℂ)⁻¹) *
      ∑ c : {i : Fin n // i ∉ T} → Bool,
        U ((qubitSplitEquiv T).symm (a, c)) ((qubitSplitEquiv T).symm (b, c))

/-- `avgBlock T (tensorWithIdCompl T V) = V`. -/
private lemma avgBlock_tensorWithIdCompl {n : ℕ} (T : Finset (Fin n))
    (V : Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ) :
    avgBlock T (tensorWithIdCompl T V) = V := by
  ext a b
  dsimp only [avgBlock, Matrix.of_apply]
  have h2ne : (2 ^ Tᶜ.card : ℂ) ≠ 0 := by positivity
  have hcard : (Fintype.card ({i : Fin n // i ∉ T} → Bool) : ℂ) = 2 ^ Tᶜ.card := by
    have hc : Fintype.card {i : Fin n // i ∉ T} = Tᶜ.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl]
    simp [hc]
  have hterm : ∀ c : {i : Fin n // i ∉ T} → Bool,
      tensorWithIdCompl T V
        ((qubitSplitEquiv T).symm (a, c)) ((qubitSplitEquiv T).symm (b, c)) = V a b := by
    intro c
    rw [tensorWithIdCompl_apply]
    have hall : ∀ i ∉ T, (qubitSplitEquiv T).symm (a, c) i =
        (qubitSplitEquiv T).symm (b, c) i := by
      intro i hi; simp [qubitSplitEquiv_symm_apply, hi]
    have ha : (fun i : {i : Fin n // i ∈ T} => (qubitSplitEquiv T).symm (a, c) i.1) = a := by
      funext ⟨i, hi⟩; simp [qubitSplitEquiv_symm_apply, hi]
    have hb : (fun i : {i : Fin n // i ∈ T} => (qubitSplitEquiv T).symm (b, c) i.1) = b := by
      funext ⟨i, hi⟩; simp [qubitSplitEquiv_symm_apply, hi]
    simp only [eq_true hall, ↓reduceIte, ha, hb]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    inv_mul_cancel_left₀ h2ne]

/-- Inner product identity `⟨V ⊗ I_{Tᶜ}, U⟩ = 2^{|Tᶜ|} ⟨V, avgBlock T U⟩`. -/
private lemma hsInner_tensorWithIdCompl_left {n : ℕ} (T : Finset (Fin n))
    (V : Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ)
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    hsInner (tensorWithIdCompl T V) U = (2 ^ Tᶜ.card : ℂ) * hsInner V (avgBlock T U) := by
  have h2ne : (2 ^ Tᶜ.card : ℂ) ≠ 0 := by positivity
  rw [hsInner_eq_sum, hsInner_eq_sum]
  let e := qubitSplitEquiv T
  have hsum :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          star (tensorWithIdCompl T V y x) * U y x) =
      ∑ a : {i : Fin n // i ∈ T} → Bool, ∑ b : {i : Fin n // i ∈ T} → Bool,
        star (V b a) *
          ∑ c : {i : Fin n // i ∉ T} → Bool,
            U (e.symm (b, c)) (e.symm (a, c)) := by
    have hinner : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, star (tensorWithIdCompl T V y x) * U y x) =
        ∑ b : {i : Fin n // i ∈ T} → Bool,
          star (V b (e x).1) * U (e.symm (b, (e x).2)) x := by
      intro x
      have heq := Fintype.sum_equiv e
        (fun y : Fin n → Bool => star (tensorWithIdCompl T V y x) * U y x)
        (fun p => if p.2 = (e x).2 then star (V p.1 (e x).1) * U (e.symm p) x else 0) (by
          intro y
          rw [tensorWithIdCompl_apply]
          have hfstY : (e y).1 = fun i : {i : Fin n // i ∈ T} => y i.1 :=
            congrArg Prod.fst (qubitSplitEquiv_apply T y)
          have hsndY : (e y).2 = fun i : {i : Fin n // i ∉ T} => y i.1 :=
            congrArg Prod.snd (qubitSplitEquiv_apply T y)
          have hfstX : (e x).1 = fun i : {i : Fin n // i ∈ T} => x i.1 :=
            congrArg Prod.fst (qubitSplitEquiv_apply T x)
          have hsndX : (e x).2 = fun i : {i : Fin n // i ∉ T} => x i.1 :=
            congrArg Prod.snd (qubitSplitEquiv_apply T x)
          have hiff : (∀ i ∉ T, y i = x i) ↔ (e y).2 = (e x).2 := by
            rw [hsndY, hsndX]
            exact ⟨fun h => funext fun i => h i.1 i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩
          rw [hfstY, hfstX, Equiv.symm_apply_apply]
          by_cases h : (e y).2 = (e x).2
          · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
          · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte, star_zero, zero_mul])
      rw [heq, Fintype.sum_prod_type_right, Finset.sum_eq_single (e x).2]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have heqX := Fintype.sum_equiv e
      (fun x : Fin n → Bool => ∑ b : {i : Fin n // i ∈ T} → Bool,
        star (V b (e x).1) * U (e.symm (b, (e x).2)) x)
      (fun p => ∑ b : {i : Fin n // i ∈ T} → Bool,
        star (V b p.1) * U (e.symm (b, p.2)) (e.symm p)) (by
        intro x
        simp only [Equiv.symm_apply_apply])
    rw [heqX, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [avgBlock, Matrix.of_apply]
  rw [show (2 ^ Tᶜ.card : ℂ) * (star (V b a) * ((2 ^ Tᶜ.card : ℂ)⁻¹ *
      ∑ c : {i : Fin n // i ∉ T} → Bool, U (e.symm (b, c)) (e.symm (a, c)))) =
      ((2 ^ Tᶜ.card : ℂ) * (2 ^ Tᶜ.card : ℂ)⁻¹) *
        (star (V b a) * ∑ c : {i : Fin n // i ∉ T} → Bool, U (e.symm (b, c)) (e.symm (a, c))) by
      ring, mul_inv_cancel₀ h2ne, one_mul]

/-- The Pauli truncation of `U` to `supp(x) ⊆ T` equals `avgBlock T U ⊗ I_{Tᶜ}`. -/
private lemma pauliCoeff_tensorWithIdCompl_avgBlock {n : ℕ} (T : Finset (Fin n))
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : Fin n → Fin 4) :
    pauliCoeff (tensorWithIdCompl T (avgBlock T U)) x =
      if pauliSupport x ⊆ T then pauliCoeff U x else 0 := by
  by_cases hx : pauliSupport x ⊆ T
  · simp only [hx, ↓reduceIte]
    let pxT : Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ :=
      Matrix.of fun a b => ∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (a i) (b i)
    have hpx : pauliString x = tensorWithIdCompl T pxT := by
      ext a b
      rw [pauliString_apply, tensorWithIdCompl_apply]
      dsimp only [pxT, Matrix.of_apply]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ T)]
      have hT : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ T),
          pauliMatrix (x i) (a i) (b i)) =
          ∏ i : {i : Fin n // i ∈ T}, pauliMatrix (x i.1) (a i.1) (b i.1) :=
        Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
          (fun _ _ => rfl)
      have hout : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ T),
          pauliMatrix (x i) (a i) (b i)) = if ∀ i ∉ T, a i = b i then 1 else 0 := by
        have hzero_out : ∀ i ∉ T, x i = 0 := by
          intro i hi
          by_contra hne
          exact hi (hx (mem_pauliSupport_iff.mpr hne))
        by_cases hall : ∀ i ∉ T, a i = b i
        · simp only [eq_true hall, ↓reduceIte]
          refine Finset.prod_eq_one fun i hi => ?_
          have hi_not : i ∉ T := (Finset.mem_filter.mp hi).2
          rw [hzero_out i hi_not, pauliMatrix_zero, Matrix.one_apply]
          simp [hall i hi_not]
        · simp only [eq_false hall, ↓reduceIte]
          push Not at hall
          obtain ⟨i₀, hi₀, hne⟩ := hall
          refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩) ?_
          rw [hzero_out i₀ hi₀, pauliMatrix_zero, Matrix.one_apply]
          simp [hne]
      rw [hT, hout]
      split_ifs <;> simp
    rw [pauliCoeff_eq, pauliCoeff_eq, hpx, hsInner_tensorWithIdCompl_left,
      hsInner_tensorWithIdCompl_left, avgBlock_tensorWithIdCompl]
  · simp only [hx, ↓reduceIte]
    exact pauliCoeff_tensorWithIdCompl_eq_zero T (avgBlock T U) hx

/-- Squared Frobenius norm of `avgBlock T U` equals `2^{|T|} (1 - Inf_U[Tᶜ])`. -/
private lemma hsInner_avgBlock_self_re {n : ℕ} (T : Finset (Fin n))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (hsInner (avgBlock T U.1) (avgBlock T U.1)).re =
      (2 ^ T.card : ℝ) * (1 - influence U.1 Tᶜ) := by
  have h1 := frobeniusNorm_sq_div_eq_sum_pauliCoeff (tensorWithIdCompl T (avgBlock T U.1))
  simp_rw [pauliCoeff_tensorWithIdCompl_avgBlock] at h1
  have hsum : (∑ x : Fin n → Fin 4, ‖if pauliSupport x ⊆ T then pauliCoeff U.1 x else 0‖ ^ 2) =
      1 - influence U.1 Tᶜ := by
    rw [influence_compl_eq_one_sub, sub_sub_cancel]
    trans (∑ x : Fin n → Fin 4, if pauliSupport x ⊆ T then ‖pauliCoeff U.1 x‖ ^ 2 else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · exact (Finset.sum_filter (s := Finset.univ)
        (p := fun x : Fin n → Fin 4 => pauliSupport x ⊆ T)
        (f := fun x => ‖pauliCoeff U.1 x‖ ^ 2)).symm
  rw [hsum, frobeniusNorm_sq] at h1
  have hhs : hsInner (tensorWithIdCompl T (avgBlock T U.1)) (tensorWithIdCompl T (avgBlock T U.1)) =
      (2 ^ Tᶜ.card : ℂ) * hsInner (avgBlock T U.1) (avgBlock T U.1) := by
    rw [hsInner_tensorWithIdCompl_left, avgBlock_tensorWithIdCompl]
  rw [hhs, show (2 ^ Tᶜ.card : ℂ) = ((2 ^ Tᶜ.card : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul] at h1
  have hpow : (2 ^ n : ℝ) = (2 ^ Tᶜ.card : ℝ) * (2 ^ T.card : ℝ) := by
    rw [← pow_add, Finset.card_compl, Fintype.card_fin, Nat.sub_add_cancel
      (by simpa [Fintype.card_fin] using Finset.card_le_univ T)]
  have h2Tc : (0 : ℝ) < 2 ^ Tᶜ.card := by positivity
  rw [hpow, mul_div_mul_left _ _ h2Tc.ne'] at h1
  have h2T : (0 : ℝ) < 2 ^ T.card := by positivity
  exact ((div_eq_iff h2T.ne').mp h1).trans (mul_comm _ _)

/-- Operator-norm contraction of `avgBlock T U`: `‖avgBlock T U · v‖ ≤ ‖v‖` for unitary `U`. -/
private lemma norm_toEuclideanLin_avgBlock_le {n : ℕ} (T : Finset (Fin n))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (v : EuclideanSpace ℂ ({i : Fin n // i ∈ T} → Bool)) :
    ‖Matrix.toEuclideanLin (avgBlock T U.1) v‖ ≤ ‖v‖ := by
  let block (c : {i : Fin n // i ∉ T} → Bool) :
      Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ :=
    Matrix.of fun a b => U.1 ((qubitSplitEquiv T).symm (a, c)) ((qubitSplitEquiv T).symm (b, c))
  have hblock_le : ∀ c : {i : Fin n // i ∉ T} → Bool,
      ‖Matrix.toEuclideanLin (block c) v‖ ≤ ‖v‖ := by
    intro c
    let w : EuclideanSpace ℂ (Fin n → Bool) := WithLp.toLp 2 fun x =>
      if (qubitSplitEquiv T x).2 = c then v.ofLp (qubitSplitEquiv T x).1 else 0
    have hw_norm : ‖w‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      have heq := Fintype.sum_equiv (qubitSplitEquiv T)
        (fun x => ‖w.ofLp x‖ ^ 2)
        (fun p => if p.2 = c then ‖v.ofLp p.1‖ ^ 2 else 0) (by
          intro x
          change ‖if (qubitSplitEquiv T x).2 = c then v.ofLp (qubitSplitEquiv T x).1 else 0‖ ^ 2 = _
          split_ifs <;> simp)
      rw [heq, Fintype.sum_prod_type_right, Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    have hUw_norm : ‖Matrix.toEuclideanLin U.1 w‖ = ‖w‖ := by
      have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U.1).mp U.2 w
      exact h
    rw [← hw_norm, ← hUw_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ a : {i : Fin n // i ∈ T} → Bool,
        (Matrix.toEuclideanLin (block c) v).ofLp a =
          (Matrix.toEuclideanLin U.1 w).ofLp ((qubitSplitEquiv T).symm (a, c)) := by
      intro a
      change (block c *ᵥ v.ofLp) a = (U.1 *ᵥ w.ofLp) ((qubitSplitEquiv T).symm (a, c))
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      have heq := Fintype.sum_equiv (qubitSplitEquiv T)
        (fun x : Fin n → Bool => U.1 ((qubitSplitEquiv T).symm (a, c)) x * w.ofLp x)
        (fun p => if p.2 = c then
          U.1 ((qubitSplitEquiv T).symm (a, c)) ((qubitSplitEquiv T).symm p) * v.ofLp p.1 else 0)
        (by
          intro x
          change U.1 ((qubitSplitEquiv T).symm (a, c)) x *
            (if (qubitSplitEquiv T x).2 = c then v.ofLp (qubitSplitEquiv T x).1 else 0) = _
          split_ifs with h
          · simp [Equiv.symm_apply_apply]
          · simp)
      rw [heq, Fintype.sum_prod_type_right, Finset.sum_eq_single c]
      · simp [block]
      · intro c' _ hc'; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    simp_rw [hcoord]
    let emb : ({i : Fin n // i ∈ T} → Bool) ↪ (Fin n → Bool) :=
      ⟨fun a => (qubitSplitEquiv T).symm (a, c), fun a₁ a₂ h => by
        have := congrArg (qubitSplitEquiv T) h
        simpa using congrArg Prod.fst this⟩
    have hmap_sum : (∑ a : {i : Fin n // i ∈ T} → Bool,
          ‖(Matrix.toEuclideanLin U.1 w).ofLp (emb a)‖ ^ 2) =
        ∑ x ∈ Finset.univ.map emb, ‖(Matrix.toEuclideanLin U.1 w).ofLp x‖ ^ 2 :=
      (Finset.sum_map Finset.univ emb (fun x => ‖(Matrix.toEuclideanLin U.1 w).ofLp x‖ ^ 2)).symm
    have hsub_le : (∑ x ∈ Finset.univ.map emb, ‖(Matrix.toEuclideanLin U.1 w).ofLp x‖ ^ 2) ≤
        ∑ x : Fin n → Bool, ‖(Matrix.toEuclideanLin U.1 w).ofLp x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    exact hmap_sum.le.trans hsub_le
  have havg_eq : avgBlock T U.1 =
      ((2 ^ Tᶜ.card : ℂ)⁻¹) • ∑ c : {i : Fin n // i ∉ T} → Bool, block c := by
    ext a b
    simp [avgBlock, block, Matrix.sum_apply]
  rw [havg_eq, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, norm_smul]
  have h2pos : (0 : ℝ) < 2 ^ Tᶜ.card := by positivity
  have hnorm_inv : ‖((2 ^ Tᶜ.card : ℂ)⁻¹)‖ = (2 ^ Tᶜ.card : ℝ)⁻¹ := by
    rw [norm_inv, show (2 ^ Tᶜ.card : ℂ) = ((2 ^ Tᶜ.card : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h2pos.le]
  rw [hnorm_inv]
  have htri : ‖∑ c : {i : Fin n // i ∉ T} → Bool, Matrix.toEuclideanLin (block c) v‖ ≤
      (2 ^ Tᶜ.card : ℝ) * ‖v‖ := by
    calc ‖∑ c : {i : Fin n // i ∉ T} → Bool, Matrix.toEuclideanLin (block c) v‖
        ≤ ∑ c : {i : Fin n // i ∉ T} → Bool, ‖Matrix.toEuclideanLin (block c) v‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _c : {i : Fin n // i ∉ T} → Bool, ‖v‖ :=
            Finset.sum_le_sum fun c _ => hblock_le c
      _ = (Fintype.card ({i : Fin n // i ∉ T} → Bool) : ℝ) * ‖v‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 ^ Tᶜ.card : ℝ) * ‖v‖ := by
            have hc : Fintype.card {i : Fin n // i ∉ T} = Tᶜ.card := by
              rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl]
            simp [hc]
  calc (2 ^ Tᶜ.card : ℝ)⁻¹ * ‖∑ c, Matrix.toEuclideanLin (block c) v‖
      ≤ (2 ^ Tᶜ.card : ℝ)⁻¹ * ((2 ^ Tᶜ.card : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr h2pos.le)
    _ = ‖v‖ := inv_mul_cancel_left₀ h2pos.ne' _

/-- For any contraction `A` (`∀ v, ‖A v‖ ≤ ‖v‖`), `‖A‖_F² ≤ ‖A‖_tr`. -/
private lemma hsInner_self_re_le_traceNorm_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : ∀ v : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin A v‖ ≤ ‖v‖) :
    (hsInner A A).re ≤ A.traceNorm := by
  let H : Matrix ι ι ℂ := CFC.sqrt (Aᴴ * A)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hHH : H * H = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have heig_le_one : ∀ j : ι, hH_herm.eigenvalues j ≤ 1 := by
    intro j
    let v : EuclideanSpace ℂ ι := hH_herm.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hH_herm.eigenvectorBasis.orthonormal.1 j
    have hHv : Matrix.toEuclideanLin H v = (hH_herm.eigenvalues j : ℂ) • v := by
      have h := hH_herm.mulVec_eigenvectorBasis j
      ext k
      simpa [v] using congrFun h k
    have hnorm_Av : ‖Matrix.toEuclideanLin A v‖ ^ 2 = (hH_herm.eigenvalues j) ^ 2 := by
      have hinner : (inner ℂ (Matrix.toEuclideanLin A v) (Matrix.toEuclideanLin A v)).re =
          (inner ℂ v (Matrix.toEuclideanLin (Aᴴ * A) v)).re := by
        have he : Matrix.toEuclideanLin (Aᴴ * A) =
            (LinearMap.adjoint (Matrix.toEuclideanLin A)).comp (Matrix.toEuclideanLin A) := by
          change Matrix.toLpLin 2 2 (Aᴴ * A) = _
          rw [Matrix.toLpLin_mul_same]
          exact congrArg (fun L => L.comp (Matrix.toEuclideanLin A))
            (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)
        rw [he, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 =
          (inner ℂ (Matrix.toEuclideanLin A v) (Matrix.toEuclideanLin A v)).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖Matrix.toEuclideanLin A v‖ ^ 2 = (((‖Matrix.toEuclideanLin A v‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hsq, hinner, ← hHH]
      have hHHv : Matrix.toEuclideanLin (H * H) v =
          ((hH_herm.eigenvalues j : ℂ) * (hH_herm.eigenvalues j : ℂ)) • v := by
        change Matrix.toLpLin 2 2 (H * H) v = _
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        change Matrix.toEuclideanLin H (Matrix.toEuclideanLin H v) = _
        rw [hHv, map_smul, hHv, smul_smul]
      rw [hHHv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
      simp [sq]
    have hle1 : (hH_herm.eigenvalues j) ^ 2 ≤ 1 := by
      rw [← hnorm_Av]
      have := hA v
      rw [hv_norm] at this
      nlinarith [norm_nonneg (Matrix.toEuclideanLin A v)]
    nlinarith
  have heig_nonneg : ∀ j : ι, 0 ≤ hH_herm.eigenvalues j := hH_psd.eigenvalues_nonneg
  have htr_H : A.traceNorm = ∑ j : ι, hH_herm.eigenvalues j := by
    change H.trace.re = _
    rw [hH_herm.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have htr_HH : (hsInner A A).re = ∑ j : ι, (hH_herm.eigenvalues j) ^ 2 := by
    rw [hsInner_eq_trace, ← hHH]
    have hspec : H = (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) *
        (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ :=
      hH_herm.spectral_theorem
    let U : Matrix ι ι ℂ := hH_herm.eigenvectorUnitary
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH_herm.eigenvectorUnitary.2
    let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues)
    have hHH_eq : (H * H).trace = (D * D).trace := by
      conv_lhs => rw [hspec]
      calc (U * D * Uᴴ * (U * D * Uᴴ)).trace
          = (U * D * (Uᴴ * U) * D * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (D * D) * Uᴴ).trace := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * U * (D * D)).trace := by
              rw [Matrix.trace_mul_comm (U * (D * D)) Uᴴ, Matrix.mul_assoc]
        _ = (D * D).trace := by rw [hUU, Matrix.one_mul]
    rw [hHH_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  rw [htr_HH, htr_H]
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := heig_nonneg j
  have h1 := heig_le_one j
  nlinarith

/-- **Lemma `lemma:far from k-juntas`** (`main.tex:376-379`, Wang 2011): if a unitary `U` is
`ε`-far from every quantum `k`-junta (`0 ≤ ε`), then for every `T ⊆ [n]` of size `|T| ≤ k`,
`Inf_U[Tᶜ] > ε² / 2` (in fact `Inf_U[Tᶜ] > ε²`). -/
theorem lemma_far_from_k_juntas {n k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hfar : IsFarFromQuantumKJunta k ε U)
    {T : Finset (Fin n)} (hT : T.card ≤ k) :
    ε ^ 2 / 2 < influence U.1 Tᶜ := by
  obtain ⟨VT, hVT_unit, hVT_polar⟩ := Matrix.exists_unitary_polar (avgBlock T U.1)
  have htr_eq := Matrix.trace_conjTranspose_mul_eq_traceNorm_of_polar (avgBlock T U.1) VT
    hVT_unit hVT_polar
  let Vmat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := tensorWithIdCompl T VT
  have hV_unit : Vmat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    tensorWithIdCompl_mem_unitaryGroup T hVT_unit
  let V : Matrix.unitaryGroup (Fin n → Bool) ℂ := ⟨Vmat, hV_unit⟩
  have hV_junta : IsQuantumKJunta k V :=
    isQuantumKJunta_iff.mpr ⟨T, hT, isQuantumJuntaOn_iff.mpr ⟨⟨VT, hVT_unit⟩, rfl⟩⟩
  have hdist_gt : ε < operatorDist U.1 V.1 := isFarFromQuantumKJunta_iff.mp hfar V hV_junta
  have hinner : hsInner V.1 U.1 = (2 ^ Tᶜ.card : ℂ) * ((avgBlock T U.1).traceNorm : ℂ) := by
    change hsInner (tensorWithIdCompl T VT) U.1 = _
    rw [hsInner_tensorWithIdCompl_left, hsInner_eq_trace, htr_eq]
  have htr_nonneg : 0 ≤ (avgBlock T U.1).traceNorm :=
    (hsInner_self_re_nonneg (avgBlock T U.1)).trans
      (hsInner_self_re_le_traceNorm_of_contraction (avgBlock T U.1)
        (norm_toEuclideanLin_avgBlock_le T U))
  have hnorm_eq : ‖hsInner U.1 V.1‖ / (Fintype.card (Fin n → Bool) : ℝ) =
      (avgBlock T U.1).traceNorm / (2 ^ T.card : ℝ) := by
    rw [← hsInner_conj_symm V.1 U.1, Complex.star_def, Complex.norm_conj, hinner, norm_mul]
    have h2Tc : (0 : ℝ) < 2 ^ Tᶜ.card := by positivity
    rw [show ‖(2 ^ Tᶜ.card : ℂ)‖ = (2 ^ Tᶜ.card : ℝ) by
        rw [show (2 ^ Tᶜ.card : ℂ) = ((2 ^ Tᶜ.card : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h2Tc.le],
      Complex.norm_real, Real.norm_of_nonneg htr_nonneg]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ Tᶜ.card : ℝ) * (2 ^ T.card : ℝ) := by
      have h1 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      rw [h1, ← pow_add, Finset.card_compl, Fintype.card_fin, Nat.sub_add_cancel
        (by simpa [Fintype.card_fin] using Finset.card_le_univ T)]
      push_cast; rfl
    rw [hcard, mul_div_mul_left _ _ h2Tc.ne']
  have htr_ge : 1 - influence U.1 Tᶜ ≤ (avgBlock T U.1).traceNorm / (2 ^ T.card : ℝ) := by
    have h1 := hsInner_self_re_le_traceNorm_of_contraction (avgBlock T U.1)
      (norm_toEuclideanLin_avgBlock_le T U)
    rw [hsInner_avgBlock_self_re T U] at h1
    have h2T : (0 : ℝ) < 2 ^ T.card := by positivity
    exact (le_div_iff₀ h2T).mpr (by linarith)
  have hdist_sq_le : operatorDist U.1 V.1 ^ 2 ≤ influence U.1 Tᶜ := by
    rw [operatorDist_eq_sqrt_one_sub_norm_hsInner, hnorm_eq]
    have hle : 1 - (avgBlock T U.1).traceNorm / (2 ^ T.card : ℝ) ≤ influence U.1 Tᶜ := by linarith
    by_cases hnn : 0 ≤ 1 - (avgBlock T U.1).traceNorm / (2 ^ T.card : ℝ)
    · rwa [Real.sq_sqrt hnn]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn), zero_pow two_ne_zero]
      exact influence_nonneg U.1 Tᶜ
  have hε_sq_lt : ε ^ 2 < operatorDist U.1 V.1 ^ 2 := by
    nlinarith [operatorDist_nonneg U.1 V.1]
  have hε_sq_nonneg : 0 ≤ ε ^ 2 := sq_nonneg ε
  linarith

end Papers.arxiv_2411_02244
