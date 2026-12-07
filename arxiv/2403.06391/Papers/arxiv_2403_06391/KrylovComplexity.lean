module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.KrylovLanczos
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Krylov Moments, Lanczos Coefficients, and Krylov Complexity

Formalizes the second half of `\label{sec:set}` of Ryu Sasaki, *Towards verifications of Krylov
complexity* (`arXiv:2403.06391v2`): moments `\mu_m` (`\eqref{mu2mdef}`), explicit Lanczos
coefficient identities `\eqref{b123}` and scaling `\eqref{scaling}`, the
scaling obstruction for the Hankel determinant formula, the tridiagonal
Jacobi moment-to-Lanczos recursion, the Heisenberg operator expansion
`\eqref{Heisensol}`, and Krylov complexity `K(\mathcal{H}, \eta; t)`.

## Main declarations

- `krylovMoment`, `krylovMoment_odd_eq_zero`, `krylovMoment_zero`: Krylov moments `\mu_m`.
- `lanczosB_one_sq`, `lanczosB_two_sq`, `lanczosB_three_sq`, `lanczosB_smul`: Lanczos
  coefficient identities and homogeneous scaling.
- `momentHankel`, `parker_hankel_scaling_obstruction`, `exists_not_parker_hankel_two`:
  scaling obstruction and `3 × 3` counterexample.
- `lanczosJacobi`, `krylovMoment_even_eq_jacobiPow`, `krylovMoment_succ_even_eq_jacobiPow_add`:
  Jacobi matrix representation of the Viswanath–Müller recursion.
- `heisenbergOp`, `heisenberg_conj_hasSum_liouvillePow`, `heisenbergOp_eq_tsum_liouvillePow`,
  `krylovPhi`, `tsum_krylovPhi_sq_eq_one`, `krylovComplexity`: Heisenberg operator evolution,
  Parseval normalization, and Krylov complexity.

## Source correspondence

- `main.tex` `\label{sec:set}` (`main.tex:350-425`), equations
  `\eqref{mu2mdef}`--`\eqref{Heisensol}`
  (`arXiv:2403.06391v2`).

## Formalization Notes

None.
-/

noncomputable section

open Complex Finset Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section MomentsAndScaling

variable {N : ℕ}

private lemma frobenius_inner_smul_right (r : ℂ) (A B : OpMat N) :
    ⟪A, r • B⟫_ℂ = r * ⟪A, B⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

private lemma frobenius_inner_smul_left (r : ℂ) (A B : OpMat N) :
    ⟪r • A, B⟫_ℂ = starRingEnd ℂ r * ⟪A, B⟫_ℂ :=
  Matrix.frobenius_inner_smul_left r A B

/-- Krylov moment `\mu_m = (\mathcal{O}_0, \mathcal{L}^m \mathcal{O}_0)` (`\eqref{mu2mdef}`). -/
def krylovMoment (H η : OpMat N) (m : ℕ) : ℝ :=
  (⟪lanczosO H η 0, liouvillePow H m (lanczosO H η 0)⟫_ℂ).re

lemma krylovMoment_def (H η : OpMat N) (m : ℕ) :
    krylovMoment H η m = (⟪lanczosO H η 0, liouvillePow H m (lanczosO H η 0)⟫_ℂ).re := by
  rfl

/-- Iterated Liouville action preserves Hermitian parity: `(ℒ^k V)ᴴ = (-1)^k Vᴴ` when `H` is
Hermitian. -/
theorem liouvillePow_conjTranspose {H : OpMat N} (hH : H.IsHermitian) (k : ℕ) (V : OpMat N) :
    (liouvillePow H k V)ᴴ = (-1 : ℂ) ^ k • liouvillePow H k Vᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [liouvillePow_succ, conjTranspose_liouville hH, ih, ← liouvilleLM_apply, map_smul,
        liouvilleLM_apply, ← liouvillePow_succ, ← neg_one_smul ℂ, smul_smul, pow_succ']

/-- Odd moments vanish in the Hilbert–Schmidt inner product for Hermitian `H` and `η`. -/
theorem inner_lanczosO_zero_liouvillePow_odd_eq_zero {H η : OpMat N} (hH : H.IsHermitian)
    (hη : η.IsHermitian) (k : ℕ) :
    ⟪lanczosO H η 0, liouvillePow H (2 * k + 1) (lanczosO H η 0)⟫_ℂ = 0 := by
  have hk_add : 2 * k + 1 = k + (k + 1) := by omega
  rw [hk_add, liouvillePow_add, inner_liouvillePow_right hH, liouvillePow_succ]
  have hO0 : (lanczosO H η 0)ᴴ = lanczosO H η 0 := by
    simpa using (lanczosO_conjTranspose hH hη 0).1
  have hparity : (liouvillePow H k (lanczosO H η 0))ᴴ = liouvillePow H k (lanczosO H η 0) ∨
      (liouvillePow H k (lanczosO H η 0))ᴴ = -liouvillePow H k (lanczosO H η 0) := by
    have hpow := liouvillePow_conjTranspose hH k (lanczosO H η 0)
    rw [hO0] at hpow
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      have h1 : (-1 : ℂ) ^ (m + m) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      simpa [h1] using hpow
    · right
      have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      simpa [h1] using hpow
  exact inner_liouville_self_eq_zero hH hparity

/-- Odd Krylov moments vanish: `\mu_{2k+1} = 0` when `H` and `η` are Hermitian. -/
theorem krylovMoment_odd_eq_zero {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (k : ℕ) : krylovMoment H η (2 * k + 1) = 0 := by
  rw [krylovMoment_def, inner_lanczosO_zero_liouvillePow_odd_eq_zero hH hη k, Complex.zero_re]

/-- Even moments equal squared Frobenius norms: `\mu_{2k} = ‖ℒ^k \mathcal{O}_0‖^2`. -/
theorem krylovMoment_two_mul {H : OpMat N} (hH : H.IsHermitian) (η : OpMat N) (k : ℕ) :
    krylovMoment H η (2 * k) = ‖liouvillePow H k (lanczosO H η 0)‖ ^ 2 := by
  rw [krylovMoment_def, two_mul, liouvillePow_add, inner_liouvillePow_right hH]
  have hnorm : ⟪liouvillePow H k (lanczosO H η 0), liouvillePow H k (lanczosO H η 0)⟫_ℂ =
      ((‖liouvillePow H k (lanczosO H η 0)‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.coe_algebraMap]
  rw [hnorm, Complex.ofReal_re]

/-- Even Krylov moments are nonnegative when `H` is Hermitian. -/
theorem krylovMoment_even_nonneg {H : OpMat N} (hH : H.IsHermitian) (η : OpMat N) (k : ℕ) :
    0 ≤ krylovMoment H η (2 * k) := by
  rw [krylovMoment_two_mul hH]
  exact sq_nonneg _

/-- For Hermitian `H` and `η`, `(O_0, ℒ^m O_0)` is real and equals `(krylovMoment H η m : ℂ)`. -/
theorem inner_lanczosO_zero_liouvillePow_eq_coe {H η : OpMat N} (hH : H.IsHermitian)
    (hη : η.IsHermitian) (m : ℕ) :
    ⟪lanczosO H η 0, liouvillePow H m (lanczosO H η 0)⟫_ℂ = (krylovMoment H η m : ℂ) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, krylovMoment_two_mul hH, two_mul, liouvillePow_add, inner_liouvillePow_right hH]
    simp [Complex.coe_algebraMap]
  · rw [inner_lanczosO_zero_liouvillePow_odd_eq_zero hH hη k, krylovMoment_odd_eq_zero hH hη k,
      Complex.ofReal_zero]

private lemma inner_liouvillePow_pair {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (a b : ℕ) :
    ⟪liouvillePow H a (lanczosO H η 0), liouvillePow H b (lanczosO H η 0)⟫_ℂ =
      (krylovMoment H η (a + b) : ℂ) := by
  rw [← inner_liouvillePow_right hH a, ← liouvillePow_add,
    inner_lanczosO_zero_liouvillePow_eq_coe hH hη]

/-- Zeroth moment `\mu_0 = 1` whenever `η ≠ 0` (`\eqref{mu2mdef}`). -/
theorem krylovMoment_zero {H η : OpMat N} (hη0 : η ≠ 0) : krylovMoment H η 0 = 1 := by
  rw [krylovMoment_def, liouvillePow_zero, lanczosO_zero, frobenius_inner_smul_left,
    frobenius_inner_smul_right, Complex.conj_ofReal]
  have hnorm : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη0
  have hinner : ⟪η, η⟫_ℂ = (‖η‖ ^ 2 : ℂ) := by simp [Complex.coe_algebraMap]
  rw [hinner]
  have h1 : ((‖η‖⁻¹ : ℝ) : ℂ) * (((‖η‖⁻¹ : ℝ) : ℂ) * (‖η‖ ^ 2 : ℂ)) = 1 := by
    norm_cast
    field_simp [hnorm]
  rw [h1, Complex.one_re]

/-- Moment normalization formula `\mu_m = (η, ℒ^m η) / ‖η‖^2` (`\eqref{mum1}`). -/
theorem krylovMoment_eq_div_normSq (H η : OpMat N) (m : ℕ) :
    krylovMoment H η m = (⟪η, liouvillePow H m η⟫_ℂ).re / ‖η‖ ^ 2 := by
  by_cases hη0 : η = 0
  · subst hη0; simp [krylovMoment_def, lanczosO_zero]
  · rw [krylovMoment_def, lanczosO_zero, liouvillePow_smul, frobenius_inner_smul_left,
      frobenius_inner_smul_right, Complex.conj_ofReal]
    have hmul : ((‖η‖⁻¹ : ℝ) : ℂ) * (((‖η‖⁻¹ : ℝ) : ℂ) * ⟪η, liouvillePow H m η⟫_ℂ) =
        (((‖η‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪η, liouvillePow H m η⟫_ℂ := by
      push_cast
      ring
    rw [hmul, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- Explicit expression `b_1^2 = \mu_2` (`\eqref{b123}`). -/
theorem lanczosB_one_sq {H : OpMat N} (hH : H.IsHermitian) (η : OpMat N) :
    lanczosB H η 1 ^ 2 = krylovMoment H η 2 := by
  rw [lanczosB_succ, lanczosW_zero,
    show liouville H (lanczosO H η 0) = liouvillePow H 1 (lanczosO H η 0) by simp,
    ← krylovMoment_two_mul hH η 1]

private lemma ne_zero_of_lanczosB_one {H η : OpMat N} (hb1 : lanczosB H η 1 ≠ 0) : η ≠ 0 := by
  intro h0
  apply hb1
  rw [lanczosB_succ, lanczosW_zero, lanczosO_zero, h0, norm_zero, _root_.inv_zero,
    Complex.ofReal_zero, zero_smul, liouville_def, mul_zero, zero_mul, sub_zero, norm_zero]

/-- Explicit expression `b_2^2 = \mu_4 / \mu_2 - \mu_2` (`\eqref{b123}`). -/
theorem lanczosB_two_sq {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hb1 : lanczosB H η 1 ≠ 0) :
    lanczosB H η 2 ^ 2 = krylovMoment H η 4 / krylovMoment H η 2 - krylovMoment H η 2 := by
  have hη0 : η ≠ 0 := ne_zero_of_lanczosB_one hb1
  have hO1 : lanczosO H η 1 =
      (((lanczosB H η 1)⁻¹ : ℝ) : ℂ) • liouvillePow H 1 (lanczosO H η 0) := by
    rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb1, lanczosW_zero,
      liouvillePow_succ, liouvillePow_zero]
  have hW1 : lanczosW H η 1 =
      (((lanczosB H η 1)⁻¹ : ℝ) : ℂ) • liouvillePow H 2 (lanczosO H η 0) -
        (lanczosB H η 1 : ℂ) • lanczosO H η 0 := by
    rw [lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb1, hO1, ← liouvilleLM_apply,
      map_smul, liouvilleLM_apply, ← liouvillePow_succ]
  have hW1_norm : (lanczosB H η 2 ^ 2 : ℂ) = ⟪lanczosW H η 1, lanczosW H η 1⟫_ℂ := by
    rw [lanczosB_succ]
    simp [Complex.coe_algebraMap]
  rw [hW1] at hW1_norm
  simp only [inner_sub_left, inner_sub_right, frobenius_inner_smul_left,
    frobenius_inner_smul_right, Complex.conj_ofReal] at hW1_norm
  have h00 : ⟪lanczosO H η 0, lanczosO H η 0⟫_ℂ = 1 := by
    have := inner_lanczosO_zero_liouvillePow_eq_coe hH hη 0
    rw [liouvillePow_zero, krylovMoment_zero hη0, Complex.ofReal_one] at this
    exact this
  rw [inner_liouvillePow_pair hH hη 2 2,
    show ⟪liouvillePow H 2 (lanczosO H η 0), lanczosO H η 0⟫_ℂ =
        ⟪liouvillePow H 2 (lanczosO H η 0), liouvillePow H 0 (lanczosO H η 0)⟫_ℂ by
      rw [liouvillePow_zero],
    inner_liouvillePow_pair hH hη 2 0,
    inner_lanczosO_zero_liouvillePow_eq_coe hH hη 2, h00] at hW1_norm
  norm_cast at hW1_norm
  rw [hW1_norm, ← lanczosB_one_sq hH η]
  field_simp [hb1]
  ring

/-- Explicit expression for `b_3^2` in terms of `\mu_2, \mu_4, \mu_6` (`\eqref{b123}`). -/
theorem lanczosB_three_sq {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hb1 : lanczosB H η 1 ≠ 0) (hb2 : lanczosB H η 2 ≠ 0) :
    lanczosB H η 3 ^ 2 =
      krylovMoment H η 2 *
          (krylovMoment H η 6 - 2 * krylovMoment H η 2 * krylovMoment H η 4 +
            krylovMoment H η 2 ^ 3) /
          (krylovMoment H η 2 * (krylovMoment H η 4 - krylovMoment H η 2 ^ 2)) -
        krylovMoment H η 4 / krylovMoment H η 2 + krylovMoment H η 2 := by
  have hη0 : η ≠ 0 := ne_zero_of_lanczosB_one hb1
  have hmu2_ne : krylovMoment H η 2 ≠ 0 := by
    rw [← lanczosB_one_sq hH]
    exact pow_ne_zero 2 hb1
  have hb2sq_eq : lanczosB H η 2 ^ 2 =
      (krylovMoment H η 4 - krylovMoment H η 2 ^ 2) / krylovMoment H η 2 := by
    rw [lanczosB_two_sq hH hη hb1]
    field_simp [hmu2_ne]
  have hmu_denom : krylovMoment H η 4 - krylovMoment H η 2 ^ 2 ≠ 0 := by
    intro h0
    apply hb2
    have hsq : lanczosB H η 2 ^ 2 = 0 := by rw [hb2sq_eq, h0, zero_div]
    exact sq_eq_zero_iff.mp hsq
  have hk2 : ∀ j < 2, lanczosB H η (j + 1) ≠ 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  have horth2 := lanczosO_orthonormal hH hη hη0 2 hk2
  have hO1 : lanczosO H η 1 =
      (((lanczosB H η 1)⁻¹ : ℝ) : ℂ) • liouvillePow H 1 (lanczosO H η 0) := by
    rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb1, lanczosW_zero,
      liouvillePow_succ, liouvillePow_zero]
  have hO2 : lanczosO H η 2 =
      (((lanczosB H η 2)⁻¹ : ℝ) : ℂ) •
        ((((lanczosB H η 1)⁻¹ : ℝ) : ℂ) • liouvillePow H 2 (lanczosO H η 0) -
          (lanczosB H η 1 : ℂ) • lanczosO H η 0) := by
    rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb2,
      lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb1, hO1,
      ← liouvilleLM_apply, map_smul, liouvilleLM_apply, ← liouvillePow_succ]
  have hLO2 : liouville H (lanczosO H η 2) =
      (((lanczosB H η 2)⁻¹ : ℝ) : ℂ) •
        ((((lanczosB H η 1)⁻¹ : ℝ) : ℂ) • liouvillePow H 3 (lanczosO H η 0) -
          (lanczosB H η 1 : ℂ) • liouvillePow H 1 (lanczosO H η 0)) := by
    rw [hO2, ← liouvilleLM_apply, map_smul, map_sub, map_smul, map_smul, liouvilleLM_apply,
      ← liouvillePow_succ,
      show (liouvilleLM H) (lanczosO H η 0) = liouvillePow H 1 (lanczosO H η 0) by simp]
  have hW2 : lanczosW H η 2 =
      liouville H (lanczosO H η 2) - (lanczosB H η 2 : ℂ) • lanczosO H η 1 := by
    rw [lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb2]
  have hO1W2 : ⟪lanczosO H η 1, lanczosW H η 2⟫_ℂ = 0 := by
    by_cases hb3 : lanczosB H η 3 = 0
    · have hW0 : lanczosW H η 2 = 0 := by
        rw [← norm_eq_zero, ← lanczosB_succ]
        exact hb3
      rw [hW0, inner_zero_right]
    · have hk3 : ∀ j < 3, lanczosB H η (j + 1) ≠ 0 := by
        intro j hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption
      have horth3 := lanczosO_orthonormal hH hη hη0 3 hk3
      have hW2eq : lanczosW H η 2 = (lanczosB H η 3 : ℂ) • lanczosO H η 3 := by
        rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hb3, smul_smul]
        norm_cast
        simp [mul_inv_cancel₀ hb3]
      rw [hW2eq, frobenius_inner_smul_right, horth3 1 (by omega) 3 le_rfl]
      simp
  have hLO2_eq : liouville H (lanczosO H η 2) =
      lanczosW H η 2 + (lanczosB H η 2 : ℂ) • lanczosO H η 1 := by
    rw [hW2]; abel
  have hLO2_norm : ⟪liouville H (lanczosO H η 2), liouville H (lanczosO H η 2)⟫_ℂ =
      ((lanczosB H η 3 ^ 2 + lanczosB H η 2 ^ 2 : ℝ) : ℂ) := by
    rw [hLO2_eq, inner_add_left, inner_add_right, inner_add_right,
      frobenius_inner_smul_left, frobenius_inner_smul_right,
      frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal]
    have hO1W2' : ⟪lanczosW H η 2, lanczosO H η 1⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hO1W2, map_zero]
    have hO11 : ⟪lanczosO H η 1, lanczosO H η 1⟫_ℂ = 1 := by
      simpa using horth2 1 (by omega) 1 (by omega)
    have hW22 : ⟪lanczosW H η 2, lanczosW H η 2⟫_ℂ = (lanczosB H η 3 ^ 2 : ℂ) := by
      rw [lanczosB_succ]
      simp [Complex.coe_algebraMap]
    rw [hW22, hO1W2, hO1W2', hO11]
    push_cast
    ring
  have hLO2_rhs : ⟪liouville H (lanczosO H η 2), liouville H (lanczosO H η 2)⟫_ℂ =
      ((krylovMoment H η 6 - 2 * krylovMoment H η 2 * krylovMoment H η 4 +
        krylovMoment H η 2 ^ 3) /
        (krylovMoment H η 2 * lanczosB H η 2 ^ 2) : ℂ) := by
    rw [hLO2, frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal]
    simp only [inner_sub_left, inner_sub_right, frobenius_inner_smul_left,
      frobenius_inner_smul_right, Complex.conj_ofReal]
    rw [inner_liouvillePow_pair hH hη 3 3, inner_liouvillePow_pair hH hη 3 1,
      inner_liouvillePow_pair hH hη 1 3, inner_liouvillePow_pair hH hη 1 1]
    push_cast
    have hb1c : (lanczosB H η 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb1
    have hb2c : (lanczosB H η 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb2
    have hmu2c : (lanczosB H η 1 : ℂ) ^ 2 = (krylovMoment H η 2 : ℂ) := by
      norm_cast; exact lanczosB_one_sq hH η
    rw [← hmu2c]
    field_simp [hb1c, hb2c]
    ring
  rw [hLO2_norm] at hLO2_rhs
  norm_cast at hLO2_rhs
  have hb3_eq : lanczosB H η 3 ^ 2 =
      (krylovMoment H η 6 - 2 * krylovMoment H η 2 * krylovMoment H η 4 +
        krylovMoment H η 2 ^ 3) / (krylovMoment H η 2 * lanczosB H η 2 ^ 2) -
        lanczosB H η 2 ^ 2 := by
    linarith
  rw [hb3_eq, hb2sq_eq]
  field_simp [hmu2_ne, hmu_denom]
  ring

/-- Homogeneous scaling of iterated Liouville action: `ℒ_{cH}^m V = c^m ℒ_H^m V`. -/
theorem liouvillePow_smul_ham (c : ℂ) (H : OpMat N) (m : ℕ) (V : OpMat N) :
    liouvillePow (c • H) m V = c ^ m • liouvillePow H m V := by
  have hL : ∀ W : OpMat N, liouville (c • H) W = c • liouville H W := by
    intro W
    rw [liouville_def, liouville_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [liouvillePow_succ, ih, liouvillePow_succ, ← liouvilleLM_apply, map_smul,
        liouvilleLM_apply, hL, smul_smul, ← pow_succ]

/-- Moment scaling under `H ↦ λ H`: `\mu_m(λ H) = λ^m \mu_m(H)` (`\eqref{scaling}`). -/
theorem krylovMoment_smul (lam : ℝ) (H η : OpMat N) (m : ℕ) :
    krylovMoment ((lam : ℂ) • H) η m = lam ^ m * krylovMoment H η m := by
  rw [krylovMoment_def, krylovMoment_def]
  have hO0 : lanczosO ((lam : ℂ) • H) η 0 = lanczosO H η 0 := by
    rw [lanczosO_zero, lanczosO_zero]
  rw [hO0, liouvillePow_smul_ham, frobenius_inner_smul_right]
  norm_cast
  rw [Complex.re_ofReal_mul]

/-- Positive scaling invariance of the Lanczos triple `(O_n, W_n, b_{n+1})` (`\eqref{scaling}`). -/
theorem lanczosState_smul {lam : ℝ} (hlam : 0 < lam) (H η : OpMat N) (n : ℕ) :
    lanczosO ((lam : ℂ) • H) η n = lanczosO H η n ∧
      lanczosW ((lam : ℂ) • H) η n = (lam : ℂ) • lanczosW H η n ∧
      lanczosB ((lam : ℂ) • H) η (n + 1) = lam * lanczosB H η (n + 1) := by
  have hLsmul : ∀ V : OpMat N, liouville ((lam : ℂ) • H) V = (lam : ℂ) • liouville H V := by
    intro V
    rw [liouville_def, liouville_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  induction n with
  | zero =>
      have hO : lanczosO ((lam : ℂ) • H) η 0 = lanczosO H η 0 := by
        rw [lanczosO_zero, lanczosO_zero]
      have hW : lanczosW ((lam : ℂ) • H) η 0 = (lam : ℂ) • lanczosW H η 0 := by
        rw [lanczosW_zero, lanczosW_zero, hO, hLsmul]
      have hB : lanczosB ((lam : ℂ) • H) η 1 = lam * lanczosB H η 1 := by
        rw [lanczosB_succ, lanczosB_succ, hW, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hlam)]
      exact ⟨hO, hW, hB⟩
  | succ k ih =>
      rcases ih with ⟨ihO, ihW, ihB⟩
      have hO : lanczosO ((lam : ℂ) • H) η (k + 1) = lanczosO H η (k + 1) := by
        by_cases hbk : lanczosB H η (k + 1) = 0
        · have hbk' : lanczosB ((lam : ℂ) • H) η (k + 1) = 0 := by rw [ihB, hbk, mul_zero]
          rw [lanczosO_succ, lanczosO_succ, hbk, hbk']
          simp
        · have hbk' : lanczosB ((lam : ℂ) • H) η (k + 1) ≠ 0 := by
            rw [ihB]; exact mul_ne_zero (ne_of_gt hlam) hbk
          rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk',
            lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk,
            ihB, ihW, smul_smul]
          congr 1
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hlam)]
      have hW : lanczosW ((lam : ℂ) • H) η (k + 1) = (lam : ℂ) • lanczosW H η (k + 1) := by
        by_cases hbk : lanczosB H η (k + 1) = 0
        · have hbk' : lanczosB ((lam : ℂ) • H) η (k + 1) = 0 := by rw [ihB, hbk, mul_zero]
          rw [lanczosW_succ, lanczosW_succ, hbk, hbk']
          simp
        · have hbk' : lanczosB ((lam : ℂ) • H) η (k + 1) ≠ 0 := by
            rw [ihB]; exact mul_ne_zero (ne_of_gt hlam) hbk
          rw [lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk',
            lanczosW_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk,
            hO, hLsmul, ihB, ihO, Complex.ofReal_mul, ← smul_smul, smul_sub]
      have hB : lanczosB ((lam : ℂ) • H) η (k + 2) = lam * lanczosB H η (k + 2) := by
        rw [lanczosB_succ, lanczosB_succ, hW, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hlam)]
      exact ⟨hO, hW, hB⟩

/-- Lanczos coefficient scaling under `H ↦ λ H` for `λ > 0`: `b_n(λ H) = λ b_n(H)`
(`\eqref{scaling}`). -/
theorem lanczosB_smul {lam : ℝ} (hlam : 0 < lam) (H η : OpMat N) (n : ℕ) :
    lanczosB ((lam : ℂ) • H) η n = lam * lanczosB H η n := by
  cases n with
  | zero => simp [lanczosB_zero]
  | succ k => exact (lanczosState_smul hlam H η k).2.2

end MomentsAndScaling

section HankelObstruction

variable {N : ℕ}

/-- Hankel matrix `(\mu_{i+j})_{0 \le i,j \le n}` via `PaperLib.Matrix.hankel`. -/
abbrev momentHankel (H η : OpMat N) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  PaperLib.Matrix.hankel (n + 1) (n + 1) (krylovMoment H η)

lemma momentHankel_def (H η : OpMat N) (n : ℕ) :
    momentHankel H η n = PaperLib.Matrix.hankel (n + 1) (n + 1) (krylovMoment H η) := by
  rfl

@[simp]
lemma momentHankel_apply (H η : OpMat N) (n : ℕ) (i j : Fin (n + 1)) :
    momentHankel H η n i j = krylovMoment H η (i.val + j.val) :=
  PaperLib.Matrix.hankel_apply (n + 1) (n + 1) (krylovMoment H η) i j

private lemma two_mul_sum_fin (n : ℕ) :
    2 * ∑ i : Fin (n + 1), i.val = n * (n + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (n + 1)]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

/-- Scaling of the Hankel determinant: `\det(\mu_{i+j}(λ H)) = λ^{n(n+1)} \det(\mu_{i+j}(H))`. -/
theorem momentHankel_smul_det (lam : ℝ) (H η : OpMat N) (n : ℕ) :
    (momentHankel ((lam : ℂ) • H) η n).det = lam ^ (n * (n + 1)) * (momentHankel H η n).det := by
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal fun i : Fin (n + 1) ↦ lam ^ i.val
  have hmat : momentHankel ((lam : ℂ) • H) η n = D * momentHankel H η n * D := by
    ext i j
    simp only [momentHankel_apply, krylovMoment_smul, D, Matrix.mul_diagonal, Matrix.diagonal_mul,
      pow_add]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  calc (lam ^ ∑ i : Fin (n + 1), i.val) * (momentHankel H η n).det *
        (lam ^ ∑ i : Fin (n + 1), i.val)
      = (lam ^ ∑ i : Fin (n + 1), i.val) * (lam ^ ∑ i : Fin (n + 1), i.val) *
          (momentHankel H η n).det := by ring
    _ = lam ^ (2 * ∑ i : Fin (n + 1), i.val) * (momentHankel H η n).det := by
          rw [← pow_add, ← two_mul]
    _ = lam ^ (n * (n + 1)) * (momentHankel H η n).det := by rw [two_mul_sum_fin]

/-- Scaling of the diagonal product `∏_{i=0}^n \mu_{2i}(λ H) = λ^{n(n+1)} ∏_{i=0}^n \mu_{2i}(H)`. -/
theorem diag_prod_momentHankel_smul (lam : ℝ) (H η : OpMat N) (n : ℕ) :
    ∏ i : Fin (n + 1), momentHankel ((lam : ℂ) • H) η n i i =
      lam ^ (n * (n + 1)) * ∏ i : Fin (n + 1), momentHankel H η n i i := by
  have hprod : (fun i : Fin (n + 1) ↦ momentHankel ((lam : ℂ) • H) η n i i) =
      fun i : Fin (n + 1) ↦ lam ^ (2 * i.val) * momentHankel H η n i i := by
    ext i
    rw [momentHankel_apply, momentHankel_apply, krylovMoment_smul, ← two_mul]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : ∑ i : Fin (n + 1), 2 * i.val = n * (n + 1) := by
    rw [← Finset.mul_sum, two_mul_sum_fin]
  rw [hsum]

/-- Scaling of the Lanczos product `∏_{k=1}^n b_k(λ H)^2 = λ^{2n} ∏_{k=1}^n b_k(H)^2`. -/
theorem prod_lanczosB_sq_smul {lam : ℝ} (hlam : 0 < lam) (H η : OpMat N) (n : ℕ) :
    ∏ k ∈ range n, lanczosB ((lam : ℂ) • H) η (k + 1) ^ 2 =
      lam ^ (2 * n) * ∏ k ∈ range n, lanczosB H η (k + 1) ^ 2 := by
  have hfun : (fun k : ℕ ↦ lanczosB ((lam : ℂ) • H) η (k + 1) ^ 2) =
      fun k : ℕ ↦ lam ^ 2 * lanczosB H η (k + 1) ^ 2 := by
    ext k
    rw [lanczosB_smul hlam, mul_pow]
  rw [hfun, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]

/-- Scaling obstruction for Parker's Hankel identity: for `n ≥ 2` and any
`H, η` with `∏_{k=1}^n b_k^2 ≠ 0`, the identity `∏_{k=1}^n b_k^2 = \det(\mu_{i+j})_{0 ≤ i,j ≤ n}`
cannot hold simultaneously for `H` and `λ H` (`λ > 0`, `λ ≠ 1`). -/
theorem parker_hankel_scaling_obstruction {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) {H η : OpMat N}
    (hb : ∏ k ∈ range n, lanczosB H η (k + 1) ^ 2 ≠ 0) :
    ¬ ((∏ k ∈ range n, lanczosB H η (k + 1) ^ 2 = (momentHankel H η n).det) ∧
      (∏ k ∈ range n, lanczosB ((lam : ℂ) • H) η (k + 1) ^ 2 =
        (momentHankel ((lam : ℂ) • H) η n).det)) := by
  rintro ⟨h1, h2⟩
  rw [prod_lanczosB_sq_smul hlam, momentHankel_smul_det, ← h1] at h2
  have hpow : lam ^ (2 * n) = lam ^ (n * (n + 1)) := mul_right_cancel₀ hb h2
  have hlt : 2 * n < n * (n + 1) := by nlinarith
  have hpos : lam ^ (n * (n + 1) - 2 * n) = 1 := by
    have hsplit : lam ^ (2 * n) * 1 = lam ^ (2 * n) * lam ^ (n * (n + 1) - 2 * n) := by
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact hpow
    exact (mul_left_cancel₀ (pow_ne_zero (2 * n) (ne_of_gt hlam)) hsplit).symm
  have hgt0 : 0 < n * (n + 1) - 2 * n := Nat.sub_pos_of_lt hlt
  rcases lt_trichotomy lam 1 with hlt1 | rfl | hgt1
  · have hlt_pow : lam ^ (n * (n + 1) - 2 * n) < 1 :=
      pow_lt_one₀ (le_of_lt hlam) hlt1 (Nat.ne_of_gt hgt0)
    linarith
  · exact hlam1 rfl
  · have hgt_pow : 1 < lam ^ (n * (n + 1) - 2 * n) := one_lt_pow₀ hgt1 (Nat.ne_of_gt hgt0)
    linarith

/-- Concrete `3 × 3` counterexample disproving the Hankel determinant formula for `n = 2`. -/
theorem exists_not_parker_hankel_two :
    ∃ (H η : OpMat 2), H.IsHermitian ∧ η.IsHermitian ∧ η ≠ 0 ∧
      lanczosB H η 1 ≠ 0 ∧ lanczosB H η 2 ≠ 0 ∧
      (∏ k ∈ range 2, lanczosB H η (k + 1) ^ 2) ≠ (momentHankel H η 2).det := by
  let H : OpMat 2 := Matrix.of fun i j ↦
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℂ) else 0
  let η : OpMat 2 := realDiagOp fun x : Fin 3 ↦ (x.val : ℝ)
  have hH : H.IsHermitian := by
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have h' : j.val + 1 = i.val ∨ i.val + 1 = j.val := h.symm
      simp [h, h']
    · have h' : ¬(j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun x ↦ h x.symm
      simp [h, h']
  have hη : η.IsHermitian := realDiagOp_isHermitian _
  have hη0 : η ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun M : OpMat 2 ↦ M 1 1) h0
    simp [η] at h1
  have hnorm_sq : ‖η‖ ^ 2 = 5 := by
    rw [norm_sq_realDiagOp, Fin.sum_univ_three]
    norm_num
  have hLη : liouville H η = Matrix.of fun i j : Fin 3 ↦
      if i.val + 1 = j.val then (1 : ℂ) else if j.val + 1 = i.val then (-1 : ℂ) else 0 := by
    ext i j
    rw [liouville_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, H, η, realDiagOp_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> norm_num
  have hL2η : liouvillePow H 2 η = Matrix.of fun i j : Fin 3 ↦
      if (i.val = 0 ∧ j.val = 0) then (-2 : ℂ)
      else if (i.val = 2 ∧ j.val = 2) then (2 : ℂ) else 0 := by
    rw [liouvillePow_succ, liouvillePow_succ, liouvillePow_zero, hLη]
    ext i j
    rw [liouville_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, H, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> norm_num
  have hmu2 : krylovMoment H η 2 = 4 / 5 := by
    have h2 : liouvillePow H 2 η = liouvillePow H 1 (liouvillePow H 1 η) := by
      rw [← liouvillePow_add]
    rw [krylovMoment_eq_div_normSq, hnorm_sq, h2, inner_liouvillePow_right hH,
      liouvillePow_succ, liouvillePow_zero, hLη, Matrix.frobenius_inner_eq_sum_conj_mul]
    simp only [Fin.sum_univ_succ, Matrix.of_apply]
    norm_num
  have hmu4 : krylovMoment H η 4 = 8 / 5 := by
    have h4 : liouvillePow H 4 η = liouvillePow H 2 (liouvillePow H 2 η) := by
      rw [← liouvillePow_add]
    rw [krylovMoment_eq_div_normSq, hnorm_sq, h4, inner_liouvillePow_right hH, hL2η,
      Matrix.frobenius_inner_eq_sum_conj_mul]
    simp only [Fin.sum_univ_succ, Matrix.of_apply]
    norm_num
  have hb1sq : lanczosB H η 1 ^ 2 = 4 / 5 := by rw [lanczosB_one_sq hH, hmu2]
  have hb1 : lanczosB H η 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb1sq; norm_num at hb1sq
  have hb2sq : lanczosB H η 2 ^ 2 = 6 / 5 := by
    rw [lanczosB_two_sq hH hη hb1, hmu4, hmu2]
    norm_num
  have hb2 : lanczosB H η 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb2sq; norm_num at hb2sq
  have hdet : (momentHankel H η 2).det = 96 / 125 := by
    have hmu0 : krylovMoment H η 0 = 1 := krylovMoment_zero hη0
    have hmu1 : krylovMoment H η 1 = 0 := krylovMoment_odd_eq_zero hH hη 0
    have hmu3 : krylovMoment H η 3 = 0 := krylovMoment_odd_eq_zero hH hη 1
    rw [Matrix.det_fin_three]
    simp only [momentHankel_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.zero_add, Nat.add_zero, Nat.reduceAdd, hmu0, hmu1, hmu2, hmu3, hmu4]
    norm_num
  refine ⟨H, η, hH, hη, hη0, hb1, hb2, ?_⟩
  rw [Finset.prod_range_succ, Finset.prod_range_one, hb1sq, hb2sq, hdet]
  norm_num

end HankelObstruction

section JacobiRecursion

variable {N : ℕ}

/-- Symmetric `(K + 1) × (K + 1)` tridiagonal Lanczos Jacobi matrix with zero diagonal and
sub/superdiagonal `(b_1, …, b_K)` via `Matrix.symTridiagonal`. -/
abbrev lanczosJacobi (H η : OpMat N) (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.symTridiagonal (k := K + 1) (fun _ ↦ 0) (fun j ↦ lanczosB H η (j + 1))

lemma lanczosJacobi_def (H η : OpMat N) (K : ℕ) :
    lanczosJacobi H η K =
      Matrix.symTridiagonal (k := K + 1) (fun _ ↦ 0) (fun j ↦ lanczosB H η (j + 1)) := by
  rfl

@[simp]
lemma lanczosJacobi_apply (H η : OpMat N) (K : ℕ) (i j : Fin (K + 1)) :
    lanczosJacobi H η K i j =
      if i.val + 1 = j.val then lanczosB H η (i.val + 1)
      else if j.val + 1 = i.val then lanczosB H η (j.val + 1)
      else 0 := by
  simp only [lanczosJacobi, Matrix.symTridiagonal_apply, star_trivial]
  split_ifs <;> first | rfl | omega

theorem lanczosJacobi_isSymm (H η : OpMat N) (K : ℕ) : (lanczosJacobi H η K).IsSymm :=
  Matrix.isSymm_symTridiagonal _ _

private lemma jacobi_pow_mulVec_eq {K : ℕ} (M : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (m : ℕ)
    (i : Fin (K + 1)) :
    (M ^ (m + 1)) i 0 = (M *ᵥ (fun j ↦ (M ^ m) j 0)) i := by
  rw [pow_succ', Matrix.mul_apply]
  rfl

private lemma lanczosJacobi_mul_vec_apply (H η : OpMat N) (K : ℕ) (v : Fin (K + 1) → ℝ)
    (j : Fin (K + 1)) :
    (lanczosJacobi H η K *ᵥ v) j =
      (if h0 : 0 < j.val then lanczosB H η j.val * v ⟨j.val - 1, by omega⟩ else 0) +
      (if hK : j.val < K then lanczosB H η (j.val + 1) * v ⟨j.val + 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, lanczosJacobi_apply]
  have hterm : ∀ i : Fin (K + 1),
      (if j.val + 1 = i.val then lanczosB H η (j.val + 1)
       else if i.val + 1 = j.val then lanczosB H η (i.val + 1) else 0) * v i =
      (if j.val + 1 = i.val then lanczosB H η (j.val + 1) * v i else 0) +
      (if i.val + 1 = j.val then lanczosB H η j.val * v i else 0) := by
    intro i
    by_cases h1 : j.val + 1 = i.val
    · have h2 : ¬(i.val + 1 = j.val) := by omega
      simp [h1, h2]
    · by_cases h2 : i.val + 1 = j.val
      · simp only [h1, h2, ↓reduceIte, zero_add]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · by_cases h0 : 0 < j.val
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp [show j.val - 1 + 1 = j.val by omega]
      · intro i _ hi
        have hne : ¬(i.val + 1 = j.val) := by
          intro h; apply hi; ext; dsimp; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ¬(i.val + 1 = j.val) := by omega
      simp [hne]
  · by_cases hK : j.val < K
    · simp only [hK, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · simp
      · intro i _ hi
        have hne : ¬(j.val + 1 = i.val) := by
          intro h; apply hi; ext; dsimp; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hK, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ¬(j.val + 1 = i.val) := by omega
      simp [hne]

private lemma liouville_lanczosO_of_lt {H η : OpMat N} {K i : ℕ} (hi : i < K)
    (hk : ∀ j < K, lanczosB H η (j + 1) ≠ 0) :
    liouville H (lanczosO H η i) =
      (lanczosB H η (i + 1) : ℂ) • lanczosO H η (i + 1) +
        (if 0 < i then (lanczosB H η i : ℂ) • lanczosO H η (i - 1) else 0) := by
  have hbi1 : lanczosB H η (i + 1) ≠ 0 := hk i hi
  have hWi : lanczosW H η i = (lanczosB H η (i + 1) : ℂ) • lanczosO H η (i + 1) := by
    rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbi1, smul_smul]
    norm_cast
    simp [mul_inv_cancel₀ hbi1]
  have hWeq := lanczosW_eq H η i (fun j hj ↦ hk j (lt_trans hj hi))
  rw [hWi] at hWeq
  cases i with
  | zero =>
      simp only [Nat.lt_irrefl, ↓reduceIte, add_zero, lanczosB_zero, Complex.ofReal_zero,
        zero_smul, sub_zero] at hWeq ⊢
      exact hWeq.symm
  | succ i' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hWeq ⊢
      rw [hWeq]
      abel

private lemma jacobi_step_sum (H η : OpMat N) (K : ℕ) (v : Fin (K + 1) → ℝ) :
    (∑ i : Fin (K + 1),
      (v i : ℂ) •
        ((if i.val < K then (lanczosB H η (i.val + 1) : ℂ) • lanczosO H η (i.val + 1)
          else 0) +
         (if 0 < i.val then (lanczosB H η i.val : ℂ) • lanczosO H η (i.val - 1)
          else 0))) =
    ∑ j : Fin (K + 1), (((lanczosJacobi H η K *ᵥ v) j : ℝ) : ℂ) • lanczosO H η j.val := by
  have hterm : ∀ i : Fin (K + 1),
      (v i : ℂ) •
        ((if i.val < K then (lanczosB H η (i.val + 1) : ℂ) • lanczosO H η (i.val + 1)
          else 0) +
         (if 0 < i.val then (lanczosB H η i.val : ℂ) • lanczosO H η (i.val - 1)
          else 0)) =
      (if i.val < K then
        ((v i * lanczosB H η (i.val + 1) : ℝ) : ℂ) • lanczosO H η (i.val + 1)
       else 0) +
      (if 0 < i.val then
        ((v i * lanczosB H η i.val : ℝ) : ℂ) • lanczosO H η (i.val - 1)
       else 0) := by
    intro i
    split_ifs <;> simp only [smul_add, smul_smul, smul_zero, add_zero, zero_add, Complex.ofReal_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hlow :
      (∑ i : Fin (K + 1), if i.val < K then
        ((v i * lanczosB H η (i.val + 1) : ℝ) : ℂ) • lanczosO H η (i.val + 1) else 0) =
      ∑ j : Fin (K + 1), if 0 < j.val then
        ((lanczosB H η j.val * v ⟨j.val - 1, by omega⟩ : ℝ) : ℂ) • lanczosO H η j.val
      else 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_irrefl, ↓reduceIte, add_zero,
      Fin.val_zero, zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceIte]
    rw [mul_comm]
    exact congrArg
      (fun x ↦ ((lanczosB H η (i.val + 1) * x : ℝ) : ℂ) • lanczosO H η (i.val + 1))
      (congrArg v (Fin.ext rfl))
  have hup :
      (∑ i : Fin (K + 1), if 0 < i.val then
        ((v i * lanczosB H η i.val : ℝ) : ℂ) • lanczosO H η (i.val - 1) else 0) =
      ∑ j : Fin (K + 1), if hK : j.val < K then
        ((lanczosB H η (j.val + 1) * v ⟨j.val + 1, by omega⟩ : ℝ) : ℂ) • lanczosO H η j.val
      else 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Nat.lt_irrefl, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos,
      Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceDIte]
    rw [mul_comm]
    exact congrArg
      (fun x ↦ ((lanczosB H η (i.val + 1) * x : ℝ) : ℂ) • lanczosO H η i.val)
      (congrArg v (Fin.ext rfl))
  rw [hlow, hup, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lanczosJacobi_mul_vec_apply]
  by_cases h0 : 0 < j.val <;> by_cases hK : j.val < K <;>
    simp [h0, hK, add_smul, Complex.ofReal_add]

private lemma jacobiPow_zero_of_lt {H η : OpMat N} {K : ℕ} :
    ∀ m : ℕ, ∀ i : Fin (K + 1), m < i.val → (lanczosJacobi H η K ^ m) i 0 = 0 := by
  intro m
  induction m with
  | zero =>
      intro i hi
      simp only [pow_zero, Matrix.one_apply]
      have hne : i ≠ 0 := by intro h; subst h; simp at hi
      simp [hne]
  | succ m ih =>
      intro i hi
      rw [jacobi_pow_mulVec_eq, lanczosJacobi_mul_vec_apply]
      split_ifs with ha hb
      · rw [ih ⟨i.val - 1, by omega⟩ (by simp; omega),
          ih ⟨i.val + 1, by omega⟩ (by simp; omega)]
        ring
      · rw [ih ⟨i.val - 1, by omega⟩ (by simp; omega)]; ring
      · rw [ih ⟨i.val + 1, by omega⟩ (by simp; omega)]; ring
      · ring

/-- Iterated Liouville action in the Lanczos basis via powers of `lanczosJacobi H η K`. -/
theorem liouvillePow_lanczosO_zero_eq_sum_jacobi {H η : OpMat N} {K : ℕ}
    (hk : ∀ j < K, lanczosB H η (j + 1) ≠ 0) :
    ∀ m ≤ K,
      liouvillePow H m (lanczosO H η 0) =
        ∑ i : Fin (K + 1), (((lanczosJacobi H η K ^ m) i 0 : ℝ) : ℂ) • lanczosO H η i := by
  intro m hm
  induction m with
  | zero =>
      simp only [liouvillePow_zero, pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
      have hmK : m < K := hm
      have ihsum := ih (Nat.le_of_succ_le hm)
      rw [liouvillePow_succ, ihsum, ← liouvilleLM_apply, map_sum]
      calc (∑ i : Fin (K + 1),
            (liouvilleLM H) ((((lanczosJacobi H η K ^ m) i 0 : ℝ) : ℂ) • lanczosO H η i.val))
          = ∑ i : Fin (K + 1),
              (((lanczosJacobi H η K ^ m) i 0 : ℝ) : ℂ) •
                ((if i.val < K then
                    (lanczosB H η (i.val + 1) : ℂ) • lanczosO H η (i.val + 1)
                  else 0) +
                 (if 0 < i.val then
                    (lanczosB H η i.val : ℂ) • lanczosO H η (i.val - 1)
                  else 0)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, liouvilleLM_apply]
              by_cases hiK : i.val < K
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiK h, liouville_lanczosO_of_lt hiK hk]
              · have hz : (lanczosJacobi H η K ^ m) i 0 = 0 :=
                  jacobiPow_zero_of_lt m i (by omega)
                simp [hz]
        _ = ∑ j : Fin (K + 1),
              (((lanczosJacobi H η K *ᵥ (fun i ↦ (lanczosJacobi H η K ^ m) i 0)) j : ℝ) : ℂ) •
                lanczosO H η j.val := jacobi_step_sum H η K (fun i ↦ (lanczosJacobi H η K ^ m) i 0)
        _ = ∑ j : Fin (K + 1),
              (((lanczosJacobi H η K ^ (m + 1)) j 0 : ℝ) : ℂ) • lanczosO H η j.val := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← jacobi_pow_mulVec_eq]

private lemma jacobiPow_corner_eq_prod (H η : OpMat N) (K : ℕ) :
    ∀ m (hm : m ≤ K), (lanczosJacobi H η K ^ m) ⟨m, by omega⟩ 0 =
      ∏ j ∈ range m, lanczosB H η (j + 1) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
      have hmle : m ≤ K := Nat.le_of_succ_le hm
      have ih' := ih hmle
      rw [jacobi_pow_mulVec_eq, lanczosJacobi_mul_vec_apply]
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hlt : m + 1 < K
      · have hup : (lanczosJacobi H η K ^ m) ⟨m + 1 + 1, by omega⟩ 0 = 0 :=
          jacobiPow_zero_of_lt m ⟨m + 1 + 1, by omega⟩ (by simp)
        simp [hlt, hup, ih', Finset.prod_range_succ, mul_comm]
      · simp [hlt, ih', Finset.prod_range_succ, mul_comm]

/-- Forward Viswanath–Müller moment identity: when `b_1, …, b_K ≠ 0`,
`\mu_{2r} = (T_K^{2r})_{0,0}` for all `r ≤ K`. -/
theorem krylovMoment_even_eq_jacobiPow {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hη0 : η ≠ 0) {K : ℕ} (hk : ∀ j < K, lanczosB H η (j + 1) ≠ 0) {r : ℕ} (hr : r ≤ K) :
    krylovMoment H η (2 * r) = (lanczosJacobi H η K ^ (2 * r)) 0 0 := by
  have horth := lanczosO_orthonormal hH hη hη0 K hk
  have hL := liouvillePow_lanczosO_zero_eq_sum_jacobi hk r hr
  have hnorm : (krylovMoment H η (2 * r) : ℂ) =
      ⟪liouvillePow H r (lanczosO H η 0), liouvillePow H r (lanczosO H η 0)⟫_ℂ := by
    rw [krylovMoment_two_mul hH]
    simp [Complex.coe_algebraMap]
  rw [hL, inner_sum] at hnorm
  have hinner : ∀ i : Fin (K + 1),
      ⟪∑ j : Fin (K + 1), (((lanczosJacobi H η K ^ r) j 0 : ℝ) : ℂ) • lanczosO H η j,
        (((lanczosJacobi H η K ^ r) i 0 : ℝ) : ℂ) • lanczosO H η i⟫_ℂ =
      ((((lanczosJacobi H η K ^ r) i 0) ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal,
        horth i.val (Nat.lt_succ_iff.mp i.isLt) i.val (Nat.lt_succ_iff.mp i.isLt)]
      simp only [↓reduceIte, mul_one, Complex.ofReal_pow]
      ring
    · intro j _ hji
      rw [frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal,
        horth j.val (Nat.lt_succ_iff.mp j.isLt) i.val (Nat.lt_succ_iff.mp i.isLt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.val_ne_of_ne hji))]
      simp
    · intro hi; exact absurd (Finset.mem_univ _) hi
  simp_rw [hinner] at hnorm
  norm_cast at hnorm
  rw [hnorm, two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : (lanczosJacobi H η K ^ r).IsSymm := (lanczosJacobi_isSymm H η K).pow r
  have hT : (lanczosJacobi H η K ^ r) 0 i = (lanczosJacobi H η K ^ r) i 0 := by
    have := congr_fun (congr_fun hsym.eq i) 0
    simpa [Matrix.transpose_apply] using this
  rw [hT, sq]

/-- Recursive step of Viswanath–Müller:
`\mu_{2(K+1)} = (T_K^{2(K+1)})_{0,0} + (∏_{j=0}^{K-1} b_{j+1}^2) b_{K+1}^2`. -/
theorem krylovMoment_succ_even_eq_jacobiPow_add {H η : OpMat N} (hH : H.IsHermitian)
    (hη : η.IsHermitian) (hη0 : η ≠ 0) {K : ℕ}
    (hk : ∀ j < K, lanczosB H η (j + 1) ≠ 0) :
    krylovMoment H η (2 * (K + 1)) =
      (lanczosJacobi H η K ^ (2 * (K + 1))) 0 0 +
        (∏ j ∈ range K, lanczosB H η (j + 1) ^ 2) * lanczosB H η (K + 1) ^ 2 := by
  have horth := lanczosO_orthonormal hH hη hη0 K hk
  have hLsum := liouvillePow_lanczosO_zero_eq_sum_jacobi hk K le_rfl
  have hc_corner : (lanczosJacobi H η K ^ K) ⟨K, Nat.lt_succ_self K⟩ 0 =
      ∏ j ∈ range K, lanczosB H η (j + 1) := jacobiPow_corner_eq_prod H η K K le_rfl
  have hO_W_orth : ∀ i : Fin (K + 1), ⟪lanczosO H η i, lanczosW H η K⟫_ℂ = 0 := by
    intro i
    by_cases hbk1 : lanczosB H η (K + 1) = 0
    · have hW0 : lanczosW H η K = 0 := by
        rw [← norm_eq_zero, ← lanczosB_succ]; exact hbk1
      rw [hW0, inner_zero_right]
    · have hk1 : ∀ j < K + 1, lanczosB H η (j + 1) ≠ 0 := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hk j hlt
        · exact hbk1
      have horth1 := lanczosO_orthonormal hH hη hη0 (K + 1) hk1
      have hWK : lanczosW H η K = (lanczosB H η (K + 1) : ℂ) • lanczosO H η (K + 1) := by
        rw [lanczosO_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hbk1, smul_smul]
        norm_cast
        simp [mul_inv_cancel₀ hbk1]
      rw [hWK, frobenius_inner_smul_right,
        horth1 i.val (Nat.le_succ_of_le (Nat.lt_succ_iff.mp i.isLt)) (K + 1) le_rfl,
        ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  have hLK1 : liouvillePow H (K + 1) (lanczosO H η 0) =
      (∑ j : Fin (K + 1), (((lanczosJacobi H η K ^ (K + 1)) j 0 : ℝ) : ℂ) • lanczosO H η j) +
        (((∏ j ∈ range K, lanczosB H η (j + 1)) : ℝ) : ℂ) • lanczosW H η K := by
    rw [liouvillePow_succ, hLsum, ← liouvilleLM_apply, map_sum]
    have hsplit : ∀ i : Fin (K + 1),
        liouvilleLM H ((((lanczosJacobi H η K ^ K) i 0 : ℝ) : ℂ) • lanczosO H η i) =
        (((lanczosJacobi H η K ^ K) i 0 : ℝ) : ℂ) •
          ((if i.val < K then (lanczosB H η (i.val + 1) : ℂ) • lanczosO H η (i.val + 1)
            else 0) +
           (if 0 < i.val then (lanczosB H η i.val : ℂ) • lanczosO H η (i.val - 1)
            else 0)) +
        (((lanczosJacobi H η K ^ K) i 0 : ℝ) : ℂ) •
          (if i.val < K then (0 : OpMat N) else lanczosW H η K) := by
      intro i
      rw [map_smul, liouvilleLM_apply]
      by_cases hiK : i.val < K
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiK h, ite_eq_left_iff.mpr fun h ↦ absurd hiK h,
          smul_zero, add_zero, liouville_lanczosO_of_lt hiK hk]
      · have hi_eq : i.val = K := by have := i.isLt; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiK, ite_eq_right_iff.mpr fun h ↦ absurd h hiK,
          zero_add, ← smul_add]
        congr 1
        have hW := lanczosW_eq H η K hk
        by_cases hK0 : K = 0
        · simp only [hi_eq, hK0, Nat.lt_irrefl, ↓reduceIte, lanczosB_zero, Complex.ofReal_zero,
            zero_smul, sub_zero, zero_add] at hW ⊢
          exact hW.symm
        · have hpos : 0 < i.val := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, hi_eq, hW]
          abel
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [jacobi_step_sum H η K (fun i ↦ (lanczosJacobi H η K ^ K) i 0)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← jacobi_pow_mulVec_eq]
    · rw [Finset.sum_eq_single ⟨K, Nat.lt_succ_self K⟩]
      · simp [hc_corner]
      · intro i _ hi
        have hiK : i.val < K := by
          have := i.isLt
          have hne : i.val ≠ K := fun h ↦ hi (Fin.ext h)
          omega
        simp [hiK]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm : (krylovMoment H η (2 * (K + 1)) : ℂ) =
      ⟪liouvillePow H (K + 1) (lanczosO H η 0), liouvillePow H (K + 1) (lanczosO H η 0)⟫_ℂ := by
    rw [krylovMoment_two_mul hH]
    simp [Complex.coe_algebraMap]
  rw [hLK1, inner_add_left, inner_add_right, inner_add_right] at hnorm
  let Svec : OpMat N :=
    ∑ j : Fin (K + 1), (((lanczosJacobi H η K ^ (K + 1)) j 0 : ℝ) : ℂ) • lanczosO H η j
  have hSW : ⟪Svec, lanczosW H η K⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [frobenius_inner_smul_left, hO_W_orth j, mul_zero]
  have hWS : ⟪lanczosW H η K, Svec⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hSW, map_zero]
  have hSS : ⟪Svec, Svec⟫_ℂ =
      ∑ j : Fin (K + 1), ((((lanczosJacobi H η K ^ (K + 1)) j 0) ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal,
        horth i.val (Nat.lt_succ_iff.mp i.isLt) i.val (Nat.lt_succ_iff.mp i.isLt)]
      simp only [↓reduceIte, mul_one, Complex.ofReal_pow]
      ring
    · intro j _ hji
      rw [frobenius_inner_smul_left, frobenius_inner_smul_right, Complex.conj_ofReal,
        horth j.val (Nat.lt_succ_iff.mp j.isLt) i.val (Nat.lt_succ_iff.mp i.isLt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.val_ne_of_ne hji))]
      simp
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hWW : ⟪lanczosW H η K, lanczosW H η K⟫_ℂ = (lanczosB H η (K + 1) ^ 2 : ℂ) := by
    rw [lanczosB_succ]; simp [Complex.coe_algebraMap]
  change (krylovMoment H η (2 * (K + 1)) : ℂ) =
      ⟪Svec, Svec⟫_ℂ + ⟪Svec, _ • lanczosW H η K⟫_ℂ +
        (⟪_ • lanczosW H η K, Svec⟫_ℂ + ⟪_ • lanczosW H η K, _ • lanczosW H η K⟫_ℂ) at hnorm
  rw [frobenius_inner_smul_right, frobenius_inner_smul_left, frobenius_inner_smul_left,
    frobenius_inner_smul_right, Complex.conj_ofReal, hSW, hWS, hSS, hWW] at hnorm
  norm_cast at hnorm
  rw [hnorm]
  have hsq : ∑ j : Fin (K + 1), (lanczosJacobi H η K ^ (K + 1)) j 0 ^ 2 =
      (lanczosJacobi H η K ^ (2 * (K + 1))) 0 0 := by
    rw [two_mul, pow_add (lanczosJacobi H η K) (K + 1) (K + 1), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : (lanczosJacobi H η K ^ (K + 1)).IsSymm := (lanczosJacobi_isSymm H η K).pow (K + 1)
    have hT : (lanczosJacobi H η K ^ (K + 1)) 0 i = (lanczosJacobi H η K ^ (K + 1)) i 0 := by
      have := congr_fun (congr_fun hsym.eq i) 0
      simpa [Matrix.transpose_apply] using this
    rw [hT, sq]
  rw [hsq, Finset.prod_pow]
  ring

end JacobiRecursion

section HeisenbergAndComplexity

variable {N : ℕ}

/-- Heisenberg-evolved normalized operator `\mathcal{O}(t) = e^{it\mathcal{H}} \mathcal{O}_0
e^{-it\mathcal{H}}` (`\eqref{Heisensol}`). -/
def heisenbergOp (H η : OpMat N) (t : ℝ) : OpMat N :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 *
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

lemma heisenbergOp_def (H η : OpMat N) (t : ℝ) :
    heisenbergOp H η t =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by
  rfl

theorem heisenbergOp_eq_div_norm (H η : OpMat N) (t : ℝ) :
    heisenbergOp H η t =
      ((‖η‖⁻¹ : ℝ) : ℂ) • (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * η *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) := by
  simp only [heisenbergOp_def, lanczosO_zero, Matrix.mul_smul, Matrix.smul_mul]

theorem heisenbergOp_isHermitian {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (t : ℝ) : (heisenbergOp H η t).IsHermitian := by
  have hO0 : (lanczosO H η 0)ᴴ = lanczosO H η 0 := by
    simpa using (lanczosO_conjTranspose hH hη 0).1
  rw [Matrix.IsHermitian, heisenbergOp_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hO0, ← Matrix.exp_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH.eq]
  simp [Complex.conj_ofReal, Matrix.mul_assoc]

/-- Unit norm preservation `(\mathcal{O}(t), \mathcal{O}(t)) = 1` (`\eqref{Heisensol}`). -/
theorem inner_heisenbergOp_self {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hη0 : η ≠ 0) (t : ℝ) : ⟪heisenbergOp H η t, heisenbergOp H η t⟫_ℂ = 1 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (heisenbergOp_isHermitian hH hη t).eq,
    heisenbergOp_def]
  have hcomm :
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (lanczosO H η 0 * lanczosO H η 0) *
        NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) := by
    have hneg : (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) := by
      rw [← neg_smul]; congr 1; ring
    rw [hneg]
    calc NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 *
          NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) *
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 *
            NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)))
        = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 *
            (NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) *
              NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) *
            lanczosO H η 0 * NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) := by
              simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * lanczosO H η 0 * 1 * lanczosO H η 0 *
            NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) := by
              rw [Matrix.exp_neg_mul_exp]
      _ = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (lanczosO H η 0 * lanczosO H η 0) *
            NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hcomm, Matrix.trace_exp_mul_mul_exp_neg]
  have hO0 : (lanczosO H η 0)ᴴ = lanczosO H η 0 := by
    simpa using (lanczosO_conjTranspose hH hη 0).1
  have htr : (lanczosO H η 0 * lanczosO H η 0).trace = ⟪lanczosO H η 0, lanczosO H η 0⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hO0]
  rw [htr]
  exact lanczosO_orthonormal hH hη hη0 0 (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    0 le_rfl 0 le_rfl

private lemma liouvillePow_eq_sum_range (H V : OpMat N) (m : ℕ) :
    liouvillePow H m V = ∑ k ∈ range (m + 1),
      ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) • (H ^ k * V * H ^ (m - k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [liouvillePow_succ, ih, liouville_def, Finset.mul_sum, Finset.sum_mul]
      have hleft :
          (∑ k ∈ range (m + 1),
              H * (((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) • (H ^ k * V * H ^ (m - k)))) =
            ∑ k ∈ range (m + 1),
              ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) • (H ^ (k + 1) * V * H ^ (m - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']
      have hright :
          (∑ k ∈ range (m + 1),
              (((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) • (H ^ k * V * H ^ (m - k))) * H) =
            - ∑ k ∈ range (m + 1),
              ((-1 : ℂ) ^ (m + 1 - k) * (m.choose k : ℂ)) •
                (H ^ k * V * H ^ (m + 1 - k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Matrix.smul_mul, Matrix.mul_assoc (H ^ k * V), ← pow_succ, ← neg_smul,
          Nat.sub_add_comm hkm]
        congr 1
        rw [pow_succ, mul_neg_one, neg_mul, neg_neg]
      rw [hleft, hright, sub_neg_eq_add]
      have hsplitL :
          (∑ k ∈ range (m + 1),
              ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) • (H ^ (k + 1) * V * H ^ (m - k))) =
            ∑ k ∈ range (m + 2),
              (if 0 < k then ((-1 : ℂ) ^ (m + 1 - k) * (m.choose (k - 1) : ℂ)) else 0) •
                (H ^ k * V * H ^ (m + 1 - k)) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [Nat.lt_irrefl 0, ↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hsplitR :
          (∑ k ∈ range (m + 1),
              ((-1 : ℂ) ^ (m + 1 - k) * (m.choose k : ℂ)) • (H ^ k * V * H ^ (m + 1 - k))) =
            ∑ k ∈ range (m + 2),
              (if k ≤ m then ((-1 : ℂ) ^ (m + 1 - k) * (m.choose k : ℂ)) else 0) •
                (H ^ k * V * H ^ (m + 1 - k)) := by
        symm
        rw [Finset.sum_range_succ]
        simp only [Nat.not_succ_le_self, ↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [hkm]
      rw [hsplitL, hsplitR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← add_smul]
      congr 1
      rcases k with _ | k
      · simp
      · by_cases hkm : k + 1 ≤ m
        · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hkm, ↓reduceIte]
          push_cast [Nat.choose_succ_succ m k]
          ring
        · have hkeq : k = m := by omega
          subst hkeq
          simp

private lemma hasSum_frobenius_to_pi {N : ℕ} {s : ℕ → OpMat N} {L : OpMat N}
    (h : @HasSum (OpMat N) ℕ _
      Matrix.frobeniusNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s L
      (SummationFilter.unconditional ℕ)) :
    HasSum s L := by
  change Filter.Tendsto (fun F : Finset ℕ ↦ ∑ n ∈ F, s n) Filter.atTop (nhds L)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have ht : Filter.Tendsto (fun F : Finset ℕ ↦ ∑ n ∈ F, s n) Filter.atTop
      (@nhds (OpMat N)
        Matrix.frobeniusNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace L) := h
  rw [@Metric.tendsto_nhds _ _ Matrix.frobeniusNormedRing.toPseudoMetricSpace _ _ _] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht ε hε] with F hF
  rw [Complex.dist_eq]
  have hle : ‖(∑ n ∈ F, s n) i j - L i j‖ ≤ ‖(∑ n ∈ F, s n) - L‖ := by
    simpa [Matrix.sub_apply] using Matrix.norm_apply_le_frobenius_norm ((∑ n ∈ F, s n) - L) i j
  have hF' : ‖(∑ n ∈ F, s n) - L‖ < ε := (dist_eq_norm _ _).symm.trans_lt hF
  exact hle.trans_lt hF'

/-- Exponential adjoint expansion `e^{itH} V e^{-itH} = \sum_{m=0}^\infty \frac{(it)^m}{m!}
\mathcal{L}^m V` (`\eqref{Heisensol}`, `\eqref{quantsol}`). -/
theorem heisenberg_conj_hasSum_liouvillePow (H V : OpMat N) (t : ℝ) :
    HasSum (fun m : ℕ ↦ ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ)) •
        liouvillePow H m V)
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * V *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) := by
  let z : ℂ := Complex.I * (t : ℂ)
  let f : ℕ → OpMat N := fun a ↦ (((a.factorial : ℂ)⁻¹) • (z • H) ^ a) * V
  let g : ℕ → OpMat N := fun b ↦ ((b.factorial : ℂ)⁻¹) • ((-z) • H) ^ b
  have hf_has : HasSum f (NormedSpace.exp (z • H) * V) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • H)).mul_right V
  have hg_has : HasSum g (NormedSpace.exp ((-z) • H)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-z) • H)
  have hpow_le : ∀ (A : OpMat N) (a : ℕ), ‖A ^ a‖ ≤ max 1 ‖(1 : OpMat N)‖ * ‖A‖ ^ a := by
    intro A a
    cases a with
    | zero => simp
    | succ k =>
        calc ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := norm_pow_le' A k.succ_pos
          _ = 1 * ‖A‖ ^ (k + 1) := (one_mul _).symm
          _ ≤ max 1 ‖(1 : OpMat N)‖ * ‖A‖ ^ (k + 1) := by gcongr; exact le_max_left _ _
  have hf_norm : Summable fun a ↦ ‖f a‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      ((Real.summable_pow_div_factorial ‖z • H‖).mul_right (max 1 ‖(1 : OpMat N)‖ * ‖V‖))
    calc ‖f a‖ ≤ ‖((a.factorial : ℂ)⁻¹) • (z • H) ^ a‖ * ‖V‖ := norm_mul_le _ _
      _ = ‖((a.factorial : ℂ)⁻¹)‖ * ‖(z • H) ^ a‖ * ‖V‖ := by rw [norm_smul]
      _ ≤ (a.factorial : ℝ)⁻¹ * (max 1 ‖(1 : OpMat N)‖ * ‖z • H‖ ^ a) * ‖V‖ := by
            gcongr
            · rw [norm_inv, Complex.norm_natCast]
            · exact hpow_le (z • H) a
      _ = (‖z • H‖ ^ a / (a.factorial : ℝ)) * (max 1 ‖(1 : OpMat N)‖ * ‖V‖) := by
            rw [div_eq_inv_mul]; ring
  have hg_norm : Summable fun b ↦ ‖g b‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
      ((Real.summable_pow_div_factorial ‖(-z) • H‖).mul_right (max 1 ‖(1 : OpMat N)‖))
    calc ‖g b‖ = ‖((b.factorial : ℂ)⁻¹)‖ * ‖((-z) • H) ^ b‖ := norm_smul _ _
      _ ≤ (b.factorial : ℝ)⁻¹ * (max 1 ‖(1 : OpMat N)‖ * ‖(-z) • H‖ ^ b) := by
            gcongr
            · rw [norm_inv, Complex.norm_natCast]
            · exact hpow_le ((-z) • H) b
      _ = (‖(-z) • H‖ ^ b / (b.factorial : ℝ)) * max 1 ‖(1 : OpMat N)‖ := by
            rw [div_eq_inv_mul]; ring
  have hprod :=
    hasSum_sum_range_mul_of_summable_norm' hf_norm hf_has.summable hg_norm hg_has.summable
  have hprod' :
      HasSum (fun n ↦ ∑ k ∈ range (n + 1), f k * g (n - k))
        ((NormedSpace.exp (z • H) * V) * NormedSpace.exp ((-z) • H)) := by
    refine hasSum_frobenius_to_pi ?_
    convert hprod
    · exact hf_has.tsum_eq.symm
    · exact hg_has.tsum_eq.symm
  rw [show (-z) • H = (-Complex.I * (t : ℂ)) • H by congr 1; simp only [z]; ring] at hprod'
  convert hprod' using 1
  funext m
  rw [liouvillePow_eq_sum_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [f, g, smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  have hfac : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
      (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfmk : ((m - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hzpow : z ^ k * (-z) ^ (m - k) = (-1 : ℂ) ^ (m - k) * z ^ m := by
    rw [neg_pow z (m - k)]
    calc z ^ k * ((-1 : ℂ) ^ (m - k) * z ^ (m - k))
        = (-1 : ℂ) ^ (m - k) * (z ^ k * z ^ (m - k)) := by ring
      _ = (-1 : ℂ) ^ (m - k) * z ^ (k + (m - k)) := by rw [pow_add]
      _ = (-1 : ℂ) ^ (m - k) * z ^ m := by rw [Nat.add_sub_of_le hkm]
  calc (z ^ m / (m.factorial : ℂ)) * ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ))
      = ((-1 : ℂ) ^ (m - k) * z ^ m) * ((m.choose k : ℂ) / (m.factorial : ℂ)) := by ring
    _ = (z ^ k * (-z) ^ (m - k)) * (((k.factorial : ℂ)⁻¹) * ((m - k).factorial : ℂ)⁻¹) := by
          rw [hzpow]
          congr 1
          field_simp [hfk, hfmk, hfm]
          rw [← hfac]
    _ = (((m - k).factorial : ℂ)⁻¹ * (-z) ^ (m - k)) * ((k.factorial : ℂ)⁻¹ * z ^ k) := by ring

/-- Series expansion of `\mathcal{O}(t)` in terms of `ℒ^m \mathcal{O}_0` (`\eqref{quantsol}`). -/
theorem heisenbergOp_eq_tsum_liouvillePow (H η : OpMat N) (t : ℝ) :
    heisenbergOp H η t =
      ∑' m : ℕ, ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ)) •
        liouvillePow H m (lanczosO H η 0) :=
  (heisenberg_conj_hasSum_liouvillePow H (lanczosO H η 0) t).tsum_eq.symm

/-- Projection component `\varphi_n(t) = (i^n \mathcal{O}_n, \mathcal{O}(t)) \in \mathbb{R}`
(`\eqref{Ketdef}`). -/
def krylovPhi (H η : OpMat N) (n : ℕ) (t : ℝ) : ℝ :=
  (⟪Complex.I ^ n • lanczosO H η n, heisenbergOp H η t⟫_ℂ).re

lemma krylovPhi_def (H η : OpMat N) (n : ℕ) (t : ℝ) :
    krylovPhi H η n t = (⟪Complex.I ^ n • lanczosO H η n, heisenbergOp H η t⟫_ℂ).re := by
  rfl

/-- Reality of `(i^n \mathcal{O}_n, \mathcal{O}(t))` (`\eqref{Ketdef}`). -/
theorem inner_I_pow_smul_lanczosO_heisenbergOp_eq_coe {H η : OpMat N} (hH : H.IsHermitian)
    (hη : η.IsHermitian) (n : ℕ) (t : ℝ) :
    ⟪Complex.I ^ n • lanczosO H η n, heisenbergOp H η t⟫_ℂ = (krylovPhi H η n t : ℂ) := by
  have him : (⟪Complex.I ^ n • lanczosO H η n, heisenbergOp H η t⟫_ℂ).im = 0 := by
    apply inner_real_of_same_parity
    left
    exact ⟨(hermitian_I_pow_smul_lanczosO hH hη n).eq, (heisenbergOp_isHermitian hH hη t).eq⟩
  exact Complex.ext rfl (by rw [him, Complex.ofReal_im])

/-- Vanishing of `\varphi_n(t)` after Lanczos termination. -/
theorem krylovPhi_eq_zero_of_stop {H η : OpMat N} {k : ℕ} (hstop : lanczosB H η (k + 1) = 0)
    {n : ℕ} (hn : k + 1 ≤ n) (t : ℝ) : krylovPhi H η n t = 0 := by
  have hOn := ((lanczos_zero_of_stop hstop).1 n hn).1
  simp [krylovPhi_def, hOn]

/-- Existence of a minimal stopping index `K` where `b_1, …, b_K ≠ 0` and `b_{K+1} = 0`. -/
theorem exists_lanczos_stop {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hη0 : η ≠ 0) :
    ∃ K : ℕ, (∀ j < K, lanczosB H η (j + 1) ≠ 0) ∧ lanczosB H η (K + 1) = 0 := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
    have hL0 : liouville H (lanczosO H η 0) = 0 := by
      ext i j
      fin_cases i; fin_cases j
      rw [liouville_def]
      simp [Matrix.mul_apply, mul_comm]
    rw [lanczosB_succ, lanczosW_zero, hL0, norm_zero]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    have hex : ∃ k : ℕ, lanczosB H η (k + 1) = 0 := by
      by_contra hno
      push Not at hno
      have hlt := lanczos_length_lt_sq hN1 hH hη hη0 (k := (N + 1) ^ 2) fun j _ ↦ hno j
      omega
    classical
    let K := Nat.find hex
    refine ⟨K, ?_, Nat.find_spec hex⟩
    intro j hj
    exact Nat.find_min hex hj

/-- Parseval identity at a stopping index `k`:
`\sum_{n=0}^k \varphi_n(t)^2 = 1`. -/
theorem sum_krylovPhi_sq_of_stop {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hη0 : η ≠ 0) {k : ℕ} (hstop : lanczosB H η (k + 1) = 0) (t : ℝ) :
    ∑ n ∈ range (k + 1), krylovPhi H η n t ^ 2 = 1 := by
  let S : Submodule ℂ (OpMat N) := Submodule.span ℂ ((fun j ↦ lanczosO H η j) '' Set.Iic k)
  have hS_closed : IsClosed (S : Set (OpMat N)) := Submodule.isClosed_of_finiteDimensional S
  have hmem_ser : ∀ m : ℕ,
      ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ)) •
        liouvillePow H m (lanczosO H η 0) ∈ S := by
    intro m
    exact S.smul_mem _ ((lanczos_zero_of_stop hstop).2.1 m)
  have hO_mem : heisenbergOp H η t ∈ S := by
    have hhas := heisenberg_conj_hasSum_liouvillePow H (lanczosO H η 0) t
    refine hS_closed.mem_of_tendsto hhas.tendsto_sum_nat ?_
    filter_upwards with m
    exact S.sum_mem fun r _ ↦ hmem_ser r
  obtain ⟨K, hk_ne, hk_stop⟩ := exists_lanczos_stop hH hη hη0
  have hKle : K ≤ k := by
    by_contra hlt
    exact hk_ne k (by omega) hstop
  have hO_in_SK : heisenbergOp H η t ∈
      Submodule.span ℂ ((fun j ↦ lanczosO H η j) '' Set.Iic K) := by
    rcases (Submodule.mem_span_image_iff_exists_fun ℂ).mp hO_mem with ⟨s, _, c, hc⟩
    rw [← hc]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hjK : j ≤ K
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjK, rfl⟩)
    · have h0 := ((lanczos_zero_of_stop hk_stop).1 j (by omega)).1
      simp [h0]
  have hO_lincomb : ∃ c : Fin (K + 1) → ℂ,
      heisenbergOp H η t = ∑ j : Fin (K + 1), c j • lanczosO H η j.val := by
    rcases (Submodule.mem_span_image_iff_exists_fun ℂ).mp hO_in_SK with ⟨s, hs, c, hc⟩
    refine ⟨fun j ↦ if h : j.val ∈ s then c ⟨j.val, h⟩ else 0, ?_⟩
    have hsub : s ⊆ range (K + 1) := fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (hs hx))
    rw [Fin.sum_univ_eq_sum_range
      (fun x ↦ (if h : x ∈ s then c ⟨x, h⟩ else 0) • lanczosO H η x)]
    have hcond :
        (∑ x ∈ range (K + 1), (if h : x ∈ s then c ⟨x, h⟩ else 0) • lanczosO H η x) =
          ∑ x ∈ range (K + 1), if h : x ∈ s then c ⟨x, h⟩ • lanczosO H η x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    have hsum_s : (∑ x ∈ s, if h : x ∈ s then c ⟨x, h⟩ • lanczosO H η x else 0) =
        ∑ i : ↥s, c i • lanczosO H η i.val := by
      rw [← s.sum_attach (f := fun x ↦ if h : x ∈ s then c ⟨x, h⟩ • lanczosO H η x else 0),
        ← Finset.univ_eq_attach s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.prop]
    rw [hcond, ← Finset.sum_subset hsub (fun x _ hx ↦ by simp [hx]), hsum_s, hc]
  rcases hO_lincomb with ⟨c, hc⟩
  have horth := lanczosO_orthonormal hH hη hη0 K hk_ne
  have hnorm1 : ⟪heisenbergOp H η t, heisenbergOp H η t⟫_ℂ = 1 :=
    inner_heisenbergOp_self hH hη hη0 t
  have hcoeff : ∀ j : Fin (K + 1), c j = ⟪lanczosO H η j.val, heisenbergOp H η t⟫_ℂ := by
    intro j
    rw [hc, inner_sum, Finset.sum_eq_single j]
    · rw [frobenius_inner_smul_right,
        horth j.val (Nat.lt_succ_iff.mp j.isLt) j.val (Nat.lt_succ_iff.mp j.isLt)]
      simp
    · intro i _ hij
      rw [frobenius_inner_smul_right,
        horth j.val (Nat.lt_succ_iff.mp j.isLt) i.val (Nat.lt_succ_iff.mp i.isLt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.val_ne_of_ne hij.symm)), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hsum_K : ∑ n ∈ range (K + 1), krylovPhi H η n t ^ 2 = 1 := by
    have hparseval : (1 : ℂ) = ∑ j : Fin (K + 1), ((krylovPhi H η j.val t ^ 2 : ℝ) : ℂ) := by
      calc (1 : ℂ) = ⟪heisenbergOp H η t, heisenbergOp H η t⟫_ℂ := hnorm1.symm
        _ = ∑ j : Fin (K + 1), starRingEnd ℂ (c j) * c j := by
              conv_lhs => rw [hc]
              rw [sum_inner]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [frobenius_inner_smul_left, ← hc, ← hcoeff j]
        _ = ∑ j : Fin (K + 1), ((krylovPhi H η j.val t ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcoeff j]
              have hphi : ⟪lanczosO H η j.val, heisenbergOp H η t⟫_ℂ =
                  Complex.I ^ j.val * (krylovPhi H η j.val t : ℂ) := by
                have hreal := inner_I_pow_smul_lanczosO_heisenbergOp_eq_coe hH hη j.val t
                rw [frobenius_inner_smul_left, map_pow, Complex.conj_I] at hreal
                have hI : Complex.I ^ j.val * (-Complex.I) ^ j.val = 1 := by
                  rw [← mul_pow]; simp
                have := congr_arg (fun z : ℂ ↦ Complex.I ^ j.val * z) hreal
                simpa only [← mul_assoc, hI, one_mul] using this
              rw [hphi, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
              have hI : (-Complex.I) ^ j.val * Complex.I ^ j.val = 1 := by
                rw [← mul_pow]; simp
              calc ((-Complex.I) ^ j.val * (krylovPhi H η j.val t : ℂ)) *
                    (Complex.I ^ j.val * (krylovPhi H η j.val t : ℂ))
                  = ((-Complex.I) ^ j.val * Complex.I ^ j.val) *
                      ((krylovPhi H η j.val t : ℂ) ^ 2) := by ring
                _ = ((krylovPhi H η j.val t ^ 2 : ℝ) : ℂ) := by
                      rw [hI, one_mul, Complex.ofReal_pow]
    norm_cast at hparseval
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ krylovPhi H η n t ^ 2)] at hparseval
    exact hparseval.symm
  rw [← hsum_K]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : K + 1 ≤ k + 1)) ?_
  intro n _ hn_not
  have hge : K + 1 ≤ n := by
    rw [Finset.mem_range] at hn_not
    omega
  rw [krylovPhi_eq_zero_of_stop hk_stop hge, zero_pow two_ne_zero]

/-- Parseval identity `\sum_{n=0}^\infty \varphi_n(t)^2 = 1`. -/
theorem tsum_krylovPhi_sq_eq_one {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hη0 : η ≠ 0) (t : ℝ) : ∑' n : ℕ, krylovPhi H η n t ^ 2 = 1 := by
  obtain ⟨K, _, hk_stop⟩ := exists_lanczos_stop hH hη hη0
  have hvan : ∀ n ∉ range (K + 1), krylovPhi H η n t ^ 2 = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [krylovPhi_eq_zero_of_stop hk_stop hn, zero_pow two_ne_zero]
  rw [tsum_eq_sum hvan]
  exact sum_krylovPhi_sq_of_stop hH hη hη0 hk_stop t

/-- Summability of `\varphi_n(t)^2`. -/
theorem summable_krylovPhi_sq {H η : OpMat N} (hH : H.IsHermitian) (hη : η.IsHermitian)
    (hη0 : η ≠ 0) (t : ℝ) : Summable fun n : ℕ ↦ krylovPhi H η n t ^ 2 := by
  obtain ⟨K, _, hk_stop⟩ := exists_lanczos_stop hH hη hη0
  refine summable_of_ne_finset_zero (s := range (K + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [krylovPhi_eq_zero_of_stop hk_stop hn, zero_pow two_ne_zero]

/-- Krylov complexity `K(\mathcal{H}, \eta; t) = \sum_{n} n\,\varphi_n(t)^2`
(`\eqref{Ketdef}`). -/
def krylovComplexity (H η : OpMat N) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * krylovPhi H η n t ^ 2

lemma krylovComplexity_def (H η : OpMat N) (t : ℝ) :
    krylovComplexity H η t = ∑' n : ℕ, (n : ℝ) * krylovPhi H η n t ^ 2 := by
  rfl

theorem krylovComplexity_nonneg (H η : OpMat N) (t : ℝ) : 0 ≤ krylovComplexity H η t := by
  rw [krylovComplexity_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)

/-- Finite-sum representation of Krylov complexity at a stopping index. -/
theorem krylovComplexity_eq_sum_of_stop {H η : OpMat N} {k : ℕ}
    (hstop : lanczosB H η (k + 1) = 0) (t : ℝ) :
    krylovComplexity H η t = ∑ n ∈ range (k + 1), (n : ℝ) * krylovPhi H η n t ^ 2 := by
  rw [krylovComplexity_def]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [krylovPhi_eq_zero_of_stop hstop hn, zero_pow two_ne_zero, mul_zero]

/-- Shifted-index form `\sum_{n=1}^\infty n\,\varphi_n(t)^2` matching `\eqref{Ketdef}`. -/
theorem krylovComplexity_eq_tsum_pos (H η : OpMat N) (t : ℝ) :
    krylovComplexity H η t = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * krylovPhi H η (n + 1) t ^ 2 := by
  rw [krylovComplexity_def]
  by_cases hsum : Summable fun n : ℕ ↦ (n : ℝ) * krylovPhi H η n t ^ 2
  · rw [hsum.tsum_eq_zero_add]
    simp
  · have hsum' : ¬Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * krylovPhi H η (n + 1) t ^ 2 := by
      intro hs
      exact hsum ((summable_nat_add_iff 1).mp hs)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum']

end HeisenbergAndComplexity

end

end Papers.arxiv_2403_06391
