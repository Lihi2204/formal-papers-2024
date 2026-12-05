module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koya Sakakibara, "Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis", arXiv:2408.00212 (2024-07-31), https://arxiv.org/abs/2408.00212v1. Original
paper copyright (c) 2024 Koya Sakakibara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_00212/README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2408_00212.Basic

/-!
# Explicit QR Factorization and Basis Functions of DSM-QR

This module formalizes the trigonometric orthogonality identities, the explicit QR decomposition of
the trigonometric collocation-of-poles matrix `B`, its positive-diagonal uniqueness, and the
resulting explicit DSM-QR basis functions `\psi_k` and approximate potential `u^{(N)}` from Section
4.1 (together with the discrete trigonometric orthogonality sums from Section 4.2) of Koya
Sakakibara, *Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis* (`arXiv:2408.00212v1`, `main.tex`).

1. **Discrete roots-of-unity and trigonometric orthogonality**: finite exponential sum
   `sum_exp_two_pi_mul_I_div` and its real/imaginary trigonometric consequences
   `sum_sin_collocAngle`, `sum_cos_collocAngle`, `sum_cos_mul_cos_collocAngle`,
   `sum_sin_mul_sin_collocAngle`, `sum_sin_mul_cos_collocAngle`, together with their
   `singularAngle` specializations.
2. **Cosine and sine pole vectors**: Euclidean vectors `dsmCosVec` and `dsmSinVec`, their `ℓ²`
   orthogonality and norm formulas, and the `N - j` reflection symmetries.
3. **Explicit QR factorization of `B` and uniqueness**: the orthogonal matrix `dsmQMatrix`, the
   upper-trapezoidal matrix `dsmRMatrix` with strictly positive diagonal, the identity
   `dsmBMatrix N (N - 1) = dsmQMatrix N * dsmRMatrix N` for odd `N`, and uniqueness
   `eq_dsmQMatrix_and_dsmRMatrix_of_qr` via `Matrix.thin_qr_unique`.
4. **Explicit `D_N⁻¹ R D`, DSM-QR basis functions, and approximate solution**: `dsmDInvRMulD`,
   polar and complex basis functions `dsmBasisPolar` and `dsmBasisComplex`, equivalence with the
   matrix formulation `dsmBasisFromR` / `dsmBasisComplexFromR`, global continuity and harmonicity of
   `dsmBasisComplex` and the approximate solution `dsmApprox`.

## Main declarations

- `sum_exp_two_pi_mul_I_div`, `sum_sin_collocAngle`, `sum_cos_collocAngle`,
  `sum_cos_mul_cos_collocAngle`, `sum_sin_mul_sin_collocAngle`, `sum_sin_mul_cos_collocAngle`,
  `singularAngle_eq_collocAngle`: discrete roots-of-unity and trigonometric orthogonality sums.
- `dsmCosVec`, `dsmSinVec`, `inner_dsmCosVec_dsmCosVec`, `inner_dsmSinVec_dsmSinVec`,
  `inner_dsmCosVec_dsmSinVec`, `norm_dsmCosVec_zero`, `norm_dsmCosVec_eq`, `norm_dsmSinVec_eq`,
  `dsmCosVec_sub`, `dsmSinVec_sub`: cosine/sine pole vectors, inner products, norms, and
  symmetries.
- `dsmQMatrix`, `dsmRMatrix`, `dsmQMatrix_transpose_mul_self`, `dsmQMatrix_mem_unitaryGroup`,
  `isUpperTrapezoidal_dsmRMatrix`, `dsmRMatrix_diag_pos`,
  `dsmBMatrix_eq_dsmQMatrix_mul_dsmRMatrix`, `eq_dsmQMatrix_and_dsmRMatrix_of_qr`: explicit QR
  factorization of `B` and its uniqueness.
- `dsmDInvRMulD`, `dsmDLeadingMatrix_inv_mul_dsmRMatrix_mul_dsmDMatrix`, `dsmBasisPolar`,
  `dsmBasisComplex`, `dsmBasisComplex_polar`, `dsmBasisFromR_dsmRMatrix_eq`,
  `dsmBasisComplexFromR_dsmRMatrix_eq`, `continuous_dsmBasisComplex`,
  `harmonicOnNhd_dsmBasisComplex`, `dsmApprox`, `dsmApprox_polar`, `continuous_dsmApprox`,
  `harmonicOnNhd_dsmApprox`, `harmonicContOnCl_dsmApprox`: explicit `D_N⁻¹ R D`, DSM-QR basis
  functions, and harmonicity of the DSM-QR approximate potential.

## Source correspondence

- Section 4.1 (`lines 448–498`): `dsmCosVec`, `dsmSinVec`,
  `inner_dsmCosVec_dsmCosVec`, `inner_dsmSinVec_dsmSinVec`, `inner_dsmCosVec_dsmSinVec`,
  `norm_dsmCosVec_zero`, `norm_dsmCosVec_eq`, `norm_dsmSinVec_eq`, `dsmCosVec_sub`,
  `dsmSinVec_sub`.
- Section 4.1 (`\eqref{eq:omega_sum}`, `lines 500–507`) and Section 4.2
  (`\eqref{eq:sum_sin}`–`\eqref{eq:sum_sincos}`, `lines 633–653`):
  `sum_exp_two_pi_mul_I_div`, `sum_sin_collocAngle`, `sum_cos_collocAngle`,
  `sum_cos_mul_cos_collocAngle`, `sum_sin_mul_sin_collocAngle`, `sum_sin_mul_cos_collocAngle`.
- Section 4.1 (`lines 511–570`): `dsmQMatrix`, `dsmRMatrix`, `dsmQMatrix_transpose_mul_self`,
  `dsmQMatrix_mem_unitaryGroup`, `isUpperTrapezoidal_dsmRMatrix`, `dsmRMatrix_diag_pos`,
  `dsmBMatrix_eq_dsmQMatrix_mul_dsmRMatrix`, `eq_dsmQMatrix_and_dsmRMatrix_of_qr`.
- Section 4.1 (`lines 570–588`): `dsmDInvRMulD`,
  `dsmDLeadingMatrix_inv_mul_dsmRMatrix_mul_dsmDMatrix`, `dsmBasisPolar`, `dsmBasisComplex`,
  `dsmBasisFromR_dsmRMatrix_eq`, `dsmBasisComplexFromR_dsmRMatrix_eq`, `dsmApprox`,
  `harmonicContOnCl_dsmApprox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00212

open Complex InnerProductSpace Matrix Set
open scoped RealInnerProductSpace

private lemma harmonicAt_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → ℂ → F) {z : ℂ} (hf : ∀ i ∈ s, HarmonicAt (f i) z) :
    HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : HarmonicAt (f a) z := hf a (Finset.mem_insert_self a s)
    have hs' : HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = f a + fun w ↦ ∑ i ∈ s, f i w := by
      ext w
      simp [Finset.sum_insert ha]
    rw [heq]
    exact ha'.add hs'

/-! ### 1. Discrete roots-of-unity and trigonometric orthogonality -/

section TrigOrthogonality

/-- Discrete roots-of-unity orthogonality sum: for `0 < P` and `m : ℤ`,
`∑ j : Fin P, exp (2 * π * I * m * (j + 1) / P)` equals `P` if `(P : ℤ) ∣ m` and `0`
otherwise. -/
theorem sum_exp_two_pi_mul_I_div (P : ℕ) (hP : 0 < P) (m : ℤ) :
    ∑ j : Fin P, Complex.exp (2 * Real.pi * Complex.I * m * ((j : ℕ) + 1 : ℝ) / P) =
      if (P : ℤ) ∣ m then (P : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / P)
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hterm : ∀ j : Fin P,
      Complex.exp (2 * Real.pi * Complex.I * m * ((j : ℕ) + 1 : ℝ) / P) =
        ω ^ ((j : ℕ) + 1) := by
    intro j
    rw [show ω ^ ((j : ℕ) + 1) =
        Complex.exp ((((j : ℕ) + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * m / P)) by
      simpa [ω] using (Complex.exp_nat_mul (2 * Real.pi * Complex.I * m / P) ((j : ℕ) + 1)).symm]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hω : ω = 1 := by
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((P : ℤ) * q : ℤ) / P =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hP_ne]
      rw [show ω = Complex.exp (2 * Real.pi * Complex.I * ((P : ℤ) * q : ℤ) / P) from rfl, hexp]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hω]
  · have hω_ne : ω ≠ 1 := by
      intro hω
      rw [show ω = Complex.exp (2 * Real.pi * Complex.I * m / P) from rfl,
        Complex.exp_eq_one_iff] at hω
      rcases hω with ⟨k, hk⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv_eq : (m : ℂ) / P = k := by
        apply mul_left_cancel₀ h2piI
        calc
          (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / P)
              = 2 * Real.pi * Complex.I * m / P := by ring
          _ = k * (2 * Real.pi * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * k := by ring
      have hm_eq : (m : ℂ) = ((P : ℤ) * k : ℤ) := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact (div_eq_iff hP_ne).mp hdiv_eq |>.trans (mul_comm _ _)
      exact hdiv ⟨k, Int.cast_injective (α := ℂ) hm_eq⟩
    have hωP : ω ^ P = 1 := by
      have hexp : (P : ℂ) * (2 * Real.pi * Complex.I * m / P) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hP_ne]
      rw [show ω ^ P = Complex.exp ((P : ℂ) * (2 * Real.pi * Complex.I * m / P)) by
          simpa [ω] using (Complex.exp_nat_mul (2 * Real.pi * Complex.I * m / P) P).symm,
        hexp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hgeom : (∑ j ∈ Finset.range P, ω ^ j) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hωP, sub_self]
    have hsum0 : ∑ j ∈ Finset.range P, ω ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
    calc
      ∑ j : Fin P, ω ^ ((j : ℕ) + 1)
          = ∑ j : Fin P, ω * ω ^ (j : ℕ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ']
      _ = ω * ∑ j : Fin P, ω ^ (j : ℕ) := (Finset.mul_sum _ _ _).symm
      _ = ω * ∑ j ∈ Finset.range P, ω ^ j := by rw [Fin.sum_univ_eq_sum_range]
      _ = 0 := by rw [hsum0, mul_zero]

private lemma exp_I_mul_int_mul_collocAngle (P : ℕ) (m : ℤ) (j : Fin P) :
    Complex.exp ((((m : ℝ) * collocAngle P j : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * m * ((j : ℕ) + 1 : ℝ) / P) := by
  rw [collocAngle_def]
  congr 1
  push_cast
  ring

/-- For `0 < P` and `m : ℤ`, `∑ j : Fin P, sin (m * collocAngle P j) = 0`. -/
theorem sum_sin_collocAngle (P : ℕ) (hP : 0 < P) (m : ℤ) :
    ∑ j : Fin P, Real.sin (m * collocAngle P j) = 0 := by
  have him : ∀ j : Fin P,
      Real.sin (m * collocAngle P j) =
        (Complex.exp (2 * Real.pi * Complex.I * m * ((j : ℕ) + 1 : ℝ) / P)).im := by
    intro j
    rw [← exp_I_mul_int_mul_collocAngle, Complex.exp_ofReal_mul_I_im]
  simp_rw [him, ← Complex.im_sum, sum_exp_two_pi_mul_I_div P hP m]
  split_ifs <;> simp

/-- For `0 < P` and `m : ℤ`, `∑ j : Fin P, cos (m * collocAngle P j)` equals `P` if `(P : ℤ) ∣ m`
and `0` otherwise. -/
theorem sum_cos_collocAngle (P : ℕ) (hP : 0 < P) (m : ℤ) :
    ∑ j : Fin P, Real.cos (m * collocAngle P j) = if (P : ℤ) ∣ m then (P : ℝ) else 0 := by
  have hre : ∀ j : Fin P,
      Real.cos (m * collocAngle P j) =
        (Complex.exp (2 * Real.pi * Complex.I * m * ((j : ℕ) + 1 : ℝ) / P)).re := by
    intro j
    rw [← exp_I_mul_int_mul_collocAngle, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre, ← Complex.re_sum, sum_exp_two_pi_mul_I_div P hP m]
  split_ifs <;> simp

/-- For `0 < P` and `m n : ℤ`, `∑ j : Fin P, cos (m * θ_j) * cos (n * θ_j)` equals `P` when both
`P ∣ m - n` and `P ∣ m + n`, `P / 2` when exactly one divides, and `0` otherwise. -/
theorem sum_cos_mul_cos_collocAngle (P : ℕ) (hP : 0 < P) (m n : ℤ) :
    ∑ j : Fin P, Real.cos (m * collocAngle P j) * Real.cos (n * collocAngle P j) =
      if (P : ℤ) ∣ m - n ∧ (P : ℤ) ∣ m + n then (P : ℝ)
      else if ((P : ℤ) ∣ m - n ∧ ¬ (P : ℤ) ∣ m + n) ∨
          ((P : ℤ) ∣ m + n ∧ ¬ (P : ℤ) ∣ m - n) then (P : ℝ) / 2
      else 0 := by
  have hprod : ∀ j : Fin P,
      Real.cos (m * collocAngle P j) * Real.cos (n * collocAngle P j) =
        (Real.cos (((m - n : ℤ) : ℝ) * collocAngle P j) +
          Real.cos (((m + n : ℤ) : ℝ) * collocAngle P j)) / 2 := by
    intro j
    rw [show (((m - n : ℤ) : ℝ) * collocAngle P j) =
        (m : ℝ) * collocAngle P j - (n : ℝ) * collocAngle P j by push_cast; ring,
      show (((m + n : ℤ) : ℝ) * collocAngle P j) =
        (m : ℝ) * collocAngle P j + (n : ℝ) * collocAngle P j by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_add_distrib, sum_cos_collocAngle P hP]
  by_cases h1 : (P : ℤ) ∣ m - n <;> by_cases h2 : (P : ℤ) ∣ m + n <;>
    simp [h1, h2]

/-- For `0 < P` and `m n : ℤ`, `∑ j : Fin P, sin (m * θ_j) * sin (n * θ_j)` equals `P / 2` when
`P ∣ m - n` and `¬ P ∣ m + n`, `-P / 2` when `P ∣ m + n` and `¬ P ∣ m - n`, and `0`
otherwise. -/
theorem sum_sin_mul_sin_collocAngle (P : ℕ) (hP : 0 < P) (m n : ℤ) :
    ∑ j : Fin P, Real.sin (m * collocAngle P j) * Real.sin (n * collocAngle P j) =
      if (P : ℤ) ∣ m - n ∧ ¬ (P : ℤ) ∣ m + n then (P : ℝ) / 2
      else if (P : ℤ) ∣ m + n ∧ ¬ (P : ℤ) ∣ m - n then -((P : ℝ) / 2)
      else 0 := by
  have hprod : ∀ j : Fin P,
      Real.sin (m * collocAngle P j) * Real.sin (n * collocAngle P j) =
        (Real.cos (((m - n : ℤ) : ℝ) * collocAngle P j) -
          Real.cos (((m + n : ℤ) : ℝ) * collocAngle P j)) / 2 := by
    intro j
    rw [show (((m - n : ℤ) : ℝ) * collocAngle P j) =
        (m : ℝ) * collocAngle P j - (n : ℝ) * collocAngle P j by push_cast; ring,
      show (((m + n : ℤ) : ℝ) * collocAngle P j) =
        (m : ℝ) * collocAngle P j + (n : ℝ) * collocAngle P j by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_sub_distrib, sum_cos_collocAngle P hP]
  by_cases h1 : (P : ℤ) ∣ m - n <;> by_cases h2 : (P : ℤ) ∣ m + n <;> simp [h1, h2] ; ring

/-- For `0 < P` and `m n : ℤ`, `∑ j : Fin P, sin (m * θ_j) * cos (n * θ_j) = 0`. -/
theorem sum_sin_mul_cos_collocAngle (P : ℕ) (hP : 0 < P) (m n : ℤ) :
    ∑ j : Fin P, Real.sin (m * collocAngle P j) * Real.cos (n * collocAngle P j) = 0 := by
  have hprod : ∀ j : Fin P,
      Real.sin (m * collocAngle P j) * Real.cos (n * collocAngle P j) =
        (Real.sin (((m + n : ℤ) : ℝ) * collocAngle P j) +
          Real.sin (((m - n : ℤ) : ℝ) * collocAngle P j)) / 2 := by
    intro j
    rw [show (((m + n : ℤ) : ℝ) * collocAngle P j) =
        (m : ℝ) * collocAngle P j + (n : ℝ) * collocAngle P j by push_cast; ring,
      show (((m - n : ℤ) : ℝ) * collocAngle P j) =
        (m : ℝ) * collocAngle P j - (n : ℝ) * collocAngle P j by push_cast; ring,
      Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_add_distrib, sum_sin_collocAngle P hP]
  ring

/-- The singular angle `singularAngle N k` coincides with `collocAngle N k`. -/
theorem singularAngle_eq_collocAngle (N : ℕ) (k : Fin N) :
    singularAngle N k = collocAngle N k :=
  rfl

/-- For `0 < N` and `m : ℤ`, `∑ k : Fin N, sin (m * singularAngle N k) = 0`. -/
theorem sum_sin_singularAngle (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ k : Fin N, Real.sin (m * singularAngle N k) = 0 := by
  simp_rw [singularAngle_eq_collocAngle]
  exact sum_sin_collocAngle N hN m

/-- For `0 < N` and `m : ℤ`, `∑ k : Fin N, cos (m * singularAngle N k)` equals `N` if
`(N : ℤ) ∣ m` and `0` otherwise. -/
theorem sum_cos_singularAngle (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ k : Fin N, Real.cos (m * singularAngle N k) = if (N : ℤ) ∣ m then (N : ℝ) else 0 := by
  simp_rw [singularAngle_eq_collocAngle]
  exact sum_cos_collocAngle N hN m

/-- Specialization of `sum_cos_mul_cos_collocAngle` to `singularAngle N`. -/
theorem sum_cos_mul_cos_singularAngle (N : ℕ) (hN : 0 < N) (m n : ℤ) :
    ∑ k : Fin N, Real.cos (m * singularAngle N k) * Real.cos (n * singularAngle N k) =
      if (N : ℤ) ∣ m - n ∧ (N : ℤ) ∣ m + n then (N : ℝ)
      else if ((N : ℤ) ∣ m - n ∧ ¬ (N : ℤ) ∣ m + n) ∨
          ((N : ℤ) ∣ m + n ∧ ¬ (N : ℤ) ∣ m - n) then (N : ℝ) / 2
      else 0 := by
  simp_rw [singularAngle_eq_collocAngle]
  exact sum_cos_mul_cos_collocAngle N hN m n

/-- Specialization of `sum_sin_mul_sin_collocAngle` to `singularAngle N`. -/
theorem sum_sin_mul_sin_singularAngle (N : ℕ) (hN : 0 < N) (m n : ℤ) :
    ∑ k : Fin N, Real.sin (m * singularAngle N k) * Real.sin (n * singularAngle N k) =
      if (N : ℤ) ∣ m - n ∧ ¬ (N : ℤ) ∣ m + n then (N : ℝ) / 2
      else if (N : ℤ) ∣ m + n ∧ ¬ (N : ℤ) ∣ m - n then -((N : ℝ) / 2)
      else 0 := by
  simp_rw [singularAngle_eq_collocAngle]
  exact sum_sin_mul_sin_collocAngle N hN m n

/-- Specialization of `sum_sin_mul_cos_collocAngle` to `singularAngle N`. -/
theorem sum_sin_mul_cos_singularAngle (N : ℕ) (hN : 0 < N) (m n : ℤ) :
    ∑ k : Fin N, Real.sin (m * singularAngle N k) * Real.cos (n * singularAngle N k) = 0 := by
  simp_rw [singularAngle_eq_collocAngle]
  exact sum_sin_mul_cos_collocAngle N hN m n

end TrigOrthogonality

/-! ### 2. Cosine and sine pole vectors and `ℓ²` orthogonality -/

section CosineSineVectors

/-- The cosine pole vector `c_j = (cos (j φ_k))_{k=0}^{N-1}` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def dsmCosVec (N : ℕ) (j : ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦ Real.cos (j * singularAngle N k)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmCosVec`. -/
theorem dsmCosVec_def (N : ℕ) (j : ℤ) :
    dsmCosVec N j = WithLp.toLp 2 fun k : Fin N ↦ Real.cos (j * singularAngle N k) :=
  rfl

@[simp, grind =]
theorem dsmCosVec_apply (N : ℕ) (j : ℤ) (k : Fin N) :
    dsmCosVec N j k = Real.cos (j * singularAngle N k) :=
  rfl

/-- The sine pole vector `s_j = (sin (j φ_k))_{k=0}^{N-1}` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def dsmSinVec (N : ℕ) (j : ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦ Real.sin (j * singularAngle N k)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmSinVec`. -/
theorem dsmSinVec_def (N : ℕ) (j : ℤ) :
    dsmSinVec N j = WithLp.toLp 2 fun k : Fin N ↦ Real.sin (j * singularAngle N k) :=
  rfl

@[simp, grind =]
theorem dsmSinVec_apply (N : ℕ) (j : ℤ) (k : Fin N) :
    dsmSinVec N j k = Real.sin (j * singularAngle N k) :=
  rfl

private lemma inner_euclideanSpace_eq_sum {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪u, v⟫_ℝ = ∑ k : Fin N, u k * v k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma not_dvd_of_abs_lt {N : ℕ} {x : ℤ} (h1 : -(N : ℤ) < x) (h2 : x < N)
    (hx : x ≠ 0) : ¬ (N : ℤ) ∣ x := by
  rintro ⟨q, rfl⟩
  have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have : (N : ℤ) * q ≤ -(N : ℤ) := by nlinarith
    omega
  · simp at hx
  · have : (N : ℤ) ≤ (N : ℤ) * q := by nlinarith
    omega

/-- Orthogonality of distinct cosine pole vectors `c_j` and `c_{j'}` for
`0 ≤ j, j' ≤ (N - 1) / 2` with `j ≠ j'`. -/
theorem inner_dsmCosVec_dsmCosVec {N : ℕ} (hN : 0 < N) {j j' : ℤ}
    (hj0 : 0 ≤ j) (hj : j ≤ ((N : ℤ) - 1) / 2)
    (hj'0 : 0 ≤ j') (hj' : j' ≤ ((N : ℤ) - 1) / 2) (hne : j ≠ j') :
    ⟪dsmCosVec N j, dsmCosVec N j'⟫_ℝ = 0 := by
  rw [inner_euclideanSpace_eq_sum]
  simp_rw [dsmCosVec_apply]
  rw [sum_cos_mul_cos_singularAngle N hN]
  have hndiv1 : ¬ (N : ℤ) ∣ j - j' := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hndiv2 : ¬ (N : ℤ) ∣ j + j' := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  simp [hndiv1, hndiv2]

/-- Orthogonality of distinct sine pole vectors `s_j` and `s_{j'}` for
`0 ≤ j, j' ≤ (N - 1) / 2` with `j ≠ j'`. -/
theorem inner_dsmSinVec_dsmSinVec {N : ℕ} (hN : 0 < N) {j j' : ℤ}
    (hj0 : 0 ≤ j) (hj : j ≤ ((N : ℤ) - 1) / 2)
    (hj'0 : 0 ≤ j') (hj' : j' ≤ ((N : ℤ) - 1) / 2) (hne : j ≠ j') :
    ⟪dsmSinVec N j, dsmSinVec N j'⟫_ℝ = 0 := by
  rw [inner_euclideanSpace_eq_sum]
  simp_rw [dsmSinVec_apply]
  rw [sum_sin_mul_sin_singularAngle N hN]
  have hndiv1 : ¬ (N : ℤ) ∣ j - j' := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hndiv2 : ¬ (N : ℤ) ∣ j + j' := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  simp [hndiv1, hndiv2]

/-- Every cosine pole vector `c_j` is orthogonal to every sine pole vector `s_{j'}` for
`0 < N`. -/
theorem inner_dsmCosVec_dsmSinVec (N : ℕ) (hN : 0 < N) (j j' : ℤ) :
    ⟪dsmCosVec N j, dsmSinVec N j'⟫_ℝ = 0 := by
  rw [inner_euclideanSpace_eq_sum]
  simp_rw [dsmCosVec_apply, dsmSinVec_apply]
  calc
    ∑ k : Fin N, Real.cos (j * singularAngle N k) * Real.sin (j' * singularAngle N k)
        = ∑ k : Fin N, Real.sin (j' * singularAngle N k) * Real.cos (j * singularAngle N k) := by
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = 0 := sum_sin_mul_cos_singularAngle N hN j' j

/-- Euclidean norm of `dsmCosVec N 0`: `‖c_0‖ = √N`. -/
theorem norm_dsmCosVec_zero (N : ℕ) : ‖dsmCosVec N 0‖ = Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [dsmCosVec_apply]

/-- Euclidean norm of `dsmCosVec N j` for `1 ≤ j ≤ (N - 1) / 2`: `‖c_j‖ = √(N / 2)`. -/
theorem norm_dsmCosVec_eq {N : ℕ} (hN : 0 < N) {j : ℤ}
    (hj1 : 1 ≤ j) (hj : j ≤ ((N : ℤ) - 1) / 2) :
    ‖dsmCosVec N j‖ = Real.sqrt ((N : ℝ) / 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, sq, dsmCosVec_apply, sum_cos_mul_cos_singularAngle N hN]
  have hndiv2 : ¬ (N : ℤ) ∣ j + j := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  simp [hndiv2]

/-- Euclidean norm of `dsmSinVec N j` for `1 ≤ j ≤ (N - 1) / 2`: `‖s_j‖ = √(N / 2)`. -/
theorem norm_dsmSinVec_eq {N : ℕ} (hN : 0 < N) {j : ℤ}
    (hj1 : 1 ≤ j) (hj : j ≤ ((N : ℤ) - 1) / 2) :
    ‖dsmSinVec N j‖ = Real.sqrt ((N : ℝ) / 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, sq, dsmSinVec_apply, sum_sin_mul_sin_singularAngle N hN]
  have hndiv2 : ¬ (N : ℤ) ∣ j + j := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  simp [hndiv2]

/-- Index reflection symmetry for cosine pole vectors: `c_{N - j} = c_j`. -/
theorem dsmCosVec_sub (N : ℕ) (j : ℤ) : dsmCosVec N (N - j) = dsmCosVec N j := by
  ext k
  simp only [dsmCosVec_apply]
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos k)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hang : (((N : ℤ) - j : ℤ) : ℝ) * singularAngle N k =
      -((j : ℝ) * singularAngle N k) + ((k : ℕ) + 1 : ℕ) * (2 * Real.pi) := by
    rw [singularAngle_def]
    push_cast
    field_simp [hN_ne]
    ring
  rw [hang, Real.cos_periodic.nat_mul, Real.cos_neg]

/-- Index reflection antisymmetry for sine pole vectors: `s_{N - j} = -s_j`. -/
theorem dsmSinVec_sub (N : ℕ) (j : ℤ) : dsmSinVec N (N - j) = -dsmSinVec N j := by
  ext k
  simp only [dsmSinVec_apply, PiLp.neg_apply]
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos k)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hang : (((N : ℤ) - j : ℤ) : ℝ) * singularAngle N k =
      -((j : ℝ) * singularAngle N k) + ((k : ℕ) + 1 : ℕ) * (2 * Real.pi) := by
    rw [singularAngle_def]
    push_cast
    field_simp [hN_ne]
    ring
  rw [hang, Real.sin_periodic.nat_mul, Real.sin_neg]

end CosineSineVectors

/-! ### 3. Explicit QR factorization of `B` and uniqueness -/

section ExplicitQR

/-- Explicit orthogonal factor `Q ∈ ℝ^{N × N}` in the QR decomposition of `dsmBMatrix N (N - 1)`:
column `0` is `c_0 / √N`, odd column `i = 2m - 1` is `s_m / √(N / 2)`, and even nonzero column
`i = 2m` is `c_m / √(N / 2)`. -/
noncomputable def dsmQMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    if i.val = 0 then 1 / Real.sqrt N
    else if i.val % 2 = 0 then
      Real.cos (((i.val + 1) / 2 : ℕ) * singularAngle N k) / Real.sqrt ((N : ℝ) / 2)
    else
      Real.sin (((i.val + 1) / 2 : ℕ) * singularAngle N k) / Real.sqrt ((N : ℝ) / 2)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmQMatrix`. -/
theorem dsmQMatrix_def (N : ℕ) :
    dsmQMatrix N = Matrix.of fun k i ↦
      if i.val = 0 then 1 / Real.sqrt N
      else if i.val % 2 = 0 then
        Real.cos (((i.val + 1) / 2 : ℕ) * singularAngle N k) / Real.sqrt ((N : ℝ) / 2)
      else
        Real.sin (((i.val + 1) / 2 : ℕ) * singularAngle N k) / Real.sqrt ((N : ℝ) / 2) :=
  rfl

@[simp, grind =]
theorem dsmQMatrix_apply (N : ℕ) (k i : Fin N) :
    dsmQMatrix N k i =
      if i.val = 0 then 1 / Real.sqrt N
      else if i.val % 2 = 0 then
        Real.cos (((i.val + 1) / 2 : ℕ) * singularAngle N k) / Real.sqrt ((N : ℝ) / 2)
      else
        Real.sin (((i.val + 1) / 2 : ℕ) * singularAngle N k) / Real.sqrt ((N : ℝ) / 2) :=
  rfl

private noncomputable def dsmQCol (N : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  if i.val = 0 then (1 / Real.sqrt N) • dsmCosVec N 0
  else if i.val % 2 = 0 then
    (1 / Real.sqrt ((N : ℝ) / 2)) • dsmCosVec N ((i.val + 1) / 2 : ℕ)
  else
    (1 / Real.sqrt ((N : ℝ) / 2)) • dsmSinVec N ((i.val + 1) / 2 : ℕ)

private lemma dsmQCol_apply (N : ℕ) (k i : Fin N) :
    dsmQCol N i k = dsmQMatrix N k i := by
  rw [dsmQMatrix_apply, dsmQCol]
  split_ifs
  · simp [dsmCosVec_apply]
  · simp only [PiLp.smul_apply, smul_eq_mul, dsmCosVec_apply, Int.cast_natCast, div_eq_inv_mul]
    ring
  · simp only [PiLp.smul_apply, smul_eq_mul, dsmSinVec_apply, Int.cast_natCast, div_eq_inv_mul]
    ring

/-- For odd `N`, the columns of `dsmQMatrix N` are orthonormal: `Qᵀ * Q = 1`. -/
theorem dsmQMatrix_transpose_mul_self {N : ℕ} (hN : Odd N) :
    (dsmQMatrix N)ᵀ * dsmQMatrix N = 1 := by
  have hN_pos : 0 < N := hN.pos
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN2_real : (0 : ℝ) < (N : ℝ) / 2 := half_pos hN_real
  rcases hN with ⟨K, rfl⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      ∑ k : Fin (2 * K + 1), (dsmQMatrix (2 * K + 1))ᵀ i k * dsmQMatrix (2 * K + 1) k j =
        ⟪dsmQCol (2 * K + 1) i, dsmQCol (2 * K + 1) j⟫_ℝ := by
    rw [inner_euclideanSpace_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply, dsmQCol_apply, dsmQCol_apply]
  rw [hinner]
  have hm_le : ∀ a : Fin (2 * K + 1),
      (((a.val + 1) / 2 : ℕ) : ℤ) ≤ (((2 * K + 1 : ℕ) : ℤ) - 1) / 2 := fun a ↦ by
    omega
  have hm_ge : ∀ a : Fin (2 * K + 1), a.val ≠ 0 → (1 : ℤ) ≤ ((a.val + 1) / 2 : ℕ) :=
    fun a ha ↦ by omega
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, dsmQCol]
    split_ifs with h0 heven
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_dsmCosVec_zero]
      field_simp [Real.sqrt_ne_zero'.mpr hN_real]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_dsmCosVec_eq hN_pos (hm_ge i h0) (hm_le i)]
      field_simp [Real.sqrt_ne_zero'.mpr hN2_real]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_dsmSinVec_eq hN_pos (hm_ge i h0) (hm_le i)]
      field_simp [Real.sqrt_ne_zero'.mpr hN2_real]
  · simp only [hij, ↓reduceIte, dsmQCol]
    have hneq_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact absurd (hi0.trans hj0.symm) hneq_val
    · by_cases hjeven : j.val % 2 = 0
      · simp only [hi0, ↓reduceIte, hj0, hjeven, real_inner_smul_left, real_inner_smul_right]
        rw [inner_dsmCosVec_dsmCosVec hN_pos (le_refl 0) (by omega) (by omega) (hm_le j)
          (by omega), mul_zero, mul_zero]
      · simp only [hi0, ↓reduceIte, hj0, hjeven, real_inner_smul_left, real_inner_smul_right]
        rw [inner_dsmCosVec_dsmSinVec (2 * K + 1) hN_pos, mul_zero, mul_zero]
    · by_cases hieven : i.val % 2 = 0
      · simp only [hi0, ↓reduceIte, hj0, hieven, real_inner_smul_left, real_inner_smul_right]
        rw [inner_dsmCosVec_dsmCosVec hN_pos (by omega) (hm_le i) (le_refl 0) (by omega)
          (by omega), mul_zero, mul_zero]
      · simp only [hi0, ↓reduceIte, hj0, hieven, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm, inner_dsmCosVec_dsmSinVec (2 * K + 1) hN_pos, mul_zero, mul_zero]
    · by_cases hieven : i.val % 2 = 0 <;> by_cases hjeven : j.val % 2 = 0
      · simp only [hi0, hj0, hieven, hjeven, ↓reduceIte, real_inner_smul_left,
          real_inner_smul_right]
        rw [inner_dsmCosVec_dsmCosVec hN_pos (by omega) (hm_le i) (by omega) (hm_le j)
          (by omega), mul_zero, mul_zero]
      · simp only [hi0, hj0, hieven, hjeven, ↓reduceIte, real_inner_smul_left,
          real_inner_smul_right]
        rw [inner_dsmCosVec_dsmSinVec (2 * K + 1) hN_pos, mul_zero, mul_zero]
      · simp only [hi0, hj0, hieven, hjeven, ↓reduceIte, real_inner_smul_left,
          real_inner_smul_right]
        rw [real_inner_comm, inner_dsmCosVec_dsmSinVec (2 * K + 1) hN_pos, mul_zero, mul_zero]
      · simp only [hi0, hj0, hieven, hjeven, ↓reduceIte, real_inner_smul_left,
          real_inner_smul_right]
        rw [inner_dsmSinVec_dsmSinVec hN_pos (by omega) (hm_le i) (by omega) (hm_le j)
          (by omega), mul_zero, mul_zero]

/-- For odd `N`, `dsmQMatrix N` lies in `Matrix.unitaryGroup (Fin N) ℝ`. -/
theorem dsmQMatrix_mem_unitaryGroup {N : ℕ} (hN : Odd N) :
    dsmQMatrix N ∈ Matrix.unitaryGroup (Fin N) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact dsmQMatrix_transpose_mul_self hN

/-- Explicit upper-trapezoidal factor `R ∈ ℝ^{N × (2(N - 1) + 1)}` in the QR decomposition of
`dsmBMatrix N (N - 1)`: row `0` has `√N` at col `0`; odd row `i = 2m - 1` has `√(N / 2)` at col
`i` and `-√(N / 2)` at col `2N - 2 - i`; even nonzero row `i = 2m` has `√(N / 2)` at col `i`
and `√(N / 2)` at col `2N - i`. -/
noncomputable def dsmRMatrix (N : ℕ) : Matrix (Fin N) (Fin (2 * (N - 1) + 1)) ℝ :=
  Matrix.of fun i p ↦
    if i.val = 0 then
      if p.val = 0 then Real.sqrt N else 0
    else if i.val % 2 = 0 then
      if p.val = i.val ∨ p.val = 2 * N - i.val then Real.sqrt ((N : ℝ) / 2) else 0
    else
      if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
      else if p.val = 2 * N - 2 - i.val then -Real.sqrt ((N : ℝ) / 2)
      else 0

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmRMatrix`. -/
theorem dsmRMatrix_def (N : ℕ) :
    dsmRMatrix N = Matrix.of fun i p ↦
      if i.val = 0 then
        if p.val = 0 then Real.sqrt N else 0
      else if i.val % 2 = 0 then
        if p.val = i.val ∨ p.val = 2 * N - i.val then Real.sqrt ((N : ℝ) / 2) else 0
      else
        if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
        else if p.val = 2 * N - 2 - i.val then -Real.sqrt ((N : ℝ) / 2)
        else 0 :=
  rfl

@[simp, grind =]
theorem dsmRMatrix_apply (N : ℕ) (i : Fin N) (p : Fin (2 * (N - 1) + 1)) :
    dsmRMatrix N i p =
      if i.val = 0 then
        if p.val = 0 then Real.sqrt N else 0
      else if i.val % 2 = 0 then
        if p.val = i.val ∨ p.val = 2 * N - i.val then Real.sqrt ((N : ℝ) / 2) else 0
      else
        if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
        else if p.val = 2 * N - 2 - i.val then -Real.sqrt ((N : ℝ) / 2)
        else 0 :=
  rfl

/-- `dsmRMatrix N` is upper trapezoidal for every `N : ℕ`. -/
theorem isUpperTrapezoidal_dsmRMatrix (N : ℕ) : (dsmRMatrix N).IsUpperTrapezoidal := by
  rw [Matrix.isUpperTrapezoidal_iff]
  intro i p hpi
  rw [dsmRMatrix_apply]
  have hiN : i.val < N := i.isLt
  by_cases h0 : i.val = 0
  · omega
  · by_cases heven : i.val % 2 = 0
    · have h1 : p.val ≠ i.val := by omega
      have h2 : p.val ≠ 2 * N - i.val := by omega
      simp [h0, heven, h1, h2]
    · have h1 : p.val ≠ i.val := by omega
      have h2 : p.val ≠ 2 * N - 2 - i.val := by omega
      simp [h0, heven, h1, h2]

/-- For `0 < N`, every diagonal entry of `dsmRMatrix N` is strictly positive. -/
theorem dsmRMatrix_diag_pos {N : ℕ} (hN : 0 < N) (i : Fin N) :
    0 < dsmRMatrix N i ⟨i.val, by omega⟩ := by
  rw [dsmRMatrix_apply]
  by_cases h0 : i.val = 0
  · simp [h0, hN]
  · by_cases heven : i.val % 2 = 0
    · simp [h0, heven, hN]
    · simp [h0, heven, hN]

/-- For odd `N`, `dsmBMatrix N (N - 1) = dsmQMatrix N * dsmRMatrix N`. -/
theorem dsmBMatrix_eq_dsmQMatrix_mul_dsmRMatrix {N : ℕ} (hN : Odd N) :
    dsmBMatrix N (N - 1) = dsmQMatrix N * dsmRMatrix N := by
  have hN_pos : 0 < N := hN.pos
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN2_real : (0 : ℝ) < (N : ℝ) / 2 := half_pos hN_real
  have hsqN : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr hN_real
  have hsqN2 : Real.sqrt ((N : ℝ) / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hN2_real
  rcases hN with ⟨K, rfl⟩
  ext k p
  have hp_lt : p.val < 2 * (2 * K + 1 - 1) + 1 := p.isLt
  rw [dsmBMatrix_apply, Matrix.mul_apply]
  by_cases hp0 : p.val = 0
  · let i₀ : Fin (2 * K + 1) := ⟨0, by omega⟩
    have hsingle :
        ∑ i : Fin (2 * K + 1), dsmQMatrix (2 * K + 1) k i * dsmRMatrix (2 * K + 1) i p =
          dsmQMatrix (2 * K + 1) k i₀ * dsmRMatrix (2 * K + 1) i₀ p := by
      refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hi_lt : i.val < 2 * K + 1 := i.isLt
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext (by simpa [i₀] using h))
      rw [dsmRMatrix_apply]
      by_cases heven : i.val % 2 = 0
      · have hne1 : p.val ≠ i.val := by omega
        have hne2 : p.val ≠ 2 * (2 * K + 1) - i.val := by omega
        simp [hi0, heven, hne1, hne2]
      · have hne1 : p.val ≠ i.val := by omega
        have hne2 : p.val ≠ 2 * (2 * K + 1) - 2 - i.val := by omega
        simp [hi0, heven, hne1, hne2]
    rw [hsingle, dsmQMatrix_apply, dsmRMatrix_apply]
    have hone : (1 : ℕ) / 2 = 0 := rfl
    simp only [i₀, hp0, ↓reduceIte, Nat.zero_mod, Nat.zero_add, hone, Nat.cast_zero, zero_mul,
      Real.cos_zero]
    exact (div_mul_cancel₀ 1 hsqN).symm
  · by_cases hpN : p.val < 2 * K + 1
    · let i₀ : Fin (2 * K + 1) := ⟨p.val, hpN⟩
      have hsingle :
          ∑ i : Fin (2 * K + 1), dsmQMatrix (2 * K + 1) k i * dsmRMatrix (2 * K + 1) i p =
            dsmQMatrix (2 * K + 1) k i₀ * dsmRMatrix (2 * K + 1) i₀ p := by
        refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        have hi_lt : i.val < 2 * K + 1 := i.isLt
        have hi_ne : i.val ≠ p.val := fun h ↦ hi (Fin.ext (by simpa [i₀] using h))
        rw [dsmRMatrix_apply]
        by_cases hi0 : i.val = 0
        · simp [hi0, hp0]
        · by_cases heven : i.val % 2 = 0
          · have hne2 : p.val ≠ 2 * (2 * K + 1) - i.val := by omega
            simp [hi0, heven, hi_ne.symm, hne2]
          · have hne2 : p.val ≠ 2 * (2 * K + 1) - 2 - i.val := by omega
            simp [hi0, heven, hi_ne.symm, hne2]
      rw [hsingle, dsmQMatrix_apply, dsmRMatrix_apply]
      by_cases hpeven : p.val % 2 = 0
      · simp only [i₀, hp0, hpeven, ↓reduceIte, true_or]
        exact (div_mul_cancel₀ _ hsqN2).symm
      · simp only [i₀, hp0, hpeven, ↓reduceIte]
        exact (div_mul_cancel₀ _ hsqN2).symm
    · by_cases hpeven : p.val % 2 = 0
      · let i₀ : Fin (2 * K + 1) := ⟨2 * (2 * K + 1) - p.val, by omega⟩
        have hsingle :
            ∑ i : Fin (2 * K + 1), dsmQMatrix (2 * K + 1) k i * dsmRMatrix (2 * K + 1) i p =
              dsmQMatrix (2 * K + 1) k i₀ * dsmRMatrix (2 * K + 1) i₀ p := by
          refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
          have hi_lt : i.val < 2 * K + 1 := i.isLt
          have hi_ne : i.val ≠ 2 * (2 * K + 1) - p.val :=
            fun h ↦ hi (Fin.ext (by simpa [i₀] using h))
          rw [dsmRMatrix_apply]
          by_cases hi0 : i.val = 0
          · simp [hi0, hp0]
          · by_cases heven : i.val % 2 = 0
            · have hne1 : p.val ≠ i.val := by omega
              have hne2 : p.val ≠ 2 * (2 * K + 1) - i.val := by omega
              simp [hi0, heven, hne1, hne2]
            · have hne1 : p.val ≠ i.val := by omega
              have hne2 : p.val ≠ 2 * (2 * K + 1) - 2 - i.val := by omega
              simp [hi0, heven, hne1, hne2]
        rw [hsingle, dsmQMatrix_apply, dsmRMatrix_apply]
        have hi₀0 : i₀.val ≠ 0 := by dsimp [i₀]; omega
        have hi₀even : i₀.val % 2 = 0 := by dsimp [i₀]; omega
        have hi₀p : p.val = i₀.val ∨ p.val = 2 * (2 * K + 1) - i₀.val := by
          right; dsimp [i₀]; omega
        simp only [hi₀0, ↓reduceIte, hi₀even, hpeven, hi₀p]
        rw [div_mul_cancel₀ _ hsqN2]
        have hm : (i₀.val + 1) / 2 = (2 * K + 1) - (p.val + 1) / 2 := by dsimp [i₀]; omega
        have hm_le : (p.val + 1) / 2 ≤ 2 * K + 1 := by omega
        have hcos := congrArg (fun v ↦ v k) (dsmCosVec_sub (2 * K + 1) ((p.val + 1) / 2 : ℕ))
        rw [← Nat.cast_sub hm_le] at hcos
        simp only [dsmCosVec_apply, Int.cast_natCast] at hcos
        rw [hm]
        exact hcos.symm
      · let i₀ : Fin (2 * K + 1) := ⟨2 * (2 * K + 1) - 2 - p.val, by omega⟩
        have hsingle :
            ∑ i : Fin (2 * K + 1), dsmQMatrix (2 * K + 1) k i * dsmRMatrix (2 * K + 1) i p =
              dsmQMatrix (2 * K + 1) k i₀ * dsmRMatrix (2 * K + 1) i₀ p := by
          refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
          have hi_lt : i.val < 2 * K + 1 := i.isLt
          have hi_ne : i.val ≠ 2 * (2 * K + 1) - 2 - p.val :=
            fun h ↦ hi (Fin.ext (by simpa [i₀] using h))
          rw [dsmRMatrix_apply]
          by_cases hi0 : i.val = 0
          · simp [hi0, hp0]
          · by_cases heven : i.val % 2 = 0
            · have hne1 : p.val ≠ i.val := by omega
              have hne2 : p.val ≠ 2 * (2 * K + 1) - i.val := by omega
              simp [hi0, heven, hne1, hne2]
            · have hne1 : p.val ≠ i.val := by omega
              have hne2 : p.val ≠ 2 * (2 * K + 1) - 2 - i.val := by omega
              simp [hi0, heven, hne1, hne2]
        rw [hsingle, dsmQMatrix_apply, dsmRMatrix_apply]
        have hi₀0 : i₀.val ≠ 0 := by dsimp [i₀]; omega
        have hi₀even : i₀.val % 2 ≠ 0 := by dsimp [i₀]; omega
        have hi₀p1 : 2 * (2 * K + 1) - 2 - i₀.val ≠ i₀.val := by dsimp [i₀]; omega
        have hi₀p2 : p.val = 2 * (2 * K + 1) - 2 - i₀.val := by dsimp [i₀]; omega
        simp only [hi₀0, ↓reduceIte, hi₀even, hpeven]
        simp only [hi₀p2, hi₀p1, ↓reduceIte]
        rw [mul_neg, div_mul_cancel₀ _ hsqN2]
        have hm : (i₀.val + 1) / 2 = (2 * K + 1) - (p.val + 1) / 2 := by dsimp [i₀]; omega
        have hm_le : (p.val + 1) / 2 ≤ 2 * K + 1 := by omega
        have hsin := congrArg (fun v ↦ v k) (dsmSinVec_sub (2 * K + 1) ((p.val + 1) / 2 : ℕ))
        rw [← Nat.cast_sub hm_le] at hsin
        simp only [dsmSinVec_apply, PiLp.neg_apply, Int.cast_natCast] at hsin
        rw [← hi₀p2, hm]
        linarith [hsin]

/-- Uniqueness of the positive-diagonal QR factorization of `dsmBMatrix N (N - 1)` for odd `N`:
any orthogonal `Qmat` and upper-trapezoidal `Rmat` with strictly positive diagonal satisfying
`dsmBMatrix N (N - 1) = Qmat * Rmat` must coincide with `(dsmQMatrix N, dsmRMatrix N)`. -/
theorem eq_dsmQMatrix_and_dsmRMatrix_of_qr {N : ℕ} (hN : Odd N)
    {Qmat : Matrix (Fin N) (Fin N) ℝ} {Rmat : Matrix (Fin N) (Fin (2 * (N - 1) + 1)) ℝ}
    (hQ : Qmat ∈ Matrix.unitaryGroup (Fin N) ℝ)
    (hR_trap : Rmat.IsUpperTrapezoidal)
    (hR_pos : ∀ i : Fin N, 0 < Rmat i ⟨i.val, by omega⟩)
    (hB : dsmBMatrix N (N - 1) = Qmat * Rmat) :
    Qmat = dsmQMatrix N ∧ Rmat = dsmRMatrix N := by
  have hN_pos : 0 < N := hN.pos
  have hN_le : N ≤ 2 * (N - 1) + 1 := by omega
  let B₀ : Matrix (Fin N) (Fin N) ℝ := (dsmBMatrix N (N - 1)).submatrix id (Fin.castLE hN_le)
  let R₀ : Matrix (Fin N) (Fin N) ℝ := Rmat.submatrix id (Fin.castLE hN_le)
  let R₀' : Matrix (Fin N) (Fin N) ℝ := (dsmRMatrix N).submatrix id (Fin.castLE hN_le)
  have hQ_cols : Qmat.IsUnitaryCols := Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ
  have hQ'_cols : (dsmQMatrix N).IsUnitaryCols :=
    Matrix.IsUnitaryCols.of_mem_unitaryGroup (dsmQMatrix_mem_unitaryGroup hN)
  have hR₀_tri : R₀.IsUpperTriangular :=
    fun _ _ hji ↦ (Matrix.isUpperTrapezoidal_iff.mp hR_trap) _ _ (by simpa using hji)
  have hR₀'_tri : R₀'.IsUpperTriangular :=
    fun _ _ hji ↦ (Matrix.isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_dsmRMatrix N)) _ _
      (by simpa using hji)
  have hR₀_pos : ∀ i : Fin N, 0 < R₀ i i := fun i ↦ hR_pos i
  have hR₀'_pos : ∀ i : Fin N, 0 < R₀' i i := fun i ↦ dsmRMatrix_diag_pos hN_pos i
  have hB₀ : B₀ = Qmat * R₀ := by
    ext i j
    simp only [B₀, R₀, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact congrFun (congrFun hB i) (Fin.castLE hN_le j)
  have hB₀' : B₀ = dsmQMatrix N * R₀' := by
    ext i j
    simp only [B₀, R₀', Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact congrFun (congrFun (dsmBMatrix_eq_dsmQMatrix_mul_dsmRMatrix hN) i) (Fin.castLE hN_le j)
  have hQ_eq : Qmat = dsmQMatrix N :=
    (Matrix.thin_qr_unique hQ_cols hR₀_tri hR₀_pos hB₀ hQ'_cols hR₀'_tri hR₀'_pos hB₀').1
  refine ⟨hQ_eq, ?_⟩
  have hQ_mul : Qmatᵀ * Qmat = 1 := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      ← Matrix.mem_unitaryGroup_iff']
  have hQ'_mul : (dsmQMatrix N)ᵀ * dsmQMatrix N = 1 := dsmQMatrix_transpose_mul_self hN
  calc
    Rmat = (Qmatᵀ * Qmat) * Rmat := by rw [hQ_mul, Matrix.one_mul]
    _ = Qmatᵀ * (Qmat * Rmat) := Matrix.mul_assoc _ _ _
    _ = (dsmQMatrix N)ᵀ * dsmBMatrix N (N - 1) := by rw [← hB, hQ_eq]
    _ = (dsmQMatrix N)ᵀ * (dsmQMatrix N * dsmRMatrix N) := by
      rw [dsmBMatrix_eq_dsmQMatrix_mul_dsmRMatrix hN]
    _ = ((dsmQMatrix N)ᵀ * dsmQMatrix N) * dsmRMatrix N := (Matrix.mul_assoc _ _ _).symm
    _ = dsmRMatrix N := by rw [hQ'_mul, Matrix.one_mul]

end ExplicitQR

/-! ### 4. Explicit `D_N⁻¹ R D`, DSM-QR basis functions, and approximate solution -/

section ExplicitBasis

/-- Explicit formula for the scaled QR factor `D_N⁻¹ R D ∈ ℝ^{N × (2(N - 1) + 1)}` with
`κ = ρ / R`. -/
noncomputable def dsmDInvRMulD (ρ R : ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin (2 * (N - 1) + 1)) ℝ :=
  Matrix.of fun i p ↦
    if i.val = 0 then
      if p.val = 0 then Real.sqrt N else 0
    else if i.val % 2 = 0 then
      if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
      else if p.val = 2 * N - i.val then
        Real.sqrt ((N : ℝ) / 2) * (ρ / R) ^ ((p.val + 1) / 2 - (i.val + 1) / 2)
      else 0
    else
      if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
      else if p.val = 2 * N - 2 - i.val then
        -(Real.sqrt ((N : ℝ) / 2) * (ρ / R) ^ ((p.val + 1) / 2 - (i.val + 1) / 2))
      else 0

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmDInvRMulD`. -/
theorem dsmDInvRMulD_def (ρ R : ℝ) (N : ℕ) :
    dsmDInvRMulD ρ R N = Matrix.of fun i p ↦
      if i.val = 0 then
        if p.val = 0 then Real.sqrt N else 0
      else if i.val % 2 = 0 then
        if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
        else if p.val = 2 * N - i.val then
          Real.sqrt ((N : ℝ) / 2) * (ρ / R) ^ ((p.val + 1) / 2 - (i.val + 1) / 2)
        else 0
      else
        if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
        else if p.val = 2 * N - 2 - i.val then
          -(Real.sqrt ((N : ℝ) / 2) * (ρ / R) ^ ((p.val + 1) / 2 - (i.val + 1) / 2))
        else 0 :=
  rfl

@[simp, grind =]
theorem dsmDInvRMulD_apply (ρ R : ℝ) (N : ℕ) (i : Fin N) (p : Fin (2 * (N - 1) + 1)) :
    dsmDInvRMulD ρ R N i p =
      if i.val = 0 then
        if p.val = 0 then Real.sqrt N else 0
      else if i.val % 2 = 0 then
        if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
        else if p.val = 2 * N - i.val then
          Real.sqrt ((N : ℝ) / 2) * (ρ / R) ^ ((p.val + 1) / 2 - (i.val + 1) / 2)
        else 0
      else
        if p.val = i.val then Real.sqrt ((N : ℝ) / 2)
        else if p.val = 2 * N - 2 - i.val then
          -(Real.sqrt ((N : ℝ) / 2) * (ρ / R) ^ ((p.val + 1) / 2 - (i.val + 1) / 2))
        else 0 :=
  rfl

/-- For `0 < ρ`, `0 < R`, and odd `N`,
`(dsmDLeadingMatrix ρ R N)⁻¹ * dsmRMatrix N * dsmDMatrix ρ R (N - 1) = dsmDInvRMulD ρ R N`. -/
theorem dsmDLeadingMatrix_inv_mul_dsmRMatrix_mul_dsmDMatrix {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) {N : ℕ} (hN : Odd N) :
    (dsmDLeadingMatrix ρ R N)⁻¹ * dsmRMatrix N * dsmDMatrix ρ R (N - 1) =
      dsmDInvRMulD ρ R N := by
  have hinv_cancel : ∀ a b : ℕ, a ≤ b →
      (R / ρ) ^ a * (ρ / R) ^ b = (ρ / R) ^ (b - a) := by
    intro a b hab
    nth_rw 1 [show b = a + (b - a) by omega]
    rw [pow_add, ← mul_assoc, ← mul_pow]
    have hmul : (R / ρ) * (ρ / R) = 1 := by field_simp [hρ.ne', hR.ne']
    rw [hmul, one_pow, one_mul]
  rcases hN with ⟨K, rfl⟩
  rw [inv_dsmDLeadingMatrix hρ hR (2 * K + 1), dsmDMatrix_def]
  ext i p
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, dsmRMatrix_apply,
    dsmDInvRMulD_apply]
  have hi_lt : i.val < 2 * K + 1 := i.isLt
  by_cases hi0 : i.val = 0
  · by_cases hp0 : p.val = 0
    · simp [hi0, hp0]
    · simp [hi0, hp0]
  · by_cases hieven : i.val % 2 = 0
    · by_cases hp1 : p.val = i.val
      · simp only [hi0, ↓reduceIte, hieven, hp1, true_or]
        calc
          (R / ρ) ^ ((i.val + 1) / 2) *
              (Real.sqrt ((2 * K + 1 : ℕ) / 2 : ℝ) * (ρ / R) ^ ((i.val + 1) / 2))
              = Real.sqrt ((2 * K + 1 : ℕ) / 2 : ℝ) *
                  ((R / ρ) ^ ((i.val + 1) / 2) * (ρ / R) ^ ((i.val + 1) / 2)) := by ring
          _ = Real.sqrt ((2 * K + 1 : ℕ) / 2 : ℝ) := by
              rw [hinv_cancel _ _ le_rfl, Nat.sub_self, pow_zero, mul_one]
      · by_cases hp2 : p.val = 2 * (2 * K + 1) - i.val
        · have hne : 2 * (2 * K + 1) - i.val ≠ i.val := by omega
          simp only [hi0, ↓reduceIte, hieven, hp2, hne, or_true]
          rw [mul_left_comm, hinv_cancel _ _ (by omega)]
        · simp [hi0, hieven, hp1, hp2]
    · by_cases hp1 : p.val = i.val
      · simp only [hi0, ↓reduceIte, hieven, hp1]
        calc
          (R / ρ) ^ ((i.val + 1) / 2) *
              (Real.sqrt ((2 * K + 1 : ℕ) / 2 : ℝ) * (ρ / R) ^ ((i.val + 1) / 2))
              = Real.sqrt ((2 * K + 1 : ℕ) / 2 : ℝ) *
                  ((R / ρ) ^ ((i.val + 1) / 2) * (ρ / R) ^ ((i.val + 1) / 2)) := by ring
          _ = Real.sqrt ((2 * K + 1 : ℕ) / 2 : ℝ) := by
              rw [hinv_cancel _ _ le_rfl, Nat.sub_self, pow_zero, mul_one]
      · by_cases hp2 : p.val = 2 * (2 * K + 1) - 2 - i.val
        · have hne : 2 * (2 * K + 1) - 2 - i.val ≠ i.val := by omega
          simp only [hi0, ↓reduceIte, hieven, hp2, hne]
          rw [neg_mul, mul_neg, mul_left_comm, hinv_cancel _ _ (by omega)]
        · simp [hi0, hieven, hp1, hp2]

/-- Explicit DSM-QR basis function `\psi_k(s, \theta)` in polar coordinates with `κ = ρ / R`:
`\psi_0 = √N`; for odd `k = 2m - 1`,
`√(N / 2) (s^m sin(m θ) - κ^{N - 2m} s^{N - m} sin((N - m) θ))`;
for even `k = 2m > 0`, `√(N / 2) (s^m cos(m θ) + κ^{N - 2m} s^{N - m} cos((N - m) θ))`. -/
noncomputable def dsmBasisPolar (ρ R : ℝ) (N : ℕ) (k : Fin N) (s θ : ℝ) : ℝ :=
  let m := (k.val + 1) / 2
  if k.val = 0 then Real.sqrt N
  else if k.val % 2 = 0 then
    Real.sqrt ((N : ℝ) / 2) *
      (s ^ m * Real.cos (m * θ) +
        (ρ / R) ^ (N - 2 * m) * s ^ (N - m) * Real.cos (((N - m : ℕ) : ℝ) * θ))
  else
    Real.sqrt ((N : ℝ) / 2) *
      (s ^ m * Real.sin (m * θ) -
        (ρ / R) ^ (N - 2 * m) * s ^ (N - m) * Real.sin (((N - m : ℕ) : ℝ) * θ))

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmBasisPolar`. -/
theorem dsmBasisPolar_def (ρ R : ℝ) (N : ℕ) (k : Fin N) (s θ : ℝ) :
    dsmBasisPolar ρ R N k s θ =
      let m := (k.val + 1) / 2
      if k.val = 0 then Real.sqrt N
      else if k.val % 2 = 0 then
        Real.sqrt ((N : ℝ) / 2) *
          (s ^ m * Real.cos (m * θ) +
            (ρ / R) ^ (N - 2 * m) * s ^ (N - m) * Real.cos (((N - m : ℕ) : ℝ) * θ))
      else
        Real.sqrt ((N : ℝ) / 2) *
          (s ^ m * Real.sin (m * θ) -
            (ρ / R) ^ (N - 2 * m) * s ^ (N - m) * Real.sin (((N - m : ℕ) : ℝ) * θ)) :=
  rfl

/-- Explicit DSM-QR basis function `\psi_k(z)` on `ℂ`, obtained by replacing `s^n cos(nθ)` and
`s^n sin(nθ)` with `((z / ρ)^n).re` and `((z / ρ)^n).im`. -/
noncomputable def dsmBasisComplex (ρ R : ℝ) (N : ℕ) (k : Fin N) (z : ℂ) : ℝ :=
  let m := (k.val + 1) / 2
  if k.val = 0 then Real.sqrt N
  else if k.val % 2 = 0 then
    Real.sqrt ((N : ℝ) / 2) *
      (((z / ρ) ^ m).re + (ρ / R) ^ (N - 2 * m) * ((z / ρ) ^ (N - m)).re)
  else
    Real.sqrt ((N : ℝ) / 2) *
      (((z / ρ) ^ m).im - (ρ / R) ^ (N - 2 * m) * ((z / ρ) ^ (N - m)).im)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmBasisComplex`. -/
theorem dsmBasisComplex_def (ρ R : ℝ) (N : ℕ) (k : Fin N) (z : ℂ) :
    dsmBasisComplex ρ R N k z =
      let m := (k.val + 1) / 2
      if k.val = 0 then Real.sqrt N
      else if k.val % 2 = 0 then
        Real.sqrt ((N : ℝ) / 2) *
          (((z / ρ) ^ m).re + (ρ / R) ^ (N - 2 * m) * ((z / ρ) ^ (N - m)).re)
      else
        Real.sqrt ((N : ℝ) / 2) *
          (((z / ρ) ^ m).im - (ρ / R) ^ (N - 2 * m) * ((z / ρ) ^ (N - m)).im) :=
  rfl

private lemma div_ofReal_mul_exp_pow {ρ : ℝ} (hρ : ρ ≠ 0) (r θ : ℝ) (n : ℕ) :
    (((r : ℂ) * Complex.exp (Complex.I * θ)) / (ρ : ℂ)) ^ n =
      (((r / ρ) ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
  have hdiv : ((r : ℂ) * Complex.exp (Complex.I * θ)) / (ρ : ℂ) =
      ((r / ρ : ℝ) : ℂ) * Complex.exp (Complex.I * θ) := by
    refine (div_eq_iff (Complex.ofReal_ne_zero.mpr hρ)).mpr ?_
    rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_cancel₀ r hρ]
  rw [hdiv, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  · push_cast; rfl
  · congr 1; push_cast; ring

/-- In polar coordinates `z = r exp(i θ)` with `ρ ≠ 0`, `dsmBasisComplex` agrees with
`dsmBasisPolar` evaluated at `(r / ρ, θ)`. -/
theorem dsmBasisComplex_polar {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (N : ℕ) (k : Fin N) (r θ : ℝ) :
    dsmBasisComplex ρ R N k ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      dsmBasisPolar ρ R N k (r / ρ) θ := by
  rw [dsmBasisComplex_def, dsmBasisPolar_def]
  have hre : ∀ n : ℕ,
      ((((r : ℂ) * Complex.exp (Complex.I * θ)) / (ρ : ℂ)) ^ n).re =
        (r / ρ) ^ n * Real.cos ((n : ℝ) * θ) := by
    intro n
    rw [div_ofReal_mul_exp_pow hρ, Complex.re_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  have him : ∀ n : ℕ,
      ((((r : ℂ) * Complex.exp (Complex.I * θ)) / (ρ : ℂ)) ^ n).im =
        (r / ρ) ^ n * Real.sin ((n : ℝ) * θ) := by
    intro n
    rw [div_ofReal_mul_exp_pow hρ, Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im]
  dsimp only
  split_ifs
  · rfl
  · rw [hre, hre]
    ring
  · rw [him, him]
    ring

private lemma dsmDInvRMulD_mulVec (ρ R : ℝ) {N : ℕ} (hN : Odd N)
    (v : Fin (2 * (N - 1) + 1) → ℝ) (k : Fin N) :
    (dsmDInvRMulD ρ R N *ᵥ v) k =
      let m := (k.val + 1) / 2
      if hk0 : k.val = 0 then Real.sqrt N * v ⟨0, by omega⟩
      else if hkeven : k.val % 2 = 0 then
        Real.sqrt ((N : ℝ) / 2) *
          (v ⟨k.val, by have := k.isLt; omega⟩ +
            (ρ / R) ^ (N - 2 * m) * v ⟨2 * N - k.val, by have := k.isLt; omega⟩)
      else
        Real.sqrt ((N : ℝ) / 2) *
          (v ⟨k.val, by have := k.isLt; omega⟩ -
            (ρ / R) ^ (N - 2 * m) * v ⟨2 * N - 2 - k.val, by have := k.isLt; omega⟩) := by
  rcases hN with ⟨K, rfl⟩
  rw [Matrix.mulVec, dotProduct]
  have hk_lt : k.val < 2 * K + 1 := k.isLt
  dsimp only
  split_ifs with hk0 hkeven
  · let p₀ : Fin (2 * (2 * K + 1 - 1) + 1) := ⟨0, by omega⟩
    have hsingle :
        ∑ p : Fin (2 * (2 * K + 1 - 1) + 1), dsmDInvRMulD ρ R (2 * K + 1) k p * v p =
          dsmDInvRMulD ρ R (2 * K + 1) k p₀ * v p₀ := by
      refine Finset.sum_eq_single p₀ (fun p _ hp ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hp0 : p.val ≠ 0 := fun h ↦ hp (Fin.ext (by simpa [p₀] using h))
      rw [dsmDInvRMulD_apply]
      simp [hk0, hp0]
    rw [hsingle, dsmDInvRMulD_apply]
    simp [hk0, p₀]
  · let p₁ : Fin (2 * (2 * K + 1 - 1) + 1) := ⟨k.val, by omega⟩
    let p₂ : Fin (2 * (2 * K + 1 - 1) + 1) := ⟨2 * (2 * K + 1) - k.val, by omega⟩
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [p₁, p₂] at this
      omega
    have hpair :
        ∑ p : Fin (2 * (2 * K + 1 - 1) + 1), dsmDInvRMulD ρ R (2 * K + 1) k p * v p =
          dsmDInvRMulD ρ R (2 * K + 1) k p₁ * v p₁ +
            dsmDInvRMulD ρ R (2 * K + 1) k p₂ * v p₂ := by
      refine Finset.sum_eq_add p₁ p₂ hp₁₂ (fun p _ hp ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hne1 : p.val ≠ k.val := fun h ↦ hp.1 (Fin.ext (by simpa [p₁] using h))
      have hne2 : p.val ≠ 2 * (2 * K + 1) - k.val :=
        fun h ↦ hp.2 (Fin.ext (by simpa [p₂] using h))
      rw [dsmDInvRMulD_apply]
      simp [hk0, hkeven, hne1, hne2]
    rw [hpair, dsmDInvRMulD_apply, dsmDInvRMulD_apply]
    have hp₂_ne : p₂.val ≠ k.val := by dsimp [p₂]; omega
    have hexp : (p₂.val + 1) / 2 - (k.val + 1) / 2 = (2 * K + 1) - 2 * ((k.val + 1) / 2) := by
      dsimp [p₂]; omega
    simp only [hk0, ↓reduceIte, hkeven, hp₂_ne, hexp, p₁, p₂]
    ring
  · let p₁ : Fin (2 * (2 * K + 1 - 1) + 1) := ⟨k.val, by omega⟩
    let p₂ : Fin (2 * (2 * K + 1 - 1) + 1) := ⟨2 * (2 * K + 1) - 2 - k.val, by omega⟩
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [p₁, p₂] at this
      omega
    have hpair :
        ∑ p : Fin (2 * (2 * K + 1 - 1) + 1), dsmDInvRMulD ρ R (2 * K + 1) k p * v p =
          dsmDInvRMulD ρ R (2 * K + 1) k p₁ * v p₁ +
            dsmDInvRMulD ρ R (2 * K + 1) k p₂ * v p₂ := by
      refine Finset.sum_eq_add p₁ p₂ hp₁₂ (fun p _ hp ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hne1 : p.val ≠ k.val := fun h ↦ hp.1 (Fin.ext (by simpa [p₁] using h))
      have hne2 : p.val ≠ 2 * (2 * K + 1) - 2 - k.val :=
        fun h ↦ hp.2 (Fin.ext (by simpa [p₂] using h))
      rw [dsmDInvRMulD_apply]
      simp [hk0, hkeven, hne1, hne2]
    rw [hpair, dsmDInvRMulD_apply, dsmDInvRMulD_apply]
    have hp₂_ne : p₂.val ≠ k.val := by dsimp [p₂]; omega
    have hexp : (p₂.val + 1) / 2 - (k.val + 1) / 2 = (2 * K + 1) - 2 * ((k.val + 1) / 2) := by
      dsimp [p₂]; omega
    simp only [hk0, ↓reduceIte, hkeven, hp₂_ne, hexp, p₁, p₂]
    ring

/-- For `0 < ρ`, `0 < R`, and odd `N`, the matrix-defined polar basis `dsmBasisFromR` using
`dsmRMatrix N` coincides entrywise with `dsmBasisPolar`. -/
theorem dsmBasisFromR_dsmRMatrix_eq {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ}
    (hN : Odd N) (s θ : ℝ) (k : Fin N) :
    dsmBasisFromR ρ R (N - 1) N (dsmRMatrix N) s θ k = dsmBasisPolar ρ R N k s θ := by
  rw [dsmBasisFromR_apply, dsmDLeadingMatrix_inv_mul_dsmRMatrix_mul_dsmDMatrix hρ hR hN,
    dsmDInvRMulD_mulVec ρ R hN, dsmBasisPolar_def]
  have hk_lt : k.val < N := k.isLt
  dsimp only
  split_ifs with hk0 hkeven
  · rw [dsmFVec_apply]
    simp
  · rw [dsmFVec_apply, dsmFVec_apply]
    have hpeven : (2 * N - k.val) % 2 = 0 := by omega
    have hdiv : (2 * N - k.val + 1) / 2 = N - (k.val + 1) / 2 := by omega
    simp only [hkeven, ↓reduceIte, hpeven, hdiv]
    ring
  · rw [dsmFVec_apply, dsmFVec_apply]
    have hpodd : (2 * N - 2 - k.val) % 2 ≠ 0 := by omega
    have hdiv : (2 * N - 2 - k.val + 1) / 2 = N - (k.val + 1) / 2 := by omega
    simp only [hkeven, ↓reduceIte, hpodd, hdiv]
    ring

/-- For `0 < ρ`, `0 < R`, and odd `N`, the matrix-defined complex basis `dsmBasisComplexFromR`
using `dsmRMatrix N` coincides entrywise with `dsmBasisComplex`. -/
theorem dsmBasisComplexFromR_dsmRMatrix_eq {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ}
    (hN : Odd N) (z : ℂ) (k : Fin N) :
    dsmBasisComplexFromR ρ R (N - 1) N (dsmRMatrix N) z k = dsmBasisComplex ρ R N k z := by
  rw [dsmBasisComplexFromR_apply, dsmDLeadingMatrix_inv_mul_dsmRMatrix_mul_dsmDMatrix hρ hR hN,
    dsmDInvRMulD_mulVec ρ R hN, dsmBasisComplex_def]
  have hk_lt : k.val < N := k.isLt
  dsimp only
  split_ifs with hk0 hkeven
  · rw [dsmFComplex_apply]
    simp
  · rw [dsmFComplex_apply, dsmFComplex_apply]
    have hpeven : (2 * N - k.val) % 2 = 0 := by omega
    have hdiv : (2 * N - k.val + 1) / 2 = N - (k.val + 1) / 2 := by omega
    simp only [hkeven, ↓reduceIte, hpeven, hdiv]
  · rw [dsmFComplex_apply, dsmFComplex_apply]
    have hpodd : (2 * N - 2 - k.val) % 2 ≠ 0 := by omega
    have hdiv : (2 * N - 2 - k.val + 1) / 2 = N - (k.val + 1) / 2 := by omega
    simp only [hkeven, ↓reduceIte, hpodd, hdiv]

/-- Each explicit DSM-QR basis function `z ↦ dsmBasisComplex ρ R N k z` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_dsmBasisComplex (ρ R : ℝ) (N : ℕ) (k : Fin N) :
    Continuous (dsmBasisComplex ρ R N k) := by
  by_cases hk0 : k.val = 0
  · have hfun : dsmBasisComplex ρ R N k = fun _ ↦ Real.sqrt N := by
      ext z; simp [dsmBasisComplex_def, hk0]
    rw [hfun]
    fun_prop
  · by_cases hkeven : k.val % 2 = 0
    · have hfun : dsmBasisComplex ρ R N k = fun z : ℂ ↦
          Real.sqrt ((N : ℝ) / 2) *
            (((z / (ρ : ℂ)) ^ ((k.val + 1) / 2)).re +
              (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) *
                ((z / (ρ : ℂ)) ^ (N - (k.val + 1) / 2)).re) := by
        ext z; simp [dsmBasisComplex_def, hk0, hkeven]
      rw [hfun]
      fun_prop
    · have hfun : dsmBasisComplex ρ R N k = fun z : ℂ ↦
          Real.sqrt ((N : ℝ) / 2) *
            (((z / (ρ : ℂ)) ^ ((k.val + 1) / 2)).im -
              (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) *
                ((z / (ρ : ℂ)) ^ (N - (k.val + 1) / 2)).im) := by
        ext z; simp [dsmBasisComplex_def, hk0, hkeven]
      rw [hfun]
      fun_prop

/-- For `ρ ≠ 0`, each explicit DSM-QR basis function `z ↦ dsmBasisComplex ρ R N k z` is harmonic
on all of `ℂ`. -/
theorem harmonicOnNhd_dsmBasisComplex {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (N : ℕ) (k : Fin N) :
    HarmonicOnNhd (dsmBasisComplex ρ R N k) Set.univ := by
  intro z _
  have han : ∀ n : ℕ, AnalyticAt ℂ (fun w : ℂ ↦ (w / (ρ : ℂ)) ^ n) z := fun n ↦
    (analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.mpr hρ)).pow n
  by_cases hk0 : k.val = 0
  · have hfun : dsmBasisComplex ρ R N k = fun _ : ℂ ↦ Real.sqrt N := by
      ext w; simp [dsmBasisComplex_def, hk0]
    rw [hfun]
    exact harmonicAt_const _
  · by_cases hkeven : k.val % 2 = 0
    · have hfun : dsmBasisComplex ρ R N k =
          (Real.sqrt ((N : ℝ) / 2)) •
            ((fun w : ℂ ↦ ((w / (ρ : ℂ)) ^ ((k.val + 1) / 2)).re) +
              ((ρ / R) ^ (N - 2 * ((k.val + 1) / 2))) •
                fun w : ℂ ↦ ((w / (ρ : ℂ)) ^ (N - (k.val + 1) / 2)).re) := by
        ext w
        simp [dsmBasisComplex_def, hk0, hkeven]
      rw [hfun]
      exact ((han _).harmonicAt_re.add ((han _).harmonicAt_re.const_smul)).const_smul
    · have hfun : dsmBasisComplex ρ R N k =
          (Real.sqrt ((N : ℝ) / 2)) •
            ((fun w : ℂ ↦ ((w / (ρ : ℂ)) ^ ((k.val + 1) / 2)).im) -
              ((ρ / R) ^ (N - 2 * ((k.val + 1) / 2))) •
                fun w : ℂ ↦ ((w / (ρ : ℂ)) ^ (N - (k.val + 1) / 2)).im) := by
        ext w
        simp [dsmBasisComplex_def, hk0, hkeven]
      rw [hfun]
      exact ((han _).harmonicAt_im.sub ((han _).harmonicAt_im.const_smul)).const_smul

/-- Explicit DSM-QR approximate solution `u^{(N)}(z) = ∑ k, Q_k ψ_k(z)` on `ℂ`. -/
noncomputable def dsmApprox (ρ R : ℝ) (N : ℕ) (Q : Fin N → ℝ) (z : ℂ) : ℝ :=
  ∑ k : Fin N, Q k * dsmBasisComplex ρ R N k z

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmApprox`. -/
theorem dsmApprox_def (ρ R : ℝ) (N : ℕ) (Q : Fin N → ℝ) (z : ℂ) :
    dsmApprox ρ R N Q z = ∑ k : Fin N, Q k * dsmBasisComplex ρ R N k z :=
  rfl

/-- In polar coordinates `z = r exp(i θ)` with `ρ ≠ 0`, `dsmApprox` expresses as a linear
combination of the polar basis functions `dsmBasisPolar ρ R N k (r / ρ) θ`. -/
theorem dsmApprox_polar {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (N : ℕ) (Q : Fin N → ℝ) (r θ : ℝ) :
    dsmApprox ρ R N Q ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      ∑ k : Fin N, Q k * dsmBasisPolar ρ R N k (r / ρ) θ := by
  simp_rw [dsmApprox_def, dsmBasisComplex_polar hρ]

/-- `dsmApprox ρ R N Q` is globally continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_dsmApprox (ρ R : ℝ) (N : ℕ) (Q : Fin N → ℝ) :
    Continuous (dsmApprox ρ R N Q) := by
  rw [show dsmApprox ρ R N Q = fun z ↦ ∑ k : Fin N, Q k * dsmBasisComplex ρ R N k z from rfl]
  fun_prop

/-- For `ρ ≠ 0`, `dsmApprox ρ R N Q` is harmonic on all of `ℂ`. -/
theorem harmonicOnNhd_dsmApprox {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (N : ℕ) (Q : Fin N → ℝ) :
    HarmonicOnNhd (dsmApprox ρ R N Q) Set.univ := by
  intro z hz
  have heq : dsmApprox ρ R N Q = fun w ↦ ∑ k : Fin N, Q k • dsmBasisComplex ρ R N k w := by
    ext w
    simp [dsmApprox_def, smul_eq_mul]
  rw [heq]
  exact harmonicAt_finset_sum Finset.univ _ fun k _ ↦
    (harmonicOnNhd_dsmBasisComplex hρ R N k z hz).const_smul

/-- For `ρ ≠ 0`, `dsmApprox ρ R N Q` is harmonic on any set `s ⊆ ℂ` and continuous on its
closure. -/
theorem harmonicContOnCl_dsmApprox {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (N : ℕ) (Q : Fin N → ℝ)
    (s : Set ℂ) :
    HarmonicContOnCl (dsmApprox ρ R N Q) s :=
  ((harmonicOnNhd_dsmApprox hρ R N Q).mono (Set.subset_univ _)).harmonicContOnCl

end ExplicitBasis

end Papers.arxiv_2408_00212
