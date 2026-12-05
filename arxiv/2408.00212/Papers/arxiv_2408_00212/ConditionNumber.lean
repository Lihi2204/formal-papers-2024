module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koya Sakakibara, "Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis", arXiv:2408.00212 (2024-07-31), https://arxiv.org/abs/2408.00212v1. Original
paper copyright (c) 2024 Koya Sakakibara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_00212/README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2408_00212.QRDecomposition

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unique Solvability and `O(1)` Condition Number of DSM-QR

This module formalizes Section 4.2 and Theorems 1.1–1.2 of Koya Sakakibara,
*Well-conditioned dipole-type method of fundamental solutions: derivation and its mathematical
analysis* (`arXiv:2408.00212`, `main.tex`):

1. **Explicit collocation matrix and Gram matrix**: `dsmCollocMatrix ρ R N P`
   and the exact diagonal formula for `Gᵀ * G` when `P = N` (`dsmGramMatrix_eq_diagonal`,
   `dsmGramMatrix_diag_zero`, `dsmGramMatrix_diag_pos_idx`), together with the oversampled
   `P = α * N` (`1 ≤ α`) diagonal Gram matrix (`dsmGramMatrix_entry_of_dvd`,
   `dsmGramMatrix_offDiag_of_dvd`).
2. **Unique existence of the DSM-QR approximate solution**:
   invertibility of `Gᵀ * G` and `G` (`isUnit_dsmGramMatrix`, `isUnit_dsmCollocMatrix`), the
   explicit coefficient formula `dsmCollocCoeffs`, unique solvability of the square collocation
   system (`existsUnique_dsmCollocCoeffs`, `existsUnique_dsmApprox_colloc`), and unique
   solvability of the oversampled least-squares normal equations
   (`existsUnique_dsmLeastSquaresCoeffs`).
3. **Exact `ℓ²`-induced condition number**: `l2MatrixNorm`,
   `l2CondNumber`, the eigenvalue-ratio characterization (`l2CondNumber_eq_sqrt_sup_div_inf`,
   `l2CondNumber_dsmCollocMatrix_eq_sqrt_eigenvalues_ratio`), the exact formula
   `l2CondNumber (dsmCollocMatrix ρ R N N) = 2 / (1 + (ρ / R) ^ (N - 2))`, the strict bounds
   `1 < cond_2(G) < 2`, and convergence `cond_2(G) → 2` (`O(1)`) as `N → ∞`.

## Main declarations

- `dsmCollocMatrix`, `dsmCollocMatrix_eq_dsmCollocMatrixFromR`,
  `dsmCollocMatrix_eq_dsmBasisComplex`, `dsmCollocMatrix_mulVec_eq_iff`: explicit DSM-QR
  collocation matrix and equivalence with collocation equations.
- `dsmGramDiag`, `dsmGramMatrix_entry_of_dvd`, `dsmGramMatrix_eq_diagonal`,
  `dsmGramMatrix_diag_zero`, `dsmGramMatrix_diag_pos_idx`, `dsmGramMatrix_offDiag_of_dvd`:
  Lemma 4.2.
- `isUnit_dsmGramMatrix_of_dvd`, `isUnit_dsmGramMatrix`, `isUnit_dsmCollocMatrix`,
  `dsmCollocCoeffs`, `dsmCollocMatrix_mulVec_dsmCollocCoeffs`, `existsUnique_dsmCollocCoeffs`,
  `existsUnique_dsmApprox_colloc`, `existsUnique_dsmLeastSquaresCoeffs`: Theorem 1.1.
- `l2MatrixNorm`, `l2CondNumber`, `l2CondNumber_eq_sqrt_sup_div_inf`,
  `eigenvalues₀_dsmGramMatrix_zero`, `eigenvalues₀_dsmGramMatrix_last`,
  `l2CondNumber_dsmCollocMatrix_eq_sqrt_eigenvalues_ratio`, `l2CondNumber_dsmCollocMatrix`,
  `one_lt_l2CondNumber_dsmCollocMatrix`, `l2CondNumber_dsmCollocMatrix_lt_two`,
  `tendsto_l2CondNumber_dsmCollocMatrix`, `isBigO_l2CondNumber_dsmCollocMatrix`: Theorem 1.2.

## Source correspondence

- Section 1 (`\label{thm:unique-existence}`, lines 196–199) and Section 4.2 (lines 589–605,
  `\eqref{eq:collocation_linear-system_least-squares}`): `isUnit_dsmCollocMatrix`,
  `dsmCollocCoeffs`, `existsUnique_dsmCollocCoeffs`, `existsUnique_dsmApprox_colloc`,
  `existsUnique_dsmLeastSquaresCoeffs`.
- Section 4.2 (`\label{lem:G}`, lines 608–706): `dsmGramDiag`, `dsmGramMatrix_entry_of_dvd`,
  `dsmGramMatrix_eq_diagonal`, `dsmGramMatrix_diag_zero`, `dsmGramMatrix_diag_pos_idx`,
  `dsmGramMatrix_offDiag_of_dvd`.
- Section 1 (`\label{thm:condition-number}`, lines 203–211) and Section 4.2 (lines 708–728,
  `\eqref{eq:cond_2}`): `l2MatrixNorm`, `l2CondNumber`,
  `l2CondNumber_dsmCollocMatrix_eq_sqrt_eigenvalues_ratio`, `l2CondNumber_dsmCollocMatrix`,
  `l2CondNumber_dsmCollocMatrix_lt_two`, `tendsto_l2CondNumber_dsmCollocMatrix`,
  `isBigO_l2CondNumber_dsmCollocMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00212

open Complex Filter InnerProductSpace Matrix Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Explicit DSM-QR collocation matrix -/

section CollocMatrix

/-- Explicit DSM-QR collocation matrix `G = (ψ_k(1, θ_j)) ∈ ℝ^{P × N}` constructed from the
explicit polar basis functions `dsmBasisPolar`. -/
noncomputable def dsmCollocMatrix (ρ R : ℝ) (N P : ℕ) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun j k ↦ dsmBasisPolar ρ R N k 1 (collocAngle P j)

/-- Definitional formula for `dsmCollocMatrix`. -/
theorem dsmCollocMatrix_def (ρ R : ℝ) (N P : ℕ) :
    dsmCollocMatrix ρ R N P = Matrix.of fun j k ↦ dsmBasisPolar ρ R N k 1 (collocAngle P j) :=
  rfl

@[simp, grind =]
theorem dsmCollocMatrix_apply (ρ R : ℝ) (N P : ℕ) (j : Fin P) (k : Fin N) :
    dsmCollocMatrix ρ R N P j k = dsmBasisPolar ρ R N k 1 (collocAngle P j) :=
  rfl

/-- For `0 < ρ`, `0 < R`, and odd `N`, `dsmCollocMatrix ρ R N P` coincides with the matrix-defined
collocation matrix `dsmCollocMatrixFromR ρ R (N - 1) N P (dsmRMatrix N)`. -/
theorem dsmCollocMatrix_eq_dsmCollocMatrixFromR {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N : ℕ} (hN : Odd N) (P : ℕ) :
    dsmCollocMatrix ρ R N P = dsmCollocMatrixFromR ρ R (N - 1) N P (dsmRMatrix N) := by
  ext j k
  rw [dsmCollocMatrix_apply, dsmCollocMatrixFromR_apply,
    dsmBasisFromR_dsmRMatrix_eq hρ hR hN]

/-- For `ρ ≠ 0`, entry `(j, k)` of `dsmCollocMatrix ρ R N P` equals the `k`-th explicit complex
basis function evaluated at the `j`-th collocation point `dsmCollocPt ρ P j`. -/
theorem dsmCollocMatrix_eq_dsmBasisComplex {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (N P : ℕ)
    (j : Fin P) (k : Fin N) :
    dsmCollocMatrix ρ R N P j k = dsmBasisComplex ρ R N k (dsmCollocPt ρ P j) := by
  rw [dsmCollocMatrix_apply, dsmCollocPt_def, dsmBasisComplex_polar hρ, div_self hρ]

/-- Equivalence between the collocation linear system `G *ᵥ Q = f` and pointwise evaluation of
the explicit DSM-QR approximate solution `dsmApprox ρ R N Q (x_j) = f(x_j)`. -/
theorem dsmCollocMatrix_mulVec_eq_iff {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (N P : ℕ)
    (Q : Fin N → ℝ) (f : ℂ → ℝ) :
    dsmCollocMatrix ρ R N P *ᵥ Q = dsmBoundaryRhs ρ P f ↔
      ∀ j : Fin P, dsmApprox ρ R N Q (dsmCollocPt ρ P j) = f (dsmCollocPt ρ P j) := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, dsmBoundaryRhs_apply, dsmApprox_def]
  refine forall_congr' fun j ↦ ?_
  have hsum :
      (∑ k : Fin N, dsmCollocMatrix ρ R N P j k * Q k) =
        ∑ k : Fin N, Q k * dsmBasisComplex ρ R N k (dsmCollocPt ρ P j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dsmCollocMatrix_eq_dsmBasisComplex hρ, mul_comm]
  rw [hsum]

end CollocMatrix

/-! ### 2. Diagonal structure of `Gᵀ * G` (Lemma 4.2) -/

section GramMatrix

/-- Exact diagonal entries of `Gᵀ * G` for `P = N` (Lemma 4.2): `N^2` at index `0`, and
`(N^2 / 4) * (1 + (ρ / R) ^ (N - 2 * m))^2` at `k = 2m - 1` or `k = 2m` (`m = (k + 1) / 2`). -/
noncomputable def dsmGramDiag (ρ R : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  if k.val = 0 then (N : ℝ) ^ 2
  else (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2))) ^ 2

/-- Definitional formula for `dsmGramDiag`. -/
theorem dsmGramDiag_def (ρ R : ℝ) (N : ℕ) (k : Fin N) :
    dsmGramDiag ρ R N k =
      if k.val = 0 then (N : ℝ) ^ 2
      else (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2))) ^ 2 :=
  rfl

@[simp, grind =]
theorem dsmGramDiag_zero {N : ℕ} (hN : 0 < N) (ρ R : ℝ) :
    dsmGramDiag ρ R N ⟨0, hN⟩ = (N : ℝ) ^ 2 := by
  simp [dsmGramDiag_def]

/-- For `0 < ρ` and `0 < R`, every entry `dsmGramDiag ρ R N k` is strictly positive. -/
theorem dsmGramDiag_pos {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : 0 < N) (k : Fin N) :
    0 < dsmGramDiag ρ R N k := by
  rw [dsmGramDiag_def]
  split_ifs with hk0
  · positivity
  · have hκ : 0 < ρ / R := div_pos hρ hR
    have hpow : 0 < (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) := pow_pos hκ _
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity

/-- For `0 < ρ < R` and odd `N ≥ 3`, the maximum value of `dsmGramDiag ρ R N k` is `N^2`. -/
theorem dsmGramDiag_le_sq {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (k : Fin N) :
    dsmGramDiag ρ R N k ≤ (N : ℝ) ^ 2 := by
  rw [dsmGramDiag_def]
  split_ifs with hk0
  · exact le_rfl
  · have hk_lt : k.val < N := k.isLt
    have hκ0 : 0 < ρ / R := div_pos hρ (hρ.trans hρR)
    have hκ1 : ρ / R < 1 := (div_lt_one (hρ.trans hρR)).mpr hρR
    have hexp : 1 ≤ N - 2 * ((k.val + 1) / 2) := by
      rcases hN with ⟨K, rfl⟩
      omega
    have hpow_le : (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) ≤ 1 :=
      pow_le_one₀ hκ0.le hκ1.le
    have hsum_nonneg : 0 ≤ 1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) := by positivity
    have hsum_le : 1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) ≤ 2 := by linarith
    have hsq : (1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2))) ^ 2 ≤ 4 := by nlinarith
    have hN_nonneg : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith

/-- For `0 < ρ < R` and odd `N ≥ 3`, the minimum value of `dsmGramDiag ρ R N k` is
`(N^2 / 4) * (1 + (ρ / R) ^ (N - 2))^2`. -/
theorem min_le_dsmGramDiag {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} (_hN : Odd N) (hN3 : 3 ≤ N)
    (k : Fin N) :
    (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2 ≤ dsmGramDiag ρ R N k := by
  have hκ0 : 0 < ρ / R := div_pos hρ (hρ.trans hρR)
  have hκ1 : ρ / R < 1 := (div_lt_one (hρ.trans hρR)).mpr hρR
  rw [dsmGramDiag_def]
  split_ifs with hk0
  · have hpow_le : (ρ / R) ^ (N - 2) ≤ 1 := pow_le_one₀ hκ0.le hκ1.le
    have hsum_nonneg : 0 ≤ 1 + (ρ / R) ^ (N - 2) := by positivity
    have hsq : (1 + (ρ / R) ^ (N - 2)) ^ 2 ≤ 4 := by nlinarith
    have hN_nonneg : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · have hk_lt : k.val < N := k.isLt
    have hm1 : 1 ≤ (k.val + 1) / 2 := by omega
    have hexp_le : N - 2 * ((k.val + 1) / 2) ≤ N - 2 := by omega
    have hpow_le : (ρ / R) ^ (N - 2) ≤ (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) :=
      pow_le_pow_of_le_one hκ0.le hκ1.le hexp_le
    have hs1 : 0 ≤ 1 + (ρ / R) ^ (N - 2) := by positivity
    have hs2 : 1 + (ρ / R) ^ (N - 2) ≤ 1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2)) := by linarith
    have hsq : (1 + (ρ / R) ^ (N - 2)) ^ 2 ≤ (1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2))) ^ 2 :=
      pow_le_pow_left₀ hs1 hs2 2
    have hN_nonneg : 0 ≤ (N : ℝ) ^ 2 / 4 := by positivity
    exact mul_le_mul_of_nonneg_left hsq hN_nonneg

private lemma not_dvd_of_pos_lt {P : ℕ} {x : ℤ} (hx0 : 0 < x) (hxP : x < P) :
    ¬ (P : ℤ) ∣ x := by
  intro ⟨q, hq⟩
  have hP_pos : (0 : ℤ) < P := by omega
  have hq_pos : 0 < q := by nlinarith
  nlinarith

private lemma not_dvd_of_lt_of_lt_two_mul {P : ℕ} {x : ℤ} (hxP : (P : ℤ) < x)
    (hx2P : x < 2 * (P : ℤ)) : ¬ (P : ℤ) ∣ x := by
  intro ⟨q, hq⟩
  have hP_pos : (0 : ℤ) < P := by omega
  have hq_gt : 1 < q := by nlinarith
  have hq_lt : q < 2 := by nlinarith
  omega

private lemma not_dvd_of_pos_lt_two_mul_ne {P : ℕ} {x : ℤ} (hx0 : 0 < x)
    (hx2P : x < 2 * (P : ℤ)) (hxne : x ≠ P) : ¬ (P : ℤ) ∣ x := by
  rcases lt_trichotomy x P with hlt | heq | hgt
  · exact not_dvd_of_pos_lt hx0 hlt
  · exact absurd heq hxne
  · exact not_dvd_of_lt_of_lt_two_mul hgt hx2P

private lemma not_dvd_of_neg_gt {P : ℕ} {x : ℤ} (hx0 : x < 0) (hxP : -(P : ℤ) < x) :
    ¬ (P : ℤ) ∣ x := by
  intro ⟨q, hq⟩
  have hP_pos : (0 : ℤ) < P := by omega
  have hq_neg : q < 0 := by nlinarith
  nlinarith

private lemma dvd_iff_eq_of_abs_lt {P : ℕ} {x : ℤ} (hlo : -(P : ℤ) < x) (hhi : x < P) :
    (P : ℤ) ∣ x ↔ x = 0 := by
  constructor
  · intro hdvd
    by_contra hne
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact not_dvd_of_neg_gt hlt hlo hdvd
    · exact hne rfl
    · exact not_dvd_of_pos_lt hgt hhi hdvd
  · rintro rfl
    exact dvd_zero _

private lemma sum_cos_basis_collocAngle {P N : ℕ} (hP_pos : 0 < P) (hNP : N ≤ P)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m + 1 ≤ N) :
    ∑ j : Fin P, Real.cos ((m : ℝ) * collocAngle P j) = 0 := by
  have hm_int :
      (fun j : Fin P ↦ Real.cos ((m : ℝ) * collocAngle P j)) =
        fun j : Fin P ↦ Real.cos (((m : ℤ) : ℝ) * collocAngle P j) := by
    ext j; norm_cast
  rw [hm_int, sum_cos_collocAngle P hP_pos (m : ℤ),
    ite_eq_right (not_dvd_of_pos_lt (by omega) (by omega))]

private lemma sum_cos_refl_basis_collocAngle {P N : ℕ} (hP_pos : 0 < P) (hNP : N ≤ P)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m + 1 ≤ N) :
    ∑ j : Fin P, Real.cos (((N - m : ℕ) : ℝ) * collocAngle P j) = 0 := by
  have hm_int :
      (fun j : Fin P ↦ Real.cos (((N - m : ℕ) : ℝ) * collocAngle P j)) =
        fun j : Fin P ↦ Real.cos ((((N - m : ℕ) : ℤ) : ℝ) * collocAngle P j) := by
    ext j; norm_cast
  rw [hm_int, sum_cos_collocAngle P hP_pos (((N - m : ℕ) : ℤ)),
    ite_eq_right (not_dvd_of_pos_lt (by omega) (by omega))]

private lemma sum_sin_basis_collocAngle {P : ℕ} (hP_pos : 0 < P) (m : ℕ) :
    ∑ j : Fin P, Real.sin ((m : ℝ) * collocAngle P j) = 0 := by
  have hm_int :
      (fun j : Fin P ↦ Real.sin ((m : ℝ) * collocAngle P j)) =
        fun j : Fin P ↦ Real.sin (((m : ℤ) : ℝ) * collocAngle P j) := by
    ext j; norm_cast
  rw [hm_int, sum_sin_collocAngle P hP_pos (m : ℤ)]

private lemma dsmBasisPolar_one_cases (ρ R : ℝ) (N : ℕ) (k : Fin N) (θ : ℝ) :
    let m := (k.val + 1) / 2
    dsmBasisPolar ρ R N k 1 θ =
      if k.val = 0 then Real.sqrt N
      else if k.val % 2 = 0 then
        Real.sqrt ((N : ℝ) / 2) *
          (Real.cos (m * θ) + (ρ / R) ^ (N - 2 * m) * Real.cos (((N - m : ℕ) : ℝ) * θ))
      else
        Real.sqrt ((N : ℝ) / 2) *
          (Real.sin (m * θ) - (ρ / R) ^ (N - 2 * m) * Real.sin (((N - m : ℕ) : ℝ) * θ)) := by
  simp [dsmBasisPolar_def]

private lemma pair_not_dvd_aux {P N m n : ℕ} (hP_pos : 0 < P) (hdvdNP : N ∣ P)
    (hm1 : 1 ≤ m) (hmN : 2 * m + 1 ≤ N) (hn1 : 1 ≤ n) (hnN : 2 * n + 1 ≤ N) :
    (¬ (P : ℤ) ∣ (m : ℤ) + (n : ℤ)) ∧
    (¬ (P : ℤ) ∣ (m : ℤ) - ((N - n : ℕ) : ℤ)) ∧
    (¬ (P : ℤ) ∣ ((N - m : ℕ) : ℤ) - (n : ℤ)) ∧
    (¬ (P : ℤ) ∣ ((N - m : ℕ) : ℤ) + ((N - n : ℕ) : ℤ)) ∧
    (m ≠ n → ¬ (P : ℤ) ∣ (m : ℤ) + ((N - n : ℕ) : ℤ)) ∧
    (m ≠ n → ¬ (P : ℤ) ∣ ((N - m : ℕ) : ℤ) + (n : ℤ)) := by
  have hNP : N ≤ P := Nat.le_of_dvd hP_pos hdvdNP
  have hP_cases : P = N ∨ 2 * N ≤ P := by
    rcases hdvdNP with ⟨α, rfl⟩
    have hα : 1 ≤ α := Nat.pos_of_ne_zero (by rintro rfl; simp at hP_pos)
    rcases Nat.eq_or_lt_of_le hα with rfl | hα2
    · exact Or.inl (Nat.mul_one N)
    · exact Or.inr (by nlinarith)
  refine ⟨not_dvd_of_pos_lt (by omega) (by omega),
    not_dvd_of_neg_gt (by omega) (by omega),
    not_dvd_of_pos_lt (by omega) (by omega), ?_, ?_, ?_⟩
  · rcases hP_cases with rfl | h2N
    · exact not_dvd_of_lt_of_lt_two_mul
        (by exact_mod_cast show P < (P - m) + (P - n) by omega)
        (by exact_mod_cast show (P - m) + (P - n) < 2 * P by omega)
    · exact not_dvd_of_pos_lt
        (by exact_mod_cast show 0 < (N - m) + (N - n) by omega)
        (by exact_mod_cast show (N - m) + (N - n) < P by omega)
  · intro hmn
    rcases hP_cases with rfl | h2N
    · exact not_dvd_of_pos_lt_two_mul_ne
        (by exact_mod_cast show 0 < m + (P - n) by omega)
        (by exact_mod_cast show m + (P - n) < 2 * P by omega)
        (by exact_mod_cast show m + (P - n) ≠ P by omega)
    · exact not_dvd_of_pos_lt
        (by exact_mod_cast show 0 < m + (N - n) by omega)
        (by exact_mod_cast show m + (N - n) < P by omega)
  · intro hmn
    rcases hP_cases with rfl | h2N
    · exact not_dvd_of_pos_lt_two_mul_ne
        (by exact_mod_cast show 0 < (P - m) + n by omega)
        (by exact_mod_cast show (P - m) + n < 2 * P by omega)
        (by exact_mod_cast show (P - m) + n ≠ P by omega)
    · exact not_dvd_of_pos_lt
        (by exact_mod_cast show 0 < (N - m) + n by omega)
        (by exact_mod_cast show (N - m) + n < P by omega)

private lemma sum_cos_pair_collocAngle {P N : ℕ} (hP_pos : 0 < P) (hdvdNP : N ∣ P)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m + 1 ≤ N) (hn1 : 1 ≤ n) (hnN : 2 * n + 1 ≤ N)
    (κm κn : ℝ) :
    ∑ j : Fin P,
        (Real.cos ((m : ℝ) * collocAngle P j) +
          κm * Real.cos (((N - m : ℕ) : ℝ) * collocAngle P j)) *
        (Real.cos ((n : ℝ) * collocAngle P j) +
          κn * Real.cos (((N - n : ℕ) : ℝ) * collocAngle P j)) =
      if m = n then
        (P : ℝ) / 2 * (1 + κm * κn) +
          (if (P : ℤ) ∣ (N : ℤ) then (P : ℝ) / 2 * (κm + κn) else 0)
      else 0 := by
  have hNP : N ≤ P := Nat.le_of_dvd hP_pos hdvdNP
  obtain ⟨hsub1, hsub2, hsub3, hsub4, hsub5, hsub6⟩ :=
    pair_not_dvd_aux hP_pos hdvdNP hm1 hmN hn1 hnN
  let θ := collocAngle P
  have h1 :
      ∑ j : Fin P, Real.cos ((m : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j) =
        if m = n then (P : ℝ) / 2 else 0 := by
    have h := sum_cos_mul_cos_collocAngle P hP_pos (m : ℤ) (n : ℤ)
    have hd : (P : ℤ) ∣ (m : ℤ) - (n : ℤ) ↔ m = n := by
      rw [dvd_iff_eq_of_abs_lt (by omega) (by omega)]
      omega
    simp only [Int.cast_natCast] at h
    rw [h]
    by_cases hmn : m = n
    · subst hmn
      simp [hsub1]
    · simp [mt hd.mp hmn, hsub1, hmn]
  have h2 :
      ∑ j : Fin P, Real.cos ((m : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j) =
        if m = n ∧ (P : ℤ) ∣ (N : ℤ) then (P : ℝ) / 2 else 0 := by
    have h := sum_cos_mul_cos_collocAngle P hP_pos (m : ℤ) (((N - n : ℕ) : ℤ))
    have hsum_eq : (m : ℤ) + ((N - n : ℕ) : ℤ) = (N : ℤ) + ((m : ℤ) - (n : ℤ)) := by omega
    simp only [Int.cast_natCast] at h
    rw [h]
    by_cases hmn : m = n
    · subst hmn
      have hdN : (P : ℤ) ∣ (m : ℤ) + ((N - m : ℕ) : ℤ) ↔ (P : ℤ) ∣ (N : ℤ) := by
        rw [hsum_eq]; simp
      by_cases hPN : (P : ℤ) ∣ (N : ℤ)
      · simp [hsub2, hdN.mpr hPN, hPN]
      · simp [hsub2, mt hdN.mp hPN, hPN]
    · simp [hsub2, hsub5 hmn, hmn]
  have h3 :
      ∑ j : Fin P, Real.cos (((N - m : ℕ) : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j) =
        if m = n ∧ (P : ℤ) ∣ (N : ℤ) then (P : ℝ) / 2 else 0 := by
    have h := sum_cos_mul_cos_collocAngle P hP_pos (((N - m : ℕ) : ℤ)) (n : ℤ)
    have hsum_eq : ((N - m : ℕ) : ℤ) + (n : ℤ) = (N : ℤ) + ((n : ℤ) - (m : ℤ)) := by omega
    simp only [Int.cast_natCast] at h
    rw [h]
    by_cases hmn : m = n
    · subst hmn
      have hdN : (P : ℤ) ∣ ((N - m : ℕ) : ℤ) + (m : ℤ) ↔ (P : ℤ) ∣ (N : ℤ) := by
        rw [hsum_eq]; simp
      by_cases hPN : (P : ℤ) ∣ (N : ℤ)
      · simp [hsub3, hdN.mpr hPN, hPN]
      · simp [hsub3, mt hdN.mp hPN, hPN]
    · simp [hsub3, hsub6 hmn, hmn]
  have h4 :
      ∑ j : Fin P, Real.cos (((N - m : ℕ) : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j) =
        if m = n then (P : ℝ) / 2 else 0 := by
    have h := sum_cos_mul_cos_collocAngle P hP_pos (((N - m : ℕ) : ℤ)) (((N - n : ℕ) : ℤ))
    have hd : (P : ℤ) ∣ ((N - m : ℕ) : ℤ) - ((N - n : ℕ) : ℤ) ↔ m = n := by
      rw [dvd_iff_eq_of_abs_lt (by omega) (by omega)]
      omega
    simp only [Int.cast_natCast] at h
    rw [h]
    by_cases hmn : m = n
    · subst hmn
      simp [hsub4]
    · simp [mt hd.mp hmn, hsub4, hmn]
  have hexpand :
      (∑ j : Fin P,
        (Real.cos ((m : ℝ) * θ j) + κm * Real.cos (((N - m : ℕ) : ℝ) * θ j)) *
        (Real.cos ((n : ℝ) * θ j) + κn * Real.cos (((N - n : ℕ) : ℝ) * θ j))) =
      (∑ j : Fin P, Real.cos ((m : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j)) +
        κn * (∑ j : Fin P, Real.cos ((m : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j)) +
        κm * (∑ j : Fin P, Real.cos (((N - m : ℕ) : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j)) +
        (κm * κn) * (∑ j : Fin P,
          Real.cos (((N - m : ℕ) : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, h1, h2, h3, h4]
  by_cases hmn : m = n
  · subst hmn; by_cases hPN : (P : ℤ) ∣ (N : ℤ) <;> simp [hPN] <;> ring
  · simp [hmn]

private lemma sum_sin_pair_collocAngle {P N : ℕ} (hP_pos : 0 < P) (hdvdNP : N ∣ P)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m + 1 ≤ N) (hn1 : 1 ≤ n) (hnN : 2 * n + 1 ≤ N)
    (κm κn : ℝ) :
    ∑ j : Fin P,
        (Real.sin ((m : ℝ) * collocAngle P j) -
          κm * Real.sin (((N - m : ℕ) : ℝ) * collocAngle P j)) *
        (Real.sin ((n : ℝ) * collocAngle P j) -
          κn * Real.sin (((N - n : ℕ) : ℝ) * collocAngle P j)) =
      if m = n then
        (P : ℝ) / 2 * (1 + κm * κn) +
          (if (P : ℤ) ∣ (N : ℤ) then (P : ℝ) / 2 * (κm + κn) else 0)
      else 0 := by
  have hNP : N ≤ P := Nat.le_of_dvd hP_pos hdvdNP
  obtain ⟨hsub1, hsub2, hsub3, hsub4, hsub5, hsub6⟩ :=
    pair_not_dvd_aux hP_pos hdvdNP hm1 hmN hn1 hnN
  let θ := collocAngle P
  have h1 :
      ∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.sin ((n : ℝ) * θ j) =
        if m = n then (P : ℝ) / 2 else 0 := by
    have h := sum_sin_mul_sin_collocAngle P hP_pos (m : ℤ) (n : ℤ)
    have hd : (P : ℤ) ∣ (m : ℤ) - (n : ℤ) ↔ m = n := by
      rw [dvd_iff_eq_of_abs_lt (by omega) (by omega)]; omega
    simp only [Int.cast_natCast] at h; rw [h]
    by_cases hmn : m = n
    · subst hmn; simp [hsub1]
    · simp [mt hd.mp hmn, hsub1, hmn]
  have h2 :
      ∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.sin (((N - n : ℕ) : ℝ) * θ j) =
        if m = n ∧ (P : ℤ) ∣ (N : ℤ) then -((P : ℝ) / 2) else 0 := by
    have h := sum_sin_mul_sin_collocAngle P hP_pos (m : ℤ) (((N - n : ℕ) : ℤ))
    have hsum_eq : (m : ℤ) + ((N - n : ℕ) : ℤ) = (N : ℤ) + ((m : ℤ) - (n : ℤ)) := by omega
    simp only [Int.cast_natCast] at h; rw [h]
    by_cases hmn : m = n
    · subst hmn
      have hdN : (P : ℤ) ∣ (m : ℤ) + ((N - m : ℕ) : ℤ) ↔ (P : ℤ) ∣ (N : ℤ) := by
        rw [hsum_eq]; simp
      by_cases hPN : (P : ℤ) ∣ (N : ℤ)
      · simp [hsub2, hdN.mpr hPN, hPN]
      · simp [hsub2, mt hdN.mp hPN, hPN]
    · simp [hsub2, hsub5 hmn, hmn]
  have h3 :
      ∑ j : Fin P, Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.sin ((n : ℝ) * θ j) =
        if m = n ∧ (P : ℤ) ∣ (N : ℤ) then -((P : ℝ) / 2) else 0 := by
    have h := sum_sin_mul_sin_collocAngle P hP_pos (((N - m : ℕ) : ℤ)) (n : ℤ)
    have hsum_eq : ((N - m : ℕ) : ℤ) + (n : ℤ) = (N : ℤ) + ((n : ℤ) - (m : ℤ)) := by omega
    simp only [Int.cast_natCast] at h; rw [h]
    by_cases hmn : m = n
    · subst hmn
      have hdN : (P : ℤ) ∣ ((N - m : ℕ) : ℤ) + (m : ℤ) ↔ (P : ℤ) ∣ (N : ℤ) := by
        rw [hsum_eq]; simp
      by_cases hPN : (P : ℤ) ∣ (N : ℤ)
      · simp [hsub3, hdN.mpr hPN, hPN]
      · simp [hsub3, mt hdN.mp hPN, hPN]
    · simp [hsub3, hsub6 hmn, hmn]
  have h4 :
      ∑ j : Fin P, Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.sin (((N - n : ℕ) : ℝ) * θ j) =
        if m = n then (P : ℝ) / 2 else 0 := by
    have h := sum_sin_mul_sin_collocAngle P hP_pos (((N - m : ℕ) : ℤ)) (((N - n : ℕ) : ℤ))
    have hd : (P : ℤ) ∣ ((N - m : ℕ) : ℤ) - ((N - n : ℕ) : ℤ) ↔ m = n := by
      rw [dvd_iff_eq_of_abs_lt (by omega) (by omega)]; omega
    simp only [Int.cast_natCast] at h; rw [h]
    by_cases hmn : m = n
    · subst hmn; simp [hsub4]
    · simp [mt hd.mp hmn, hsub4, hmn]
  have hexpand :
      (∑ j : Fin P,
        (Real.sin ((m : ℝ) * θ j) - κm * Real.sin (((N - m : ℕ) : ℝ) * θ j)) *
        (Real.sin ((n : ℝ) * θ j) - κn * Real.sin (((N - n : ℕ) : ℝ) * θ j))) =
      (∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.sin ((n : ℝ) * θ j)) -
        κn * (∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.sin (((N - n : ℕ) : ℝ) * θ j)) -
        κm * (∑ j : Fin P, Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.sin ((n : ℝ) * θ j)) +
        (κm * κn) * (∑ j : Fin P,
          Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.sin (((N - n : ℕ) : ℝ) * θ j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, h1, h2, h3, h4]
  by_cases hmn : m = n
  · subst hmn; by_cases hPN : (P : ℤ) ∣ (N : ℤ) <;> simp [hPN] <;> ring
  · simp [hmn]

private lemma sum_sin_cos_pair_collocAngle {P N : ℕ} (hP_pos : 0 < P) (m n : ℕ) (κm κn : ℝ) :
    ∑ j : Fin P,
        (Real.sin ((m : ℝ) * collocAngle P j) -
          κm * Real.sin (((N - m : ℕ) : ℝ) * collocAngle P j)) *
        (Real.cos ((n : ℝ) * collocAngle P j) +
          κn * Real.cos (((N - n : ℕ) : ℝ) * collocAngle P j)) = 0 := by
  let θ := collocAngle P
  have h1 : ∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j) = 0 := by
    simpa using sum_sin_mul_cos_collocAngle P hP_pos (m : ℤ) (n : ℤ)
  have h2 :
      ∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j) = 0 := by
    simpa using sum_sin_mul_cos_collocAngle P hP_pos (m : ℤ) (((N - n : ℕ) : ℤ))
  have h3 :
      ∑ j : Fin P, Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j) = 0 := by
    simpa using sum_sin_mul_cos_collocAngle P hP_pos (((N - m : ℕ) : ℤ)) (n : ℤ)
  have h4 :
      ∑ j : Fin P, Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j) = 0 := by
    simpa using sum_sin_mul_cos_collocAngle P hP_pos (((N - m : ℕ) : ℤ)) (((N - n : ℕ) : ℤ))
  have hexpand :
      (∑ j : Fin P,
        (Real.sin ((m : ℝ) * θ j) - κm * Real.sin (((N - m : ℕ) : ℝ) * θ j)) *
        (Real.cos ((n : ℝ) * θ j) + κn * Real.cos (((N - n : ℕ) : ℝ) * θ j))) =
      (∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j)) +
        κn * (∑ j : Fin P, Real.sin ((m : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j)) -
        κm * (∑ j : Fin P, Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.cos ((n : ℝ) * θ j)) -
        (κm * κn) *
          (∑ j : Fin P,
            Real.sin (((N - m : ℕ) : ℝ) * θ j) * Real.cos (((N - n : ℕ) : ℝ) * θ j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, h1, h2, h3, h4]
  ring

/-- General Gram matrix entry formula for `Gᵀ * G` when `Odd N`, `0 < P`, and `N ∣ P`
(i.e. `P = α * N` with `1 ≤ α`). -/
theorem dsmGramMatrix_entry_of_dvd {ρ R : ℝ} {N P : ℕ} (hN : Odd N) (hP_pos : 0 < P)
    (hdvdNP : N ∣ P) (k l : Fin N) :
    ((dsmCollocMatrix ρ R N P)ᵀ * dsmCollocMatrix ρ R N P) k l =
      if k = l then
        if k.val = 0 then (P : ℝ) * (N : ℝ)
        else
          let m := (k.val + 1) / 2
          let κm := (ρ / R) ^ (N - 2 * m)
          (P : ℝ) * (N : ℝ) / 4 * (1 + κm ^ 2) +
            (if (P : ℤ) ∣ (N : ℤ) then (P : ℝ) * (N : ℝ) / 2 * κm else 0)
      else 0 := by
  have hNP : N ≤ P := Nat.le_of_dvd hP_pos hdvdNP
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN2_nonneg : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dsmCollocMatrix_apply]
  have hk_lt : k.val < N := k.isLt
  have hl_lt : l.val < N := l.isLt
  rcases hN with ⟨K, rfl⟩
  by_cases hkl : k = l
  · subst hkl
    by_cases hk0 : k.val = 0
    · simp [dsmBasisPolar_def, hk0,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * K + 1 by positivity)]
      ring
    · set m := (k.val + 1) / 2
      have hm1 : 1 ≤ m := by omega
      have hmN : 2 * m + 1 ≤ 2 * K + 1 := by omega
      by_cases hkeven : k.val % 2 = 0
      · have hterm : ∀ j : Fin P,
            dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) =
            ((2 * K + 1 : ℕ) : ℝ) / 2 *
              ((Real.cos ((m : ℝ) * collocAngle P j) +
                  (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                    Real.cos ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j)) *
                (Real.cos ((m : ℝ) * collocAngle P j) +
                  (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                    Real.cos ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j))) := by
          intro j
          rw [dsmBasisPolar_one_cases]
          simp only [hk0, ↓reduceIte, hkeven, m]
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hN2_nonneg]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [sum_cos_pair_collocAngle hP_pos hdvdNP hm1 hmN hm1 hmN]
        simp only [↓reduceIte, hk0]
        split_ifs <;> simp only [m] <;> ring
      · have hterm : ∀ j : Fin P,
            dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) =
            ((2 * K + 1 : ℕ) : ℝ) / 2 *
              ((Real.sin ((m : ℝ) * collocAngle P j) -
                  (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                    Real.sin ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j)) *
                (Real.sin ((m : ℝ) * collocAngle P j) -
                  (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                    Real.sin ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j))) := by
          intro j
          rw [dsmBasisPolar_one_cases]
          simp only [hk0, ↓reduceIte, hkeven, m]
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hN2_nonneg]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [sum_sin_pair_collocAngle hP_pos hdvdNP hm1 hmN hm1 hmN]
        simp only [↓reduceIte, hk0]
        split_ifs <;> simp only [m] <;> ring
  · rw [ite_eq_right (fun h ↦ absurd h hkl)]
    by_cases hk0 : k.val = 0
    · have hl0 : l.val ≠ 0 := fun h ↦ hkl (Fin.ext (hk0.trans h.symm))
      set n := (l.val + 1) / 2
      have hn1 : 1 ≤ n := by omega
      have hnN : 2 * n + 1 ≤ 2 * K + 1 := by omega
      by_cases hleven : l.val % 2 = 0
      · have hterm : ∀ j : Fin P,
            dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
              dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
            (Real.sqrt (2 * K + 1 : ℕ) * Real.sqrt (((2 * K + 1 : ℕ) : ℝ) / 2)) *
              (Real.cos ((n : ℝ) * collocAngle P j) +
                (ρ / R) ^ ((2 * K + 1) - 2 * n) *
                  Real.cos ((((2 * K + 1) - n : ℕ) : ℝ) * collocAngle P j)) := by
          intro j
          rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
          simp only [hk0, ↓reduceIte, hl0, hleven, mul_assoc, n]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_cos_basis_collocAngle hP_pos hNP hn1 hnN,
          sum_cos_refl_basis_collocAngle hP_pos hNP hn1 hnN]
        ring
      · have hterm : ∀ j : Fin P,
            dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
              dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
            (Real.sqrt (2 * K + 1 : ℕ) * Real.sqrt (((2 * K + 1 : ℕ) : ℝ) / 2)) *
              (Real.sin ((n : ℝ) * collocAngle P j) -
                (ρ / R) ^ ((2 * K + 1) - 2 * n) *
                  Real.sin ((((2 * K + 1) - n : ℕ) : ℝ) * collocAngle P j)) := by
          intro j
          rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
          simp only [hk0, ↓reduceIte, hl0, hleven, mul_assoc, n]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sum_sin_basis_collocAngle hP_pos, sum_sin_basis_collocAngle hP_pos]
        ring
    · by_cases hl0 : l.val = 0
      · set m := (k.val + 1) / 2
        have hm1 : 1 ≤ m := by omega
        have hmN : 2 * m + 1 ≤ 2 * K + 1 := by omega
        by_cases hkeven : k.val % 2 = 0
        · have hterm : ∀ j : Fin P,
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
                dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
              (Real.sqrt (((2 * K + 1 : ℕ) : ℝ) / 2) * Real.sqrt (2 * K + 1 : ℕ)) *
                (Real.cos ((m : ℝ) * collocAngle P j) +
                  (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                    Real.cos ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j)) := by
            intro j
            rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
            simp only [hk0, ↓reduceIte, hkeven, hl0, m]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_cos_basis_collocAngle hP_pos hNP hm1 hmN,
            sum_cos_refl_basis_collocAngle hP_pos hNP hm1 hmN]
          ring
        · have hterm : ∀ j : Fin P,
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
                dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
              (Real.sqrt (((2 * K + 1 : ℕ) : ℝ) / 2) * Real.sqrt (2 * K + 1 : ℕ)) *
                (Real.sin ((m : ℝ) * collocAngle P j) -
                  (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                    Real.sin ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j)) := by
            intro j
            rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
            simp only [hk0, ↓reduceIte, hkeven, hl0, m]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [sum_sin_basis_collocAngle hP_pos, sum_sin_basis_collocAngle hP_pos]
          ring
      · set m := (k.val + 1) / 2
        set n := (l.val + 1) / 2
        have hm1 : 1 ≤ m := by omega
        have hmN : 2 * m + 1 ≤ 2 * K + 1 := by omega
        have hn1 : 1 ≤ n := by omega
        have hnN : 2 * n + 1 ≤ 2 * K + 1 := by omega
        by_cases hkeven : k.val % 2 = 0 <;> by_cases hleven : l.val % 2 = 0
        · have hmn : m ≠ n := by
            have hne_val : k.val ≠ l.val := fun h ↦ hkl (Fin.ext h)
            omega
          have hterm : ∀ j : Fin P,
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
                dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
              (((2 * K + 1 : ℕ) : ℝ) / 2) *
                ((Real.cos ((m : ℝ) * collocAngle P j) +
                    (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                      Real.cos ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j)) *
                  (Real.cos ((n : ℝ) * collocAngle P j) +
                    (ρ / R) ^ ((2 * K + 1) - 2 * n) *
                      Real.cos ((((2 * K + 1) - n : ℕ) : ℝ) * collocAngle P j))) := by
            intro j
            rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
            simp only [hk0, ↓reduceIte, hkeven, hl0, hleven, m, n]
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hN2_nonneg]
          simp_rw [hterm, ← Finset.mul_sum]
          rw [sum_cos_pair_collocAngle hP_pos hdvdNP hm1 hmN hn1 hnN,
            ite_eq_right (fun h ↦ absurd h hmn), mul_zero]
        · have hterm : ∀ j : Fin P,
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
                dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
              (((2 * K + 1 : ℕ) : ℝ) / 2) *
                ((Real.sin ((n : ℝ) * collocAngle P j) -
                    (ρ / R) ^ ((2 * K + 1) - 2 * n) *
                      Real.sin ((((2 * K + 1) - n : ℕ) : ℝ) * collocAngle P j)) *
                  (Real.cos ((m : ℝ) * collocAngle P j) +
                    (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                      Real.cos ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j))) := by
            intro j
            rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
            simp only [hk0, ↓reduceIte, hkeven, hl0, hleven, m, n]
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hN2_nonneg, mul_comm (_ + _) (_ - _)]
          simp_rw [hterm, ← Finset.mul_sum]
          rw [sum_sin_cos_pair_collocAngle hP_pos, mul_zero]
        · have hterm : ∀ j : Fin P,
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
                dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
              (((2 * K + 1 : ℕ) : ℝ) / 2) *
                ((Real.sin ((m : ℝ) * collocAngle P j) -
                    (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                      Real.sin ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j)) *
                  (Real.cos ((n : ℝ) * collocAngle P j) +
                    (ρ / R) ^ ((2 * K + 1) - 2 * n) *
                      Real.cos ((((2 * K + 1) - n : ℕ) : ℝ) * collocAngle P j))) := by
            intro j
            rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
            simp only [hk0, ↓reduceIte, hkeven, hl0, hleven, m, n]
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hN2_nonneg]
          simp_rw [hterm, ← Finset.mul_sum]
          rw [sum_sin_cos_pair_collocAngle hP_pos, mul_zero]
        · have hmn : m ≠ n := by
            have hne_val : k.val ≠ l.val := fun h ↦ hkl (Fin.ext h)
            omega
          have hterm : ∀ j : Fin P,
              dsmBasisPolar ρ R (2 * K + 1) k 1 (collocAngle P j) *
                dsmBasisPolar ρ R (2 * K + 1) l 1 (collocAngle P j) =
              (((2 * K + 1 : ℕ) : ℝ) / 2) *
                ((Real.sin ((m : ℝ) * collocAngle P j) -
                    (ρ / R) ^ ((2 * K + 1) - 2 * m) *
                      Real.sin ((((2 * K + 1) - m : ℕ) : ℝ) * collocAngle P j)) *
                  (Real.sin ((n : ℝ) * collocAngle P j) -
                    (ρ / R) ^ ((2 * K + 1) - 2 * n) *
                      Real.sin ((((2 * K + 1) - n : ℕ) : ℝ) * collocAngle P j))) := by
            intro j
            rw [dsmBasisPolar_one_cases, dsmBasisPolar_one_cases]
            simp only [hk0, ↓reduceIte, hkeven, hl0, hleven, m, n]
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hN2_nonneg]
          simp_rw [hterm, ← Finset.mul_sum]
          rw [sum_sin_pair_collocAngle hP_pos hdvdNP hm1 hmN hn1 hnN,
            ite_eq_right (fun h ↦ absurd h hmn), mul_zero]

/-- **Lemma 4.2**: For `P = N` with odd `N`, the normal matrix `Gᵀ * G` is
diagonal with diagonal entries `dsmGramDiag ρ R N`. -/
theorem dsmGramMatrix_eq_diagonal (ρ R : ℝ) {N : ℕ} (hN : Odd N) :
    (dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N =
      Matrix.diagonal (dsmGramDiag ρ R N) := by
  ext k l
  rw [dsmGramMatrix_entry_of_dvd hN hN.pos dvd_rfl k l, Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, dvd_refl, dsmGramDiag_def]
    split_ifs with hk0 <;> ring
  · simp [hkl]

/-- Diagonal entry `(0, 0)` of `Gᵀ * G` for `P = N` equals `N^2` (Lemma 4.2). -/
theorem dsmGramMatrix_diag_zero (ρ R : ℝ) {N : ℕ} (hN : Odd N) :
    ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N) ⟨0, hN.pos⟩ ⟨0, hN.pos⟩ =
      (N : ℝ) ^ 2 := by
  rw [dsmGramMatrix_eq_diagonal ρ R hN, Matrix.diagonal_apply_eq, dsmGramDiag_zero hN.pos]

/-- Diagonal entry `(k, k)` of `Gᵀ * G` for `P = N` and `1 ≤ k < N` equals
`(N^2 / 4) * (1 + (ρ / R)^(N - 2m))^2` where `m = (k + 1) / 2` (Lemma 4.2). -/
theorem dsmGramMatrix_diag_pos_idx (ρ R : ℝ) {N : ℕ} (hN : Odd N) (k : Fin N) (hk : k.val ≠ 0) :
    ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N) k k =
      (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2 * ((k.val + 1) / 2))) ^ 2 := by
  rw [dsmGramMatrix_eq_diagonal ρ R hN, Matrix.diagonal_apply_eq, dsmGramDiag_def,
    ite_eq_right (fun h ↦ absurd h hk)]

/-- For any `0 < P` with `N ∣ P` and odd `N`, the off-diagonal entries of `Gᵀ * G` vanish. -/
theorem dsmGramMatrix_offDiag_of_dvd (ρ R : ℝ) {N P : ℕ} (hN : Odd N) (hP_pos : 0 < P)
    (hdvdNP : N ∣ P) ⦃k l : Fin N⦄ (hkl : k ≠ l) :
    ((dsmCollocMatrix ρ R N P)ᵀ * dsmCollocMatrix ρ R N P) k l = 0 := by
  rw [dsmGramMatrix_entry_of_dvd hN hP_pos hdvdNP k l, ite_eq_right (fun h ↦ absurd h hkl)]

end GramMatrix

/-! ### 3. Unique existence of DSM-QR approximate solutions (Theorem 1.1) -/

section UniqueExistence

private lemma isUnit_of_gram_eq_diagonal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (d : Fin N → ℝ) (hd : ∀ k, d k ≠ 0) (hgram : Aᵀ * A = Matrix.diagonal d) :
    IsUnit A := by
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun k ↦ (d k)⁻¹) * Aᵀ
  have hBA : B * A = 1 := by
    calc
      B * A = Matrix.diagonal (fun k ↦ (d k)⁻¹) * (Aᵀ * A) := by
        simp only [B, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d := by rw [hgram]
      _ = 1 := by
        ext i j
        rw [Matrix.diagonal_mul_diagonal]
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · exact inv_mul_cancel₀ (hd i)
        · rfl
  exact ⟨⟨A, B, mul_eq_one_comm.mp hBA, hBA⟩, rfl⟩

private lemma mulVec_transpose_injective_of_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUnit A) : Function.Injective Aᵀ.mulVec := by
  rcases hA with ⟨u, rfl⟩
  have hAt : IsUnit (u.val)ᵀ :=
    ⟨⟨(u.val)ᵀ, (u⁻¹.val)ᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩, rfl⟩
  exact Matrix.mulVec_injective_of_isUnit hAt

private lemma dsmGramMatrix_eq_diagonal_of_dvd (ρ R : ℝ) {N P : ℕ} (hN : Odd N) (hP_pos : 0 < P)
    (hdvdNP : N ∣ P) :
    (dsmCollocMatrix ρ R N P)ᵀ * dsmCollocMatrix ρ R N P =
      Matrix.diagonal fun k : Fin N ↦
        ((dsmCollocMatrix ρ R N P)ᵀ * dsmCollocMatrix ρ R N P) k k := by
  ext k l
  rw [Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    simp
  · rw [ite_eq_right (fun h ↦ absurd h hkl),
      dsmGramMatrix_offDiag_of_dvd ρ R hN hP_pos hdvdNP hkl]

private lemma dsmGramMatrix_diag_of_dvd_pos {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N P : ℕ} (hN : Odd N) (hP_pos : 0 < P) (hdvdNP : N ∣ P) (k : Fin N) :
    0 < ((dsmCollocMatrix ρ R N P)ᵀ * dsmCollocMatrix ρ R N P) k k := by
  rw [dsmGramMatrix_entry_of_dvd hN hP_pos hdvdNP k k]
  simp only [↓reduceIte]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hP_pos' : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
  have hκ : 0 < ρ / R := div_pos hρ hR
  split_ifs with hk0 hPN
  · exact mul_pos hP_pos' hN_pos
  · positivity
  · positivity

/-- For `0 < ρ`, `0 < R`, odd `N`, and any `0 < P` with `N ∣ P` (in particular `P = α * N` with
`1 ≤ α`), the normal matrix `Gᵀ * G` is invertible (`IsUnit`). -/
theorem isUnit_dsmGramMatrix_of_dvd {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N P : ℕ} (hN : Odd N) (hP_pos : 0 < P) (hdvdNP : N ∣ P) :
    IsUnit ((dsmCollocMatrix ρ R N P)ᵀ * dsmCollocMatrix ρ R N P) := by
  rw [dsmGramMatrix_eq_diagonal_of_dvd ρ R hN hP_pos hdvdNP, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro k
  exact isUnit_iff_ne_zero.mpr (dsmGramMatrix_diag_of_dvd_pos hρ hR hN hP_pos hdvdNP k).ne'

/-- For `0 < ρ`, `0 < R`, and odd `N`, the square Gram matrix `Gᵀ * G` is invertible (`IsUnit`). -/
theorem isUnit_dsmGramMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N) :
    IsUnit ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N) :=
  isUnit_dsmGramMatrix_of_dvd hρ hR hN hN.pos dvd_rfl

/-- Explicit diagonal inverse of `Gᵀ * G` for `P = N`. -/
theorem inv_dsmGramMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N) :
    ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N)⁻¹ =
      Matrix.diagonal fun k : Fin N ↦ (dsmGramDiag ρ R N k)⁻¹ := by
  rw [dsmGramMatrix_eq_diagonal ρ R hN]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · rw [inv_mul_cancel₀ (dsmGramDiag_pos hρ hR hN.pos i).ne']
  · rfl

/-- **Theorem 1.1 (`\label{thm:unique-existence}`, matrix invertibility)**: For `0 < ρ`, `0 < R`,
and odd `N`, the square collocation matrix `G = dsmCollocMatrix ρ R N N` is invertible
(`IsUnit`). -/
theorem isUnit_dsmCollocMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {N : ℕ} (hN : Odd N) :
    IsUnit (dsmCollocMatrix ρ R N N) :=
  isUnit_of_gram_eq_diagonal (dsmCollocMatrix ρ R N N) (dsmGramDiag ρ R N)
    (fun k ↦ (dsmGramDiag_pos hρ hR hN.pos k).ne') (dsmGramMatrix_eq_diagonal ρ R hN)

/-- Explicit DSM-QR collocation coefficients `Q_k = (Gᵀ G)_{kk}⁻¹ ∑_j ψ_k(1, θ_j) f(ρ exp(i θ_j))`
from equation `(4.21)`. -/
noncomputable def dsmCollocCoeffs (ρ R : ℝ) (N : ℕ) (f : ℂ → ℝ) : Fin N → ℝ :=
  fun k ↦ (dsmGramDiag ρ R N k)⁻¹ *
    ∑ j : Fin N, dsmBasisPolar ρ R N k 1 (collocAngle N j) * f (dsmCollocPt ρ N j)

/-- Definitional formula for `dsmCollocCoeffs`. -/
theorem dsmCollocCoeffs_def (ρ R : ℝ) (N : ℕ) (f : ℂ → ℝ) :
    dsmCollocCoeffs ρ R N f =
      fun k ↦ (dsmGramDiag ρ R N k)⁻¹ *
        ∑ j : Fin N, dsmBasisPolar ρ R N k 1 (collocAngle N j) * f (dsmCollocPt ρ N j) :=
  rfl

/-- Matrix-vector representation `Q = (Gᵀ G)⁻¹ Gᵀ f` of `dsmCollocCoeffs`. -/
theorem dsmCollocCoeffs_eq_inv_gram_mulVec {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N : ℕ} (hN : Odd N) (f : ℂ → ℝ) :
    dsmCollocCoeffs ρ R N f =
      ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N)⁻¹ *ᵥ
        ((dsmCollocMatrix ρ R N N)ᵀ *ᵥ dsmBoundaryRhs ρ N f) := by
  rw [inv_dsmGramMatrix hρ hR hN]
  ext k
  rw [Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, dsmCollocCoeffs_def]
  simp only [Matrix.transpose_apply, dsmCollocMatrix_apply, dsmBoundaryRhs_apply]

/-- For `0 < ρ`, `0 < R`, and odd `N`, `dsmCollocCoeffs ρ R N f` solves `G *ᵥ Q = f`. -/
theorem dsmCollocMatrix_mulVec_dsmCollocCoeffs {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N : ℕ} (hN : Odd N) (f : ℂ → ℝ) :
    dsmCollocMatrix ρ R N N *ᵥ dsmCollocCoeffs ρ R N f = dsmBoundaryRhs ρ N f := by
  let G := dsmCollocMatrix ρ R N N
  have hG : IsUnit G := isUnit_dsmCollocMatrix hρ hR hN
  have hGtG_mul_inv : (Gᵀ * G) * (Gᵀ * G)⁻¹ = 1 := by
    have hmul_eq :
        ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N) *
          ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N)⁻¹ =
        Matrix.diagonal (dsmGramDiag ρ R N) *
          Matrix.diagonal fun k : Fin N ↦ (dsmGramDiag ρ R N k)⁻¹ :=
      congrArg₂ (· * ·) (dsmGramMatrix_eq_diagonal ρ R hN) (inv_dsmGramMatrix hρ hR hN)
    change ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N) *
      ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N)⁻¹ = 1
    rw [hmul_eq]
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (dsmGramDiag_pos hρ hR hN.pos i).ne'
    · rfl
  have hnorm_eq : (Gᵀ * G) *ᵥ dsmCollocCoeffs ρ R N f = Gᵀ *ᵥ dsmBoundaryRhs ρ N f := by
    rw [dsmCollocCoeffs_eq_inv_gram_mulVec hρ hR hN, Matrix.mulVec_mulVec, hGtG_mul_inv,
      Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec] at hnorm_eq
  exact mulVec_transpose_injective_of_isUnit hG hnorm_eq

/-- **Theorem 1.1**: For `0 < ρ`, `0 < R`, odd `N`, and any
boundary function `f : ℂ → ℝ`, there exists a unique coefficient vector `Q : Fin N → ℝ` solving
the DSM-QR collocation linear system `G *ᵥ Q = dsmBoundaryRhs ρ N f`. -/
theorem existsUnique_dsmCollocCoeffs {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N : ℕ} (hN : Odd N) (f : ℂ → ℝ) :
    ∃! Q : Fin N → ℝ, dsmCollocMatrix ρ R N N *ᵥ Q = dsmBoundaryRhs ρ N f := by
  refine ⟨dsmCollocCoeffs ρ R N f, dsmCollocMatrix_mulVec_dsmCollocCoeffs hρ hR hN f, ?_⟩
  intro Q hQ
  have hG := isUnit_dsmCollocMatrix hρ hR hN
  exact Matrix.mulVec_injective_of_isUnit hG
    (hQ.trans (dsmCollocMatrix_mulVec_dsmCollocCoeffs hρ hR hN f).symm)

/-- **Theorem 1.1 (`\label{thm:unique-existence}`, collocation form)**: For `0 < ρ`, `0 < R`, odd
`N`, and any boundary data `f : ℂ → ℝ`, there exists a unique coefficient vector `Q : Fin N → ℝ`
such that the DSM-QR approximate potential `dsmApprox ρ R N Q` interpolates `f` at every
collocation point `dsmCollocPt ρ N j`. -/
theorem existsUnique_dsmApprox_colloc {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N : ℕ} (hN : Odd N) (f : ℂ → ℝ) :
    ∃! Q : Fin N → ℝ, ∀ j : Fin N,
      dsmApprox ρ R N Q (dsmCollocPt ρ N j) = f (dsmCollocPt ρ N j) := by
  simpa only [← dsmCollocMatrix_mulVec_eq_iff hρ.ne' R N N _ f] using
    existsUnique_dsmCollocCoeffs hρ hR hN f

/-- **Theorem 1.1 (`\label{thm:unique-existence}`, oversampled least-squares form)**: For `0 < ρ`,
`0 < R`, odd `N`, and `P = α * N` with `1 ≤ α`, the normal equations `Gᵀ * G *ᵥ Q = Gᵀ *ᵥ f`
(equation `(4.14)`) admit a unique solution `Q : Fin N → ℝ`, which is the unique global minimizer
of the discrete least-squares objective `∑ j, ((G *ᵥ Q̃) j - f(x_j))^2` (equation `(4.13)`). -/
theorem existsUnique_dsmLeastSquaresCoeffs {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    {N α : ℕ} (hN : Odd N) (hα : 1 ≤ α) (f : ℂ → ℝ) :
    ∃! Q : Fin N → ℝ,
      ((dsmCollocMatrix ρ R N (α * N))ᵀ * dsmCollocMatrix ρ R N (α * N)) *ᵥ Q =
        (dsmCollocMatrix ρ R N (α * N))ᵀ *ᵥ dsmBoundaryRhs ρ (α * N) f ∧
      ∀ Q' : Fin N → ℝ,
        ∑ j : Fin (α * N),
          ((dsmCollocMatrix ρ R N (α * N) *ᵥ Q) j - dsmBoundaryRhs ρ (α * N) f j) ^ 2 ≤
        ∑ j : Fin (α * N),
          ((dsmCollocMatrix ρ R N (α * N) *ᵥ Q') j - dsmBoundaryRhs ρ (α * N) f j) ^ 2 := by
  have hP_pos : 0 < α * N := Nat.mul_pos (by omega) hN.pos
  have hdvdNP : N ∣ α * N := dvd_mul_left N α
  let G := dsmCollocMatrix ρ R N (α * N)
  let b := dsmBoundaryRhs ρ (α * N) f
  have hGtG : IsUnit (Gᵀ * G) := isUnit_dsmGramMatrix_of_dvd hρ hR hN hP_pos hdvdNP
  have hGtG_det : IsUnit (Gᵀ * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hGtG
  let Q₀ : Fin N → ℝ := (Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ b)
  have hnorm0 : (Gᵀ * G) *ᵥ Q₀ = Gᵀ *ᵥ b := by
    simp only [Q₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hGtG_det]
  refine ⟨Q₀, ⟨hnorm0, ?_⟩, ?_⟩
  · intro Q'
    let r : Fin (α * N) → ℝ := G *ᵥ Q₀ - b
    let δ : Fin (α * N) → ℝ := G *ᵥ (Q' - Q₀)
    have horth : dotProduct δ r = 0 := by
      calc
        dotProduct (G *ᵥ (Q' - Q₀)) r = dotProduct ((Q' - Q₀) ᵥ* Gᵀ) r := by
          rw [Matrix.vecMul_transpose]
        _ = dotProduct (Q' - Q₀) (Gᵀ *ᵥ r) :=
          (Matrix.dotProduct_mulVec (Q' - Q₀) Gᵀ r).symm
        _ = 0 := by
          have hr : Gᵀ *ᵥ r = 0 := by
            simp only [r, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm0, sub_self]
          rw [hr, dotProduct_zero]
    have hsum_eq :
        ∑ j : Fin (α * N), ((G *ᵥ Q') j - b j) ^ 2 =
          (∑ j : Fin (α * N), (r j) ^ 2) + ∑ j : Fin (α * N), (δ j) ^ 2 := by
      have hdecomp : ∀ j : Fin (α * N),
          ((G *ᵥ Q') j - b j) ^ 2 = (r j) ^ 2 + (δ j) ^ 2 + 2 * (δ j * r j) := by
        intro j
        have hlin : (G *ᵥ Q') j - b j = r j + δ j := by
          simp only [r, δ, Matrix.mulVec_sub, Pi.sub_apply]
          ring
        rw [hlin]
        ring
      simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdot : ∑ j : Fin (α * N), δ j * r j = 0 := horth
      rw [hdot]
      ring
    have hnonneg : 0 ≤ ∑ j : Fin (α * N), (δ j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hgoal :
        ∑ j : Fin (α * N), (r j) ^ 2 ≤ ∑ j : Fin (α * N), ((G *ᵥ Q') j - b j) ^ 2 := by
      linarith
    exact hgoal
  · intro Q ⟨hQ, _⟩
    exact Matrix.mulVec_injective_of_isUnit hGtG (hQ.trans hnorm0.symm)

end UniqueExistence

/-! ### 4. `ℓ²`-induced condition number of DSM-QR (Theorem 1.2) -/

section ConditionNumber

/-- The `ℓ²`-induced matrix norm `‖A‖_2 = ‖A.toEuclideanLin.toContinuousLinearMap‖` of a real
square matrix `A : Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def l2MatrixNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

/-- Definitional formula for `l2MatrixNorm`. -/
theorem l2MatrixNorm_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    l2MatrixNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
  rfl

/-- The `ℓ²`-induced condition number `cond_2(A) = ‖A‖_2 ‖A⁻¹‖_2` of a real square matrix
`A : Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def l2CondNumber {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  l2MatrixNorm A * l2MatrixNorm A⁻¹

/-- Definitional formula for `l2CondNumber`. -/
theorem l2CondNumber_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    l2CondNumber A = l2MatrixNorm A * l2MatrixNorm A⁻¹ :=
  rfl

private lemma euclideanNorm_toEuclideanLin_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ∑ k : Fin N, ((Aᵀ * A) *ᵥ x.ofLp) k * x.ofLp k := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, Matrix.toLpLin_apply, sq, abs_mul_abs_self,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private noncomputable def euclideanBasisVec {N : ℕ} (k₀ : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Pi.single k₀ 1)

private lemma norm_euclideanBasisVec {N : ℕ} (k₀ : Fin N) :
    ‖euclideanBasisVec k₀‖ = 1 := by
  have hsq : ‖euclideanBasisVec k₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k₀]
    · simp [euclideanBasisVec]
    · intro k _ hk
      simp [euclideanBasisVec, hk]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  nlinarith [norm_nonneg (euclideanBasisVec k₀)]

private lemma l2MatrixNorm_eq_sqrt_sup_of_gram_diag {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) (hd : ∀ k, 0 < d k)
    (hgram : Aᵀ * A = Matrix.diagonal d) :
    l2MatrixNorm A =
      Real.sqrt (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d) := by
  let ne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' ne_univ d
  have hM_pos : 0 < M := lt_of_lt_of_le (hd ⟨0, hN⟩) (Finset.le_sup' d (Finset.mem_univ _))
  have hM_nonneg : 0 ≤ M := hM_pos.le
  rw [l2MatrixNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun x ↦ ?_
    have hsq : ‖A.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤ (Real.sqrt M * ‖x‖) ^ 2 := by
      change ‖A.toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt M * ‖x‖) ^ 2
      rw [euclideanNorm_toEuclideanLin_sq, hgram]
      have hdiag :
          (∑ k : Fin N, (Matrix.diagonal d *ᵥ x.ofLp) k * x.ofLp k) =
            ∑ k : Fin N, d k * (x.ofLp k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec_diagonal]
        ring
      rw [hdiag, mul_pow, Real.sq_sqrt hM_nonneg, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hdk : d k ≤ M := Finset.le_sup' d (Finset.mem_univ k)
      have hxsq : 0 ≤ (x.ofLp k) ^ 2 := sq_nonneg _
      simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right hdk hxsq
    have h1 : 0 ≤ ‖A.toEuclideanLin.toContinuousLinearMap x‖ := norm_nonneg _
    have h2 : 0 ≤ Real.sqrt M * ‖x‖ := mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg x)
    nlinarith
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ne_univ d
    let e := euclideanBasisVec k₀
    have he_norm : ‖e‖ = 1 := norm_euclideanBasisVec k₀
    have hsq : ‖A.toEuclideanLin e‖ ^ 2 = M := by
      rw [euclideanNorm_toEuclideanLin_sq, hgram]
      have hsingle :
          (∑ k : Fin N, (Matrix.diagonal d *ᵥ e.ofLp) k * e.ofLp k) = d k₀ := by
        rw [Finset.sum_eq_single k₀]
        · simp [e, euclideanBasisVec, Matrix.mulVec_diagonal]
        · intro k _ hk
          simp [e, euclideanBasisVec, Matrix.mulVec_diagonal, hk]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [hsingle, ← hk₀]
    have hbound := (A.toEuclideanLin.toContinuousLinearMap).le_opNorm e
    rw [he_norm, mul_one] at hbound
    change ‖A.toEuclideanLin e‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ at hbound
    have hnonneg : 0 ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := norm_nonneg _
    rw [Real.sqrt_le_iff]
    refine ⟨hnonneg, ?_⟩
    have hbound_sq :
        ‖A.toEuclideanLin e‖ ^ 2 ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rw [hsq] at hbound_sq
    exact hbound_sq

private lemma l2MatrixNorm_inv_eq_inv_sqrt_inf_of_gram_diag {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) (hd : ∀ k, 0 < d k)
    (hgram : Aᵀ * A = Matrix.diagonal d) :
    l2MatrixNorm A⁻¹ =
      (Real.sqrt (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d))⁻¹ := by
  let ne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' ne_univ d
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' ne_univ d
  have hm_pos : 0 < m := by
    have : m = d k₀ := hk₀
    rw [this]; exact hd k₀
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun k ↦ (d k)⁻¹) * Aᵀ
  have hBA : B * A = 1 := by
    calc
      B * A = Matrix.diagonal (fun k ↦ (d k)⁻¹) * (Aᵀ * A) := by
        simp only [B, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d := by rw [hgram]
      _ = 1 := by
        ext i j
        rw [Matrix.diagonal_mul_diagonal]
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · exact inv_mul_cancel₀ (hd i).ne'
        · rfl
  have hAinv_eq : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
  have hAinvA : A⁻¹ * A = 1 := by rw [hAinv_eq]; exact hBA
  have hAAinv : A * A⁻¹ = 1 := mul_eq_one_comm.mp hAinvA
  rw [l2MatrixNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hsqrt_pos.le) fun y ↦ ?_
    let x : EuclideanSpace ℝ (Fin N) := A⁻¹.toEuclideanLin y
    have hAx : A.toEuclideanLin x = y := by
      ext i
      simp only [x, Matrix.toLpLin_apply]
      rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
    have hsq : m * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      calc
        m * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
          rw [euclideanNorm_toEuclideanLin_sq A x, hgram, EuclideanSpace.norm_sq_eq,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Matrix.mulVec_diagonal]
          have hmk : m ≤ d k := Finset.inf'_le d (Finset.mem_univ k)
          have hxsq : 0 ≤ (x.ofLp k) ^ 2 := sq_nonneg _
          have hterm : m * (x.ofLp k) ^ 2 ≤ d k * (x.ofLp k) ^ 2 :=
            mul_le_mul_of_nonneg_right hmk hxsq
          simpa [Real.norm_eq_abs, sq_abs, sq, mul_assoc] using hterm
        _ = ‖y‖ ^ 2 := by rw [hAx]
    have h1 : 0 ≤ ‖x‖ := norm_nonneg x
    have h2 : 0 ≤ ‖y‖ := norm_nonneg y
    have hmul : (Real.sqrt m * ‖x‖) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      exact hsq
    have hle1 : Real.sqrt m * ‖x‖ ≤ ‖y‖ := by nlinarith
    have hle2 : ‖x‖ ≤ (Real.sqrt m)⁻¹ * ‖y‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hsqrt_pos]
      exact hle1
    exact hle2
  · let e := euclideanBasisVec k₀
    let y : EuclideanSpace ℝ (Fin N) := A.toEuclideanLin e
    have he_norm : ‖e‖ = 1 := norm_euclideanBasisVec k₀
    have hAinv_y : A⁻¹.toEuclideanLin y = e := by
      ext i
      simp only [y, Matrix.toLpLin_apply]
      rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
    have hy_sq : ‖y‖ ^ 2 = m := by
      dsimp only [y]
      rw [euclideanNorm_toEuclideanLin_sq, hgram]
      have hsingle :
          (∑ k : Fin N, (Matrix.diagonal d *ᵥ e.ofLp) k * e.ofLp k) = d k₀ := by
        rw [Finset.sum_eq_single k₀]
        · simp [e, euclideanBasisVec, Matrix.mulVec_diagonal]
        · intro k _ hk
          simp [e, euclideanBasisVec, Matrix.mulVec_diagonal, hk]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [hsingle, ← hk₀]
    have hy_norm : ‖y‖ = Real.sqrt m := by
      rw [← Real.sqrt_sq (norm_nonneg y), hy_sq]
    have hbound := (A⁻¹.toEuclideanLin.toContinuousLinearMap).le_opNorm y
    change ‖A⁻¹.toEuclideanLin y‖ ≤ ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ at hbound
    rw [hAinv_y, he_norm, hy_norm, mul_comm] at hbound
    rw [inv_le_iff_one_le_mul₀' hsqrt_pos]
    exact hbound

/-- **Equation `(4.16)` (diagonal-Gram condition number formula)**: If `Aᵀ * A = diagonal d`
with `∀ k, 0 < d k`, then `cond_2(A) = √(max_k d_k / min_k d_k)`. -/
theorem l2CondNumber_eq_sqrt_sup_div_inf {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) (hd : ∀ k, 0 < d k)
    (hgram : Aᵀ * A = Matrix.diagonal d) :
    l2CondNumber A =
      Real.sqrt
        ((Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d) /
          (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ d)) := by
  let ne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsup_nonneg : 0 ≤ Finset.univ.sup' ne_univ d :=
    (hd ⟨0, hN⟩).le.trans (Finset.le_sup' d (Finset.mem_univ _))
  rw [l2CondNumber_def, l2MatrixNorm_eq_sqrt_sup_of_gram_diag hN A d hd hgram,
    l2MatrixNorm_inv_eq_inv_sqrt_inf_of_gram_diag hN A d hd hgram,
    Real.sqrt_div hsup_nonneg, div_eq_mul_inv]

/-- Symmetry (`Matrix.IsHermitian`) of `Gᵀ * G` for `P = N` and odd `N`. -/
theorem isHermitian_dsmGramMatrix (ρ R : ℝ) {N : ℕ} (hN : Odd N) :
    Matrix.IsHermitian ((dsmCollocMatrix ρ R N N)ᵀ * dsmCollocMatrix ρ R N N) := by
  rw [dsmGramMatrix_eq_diagonal ρ R hN]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

private lemma mem_spectrum_diagonal_real {N : ℕ} (d : Fin N → ℝ) (k : Fin N) :
    d k ∈ spectrum ℝ (Matrix.diagonal d) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  have hzero : ((d k • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.diagonal d) *
      Matrix.single k k (1 : ℝ)) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul, Matrix.zero_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hik : i = k <;> simp [hik]
    · intro r _ hr
      simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hsingle_ne : Matrix.single k k (1 : ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h k) k
    simp at h0
  have hleft := congrArg (fun M ↦ hunit.unit⁻¹.val * M) hzero
  simp only [mul_zero, ← Matrix.mul_assoc, IsUnit.val_inv_mul, one_mul] at hleft
  exact hsingle_ne hleft

/-- Largest eigenvalue `λ_max(Gᵀ * G)` (`eigenvalues₀ ⟨0, _⟩`) equals `N^2` for `0 < ρ < R`
and odd `N ≥ 3` (equation `(4.17)`). -/
theorem eigenvalues₀_dsmGramMatrix_zero {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    (isHermitian_dsmGramMatrix ρ R hN).eigenvalues₀
        ⟨0, by simpa using hN.pos⟩ = (N : ℝ) ^ 2 := by
  have : NeZero (Fintype.card (Fin N)) := ⟨by simpa using hN.pos.ne'⟩
  let G := dsmCollocMatrix ρ R N N
  let hH := isHermitian_dsmGramMatrix ρ R hN
  let idx0 : Fin (Fintype.card (Fin N)) := ⟨0, by simpa using hN.pos⟩
  let eCard : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hle : hH.eigenvalues₀ idx0 ≤ (N : ℝ) ^ 2 := by
    let j : Fin N := eCard idx0
    have hj : hH.eigenvalues j = hH.eigenvalues₀ idx0 := by
      simp [Matrix.IsHermitian.eigenvalues, j, eCard]
    rw [← hj, hH.eigenvalues_eq j]
    let v : EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
    have hdiag_sum :
        RCLike.re (dotProduct (star v.ofLp) ((Gᵀ * G) *ᵥ v.ofLp)) =
          ∑ k : Fin N, dsmGramDiag ρ R N k * (v.ofLp k) ^ 2 := by
      rw [dsmGramMatrix_eq_diagonal ρ R hN]
      simp only [RCLike.re_to_real, dotProduct, star_trivial, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hdiag_sum]
    calc
      ∑ k : Fin N, dsmGramDiag ρ R N k * (v.ofLp k) ^ 2
          ≤ ∑ k : Fin N, (N : ℝ) ^ 2 * (v.ofLp k) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (dsmGramDiag_le_sq hρ hρR hN hN3 k) (sq_nonneg _)
      _ = (N : ℝ) ^ 2 * ∑ k : Fin N, (v.ofLp k) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) ^ 2 := by
          have hsq : ‖v‖ ^ 2 = ∑ k : Fin N, (v.ofLp k) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq]
          rw [← hsq, hv_norm, one_pow, mul_one]
  have hge : (N : ℝ) ^ 2 ≤ hH.eigenvalues₀ idx0 := by
    have hmem : ((N : ℝ) ^ 2) ∈ spectrum ℝ (Gᵀ * G) := by
      rw [dsmGramMatrix_eq_diagonal ρ R hN, ← dsmGramDiag_zero hN.pos ρ R]
      exact mem_spectrum_diagonal_real (dsmGramDiag ρ R N) ⟨0, hN.pos⟩
    rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
    rcases hmem with ⟨j, hj⟩
    rw [← hj]
    exact hH.eigenvalues₀_antitone (Fin.zero_le _)
  exact le_antisymm hle hge

/-- Smallest eigenvalue `λ_min(Gᵀ * G)` (`eigenvalues₀ ⟨N - 1, _⟩`) equals
`(N^2 / 4) * (1 + (ρ / R)^(N - 2))^2` for `0 < ρ < R` and odd `N ≥ 3` (equation `(4.17)`). -/
theorem eigenvalues₀_dsmGramMatrix_last {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    (isHermitian_dsmGramMatrix ρ R hN).eigenvalues₀
        ⟨N - 1, by simpa using Nat.sub_lt hN.pos one_pos⟩ =
      (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2 := by
  let G := dsmCollocMatrix ρ R N N
  let hH := isHermitian_dsmGramMatrix ρ R hN
  let idxLast : Fin (Fintype.card (Fin N)) := ⟨N - 1, by simpa using Nat.sub_lt hN.pos one_pos⟩
  let eCard : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hge : (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2 ≤ hH.eigenvalues₀ idxLast := by
    let j : Fin N := eCard idxLast
    have hj : hH.eigenvalues j = hH.eigenvalues₀ idxLast := by
      simp [Matrix.IsHermitian.eigenvalues, j, eCard]
    rw [← hj, hH.eigenvalues_eq j]
    let v : EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
    have hdiag_sum :
        RCLike.re (dotProduct (star v.ofLp) ((Gᵀ * G) *ᵥ v.ofLp)) =
          ∑ k : Fin N, dsmGramDiag ρ R N k * (v.ofLp k) ^ 2 := by
      rw [dsmGramMatrix_eq_diagonal ρ R hN]
      simp only [RCLike.re_to_real, dotProduct, star_trivial, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hdiag_sum]
    calc
      (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2
          = ((N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2) * ∑ k : Fin N, (v.ofLp k) ^ 2 := by
            have hsq : ‖v‖ ^ 2 = ∑ k : Fin N, (v.ofLp k) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [Real.norm_eq_abs, sq]
            rw [← hsq, hv_norm, one_pow, mul_one]
      _ = ∑ k : Fin N, ((N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2) * (v.ofLp k) ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin N, dsmGramDiag ρ R N k * (v.ofLp k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (min_le_dsmGramDiag hρ hρR hN hN3 k) (sq_nonneg _)
  have hle : hH.eigenvalues₀ idxLast ≤ (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2 := by
    have hmem : ((N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2) ∈ spectrum ℝ (Gᵀ * G) := by
      rw [dsmGramMatrix_eq_diagonal ρ R hN]
      have h1 : dsmGramDiag ρ R N ⟨1, by omega⟩ =
          (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2 := by
        simp [dsmGramDiag_def]
      rw [← h1]
      exact mem_spectrum_diagonal_real (dsmGramDiag ρ R N) ⟨1, by omega⟩
    rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
    rcases hmem with ⟨j, hj⟩
    rw [← hj]
    refine hH.eigenvalues₀_antitone ?_
    rw [Fin.le_def]
    dsimp only [idxLast]
    have hi_lt :
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm j).val < N := by
      simpa using
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm j).isLt
    omega
  exact le_antisymm hle hge

/-- **Theorem 1.2 (`\label{thm:condition-number}`, exact formula)**: For `0 < ρ < R` and odd
`N ≥ 3`, the `ℓ²`-induced condition number of the DSM-QR collocation matrix `G` is
`cond_2(G) = 2 / (1 + (ρ / R)^(N - 2))`. -/
theorem l2CondNumber_dsmCollocMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    l2CondNumber (dsmCollocMatrix ρ R N N) = 2 / (1 + (ρ / R) ^ (N - 2)) := by
  have hR : 0 < R := hρ.trans hρR
  let ne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN.pos⟩, Finset.mem_univ _⟩
  have hsup :
      Finset.univ.sup' ne_univ (dsmGramDiag ρ R N) = (N : ℝ) ^ 2 := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun k _ ↦ dsmGramDiag_le_sq hρ hρR hN hN3 k
    · calc
        (N : ℝ) ^ 2 = dsmGramDiag ρ R N ⟨0, hN.pos⟩ := (dsmGramDiag_zero hN.pos ρ R).symm
        _ ≤ Finset.univ.sup' ne_univ (dsmGramDiag ρ R N) :=
          Finset.le_sup' _ (Finset.mem_univ _)
  have hinf :
      Finset.univ.inf' ne_univ (dsmGramDiag ρ R N) =
        (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2 := by
    refine le_antisymm ?_ ?_
    · calc
        Finset.univ.inf' ne_univ (dsmGramDiag ρ R N)
            ≤ dsmGramDiag ρ R N ⟨1, by omega⟩ := Finset.inf'_le _ (Finset.mem_univ _)
        _ = (N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2 := by simp [dsmGramDiag_def]
    · exact Finset.le_inf' _ _ fun k _ ↦ min_le_dsmGramDiag hρ hρR hN hN3 k
  rw [l2CondNumber_eq_sqrt_sup_div_inf hN.pos _ (dsmGramDiag ρ R N)
    (dsmGramDiag_pos hρ hR hN.pos) (dsmGramMatrix_eq_diagonal ρ R hN), hsup, hinf]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hκ_pos : 0 < ρ / R := div_pos hρ hR
  have hden_pos : 0 < 1 + (ρ / R) ^ (N - 2) := by positivity
  have hratio :
      (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2) =
        (2 / (1 + (ρ / R) ^ (N - 2))) ^ 2 := by
    field_simp [hN_pos.ne', hden_pos.ne']
    ring
  rw [hratio, Real.sqrt_sq (by positivity)]

/-- Eigenvalue-ratio identity `(4.16)` for `G = dsmCollocMatrix ρ R N N`. -/
theorem l2CondNumber_dsmCollocMatrix_eq_sqrt_eigenvalues_ratio {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    l2CondNumber (dsmCollocMatrix ρ R N N) =
      Real.sqrt
        ((isHermitian_dsmGramMatrix ρ R hN).eigenvalues₀ ⟨0, by simpa using hN.pos⟩ /
          (isHermitian_dsmGramMatrix ρ R hN).eigenvalues₀
            ⟨N - 1, by simpa using Nat.sub_lt hN.pos one_pos⟩) := by
  rw [l2CondNumber_dsmCollocMatrix hρ hρR hN hN3,
    eigenvalues₀_dsmGramMatrix_zero hρ hρR hN hN3,
    eigenvalues₀_dsmGramMatrix_last hρ hρR hN hN3]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hκ_pos : 0 < ρ / R := div_pos hρ (hρ.trans hρR)
  have hden_pos : 0 < 1 + (ρ / R) ^ (N - 2) := by positivity
  have hratio :
      (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 / 4 * (1 + (ρ / R) ^ (N - 2)) ^ 2) =
        (2 / (1 + (ρ / R) ^ (N - 2))) ^ 2 := by
    field_simp [hN_pos.ne', hden_pos.ne']
    ring
  rw [hratio, Real.sqrt_sq (by positivity)]

/-- For `0 < ρ < R` and odd `N ≥ 3`, `1 < cond_2(G)`. -/
theorem one_lt_l2CondNumber_dsmCollocMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    1 < l2CondNumber (dsmCollocMatrix ρ R N N) := by
  rw [l2CondNumber_dsmCollocMatrix hρ hρR hN hN3]
  have hR : 0 < R := hρ.trans hρR
  have hκ0 : 0 < ρ / R := div_pos hρ hR
  have hκ1 : ρ / R < 1 := (div_lt_one hR).mpr hρR
  have hpow_lt : (ρ / R) ^ (N - 2) < 1 := pow_lt_one₀ hκ0.le hκ1 (by omega)
  have hden_pos : 0 < 1 + (ρ / R) ^ (N - 2) := by positivity
  rw [one_lt_div hden_pos]
  linarith

/-- **Theorem 1.2 (`\label{thm:condition-number}`, uniform upper bound)**: For `0 < ρ < R` and
odd `N ≥ 3`, `cond_2(G) < 2`. -/
theorem l2CondNumber_dsmCollocMatrix_lt_two {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    l2CondNumber (dsmCollocMatrix ρ R N N) < 2 := by
  rw [l2CondNumber_dsmCollocMatrix hρ hρR hN hN3]
  have hR : 0 < R := hρ.trans hρR
  have hκ0 : 0 < ρ / R := div_pos hρ hR
  have hpow_pos : 0 < (ρ / R) ^ (N - 2) := pow_pos hκ0 _
  have hden_pos : 0 < 1 + (ρ / R) ^ (N - 2) := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- **Theorem 1.2 (`\label{thm:condition-number}`, asymptotic limit)**: As `N = 2K + 3 → ∞`,
`cond_2(G) → 2`. -/
theorem tendsto_l2CondNumber_dsmCollocMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    Tendsto (fun K : ℕ ↦ l2CondNumber (dsmCollocMatrix ρ R (2 * K + 3) (2 * K + 3)))
      atTop (𝓝 2) := by
  have hR : 0 < R := hρ.trans hρR
  have hκ0 : 0 ≤ ρ / R := (div_pos hρ hR).le
  have hκ1 : ρ / R < 1 := (div_lt_one hR).mpr hρR
  have hpow : Tendsto (fun K : ℕ ↦ (ρ / R) ^ (2 * K + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).comp
      (Filter.tendsto_atTop_mono (fun K : ℕ ↦ show K ≤ 2 * K + 1 by omega) tendsto_id)
  have hden : Tendsto (fun K : ℕ ↦ 1 + (ρ / R) ^ (2 * K + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hpow
  have hlim : Tendsto (fun K : ℕ ↦ 2 / (1 + (ρ / R) ^ (2 * K + 1))) atTop (𝓝 2) := by
    convert tendsto_const_nhds.div hden one_ne_zero using 2
    ring
  refine hlim.congr fun K ↦ ?_
  have hodd : Odd (2 * K + 3) := ⟨K + 1, by omega⟩
  rw [l2CondNumber_dsmCollocMatrix hρ hρR hodd (by omega)]
  have hexp : 2 * K + 3 - 2 = 2 * K + 1 := by omega
  rw [hexp]

/-- **Theorem 1.2 (`\label{thm:condition-number}`, `O(1)` bound)**: `cond_2(G) = O(1)` along
odd `N = 2K + 3 → ∞`. -/
theorem isBigO_l2CondNumber_dsmCollocMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    Asymptotics.IsBigO atTop
      (fun K : ℕ ↦ l2CondNumber (dsmCollocMatrix ρ R (2 * K + 3) (2 * K + 3)))
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun K ↦ ?_)
  have hodd : Odd (2 * K + 3) := ⟨K + 1, by omega⟩
  have h1 := one_lt_l2CondNumber_dsmCollocMatrix hρ hρR hodd (by omega)
  have h2 := l2CondNumber_dsmCollocMatrix_lt_two hρ hρR hodd (by omega)
  rw [Real.norm_of_nonneg (by linarith), norm_one, mul_one]
  exact h2.le

end ConditionNumber

end Papers.arxiv_2408_00212
