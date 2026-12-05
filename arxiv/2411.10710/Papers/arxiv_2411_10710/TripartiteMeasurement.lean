module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar,
   "Local Operations in Multiparty Quantum Systems", arXiv:2411.10710 (v1),
   https://arxiv.org/abs/2411.10710v1.
   Original paper copyright (c) 2024 Mithilesh Kumar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2411_10710.MultipartiteTensor
public import Papers.arxiv_2411_10710.SchmidtAndDensity
public import Papers.arxiv_2411_10710.TripartiteSchmidt

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Local Measurement Simulation in Arbitrary Tripartite Quantum Systems

This module formalizes the matricization partial-transpose identity, normalization factor formulas,
and the matrix simulation condition for Bob's local measurement operators $\{M_j\}$ to be simulated
by Alice's local measurement operators $\{L_j\}$ on an arbitrary tripartite pure state
(`main.tex`, `arXiv:2411.10710v1`).

## Main declarations

- `Papers.arxiv_2411_10710.partialSwapAB`,
  `Papers.arxiv_2411_10710.partialSwapABInv`: partial-transpose index swap $T_{AB}$ between
  bipartition matricizations $A \in M_{r_A \times r_B r_C}(\mathbb{C})$ and
  $B \in M_{r_B \times r_A r_C}(\mathbb{C})$.
- `Papers.arxiv_2411_10710.leftMeasNormSq`,
  `Papers.arxiv_2411_10710.midMeasNormSq`: normalization denominator formulas
  $f^{-2} = \sum_{d,\ell} \alpha_\ell^2 |L_{d\ell}|^2$ and
  $h^{-2} = \sum_{k,m} \beta_m^2 |M_{km}|^2$.
- `Papers.arxiv_2411_10710.tripartite_matrix_simulation_iff`: necessary and sufficient matrix
  characterization of $(f \cdot (L \otimes I_{BC}))\psi = (h \cdot (I_A \otimes M \otimes I_C))\psi$
  for arbitrary scalars $f, h$.
- `Papers.arxiv_2411_10710.tripartite_measurement_simulation`: under the normalization conditions
  $f^2 \sum_{d,\ell} \alpha_\ell^2 |L_{d\ell}|^2 = 1$ and
  $h^2 \sum_{k,m} \beta_m^2 |M_{km}|^2 = 1$ (with positive $\alpha_\ell$), the matrix equation
  $f L = h (M A^{T_{AB}})^{T_{AB}} A^\dagger D_A^{-1}$ automatically implies row-space
  compatibility and yields $(f \cdot (L \otimes I_{BC}))\psi =
  (h \cdot (I_A \otimes M \otimes I_C))\psi$.
- `Papers.arxiv_2411_10710.tripartite_complete_measurement_simulation`: family-level simulation
  for complete measurements `IsCompleteMeasurement M` and `IsCompleteMeasurement L`.
- `Papers.arxiv_2411_10710.exists_tripartite_measurement_simulation_witness`: explicit $3$-qubit
  non-vacuity witness with distinct positive eigenvalues $\alpha_0 \ne \alpha_1$, distinct
  nontrivial complete measurements $M \ne L$, and distinct normalization factors $f \ne h$.

## Source correspondence

- `main.tex` (`arXiv:2411.10710v1`, lines 259–330):
  Theorem 4 (`tripartite_measurement_simulation`, `tripartite_complete_measurement_simulation`,
  `tripartite_matrix_simulation_iff`, and normalization factor identities `leftMeasNormSq`,
  `midMeasNormSq`; note the minor index/superscript typos $a_{p\ell n}$ for $a_{pkn}$ at line 293
  and $|L_{d\ell}^2|^2$ for $|L^j_{d\ell}|^2$ at line 324).

## Formalization Notes

- None (when $D_A$ is nonsingular and $f, h$ satisfy Theorem 4's normalization conditions, the
  row-space projection identity $(M_j A^{T_{AB}})^{T_{AB}} A^\dagger D_A^{-1} A =
  (M_j A^{T_{AB}})^{T_{AB}}$ holds automatically by Frobenius norm Pythagoras).
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct ComplexOrder Matrix

section TripartitePartialSwap

/-- Partial index swap $T_{AB}$ mapping a matricization
`A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ` of a tripartite tensor to
`Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ` by exchanging the indices of subsystems $A$ and $B$. -/
@[expose] def partialSwapAB {r_A r_B r_C : ℕ}
    (A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ) :
    Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ :=
  Matrix.of fun m p ↦ A p.1 (m, p.2)

/-- Definitional characterization of `partialSwapAB`. -/
lemma partialSwapAB_def {r_A r_B r_C : ℕ}
    (A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ) :
    partialSwapAB A = Matrix.of fun m p ↦ A p.1 (m, p.2) := rfl

/-- Entrywise evaluation of `partialSwapAB`. -/
@[simp, grind =]
lemma partialSwapAB_apply {r_A r_B r_C : ℕ}
    (A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ) (m : Fin r_B) (l : Fin r_A) (n : Fin r_C) :
    partialSwapAB A m (l, n) = A l (m, n) := rfl

/-- Inverse partial index swap mapping `Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ` back to
`Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ` by exchanging the indices of subsystems $B$ and $A$. -/
@[expose] def partialSwapABInv {r_A r_B r_C : ℕ}
    (B : Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ) :
    Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ :=
  Matrix.of fun l p ↦ B p.1 (l, p.2)

/-- Definitional characterization of `partialSwapABInv`. -/
lemma partialSwapABInv_def {r_A r_B r_C : ℕ}
    (B : Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ) :
    partialSwapABInv B = Matrix.of fun l p ↦ B p.1 (l, p.2) := rfl

/-- Entrywise evaluation of `partialSwapABInv`. -/
@[simp, grind =]
lemma partialSwapABInv_apply {r_A r_B r_C : ℕ}
    (B : Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ) (l : Fin r_A) (m : Fin r_B) (n : Fin r_C) :
    partialSwapABInv B l (m, n) = B m (l, n) := rfl

/-- `partialSwapABInv` is the left inverse of `partialSwapAB`. -/
@[simp]
lemma partialSwapABInv_partialSwapAB {r_A r_B r_C : ℕ}
    (A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ) :
    partialSwapABInv (partialSwapAB A) = A := by
  ext l p
  rfl

/-- `partialSwapAB` is the left inverse of `partialSwapABInv`. -/
@[simp]
lemma partialSwapAB_partialSwapABInv {r_A r_B r_C : ℕ}
    (B : Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ) :
    partialSwapAB (partialSwapABInv B) = B := by
  ext m p
  rfl

/-- Normalization squared-denominator formula
$f^{-2} = \sum_{d,\ell} \alpha_\ell^2 |L_{d\ell}|^2$ for Alice's local operator matrix `L`. -/
@[expose] noncomputable def leftMeasNormSq {r_A : ℕ}
    (alpha : Fin r_A → ℝ) (L : Matrix (Fin r_A) (Fin r_A) ℂ) : ℝ :=
  ∑ d : Fin r_A, ∑ l : Fin r_A, alpha l ^ 2 * ‖L d l‖ ^ 2

/-- Definitional characterization of `leftMeasNormSq`. -/
lemma leftMeasNormSq_def {r_A : ℕ}
    (alpha : Fin r_A → ℝ) (L : Matrix (Fin r_A) (Fin r_A) ℂ) :
    leftMeasNormSq alpha L = ∑ d : Fin r_A, ∑ l : Fin r_A, alpha l ^ 2 * ‖L d l‖ ^ 2 := rfl

/-- Normalization squared-denominator formula
$h^{-2} = \sum_{k,m} \beta_m^2 |M_{km}|^2$ for Bob's local operator matrix `M`. -/
@[expose] noncomputable def midMeasNormSq {r_B : ℕ}
    (beta : Fin r_B → ℝ) (M : Matrix (Fin r_B) (Fin r_B) ℂ) : ℝ :=
  ∑ k : Fin r_B, ∑ m : Fin r_B, beta m ^ 2 * ‖M k m‖ ^ 2

/-- Definitional characterization of `midMeasNormSq`. -/
lemma midMeasNormSq_def {r_B : ℕ}
    (beta : Fin r_B → ℝ) (M : Matrix (Fin r_B) (Fin r_B) ℂ) :
    midMeasNormSq beta M = ∑ k : Fin r_B, ∑ m : Fin r_B, beta m ^ 2 * ‖M k m‖ ^ 2 := rfl

end TripartitePartialSwap

section TripartiteMeasurementSimulation

private lemma matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] (X : Matrix m n ℂ) (h : Matrix.trace (X * Xᴴ) = 0) :
    X = 0 := by
  have hsum_re : ∑ i : m, ∑ j : n, ‖X i j‖ ^ 2 = 0 := by
    have htr : Matrix.trace (X * Xᴴ) =
        ∑ i : m, ∑ j : n, ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hre := congrArg Complex.re (htr.symm.trans h)
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  ext i j
  have hi : ∑ j' : n, ‖X i j'‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp hsum_re i (Finset.mem_univ i)
  have hij : ‖X i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)

private lemma trace_partialSwapABInv_mul_conjTranspose {r_A r_B r_C : ℕ}
    (X : Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ) :
    Matrix.trace (partialSwapABInv X * (partialSwapABInv X)ᴴ) =
      Matrix.trace (X * Xᴴ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    partialSwapABInv_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma trace_mul_conjTranspose_eq_leftMeasNormSq {r_A r_B r_C : ℕ}
    {alpha : Fin r_A → ℝ} (A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ)
    (hAA : A * Aᴴ = Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ))
    (L : Matrix (Fin r_A) (Fin r_A) ℂ) :
    (leftMeasNormSq alpha L : ℂ) = Matrix.trace ((L * A) * (L * A)ᴴ) := by
  have hmul : (L * A) * (L * A)ᴴ = L * (Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)) * Lᴴ := by
    calc
      (L * A) * (L * A)ᴴ = L * (A * Aᴴ) * Lᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = L * (Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)) * Lᴴ := by rw [hAA]
  rw [hmul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, leftMeasNormSq_def, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hdiag :
      (∑ j : Fin r_A, L d j * (Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)) j l) =
        L d l * (alpha l ^ 2 : ℂ) := by
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  have hnorm : ((‖L d l‖ ^ 2 : ℝ) : ℂ) = L d l * starRingEnd ℂ (L d l) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [← Complex.ofReal_pow (‖L d l‖) 2, hnorm]
  ring

private lemma trace_mul_conjTranspose_eq_midMeasNormSq {r_A r_B r_C : ℕ}
    {beta : Fin r_B → ℝ} (A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ)
    (hBB : partialSwapAB A * (partialSwapAB A)ᴴ = Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ))
    (M : Matrix (Fin r_B) (Fin r_B) ℂ) :
    (midMeasNormSq beta M : ℂ) =
      Matrix.trace ((M * partialSwapAB A) * (M * partialSwapAB A)ᴴ) := by
  have hmul :
      (M * partialSwapAB A) * (M * partialSwapAB A)ᴴ =
        M * (Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ)) * Mᴴ := by
    calc
      (M * partialSwapAB A) * (M * partialSwapAB A)ᴴ =
          M * (partialSwapAB A * (partialSwapAB A)ᴴ) * Mᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = M * (Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ)) * Mᴴ := by rw [hBB]
  rw [hmul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, midMeasNormSq_def, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hdiag :
      (∑ j : Fin r_B, M k j * (Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ)) j m) =
        M k m * (beta m ^ 2 : ℂ) := by
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  have hnorm : ((‖M k m‖ ^ 2 : ℝ) : ℂ) = M k m * starRingEnd ℂ (M k m) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [← Complex.ofReal_pow (‖M k m‖) 2, hnorm]
  ring

private lemma rowSpace_proj_of_norm_eq {r_A r_B r_C : ℕ}
    {alpha : Fin r_A → ℝ} (halpha : ∀ l, 0 < alpha l)
    {beta : Fin r_B → ℝ}
    (A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ)
    (hAA : A * Aᴴ = Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ))
    (hBB : partialSwapAB A * (partialSwapAB A)ᴴ = Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ))
    (L_mat : Matrix (Fin r_A) (Fin r_A) ℂ)
    (M_mat : Matrix (Fin r_B) (Fin r_B) ℂ)
    (f h : ℝ)
    (hf : f ^ 2 * leftMeasNormSq alpha L_mat = 1)
    (hh : h ^ 2 * midMeasNormSq beta M_mat = 1)
    (hsim : (f : ℂ) • L_mat =
      (h : ℂ) •
        (partialSwapABInv (M_mat * partialSwapAB A) * Aᴴ *
          Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹))) :
    let D_A_inv : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
    let R : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := partialSwapABInv (M_mat * partialSwapAB A)
    ((h : ℂ) • R) * (Aᴴ * D_A_inv * A) = (h : ℂ) • R := by
  classical
  dsimp only
  set D_A : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)
  set D_A_inv : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
  set R : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := partialSwapABInv (M_mat * partialSwapAB A)
  set P : Matrix (Fin r_B × Fin r_C) (Fin r_B × Fin r_C) ℂ := Aᴴ * D_A_inv * A
  have hDA_inv : D_A_inv * D_A = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (alpha i ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (halpha i) 2).ne'
      simp [inv_mul_cancel₀ hne]
    · simp [hij]
  have hD_inv_H : D_A_invᴴ = D_A_inv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D_A_inv, RCLike.star_def, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    · simp [D_A_inv, hij, Ne.symm hij]
  have hP_H : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_inv_H,
      Matrix.mul_assoc]
  have hP_idem : P * P = P := by
    calc
      P * P = Aᴴ * (D_A_inv * (A * Aᴴ)) * D_A_inv * A := by
        simp only [P, Matrix.mul_assoc]
      _ = Aᴴ * (D_A_inv * D_A) * D_A_inv * A := by rw [hAA]
      _ = P := by rw [hDA_inv, Matrix.mul_one]
  set Q : Matrix (Fin r_B × Fin r_C) (Fin r_B × Fin r_C) ℂ := 1 - P
  have hQ_H : Qᴴ = Q := by simp [Q, hP_H]
  have hQ_idem : Q * Q = Q := by
    calc
      Q * Q = (1 - P) * 1 - (1 - P) * P := Matrix.mul_sub (1 - P) 1 P
      _ = (1 - P) - (P - P * P) := by rw [Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
      _ = Q := by rw [hP_idem, sub_self, sub_zero]
  let Y : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := (h : ℂ) • R
  have hYP : Y * P = (f : ℂ) • (L_mat * A) := by
    calc
      Y * P = ((h : ℂ) • (R * Aᴴ * D_A_inv)) * A := by
        simp only [Y, P, Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((f : ℂ) • L_mat) * A := by rw [← hsim]
      _ = (f : ℂ) • (L_mat * A) := by simp only [Matrix.smul_mul]
  have htr_Y : Matrix.trace (Y * Yᴴ) = 1 := by
    have h1 : Matrix.trace (Y * Yᴴ) =
        (h ^ 2 : ℂ) * Matrix.trace (R * Rᴴ) := by
      simp only [Y, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, sq, smul_eq_mul]
    rw [h1, show R = partialSwapABInv (M_mat * partialSwapAB A) from rfl,
      trace_partialSwapABInv_mul_conjTranspose,
      ← trace_mul_conjTranspose_eq_midMeasNormSq A hBB M_mat]
    exact_mod_cast hh
  have htr_YP : Matrix.trace ((Y * P) * (Y * P)ᴴ) = 1 := by
    rw [hYP]
    have h1 : Matrix.trace (((f : ℂ) • (L_mat * A)) * ((f : ℂ) • (L_mat * A))ᴴ) =
        (f ^ 2 : ℂ) * Matrix.trace ((L_mat * A) * (L_mat * A)ᴴ) := by
      simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, sq, smul_eq_mul]
    rw [h1, ← trace_mul_conjTranspose_eq_leftMeasNormSq A hAA L_mat]
    exact_mod_cast hf
  have hpyth : Y * Yᴴ = (Y * P) * (Y * P)ᴴ + (Y * Q) * (Y * Q)ᴴ := by
    have hPP : (Y * P) * (Y * P)ᴴ = Y * P * Yᴴ := by
      simp only [Matrix.conjTranspose_mul, hP_H]
      calc
        Y * P * (P * Yᴴ) = Y * (P * P) * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = Y * P * Yᴴ := by rw [hP_idem]
    have hQQ : (Y * Q) * (Y * Q)ᴴ = Y * Q * Yᴴ := by
      simp only [Matrix.conjTranspose_mul, hQ_H]
      calc
        Y * Q * (Q * Yᴴ) = Y * (Q * Q) * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = Y * Q * Yᴴ := by rw [hQ_idem]
    rw [hPP, hQQ]
    have hPQ_sum : P + Q = 1 := by simp [Q]
    calc
      Y * Yᴴ = Y * (P + Q) * Yᴴ := by rw [hPQ_sum, Matrix.mul_one]
      _ = Y * P * Yᴴ + Y * Q * Yᴴ := by rw [Matrix.mul_add, Matrix.add_mul]
  have htr_YQ : Matrix.trace ((Y * Q) * (Y * Q)ᴴ) = 0 := by
    have htr := congrArg Matrix.trace hpyth
    rw [Matrix.trace_add, htr_Y, htr_YP] at htr
    linear_combination -htr
  have hYQ_zero : Y * Q = 0 :=
    matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero (Y * Q) htr_YQ
  have hsub : Y - Y * P = 0 := by simpa [Q, Matrix.mul_sub, Matrix.mul_one] using hYQ_zero
  exact (sub_eq_zero.mp hsub).symm

private lemma assocB_AC_localA_action {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {r_A r_B r_C : ℕ}
    {u_A : Fin r_A → H_A} {u_B : Fin r_B → H_B} {u_C : Fin r_C → H_C}
    (a : Fin r_A → Fin r_B → Fin r_C → ℂ)
    (L : H_A →ₗ[ℂ] H_A)
    (hL_span : ∀ l : Fin r_A, L (u_A l) = ∑ d : Fin r_A, ⟪u_A d, L (u_A l)⟫_ℂ • u_A d)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hψ : ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
      a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n))) :
    let A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
    let L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪u_A d, L (u_A l)⟫_ℂ
    TensorProduct.map L (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ =
      ∑ d : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
        (L_mat * A) d (m, n) • (u_A d ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) := by
  dsimp only
  rw [hψ]
  simp only [map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
  have hterm (l : Fin r_A) :
      ∑ m : Fin r_B, ∑ n : Fin r_C,
          a l m n • (L (u_A l) ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) =
        ∑ d : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
          (⟪u_A d, L (u_A l)⟫_ℂ * a l m n) • (u_A d ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) := by
    have h1 (m : Fin r_B) (n : Fin r_C) :
        a l m n • (L (u_A l) ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) =
          ∑ d : Fin r_A, (⟪u_A d, L (u_A l)⟫_ℂ * a l m n) •
            (u_A d ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) := by
      conv_lhs => rw [hL_span l, TensorProduct.sum_tmul]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul, mul_comm,
        ← TensorProduct.smul_tmul']
    simp_rw [h1]
    calc
      ∑ m : Fin r_B, ∑ n : Fin r_C, ∑ d : Fin r_A,
          (⟪u_A d, L (u_A l)⟫_ℂ * a l m n) • (u_A d ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n))
          = ∑ m : Fin r_B, ∑ d : Fin r_A, ∑ n : Fin r_C,
              (⟪u_A d, L (u_A l)⟫_ℂ * a l m n) • (u_A d ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ d : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
            (⟪u_A d, L (u_A l)⟫_ℂ * a l m n) • (u_A d ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) :=
          Finset.sum_comm
  have hstep :
      ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
          a l m n • (L (u_A l) ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) =
        ∑ l : Fin r_A, ∑ d : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
          (⟪u_A d, L (u_A l)⟫_ℂ * a l m n) • (u_A d ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) :=
    Finset.sum_congr rfl fun l _ ↦ hterm l
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [← Finset.sum_smul, Matrix.mul_apply, Matrix.of_apply]

private lemma localB_action {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {r_A r_B r_C : ℕ}
    {u_A : Fin r_A → H_A} {u_B : Fin r_B → H_B} {u_C : Fin r_C → H_C}
    (a : Fin r_A → Fin r_B → Fin r_C → ℂ)
    (M : H_B →ₗ[ℂ] H_B)
    (hM_span : ∀ m : Fin r_B, M (u_B m) = ∑ k : Fin r_B, ⟪u_B k, M (u_B m)⟫_ℂ • u_B k)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hψ : ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
      a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n))) :
    let A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
    let M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪u_B k, M (u_B m)⟫_ℂ
    TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (TensorProduct.map M LinearMap.id) ψ =
      ∑ l : Fin r_A, ∑ k : Fin r_B, ∑ n : Fin r_C,
        partialSwapABInv (M_mat * partialSwapAB A) l (k, n) •
          (u_A l ⊗ₜ[ℂ] (u_B k ⊗ₜ[ℂ] u_C n)) := by
  dsimp only
  rw [hψ]
  simp only [map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm (m : Fin r_B) :
      ∑ n : Fin r_C, a l m n • (u_A l ⊗ₜ[ℂ] (M (u_B m) ⊗ₜ[ℂ] u_C n)) =
        ∑ k : Fin r_B, ∑ n : Fin r_C,
          (⟪u_B k, M (u_B m)⟫_ℂ * a l m n) • (u_A l ⊗ₜ[ℂ] (u_B k ⊗ₜ[ℂ] u_C n)) := by
    have h1 (n : Fin r_C) :
        a l m n • (u_A l ⊗ₜ[ℂ] (M (u_B m) ⊗ₜ[ℂ] u_C n)) =
          ∑ k : Fin r_B, (⟪u_B k, M (u_B m)⟫_ℂ * a l m n) •
            (u_A l ⊗ₜ[ℂ] (u_B k ⊗ₜ[ℂ] u_C n)) := by
      conv_lhs => rw [hM_span m, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        a l m n • (u_A l ⊗ₜ[ℂ] (⟪u_B k, M (u_B m)⟫_ℂ • u_B k ⊗ₜ[ℂ] u_C n))
            = a l m n • (u_A l ⊗ₜ[ℂ] (⟪u_B k, M (u_B m)⟫_ℂ • (u_B k ⊗ₜ[ℂ] u_C n))) := by
              rw [TensorProduct.smul_tmul']
        _ = (a l m n * ⟪u_B k, M (u_B m)⟫_ℂ) • (u_A l ⊗ₜ[ℂ] (u_B k ⊗ₜ[ℂ] u_C n)) := by
              rw [TensorProduct.tmul_smul, smul_smul]
        _ = (⟪u_B k, M (u_B m)⟫_ℂ * a l m n) • (u_A l ⊗ₜ[ℂ] (u_B k ⊗ₜ[ℂ] u_C n)) := by
              rw [mul_comm]
    simp_rw [h1]
    exact Finset.sum_comm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [← Finset.sum_smul, partialSwapABInv_apply, Matrix.mul_apply, Matrix.of_apply,
    partialSwapAB_apply]

/-- **Tripartite Matrix Simulation Equivalence**: for any tripartite state
`ψ = ∑ l, ∑ m, ∑ n, a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n))` on orthonormal families `u_A`,
`u_B`, `u_C` satisfying `A * Aᴴ = D_A = diag(alpha l ^ 2)` (`0 < alpha l`) and arbitrary scalars
`f, h : ℝ`, suppose Alice's operator `L` preserves `span(range u_A)` and Bob's operator `M`
preserves `span(range u_B)`. Then `(f • (L ⊗ I_BC)) ψ = (h • (I_A ⊗ M ⊗ I_C)) ψ` holds if and only
if `f • L_mat = h • partialSwapABInv (M_mat * partialSwapAB A) * Aᴴ * D_A⁻¹` and
`(h • partialSwapABInv (M_mat * partialSwapAB A)) * (Aᴴ * D_A⁻¹ * A) =
h • partialSwapABInv (M_mat * partialSwapAB A)`. -/
theorem tripartite_matrix_simulation_iff {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {r_A r_B r_C : ℕ}
    {alpha : Fin r_A → ℝ} (halpha : ∀ l, 0 < alpha l)
    {u_A : Fin r_A → H_A} {u_B : Fin r_B → H_B} {u_C : Fin r_C → H_C}
    (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B) (huC : Orthonormal ℂ u_C)
    (a : Fin r_A → Fin r_B → Fin r_C → ℂ)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hψ : ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
      a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)))
    (hAA : (Matrix.of fun l (p : Fin r_B × Fin r_C) ↦ a l p.1 p.2) *
        (Matrix.of fun l (p : Fin r_B × Fin r_C) ↦ a l p.1 p.2)ᴴ =
      Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ))
    (L : H_A →ₗ[ℂ] H_A) (M : H_B →ₗ[ℂ] H_B)
    (hL_span : ∀ l : Fin r_A, L (u_A l) = ∑ d : Fin r_A, ⟪u_A d, L (u_A l)⟫_ℂ • u_A d)
    (hM_span : ∀ m : Fin r_B, M (u_B m) = ∑ k : Fin r_B, ⟪u_B k, M (u_B m)⟫_ℂ • u_B k)
    (f h : ℝ) :
    let A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
    let L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪u_A d, L (u_A l)⟫_ℂ
    let M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪u_B k, M (u_B m)⟫_ℂ
    let D_A_inv : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
    let R : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := partialSwapABInv (M_mat * partialSwapAB A)
    ((f : ℂ) • TensorProduct.map L (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ =
      (h : ℂ) •
        TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (TensorProduct.map M LinearMap.id) ψ) ↔
      ((f : ℂ) • L_mat = (h : ℂ) • (R * Aᴴ * D_A_inv) ∧
        ((h : ℂ) • R) * (Aᴴ * D_A_inv * A) = (h : ℂ) • R) := by
  classical
  dsimp only
  set A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
  set L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪u_A d, L (u_A l)⟫_ℂ
  set M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪u_B k, M (u_B m)⟫_ℂ
  set D_A : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)
  set D_A_inv : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
  set R : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := partialSwapABInv (M_mat * partialSwapAB A)
  have hDA_inv : D_A * D_A_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (alpha i ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (halpha i) 2).ne'
      simp [mul_inv_cancel₀ hne]
    · simp [hij]
  have hL_act := assocB_AC_localA_action a L hL_span ψ hψ
  have hM_act := localB_action a M hM_span ψ hψ
  have hvec_iff :
      ((f : ℂ) • TensorProduct.map L (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ =
        (h : ℂ) •
          TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (TensorProduct.map M LinearMap.id) ψ) ↔
        (f : ℂ) • (L_mat * A) = (h : ℂ) • R := by
    rw [hL_act, hM_act]
    simp only [Finset.smul_sum, smul_smul]
    constructor
    · intro hEq
      ext l p
      rcases p with ⟨m, n⟩
      have hinner := congrArg (fun z ↦ ⟪u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n), z⟫_ℂ) hEq
      simp only [inner_sum, inner_smul_right, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp huA, orthonormal_iff_ite.mp huB, orthonormal_iff_ite.mp huC,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hinner
      exact hinner
    · intro hEq
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun n _ ↦ ?_
      have hlm := congr_fun₂ hEq l (m, n)
      exact congrArg (· • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n))) hlm
  rw [hvec_iff]
  constructor
  · intro hEq
    have h1 := congrArg (· * (Aᴴ * D_A_inv)) hEq
    have hsim : (f : ℂ) • L_mat = (h : ℂ) • (R * Aᴴ * D_A_inv) := by
      calc
        (f : ℂ) • L_mat = (f : ℂ) • (L_mat * 1) := by rw [Matrix.mul_one]
        _ = (f : ℂ) • (L_mat * (D_A * D_A_inv)) := by rw [hDA_inv]
        _ = (f : ℂ) • (L_mat * ((A * Aᴴ) * D_A_inv)) := by rw [hAA]
        _ = ((f : ℂ) • (L_mat * A)) * (Aᴴ * D_A_inv) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((h : ℂ) • R) * (Aᴴ * D_A_inv) := h1
        _ = (h : ℂ) • (R * Aᴴ * D_A_inv) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
    refine ⟨hsim, ?_⟩
    calc
      ((h : ℂ) • R) * (Aᴴ * D_A_inv * A)
          = ((h : ℂ) • (R * Aᴴ * D_A_inv)) * A := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((f : ℂ) • L_mat) * A := by rw [← hsim]
      _ = (f : ℂ) • (L_mat * A) := by simp only [Matrix.smul_mul]
      _ = (h : ℂ) • R := hEq
  · rintro ⟨hEq, hproj⟩
    calc
      (f : ℂ) • (L_mat * A) = ((f : ℂ) • L_mat) * A := by simp only [Matrix.smul_mul]
      _ = ((h : ℂ) • (R * Aᴴ * D_A_inv)) * A := by rw [hEq]
      _ = ((h : ℂ) • R) * (Aᴴ * D_A_inv * A) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (h : ℂ) • R := hproj

private lemma inner_reducedDensityLeft_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (ϕ : E ⊗[ℂ] F) (x y : E) :
    ⟪x, reducedDensityLeft ϕ y⟫_ℂ = ⟪sliceLeft y ϕ, sliceLeft x ϕ⟫_ℂ := by
  obtain ⟨r, mu, v_E, v_F, _, _, hvF, hϕ⟩ := exists_bipartite_schmidt_decomposition ϕ
  rw [reducedDensityLeft_eq_sum_rankOne hvF ϕ hϕ]
  have hsl (z : E) :
      sliceLeft z ϕ = ∑ i : Fin r, ((mu i : ℂ) * ⟪z, v_E i⟫_ℂ) • v_F i := by
    rw [hϕ]
    simp only [map_sum, map_smul, sliceLeft_tmul, smul_smul]
  rw [hsl y, hsl x]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp hvF, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul, Complex.conj_ofReal,
    inner_conj_symm]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma tripartite_matricization_diag_of_reduced {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {r_A r_B r_C : ℕ}
    (e_A : OrthonormalBasis (Fin r_A) ℂ H_A)
    (e_B : OrthonormalBasis (Fin r_B) ℂ H_B)
    (e_C : OrthonormalBasis (Fin r_C) ℂ H_C)
    {alpha : Fin r_A → ℝ} {beta : Fin r_B → ℝ}
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hρA : tripartiteReducedA ψ =
      ∑ l : Fin r_A, (alpha l ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e_A l) (e_A l)).toLinearMap)
    (hρB : tripartiteReducedB ψ =
      ∑ m : Fin r_B, (beta m ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e_B m) (e_B m)).toLinearMap) :
    let a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
      fun l m n ↦ ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ
    let A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
    (A * Aᴴ = Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)) ∧
    (partialSwapAB A * (partialSwapAB A)ᴴ = Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ)) := by
  classical
  dsimp only
  set a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
    fun l m n ↦ ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ
  set A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
  have htri := tripartite_basis_repr_eq e_A e_B e_C ψ
  refine ⟨?_, ?_⟩
  · ext l₁ l₂
    have hslA (l : Fin r_A) :
        sliceLeft (e_A l) ψ = ∑ m : Fin r_B, ∑ n : Fin r_C, a l m n • (e_B m ⊗ₜ[ℂ] e_C n) := by
      conv_lhs => rw [htri]
      simp only [map_sum, map_smul, sliceLeft_tmul, orthonormal_iff_ite.mp e_A.orthonormal,
        ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
      refine Eq.trans (Finset.sum_eq_single l (fun x _ hxl ↦ by simp [hxl.symm])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)) ?_
      simp [a]
    have hLHS : ⟪e_A l₁, tripartiteReducedA ψ (e_A l₂)⟫_ℂ =
        (Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)) l₁ l₂ := by
      rw [hρA]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
        orthonormal_iff_ite.mp e_A.orthonormal, Matrix.diagonal_apply]
      by_cases h : l₁ = l₂
      · subst h; simp
      · simp [h]
    have hRHS : ⟪e_A l₁, tripartiteReducedA ψ (e_A l₂)⟫_ℂ = (A * Aᴴ) l₁ l₂ := by
      rw [Matrix.mul_apply, tripartiteReducedA_def, inner_reducedDensityLeft_eq, hslA l₂, hslA l₁]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp e_B.orthonormal, orthonormal_iff_ite.mp e_C.orthonormal,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp [A]
    exact hRHS.symm.trans hLHS
  · ext m₁ m₂
    have hslB (m : Fin r_B) :
        sliceLeft (e_B m) (assocB_AC H_A H_B H_C ψ) =
          ∑ l : Fin r_A, ∑ n : Fin r_C, a l m n • (e_A l ⊗ₜ[ℂ] e_C n) := by
      conv_lhs =>
        rw [htri]
        simp only [map_sum, map_smul, assocB_AC_tmul, sliceLeft_tmul,
          orthonormal_iff_ite.mp e_B.orthonormal, ite_smul, one_smul, zero_smul,
          smul_ite, smul_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Finset.sum_ite_eq, a]
    have hLHS : ⟪e_B m₁, tripartiteReducedB ψ (e_B m₂)⟫_ℂ =
        (Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ)) m₁ m₂ := by
      rw [hρB]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
        orthonormal_iff_ite.mp e_B.orthonormal, Matrix.diagonal_apply]
      by_cases h : m₁ = m₂
      · subst h; simp
      · simp [h]
    have hRHS : ⟪e_B m₁, tripartiteReducedB ψ (e_B m₂)⟫_ℂ =
        (partialSwapAB A * (partialSwapAB A)ᴴ) m₁ m₂ := by
      rw [Matrix.mul_apply, tripartiteReducedB_def, inner_reducedDensityLeft_eq, hslB m₂, hslB m₁]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp e_A.orthonormal, orthonormal_iff_ite.mp e_C.orthonormal,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp [A]
    exact hRHS.symm.trans hLHS

/-- **Tripartite Single-Outcome Measurement Simulation**: given orthonormal eigenbases `e_A`,
`e_B`, `e_C` of `H_A`, `H_B`, `H_C` in which
$\rho_A = \sum_\ell \alpha_\ell^2 |e_{A,\ell}\rangle\langle e_{A,\ell}|$ (`0 < alpha l`) and
$\rho_B = \sum_m \beta_m^2 |e_{B,m}\rangle\langle e_{B,m}|$, suppose Alice's and Bob's local
operators `L` and `M` and normalization constants `f, h : ℝ` satisfy
`f ^ 2 * leftMeasNormSq alpha L_mat = 1`, `h ^ 2 * midMeasNormSq beta M_mat = 1`, and
`f • L_mat = h • (partialSwapABInv (M_mat * partialSwapAB A) * Aᴴ * D_A⁻¹)`. Then
`(f • (L ⊗ I_BC)) ψ = (h • (I_A ⊗ M ⊗ I_C)) ψ`, and the squared-norm formulas
`‖(L ⊗ I_BC) ψ‖ ^ 2 = leftMeasNormSq alpha L_mat` and
`‖(I_A ⊗ M ⊗ I_C) ψ‖ ^ 2 = midMeasNormSq beta M_mat` hold. -/
theorem tripartite_measurement_simulation {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {r_A r_B r_C : ℕ}
    (e_A : OrthonormalBasis (Fin r_A) ℂ H_A)
    (e_B : OrthonormalBasis (Fin r_B) ℂ H_B)
    (e_C : OrthonormalBasis (Fin r_C) ℂ H_C)
    {alpha : Fin r_A → ℝ} (halpha : ∀ l, 0 < alpha l)
    {beta : Fin r_B → ℝ}
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hρA : tripartiteReducedA ψ =
      ∑ l : Fin r_A, (alpha l ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e_A l) (e_A l)).toLinearMap)
    (hρB : tripartiteReducedB ψ =
      ∑ m : Fin r_B, (beta m ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e_B m) (e_B m)).toLinearMap)
    (L : H_A →ₗ[ℂ] H_A) (M : H_B →ₗ[ℂ] H_B) (f h : ℝ)
    (hf : f ^ 2 * leftMeasNormSq alpha (Matrix.of fun d l ↦ ⟪e_A d, L (e_A l)⟫_ℂ) = 1)
    (hh : h ^ 2 * midMeasNormSq beta (Matrix.of fun k m ↦ ⟪e_B k, M (e_B m)⟫_ℂ) = 1)
    (hsim :
      let a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
        fun l m n ↦ ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ
      let A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
      let L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪e_A d, L (e_A l)⟫_ℂ
      let M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪e_B k, M (e_B m)⟫_ℂ
      let D_A_inv : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
      (f : ℂ) • L_mat =
        (h : ℂ) • (partialSwapABInv (M_mat * partialSwapAB A) * Aᴴ * D_A_inv)) :
    let L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪e_A d, L (e_A l)⟫_ℂ
    let M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪e_B k, M (e_B m)⟫_ℂ
    ((f : ℂ) • TensorProduct.map L (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ =
      (h : ℂ) •
        TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (TensorProduct.map M LinearMap.id) ψ) ∧
    (‖TensorProduct.map L (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ‖ ^ 2 =
      leftMeasNormSq alpha L_mat) ∧
    (‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
        (TensorProduct.map M LinearMap.id) ψ‖ ^ 2 =
      midMeasNormSq beta M_mat) := by
  classical
  dsimp only at hsim ⊢
  set a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
    fun l m n ↦ ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ
  set A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
  set L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪e_A d, L (e_A l)⟫_ℂ
  set M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪e_B k, M (e_B m)⟫_ℂ
  have htri := tripartite_basis_repr_eq e_A e_B e_C ψ
  obtain ⟨hAA, hBB⟩ :=
    tripartite_matricization_diag_of_reduced e_A e_B e_C ψ hρA hρB
  have hproj := rowSpace_proj_of_norm_eq halpha A hAA hBB L_mat M_mat f h hf hh hsim
  have hL_span : ∀ l : Fin r_A, L (e_A l) = ∑ d : Fin r_A, ⟪e_A d, L (e_A l)⟫_ℂ • e_A d :=
    fun l ↦ (e_A.sum_repr' (L (e_A l))).symm
  have hM_span : ∀ m : Fin r_B, M (e_B m) = ∑ k : Fin r_B, ⟪e_B k, M (e_B m)⟫_ℂ • e_B k :=
    fun m ↦ (e_B.sum_repr' (M (e_B m))).symm
  refine ⟨?_, ?_, ?_⟩
  · exact (tripartite_matrix_simulation_iff halpha e_A.orthonormal e_B.orthonormal
      e_C.orthonormal a ψ htri hAA L M hL_span hM_span f h).mpr ⟨hsim, hproj⟩
  · have hnormC :
        (‖TensorProduct.map L (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ‖ ^ 2 : ℂ) =
          (leftMeasNormSq alpha L_mat : ℂ) := by
      let ϕL := TensorProduct.map L (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ
      have hϕL : ϕL = ∑ d : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
          (L_mat * A) d (m, n) • (e_A d ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n)) :=
        assocB_AC_localA_action a L hL_span ψ htri
      have hinn : ⟪ϕL, ϕL⟫_ℂ = (leftMeasNormSq alpha L_mat : ℂ) := by
        conv_lhs => rw [hϕL]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          TensorProduct.inner_tmul, orthonormal_iff_ite.mp e_A.orthonormal,
          orthonormal_iff_ite.mp e_B.orthonormal, orthonormal_iff_ite.mp e_C.orthonormal,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [trace_mul_conjTranspose_eq_leftMeasNormSq A hAA L_mat, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
          Fintype.sum_prod_type]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ϕL).symm.trans hinn
    exact_mod_cast hnormC
  · have hnormC :
        (‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
            (TensorProduct.map M LinearMap.id) ψ‖ ^ 2 : ℂ) =
          (midMeasNormSq beta M_mat : ℂ) := by
      let ϕM := TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
        (TensorProduct.map M LinearMap.id) ψ
      have hϕM : ϕM = ∑ l : Fin r_A, ∑ k : Fin r_B, ∑ n : Fin r_C,
          partialSwapABInv (M_mat * partialSwapAB A) l (k, n) •
            (e_A l ⊗ₜ[ℂ] (e_B k ⊗ₜ[ℂ] e_C n)) :=
        localB_action a M hM_span ψ htri
      have hinn : ⟪ϕM, ϕM⟫_ℂ = (midMeasNormSq beta M_mat : ℂ) := by
        conv_lhs => rw [hϕM]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          TensorProduct.inner_tmul, orthonormal_iff_ite.mp e_A.orthonormal,
          orthonormal_iff_ite.mp e_B.orthonormal, orthonormal_iff_ite.mp e_C.orthonormal,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [trace_mul_conjTranspose_eq_midMeasNormSq A hBB M_mat, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [partialSwapABInv_apply]
        have hmul :
            (∑ j : Fin r_B, M_mat k j * partialSwapAB A j (l, n)) =
              (M_mat * partialSwapAB A) k (l, n) := by
          rw [Matrix.mul_apply]
        rw [hmul, mul_comm]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ϕM).symm.trans hinn
    exact_mod_cast hnormC

private lemma sum_leftMeasNormSq_eq_sum_alpha_sq {H_A J : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A] [Fintype J]
    {r_A : ℕ} (e_A : OrthonormalBasis (Fin r_A) ℂ H_A) (alpha : Fin r_A → ℝ)
    (L : J → (H_A →ₗ[ℂ] H_A)) (hL_comp : IsCompleteMeasurement L) :
    ∑ j : J, leftMeasNormSq alpha (Matrix.of fun d l ↦ ⟪e_A d, L j (e_A l)⟫_ℂ) =
      ∑ l : Fin r_A, alpha l ^ 2 := by
  have hcol (l : Fin r_A) :
      ∑ j : J, ∑ d : Fin r_A, ‖⟪e_A d, L j (e_A l)⟫_ℂ‖ ^ 2 = 1 := by
    have hnorm_j (j : J) :
        ∑ d : Fin r_A, ‖⟪e_A d, L j (e_A l)⟫_ℂ‖ ^ 2 = ‖L j (e_A l)‖ ^ 2 :=
      e_A.sum_sq_norm_inner_right (L j (e_A l))
    simp_rw [hnorm_j]
    have h1 := DFunLike.congr_fun ((isCompleteMeasurement_iff L).mp hL_comp) (e_A l)
    have hinn : ⟪e_A l, (∑ j : J, LinearMap.adjoint (L j) ∘ₗ L j) (e_A l)⟫_ℂ = 1 := by
      rw [h1]
      change ⟪e_A l, e_A l⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp [e_A.orthonormal.1 l]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, inner_sum,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinn
    have hre := congrArg Complex.re hinn
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  simp only [leftMeasNormSq_def, Matrix.of_apply]
  calc
    ∑ j : J, ∑ d : Fin r_A, ∑ l : Fin r_A, alpha l ^ 2 * ‖⟪e_A d, L j (e_A l)⟫_ℂ‖ ^ 2
        = ∑ j : J, ∑ l : Fin r_A, ∑ d : Fin r_A, alpha l ^ 2 * ‖⟪e_A d, L j (e_A l)⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l : Fin r_A, ∑ j : J, ∑ d : Fin r_A, alpha l ^ 2 * ‖⟪e_A d, L j (e_A l)⟫_ℂ‖ ^ 2 :=
          Finset.sum_comm
    _ = ∑ l : Fin r_A, alpha l ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          rw [hcol l, mul_one]

private lemma sum_midMeasNormSq_eq_sum_beta_sq {H_B J : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B] [Fintype J]
    {r_B : ℕ} (e_B : OrthonormalBasis (Fin r_B) ℂ H_B) (beta : Fin r_B → ℝ)
    (M : J → (H_B →ₗ[ℂ] H_B)) (hM_comp : IsCompleteMeasurement M) :
    ∑ j : J, midMeasNormSq beta (Matrix.of fun k m ↦ ⟪e_B k, M j (e_B m)⟫_ℂ) =
      ∑ m : Fin r_B, beta m ^ 2 := by
  simpa [midMeasNormSq_def, leftMeasNormSq_def] using
    sum_leftMeasNormSq_eq_sum_alpha_sq e_B beta M hM_comp

/-- **Tripartite Complete-Measurement Simulation**: for complete local measurement families
`M : J → (H_B →ₗ[ℂ] H_B)` and `L : J → (H_A →ₗ[ℂ] H_A)` satisfying the normalization equations
`f j ^ 2 * leftMeasNormSq alpha L_mat = 1` and `h j ^ 2 * midMeasNormSq beta M_mat = 1` together
with the tripartite simulation matrix equation
`f j • L_mat j = h j • ((M_mat j * A^{T_{AB}})^{T_{AB}} * Aᴴ * D_A⁻¹)` for every outcome `j : J`
(with `0 < alpha l`), Alice's measurement simulates Bob's for every outcome `j : J`, and both
outcome probability sums equal `‖ψ‖ ^ 2`. -/
theorem tripartite_complete_measurement_simulation {H_A H_B H_C J : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    [Fintype J]
    {r_A r_B r_C : ℕ}
    (e_A : OrthonormalBasis (Fin r_A) ℂ H_A)
    (e_B : OrthonormalBasis (Fin r_B) ℂ H_B)
    (e_C : OrthonormalBasis (Fin r_C) ℂ H_C)
    {alpha : Fin r_A → ℝ} (halpha : ∀ l, 0 < alpha l)
    {beta : Fin r_B → ℝ}
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hρA : tripartiteReducedA ψ =
      ∑ l : Fin r_A, (alpha l ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e_A l) (e_A l)).toLinearMap)
    (hρB : tripartiteReducedB ψ =
      ∑ m : Fin r_B, (beta m ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e_B m) (e_B m)).toLinearMap)
    (M : J → (H_B →ₗ[ℂ] H_B)) (L : J → (H_A →ₗ[ℂ] H_A))
    (hM_comp : IsCompleteMeasurement M)
    (hL_comp : IsCompleteMeasurement L)
    (f h : J → ℝ)
    (hf : ∀ j : J, f j ^ 2 * leftMeasNormSq alpha (Matrix.of fun d l ↦ ⟪e_A d, L j (e_A l)⟫_ℂ) = 1)
    (hh : ∀ j : J, h j ^ 2 * midMeasNormSq beta (Matrix.of fun k m ↦ ⟪e_B k, M j (e_B m)⟫_ℂ) = 1)
    (hsim : ∀ j : J,
      let a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
        fun l m n ↦ ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ
      let A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
      let L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪e_A d, L j (e_A l)⟫_ℂ
      let M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪e_B k, M j (e_B m)⟫_ℂ
      let D_A_inv : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
      (f j : ℂ) • L_mat =
        (h j : ℂ) • (partialSwapABInv (M_mat * partialSwapAB A) * Aᴴ * D_A_inv)) :
    (∀ j : J,
      let L_mat : Matrix (Fin r_A) (Fin r_A) ℂ := Matrix.of fun d l ↦ ⟪e_A d, L j (e_A l)⟫_ℂ
      let M_mat : Matrix (Fin r_B) (Fin r_B) ℂ := Matrix.of fun k m ↦ ⟪e_B k, M j (e_B m)⟫_ℂ
      ((f j : ℂ) • TensorProduct.map (L j) (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ =
        (h j : ℂ) •
          TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
            (TensorProduct.map (M j) LinearMap.id) ψ) ∧
      (‖TensorProduct.map (L j) (LinearMap.id : H_B ⊗[ℂ] H_C →ₗ[ℂ] H_B ⊗[ℂ] H_C) ψ‖ ^ 2 =
        leftMeasNormSq alpha L_mat) ∧
      (‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
          (TensorProduct.map (M j) LinearMap.id) ψ‖ ^ 2 =
        midMeasNormSq beta M_mat)) ∧
    (∑ j : J, leftMeasNormSq alpha (Matrix.of fun d l ↦ ⟪e_A d, L j (e_A l)⟫_ℂ) = ‖ψ‖ ^ 2) ∧
    (∑ j : J, midMeasNormSq beta (Matrix.of fun k m ↦ ⟪e_B k, M j (e_B m)⟫_ℂ) = ‖ψ‖ ^ 2) := by
  obtain ⟨hAA, hBB⟩ :=
    tripartite_matricization_diag_of_reduced e_A e_B e_C ψ hρA hρB
  have htri := tripartite_basis_repr_eq e_A e_B e_C ψ
  set a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
    fun l m n ↦ ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ
  set A : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
  have hnorm_psiC : (‖ψ‖ ^ 2 : ℂ) = Matrix.trace (A * Aᴴ) := by
    have hinn : ⟪ψ, ψ⟫_ℂ = Matrix.trace (A * Aᴴ) := by
      conv_lhs => rw [htri]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        TensorProduct.inner_tmul, orthonormal_iff_ite.mp e_A.orthonormal,
        orthonormal_iff_ite.mp e_B.orthonormal, orthonormal_iff_ite.mp e_C.orthonormal,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun n _ ↦ ?_
      simp [A, a, mul_comm]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm.trans hinn
  have hnorm_alpha : ∑ l : Fin r_A, alpha l ^ 2 = ‖ψ‖ ^ 2 := by
    have hC : (∑ l : Fin r_A, (alpha l ^ 2 : ℂ)) = (‖ψ‖ ^ 2 : ℂ) := by
      rw [hnorm_psiC, hAA, Matrix.trace_diagonal]
    exact_mod_cast hC
  have hnorm_beta : ∑ m : Fin r_B, beta m ^ 2 = ‖ψ‖ ^ 2 := by
    have htrB : Matrix.trace (partialSwapAB A * (partialSwapAB A)ᴴ) = Matrix.trace (A * Aᴴ) := by
      have h := (trace_partialSwapABInv_mul_conjTranspose (partialSwapAB A)).symm
      rwa [partialSwapABInv_partialSwapAB] at h
    have hC : (∑ m : Fin r_B, (beta m ^ 2 : ℂ)) = (‖ψ‖ ^ 2 : ℂ) := by
      rw [hnorm_psiC, ← htrB, hBB, Matrix.trace_diagonal]
    exact_mod_cast hC
  refine ⟨fun j ↦ tripartite_measurement_simulation e_A e_B e_C halpha ψ hρA hρB
      (L j) (M j) (f j) (h j) (hf j) (hh j) (hsim j),
    (sum_leftMeasNormSq_eq_sum_alpha_sq e_A alpha L hL_comp).trans hnorm_alpha,
    (sum_midMeasNormSq_eq_sum_beta_sq e_B beta M hM_comp).trans hnorm_beta⟩

/-- **Non-Vacuity Witness for Tripartite Measurement Simulation**: on the $3$-qubit space
$\mathbb{C}^2 \otimes (\mathbb{C}^2 \otimes \mathbb{C}^2)$, take the genuinely tripartite-entangled
normalized state $\psi = \frac{3}{5}|010\rangle + \frac{4}{5}|101\rangle$ (with distinct positive
eigenvalues $\alpha_0^2 = 9/25 \ne 16/25 = \alpha_1^2$ of $\rho_A$ and $\beta_0^2 = 16/25$,
$\beta_1^2 = 9/25$ of $\rho_B$), Bob's complete measurement $M_0 = \mathrm{diag}(3/5, 4/5)$,
$M_1 = \mathrm{diag}(4/5, 3/5)$, and Alice's distinct complete measurement
$L_0 = \mathrm{diag}(4/5, 3/5)$, $L_1 = \mathrm{diag}(3/5, 4/5)$ ($M \ne L$). Both families satisfy
all hypotheses of `tripartite_complete_measurement_simulation` — including the normalization
equations and the matrix equation
$f_j L_j = h_j (M_j A^{T_{AB}})^{T_{AB}} A^\dagger D_A^{-1}$ — and satisfy
$(f_j \cdot (L_j \otimes I_{BC}))\psi = (h_j \cdot (I_A \otimes M_j \otimes I_C))\psi$ for every
outcome $j$. -/
theorem exists_tripartite_measurement_simulation_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ (ψ : H ⊗[ℂ] (H ⊗[ℂ] H))
      (M L : Fin 2 → (H →ₗ[ℂ] H))
      (alpha beta : Fin 2 → ℝ) (f h : Fin 2 → ℝ),
      QuantumInformation.IsNormalizedState ψ ∧
      (∀ l, 0 < alpha l) ∧ alpha 0 ≠ alpha 1 ∧
      (∀ m, 0 < beta m) ∧
      tripartiteReducedA ψ =
        ∑ l : Fin 2, (alpha l ^ 2 : ℂ) •
          (InnerProductSpace.rankOne ℂ (e l) (e l)).toLinearMap ∧
      tripartiteReducedB ψ =
        ∑ m : Fin 2, (beta m ^ 2 : ℂ) •
          (InnerProductSpace.rankOne ℂ (e m) (e m)).toLinearMap ∧
      M ≠ L ∧ M 0 ≠ 0 ∧ M 1 ≠ 0 ∧
      IsCompleteMeasurement M ∧
      IsCompleteMeasurement L ∧
      (∀ j : Fin 2, 0 < f j ∧ 0 < h j) ∧
      (∀ j : Fin 2,
        f j ^ 2 * leftMeasNormSq alpha (Matrix.of fun d l ↦ ⟪e d, L j (e l)⟫_ℂ) = 1 ∧
        h j ^ 2 * midMeasNormSq beta (Matrix.of fun k m ↦ ⟪e k, M j (e m)⟫_ℂ) = 1) ∧
      (∀ j : Fin 2,
        let a : Fin 2 → Fin 2 → Fin 2 → ℂ := fun l m n ↦ ⟪e l ⊗ₜ[ℂ] (e m ⊗ₜ[ℂ] e n), ψ⟫_ℂ
        let A : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
        let L_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun d l ↦ ⟪e d, L j (e l)⟫_ℂ
        let M_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun k m ↦ ⟪e k, M j (e m)⟫_ℂ
        let D_A_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
        (f j : ℂ) • L_mat =
          (h j : ℂ) • (partialSwapABInv (M_mat * partialSwapAB A) * Aᴴ * D_A_inv)) ∧
      (∀ j : Fin 2,
        (f j : ℂ) • TensorProduct.map (L j) LinearMap.id ψ =
          (h j : ℂ) • TensorProduct.map LinearMap.id (TensorProduct.map (M j) LinearMap.id) ψ) := by
  dsimp only
  let H := EuclideanSpace ℂ (Fin 2)
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let ψ : H ⊗[ℂ] (H ⊗[ℂ] H) :=
    (3 / 5 : ℂ) • (e 0 ⊗ₜ[ℂ] (e 1 ⊗ₜ[ℂ] e 0)) +
      (4 / 5 : ℂ) • (e 1 ⊗ₜ[ℂ] (e 0 ⊗ₜ[ℂ] e 1))
  let P0 : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ (e 0) (e 0)).toLinearMap
  let P1 : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ (e 1) (e 1)).toLinearMap
  let M : Fin 2 → (H →ₗ[ℂ] H) := fun j ↦ match j with
    | 0 => (3 / 5 : ℂ) • P0 + (4 / 5 : ℂ) • P1
    | 1 => (4 / 5 : ℂ) • P0 + (3 / 5 : ℂ) • P1
  let L : Fin 2 → (H →ₗ[ℂ] H) := fun j ↦ match j with
    | 0 => (4 / 5 : ℂ) • P0 + (3 / 5 : ℂ) • P1
    | 1 => (3 / 5 : ℂ) • P0 + (4 / 5 : ℂ) • P1
  let alpha : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  let beta : Fin 2 → ℝ := ![4 / 5, 3 / 5]
  let norm0 : ℝ := 25 / Real.sqrt 337
  let norm1 : ℝ := 25 / (12 * Real.sqrt 2)
  let f : Fin 2 → ℝ := ![norm1, norm0]
  let h : Fin 2 → ℝ := ![norm1, norm0]
  have he_self (i : Fin 2) : ⟪e i, e i⟫_ℂ = 1 := by simp
  have hP0_e0 : P0 (e 0) = e 0 := by simp [P0]
  have hP0_e1 : P0 (e 1) = 0 := by simp [P0, orthonormal_iff_ite.mp e.orthonormal]
  have hP1_e0 : P1 (e 0) = 0 := by simp [P1, orthonormal_iff_ite.mp e.orthonormal]
  have hP1_e1 : P1 (e 1) = e 1 := by simp [P1]
  have hP0_adj : LinearMap.adjoint P0 = P0 := adjoint_rankOne_linearMap (e 0) (e 0)
  have hP1_adj : LinearMap.adjoint P1 = P1 := adjoint_rankOne_linearMap (e 1) (e 1)
  have hdiag_comp (c0 c1 : ℂ) (hconj0 : starRingEnd ℂ c0 = c0)
      (hconj1 : starRingEnd ℂ c1 = c1) (hcC : c0 * c0 + c1 * c1 = 1) :
      IsCompleteMeasurement (fun j : Fin 2 ↦ match j with
        | 0 => c0 • P0 + c1 • P1
        | 1 => c1 • P0 + c0 • P1) := by
    rw [isCompleteMeasurement_iff, Fin.sum_univ_two]
    apply e.toBasis.ext
    intro i
    fin_cases i
    · change (LinearMap.adjoint (c0 • P0 + c1 • P1) ∘ₗ (c0 • P0 + c1 • P1) +
        LinearMap.adjoint (c1 • P0 + c0 • P1) ∘ₗ (c1 • P0 + c0 • P1)) (e 0) = e 0
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_smulₛₗ,
        hconj0, hconj1, RingHom.id_apply, hP0_adj, hP1_adj, LinearMap.smul_apply, hP0_e0, hP1_e0,
        smul_zero, add_zero, smul_smul]
      rw [← add_smul, hcC, one_smul]
    · change (LinearMap.adjoint (c0 • P0 + c1 • P1) ∘ₗ (c0 • P0 + c1 • P1) +
        LinearMap.adjoint (c1 • P0 + c0 • P1) ∘ₗ (c1 • P0 + c0 • P1)) (e 1) = e 1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_smulₛₗ,
        hconj0, hconj1, RingHom.id_apply, hP0_adj, hP1_adj, LinearMap.smul_apply, hP0_e1, hP1_e1,
        smul_zero, zero_add, smul_smul]
      rw [← add_smul, add_comm (c1 * c1), hcC, one_smul]
  have hM_comp : IsCompleteMeasurement M :=
    hdiag_comp (3 / 5) (4 / 5) (by simp [map_div₀, Complex.conj_ofNat])
      (by simp [map_div₀, Complex.conj_ofNat]) (by norm_num)
  have hL_comp : IsCompleteMeasurement L :=
    hdiag_comp (4 / 5) (3 / 5) (by simp [map_div₀, Complex.conj_ofNat])
      (by simp [map_div₀, Complex.conj_ofNat]) (by norm_num)
  have hnorm : QuantumInformation.IsNormalizedState ψ := by
    have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
      simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        TensorProduct.inner_tmul, orthonormal_iff_ite.mp e.orthonormal,
        map_div₀, Complex.conj_ofNat]
      norm_num
    have hnorm2 : (‖ψ‖ ^ 2 : ℂ) = 1 :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm.trans hinner
    have hnorm2_r : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast hnorm2
    rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg ψ), hnorm2_r,
      Real.sqrt_one]
  have hρA : tripartiteReducedA ψ =
      ∑ l : Fin 2, (alpha l ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e l) (e l)).toLinearMap := by
    let uBC : Fin 2 → H ⊗[ℂ] H := ![e 1 ⊗ₜ[ℂ] e 0, e 0 ⊗ₜ[ℂ] e 1]
    have huBC : Orthonormal ℂ uBC := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [uBC, TensorProduct.inner_tmul, orthonormal_iff_ite.mp e.orthonormal]
    have hψA : ψ = ∑ l : Fin 2, (alpha l : ℂ) • (e l ⊗ₜ[ℂ] uBC l) := by
      simp only [ψ, Fin.sum_univ_two, alpha, uBC, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      rfl
    rw [tripartiteReducedA_def]
    exact reducedDensityLeft_eq_sum_rankOne huBC ψ hψA
  have hρB : tripartiteReducedB ψ =
      ∑ m : Fin 2, (beta m ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (e m) (e m)).toLinearMap := by
    let uAC : Fin 2 → H ⊗[ℂ] H := ![e 1 ⊗ₜ[ℂ] e 1, e 0 ⊗ₜ[ℂ] e 0]
    have huAC : Orthonormal ℂ uAC := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [uAC, TensorProduct.inner_tmul, orthonormal_iff_ite.mp e.orthonormal]
    have hψB : assocB_AC H H H ψ = ∑ m : Fin 2, (beta m : ℂ) • (e m ⊗ₜ[ℂ] uAC m) := by
      simp only [ψ, map_add, map_smul, assocB_AC_tmul, Fin.sum_univ_two, beta, uAC,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact add_comm _ _
    rw [tripartiteReducedB_def]
    exact reducedDensityLeft_eq_sum_rankOne huAC (assocB_AC H H H ψ) hψB
  have hML_ne : M ≠ L := by
    intro hEq
    have h0 := congrArg (fun F : Fin 2 → (H →ₗ[ℂ] H) ↦ ⟪e 0, F 0 (e 0)⟫_ℂ) hEq
    simp only [M, L, LinearMap.add_apply, LinearMap.smul_apply, hP0_e0, hP1_e0, smul_zero,
      add_zero, inner_smul_right, he_self 0, mul_one] at h0
    norm_num at h0
  have hM0_ne : M 0 ≠ 0 := by
    intro h0
    have h := congrArg (fun T : H →ₗ[ℂ] H ↦ ⟪e 0, T (e 0)⟫_ℂ) h0
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, hP0_e0, hP1_e0,
      smul_zero, add_zero, inner_smul_right, inner_zero_right, he_self 0, mul_one] at h
    norm_num at h
  have hM1_ne : M 1 ≠ 0 := by
    intro h0
    have h := congrArg (fun T : H →ₗ[ℂ] H ↦ ⟪e 0, T (e 0)⟫_ℂ) h0
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, hP0_e0, hP1_e0,
      smul_zero, add_zero, inner_smul_right, inner_zero_right, he_self 0, mul_one] at h
    norm_num at h
  have ha_val (l m n : Fin 2) :
      ⟪e l ⊗ₜ[ℂ] (e m ⊗ₜ[ℂ] e n), ψ⟫_ℂ =
        if l = 0 ∧ m = 1 ∧ n = 0 then (3 / 5 : ℂ)
        else if l = 1 ∧ m = 0 ∧ n = 1 then (4 / 5 : ℂ) else 0 := by
    have hk := orthonormal_iff_ite.mp e.orthonormal
    dsimp only [ψ]
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      hk l 0, hk m 1, hk n 0, hk l 1, hk m 0, hk n 1]
    fin_cases l <;> fin_cases m <;> fin_cases n <;> norm_num
  have hM_mat (j d l : Fin 2) :
      ⟪e d, M j (e l)⟫_ℂ =
        if d = l then
          (if j = 0 then (if d = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ))
           else (if d = 0 then (4 / 5 : ℂ) else (3 / 5 : ℂ)))
        else 0 := by
    fin_cases j <;> fin_cases d <;> fin_cases l <;>
      simp [M, hP0_e0, hP0_e1, hP1_e0, hP1_e1, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal]
  have hL_mat (j d l : Fin 2) :
      ⟪e d, L j (e l)⟫_ℂ =
        if d = l then
          (if j = 0 then (if d = 0 then (4 / 5 : ℂ) else (3 / 5 : ℂ))
           else (if d = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)))
        else 0 := by
    fin_cases j <;> fin_cases d <;> fin_cases l <;>
      simp [L, hP0_e0, hP0_e1, hP1_e0, hP1_e1, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal]
  have hfh_norm (j : Fin 2) :
      f j ^ 2 * leftMeasNormSq alpha (Matrix.of fun d l ↦ ⟪e d, L j (e l)⟫_ℂ) = 1 ∧
      h j ^ 2 * midMeasNormSq beta (Matrix.of fun k m ↦ ⟪e k, M j (e m)⟫_ℂ) = 1 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq337 : Real.sqrt 337 ^ 2 = 337 := Real.sq_sqrt (by norm_num)
    have hf0_sq : norm1 ^ 2 = 625 / 288 := by
      simp only [norm1, div_pow, mul_pow, hsq2]
      norm_num
    have hf1_sq : norm0 ^ 2 = 625 / 337 := by
      simp only [norm0, div_pow, hsq337]
      norm_num
    fin_cases j
    · simp only [Fin.zero_eta, leftMeasNormSq_def, midMeasNormSq_def, Matrix.of_apply, hL_mat,
        hM_mat, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_zero,
        alpha, beta, f, h, Matrix.cons_val_zero, Matrix.cons_val_one, hf0_sq]
      norm_num
    · simp only [Fin.mk_one, leftMeasNormSq_def, midMeasNormSq_def, Matrix.of_apply, hL_mat,
        hM_mat, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_zero,
        alpha, beta, f, h, Matrix.cons_val_zero, Matrix.cons_val_one, hf1_sq]
      norm_num
  have hsim_mat : ∀ j : Fin 2,
      let a : Fin 2 → Fin 2 → Fin 2 → ℂ := fun l m n ↦ ⟪e l ⊗ₜ[ℂ] (e m ⊗ₜ[ℂ] e n), ψ⟫_ℂ
      let A : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
      let L_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun d l ↦ ⟪e d, L j (e l)⟫_ℂ
      let M_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun k m ↦ ⟪e k, M j (e m)⟫_ℂ
      let D_A_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun l ↦ ((alpha l ^ 2 : ℂ)⁻¹)
      (f j : ℂ) • L_mat =
        (h j : ℂ) • (partialSwapABInv (M_mat * partialSwapAB A) * Aᴴ * D_A_inv) := by
    intro j
    dsimp only
    have hfh_eq : f j = h j := rfl
    rw [hfh_eq]
    congr 1
    ext d l
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      partialSwapABInv_apply, partialSwapAB_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, RCLike.star_def, hL_mat, hM_mat, ha_val]
    fin_cases j <;> fin_cases d <;> fin_cases l <;>
      norm_num [alpha, map_div₀, Complex.conj_ofNat]
  have halpha_pos : ∀ l : Fin 2, 0 < alpha l := fun l ↦ by fin_cases l <;> norm_num [alpha]
  have hbeta_pos : ∀ m : Fin 2, 0 < beta m := fun m ↦ by fin_cases m <;> norm_num [beta]
  have hsim_vec (j : Fin 2) :
      (f j : ℂ) • TensorProduct.map (L j) LinearMap.id ψ =
        (h j : ℂ) • TensorProduct.map LinearMap.id (TensorProduct.map (M j) LinearMap.id) ψ :=
    (tripartite_measurement_simulation e e e halpha_pos ψ hρA hρB (L j) (M j) (f j) (h j)
      (hfh_norm j).1 (hfh_norm j).2 (hsim_mat j)).1
  have hnorm0_pos : 0 < norm0 := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hnorm1_pos : 0 < norm1 :=
    div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
  refine ⟨ψ, M, L, alpha, beta, f, h, hnorm, halpha_pos, by norm_num [alpha], hbeta_pos,
    hρA, hρB, hML_ne, hM0_ne, hM1_ne, hM_comp, hL_comp, ?_, hfh_norm, hsim_mat, hsim_vec⟩
  intro j
  fin_cases j
  · exact ⟨hnorm1_pos, hnorm1_pos⟩
  · exact ⟨hnorm0_pos, hnorm0_pos⟩

end TripartiteMeasurementSimulation

end Papers.arxiv_2411_10710
