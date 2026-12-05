module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Alen Kushova, Gabriele
   Loli, Monica Montardini, Giancarlo Sangalli, Mattia Tani, "Factorizations and fast
   diagonalization for the heat equation", arXiv:2403.07875, https://arxiv.org/abs/2403.07875.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07875.KroneckerDiagonalization
public import Papers.arxiv_2403_07875.ShuffleAndBandedLU
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Galerkin Time Block Structure and Arrowhead Factorization

This module formalizes the Galerkin time stiffness and mass integration-by-parts block structure
and the arrowhead factorization (AR) method for the space-time heat equation, including Schur
complement positivity, existence of an $M_0$-orthonormal complex eigenbasis for a real
skew-symmetric interior stiffness block, reduction to a complex arrowhead matrix, spectral
condition number preservation $\kappa_2(U_t) = \sqrt{\kappa_2(M_t)}$, arrowhead LU
factorization, and parallelizable forward/backward substitution, all proved under standard Lean
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2403_07875

open scoped Matrix ComplexOrder Interval

/-! ### Galerkin time stiffness and mass matrices via integration by parts -/

/-- Entry `(i, j)` of the Galerkin time derivative matrix `∫ t in 0..T, b_j'(t) * b_i(t) dt`. -/
noncomputable def galerkinTimeStiffEntry {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι) : ℝ :=
  ∫ t in (0 : ℝ)..T, deriv (b j) t * b i t

/-- Definitional unfolding of `galerkinTimeStiffEntry`. -/
theorem galerkinTimeStiffEntry_def {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι) :
    galerkinTimeStiffEntry b T i j = ∫ t in (0 : ℝ)..T, deriv (b j) t * b i t :=
  rfl

/-- Entry `(i, j)` of the Galerkin time mass (Gram) matrix `∫ t in 0..T, b_j(t) * b_i(t) dt`. -/
noncomputable def galerkinTimeMassEntry {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι) : ℝ :=
  ∫ t in (0 : ℝ)..T, b j t * b i t

/-- Definitional unfolding of `galerkinTimeMassEntry`. -/
theorem galerkinTimeMassEntry_def {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι) :
    galerkinTimeMassEntry b T i j = ∫ t in (0 : ℝ)..T, b j t * b i t :=
  rfl

/-- Galerkin time stiffness matrix `A_t` assembled from `galerkinTimeStiffEntry`. -/
noncomputable def galerkinTimeStiffMatrix {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ galerkinTimeStiffEntry b T i j

/-- Definitional unfolding of `galerkinTimeStiffMatrix`. -/
theorem galerkinTimeStiffMatrix_def {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) :
    galerkinTimeStiffMatrix b T = Matrix.of fun i j ↦ galerkinTimeStiffEntry b T i j :=
  rfl

/-- Entrywise evaluation of `galerkinTimeStiffMatrix`. -/
@[simp]
theorem galerkinTimeStiffMatrix_apply {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι) :
    galerkinTimeStiffMatrix b T i j = galerkinTimeStiffEntry b T i j :=
  rfl

/-- Galerkin time mass matrix `M_t` assembled from `galerkinTimeMassEntry`. -/
noncomputable def galerkinTimeMassMatrix {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ galerkinTimeMassEntry b T i j

/-- Definitional unfolding of `galerkinTimeMassMatrix`. -/
theorem galerkinTimeMassMatrix_def {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) :
    galerkinTimeMassMatrix b T = Matrix.of fun i j ↦ galerkinTimeMassEntry b T i j :=
  rfl

/-- Entrywise evaluation of `galerkinTimeMassMatrix`. -/
@[simp]
theorem galerkinTimeMassMatrix_apply {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι) :
    galerkinTimeMassMatrix b T i j = galerkinTimeMassEntry b T i j :=
  rfl

/-- Symmetry of Galerkin time mass entries. -/
theorem galerkinTimeMassEntry_symm {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι) :
    galerkinTimeMassEntry b T i j = galerkinTimeMassEntry b T j i := by
  simp only [galerkinTimeMassEntry_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Integration-by-parts identity for Galerkin time stiffness entries:
`[A_t]_{i,j} + [A_t]_{j,i} = b_j(T) b_i(T) - b_j(0) b_i(0)`. -/
theorem galerkinTimeStiffEntry_add_symm {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι)
    (hbi : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ (b i) t)
    (hbj : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ (b j) t)
    (hbi_int : IntervalIntegrable (deriv (b i)) MeasureTheory.volume 0 T)
    (hbj_int : IntervalIntegrable (deriv (b j)) MeasureTheory.volume 0 T) :
    galerkinTimeStiffEntry b T i j + galerkinTimeStiffEntry b T j i =
      b j T * b i T - b j 0 * b i 0 := by
  have hci : ContinuousOn (b i) (Set.uIcc 0 T) :=
    fun t ht ↦ (hbi t ht).continuousAt.continuousWithinAt
  have hcj : ContinuousOn (b j) (Set.uIcc 0 T) :=
    fun t ht ↦ (hbj t ht).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun t ↦ deriv (b j) t * b i t) MeasureTheory.volume 0 T :=
    hbj_int.mul_continuousOn hci
  have hint2 : IntervalIntegrable (fun t ↦ b j t * deriv (b i) t) MeasureTheory.volume 0 T :=
    hbi_int.continuousOn_mul hcj
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (fun t ht ↦ (hbj t ht).hasDerivAt) (fun t ht ↦ (hbi t ht).hasDerivAt) hbj_int hbi_int
  rw [intervalIntegral.integral_add hint1 hint2] at hibp
  have hcomm :
      (∫ t in (0 : ℝ)..T, b j t * deriv (b i) t) = galerkinTimeStiffEntry b T j i := by
    simp only [galerkinTimeStiffEntry_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [galerkinTimeStiffEntry_def, ← hcomm]
  exact hibp

/-- When basis functions vanish at both `0` and `T`, their Galerkin time stiffness interaction
is skew-symmetric. -/
theorem galerkinTimeStiffEntry_skew {ι : Type*} (b : ι → ℝ → ℝ) (T : ℝ) (i j : ι)
    (hbi : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ (b i) t)
    (hbj : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ (b j) t)
    (hbi_int : IntervalIntegrable (deriv (b i)) MeasureTheory.volume 0 T)
    (hbj_int : IntervalIntegrable (deriv (b j)) MeasureTheory.volume 0 T)
    (hi0 : b i 0 = 0) (hiT : b i T = 0) (hj0 : b j 0 = 0) (hjT : b j T = 0) :
    galerkinTimeStiffEntry b T j i = -galerkinTimeStiffEntry b T i j := by
  have h := galerkinTimeStiffEntry_add_symm b T i j hbi hbj hbi_int hbj_int
  rw [hi0, hiT, hj0, hjT] at h
  linarith

/-- Diagonal Galerkin time stiffness entry for a basis function vanishing at `t = 0`:
`[A_t]_{m,m} = b_m(T)^2 / 2`. -/
theorem galerkinTimeStiffEntry_diag {m : ℕ} (b : Fin (m + 1) → ℝ → ℝ) (T : ℝ)
    (hbm : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ (b (Fin.last m)) t)
    (hbm_int : IntervalIntegrable (deriv (b (Fin.last m))) MeasureTheory.volume 0 T)
    (hm0 : b (Fin.last m) 0 = 0) :
    galerkinTimeStiffEntry b T (Fin.last m) (Fin.last m) = b (Fin.last m) T ^ 2 / 2 := by
  have h := galerkinTimeStiffEntry_add_symm b T (Fin.last m) (Fin.last m) hbm hbm hbm_int hbm_int
  rw [hm0] at h
  linarith [sq (b (Fin.last m) T)]

/-- Positivity of the last diagonal Galerkin time stiffness entry when `b_m(0) = 0` and
`b_m(T) ≠ 0`. -/
theorem galerkinTimeStiffEntry_diag_pos {m : ℕ} (b : Fin (m + 1) → ℝ → ℝ) (T : ℝ)
    (hbm : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ (b (Fin.last m)) t)
    (hbm_int : IntervalIntegrable (deriv (b (Fin.last m))) MeasureTheory.volume 0 T)
    (hm0 : b (Fin.last m) 0 = 0) (hmT : b (Fin.last m) T ≠ 0) :
    0 < galerkinTimeStiffEntry b T (Fin.last m) (Fin.last m) := by
  rw [galerkinTimeStiffEntry_diag b T hbm hbm_int hm0]
  positivity

/-- Index equivalence splitting `Fin (m + 1)` into `Fin m ⊕ Unit`. -/
def finSplitLastEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last m
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by cases x <;> simp
  right_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp

/-- Block representation of the Galerkin time stiffness matrix `A_t` when `b_k(0) = b_k(T) = 0`
for `k < m` and `b_m(0) = 0`, yielding a skew-symmetric interior block `A_0`, coupling vector `a`,
and positive diagonal corner `alpha = b_m(T)^2 / 2`. -/
theorem galerkinTimeStiffMatrix_block_repr {m : ℕ} (b : Fin (m + 1) → ℝ → ℝ) (T : ℝ)
    (hb : ∀ k, ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ (b k) t)
    (hb_int : ∀ k, IntervalIntegrable (deriv (b k)) MeasureTheory.volume 0 T)
    (hb0 : ∀ k, b k 0 = 0)
    (hbT : ∀ k : Fin m, b k.castSucc T = 0) :
    let A_0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ galerkinTimeStiffEntry b T i.castSucc j.castSucc
    let a : Fin m → ℝ := fun i ↦ galerkinTimeStiffEntry b T i.castSucc (Fin.last m)
    let alpha : ℝ := galerkinTimeStiffEntry b T (Fin.last m) (Fin.last m)
    (galerkinTimeStiffMatrix b T).submatrix (finSplitLastEquiv m) (finSplitLastEquiv m) =
      Matrix.fromBlocks A_0 (Matrix.replicateCol Unit a) (-Matrix.replicateRow Unit a)
        (fun _ _ ↦ alpha) ∧
      A_0ᵀ = -A_0 ∧
      alpha = b (Fin.last m) T ^ 2 / 2 := by
  intro A_0 a alpha
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · rfl
    · rfl
    · simp only [Matrix.submatrix_apply, finSplitLastEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
        Sum.elim_inl, galerkinTimeStiffMatrix_apply]
      have h := galerkinTimeStiffEntry_add_symm b T j.castSucc (Fin.last m)
        (hb _) (hb _) (hb_int _) (hb_int _)
      rw [hb0 _, hb0 _, hbT j, mul_zero, mul_zero, sub_zero] at h
      change galerkinTimeStiffEntry b T (Fin.last m) j.castSucc = -a j
      linarith
    · rfl
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, A_0]
    exact galerkinTimeStiffEntry_skew b T i.castSucc j.castSucc
      (hb _) (hb _) (hb_int _) (hb_int _) (hb0 _) (hbT i) (hb0 _) (hbT j)
  · exact galerkinTimeStiffEntry_diag b T (hb _) (hb_int _) (hb0 _)

/-! ### Schur complement positivity and scaling parameter $\rho$ -/

/-- Bordered symmetric mass matrix
`fromBlocks M_0 (replicateCol Unit m) (replicateRow Unit m) mu`. -/
def borderedMassMatrix {n : Type*} (M_0 : Matrix n n ℝ) (m : n → ℝ) (mu : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m) (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)

/-- Definitional unfolding of `borderedMassMatrix`. -/
theorem borderedMassMatrix_def {n : Type*} (M_0 : Matrix n n ℝ) (m : n → ℝ) (mu : ℝ) :
    borderedMassMatrix M_0 m mu =
      Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m) (Matrix.replicateRow Unit m)
        (fun _ _ ↦ mu) :=
  rfl

/-- Positivity of the Schur complement `mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)` when the bordered mass matrix
`fromBlocks M_0 (replicateCol Unit m) (replicateRow Unit m) (fun _ _ ↦ mu)` is positive
definite. -/
theorem schurComplement_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M_0 : Matrix n n ℝ} {m : n → ℝ} {mu : ℝ}
    (hM : (Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
      (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)).PosDef) :
    0 < mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m) := by
  have hsub :
      (Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
        (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)).submatrix Sum.inl Sum.inl = M_0 := by
    ext i j
    rfl
  have hM_0 : M_0.PosDef := hsub ▸ hM.submatrix Sum.inl_injective
  have hM_0_det : IsUnit M_0.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_0.isUnit
  have hMM : M_0 *ᵥ (M_0⁻¹ *ᵥ m) = m := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_0_det, Matrix.one_mulVec]
  let v : n ⊕ Unit → ℝ := Sum.elim (-(M_0⁻¹ *ᵥ m)) (fun _ ↦ 1)
  have hv : v ≠ 0 := by
    intro h
    have := congr_fun h (Sum.inr ())
    simp [v] at this
  have hpos :
      0 < v ⬝ᵥ ((Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
        (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)) *ᵥ v) := by
    simpa using hM.dotProduct_mulVec_pos hv
  have hMv_inl : ∀ i : n,
      ((Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
        (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)) *ᵥ v) (Sum.inl i) = 0 := by
    intro i
    have hi : ∑ j : n, M_0 i j * (M_0⁻¹ *ᵥ m) j = m i := congr_fun hMM i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      v, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Matrix.fromBlocks, Matrix.replicateCol, Matrix.of_apply, mul_neg,
      Finset.sum_neg_distrib, mul_one]
    simp only [Matrix.mulVec, dotProduct] at hi
    linarith
  have hMv_inr :
      ((Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
        (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)) *ᵥ v) (Sum.inr ()) =
        mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      v, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Matrix.fromBlocks, Matrix.replicateRow, Matrix.of_apply, mul_neg,
      Finset.sum_neg_distrib, mul_one]
    ring
  have hquad :
      v ⬝ᵥ ((Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
        (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)) *ᵥ v) =
        mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      hMv_inl, mul_zero, Finset.sum_const_zero, zero_add, hMv_inr, v, Sum.elim_inr, one_mul]
  rwa [hquad] at hpos

/-- Normalization factor `ρ = (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) ^ (-(1 / 2 : ℝ))` in the arrowhead
transformation. -/
noncomputable def arrowRho {n : Type*} [Fintype n] [DecidableEq n]
    (M_0 : Matrix n n ℝ) (m : n → ℝ) (mu : ℝ) : ℝ :=
  (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `arrowRho`. -/
theorem arrowRho_def {n : Type*} [Fintype n] [DecidableEq n]
    (M_0 : Matrix n n ℝ) (m : n → ℝ) (mu : ℝ) :
    arrowRho M_0 m mu = (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Positivity of `arrowRho M_0 m mu` when the Schur complement is positive. -/
theorem arrowRho_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M_0 : Matrix n n ℝ} {m : n → ℝ} {mu : ℝ}
    (hs : 0 < mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) :
    0 < arrowRho M_0 m mu :=
  Real.rpow_pos_of_pos hs _

/-- Fundamental scaling identity `arrowRho ^ 2 * (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) = 1`. -/
theorem arrowRho_sq_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M_0 : Matrix n n ℝ} {m : n → ℝ} {mu : ℝ}
    (hs : 0 < mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) :
    arrowRho M_0 m mu ^ 2 * (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) = 1 := by
  set s := mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)
  have h1 : arrowRho M_0 m mu ^ 2 = s ^ (-(1 : ℝ)) := by
    rw [arrowRho_def, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ hs.ne']

/-! ### Existence of an $M_0$-orthonormal complex eigenbasis for skew-symmetric $A_0$ -/

private lemma ofReal_map_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp

private lemma ofReal_map_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma ofReal_map_one {n : Type*} [DecidableEq n] :
    ((1 : Matrix n n ℝ).map Complex.ofReal) = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- For a real skew-symmetric matrix `A_0` (`A_0ᵀ = -A_0`) and a real positive-definite matrix
`M_0`, there exists an `M_0`-orthonormal complex matrix `U_0` diagonalizing `A_0` with purely
imaginary eigenvalues `δ`. -/
theorem exists_skewSymm_genEig_orthonormal {n : Type*} [Fintype n] [DecidableEq n]
    {A_0 M_0 : Matrix n n ℝ} (hA : A_0ᵀ = -A_0) (hM : M_0.PosDef) :
    ∃ (U_0 : Matrix n n ℂ) (δ : n → ℂ),
      U_0ᴴ * M_0.map Complex.ofReal * U_0 = 1 ∧
      U_0ᴴ * A_0.map Complex.ofReal * U_0 = Matrix.diagonal δ ∧
      ∀ j, (δ j).re = 0 := by
  have hM_herm : M_0.IsHermitian := hM.isHermitian
  let Q : Matrix n n ℝ := hM_herm.eigenvectorUnitary
  let lam : n → ℝ := hM_herm.eigenvalues
  have hQ_star : star (hM_herm.eigenvectorUnitary : Matrix n n ℝ) = Qᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ_orth : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    rwa [hQ_star] at h
  have hQ_diag : Qᵀ * M_0 * Q = Matrix.diagonal lam := by
    have h := hM_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, hQ_star] at h
    exact h
  let d_inv : n → ℝ := fun i ↦ (Real.sqrt (lam i))⁻¹
  let S_inv : Matrix n n ℝ := Q * Matrix.diagonal d_inv
  have hS_orth : S_invᵀ * M_0 * S_inv = 1 := by
    have h1 : S_invᵀ * M_0 * S_inv =
        Matrix.diagonal d_inv * (Qᵀ * M_0 * Q) * Matrix.diagonal d_inv := by
      simp only [S_inv, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [h1, hQ_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext i
    have hlam : 0 < lam i := hM.eigenvalues_pos i
    calc
      d_inv i * lam i * d_inv i = lam i * (d_inv i) ^ 2 := by ring
      _ = lam i * (Real.sqrt (lam i) ^ 2)⁻¹ := by simp [d_inv, inv_pow]
      _ = lam i * (lam i)⁻¹ := by rw [Real.sq_sqrt hlam.le]
      _ = 1 := mul_inv_cancel₀ hlam.ne'
  let B : Matrix n n ℝ := S_invᵀ * A_0 * S_inv
  have hB_skew : Bᵀ = -B := by
    calc
      Bᵀ = (S_invᵀ * A_0 * S_inv)ᵀ := rfl
      _ = S_invᵀ * A_0ᵀ * S_inv := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = S_invᵀ * (-A_0) * S_inv := by rw [hA]
      _ = -B := by simp [B]
  let H : Matrix n n ℂ := Complex.I • B.map Complex.ofReal
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    calc
      Hᴴ = (Complex.I • B.map Complex.ofReal)ᴴ := rfl
      _ = star Complex.I • (B.map Complex.ofReal)ᴴ := Matrix.conjTranspose_smul _ _
      _ = (-Complex.I) • (Bᵀ.map Complex.ofReal) := by
          rw [Complex.star_def, Complex.conj_I, ofReal_map_conjTranspose]
      _ = (-Complex.I) • ((-B).map Complex.ofReal) := by rw [hB_skew]
      _ = H := by
          ext i j
          simp [H]
  let W : Matrix n n ℂ := hH_herm.eigenvectorUnitary
  let mu : n → ℝ := hH_herm.eigenvalues
  have hW_unit : Wᴴ * W = 1 := by
    have h := Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  have hW_diag : Wᴴ * H * W = Matrix.diagonal (fun j ↦ (mu j : ℂ)) := by
    have h := hH_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hWB_diag :
      Wᴴ * B.map Complex.ofReal * W = Matrix.diagonal (fun j ↦ (-Complex.I) * (mu j : ℂ)) := by
    have hsmul :
        Complex.I • (Wᴴ * B.map Complex.ofReal * W) = Matrix.diagonal (fun j ↦ (mu j : ℂ)) := by
      simpa [H, Matrix.mul_smul, Matrix.smul_mul] using hW_diag
    calc
      Wᴴ * B.map Complex.ofReal * W =
          ((-Complex.I) * Complex.I) • (Wᴴ * B.map Complex.ofReal * W) := by simp
      _ = (-Complex.I) • (Complex.I • (Wᴴ * B.map Complex.ofReal * W)) := by rw [smul_smul]
      _ = (-Complex.I) • Matrix.diagonal (fun j ↦ (mu j : ℂ)) := by rw [hsmul]
      _ = Matrix.diagonal (fun j ↦ (-Complex.I) * (mu j : ℂ)) := by
          ext i j
          simp [Matrix.diagonal_apply]
  refine ⟨S_inv.map Complex.ofReal * W, fun j ↦ (-Complex.I) * (mu j : ℂ), ?_, ?_, ?_⟩
  · calc
      (S_inv.map Complex.ofReal * W)ᴴ * M_0.map Complex.ofReal * (S_inv.map Complex.ofReal * W)
        = Wᴴ * (S_invᵀ.map Complex.ofReal * M_0.map Complex.ofReal *
            S_inv.map Complex.ofReal) * W := by
            rw [Matrix.conjTranspose_mul, ofReal_map_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = Wᴴ * ((S_invᵀ * M_0 * S_inv).map Complex.ofReal) * W := by
            rw [← ofReal_map_mul S_invᵀ M_0, ← ofReal_map_mul (S_invᵀ * M_0) S_inv]
      _ = Wᴴ * 1 * W := by rw [hS_orth, ofReal_map_one]
      _ = 1 := by rw [Matrix.mul_one, hW_unit]
  · calc
      (S_inv.map Complex.ofReal * W)ᴴ * A_0.map Complex.ofReal * (S_inv.map Complex.ofReal * W)
        = Wᴴ * (S_invᵀ.map Complex.ofReal * A_0.map Complex.ofReal *
            S_inv.map Complex.ofReal) * W := by
            rw [Matrix.conjTranspose_mul, ofReal_map_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = Wᴴ * ((S_invᵀ * A_0 * S_inv).map Complex.ofReal) * W := by
            rw [← ofReal_map_mul S_invᵀ A_0, ← ofReal_map_mul (S_invᵀ * A_0) S_inv]
      _ = Wᴴ * B.map Complex.ofReal * W := rfl
      _ = Matrix.diagonal (fun j ↦ (-Complex.I) * (mu j : ℂ)) := hWB_diag
  · intro j
    simp

/-! ### Arrowhead transformation and reduction to arrowhead form -/

/-- The upper block-triangular arrowhead transformation matrix `U_t` (eq. (19)):
`fromBlocks U_0 (replicateCol Unit (-rho * M_0⁻¹ *ᵥ m)) 0 (fun _ _ ↦ rho)`. -/
noncomputable def arrowTransform {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (M_0 : Matrix n n ℝ) (m : n → ℝ) (rho : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks U_0
    (Matrix.replicateCol Unit fun i ↦ ((-rho * (M_0⁻¹ *ᵥ m) i : ℝ) : ℂ))
    0
    (fun _ _ ↦ (rho : ℂ))

/-- Definitional unfolding of `arrowTransform`. -/
theorem arrowTransform_def {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (M_0 : Matrix n n ℝ) (m : n → ℝ) (rho : ℝ) :
    arrowTransform U_0 M_0 m rho =
      Matrix.fromBlocks U_0
        (Matrix.replicateCol Unit fun i ↦ ((-rho * (M_0⁻¹ *ᵥ m) i : ℝ) : ℂ))
        0
        (fun _ _ ↦ (rho : ℂ)) :=
  rfl

/-- Top-left block entry of `arrowTransform`. -/
@[simp]
theorem arrowTransform_inl_inl {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (M_0 : Matrix n n ℝ) (m : n → ℝ) (rho : ℝ) (i j : n) :
    arrowTransform U_0 M_0 m rho (Sum.inl i) (Sum.inl j) = U_0 i j :=
  rfl

/-- Top-right block entry of `arrowTransform`. -/
@[simp]
theorem arrowTransform_inl_inr {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (M_0 : Matrix n n ℝ) (m : n → ℝ) (rho : ℝ) (i : n) (u : Unit) :
    arrowTransform U_0 M_0 m rho (Sum.inl i) (Sum.inr u) =
      ((-rho * (M_0⁻¹ *ᵥ m) i : ℝ) : ℂ) :=
  rfl

/-- Bottom-left block entry of `arrowTransform`. -/
@[simp]
theorem arrowTransform_inr_inl {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (M_0 : Matrix n n ℝ) (m : n → ℝ) (rho : ℝ) (u : Unit) (j : n) :
    arrowTransform U_0 M_0 m rho (Sum.inr u) (Sum.inl j) = 0 :=
  rfl

/-- Bottom-right block entry of `arrowTransform`. -/
@[simp]
theorem arrowTransform_inr_inr {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (M_0 : Matrix n n ℝ) (m : n → ℝ) (rho : ℝ) (u v : Unit) :
    arrowTransform U_0 M_0 m rho (Sum.inr u) (Sum.inr v) = (rho : ℂ) :=
  rfl

/-- `M_t`-orthonormality of the arrowhead transformation `U_t`: `U_tᴴ * M_tC * U_t = 1`. -/
theorem arrowTransform_orthonormal {n : Type*} [Fintype n] [DecidableEq n]
    {U_0 : Matrix n n ℂ} {M_0 : Matrix n n ℝ} {m : n → ℝ} {mu rho : ℝ}
    (hU0 : U_0ᴴ * M_0.map Complex.ofReal * U_0 = 1)
    (hM0 : M_0.PosDef)
    (hrho : rho ^ 2 * (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) = 1) :
    let U_t := arrowTransform U_0 M_0 m rho
    let M_tC := (Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
      (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)).map Complex.ofReal
    U_tᴴ * M_tC * U_t = 1 := by
  intro U_t M_tC
  have hM0_det : IsUnit M_0.det := (Matrix.isUnit_iff_isUnit_det _).mp hM0.isUnit
  have hM0_symm : M_0ᵀ = M_0 := hM0.isHermitian.eq
  have hMM : M_0 *ᵥ (M_0⁻¹ *ᵥ m) = m := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM0_det, Matrix.one_mulVec]
  ext x y
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · simp only [U_t, M_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, arrowTransform_inl_inl, arrowTransform_inr_inl,
      star_zero, zero_mul, add_zero, Matrix.map_apply, Matrix.fromBlocks, Matrix.of_apply,
      Sum.elim_inl, Matrix.one_apply, Sum.inl.injEq]
    have h_entry :
        (U_0ᴴ * M_0.map Complex.ofReal * U_0) i j = (1 : Matrix n n ℂ) i j := by
      rw [hU0]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h_entry
  · simp only [U_t, M_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, arrowTransform_inl_inl, arrowTransform_inl_inr,
      arrowTransform_inr_inl, arrowTransform_inr_inr, star_zero, zero_mul, add_zero,
      Matrix.map_apply, Matrix.fromBlocks, Matrix.replicateCol, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_add]
    have hinner :
        ∑ l : n, (M_0 k l : ℂ) * ((-rho * (M_0⁻¹ *ᵥ m) l : ℝ) : ℂ) +
          (m k : ℂ) * (rho : ℂ) = 0 := by
      have hreal : ∑ l : n, M_0 k l * (-rho * (M_0⁻¹ *ᵥ m) l) + m k * rho = 0 := by
        have hk : ∑ l : n, M_0 k l * (M_0⁻¹ *ᵥ m) l = m k := congr_fun hMM k
        calc
          ∑ l : n, M_0 k l * (-rho * (M_0⁻¹ *ᵥ m) l) + m k * rho
            = (-rho) * ∑ l : n, M_0 k l * (M_0⁻¹ *ᵥ m) l + m k * rho := by
                rw [Finset.mul_sum]
                congr 1
                exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = (-rho) * m k + m k * rho := by rw [hk]
          _ = 0 := by ring
      exact_mod_cast hreal
    rw [hinner, mul_zero]
  · simp only [U_t, M_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, arrowTransform_inl_inl, arrowTransform_inl_inr,
      arrowTransform_inr_inl, arrowTransform_inr_inr, mul_zero, add_zero, Matrix.map_apply,
      Matrix.fromBlocks, Matrix.replicateRow, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner :
        ∑ l : n, star ((-rho * (M_0⁻¹ *ᵥ m) l : ℝ) : ℂ) * (M_0 l k : ℂ) +
          star (rho : ℂ) * (m k : ℂ) = 0 := by
      simp only [Complex.star_def, Complex.conj_ofReal]
      have hreal : ∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * M_0 l k + rho * m k = 0 := by
        have hk : ∑ l : n, M_0 k l * (M_0⁻¹ *ᵥ m) l = m k := congr_fun hMM k
        calc
          ∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * M_0 l k + rho * m k
            = (-rho) * ∑ l : n, M_0 k l * (M_0⁻¹ *ᵥ m) l + rho * m k := by
                rw [Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                have hsym : M_0 l k = M_0 k l := (congr_fun (congr_fun hM0_symm l) k).symm
                rw [hsym]
                ring
          _ = (-rho) * m k + rho * m k := by rw [hk]
          _ = 0 := by ring
      exact_mod_cast hreal
    rw [hinner, zero_mul]
  · simp only [U_t, M_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, arrowTransform_inl_inr, arrowTransform_inr_inr,
      Matrix.map_apply, Matrix.fromBlocks, Matrix.replicateCol, Matrix.replicateRow,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    have hreal :
        ∑ k : n, (∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * M_0 l k + rho * m k) *
            (-rho * (M_0⁻¹ *ᵥ m) k) +
          (∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * m l + rho * mu) * rho = 1 := by
      have hfirst :
          ∀ k : n, ∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * M_0 l k + rho * m k = 0 := by
        intro k
        have hk : ∑ l : n, M_0 k l * (M_0⁻¹ *ᵥ m) l = m k := congr_fun hMM k
        calc
          ∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * M_0 l k + rho * m k
            = (-rho) * ∑ l : n, M_0 k l * (M_0⁻¹ *ᵥ m) l + rho * m k := by
                rw [Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                have hsym : M_0 l k = M_0 k l := (congr_fun (congr_fun hM0_symm l) k).symm
                rw [hsym]
                ring
          _ = (-rho) * m k + rho * m k := by rw [hk]
          _ = 0 := by ring
      simp only [hfirst, zero_mul, Finset.sum_const_zero, zero_add]
      calc
        (∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * m l + rho * mu) * rho
          = rho ^ 2 * mu - rho ^ 2 * ∑ l : n, m l * (M_0⁻¹ *ᵥ m) l := by
              rw [add_mul, Finset.sum_mul, Finset.mul_sum, add_comm, sub_eq_add_neg,
                ← Finset.sum_neg_distrib]
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = rho ^ 2 * (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) := by
              simp only [dotProduct]
              ring
        _ = 1 := hrho
    exact_mod_cast hreal

/-- Invertibility, left-inverse identity `(M_tC * U_t)⁻¹ = U_tᴴ`, and spectral condition number
identity `cond₂ U_t = Real.sqrt (cond₂ M_tC)` for the arrowhead transformation `U_t`. -/
theorem arrowTransform_cond₂ {n : Type*} [Fintype n] [DecidableEq n]
    {U_0 : Matrix n n ℂ} {M_0 : Matrix n n ℝ} {m : n → ℝ} {mu rho : ℝ}
    (hMt : ((Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
      (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)).map Complex.ofReal).PosDef)
    (hU0 : U_0ᴴ * M_0.map Complex.ofReal * U_0 = 1)
    (hM0 : M_0.PosDef)
    (hrho : rho ^ 2 * (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) = 1) :
    let U_t := arrowTransform U_0 M_0 m rho
    let M_tC := (Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
      (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)).map Complex.ofReal
    IsUnit U_t ∧
      (M_tC * U_t)⁻¹ = U_tᴴ ∧
      cond₂ U_t = Real.sqrt (cond₂ M_tC) := by
  intro U_t M_tC
  obtain ⟨hUnit, hInv, -, -, hCond⟩ :=
    mOrthonormal_cond₂ hMt (arrowTransform_orthonormal hU0 hM0 hrho)
  exact ⟨hUnit, hInv, hCond⟩

/-- Invertibility of `arrowTransform` under positive definiteness of `M_tC`. -/
theorem arrowTransform_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {U_0 : Matrix n n ℂ} {M_0 : Matrix n n ℝ} {m : n → ℝ} {mu rho : ℝ}
    (hMt : ((Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
      (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)).map Complex.ofReal).PosDef)
    (hU0 : U_0ᴴ * M_0.map Complex.ofReal * U_0 = 1)
    (hM0 : M_0.PosDef)
    (hrho : rho ^ 2 * (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) = 1) :
    IsUnit (arrowTransform U_0 M_0 m rho) :=
  (arrowTransform_cond₂ hMt hU0 hM0 hrho).1

/-- Complex arrowhead matrix
`fromBlocks (diagonal δ) (replicateCol Unit g) (-replicateRow Unit (star g)) σ` (eq. (20)). -/
def arrowheadMatrix {n : Type*} [DecidableEq n] (δ : n → ℂ) (g : n → ℂ) (σ : ℂ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal δ) (Matrix.replicateCol Unit g)
    (-Matrix.replicateRow Unit (star g)) (Matrix.of fun _ _ ↦ σ)

/-- Definitional unfolding of `arrowheadMatrix`. -/
theorem arrowheadMatrix_def {n : Type*} [DecidableEq n] (δ : n → ℂ) (g : n → ℂ) (σ : ℂ) :
    arrowheadMatrix δ g σ =
      Matrix.fromBlocks (Matrix.diagonal δ) (Matrix.replicateCol Unit g)
        (-Matrix.replicateRow Unit (star g)) (Matrix.of fun _ _ ↦ σ) :=
  rfl

/-- Top-left block entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_inl_inl {n : Type*} [DecidableEq n]
    (δ : n → ℂ) (g : n → ℂ) (σ : ℂ) (i j : n) :
    arrowheadMatrix δ g σ (Sum.inl i) (Sum.inl j) = Matrix.diagonal δ i j :=
  rfl

/-- Top-right block entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_inl_inr {n : Type*} [DecidableEq n]
    (δ : n → ℂ) (g : n → ℂ) (σ : ℂ) (i : n) (u : Unit) :
    arrowheadMatrix δ g σ (Sum.inl i) (Sum.inr u) = g i :=
  rfl

/-- Bottom-left block entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_inr_inl {n : Type*} [DecidableEq n]
    (δ : n → ℂ) (g : n → ℂ) (σ : ℂ) (u : Unit) (j : n) :
    arrowheadMatrix δ g σ (Sum.inr u) (Sum.inl j) = -star (g j) :=
  rfl

/-- Bottom-right block entry of `arrowheadMatrix`. -/
@[simp]
theorem arrowheadMatrix_inr_inr {n : Type*} [DecidableEq n]
    (δ : n → ℂ) (g : n → ℂ) (σ : ℂ) (u v : Unit) :
    arrowheadMatrix δ g σ (Sum.inr u) (Sum.inr v) = σ :=
  rfl

/-- Arrowhead coupling vector `g = rho • U_0ᴴ *ᵥ (a - A_0 *ᵥ (M_0⁻¹ *ᵥ m))` in eq. (20). -/
noncomputable def arrowG {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (A_0 : Matrix n n ℝ) (M_0 : Matrix n n ℝ)
    (a m : n → ℝ) (rho : ℝ) : n → ℂ :=
  (rho : ℂ) • (U_0ᴴ *ᵥ fun i ↦ ((a i - (A_0 *ᵥ (M_0⁻¹ *ᵥ m)) i : ℝ) : ℂ))

/-- Definitional unfolding of `arrowG`. -/
theorem arrowG_def {n : Type*} [Fintype n] [DecidableEq n]
    (U_0 : Matrix n n ℂ) (A_0 : Matrix n n ℝ) (M_0 : Matrix n n ℝ)
    (a m : n → ℝ) (rho : ℝ) :
    arrowG U_0 A_0 M_0 a m rho =
      (rho : ℂ) • (U_0ᴴ *ᵥ fun i ↦ ((a i - (A_0 *ᵥ (M_0⁻¹ *ᵥ m)) i : ℝ) : ℂ)) :=
  rfl

/-- Arrowhead bottom-right corner `σ` in eq. (20), defined by the quadratic form of `A_t` on
`[-rho * M_0⁻¹ *ᵥ m, rho]ᵀ`. -/
noncomputable def arrowSigma {n : Type*} [Fintype n] [DecidableEq n]
    (A_0 : Matrix n n ℝ) (M_0 : Matrix n n ℝ) (a m : n → ℝ) (alpha rho : ℝ) : ℝ :=
  let w := -(M_0⁻¹ *ᵥ m)
  rho ^ 2 * (w ⬝ᵥ (A_0 *ᵥ w) + w ⬝ᵥ a - a ⬝ᵥ w + alpha)

/-- Definitional unfolding of `arrowSigma`. -/
theorem arrowSigma_def {n : Type*} [Fintype n] [DecidableEq n]
    (A_0 : Matrix n n ℝ) (M_0 : Matrix n n ℝ) (a m : n → ℝ) (alpha rho : ℝ) :
    arrowSigma A_0 M_0 a m alpha rho =
      let w := -(M_0⁻¹ *ᵥ m)
      rho ^ 2 * (w ⬝ᵥ (A_0 *ᵥ w) + w ⬝ᵥ a - a ⬝ᵥ w + alpha) :=
  rfl

/-- Simplification `arrowSigma = rho ^ 2 * alpha` using skew-symmetry `A_0ᵀ = -A_0`. -/
theorem arrowSigma_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A_0 : Matrix n n ℝ} (hA0 : A_0ᵀ = -A_0) (M_0 : Matrix n n ℝ) (a m : n → ℝ)
    (alpha rho : ℝ) :
    arrowSigma A_0 M_0 a m alpha rho = rho ^ 2 * alpha := by
  rw [arrowSigma_def]
  dsimp only
  set w := -(M_0⁻¹ *ᵥ m)
  have hquad : w ⬝ᵥ (A_0 *ᵥ w) = 0 := by
    have h1 : w ⬝ᵥ (A_0 *ᵥ w) = (A_0ᵀ *ᵥ w) ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have h2 : (A_0ᵀ *ᵥ w) ⬝ᵥ w = -((A_0 *ᵥ w) ⬝ᵥ w) := by
      rw [hA0, Matrix.neg_mulVec, neg_dotProduct]
    have hcomm : (A_0 *ᵥ w) ⬝ᵥ w = w ⬝ᵥ (A_0 *ᵥ w) := dotProduct_comm _ _
    linarith
  have hcross : w ⬝ᵥ a = a ⬝ᵥ w := dotProduct_comm w a
  rw [hquad, hcross]
  ring

/-- Positivity of `arrowSigma` when `A_0` is skew-symmetric, `rho ≠ 0`, and `0 < alpha`. -/
theorem arrowSigma_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A_0 : Matrix n n ℝ} (hA0 : A_0ᵀ = -A_0) (M_0 : Matrix n n ℝ) (a m : n → ℝ)
    {alpha rho : ℝ} (halpha : 0 < alpha) (hrho : rho ≠ 0) :
    0 < arrowSigma A_0 M_0 a m alpha rho := by
  rw [arrowSigma_eq hA0]
  positivity

/-- Congruence reduction `U_tᴴ * A_tC * U_t = arrowheadMatrix δ g σ` (eq. (20)). -/
theorem arrowTransform_reduces_to_arrowhead {n : Type*} [Fintype n] [DecidableEq n]
    {U_0 : Matrix n n ℂ} {A_0 M_0 : Matrix n n ℝ} {a m : n → ℝ} {alpha rho : ℝ}
    {δ : n → ℂ}
    (hU0 : U_0ᴴ * A_0.map Complex.ofReal * U_0 = Matrix.diagonal δ)
    (hA0 : A_0ᵀ = -A_0) :
    let U_t := arrowTransform U_0 M_0 m rho
    let A_tC := (Matrix.fromBlocks A_0 (Matrix.replicateCol Unit a)
      (-Matrix.replicateRow Unit a) (fun _ _ ↦ alpha)).map Complex.ofReal
    U_tᴴ * A_tC * U_t =
      arrowheadMatrix δ (arrowG U_0 A_0 M_0 a m rho)
        (arrowSigma A_0 M_0 a m alpha rho : ℂ) := by
  intro U_t A_tC
  ext x y
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · simp only [U_t, A_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, arrowTransform_inl_inl, arrowTransform_inr_inl,
      star_zero, zero_mul, add_zero, Matrix.map_apply, Matrix.fromBlocks, Matrix.of_apply,
      Sum.elim_inl, arrowheadMatrix_inl_inl]
    have h_entry :
        (U_0ᴴ * A_0.map Complex.ofReal * U_0) i j = Matrix.diagonal δ i j := by
      rw [hU0]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h_entry
  · simp only [U_t, A_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, arrowTransform_inl_inl, arrowTransform_inl_inr,
      arrowTransform_inr_inl, arrowTransform_inr_inr, star_zero, zero_mul, add_zero,
      Matrix.map_apply, Matrix.fromBlocks, Matrix.replicateCol, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, arrowheadMatrix_inl_inr, arrowG_def, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_add]
    have hinner :
        ∑ l : n, (A_0 k l : ℂ) * ((-rho * ∑ x, M_0⁻¹ l x * m x : ℝ) : ℂ) +
          (a k : ℂ) * (rho : ℂ) =
          (rho : ℂ) * ((a k - ∑ x, A_0 k x * ∑ x_1, M_0⁻¹ x x_1 * m x_1 : ℝ) : ℂ) := by
      have hreal :
          ∑ l : n, A_0 k l * (-rho * ∑ x, M_0⁻¹ l x * m x) + a k * rho =
            rho * (a k - ∑ l : n, A_0 k l * ∑ x, M_0⁻¹ l x * m x) := by
        rw [mul_sub, Finset.mul_sum]
        calc
          ∑ l : n, A_0 k l * (-rho * ∑ x, M_0⁻¹ l x * m x) + a k * rho
            = rho * a k + ∑ l : n, -(rho * (A_0 k l * ∑ x, M_0⁻¹ l x * m x)) := by
                rw [add_comm]
                congr 1
                · ring
                · exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = rho * a k - ∑ l : n, rho * (A_0 k l * ∑ x, M_0⁻¹ l x * m x) := by
                rw [Finset.sum_neg_distrib, sub_eq_add_neg]
      exact_mod_cast hreal
    rw [hinner]
    ring
  · simp only [U_t, A_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, arrowTransform_inl_inl, arrowTransform_inl_inr,
      arrowTransform_inr_inl, arrowTransform_inr_inr, mul_zero, add_zero, Matrix.map_apply,
      Matrix.fromBlocks, Matrix.replicateRow, Matrix.neg_apply, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, arrowheadMatrix_inr_inl, arrowG_def, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [starRingEnd_self_apply]
    have hinner :
        ∑ l : n, ((-rho * ∑ x, M_0⁻¹ l x * m x : ℝ) : ℂ) * (A_0 l k : ℂ) +
          (rho : ℂ) * (-(a k : ℂ)) =
          -((rho : ℂ) * ((a k - ∑ x, A_0 k x * ∑ x_1, M_0⁻¹ x x_1 * m x_1 : ℝ) : ℂ)) := by
      have hreal :
          ∑ l : n, (-rho * ∑ x, M_0⁻¹ l x * m x) * A_0 l k + rho * (-a k) =
            -(rho * (a k - ∑ l : n, A_0 k l * ∑ x, M_0⁻¹ l x * m x)) := by
        rw [mul_sub, Finset.mul_sum]
        calc
          ∑ l : n, (-rho * ∑ x, M_0⁻¹ l x * m x) * A_0 l k + rho * (-a k)
            = rho * ∑ l : n, (-A_0 l k) * (∑ x, M_0⁻¹ l x * m x) - rho * a k := by
                rw [Finset.mul_sum]
                congr 1
                · exact Finset.sum_congr rfl fun l _ ↦ by ring
                · ring
          _ = rho * ∑ l : n, A_0 k l * (∑ x, M_0⁻¹ l x * m x) - rho * a k := by
                congr 2
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                have hskew : A_0 l k = -A_0 k l := by
                  simpa using congr_fun (congr_fun hA0 k) l
                rw [hskew, neg_neg]
          _ = -(rho * a k - ∑ l : n, rho * (A_0 k l * ∑ x, M_0⁻¹ l x * m x)) := by
                rw [Finset.mul_sum]
                ring
      exact_mod_cast hreal
    rw [← Complex.ofReal_neg] at hinner
    rw [hinner]
    ring
  · simp only [U_t, A_tC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, arrowTransform_inl_inr, arrowTransform_inr_inr,
      Matrix.map_apply, Matrix.fromBlocks, Matrix.replicateCol, Matrix.replicateRow,
      Matrix.neg_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, arrowheadMatrix_inr_inr,
      Complex.star_def, Complex.conj_ofReal]
    rw [arrowSigma_eq hA0]
    have hreal :
        ∑ k : n, (∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * A_0 l k + rho * (-a k)) *
            (-rho * (M_0⁻¹ *ᵥ m) k) +
          (∑ l : n, (-rho * (M_0⁻¹ *ᵥ m) l) * a l + rho * alpha) * rho =
          rho ^ 2 * alpha := by
      set w := -(M_0⁻¹ *ᵥ m)
      have hw : ∀ i, -rho * (M_0⁻¹ *ᵥ m) i = rho * w i := fun i ↦ by
        simp [w]
      simp_rw [hw]
      have hquad : ∑ k : n, (∑ l : n, (rho * w l) * A_0 l k) * (rho * w k) = 0 := by
        have h1 :
            ∑ k : n, (∑ l : n, (rho * w l) * A_0 l k) * (rho * w k) =
              rho ^ 2 * ∑ k : n, ∑ l : n, A_0 l k * w l * w k := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        have h2 :
            ∑ k : n, ∑ l : n, A_0 l k * w l * w k =
              -(∑ k : n, ∑ l : n, A_0 l k * w l * w k) := by
          calc
            ∑ k : n, ∑ l : n, A_0 l k * w l * w k
              = ∑ l : n, ∑ k : n, A_0 l k * w l * w k := Finset.sum_comm
            _ = ∑ l : n, ∑ k : n, -(A_0 k l * w k * w l) := by
                refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                have hskew : A_0 l k = -A_0 k l := by
                  simpa using congr_fun (congr_fun hA0 k) l
                rw [hskew]
                ring
            _ = -(∑ k : n, ∑ l : n, A_0 l k * w l * w k) := by
                simp only [Finset.sum_neg_distrib]
        have h3 : ∑ k : n, ∑ l : n, A_0 l k * w l * w k = 0 := by linarith
        rw [h1, h3, mul_zero]
      have hlin :
          (∑ k : n, (rho * (-a k)) * (rho * w k)) +
            (∑ k : n, (rho * w k) * a k * rho) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        ring
      calc
        ∑ k : n, (∑ l : n, (rho * w l) * A_0 l k + rho * (-a k)) * (rho * w k) +
            (∑ l : n, (rho * w l) * a l + rho * alpha) * rho
          = (∑ k : n, (∑ l : n, (rho * w l) * A_0 l k) * (rho * w k)) +
              ((∑ k : n, (rho * (-a k)) * (rho * w k)) +
                (∑ k : n, (rho * w k) * a k * rho)) + rho * alpha * rho := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
              ring
        _ = rho ^ 2 * alpha := by
              rw [hquad, hlin]
              ring
    exact_mod_cast hreal

/-- Connection with `commutedTimeBlock`: under `U_t = arrowTransform U_0 M_0 m rho` and
`U_tilde_t = U_tᴴ`, each spatial eigenvalue block `commutedTimeBlock U_t U_tᴴ A_tC M_tC lam`
equals `arrowheadMatrix δ g σ + lam • 1`. -/
theorem commutedTimeBlock_arrowTransform {n : Type*} [Fintype n] [DecidableEq n]
    {U_0 : Matrix n n ℂ} {A_0 M_0 : Matrix n n ℝ} {a m : n → ℝ} {alpha mu rho : ℝ}
    {δ : n → ℂ} (lam : ℂ)
    (hU0_M : U_0ᴴ * M_0.map Complex.ofReal * U_0 = 1)
    (hU0_A : U_0ᴴ * A_0.map Complex.ofReal * U_0 = Matrix.diagonal δ)
    (hM0 : M_0.PosDef) (hA0 : A_0ᵀ = -A_0)
    (hrho : rho ^ 2 * (mu - m ⬝ᵥ (M_0⁻¹ *ᵥ m)) = 1) :
    let U_t := arrowTransform U_0 M_0 m rho
    let M_tC := (Matrix.fromBlocks M_0 (Matrix.replicateCol Unit m)
      (Matrix.replicateRow Unit m) (fun _ _ ↦ mu)).map Complex.ofReal
    let A_tC := (Matrix.fromBlocks A_0 (Matrix.replicateCol Unit a)
      (-Matrix.replicateRow Unit a) (fun _ _ ↦ alpha)).map Complex.ofReal
    commutedTimeBlock U_t U_tᴴ A_tC M_tC lam =
      arrowheadMatrix δ (arrowG U_0 A_0 M_0 a m rho)
        (arrowSigma A_0 M_0 a m alpha rho : ℂ) + lam • 1 := by
  intro U_t M_tC A_tC
  rw [commutedTimeBlock_def,
    arrowTransform_reduces_to_arrowhead hU0_A hA0,
    arrowTransform_orthonormal hU0_M hM0 hrho]

/-! ### Arrowhead LU factorization, Schur complement nonvanishing, and parallel solve -/

/-- Schur complement `s(λ) = (σ + λ) + ∑_j g_j^* (δ_j + λ)^{-1} g_j` of the shifted arrowhead
block `Δ_t + λ I` (eq. (21)). -/
noncomputable def arrowSchur {n : Type*} [Fintype n] (δ g : n → ℂ) (σ lam : ℂ) : ℂ :=
  (σ + lam) + ∑ j, star (g j) * (δ j + lam)⁻¹ * g j

/-- Definitional unfolding of `arrowSchur`. -/
theorem arrowSchur_def {n : Type*} [Fintype n] (δ g : n → ℂ) (σ lam : ℂ) :
    arrowSchur δ g σ lam = (σ + lam) + ∑ j, star (g j) * (δ j + lam)⁻¹ * g j :=
  rfl

/-- Unit lower-triangular factor `L(λ)` in the arrowhead LU factorization (eq. (21)). -/
noncomputable def arrowL {n : Type*} [DecidableEq n] (δ g : n → ℂ) (lam : ℂ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks 1 0
    (Matrix.replicateRow Unit fun j ↦ -(star (g j) / (δ j + lam)))
    1

/-- Definitional unfolding of `arrowL`. -/
theorem arrowL_def {n : Type*} [DecidableEq n] (δ g : n → ℂ) (lam : ℂ) :
    arrowL δ g lam =
      Matrix.fromBlocks 1 0
        (Matrix.replicateRow Unit fun j ↦ -(star (g j) / (δ j + lam)))
        1 :=
  rfl

/-- Upper-triangular factor `U(λ)` in the arrowhead LU factorization (eq. (21)). -/
noncomputable def arrowU {n : Type*} [Fintype n] [DecidableEq n] (δ g : n → ℂ) (σ lam : ℂ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal fun j ↦ δ j + lam)
    (Matrix.replicateCol Unit g)
    0
    (Matrix.of fun _ _ ↦ arrowSchur δ g σ lam)

/-- Definitional unfolding of `arrowU`. -/
theorem arrowU_def {n : Type*} [Fintype n] [DecidableEq n] (δ g : n → ℂ) (σ lam : ℂ) :
    arrowU δ g σ lam =
      Matrix.fromBlocks (Matrix.diagonal fun j ↦ δ j + lam)
        (Matrix.replicateCol Unit g)
        0
        (Matrix.of fun _ _ ↦ arrowSchur δ g σ lam) :=
  rfl

/-- Exact arrowhead LU factorization
`arrowheadMatrix δ g σ + lam • 1 = arrowL δ g lam * arrowU δ g σ lam` (eq. (21)). -/
theorem arrowhead_add_smul_eq_LU {n : Type*} [Fintype n] [DecidableEq n]
    (δ g : n → ℂ) (σ lam : ℂ) (hdiag : ∀ j, δ j + lam ≠ 0) :
    arrowheadMatrix δ g σ + lam • 1 = arrowL δ g lam * arrowU δ g σ lam := by
  rw [arrowL_def, arrowU_def, Matrix.fromBlocks_multiply]
  ext x y
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · simp only [arrowheadMatrix, Matrix.add_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, smul_eq_mul,
      Matrix.mul_zero, add_zero, Matrix.one_mul]
    split_ifs with hij
    · subst hij; simp
    · simp
  · simp [arrowheadMatrix]
  · simp [arrowheadMatrix, Matrix.mul_apply, Matrix.diagonal_apply, div_mul_cancel₀ _ (hdiag j)]
  · simp only [arrowheadMatrix, arrowSchur_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
      div_eq_mul_inv, neg_mul, Matrix.of_apply]
    rw [Finset.sum_neg_distrib]
    ring

/-- Strict positivity of `(arrowSchur δ g σ lam).re` when `0 < σ.re`, `∀ j, (δ j).re = 0`, and
`0 ≤ lam.re`. -/
theorem arrowSchur_re_pos {n : Type*} [Fintype n] {δ g : n → ℂ} {σ lam : ℂ}
    (hσ : 0 < σ.re) (hδ : ∀ j, (δ j).re = 0) (hlam : 0 ≤ lam.re) :
    0 < (arrowSchur δ g σ lam).re := by
  rw [arrowSchur_def, Complex.add_re, Complex.add_re, Complex.re_sum]
  have hsum : 0 ≤ ∑ j : n, (star (g j) * (δ j + lam)⁻¹ * g j).re := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hmul : star (g j) * (δ j + lam)⁻¹ * g j =
        (Complex.normSq (g j) : ℂ) * (δ j + lam)⁻¹ := by
      have hnorm : star (g j) * g j = (Complex.normSq (g j) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      calc
        star (g j) * (δ j + lam)⁻¹ * g j = (star (g j) * g j) * (δ j + lam)⁻¹ := by ring
        _ = (Complex.normSq (g j) : ℂ) * (δ j + lam)⁻¹ := by rw [hnorm]
    rw [hmul, Complex.re_ofReal_mul, Complex.inv_re, Complex.add_re, hδ j, zero_add]
    exact mul_nonneg (Complex.normSq_nonneg _)
      (div_nonneg hlam (Complex.normSq_nonneg _))
  linarith

/-- Nonvanishing of `arrowSchur δ g σ lam` when `0 < σ.re`, `∀ j, (δ j).re = 0`, and
`0 ≤ lam.re`. -/
theorem arrowSchur_ne_zero {n : Type*} [Fintype n] {δ g : n → ℂ} {σ lam : ℂ}
    (hσ : 0 < σ.re) (hδ : ∀ j, (δ j).re = 0) (hlam : 0 ≤ lam.re) :
    arrowSchur δ g σ lam ≠ 0 := by
  intro h0
  have hpos := arrowSchur_re_pos (g := g) hσ hδ hlam
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility of the unit lower-triangular factor `arrowL δ g lam`. -/
theorem isUnit_arrowL {n : Type*} [Fintype n] [DecidableEq n] (δ g : n → ℂ) (lam : ℂ) :
    IsUnit (arrowL δ g lam) := by
  let Linv : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
    Matrix.fromBlocks 1 0 (Matrix.replicateRow Unit fun j ↦ star (g j) / (δ j + lam)) 1
  have h1 : arrowL δ g lam * Linv = 1 := by
    rw [arrowL_def, Matrix.fromBlocks_multiply]
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.one_apply]
  have h2 : Linv * arrowL δ g lam = 1 := by
    rw [arrowL_def, Matrix.fromBlocks_multiply]
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;> simp [Matrix.one_apply]
  exact ⟨⟨arrowL δ g lam, Linv, h1, h2⟩, rfl⟩

/-- Invertibility of the upper-triangular factor `arrowU δ g σ lam` when `∀ j, δ j + lam ≠ 0` and
`arrowSchur δ g σ lam ≠ 0`. -/
theorem isUnit_arrowU {n : Type*} [Fintype n] [DecidableEq n]
    {δ g : n → ℂ} {σ lam : ℂ}
    (hdiag : ∀ j, δ j + lam ≠ 0) (hs : arrowSchur δ g σ lam ≠ 0) :
    IsUnit (arrowU δ g σ lam) := by
  let Uinv : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
    Matrix.fromBlocks (Matrix.diagonal fun j ↦ (δ j + lam)⁻¹)
      (Matrix.replicateCol Unit fun j ↦ -((δ j + lam)⁻¹ * g j * (arrowSchur δ g σ lam)⁻¹))
      0
      (Matrix.of fun _ _ ↦ (arrowSchur δ g σ lam)⁻¹)
  have hD1 : Matrix.diagonal (fun j ↦ δ j + lam) * Matrix.diagonal (fun j ↦ (δ j + lam)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact mul_inv_cancel₀ (hdiag j)
  have hD2 : Matrix.diagonal (fun j ↦ (δ j + lam)⁻¹) * Matrix.diagonal (fun j ↦ δ j + lam) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact inv_mul_cancel₀ (hdiag j)
  have h1 : arrowU δ g σ lam * Uinv = 1 := by
    rw [arrowU_def, Matrix.fromBlocks_multiply]
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · simp [hD1, Matrix.one_apply]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_neg_distrib,
        Matrix.replicateCol_apply, Matrix.of_apply, Fintype.sum_unique,
        Matrix.one_apply, reduceCtorEq, mul_neg]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← mul_assoc (δ i + lam), ← mul_assoc (δ i + lam), mul_inv_cancel₀ (hdiag i),
        one_mul, neg_add_cancel]
    · simp
    · simp [Matrix.mul_apply, Matrix.of_apply, mul_inv_cancel₀ hs]
  have h2 : Uinv * arrowU δ g σ lam = 1 := by
    rw [arrowU_def, Matrix.fromBlocks_multiply]
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · simp [hD2, Matrix.one_apply]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, inv_mul_cancel_right₀ hs]
    · simp
    · simp [Matrix.mul_apply, Matrix.of_apply, inv_mul_cancel₀ hs]
  exact ⟨⟨arrowU δ g σ lam, Uinv, h1, h2⟩, rfl⟩

/-- Invertibility of the shifted arrowhead matrix `arrowheadMatrix δ g σ + lam • 1` when
`∀ j, δ j + lam ≠ 0` and `arrowSchur δ g σ lam ≠ 0`. -/
theorem isUnit_arrowhead_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {δ g : n → ℂ} {σ lam : ℂ}
    (hdiag : ∀ j, δ j + lam ≠ 0) (hs : arrowSchur δ g σ lam ≠ 0) :
    IsUnit (arrowheadMatrix δ g σ + lam • 1) := by
  rw [arrowhead_add_smul_eq_LU δ g σ lam hdiag]
  exact (isUnit_arrowL δ g lam).mul (isUnit_arrowU hdiag hs)

/-- Invertibility of `arrowheadMatrix δ g σ + lam • 1` under the spectral positivity conditions
`0 < σ.re`, `∀ j, (δ j).re = 0`, and `0 < lam.re` (covering spatial Laplacian eigenvalues). -/
theorem isUnit_arrowhead_add_smul_of_re_pos {n : Type*} [Fintype n] [DecidableEq n]
    {δ g : n → ℂ} {σ lam : ℂ}
    (hσ : 0 < σ.re) (hδ : ∀ j, (δ j).re = 0) (hlam : 0 < lam.re) :
    IsUnit (arrowheadMatrix δ g σ + lam • 1) := by
  have hdiag : ∀ j, δ j + lam ≠ 0 := by
    intro j h0
    have hre : (δ j + lam).re = 0 := by rw [h0, Complex.zero_re]
    rw [Complex.add_re, hδ j, zero_add] at hre
    linarith
  exact isUnit_arrowhead_add_smul hdiag (arrowSchur_ne_zero hσ hδ hlam.le)

/-- Parallelizable forward substitution solving `arrowL δ g lam *ᵥ w = y`: all interior entries
`w (Sum.inl i) = y (Sum.inl i)` are trivial and the last entry accumulates the inner product. -/
noncomputable def arrowForwardSolve {n : Type*} [Fintype n] (δ g : n → ℂ) (lam : ℂ)
    (y : n ⊕ Unit → ℂ) : n ⊕ Unit → ℂ :=
  Sum.elim (fun i ↦ y (Sum.inl i))
    (fun _ ↦ y (Sum.inr ()) + ∑ j, (star (g j) / (δ j + lam)) * y (Sum.inl j))

/-- Parallelizable backward substitution solving `arrowU δ g σ lam *ᵥ z = w`: first the last
entry `z_last = s(λ)⁻¹ * w_last` is computed, then all `n` interior entries
`z_i = (δ_i + λ)⁻¹ * (w_i - g_i * z_last)` are computed concurrently. -/
noncomputable def arrowBackwardSolve {n : Type*} [Fintype n] (δ g : n → ℂ) (σ lam : ℂ)
    (w : n ⊕ Unit → ℂ) : n ⊕ Unit → ℂ :=
  let z_last := (arrowSchur δ g σ lam)⁻¹ * w (Sum.inr ())
  Sum.elim (fun i ↦ (δ i + lam)⁻¹ * (w (Sum.inl i) - g i * z_last)) (fun _ ↦ z_last)

/-- Combined two-stage arrowhead linear solver `arrowBackwardSolve ∘ arrowForwardSolve`. -/
noncomputable def arrowheadSolve {n : Type*} [Fintype n] (δ g : n → ℂ) (σ lam : ℂ)
    (y : n ⊕ Unit → ℂ) : n ⊕ Unit → ℂ :=
  arrowBackwardSolve δ g σ lam (arrowForwardSolve δ g lam y)

/-- Exactness of the explicit parallelizable forward and backward arrowhead substitution:
`arrowL *ᵥ w = y`, `arrowU *ᵥ z = w`, `(arrowheadMatrix δ g σ + lam • 1) *ᵥ z = y`, and
`z = (arrowheadMatrix δ g σ + lam • 1)⁻¹ *ᵥ y`. -/
theorem arrowhead_solve_spec {n : Type*} [Fintype n] [DecidableEq n]
    {δ g : n → ℂ} {σ lam : ℂ}
    (hdiag : ∀ j, δ j + lam ≠ 0) (hs : arrowSchur δ g σ lam ≠ 0)
    (y : n ⊕ Unit → ℂ) :
    let w := arrowForwardSolve δ g lam y
    let z := arrowheadSolve δ g σ lam y
    arrowL δ g lam *ᵥ w = y ∧
      arrowU δ g σ lam *ᵥ z = w ∧
      (arrowheadMatrix δ g σ + lam • 1) *ᵥ z = y ∧
      z = (arrowheadMatrix δ g σ + lam • 1)⁻¹ *ᵥ y := by
  intro w z
  have hw : arrowL δ g lam *ᵥ w = y := by
    ext x
    rcases x with i | u
    · simp [arrowL, arrowForwardSolve, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply]
    · cases u
      simp [arrowL, arrowForwardSolve, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Finset.sum_neg_distrib]
  have hz : arrowU δ g σ lam *ᵥ z = w := by
    ext x
    rcases x with i | u
    · simp only [arrowU, arrowBackwardSolve, arrowheadSolve, z, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, Sum.elim_inl,
        Sum.elim_inr]
      have hdiag_sum :
          ∑ j : n, Matrix.diagonal (fun k ↦ δ k + lam) i j *
            ((δ j + lam)⁻¹ * (w (Sum.inl j) - g j * ((arrowSchur δ g σ lam)⁻¹ * w (Sum.inr ())))) =
            w (Sum.inl i) - g i * ((arrowSchur δ g σ lam)⁻¹ * w (Sum.inr ())) := by
        rw [Finset.sum_eq_single i]
        · simp [mul_inv_cancel_left₀ (hdiag i)]
        · intro j _ hji
          simp [hji.symm]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i))
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.replicateCol_apply] at hdiag_sum ⊢
      rw [hdiag_sum]
      ring
    · cases u
      simp [arrowU, arrowBackwardSolve, arrowheadSolve, z, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, mul_inv_cancel_left₀ hs]
      rfl
  have hsolve : (arrowheadMatrix δ g σ + lam • 1) *ᵥ z = y := by
    rw [arrowhead_add_smul_eq_LU δ g σ lam hdiag, ← Matrix.mulVec_mulVec, hz, hw]
  have hunit : IsUnit (arrowheadMatrix δ g σ + lam • 1) := isUnit_arrowhead_add_smul hdiag hs
  have hdet : IsUnit (arrowheadMatrix δ g σ + lam • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨hw, hz, hsolve, ?_⟩
  calc
    z = (1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) *ᵥ z := by rw [Matrix.one_mulVec]
    _ = ((arrowheadMatrix δ g σ + lam • 1)⁻¹ * (arrowheadMatrix δ g σ + lam • 1)) *ᵥ z := by
          rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (arrowheadMatrix δ g σ + lam • 1)⁻¹ *ᵥ ((arrowheadMatrix δ g σ + lam • 1) *ᵥ z) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (arrowheadMatrix δ g σ + lam • 1)⁻¹ *ᵥ y := by rw [hsolve]

end Papers.arxiv_2403_07875
