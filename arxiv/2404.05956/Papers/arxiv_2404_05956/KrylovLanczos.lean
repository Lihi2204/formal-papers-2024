module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian
   perspective", arXiv:2404.05956, https://arxiv.org/abs/2404.05956v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Computationally Efficient Krylov, Lanczos, and QR Pseudoinverse Algorithms

Formalization of Section 5 of D. Calvetti and E. Somersalo,
"Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective"
(`arXiv:2404.05956`), proved under standard Lean axioms:

1. **Wiener–Tikhonov duality and augmented least squares (`Lemma 5.1`, Section 5.1,
   lines 433–468)**: positive definiteness and invertibility of `A_θ * A_θᵀ + 1` and
   `A_θᵀ * A_θ + 1`, exact duality `(A_θ * A_θᵀ + 1) *ᵥ ζ = b →`
   `(A_θᵀ * A_θ + 1) *ᵥ (A_θᵀ *ᵥ ζ) = A_θᵀ *ᵥ b`, and block least-squares equivalence
   `‖[A_θ; I] ξ - [b; 0]‖₂² = ‖b - A_θ ξ‖₂² + ‖ξ‖₂²` (`Eq. (14)`).
2. **Krylov subspaces and Conjugate Gradient energy optimality (Section 5.2, lines 480–486)**:
   bridge between `K_k(M, c)` and `Module.End.krylovSubspace`, quadratic energy norm
   `‖v‖_M² = vᵀ M v`, and energy-norm optimality of the `k`-th CG iterate (`x₀ = 0`).
3. **Symmetric Lanczos tridiagonalization (Section 5.2, lines 511–574)**: constructive three-term
   recurrence producing orthonormal vectors `v_j`, symmetric tridiagonal `T_ℓ = Matrix.tridiag ...`,
   rectangular `T_{ℓ+1,ℓ}`, fundamental relation `M * V_ℓ = V_{ℓ+1} * T_{ℓ+1,ℓ}` (`Eq. (18)`),
   breakdown eigenvalue inclusion (`γ_ℓ = 0`), subspace residual splitting and Krylov least-squares
   reduction (`Eqs. (19)–(20)`), finite termination in `≤ Fintype.card m` steps,
   and shift invariance under `M ↦ M + μ • 1`.
4. **Golub–Kahan–Lanczos bidiagonalization and Cholesky factorization (Section 5.2,
   lines 582–635)**: coupled recurrence producing bi-orthonormal `U_ℓ`, `V_ℓ` and lower bidiagonal
   `C_ℓ`, identities `A * U_ℓ = V_ℓ * C_ℓ + σ_{ℓ+1} v_{ℓ+1} e_ℓᵀ` and `Aᵀ * V_ℓ = U_ℓ * C_ℓᵀ`,
   normal-equation tridiagonalization `(A * Aᵀ) * V_ℓ = V_ℓ * (C_ℓ * C_ℓᵀ) + ...` (`Eq. (21)`),
   and exact Galerkin residual norm formula
   `‖b - (A * Aᵀ + 1) *ᵥ (V_ℓ *ᵥ z)‖₂ = σ_{ℓ+1} * ρ_ℓ * |z_last|`.
5. **Lean QR pseudoinverse and implicit normal-equation solves (Section 5.3, lines 641–663)**:
   closed-form Moore–Penrose inverse `L_θ.pinv = R_θ⁻¹ * Q_θᵀ` from `L_θ = Q_θ * R_θ`, and
   implicit normal-equation formulas for `L_θ.pinv *ᵥ ξ` and `(L_θ.pinv)ᵀ *ᵥ y`.

## Main declarations

- Section 5.1: `posDef_mul_transpose_add_one`, `posDef_transpose_mul_add_one`,
  `isUnit_mul_transpose_add_one`, `isUnit_transpose_mul_add_one`, `lemma_tikWien`,
  `tikhonovMatrix_one_eq_transpose_mul_inv`, `augmentedLeastSquaresObj`,
  `augmentedLeastSquaresObj_eq_add`, `isMinOn_augmentedLeastSquaresObj_iff`.
- Section 5.2 (Krylov/CG): `krylovSubspace_eq_span_pow_mulVec`, `energyNorm_sq_eq_dotProduct`,
  `cgIterate_zero_isLeast_energyNorm`, `cgIterate_zero_isLeast_residualPoly`.
- Section 5.2 (Lanczos): `LanczosState`, `lanczosStep`, `lanczosState`, `lanczosVec`,
  `lanczosAlpha`, `lanczosGamma`, `lanczosBasis`, `lanczosTridiag`, `lanczosRectTridiag`,
  `rectId`, `lanczosVec_orthonormal`, `span_lanczosVec_eq_krylovSubspace`,
  `mul_lanczosBasis_eq_lanczosBasis_mul_lanczosRectTridiag`, `mul_lanczosBasis_eq_add_rankOne`,
  `hasEigenvalue_of_lanczosGamma_eq_zero`, `vecL2NormSq_lanczos_residual_split`,
  `isMinOn_lanczos_krylov_iff`, `exists_lanczosGamma_eq_zero_le_card`, `lanczosVec_add_smul_one`,
  `lanczosGamma_add_smul_one`, `lanczosAlpha_add_smul_one`.
- Section 5.2 (Golub–Kahan–Lanczos): `GKLState`, `gklStep`, `gklState`, `gklV`, `gklU`,
  `gklSigma`, `gklRho`, `gklBasisV`, `gklBasisU`, `gklBidiag`, `gkl_orthonormal`, `gkl_mul_U`,
  `gkl_transpose_mul_V`, `gkl_mul_transpose_mul_V`, `gkl_residual_norm_eq`.
- Section 5.3: `pinv_eq_inv_mul_transpose_of_qr`, `isUnit_transpose_mul_self_of_mulVec_injective`,
  `pinv_mulVec_iff_normal_eq`, `transpose_pinv_mulVec_eq_mulVec_of_normal_eq`.

## Formalization Notes

- **Section 5.2 printed Golub–Kahan–Lanczos residual formula (`Napoli_2024_Article_4.tex`,
  lines 630–633)**: The text states that the last subdiagonal entry of the Lanczos tridiagonal
  matrix `\sigma_\ell` equals `\|b - (A A^T + I_m) V_\ell y^{(\ell)}\|_2`. By `Eq. (21)`
  (line 625), the last subdiagonal entry of the Lanczos tridiagonal matrix for `M = A A^T` is
  `\gamma_\ell = \sigma_{\ell+1} \rho_\ell` (not `\sigma_\ell`), and for the Galerkin solve
  `(C_\ell C_\ell^T + I_\ell) z = \|b\|_2 e_1` (using `V_\ell z` rather than `V_\ell y^{(\ell)}`),
  the exact residual norm is `\|b - (A A^T + I_m) V_\ell z\|_2 = \sigma_{\ell+1} \rho_\ell |z_\ell|`
  (`gkl_residual_norm_eq`), rather than `\sigma_\ell`, `\sigma_{\ell+1}`, or
  `\sigma_{\ell+1} \rho_\ell` (scaling `b` scales `\|r_\ell\|_2` and `|z_\ell|` linearly while
  leaving `\sigma_{\ell+1}` for `\ell \ge 1` and `\rho_\ell` invariant). Witnessed by
  `gkl_residual_norm_printed_counterexample` in `ComputedExamples.lean` at `A = !![1, 1; 0, 1]`,
  `b = ![10, 0]`, `\ell = 1`, where `\|r_1\|_2 = 10 / 3` whereas `\sigma_1 = 10`,
  `\sigma_2 = 1 / \sqrt{2}`, and `\sigma_2 \rho_1 = 1`.
- **Section 5.2 printed Lanczos bidiagonalization algorithm and `C_\ell` indexing
  (`Napoli_2024_Article_4.tex`, lines 588–613)**: Step 2 initializes `v_1, u_1, \sigma_1, \rho_1`,
  yet step 3 starts the loop at `j = 1` (referencing `u_{j-1}, \rho_{j-1}, v_{j-1}`) instead of
  `j = 2`; step 3(b) writes `\sigma_j = \|\tilde{u}_j\|, u_j = \tilde{u}_j / \sigma_j` instead of
  defining `\rho_j`; and line 612 prints the `\ell \times \ell` lower bidiagonal matrix `C_\ell`
  with subdiagonal `\sigma_1, \dots, \sigma_\ell` (and `\rho_{\ell-1}` aligned with
  `\sigma_{\ell-1}`) instead of the `\ell - 1` subdiagonal entries `\sigma_2, \dots, \sigma_\ell`.
  `gklStep`, `gklState`, and `gklBidiag` implement the corrected recurrence and lower bidiagonal
  matrix using 0-based Lean indices (`gklSigma A b 0 = \|b\|_2` for `\sigma_1`,
  `gklSigma A b (j + 1)` for `\sigma_{j+2}`, and `gklRho A b j` for `\rho_{j+1}`).
-/

public section

namespace Papers.arxiv_2404_05956

open PaperLib Polynomial
open scoped Matrix InnerProductSpace

/-! ### Internal Euclidean Vector Helpers -/

section VecHelpers

private lemma dotProduct_mulVec_symm {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) (u v : m → ℝ) : dotProduct u (M *ᵥ v) = dotProduct (M *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct (Aᵀ *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
private lemma vecL2NormSq_mulVec_of_transpose_mul_self {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] {V : Matrix m k ℝ} (hV : Vᵀ * V = 1) (z : k → ℝ) :
    Matrix.vecL2NormSq (V *ᵥ z) = Matrix.vecL2NormSq z := by
  rw [Matrix.vecL2NormSq_eq_dotProduct, dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    hV, Matrix.one_mulVec, ← Matrix.vecL2NormSq_eq_dotProduct]
private lemma vecL2NormSq_add_orth {m : Type*} [Fintype m] {u v : m → ℝ}
    (huv : dotProduct u v = 0) :
    Matrix.vecL2NormSq (u + v) = Matrix.vecL2NormSq u + Matrix.vecL2NormSq v := by
  rw [Matrix.vecL2NormSq_add, huv, mul_zero, add_zero]
private lemma sq_sqrt_vecL2NormSq {m : Type*} [Fintype m] (v : m → ℝ) :
    (Real.sqrt (Matrix.vecL2NormSq v)) ^ 2 = Matrix.vecL2NormSq v :=
  Real.sq_sqrt (Matrix.vecL2NormSq_nonneg v)
private lemma sqrt_vecL2NormSq_eq_zero_iff {m : Type*} [Fintype m] {v : m → ℝ} :
    Real.sqrt (Matrix.vecL2NormSq v) = 0 ↔ v = 0 := by
  rw [Real.sqrt_eq_zero (Matrix.vecL2NormSq_nonneg v), Matrix.vecL2NormSq_eq_zero_iff]
private lemma sqrt_vecL2NormSq_smul {m : Type*} [Fintype m] (c : ℝ) (v : m → ℝ) :
    Real.sqrt (Matrix.vecL2NormSq (c • v)) = |c| * Real.sqrt (Matrix.vecL2NormSq v) := by
  rw [Matrix.vecL2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm_unit_vec_eq_one {m : Type*} [Fintype m] {w : m → ℝ} (hw : w ≠ 0) :
    let γ := Real.sqrt (Matrix.vecL2NormSq w)
    γ ≠ 0 ∧ γ • (γ⁻¹ • w) = w ∧ dotProduct (γ⁻¹ • w) (γ⁻¹ • w) = 1 ∧
      Matrix.vecL2NormSq (γ⁻¹ • w) = 1 := by
  intro γ
  have hγ : γ ≠ 0 := mt sqrt_vecL2NormSq_eq_zero_iff.mp hw
  have hnorm : Matrix.vecL2NormSq (γ⁻¹ • w) = 1 := by
    rw [Matrix.vecL2NormSq_smul, inv_pow, sq_sqrt_vecL2NormSq,
      inv_mul_cancel₀ (Matrix.vecL2NormSq_eq_zero_iff.not.mpr hw)]
  exact ⟨hγ, by rw [smul_smul, mul_inv_cancel₀ hγ, one_smul],
    by rw [← Matrix.vecL2NormSq_eq_dotProduct, hnorm], hnorm⟩

private lemma scale_norm_self {m : Type*} [Fintype m] (w : m → ℝ) :
    let γ := Real.sqrt (Matrix.vecL2NormSq w)
    γ • (if γ = 0 then (0 : m → ℝ) else γ⁻¹ • w) = w := by
  intro γ
  by_cases hw : w = 0
  · subst hw; simp [γ]
  · obtain ⟨hγ, hsmul, -, -⟩ := norm_unit_vec_eq_one hw
    dsimp only [γ] at hγ ⊢; rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hγ]

private lemma vecMulVec_mulVec_apply {m k : Type*} [Fintype k] (v : m → ℝ) (e z : k → ℝ) :
    Matrix.vecMulVec v e *ᵥ z = dotProduct e z • v := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecMulVec_mul_transpose {m k : Type*} [Fintype k]
    (v : m → ℝ) (e : k → ℝ) (C : Matrix k k ℝ) :
    Matrix.vecMulVec v e * Cᵀ = Matrix.vecMulVec v (C *ᵥ e) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma orthog_succ_step {m : Type*} [Fintype m] {v : ℕ → m → ℝ} {k : ℕ}
    (horth : ∀ i j, i ≤ k → j ≤ k → i ≠ j → dotProduct (v i) (v j) = 0)
    (hnext : ∀ i ≤ k, dotProduct (v i) (v (k + 1)) = 0) :
    ∀ i j, i ≤ k + 1 → j ≤ k + 1 → i ≠ j → dotProduct (v i) (v j) = 0 := by
  intro i j hi hj hij
  rcases eq_or_lt_of_le hi with rfl | _
  · rw [dotProduct_comm]; exact hnext j (by omega)
  · rcases eq_or_lt_of_le hj with rfl | _
    · exact hnext i (by omega)
    · exact horth i j (by omega) (by omega) hij

private lemma transpose_mul_basis_eq_one {m : Type*} [Fintype m] (v : ℕ → m → ℝ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hnorm : ∀ i ≤ ℓ - 1, dotProduct (v i) (v i) = 1)
    (horth : ∀ i j, i ≤ ℓ - 1 → j ≤ ℓ - 1 → i ≠ j → dotProduct (v i) (v j) = 0) :
    (Matrix.of fun i (j : Fin ℓ) ↦ v j.1 i)ᵀ * (Matrix.of fun i (j : Fin ℓ) ↦ v j.1 i) = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hnorm i.1 (by omega)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact horth i.1 j.1 (by omega) (by omega) (Fin.val_ne_of_ne hij)

private lemma unit_of_norm_ne_zero {m : Type*} [Fintype m] {w : m → ℝ}
    (hγ : Real.sqrt (Matrix.vecL2NormSq w) ≠ 0) :
    let γ := Real.sqrt (Matrix.vecL2NormSq w)
    Matrix.vecL2NormSq (if γ = 0 then 0 else γ⁻¹ • w) = 1 ∧
      dotProduct (if γ = 0 then 0 else γ⁻¹ • w) (if γ = 0 then 0 else γ⁻¹ • w) = 1 := by
  intro γ; have hw : w ≠ 0 := fun h0 ↦ hγ (by simp [h0])
  obtain ⟨-, -, hdot, hsq⟩ := norm_unit_vec_eq_one hw
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hγ]; exact ⟨hsq, hdot⟩

end VecHelpers

/-! ### 1. Wiener–Tikhonov Duality and Augmented Least Squares (Section 5.1) -/

section Section51WienerTikhonov

/-- Unconditional positive definiteness of `A_θ * A_θᵀ + 1` (`Eq. (15)`). -/
theorem posDef_mul_transpose_add_one {m n : Type*} [Finite m] [DecidableEq m] [Fintype n]
    (A_θ : Matrix m n ℝ) : (A_θ * A_θᵀ + 1).PosDef := by
  let _ := Fintype.ofFinite m
  have h := Matrix.posDef_self_mul_conjTranspose_add_smul_one A_θ zero_lt_one
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul] at h

/-- Unconditional positive definiteness of `A_θᵀ * A_θ + 1` (`Eq. (16)`). -/
theorem posDef_transpose_mul_add_one {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (A_θ : Matrix m n ℝ) : (A_θᵀ * A_θ + 1).PosDef := by
  let _ := Fintype.ofFinite n
  have h := Matrix.posDef_conjTranspose_mul_self_add_smul_one A_θ zero_lt_one
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul] at h

/-- Invertibility (`IsUnit`) of the Wiener system matrix `A_θ * A_θᵀ + 1`. -/
theorem isUnit_mul_transpose_add_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A_θ : Matrix m n ℝ) : IsUnit (A_θ * A_θᵀ + 1) := (posDef_mul_transpose_add_one A_θ).isUnit

/-- Invertibility (`IsUnit`) of the Tikhonov normal matrix `A_θᵀ * A_θ + 1`. -/
theorem isUnit_transpose_mul_add_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_θ : Matrix m n ℝ) : IsUnit (A_θᵀ * A_θ + 1) := (posDef_transpose_mul_add_one A_θ).isUnit

/-- **Lemma 5.1**: if `(A_θ * A_θᵀ + 1) *ᵥ ζ = b` (`Eq. (15)`), then
`ξ = A_θᵀ *ᵥ ζ` is the unique solution of `(A_θᵀ * A_θ + 1) *ᵥ ξ = A_θᵀ *ᵥ b` (`Eq. (16)`),
valid for arbitrary finite index sets `m, n` (including `m < n`). -/
theorem lemma_tikWien {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A_θ : Matrix m n ℝ) (b ζ : m → ℝ) (hζ : (A_θ * A_θᵀ + 1) *ᵥ ζ = b) :
    (A_θᵀ * A_θ + 1) *ᵥ (A_θᵀ *ᵥ ζ) = A_θᵀ *ᵥ b ∧
      ∃! ξ : n → ℝ, (A_θᵀ * A_θ + 1) *ᵥ ξ = A_θᵀ *ᵥ b := by
  have hsol : (A_θᵀ * A_θ + 1) *ᵥ (A_θᵀ *ᵥ ζ) = A_θᵀ *ᵥ b := by
    calc (A_θᵀ * A_θ + 1) *ᵥ (A_θᵀ *ᵥ ζ)
        = (A_θᵀ * (A_θ * A_θᵀ + 1)) *ᵥ ζ := by
            rw [Matrix.mulVec_mulVec]; simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = A_θᵀ *ᵥ b := by rw [← Matrix.mulVec_mulVec, hζ]
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_transpose_mul_add_one A_θ)
  exact ⟨hsol, ⟨A_θᵀ *ᵥ ζ, hsol, fun ξ hξ ↦ hinj (hξ.trans hsol.symm)⟩⟩

/-- Push-through identity `A_θ.tikhonovMatrix 1 = A_θᵀ * (A_θ * A_θᵀ + 1)⁻¹`. -/
theorem tikhonovMatrix_one_eq_transpose_mul_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A_θ : Matrix m n ℝ) :
    A_θ.tikhonovMatrix 1 = A_θᵀ * (A_θ * A_θᵀ + 1)⁻¹ := by
  have h := Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv A_θ zero_lt_one
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul] at h

/-- Augmented block least-squares objective `‖[A_θ; I] ξ - [b; 0]‖₂²` from `Eq. (14)`. -/
@[expose] noncomputable def augmentedLeastSquaresObj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A_θ : Matrix m n ℝ) (b : m → ℝ) (ξ : n → ℝ) : ℝ :=
  Matrix.vecL2NormSq (Matrix.fromRows A_θ (1 : Matrix n n ℝ) *ᵥ ξ - Sum.elim b (0 : n → ℝ))

/-- Definitional expansion of `augmentedLeastSquaresObj`. -/
theorem augmentedLeastSquaresObj_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_θ : Matrix m n ℝ) (b : m → ℝ) (ξ : n → ℝ) :
    augmentedLeastSquaresObj A_θ b ξ =
      Matrix.vecL2NormSq (Matrix.fromRows A_θ (1 : Matrix n n ℝ) *ᵥ ξ - Sum.elim b (0 : n → ℝ)) :=
  rfl

/-- Exact decomposition `‖[A_θ; I] ξ - [b; 0]‖₂² = ‖b - A_θ ξ‖₂² + ‖ξ‖₂²` (`Eq. (14)`). -/
theorem augmentedLeastSquaresObj_eq_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_θ : Matrix m n ℝ) (b : m → ℝ) (ξ : n → ℝ) :
    augmentedLeastSquaresObj A_θ b ξ =
      Matrix.vecL2NormSq (b - A_θ *ᵥ ξ) + Matrix.vecL2NormSq ξ := by
  rw [augmentedLeastSquaresObj_def, Matrix.vecL2NormSq_def, Fintype.sum_sum_type,
    Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.sub_apply, Matrix.fromRows_mulVec, Sum.elim_inl]; ring
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.sub_apply, Matrix.fromRows_mulVec, Matrix.one_mulVec, Sum.elim_inr,
        Pi.zero_apply, sub_zero]

/-- Global minimizer characterization of `Eq. (14)`: `ξ` minimizes `augmentedLeastSquaresObj`
if and only if `(A_θᵀ * A_θ + 1) *ᵥ ξ = A_θᵀ *ᵥ b`. -/
theorem isMinOn_augmentedLeastSquaresObj_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_θ : Matrix m n ℝ) (b : m → ℝ) (ξ : n → ℝ) :
    IsMinOn (augmentedLeastSquaresObj A_θ b) Set.univ ξ ↔
      (A_θᵀ * A_θ + 1) *ᵥ ξ = A_θᵀ *ᵥ b := by
  have htwo : ∀ x : n → ℝ,
      augmentedLeastSquaresObj A_θ b x =
        2 * Matrix.genTikhonovObj A_θ (1 : Matrix n n ℝ) b 0 1 x := fun x ↦ by
    rw [augmentedLeastSquaresObj_eq_add, Matrix.genTikhonovObj_def, Matrix.vecL2NormSq_def,
      Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
    simp only [Pi.sub_apply, Matrix.one_mulVec, Pi.zero_apply, sub_zero, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hscale : IsMinOn (augmentedLeastSquaresObj A_θ b) Set.univ ξ ↔
      IsMinOn (Matrix.genTikhonovObj A_θ (1 : Matrix n n ℝ) b 0 1) Set.univ ξ := by
    simp only [isMinOn_univ_iff, htwo]
    exact ⟨fun h y ↦ by linarith [h y], fun h y ↦ by linarith [h y]⟩
  rw [hscale, Matrix.isMinOn_genTikhonovObj_iff_normal_eq A_θ (1 : Matrix n n ℝ) b 0 zero_le_one ξ,
    Matrix.genTikhonovNormal_def, Matrix.genTikhonovRHS_def]
  simp only [one_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.mulVec_zero, add_zero]

end Section51WienerTikhonov

/-! ### 2. Krylov Subspaces and Conjugate Gradient Energy Optimality (Section 5.2) -/

section Section52KrylovCG

private lemma pow_mulVecLin_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (c : I → ℝ) (j : ℕ) :
    (M.mulVecLin ^ j) c = (M ^ j) *ᵥ c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- Matrix-power span characterization of `Module.End.krylovSubspace M.mulVecLin c k`:
`K_k(M, c) = span { M^j *ᵥ c | j < k }` (line 480). -/
theorem krylovSubspace_eq_span_pow_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (c : I → ℝ) (k : ℕ) :
    Module.End.krylovSubspace M.mulVecLin c k =
      Submodule.span ℝ ((fun j : ℕ ↦ (M ^ j) *ᵥ c) '' Set.Iio k) := by
  rw [Module.End.krylovSubspace_def]
  simp_rw [pow_mulVecLin_apply]

/-- Quadratic-form identity `‖v‖_M² = vᵀ M v` for positive semidefinite `M` over `ℝ`
(line 484). -/
theorem energyNorm_sq_eq_dotProduct {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ I) :
    M.energyNorm v ^ 2 = dotProduct v.ofLp (M *ᵥ v.ofLp) := by
  have hinner : 0 ≤ RCLike.re ⟪v, M.toEuclideanLin v⟫_ℝ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm] using hM.re_dotProduct_nonneg v.ofLp
  rw [Matrix.energyNorm_def, Real.sq_sqrt hinner]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct_comm]

/-- Conjugate Gradient `M`-energy optimality over `K_k(M, c)` starting from `x₀ = 0`
(line 484). -/
theorem cgIterate_zero_isLeast_energyNorm {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) (c : EuclideanSpace ℝ I) (k : ℕ) :
    let xStar := M⁻¹.toEuclideanLin c
    M.cgIterate c 0 k ∈ Module.End.krylovSubspace M.toEuclideanLin c k ∧
      ∀ x ∈ Module.End.krylovSubspace M.toEuclideanLin c k,
        M.energyNorm (M.cgIterate c 0 k - xStar) ≤ M.energyNorm (x - xStar) := by
  intro xStar
  have hmem := Matrix.cgIterate_sub_mem_krylovSubspace hM c 0 k
  have hmin := ((Matrix.existsUnique_cgIterate_orthog hM c 0 k).2 (M.cgIterate c 0 k) hmem).1.mpr
    (fun _ hw ↦ Matrix.cgIterate_orthog hM c 0 k hw)
  simp only [sub_zero, map_zero] at hmem hmin
  exact ⟨hmem, hmin⟩

/-- Residual-polynomial optimality of the `k`-th Conjugate Gradient iterate (`x₀ = 0`) via
`Matrix.isLeast_energyNorm_cgIterate_sub`. -/
theorem cgIterate_zero_isLeast_residualPoly {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) (c : EuclideanSpace ℝ I) (k : ℕ) :
    let xStar := M⁻¹.toEuclideanLin c
    IsLeast ((fun p : ℝ[X] ↦ M.energyNorm ((Polynomial.aeval M.toEuclideanLin p) (-xStar))) ''
      Polynomial.residualPolySet ℝ k) (M.energyNorm (M.cgIterate c 0 k - xStar)) := by
  simpa only [zero_sub] using Matrix.isLeast_energyNorm_cgIterate_sub hM c 0 k

end Section52KrylovCG

/-! ### 3. Symmetric Lanczos Tridiagonalization Algorithm (Section 5.2) -/

section Section52Lanczos

/-- Internal state `(v_{k+1}, v_k, γ_k)` of the symmetric Lanczos tridiagonalization
recurrence (lines 511–524). -/
structure LanczosState (m : Type*) where
  /-- Current normalized Lanczos vector `v_{k+1}`. -/
  vCurr : m → ℝ
  /-- Previous normalized Lanczos vector `v_k` (`0` at `k = 0`). -/
  vPrev : m → ℝ
  /-- Previous subdiagonal norm `γ_k` (`0` at `k = 0`). -/
  γPrev : ℝ

/-- One step of the symmetric Lanczos three-term recurrence (lines 516–521). -/
@[expose] noncomputable def lanczosStep {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (s : LanczosState m) : LanczosState m :=
  let w₁ := M *ᵥ s.vCurr - s.γPrev • s.vPrev
  let α := dotProduct s.vCurr w₁
  let w₂ := w₁ - α • s.vCurr
  let γ := Real.sqrt (Matrix.vecL2NormSq w₂)
  { vCurr := if γ = 0 then 0 else γ⁻¹ • w₂, vPrev := s.vCurr, γPrev := γ }

/-- `k`-th state of the Lanczos tridiagonalization algorithm for `(M, c)` (`k = 0` gives
`v_1 = c / ‖c‖`, `γ_0 = 0`). -/
@[expose] noncomputable def lanczosState {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) : ℕ → LanczosState m
  | 0 =>
      let nc := Real.sqrt (Matrix.vecL2NormSq c)
      { vCurr := if nc = 0 then 0 else nc⁻¹ • c, vPrev := 0, γPrev := 0 }
  | k + 1 => lanczosStep M (lanczosState M c k)

/-- `k`-th (0-indexed) Lanczos vector `v_{k+1}` produced by the Lanczos process. -/
@[expose] noncomputable def lanczosVec {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) (k : ℕ) : m → ℝ :=
  (lanczosState M c k).vCurr

/-- `k`-th subdiagonal scalar `γ_k` (`γ_0 = 0`, `γ_j = ‖w‖` for `j ≥ 1`). -/
@[expose] noncomputable def lanczosGamma {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) (k : ℕ) : ℝ :=
  (lanczosState M c k).γPrev

/-- `k`-th diagonal scalar `α_k = v_{k+1}ᵀ (M v_{k+1} - γ_k v_k)`. -/
@[expose] noncomputable def lanczosAlpha {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) (k : ℕ) : ℝ :=
  let s := lanczosState M c k
  dotProduct s.vCurr (M *ᵥ s.vCurr - s.γPrev • s.vPrev)

/-- Definitional expansion of `lanczosVec`. -/
theorem lanczosVec_def {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (k : ℕ) :
    lanczosVec M c k = (lanczosState M c k).vCurr := rfl

/-- Definitional expansion of `lanczosGamma`. -/
theorem lanczosGamma_def {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (k : ℕ) :
    lanczosGamma M c k = (lanczosState M c k).γPrev := rfl

/-- Definitional expansion of `lanczosAlpha`. -/
theorem lanczosAlpha_def {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (k : ℕ) :
    lanczosAlpha M c k = dotProduct (lanczosState M c k).vCurr
      (M *ᵥ (lanczosState M c k).vCurr - (lanczosState M c k).γPrev • (lanczosState M c k).vPrev) :=
  rfl

/-- Matrix `V_ℓ = [v_1, ..., v_ℓ] ∈ ℝ^{m × ℓ}` of the first `ℓ` Lanczos vectors. -/
@[expose] noncomputable def lanczosBasis {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) (ℓ : ℕ) : Matrix m (Fin ℓ) ℝ :=
  Matrix.of fun i (j : Fin ℓ) ↦ lanczosVec M c j.1 i

/-- Definitional expansion of `lanczosBasis`. -/
theorem lanczosBasis_def {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (ℓ : ℕ) :
    lanczosBasis M c ℓ = Matrix.of fun i (j : Fin ℓ) ↦ lanczosVec M c j.1 i := rfl

/-- Symmetric tridiagonal matrix `T_ℓ = Matrix.tridiag ℓ α γ γ ∈ ℝ^{ℓ × ℓ}`. -/
@[expose] noncomputable def lanczosTridiag {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.tridiag ℓ (fun j : Fin ℓ ↦ lanczosAlpha M c j.1)
    (fun j : Fin (ℓ - 1) ↦ lanczosGamma M c (j.1 + 1))
    (fun j : Fin (ℓ - 1) ↦ lanczosGamma M c (j.1 + 1))

/-- Definitional expansion of `lanczosTridiag`. -/
theorem lanczosTridiag_def {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (ℓ : ℕ) :
    lanczosTridiag M c ℓ = Matrix.tridiag ℓ (fun j : Fin ℓ ↦ lanczosAlpha M c j.1)
      (fun j : Fin (ℓ - 1) ↦ lanczosGamma M c (j.1 + 1))
      (fun j : Fin (ℓ - 1) ↦ lanczosGamma M c (j.1 + 1)) := rfl

/-- Rectangular `(ℓ + 1) × ℓ` tridiagonal matrix `T_{ℓ+1,ℓ}` with `T_ℓ` in the top `ℓ` rows
and `γ_ℓ e_ℓᵀ` in the bottom row (lines 533–537). -/
@[expose] noncomputable def lanczosRectTridiag {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) (ℓ : ℕ) : Matrix (Fin (ℓ + 1)) (Fin ℓ) ℝ :=
  Matrix.of fun (i : Fin (ℓ + 1)) (j : Fin ℓ) ↦
    if h : i.1 < ℓ then lanczosTridiag M c ℓ ⟨i.1, h⟩ j
    else if j.1 + 1 = ℓ then lanczosGamma M c ℓ else 0

/-- Definitional expansion of `lanczosRectTridiag`. -/
theorem lanczosRectTridiag_def {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (ℓ : ℕ) :
    lanczosRectTridiag M c ℓ = Matrix.of fun (i : Fin (ℓ + 1)) (j : Fin ℓ) ↦
      if h : i.1 < ℓ then lanczosTridiag M c ℓ ⟨i.1, h⟩ j
      else if j.1 + 1 = ℓ then lanczosGamma M c ℓ else 0 := rfl

/-- Rectangular prolongation matrix `I_{ℓ+1,ℓ}` (`Eq. (20)`, line 570). -/
@[expose] def rectId (ℓ : ℕ) : Matrix (Fin (ℓ + 1)) (Fin ℓ) ℝ :=
  Matrix.of fun (i : Fin (ℓ + 1)) (j : Fin ℓ) ↦ if i.1 = j.1 then 1 else 0

/-- Definitional expansion of `rectId`. -/
theorem rectId_def (ℓ : ℕ) :
    rectId ℓ = Matrix.of fun (i : Fin (ℓ + 1)) (j : Fin ℓ) ↦ if i.1 = j.1 then 1 else 0 := rfl

/-- Symmetry of the Lanczos tridiagonal matrix `T_ℓ` via `Matrix.isSymm_tridiag_self`. -/
theorem isSymm_lanczosTridiag {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (ℓ : ℕ) :
    (lanczosTridiag M c ℓ).IsSymm := Matrix.isSymm_tridiag_self _ _

@[simp] theorem lanczosGamma_zero {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) :
    lanczosGamma M c 0 = 0 := rfl

theorem lanczosGamma_nonneg {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (k : ℕ) :
    0 ≤ lanczosGamma M c k := by
  cases k with
  | zero => exact le_rfl
  | succ j => exact Real.sqrt_nonneg _

theorem smul_lanczosVec_zero {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) :
    Real.sqrt (Matrix.vecL2NormSq c) • lanczosVec M c 0 = c := scale_norm_self c

theorem lanczosVec_eq_zero_of_gamma_eq_zero {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) {k : ℕ} (hk : 1 ≤ k) (hγ : lanczosGamma M c k = 0) : lanczosVec M c k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

theorem lanczosVec_normSq_eq_one_of_gamma_ne_zero {m : Type*} [Fintype m] (M : Matrix m m ℝ)
    (c : m → ℝ) {k : ℕ} (hk : 1 ≤ k) (hγ : lanczosGamma M c k ≠ 0) :
    Matrix.vecL2NormSq (lanczosVec M c k) = 1 ∧
      dotProduct (lanczosVec M c k) (lanczosVec M c k) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact unit_of_norm_ne_zero hγ

/-- Universal three-term vector recurrence satisfied by `lanczosVec` at every step `k : ℕ`:
`M *ᵥ v_{k+1} = γ_k v_k + α_k v_{k+1} + γ_{k+1} v_{k+2}`. -/
theorem mulVec_lanczosVec {m : Type*} [Fintype m] (M : Matrix m m ℝ) (c : m → ℝ) (k : ℕ) :
    M *ᵥ lanczosVec M c k =
      (if 0 < k then lanczosGamma M c k • lanczosVec M c (k - 1) else 0) +
        lanczosAlpha M c k • lanczosVec M c k +
        lanczosGamma M c (k + 1) • lanczosVec M c (k + 1) := by
  let s := lanczosState M c k
  let w₁ := M *ᵥ s.vCurr - s.γPrev • s.vPrev
  let α := dotProduct s.vCurr w₁
  let w₂ := w₁ - α • s.vCurr
  have hstep : lanczosGamma M c (k + 1) • lanczosVec M c (k + 1) = w₂ := scale_norm_self w₂
  have hprev : s.γPrev • s.vPrev =
      if 0 < k then lanczosGamma M c k • lanczosVec M c (k - 1) else 0 := by
    cases k with
    | zero => simp [s, lanczosState]
    | succ j => rfl
  rw [hstep]
  change M *ᵥ s.vCurr = (if 0 < k then lanczosGamma M c k • lanczosVec M c (k - 1) else 0) +
    α • s.vCurr + (M *ᵥ s.vCurr - s.γPrev • s.vPrev - α • s.vCurr)
  rw [← hprev]; abel

private lemma lanczosVec_orthonormal_aux {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) {c : m → ℝ} (hc : c ≠ 0) :
    ∀ k : ℕ, (∀ j, j + 1 ≤ k → lanczosGamma M c (j + 1) ≠ 0) →
      (∀ i ≤ k, dotProduct (lanczosVec M c i) (lanczosVec M c i) = 1) ∧
      (∀ i j, i ≤ k → j ≤ k → i ≠ j → dotProduct (lanczosVec M c i) (lanczosVec M c j) = 0) ∧
      (∀ i ≤ k, dotProduct (lanczosVec M c i) (lanczosVec M c (k + 1)) = 0)
  | 0, _ => by
      obtain ⟨hnc, -, hdot0, -⟩ := norm_unit_vec_eq_one hc
      have hv0 : lanczosVec M c 0 = (Real.sqrt (Matrix.vecL2NormSq c))⁻¹ • c := by
        simp [lanczosVec, lanczosState, hnc]
      refine ⟨(fun i hi ↦ by obtain rfl : i = 0 := (by omega); rwa [hv0]),
        (fun i j hi hj hij ↦ absurd (by omega : i = j) hij), fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := (by omega)
      by_cases hγ1 : lanczosGamma M c 1 = 0
      · rw [lanczosVec_eq_zero_of_gamma_eq_zero M c (k := 1) le_rfl hγ1, dotProduct_zero]
      · have hstep : lanczosGamma M c 1 • lanczosVec M c 1 =
            M *ᵥ lanczosVec M c 0 - lanczosAlpha M c 0 • lanczosVec M c 0 := by
          have hm := mulVec_lanczosVec M c 0
          simp only [lt_irrefl, ↓reduceIte, zero_add] at hm; rw [hm]; abel
        have horth0 : dotProduct (lanczosVec M c 0)
            (lanczosGamma M c 1 • lanczosVec M c 1) = 0 := by
          have hα0 : dotProduct (lanczosVec M c 0) (M *ᵥ lanczosVec M c 0) =
              lanczosAlpha M c 0 := by
            rw [lanczosAlpha_def, ← lanczosVec_def, ← lanczosGamma_def, lanczosGamma_zero,
              zero_smul, sub_zero]
          rw [hstep, dotProduct_sub, dotProduct_smul, smul_eq_mul, hα0, hv0, hdot0, mul_one,
            sub_self]
        rw [dotProduct_smul, smul_eq_mul] at horth0
        exact (mul_eq_zero.mp horth0).resolve_left hγ1
  | k + 1, hγ => by
      obtain ⟨hnorm_k, horth_k, hnext_k⟩ :=
        lanczosVec_orthonormal_aux hM hc k fun j hj ↦ hγ j (by omega)
      have hunit_k1 : dotProduct (lanczosVec M c (k + 1)) (lanczosVec M c (k + 1)) = 1 :=
        (lanczosVec_normSq_eq_one_of_gamma_ne_zero M c (by omega) (hγ k le_rfl)).2
      have hnorm_succ : ∀ i ≤ k + 1, dotProduct (lanczosVec M c i) (lanczosVec M c i) = 1 :=
        fun i hi ↦ (eq_or_lt_of_le hi).elim (fun e ↦ e ▸ hunit_k1) (fun _ ↦ hnorm_k i (by omega))
      refine ⟨hnorm_succ, orthog_succ_step horth_k hnext_k, fun i hi ↦ ?_⟩
      by_cases hγk2 : lanczosGamma M c (k + 2) = 0
      · rw [lanczosVec_eq_zero_of_gamma_eq_zero M c (k := k + 2) (by omega) hγk2, dotProduct_zero]
      · have hstep : lanczosGamma M c (k + 2) • lanczosVec M c (k + 2) =
            M *ᵥ lanczosVec M c (k + 1) - lanczosGamma M c (k + 1) • lanczosVec M c k -
              lanczosAlpha M c (k + 1) • lanczosVec M c (k + 1) := by
          have hm := mulVec_lanczosVec M c (k + 1)
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hm; rw [hm]; abel
        have horth_w : dotProduct (lanczosVec M c i)
            (lanczosGamma M c (k + 2) • lanczosVec M c (k + 2)) = 0 := by
          rw [hstep, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul]
          rcases eq_or_lt_of_le hi with rfl | _
          · have hα : dotProduct (lanczosVec M c (k + 1)) (M *ᵥ lanczosVec M c (k + 1) -
                lanczosGamma M c (k + 1) • lanczosVec M c k) = lanczosAlpha M c (k + 1) := rfl
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hα
            rw [hunit_k1, mul_one]; linarith
          · rw [dotProduct_mulVec_symm hM, mulVec_lanczosVec M c i]
            have hMi : dotProduct ((if 0 < i then lanczosGamma M c i • lanczosVec M c (i - 1)
                  else 0) + lanczosAlpha M c i • lanczosVec M c i +
                  lanczosGamma M c (i + 1) • lanczosVec M c (i + 1))
                (lanczosVec M c (k + 1)) =
                if i = k then lanczosGamma M c (k + 1) else 0 := by
              rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
                smul_eq_mul]
              have ht1 : dotProduct (if 0 < i then lanczosGamma M c i • lanczosVec M c (i - 1)
                  else 0) (lanczosVec M c (k + 1)) = 0 := by
                split_ifs with hi0
                · rw [smul_dotProduct, smul_eq_mul, hnext_k (i - 1) (by omega), mul_zero]
                · exact zero_dotProduct _
              rw [ht1, hnext_k i (by omega), mul_zero, zero_add, zero_add]
              by_cases hik : i = k
              · subst hik; simp [hunit_k1]
              · simp [hik, hnext_k (i + 1) (by omega)]
            rw [hMi, hnext_k i (by omega), mul_zero, sub_zero]
            by_cases hik : i = k
            · subst hik; simp [hnorm_k i le_rfl]
            · simp [hik, horth_k i k (by omega) le_rfl hik]
        rw [dotProduct_smul, smul_eq_mul] at horth_w
        exact (mul_eq_zero.mp horth_w).resolve_left hγk2

/-- **Orthonormality of Lanczos vectors prior to breakdown**: for symmetric `M`, `c ≠ 0`, and
`γ_1, ..., γ_{ℓ-1} ≠ 0`, the columns of `V_ℓ` are orthonormal (`V_ℓᵀ * V_ℓ = 1`) and
orthogonal to `v_{ℓ+1}` (`V_ℓᵀ *ᵥ lanczosVec M c ℓ = 0`). -/
theorem lanczosVec_orthonormal {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) {c : m → ℝ} (hc : c ≠ 0) (ℓ : ℕ)
    (hγ : ∀ j, j + 1 < ℓ → lanczosGamma M c (j + 1) ≠ 0) :
    (lanczosBasis M c ℓ)ᵀ * lanczosBasis M c ℓ = 1 ∧
      (lanczosBasis M c ℓ)ᵀ *ᵥ lanczosVec M c ℓ = 0 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  · obtain ⟨hnorm, horth, hnext⟩ :=
      lanczosVec_orthonormal_aux hM hc (ℓ - 1) fun j hj ↦ hγ j (by omega)
    refine ⟨transpose_mul_basis_eq_one (lanczosVec M c) hℓ hnorm horth, ?_⟩
    ext i; simp only [Matrix.mulVec, Matrix.transpose_apply, lanczosBasis, Matrix.of_apply,
      Pi.zero_apply]; simpa only [Nat.sub_add_cancel hℓ] using hnext i.1 (by omega)

/-- **Krylov subspace span identity (line 496)**: prior to breakdown, the first `ℓ` Lanczos
vectors span `K_ℓ(M, c) = Module.End.krylovSubspace M.mulVecLin c ℓ`. -/
theorem span_lanczosVec_eq_krylovSubspace {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) {c : m → ℝ} (hc : c ≠ 0) (ℓ : ℕ)
    (hγ : ∀ j, j + 1 < ℓ → lanczosGamma M c (j + 1) ≠ 0) :
    Submodule.span ℝ (Set.range fun j : Fin ℓ ↦ lanczosVec M c j.1) =
      Module.End.krylovSubspace M.mulVecLin c ℓ := by
  classical
  induction ℓ with
  | zero => rw [Module.End.krylovSubspace_zero, Set.range_eq_empty, Submodule.span_empty]
  | succ ℓ ih =>
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · rw [Module.End.krylovSubspace_one]; obtain ⟨hnc, -, -, -⟩ := norm_unit_vec_eq_one hc
        have hv0 : lanczosVec M c 0 = (Real.sqrt (Matrix.vecL2NormSq c))⁻¹ • c := by
          simp [lanczosVec, lanczosState, hnc]
        have hrange : (Set.range fun j : Fin 1 ↦ lanczosVec M c j.1) = {lanczosVec M c 0} := by
          ext x; simp [Fin.eq_zero]
        rw [hrange, hv0, Submodule.span_singleton_smul_eq (inv_ne_zero hnc).isUnit]
      · have ih' := ih fun j hj ↦ hγ j (by omega)
        have hγℓ : lanczosGamma M c ℓ ≠ 0 := by
          simpa [Nat.sub_add_cancel hℓ] using hγ (ℓ - 1) (by omega)
        have hstep : lanczosGamma M c ℓ • lanczosVec M c ℓ =
            M *ᵥ lanczosVec M c (ℓ - 1) -
              (if 0 < ℓ - 1 then lanczosGamma M c (ℓ - 1) • lanczosVec M c (ℓ - 1 - 1) else 0) -
              lanczosAlpha M c (ℓ - 1) • lanczosVec M c (ℓ - 1) := by
          have hm := mulVec_lanczosVec M c (ℓ - 1)
          rw [Nat.sub_add_cancel hℓ] at hm; rw [hm]; abel
        have hmem_prev : ∀ j < ℓ, lanczosVec M c j ∈
            Module.End.krylovSubspace M.mulVecLin c ℓ := fun j hj ↦
          ih' ▸ Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        have hmono := Module.End.krylovSubspace_mono M.mulVecLin c (Nat.le_succ ℓ)
        have hmem_ℓ : lanczosVec M c ℓ ∈ Module.End.krylovSubspace M.mulVecLin c (ℓ + 1) := by
          have hMprev : M *ᵥ lanczosVec M c (ℓ - 1) ∈
              Module.End.krylovSubspace M.mulVecLin c (ℓ + 1) := by
            have hq := hmem_prev (ℓ - 1) (by omega)
            rw [krylovSubspace_eq_span_pow_mulVec] at hq ⊢
            refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
              (fun x y _ _ hx hy ↦ by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy)
              (fun a x _ hx ↦ by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx) hq
            rcases hy with ⟨r, hr, rfl⟩
            exact Submodule.subset_span ⟨r + 1, Nat.add_lt_add_right (Set.mem_Iio.mp hr) 1,
              by dsimp only; rw [pow_succ', Matrix.mulVec_mulVec]⟩
          have hw2 : lanczosGamma M c ℓ • lanczosVec M c ℓ ∈
              Module.End.krylovSubspace M.mulVecLin c (ℓ + 1) := by
            rw [hstep]
            refine Submodule.sub_mem _ (Submodule.sub_mem _ hMprev ?_)
              (Submodule.smul_mem _ _ (hmono (hmem_prev (ℓ - 1) (by omega))))
            split_ifs with h0
            · exact Submodule.smul_mem _ _ (hmono (hmem_prev (ℓ - 1 - 1) (by omega)))
            · exact Submodule.zero_mem _
          have hsmul := Submodule.smul_mem _ (lanczosGamma M c ℓ)⁻¹ hw2
          rwa [smul_smul, inv_mul_cancel₀ hγℓ, one_smul] at hsmul
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; dsimp only
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj
          · rw [hj]; exact hmem_ℓ
          · exact hmono (hmem_prev j.1 hj)
        · rw [krylovSubspace_eq_span_pow_mulVec, Submodule.span_le]; rintro _ ⟨r, hr, rfl⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Set.mem_Iio.mp hr)) with heq | hlt
          · rw [heq]
            have hprev_pow : (M ^ (ℓ - 1)) *ᵥ c ∈
                Submodule.span ℝ (Set.range fun j : Fin ℓ ↦ lanczosVec M c j.1) := by
              rw [ih', krylovSubspace_eq_span_pow_mulVec]
              exact Submodule.subset_span ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one, rfl⟩
            have hpow : (M ^ ℓ) *ᵥ c = M *ᵥ ((M ^ (ℓ - 1)) *ᵥ c) := by
              nth_rw 1 [show ℓ = (ℓ - 1) + 1 from (Nat.sub_add_cancel hℓ).symm]
              rw [pow_succ', ← Matrix.mulVec_mulVec]
            dsimp only; rw [hpow]
            refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
              (fun x y _ _ hx hy ↦ by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy)
              (fun a x _ hx ↦ by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx)
              hprev_pow
            rcases hy with ⟨j, rfl⟩; rw [mulVec_lanczosVec]
            have hin : ∀ k ≤ ℓ, lanczosVec M c k ∈
                Submodule.span ℝ (Set.range fun j : Fin (ℓ + 1) ↦ lanczosVec M c j.1) :=
              fun k hk ↦ Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_
              (Submodule.smul_mem _ _ (hin j.1 j.2.le)))
              (Submodule.smul_mem _ _ (hin (j.1 + 1) j.2))
            split_ifs with hj0
            · exact Submodule.smul_mem _ _ (hin (j.1 - 1) (by omega))
            · exact Submodule.zero_mem _
          · have hmem0 : (M ^ r) *ᵥ c ∈
                Submodule.span ℝ (Set.range fun j : Fin ℓ ↦ lanczosVec M c j.1) := by
              rw [ih', krylovSubspace_eq_span_pow_mulVec]; exact Submodule.subset_span ⟨r, hlt, rfl⟩
            exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩) hmem0

/-- First equality of `Eq. (18)` (line 541): `M * V_ℓ = V_{ℓ+1} * T_{ℓ+1,ℓ}`. -/
theorem mul_lanczosBasis_eq_lanczosBasis_mul_lanczosRectTridiag {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) (c : m → ℝ) (ℓ : ℕ) :
    M * lanczosBasis M c ℓ = lanczosBasis M c (ℓ + 1) * lanczosRectTridiag M c ℓ := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlhs : (∑ k : m, M i k * lanczosBasis M c ℓ k j) = (M *ᵥ lanczosVec M c j.1) i := rfl
  rw [hlhs, mulVec_lanczosVec M c j.1]
  have hlast : lanczosBasis M c (ℓ + 1) i (Fin.last ℓ) *
      lanczosRectTridiag M c ℓ (Fin.last ℓ) j =
      (if j.1 + 1 = ℓ then lanczosGamma M c (j.1 + 1) • lanczosVec M c (j.1 + 1) else 0) i := by
    simp only [lanczosRectTridiag, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte,
      lanczosBasis]; split_ifs with hj
    · rw [hj, Pi.smul_apply, smul_eq_mul, mul_comm]
    · simp
  have hmain : (∑ k : Fin ℓ, lanczosBasis M c (ℓ + 1) i k.castSucc *
      lanczosRectTridiag M c ℓ k.castSucc j) =
      ((if 0 < j.1 then lanczosGamma M c j.1 • lanczosVec M c (j.1 - 1) else 0) +
        lanczosAlpha M c j.1 • lanczosVec M c j.1 +
        if j.1 + 1 < ℓ then lanczosGamma M c (j.1 + 1) • lanczosVec M c (j.1 + 1) else 0) i := by
    have hsum : (∑ k : Fin ℓ, lanczosBasis M c (ℓ + 1) i k.castSucc *
        lanczosRectTridiag M c ℓ k.castSucc j) =
        ∑ k : Fin ℓ, lanczosTridiag M c ℓ j k * lanczosVec M c k.1 i :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [lanczosBasis, lanczosRectTridiag, Matrix.of_apply, Fin.val_castSucc, k.2,
          ↓reduceDIte, Fin.eta]
        rw [mul_comm, ← Matrix.transpose_apply (lanczosTridiag M c ℓ) j k,
          (isSymm_lanczosTridiag M c ℓ).eq]
    rw [hsum]; change (lanczosTridiag M c ℓ *ᵥ fun k : Fin ℓ ↦ lanczosVec M c k.1 i) j = _
    rw [lanczosTridiag, Matrix.mulVec_tridiag_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dite_eq_ite,
      apply_ite (fun f : m → ℝ ↦ f i), Pi.zero_apply]
    split_ifs with hj0 <;> first | rw [Nat.sub_add_cancel hj0] | rfl
  rw [hmain, hlast]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.1 + 1 < ℓ
  · simp [hj, show j.1 + 1 ≠ ℓ by omega]
  · simp [show j.1 + 1 = ℓ by omega]

/-- Second equality of `Eq. (18)` (line 542):
`V_{ℓ+1} * T_{ℓ+1,ℓ} = V_ℓ * T_ℓ + γ_ℓ v_{ℓ+1} e_ℓᵀ`. -/
theorem lanczosBasis_mul_lanczosRectTridiag_eq_add_rankOne {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) (c : m → ℝ) (ℓ : ℕ) :
    lanczosBasis M c (ℓ + 1) * lanczosRectTridiag M c ℓ =
      lanczosBasis M c ℓ * lanczosTridiag M c ℓ +
        if h : 0 < ℓ then
          lanczosGamma M c ℓ •
            Matrix.vecMulVec (lanczosVec M c ℓ) (Pi.single ⟨ℓ - 1, Nat.sub_one_lt_of_lt h⟩ 1)
        else 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [lanczosBasis, lanczosRectTridiag, k.2]
  · by_cases hℓ : 0 < ℓ
    · rw [dite_eq_left_of_eq_true (eq_true hℓ)]
      simp only [lanczosRectTridiag, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte,
        lanczosBasis, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      by_cases hj : j.1 + 1 = ℓ
      · rw [show j = ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩ from Fin.ext (by dsimp; omega)]
        simp [Nat.sub_add_cancel hℓ, mul_comm]
      · have hjne : j ≠ ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩ := fun e ↦ hj (by
          have := congrArg Fin.val e; dsimp at this; omega)
        simp [hj, hjne]
    · obtain rfl : ℓ = 0 := by omega
      exact Fin.elim0 j

/-- Combined fundamental Lanczos identity `Eq. (18)`:
`M * V_ℓ = V_ℓ * T_ℓ + γ_ℓ v_{ℓ+1} e_ℓᵀ`. -/
theorem mul_lanczosBasis_eq_add_rankOne {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) (c : m → ℝ) (ℓ : ℕ) :
    M * lanczosBasis M c ℓ =
      lanczosBasis M c ℓ * lanczosTridiag M c ℓ +
        if h : 0 < ℓ then
          lanczosGamma M c ℓ •
            Matrix.vecMulVec (lanczosVec M c ℓ) (Pi.single ⟨ℓ - 1, Nat.sub_one_lt_of_lt h⟩ 1)
        else 0 :=
  (mul_lanczosBasis_eq_lanczosBasis_mul_lanczosRectTridiag M c ℓ).trans
    (lanczosBasis_mul_lanczosRectTridiag_eq_add_rankOne M c ℓ)

/-- **Breakdown eigenvalue theorem (lines 545–548)**: if `γ_ℓ = 0`, then `M * V_ℓ = V_ℓ * T_ℓ`,
and when `V_ℓ` has orthonormal columns, every eigenvalue of `T_ℓ` is an eigenvalue of `M`. -/
theorem hasEigenvalue_of_lanczosGamma_eq_zero {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) (c : m → ℝ) {ℓ : ℕ} (hγ : lanczosGamma M c ℓ = 0) :
    M * lanczosBasis M c ℓ = lanczosBasis M c ℓ * lanczosTridiag M c ℓ ∧
      ((lanczosBasis M c ℓ)ᵀ * lanczosBasis M c ℓ = 1 →
        ∀ μ : ℝ, Module.End.HasEigenvalue (lanczosTridiag M c ℓ).mulVecLin μ →
          Module.End.HasEigenvalue M.mulVecLin μ) := by
  have hMV : M * lanczosBasis M c ℓ = lanczosBasis M c ℓ * lanczosTridiag M c ℓ := by
    rw [mul_lanczosBasis_eq_add_rankOne, hγ]; split_ifs <;> simp
  refine ⟨hMV, fun hV μ hμ ↦ ?_⟩
  obtain ⟨z, hz⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  have hTz : lanczosTridiag M c ℓ *ᵥ z = μ • z := hz.apply_eq_smul
  let x : m → ℝ := lanczosBasis M c ℓ *ᵥ z
  have hx_ne : x ≠ 0 := by
    intro hx0; have h1 : (lanczosBasis M c ℓ)ᵀ *ᵥ x = z := by
      dsimp only [x]; rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    rw [hx0, Matrix.mulVec_zero] at h1; exact hz.2 h1.symm
  have hMx : M.mulVecLin x = μ • x := by
    change M *ᵥ (lanczosBasis M c ℓ *ᵥ z) = μ • (lanczosBasis M c ℓ *ᵥ z)
    rw [Matrix.mulVec_mulVec, hMV, ← Matrix.mulVec_mulVec, hTz, Matrix.mulVec_smul]
  exact (Submodule.ne_bot_iff _).mpr ⟨x, Module.End.mem_eigenspace_iff.mpr hMx, hx_ne⟩

/-- **Subspace residual splitting (lines 561–565)**: for `0 < ℓ`, `c ≠ 0`, and no breakdown
strictly before step `ℓ`,
`‖(M + 1) *ᵥ (V_ℓ *ᵥ z) - c‖₂² = ‖(T_ℓ + 1) *ᵥ z - ‖c‖₂ e_1‖₂² + γ_ℓ² z_last² =
 ‖(T_{ℓ+1,ℓ} + I_{ℓ+1,ℓ}) *ᵥ z - ‖c‖₂ e_1‖₂²`. -/
theorem vecL2NormSq_lanczos_residual_split {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsSymm) {c : m → ℝ} (hc : c ≠ 0) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hγ : ∀ j, j + 1 < ℓ → lanczosGamma M c (j + 1) ≠ 0) (z : Fin ℓ → ℝ) :
    let nc := Real.sqrt (Matrix.vecL2NormSq c)
    let V := lanczosBasis M c ℓ
    let T := lanczosTridiag M c ℓ
    let TRect := lanczosRectTridiag M c ℓ
    let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩
    Matrix.vecL2NormSq ((M + 1) *ᵥ (V *ᵥ z) - c) =
        Matrix.vecL2NormSq ((T + 1) *ᵥ z - nc • Pi.single ⟨0, hℓ⟩ 1) +
          (lanczosGamma M c ℓ) ^ 2 * (z lastIdx) ^ 2 ∧
      Matrix.vecL2NormSq ((TRect + rectId ℓ) *ᵥ z - nc • Pi.single ⟨0, Nat.succ_pos ℓ⟩ 1) =
        Matrix.vecL2NormSq ((T + 1) *ᵥ z - nc • Pi.single ⟨0, hℓ⟩ 1) +
          (lanczosGamma M c ℓ) ^ 2 * (z lastIdx) ^ 2 := by
  intro nc V T TRect lastIdx
  obtain ⟨hVtV, hVtv⟩ := lanczosVec_orthonormal hM hc ℓ hγ
  have hVe0 : V *ᵥ Pi.single ⟨0, hℓ⟩ 1 = lanczosVec M c 0 := by ext i; simp [V, lanczosBasis]
  have hdecomp : (M + 1) *ᵥ (V *ᵥ z) - c =
      V *ᵥ ((T + 1) *ᵥ z - nc • Pi.single ⟨0, hℓ⟩ 1) +
        (lanczosGamma M c ℓ * z lastIdx) • lanczosVec M c ℓ := by
    have hMV := mul_lanczosBasis_eq_add_rankOne M c ℓ
    rw [dite_eq_left_of_eq_true (eq_true hℓ)] at hMV
    calc (M + 1) *ᵥ (V *ᵥ z) - c
        = ((M + 1) * V) *ᵥ z - nc • (V *ᵥ Pi.single ⟨0, hℓ⟩ 1) := by
            rw [Matrix.mulVec_mulVec, hVe0, smul_lanczosVec_zero]
      _ = (V * (T + 1)) *ᵥ z + (lanczosGamma M c ℓ •
            Matrix.vecMulVec (lanczosVec M c ℓ) (Pi.single lastIdx 1)) *ᵥ z -
            V *ᵥ (nc • Pi.single ⟨0, hℓ⟩ 1) := by
            rw [Matrix.add_mul, Matrix.one_mul, hMV, Matrix.mul_add, Matrix.mul_one,
              add_right_comm, Matrix.add_mulVec, Matrix.mulVec_smul]
      _ = V *ᵥ ((T + 1) *ᵥ z - nc • Pi.single ⟨0, hℓ⟩ 1) +
            (lanczosGamma M c ℓ * z lastIdx) • lanczosVec M c ℓ := by
            rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_apply,
              single_dotProduct, one_mul, smul_smul, Matrix.mulVec_sub]; abel
  have horth : dotProduct (V *ᵥ ((T + 1) *ᵥ z - nc • Pi.single ⟨0, hℓ⟩ 1))
      ((lanczosGamma M c ℓ * z lastIdx) • lanczosVec M c ℓ) = 0 := by
    rw [dotProduct_smul, dotProduct_comm, dotProduct_transpose_mulVec, hVtv,
      zero_dotProduct, smul_zero]
  have htail : Matrix.vecL2NormSq ((lanczosGamma M c ℓ * z lastIdx) • lanczosVec M c ℓ) =
      (lanczosGamma M c ℓ) ^ 2 * (z lastIdx) ^ 2 := by
    rw [Matrix.vecL2NormSq_smul, mul_pow]
    by_cases hγℓ : lanczosGamma M c ℓ = 0
    · simp [hγℓ]
    · rw [(lanczosVec_normSq_eq_one_of_gamma_ne_zero M c hℓ hγℓ).1, mul_one]
  refine ⟨by rw [hdecomp, vecL2NormSq_add_orth horth,
      vecL2NormSq_mulVec_of_transpose_mul_self hVtV, htail], ?_⟩
  rw [Matrix.vecL2NormSq_def, Fin.sum_univ_castSucc, Matrix.vecL2NormSq_def]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    simp only [Pi.sub_apply, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, TRect,
      lanczosRectTridiag, rectId, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.one_apply,
      Fin.val_castSucc, k.2, ↓reduceDIte, Fin.ext_iff]
    by_cases hk : k = ⟨0, hℓ⟩
    · subst hk; simp [T]
    · have hk' : (k.castSucc : Fin (ℓ + 1)) ≠ ⟨0, Nat.succ_pos ℓ⟩ :=
        Fin.ne_of_val_ne (by dsimp; intro h; exact hk (Fin.ext h))
      rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk']
  · have hlast0 : (Fin.last ℓ : Fin (ℓ + 1)) ≠ ⟨0, Nat.succ_pos ℓ⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [Pi.sub_apply, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, TRect,
      lanczosRectTridiag, rectId, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_last,
      lt_irrefl, ↓reduceDIte, Pi.single_eq_of_ne hlast0, mul_zero, sub_zero]
    have hsum_last : (∑ j : Fin ℓ, (if j.1 + 1 = ℓ then lanczosGamma M c ℓ else 0) * z j) =
        lanczosGamma M c ℓ * z lastIdx := by
      rw [Finset.sum_eq_single lastIdx (fun j _ hj ↦ by
        simp [show j.1 + 1 ≠ ℓ from fun h ↦ hj (Fin.ext (by dsimp [lastIdx]; omega))])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [lastIdx, Nat.sub_add_cancel hℓ]
    have hid_last : (∑ j : Fin ℓ, (if ℓ = j.1 then (1 : ℝ) else 0) * z j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show ℓ ≠ j.1 by omega]
    rw [hsum_last, hid_last, add_zero]; ring

/-- **Krylov least-squares reduction (`Eqs. (19)–(20)`, lines 556–570)**:
`y = V_ℓ *ᵥ z` minimizes `y ↦ ‖(M + 1) *ᵥ y - c‖₂²` over `K_ℓ(M, c)` if and only if `z`
minimizes `z ↦ ‖(T_{ℓ+1,ℓ} + I_{ℓ+1,ℓ}) *ᵥ z - ‖c‖₂ e_1‖₂²` over `ℝ^ℓ`. -/
theorem isMinOn_lanczos_krylov_iff {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsSymm) {c : m → ℝ} (hc : c ≠ 0) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hγ : ∀ j, j + 1 < ℓ → lanczosGamma M c (j + 1) ≠ 0) (z : Fin ℓ → ℝ) :
    let nc := Real.sqrt (Matrix.vecL2NormSq c)
    let V := lanczosBasis M c ℓ
    let TRect := lanczosRectTridiag M c ℓ
    IsMinOn (fun y : m → ℝ ↦ Matrix.vecL2NormSq ((M + 1) *ᵥ y - c))
        (Module.End.krylovSubspace M.mulVecLin c ℓ) (V *ᵥ z) ↔
      IsMinOn (fun w : Fin ℓ → ℝ ↦
        Matrix.vecL2NormSq ((TRect + rectId ℓ) *ᵥ w - nc • Pi.single ⟨0, Nat.succ_pos ℓ⟩ 1))
        Set.univ z := by
  intro nc V TRect
  have hspan : (Module.End.krylovSubspace M.mulVecLin c ℓ : Set (m → ℝ)) =
      Set.range (fun w : Fin ℓ → ℝ ↦ V *ᵥ w) := by
    rw [← span_lanczosVec_eq_krylovSubspace M hc ℓ hγ]; ext y
    simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_range]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩ <;>
      · ext i; have hi := congr_fun hw i
        simpa [V, lanczosBasis, Matrix.mulVec, dotProduct, mul_comm] using hi
  refine ⟨fun h w _ ↦ ?_, fun h y hy ↦ ?_⟩
  · have hsplit_z := vecL2NormSq_lanczos_residual_split hM hc hℓ hγ z
    have hsplit_w := vecL2NormSq_lanczos_residual_split hM hc hℓ hγ w
    have hw := h (hspan ▸ Set.mem_range_self w)
    change Matrix.vecL2NormSq _ ≤ Matrix.vecL2NormSq _ at hw ⊢
    dsimp only [V, TRect, nc] at hsplit_z hsplit_w hw ⊢; linarith
  · rcases hspan ▸ hy with ⟨w, rfl⟩
    have hsplit_z := vecL2NormSq_lanczos_residual_split hM hc hℓ hγ z
    have hsplit_w := vecL2NormSq_lanczos_residual_split hM hc hℓ hγ w
    have hw := h (Set.mem_univ w)
    change Matrix.vecL2NormSq _ ≤ Matrix.vecL2NormSq _ at hw ⊢
    dsimp only [V, TRect, nc] at hsplit_z hsplit_w hw ⊢; linarith

/-- **Finite termination of the Lanczos process (line 571)**: for symmetric `M : Matrix m m ℝ`
and `c ≠ 0`, there exists `1 ≤ ℓ ≤ Fintype.card m` such that `γ_ℓ = 0`. -/
theorem exists_lanczosGamma_eq_zero_le_card {m : Type*} [Fintype m]
    {M : Matrix m m ℝ} (hM : M.IsSymm) {c : m → ℝ} (hc : c ≠ 0) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ Fintype.card m ∧ lanczosGamma M c ℓ = 0 := by
  classical
  by_contra hall; push Not at hall; set N := Fintype.card m
  obtain ⟨hVtV, -⟩ := lanczosVec_orthonormal hM hc (N + 1) fun j hj ↦
    hall (j + 1) (by omega) (by omega)
  have hli : LinearIndependent ℝ (fun j : Fin (N + 1) ↦ lanczosVec M c j.1) := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    have hdot := congr_arg (dotProduct (lanczosVec M c j.1)) hg
    rw [dotProduct_zero, dotProduct_sum] at hdot
    have hsingle : (∑ i : Fin (N + 1), dotProduct (lanczosVec M c j.1)
        (g i • lanczosVec M c i.1)) = g j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by
          have he := congr_fun (congr_fun hVtV j) i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, lanczosBasis, Matrix.of_apply,
            Matrix.one_apply, hij.symm, ↓reduceIte] at he
          rw [dotProduct_smul, smul_eq_mul, show dotProduct (lanczosVec M c j.1)
            (lanczosVec M c i.1) = 0 from he, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      have he := congr_fun (congr_fun hVtV j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, lanczosBasis, Matrix.of_apply,
        Matrix.one_apply, ↓reduceIte] at he
      rw [dotProduct_smul, smul_eq_mul, show dotProduct (lanczosVec M c j.1)
        (lanczosVec M c j.1) = 1 from he, mul_one]
    rwa [hsingle] at hdot
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi] at hcard; omega

/-- **Shift invariance of Lanczos states (line 573)**: replacing `M` by `M + μ • 1` leaves
`lanczosState` (and hence every `lanczosVec` and `lanczosGamma`) unchanged. -/
theorem lanczosState_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (c : m → ℝ) (μ : ℝ) (k : ℕ) :
    lanczosState (M + μ • 1) c k = lanczosState M c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [lanczosState, ih, lanczosStep]; set s := lanczosState M c k
      have hw₁ : (M + μ • 1) *ᵥ s.vCurr - s.γPrev • s.vPrev =
          (M *ᵥ s.vCurr - s.γPrev • s.vPrev) + μ • s.vCurr := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
      have hnorm_or_zero : dotProduct s.vCurr s.vCurr = 1 ∨ s.vCurr = 0 := by
        cases k with
        | zero =>
            by_cases hc : c = 0
            · right; subst hc; simp [s, lanczosState]
            · left; obtain ⟨hnc, -, hdot, -⟩ := norm_unit_vec_eq_one hc
              rwa [show s.vCurr = (Real.sqrt (Matrix.vecL2NormSq c))⁻¹ • c by
                simp [s, lanczosState, hnc]]
        | succ j =>
            by_cases hγ : lanczosGamma M c (j + 1) = 0
            · right; exact lanczosVec_eq_zero_of_gamma_eq_zero M c (k := j + 1) (by omega) hγ
            · left; exact (lanczosVec_normSq_eq_one_of_gamma_ne_zero M c (by omega) hγ).2
      have hw₂ : ((M + μ • 1) *ᵥ s.vCurr - s.γPrev • s.vPrev) -
          dotProduct s.vCurr ((M + μ • 1) *ᵥ s.vCurr - s.γPrev • s.vPrev) • s.vCurr =
          (M *ᵥ s.vCurr - s.γPrev • s.vPrev) -
            dotProduct s.vCurr (M *ᵥ s.vCurr - s.γPrev • s.vPrev) • s.vCurr := by
        rw [hw₁, dotProduct_add, dotProduct_smul, smul_eq_mul, add_smul]
        rcases hnorm_or_zero with h1 | h0
        · rw [h1, mul_one]; abel
        · simp [h0]
      simp only [hw₂]

/-- Shift invariance of `lanczosVec` under `M ↦ M + μ • 1`. -/
theorem lanczosVec_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (c : m → ℝ) (μ : ℝ) (k : ℕ) :
    lanczosVec (M + μ • 1) c k = lanczosVec M c k := by
  rw [lanczosVec_def, lanczosVec_def, lanczosState_add_smul_one]

/-- Shift invariance of `lanczosGamma` under `M ↦ M + μ • 1`. -/
theorem lanczosGamma_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (c : m → ℝ) (μ : ℝ) (k : ℕ) :
    lanczosGamma (M + μ • 1) c k = lanczosGamma M c k := by
  rw [lanczosGamma_def, lanczosGamma_def, lanczosState_add_smul_one]

/-- Diagonal shift law `α_k(M + μ I) = α_k(M) + μ` for normalized Lanczos vectors. -/
theorem lanczosAlpha_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (c : m → ℝ) (μ : ℝ) {k : ℕ}
    (hv : dotProduct (lanczosVec M c k) (lanczosVec M c k) = 1) :
    lanczosAlpha (M + μ • 1) c k = lanczosAlpha M c k + μ := by
  rw [lanczosAlpha_def, lanczosAlpha_def, lanczosState_add_smul_one]
  set s := lanczosState M c k; have hv' : dotProduct s.vCurr s.vCurr = 1 := hv
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_right_comm,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hv', mul_one]

end Section52Lanczos

/-! ### 4. Golub–Kahan–Lanczos Bidiagonalization and Cholesky Connection (Section 5.2) -/

section Section52GolubKahanLanczos

/-- State `(v_{k+1}, u_{k+1}, σ_{k+1}, ρ_{k+1})` of the Golub–Kahan–Lanczos bidiagonalization
algorithm (lines 588–600). -/
structure GKLState (m n : Type*) where
  /-- Left normalized Lanczos vector `v_{k+1} ∈ ℝ^m`. -/
  vCurr : m → ℝ
  /-- Right normalized Lanczos vector `u_{k+1} ∈ ℝ^n`. -/
  uCurr : n → ℝ
  /-- Subdiagonal norm `σ_{k+1}`. -/
  σCurr : ℝ
  /-- Diagonal norm `ρ_{k+1}`. -/
  ρCurr : ℝ

/-- One step of the coupled Golub–Kahan–Lanczos bidiagonalization recurrence. -/
@[expose] noncomputable def gklStep {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (s : GKLState m n) : GKLState m n :=
  let vTilde := A *ᵥ s.uCurr - s.ρCurr • s.vCurr
  let σNext := Real.sqrt (Matrix.vecL2NormSq vTilde)
  let vNext := if σNext = 0 then 0 else σNext⁻¹ • vTilde
  let uTilde := Aᵀ *ᵥ vNext - σNext • s.uCurr
  let ρNext := Real.sqrt (Matrix.vecL2NormSq uTilde)
  let uNext := if ρNext = 0 then 0 else ρNext⁻¹ • uTilde
  { vCurr := vNext, uCurr := uNext, σCurr := σNext, ρCurr := ρNext }

/-- Definitional expansion of `gklStep`. -/
theorem gklStep_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (s : GKLState m n) :
    gklStep A s =
      let vTilde := A *ᵥ s.uCurr - s.ρCurr • s.vCurr
      let σNext := Real.sqrt (Matrix.vecL2NormSq vTilde)
      let vNext := if σNext = 0 then 0 else σNext⁻¹ • vTilde
      let uTilde := Aᵀ *ᵥ vNext - σNext • s.uCurr
      let ρNext := Real.sqrt (Matrix.vecL2NormSq uTilde)
      let uNext := if ρNext = 0 then 0 else ρNext⁻¹ • uTilde
      { vCurr := vNext, uCurr := uNext, σCurr := σNext, ρCurr := ρNext } := rfl

/-- `k`-th state of the Golub–Kahan–Lanczos bidiagonalization algorithm for `(A, b)`. -/
@[expose] noncomputable def gklState {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) : ℕ → GKLState m n
  | 0 =>
      let σ₀ := Real.sqrt (Matrix.vecL2NormSq b)
      let v₀ := if σ₀ = 0 then 0 else σ₀⁻¹ • b
      let uTilde := Aᵀ *ᵥ v₀
      let ρ₀ := Real.sqrt (Matrix.vecL2NormSq uTilde)
      let u₀ := if ρ₀ = 0 then 0 else ρ₀⁻¹ • uTilde
      { vCurr := v₀, uCurr := u₀, σCurr := σ₀, ρCurr := ρ₀ }
  | k + 1 => gklStep A (gklState A b k)

/-- Initial state `gklState A b 0`. -/
theorem gklState_zero {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    gklState A b 0 =
      let σ₀ := Real.sqrt (Matrix.vecL2NormSq b)
      let v₀ := if σ₀ = 0 then 0 else σ₀⁻¹ • b
      let uTilde := Aᵀ *ᵥ v₀
      let ρ₀ := Real.sqrt (Matrix.vecL2NormSq uTilde)
      let u₀ := if ρ₀ = 0 then 0 else ρ₀⁻¹ • uTilde
      { vCurr := v₀, uCurr := u₀, σCurr := σ₀, ρCurr := ρ₀ } := rfl

/-- Step recurrence `gklState A b (k + 1) = gklStep A (gklState A b k)`. -/
theorem gklState_succ {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (k : ℕ) : gklState A b (k + 1) = gklStep A (gklState A b k) := rfl
/-- `k`-th left vector `v_{k+1} ∈ ℝ^m`. -/
@[expose] noncomputable def gklV {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) : m → ℝ := (gklState A b k).vCurr
/-- Definitional expansion of `gklV`. -/
theorem gklV_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (k : ℕ) : gklV A b k = (gklState A b k).vCurr := rfl
/-- `k`-th right vector `u_{k+1} ∈ ℝ^n`. -/
@[expose] noncomputable def gklU {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) : n → ℝ := (gklState A b k).uCurr
/-- Definitional expansion of `gklU`. -/
theorem gklU_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (k : ℕ) : gklU A b k = (gklState A b k).uCurr := rfl
/-- `k`-th scalar `σ_{k+1}` (`σ_0 = ‖b‖₂`). -/
@[expose] noncomputable def gklSigma {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) : ℝ := (gklState A b k).σCurr
/-- Definitional expansion of `gklSigma`. -/
theorem gklSigma_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (k : ℕ) : gklSigma A b k = (gklState A b k).σCurr := rfl
/-- `k`-th diagonal scalar `ρ_{k+1}`. -/
@[expose] noncomputable def gklRho {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) : ℝ := (gklState A b k).ρCurr
/-- Definitional expansion of `gklRho`. -/
theorem gklRho_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (k : ℕ) : gklRho A b k = (gklState A b k).ρCurr := rfl
/-- Matrix `V_ℓ = [v_1, ..., v_ℓ] ∈ ℝ^{m × ℓ}`. -/
@[expose] noncomputable def gklBasisV {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (ℓ : ℕ) : Matrix m (Fin ℓ) ℝ :=
  Matrix.of fun i (j : Fin ℓ) ↦ gklV A b j.1 i
/-- Definitional expansion of `gklBasisV`. -/
theorem gklBasisV_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ : ℕ) : gklBasisV A b ℓ = Matrix.of fun i (j : Fin ℓ) ↦ gklV A b j.1 i := rfl
/-- Matrix `U_ℓ = [u_1, ..., u_ℓ] ∈ ℝ^{n × ℓ}`. -/
@[expose] noncomputable def gklBasisU {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (ℓ : ℕ) : Matrix n (Fin ℓ) ℝ :=
  Matrix.of fun i (j : Fin ℓ) ↦ gklU A b j.1 i
/-- Definitional expansion of `gklBasisU`. -/
theorem gklBasisU_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ : ℕ) : gklBasisU A b ℓ = Matrix.of fun i (j : Fin ℓ) ↦ gklU A b j.1 i := rfl
/-- Lower bidiagonal matrix `C_ℓ = Matrix.lowerBidiag ρ σ_sub ∈ ℝ^{ℓ × ℓ}` (line 612). -/
@[expose] noncomputable def gklBidiag {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.lowerBidiag (fun j : Fin ℓ ↦ gklRho A b j.1)
    (fun j : Fin (ℓ - 1) ↦ gklSigma A b (j.1 + 1))
/-- Definitional expansion of `gklBidiag`. -/
theorem gklBidiag_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (ℓ : ℕ) : gklBidiag A b ℓ = Matrix.lowerBidiag (fun j : Fin ℓ ↦ gklRho A b j.1)
      (fun j : Fin (ℓ - 1) ↦ gklSigma A b (j.1 + 1)) := rfl
theorem gklSigma_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) : 0 ≤ gklSigma A b k := by
  cases k <;> dsimp [gklSigma, gklState, gklStep] <;> exact Real.sqrt_nonneg _
theorem gklRho_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) : 0 ≤ gklRho A b k := by
  cases k <;> dsimp [gklRho, gklState, gklStep] <;> exact Real.sqrt_nonneg _
theorem smul_gklV_zero {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    gklSigma A b 0 • gklV A b 0 = b := scale_norm_self b
theorem gklV_eq_zero_of_sigma_eq_zero {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {k : ℕ} (hk : 1 ≤ k) (hσ : gklSigma A b k = 0) : gklV A b k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact ite_eq_left_iff.mpr fun h ↦ absurd hσ h
theorem gklV_normSq_eq_one_of_sigma_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {k : ℕ} (hk : 1 ≤ k) (hσ : gklSigma A b k ≠ 0) :
    Matrix.vecL2NormSq (gklV A b k) = 1 ∧ dotProduct (gklV A b k) (gklV A b k) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact unit_of_norm_ne_zero hσ
theorem gklU_normSq_eq_one_of_rho_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (k : ℕ) (hρ : gklRho A b k ≠ 0) :
    Matrix.vecL2NormSq (gklU A b k) = 1 ∧ dotProduct (gklU A b k) (gklU A b k) = 1 := by
  cases k <;> exact unit_of_norm_ne_zero hρ

/-- Universal coupled forward recurrence `A *ᵥ u_k = ρ_k v_k + σ_{k+1} v_{k+1}`. -/
theorem mulVec_gklU {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) :
    A *ᵥ gklU A b k = gklRho A b k • gklV A b k + gklSigma A b (k + 1) • gklV A b (k + 1) := by
  let s := gklState A b k; let vTilde := A *ᵥ s.uCurr - s.ρCurr • s.vCurr
  rw [show gklSigma A b (k + 1) • gklV A b (k + 1) = vTilde from scale_norm_self vTilde]
  change A *ᵥ s.uCurr = s.ρCurr • s.vCurr + (A *ᵥ s.uCurr - s.ρCurr • s.vCurr); abel

/-- Universal coupled adjoint recurrence at `k = 0`: `Aᵀ *ᵥ v_0 = ρ_0 u_0`. -/
theorem transpose_mulVec_gklV_zero {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) : Aᵀ *ᵥ gklV A b 0 = gklRho A b 0 • gklU A b 0 := by
  let σ₀ := Real.sqrt (Matrix.vecL2NormSq b)
  exact (scale_norm_self (Aᵀ *ᵥ if σ₀ = 0 then 0 else σ₀⁻¹ • b)).symm

/-- Universal coupled adjoint recurrence at `k + 1`:
`Aᵀ *ᵥ v_{k+1} = σ_{k+1} u_k + ρ_{k+1} u_{k+1}`. -/
theorem transpose_mulVec_gklV_succ {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (k : ℕ) :
    Aᵀ *ᵥ gklV A b (k + 1) =
      gklSigma A b (k + 1) • gklU A b k + gklRho A b (k + 1) • gklU A b (k + 1) := by
  let s := gklState A b k
  let σNext := Real.sqrt (Matrix.vecL2NormSq (A *ᵥ s.uCurr - s.ρCurr • s.vCurr))
  let vNext := if σNext = 0 then 0 else σNext⁻¹ • (A *ᵥ s.uCurr - s.ρCurr • s.vCurr)
  let uTilde := Aᵀ *ᵥ vNext - σNext • s.uCurr
  rw [show gklRho A b (k + 1) • gklU A b (k + 1) = uTilde from scale_norm_self uTilde]
  change Aᵀ *ᵥ vNext = σNext • s.uCurr + (Aᵀ *ᵥ vNext - σNext • s.uCurr); abel

private lemma gkl_orthonormal_aux {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    {b : m → ℝ} (hb : b ≠ 0) :
    ∀ k : ℕ, (∀ j ≤ k, gklRho A b j ≠ 0) → (∀ j, j + 1 ≤ k → gklSigma A b (j + 1) ≠ 0) →
      (∀ i ≤ k, dotProduct (gklV A b i) (gklV A b i) = 1) ∧
      (∀ i j, i ≤ k → j ≤ k → i ≠ j → dotProduct (gklV A b i) (gklV A b j) = 0) ∧
      (∀ i ≤ k, dotProduct (gklU A b i) (gklU A b i) = 1) ∧
      (∀ i j, i ≤ k → j ≤ k → i ≠ j → dotProduct (gklU A b i) (gklU A b j) = 0) ∧
      (∀ i ≤ k, dotProduct (gklV A b i) (gklV A b (k + 1)) = 0)
  | 0, hρ, _ => by
      obtain ⟨hσ₀, -, hdotv0, -⟩ := norm_unit_vec_eq_one hb
      have hv0 : gklV A b 0 = (Real.sqrt (Matrix.vecL2NormSq b))⁻¹ • b := by
        simp [gklV, gklState, hσ₀]
      have hdotu0 := (gklU_normSq_eq_one_of_rho_ne_zero A b 0 (hρ 0 le_rfl)).2
      refine ⟨(fun i hi ↦ by obtain rfl : i = 0 := (by omega); rwa [hv0]),
        (fun i j hi hj hij ↦ absurd (by omega : i = j) hij),
        (fun i hi ↦ by obtain rfl : i = 0 := (by omega); exact hdotu0),
        (fun i j hi hj hij ↦ absurd (by omega : i = j) hij), fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := (by omega)
      by_cases hσ1 : gklSigma A b 1 = 0
      · rw [gklV_eq_zero_of_sigma_eq_zero A b (k := 1) le_rfl hσ1, dotProduct_zero]
      · have horth : dotProduct (gklV A b 0) (gklSigma A b 1 • gklV A b 1) = 0 := by
          rw [show gklSigma A b 1 • gklV A b 1 = A *ᵥ gklU A b 0 - gklRho A b 0 • gklV A b 0
            by rw [mulVec_gklU A b 0]; abel, dotProduct_sub, dotProduct_smul, smul_eq_mul,
            dotProduct_transpose_mulVec, transpose_mulVec_gklV_zero, smul_dotProduct, smul_eq_mul,
            hdotu0, hv0, hdotv0]; ring
        rw [dotProduct_smul, smul_eq_mul] at horth; exact (mul_eq_zero.mp horth).resolve_left hσ1
  | k + 1, hρ, hσ => by
      obtain ⟨hVnorm_k, hVorth_k, hUnorm_k, hUorth_k, hVnext_k⟩ :=
        gkl_orthonormal_aux A hb k (fun j hj ↦ hρ j (by omega)) (fun j hj ↦ hσ j (by omega))
      have hVunit_k1 := (gklV_normSq_eq_one_of_sigma_ne_zero A b (by omega) (hσ k le_rfl)).2
      have hUunit_k1 := (gklU_normSq_eq_one_of_rho_ne_zero A b (k + 1) (hρ (k + 1) le_rfl)).2
      have hVnorm : ∀ i ≤ k + 1, dotProduct (gklV A b i) (gklV A b i) = 1 := fun i hi ↦
        (eq_or_lt_of_le hi).elim (fun e ↦ e ▸ hVunit_k1) (fun _ ↦ hVnorm_k i (by omega))
      have hVorth := orthog_succ_step hVorth_k hVnext_k
      have hUnext_k : ∀ i ≤ k, dotProduct (gklU A b i) (gklU A b (k + 1)) = 0 := fun i hi ↦ by
        have horth : dotProduct (gklU A b i) (gklRho A b (k + 1) • gklU A b (k + 1)) = 0 := by
          rw [show gklRho A b (k + 1) • gklU A b (k + 1) =
              Aᵀ *ᵥ gklV A b (k + 1) - gklSigma A b (k + 1) • gklU A b k
              by rw [transpose_mulVec_gklV_succ A b k]; abel,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec,
            Matrix.transpose_transpose, mulVec_gklU A b i, add_dotProduct, smul_dotProduct,
            smul_dotProduct, smul_eq_mul, smul_eq_mul, hVnext_k i hi, mul_zero, zero_add]
          rcases eq_or_lt_of_le hi with rfl | _
          · simp [hVunit_k1, hUnorm_k i le_rfl]
          · simp [hVnext_k (i + 1) (by omega), hUorth_k i k hi le_rfl (by omega)]
        rw [dotProduct_smul, smul_eq_mul] at horth
        exact (mul_eq_zero.mp horth).resolve_left (hρ (k + 1) le_rfl)
      have hUnorm : ∀ i ≤ k + 1, dotProduct (gklU A b i) (gklU A b i) = 1 := fun i hi ↦
        (eq_or_lt_of_le hi).elim (fun e ↦ e ▸ hUunit_k1) (fun _ ↦ hUnorm_k i (by omega))
      have hUorth := orthog_succ_step hUorth_k hUnext_k
      refine ⟨hVnorm, hVorth, hUnorm, hUorth, fun i hi ↦ ?_⟩
      by_cases hσk2 : gklSigma A b (k + 2) = 0
      · rw [gklV_eq_zero_of_sigma_eq_zero A b (k := k + 2) (by omega) hσk2, dotProduct_zero]
      · have horth : dotProduct (gklV A b i) (gklSigma A b (k + 2) • gklV A b (k + 2)) = 0 := by
          rw [show gklSigma A b (k + 2) • gklV A b (k + 2) =
              A *ᵥ gklU A b (k + 1) - gklRho A b (k + 1) • gklV A b (k + 1)
              by rw [mulVec_gklU A b (k + 1)]; abel,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec]
          cases i with
          | zero => simp [transpose_mulVec_gklV_zero, smul_dotProduct,
              hUorth 0 (k + 1) (Nat.zero_le _) le_rfl (by omega),
              hVorth 0 (k + 1) (Nat.zero_le _) le_rfl (by omega)]
          | succ r =>
              rw [transpose_mulVec_gklV_succ, add_dotProduct, smul_dotProduct, smul_dotProduct,
                smul_eq_mul, smul_eq_mul, hUorth r (k + 1) (by omega) le_rfl (by omega),
                mul_zero, zero_add]
              rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hi) with rfl | _
              · simp [hUunit_k1, hVunit_k1]
              · simp [hUorth (r + 1) (k + 1) (by omega) le_rfl (by omega),
                  hVorth (r + 1) (k + 1) (by omega) le_rfl (by omega)]
        rw [dotProduct_smul, smul_eq_mul] at horth; exact (mul_eq_zero.mp horth).resolve_left hσk2

/-- **Bi-orthonormality of Golub–Kahan–Lanczos vectors prior to breakdown**: when `b ≠ 0`,
`ρ_1, ..., ρ_ℓ ≠ 0`, and `σ_2, ..., σ_ℓ ≠ 0`, we have `V_ℓᵀ * V_ℓ = 1`, `U_ℓᵀ * U_ℓ = 1`, and
`V_ℓᵀ *ᵥ v_{ℓ+1} = 0`. -/
theorem gkl_orthonormal {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    {b : m → ℝ} (hb : b ≠ 0) (ℓ : ℕ)
    (hρ : ∀ j < ℓ, gklRho A b j ≠ 0) (hσ : ∀ j, j + 1 < ℓ → gklSigma A b (j + 1) ≠ 0) :
    (gklBasisV A b ℓ)ᵀ * gklBasisV A b ℓ = 1 ∧
      (gklBasisU A b ℓ)ᵀ * gklBasisU A b ℓ = 1 ∧ (gklBasisV A b ℓ)ᵀ *ᵥ gklV A b ℓ = 0 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  · obtain ⟨hVnorm, hVorth, hUnorm, hUorth, hVnext⟩ :=
      gkl_orthonormal_aux A hb (ℓ - 1) (fun j hj ↦ hρ j (by omega)) (fun j hj ↦ hσ j (by omega))
    refine ⟨transpose_mul_basis_eq_one (gklV A b) hℓ hVnorm hVorth,
      transpose_mul_basis_eq_one (gklU A b) hℓ hUnorm hUorth, ?_⟩
    ext i; simp only [Matrix.mulVec, Matrix.transpose_apply, gklBasisV, Matrix.of_apply,
      Pi.zero_apply]; simpa only [Nat.sub_add_cancel hℓ] using hVnext i.1 (by omega)

/-- Forward bidiagonalization identity `A * U_ℓ = V_ℓ * C_ℓ + σ_{ℓ+1} v_{ℓ+1} e_ℓᵀ` (line 617). -/
theorem gkl_mul_U {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (ℓ : ℕ) :
    A * gklBasisU A b ℓ =
      gklBasisV A b ℓ * gklBidiag A b ℓ +
        if h : 0 < ℓ then
          gklSigma A b ℓ •
            Matrix.vecMulVec (gklV A b ℓ) (Pi.single ⟨ℓ - 1, Nat.sub_one_lt_of_lt h⟩ 1)
        else 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply]
  change (A *ᵥ gklU A b j.1) i = _; rw [mulVec_gklU A b j.1]
  have hmain : (∑ k : Fin ℓ, gklBasisV A b ℓ i k * gklBidiag A b ℓ k j) =
      (gklRho A b j.1 • gklV A b j.1 +
        if hj1 : j.1 + 1 < ℓ then gklSigma A b (j.1 + 1) • gklV A b (j.1 + 1) else 0) i := by
    have hdiag : gklBasisV A b ℓ i j * gklBidiag A b ℓ j j =
        (gklRho A b j.1 • gklV A b j.1) i := by simp [gklBasisV, gklBidiag, mul_comm]
    by_cases hj1 : j.1 + 1 < ℓ
    · let jNext : Fin ℓ := ⟨j.1 + 1, hj1⟩
      have hpair : (Finset.univ : Finset (Fin ℓ)).filter (fun k : Fin ℓ ↦ k = j ∨ k = jNext) =
          {j, jNext} := by ext k; simp
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin ℓ ↦ k = j ∨ k = jNext) fun k _ hk ↦ by
        by_contra hmem; push Not at hmem
        exact hk (by rw [gklBidiag, Matrix.lowerBidiag_apply_ne _ _
          ⟨Fin.val_ne_of_ne hmem.1, fun e ↦ hmem.2 (Fin.ext e)⟩, mul_zero])]
      rw [hpair, Finset.sum_pair (fun h ↦ by
        have := congrArg Fin.val h; dsimp [jNext] at this; omega), hdiag,
        dite_eq_left_of_eq_true (eq_true hj1)]
      have hsub' := Matrix.lowerBidiag_apply_subdiag (fun r : Fin ℓ ↦ gklRho A b r.1)
        (fun r : Fin (ℓ - 1) ↦ gklSigma A b (r.1 + 1)) ⟨j.1, by omega⟩
      dsimp only at hsub'
      simp only [gklBidiag, gklBasisV, jNext, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; rw [hsub']; ring
    · rw [Finset.sum_eq_single j (fun k _ hk ↦ by
          rw [gklBidiag, Matrix.lowerBidiag_apply_ne _ _ ⟨Fin.val_ne_of_ne hk, by omega⟩, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), hdiag,
        dite_eq_right_iff.mpr fun h ↦ absurd h hj1, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [hmain]; have hℓ : 0 < ℓ := Nat.zero_lt_of_lt j.2
  rw [dite_eq_left_of_eq_true (eq_true hℓ)]
  by_cases hj1 : j.1 + 1 < ℓ
  · have hjne : j ≠ ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩ := fun e ↦ by
      have := congrArg Fin.val e; dsimp at this; omega
    simp [hj1, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hjne]
  · rw [show j = ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩ from Fin.ext (by dsimp; omega)]
    simp [Matrix.vecMulVec_apply, Nat.sub_add_cancel hℓ, mul_comm]

/-- Adjoint bidiagonalization identity `Aᵀ * V_ℓ = U_ℓ * C_ℓᵀ` (line 618). -/
theorem gkl_transpose_mul_V {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (ℓ : ℕ) :
    Aᵀ * gklBasisV A b ℓ = gklBasisU A b ℓ * (gklBidiag A b ℓ)ᵀ := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; change (Aᵀ *ᵥ gklV A b j.1) i = _
  cases hjv : j.1 with
  | zero =>
      have hℓ : 0 < ℓ := hjv ▸ j.2
      rw [show j = ⟨0, hℓ⟩ from Fin.ext hjv, transpose_mulVec_gklV_zero,
        Finset.sum_eq_single ⟨0, hℓ⟩ (fun k _ hk ↦ by rw [Matrix.transpose_apply, gklBidiag,
          Matrix.lowerBidiag_apply_ne _ _ ⟨(Fin.val_ne_of_ne hk).symm, by dsimp; omega⟩, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [gklBasisU, gklBidiag, mul_comm]
  | succ r =>
      rw [show j = ⟨r + 1, hjv ▸ j.2⟩ from Fin.ext hjv, transpose_mulVec_gklV_succ]
      let jPrev : Fin ℓ := ⟨r, by omega⟩; let jCurr : Fin ℓ := ⟨r + 1, hjv ▸ j.2⟩
      have hpair : (Finset.univ : Finset (Fin ℓ)).filter
          (fun k : Fin ℓ ↦ k = jPrev ∨ k = jCurr) = {jPrev, jCurr} := by ext k; simp
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin ℓ ↦ k = jPrev ∨ k = jCurr) fun k _ hk ↦ by
        by_contra hmem; push Not at hmem
        have hk1 : k.1 ≠ r := fun e ↦ hmem.1 (Fin.ext e)
        have hk2 : k.1 ≠ r + 1 := fun e ↦ hmem.2 (Fin.ext e)
        exact hk (by rw [Matrix.transpose_apply, gklBidiag,
          Matrix.lowerBidiag_apply_ne _ _ ⟨by dsimp [jCurr]; omega, by dsimp [jCurr]; omega⟩,
          mul_zero])]
      rw [hpair, Finset.sum_pair (fun h ↦ by
        have := congrArg Fin.val h; dsimp [jPrev, jCurr] at this; omega)]
      have hsub' := Matrix.lowerBidiag_apply_subdiag (fun s : Fin ℓ ↦ gklRho A b s.1)
        (fun s : Fin (ℓ - 1) ↦ gklSigma A b (s.1 + 1)) ⟨r, by omega⟩
      simp only [Matrix.transpose_apply, gklBidiag, gklBasisU, jPrev, jCurr, Matrix.of_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.lowerBidiag_apply_self]
      rw [hsub']; ring

/-- **Normal-equation tridiagonalization `Eq. (21)` (lines 621–626)**:
`(A * Aᵀ) * V_ℓ = V_ℓ * (C_ℓ * C_ℓᵀ) + (σ_{ℓ+1} * ρ_ℓ) v_{ℓ+1} e_ℓᵀ`,
exhibiting `C_ℓ * C_ℓᵀ` as the Cholesky factorization of the Lanczos tridiagonal matrix. -/
theorem gkl_mul_transpose_mul_V {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (A * Aᵀ) * gklBasisV A b ℓ =
      gklBasisV A b ℓ * (gklBidiag A b ℓ * (gklBidiag A b ℓ)ᵀ) +
        (gklSigma A b ℓ * gklRho A b (ℓ - 1)) •
          Matrix.vecMulVec (gklV A b ℓ) (Pi.single ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩ 1) := by
  have hAU := gkl_mul_U A b ℓ; rw [dite_eq_left_of_eq_true (eq_true hℓ)] at hAU
  calc (A * Aᵀ) * gklBasisV A b ℓ
      = (A * gklBasisU A b ℓ) * (gklBidiag A b ℓ)ᵀ := by
          rw [Matrix.mul_assoc, gkl_transpose_mul_V, Matrix.mul_assoc]
    _ = gklBasisV A b ℓ * (gklBidiag A b ℓ * (gklBidiag A b ℓ)ᵀ) +
          gklSigma A b ℓ • Matrix.vecMulVec (gklV A b ℓ)
            (gklBidiag A b ℓ *ᵥ Pi.single ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩ 1) := by
          rw [hAU, Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul, vecMulVec_mul_transpose]
    _ = gklBasisV A b ℓ * (gklBidiag A b ℓ * (gklBidiag A b ℓ)ᵀ) +
          (gklSigma A b ℓ * gklRho A b (ℓ - 1)) •
            Matrix.vecMulVec (gklV A b ℓ) (Pi.single ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩ 1) := by
          rw [gklBidiag, Matrix.lowerBidiag_mulVec_single_last hℓ, Matrix.vecMulVec_smul, smul_smul]

/-- Symmetry and tridiagonality of the Cholesky product `C_ℓ * C_ℓᵀ` (line 627). -/
theorem isSymm_and_isTridiagonal_gklBidiag_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (ℓ : ℕ) :
    (gklBidiag A b ℓ * (gklBidiag A b ℓ)ᵀ).IsSymm ∧
      (gklBidiag A b ℓ * (gklBidiag A b ℓ)ᵀ).IsTridiagonal := by
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
  rw [Matrix.isTridiagonal_iff]; intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Matrix.transpose_apply]
  by_cases hik : i.1 = k.1 ∨ i.1 = k.1 + 1
  · rw [gklBidiag,
      Matrix.lowerBidiag_apply_ne _ _ ⟨show j.1 ≠ k.1 by omega, show j.1 ≠ k.1 + 1 by omega⟩,
      mul_zero]
  · push Not at hik; rw [gklBidiag, Matrix.lowerBidiag_apply_ne _ _ hik, zero_mul]

/-- **Residual norm identity for Golub–Kahan–Lanczos Wiener solve (lines 630–633)**:
if `(C_ℓ * C_ℓᵀ + 1) *ᵥ z = ‖b‖₂ e_1`, then
`‖b - (A * Aᵀ + 1) *ᵥ (V_ℓ *ᵥ z)‖₂ = σ_{ℓ+1} * ρ_ℓ * |z_last|`. -/
theorem gkl_residual_norm_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (b : m → ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) {z : Fin ℓ → ℝ}
    (hz : (gklBidiag A b ℓ * (gklBidiag A b ℓ)ᵀ + 1) *ᵥ z =
      Real.sqrt (Matrix.vecL2NormSq b) • Pi.single ⟨0, hℓ⟩ 1) :
    let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_one_lt_of_lt hℓ⟩
    Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b ℓ *ᵥ z))) =
      gklSigma A b ℓ * gklRho A b (ℓ - 1) * |z lastIdx| := by
  intro lastIdx; let V := gklBasisV A b ℓ; let C := gklBidiag A b ℓ
  have hVe0 : V *ᵥ Pi.single ⟨0, hℓ⟩ 1 = gklV A b 0 := by ext i; simp [V, gklBasisV]
  have hres : b - (A * Aᵀ + 1) *ᵥ (V *ᵥ z) =
      -(gklSigma A b ℓ * gklRho A b (ℓ - 1) * z lastIdx) • gklV A b ℓ := by
    have h1 : (A * Aᵀ + 1) *ᵥ (V *ᵥ z) =
        b + (gklSigma A b ℓ * gklRho A b (ℓ - 1) * z lastIdx) • gklV A b ℓ := by
      calc (A * Aᵀ + 1) *ᵥ (V *ᵥ z)
          = (V * (C * Cᵀ + 1) + (gklSigma A b ℓ * gklRho A b (ℓ - 1)) •
              Matrix.vecMulVec (gklV A b ℓ) (Pi.single lastIdx 1)) *ᵥ z := by
              rw [Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
                Matrix.mul_one, add_right_comm, gkl_mul_transpose_mul_V A b hℓ]
        _ = V *ᵥ ((C * Cᵀ + 1) *ᵥ z) +
              (gklSigma A b ℓ * gklRho A b (ℓ - 1) * z lastIdx) • gklV A b ℓ := by
              rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
                vecMulVec_mulVec_apply, single_dotProduct, one_mul, smul_smul]
        _ = b + (gklSigma A b ℓ * gklRho A b (ℓ - 1) * z lastIdx) • gklV A b ℓ := by
              rw [hz, Matrix.mulVec_smul, hVe0]; exact congrArg (· + _) (smul_gklV_zero A b)
    rw [h1]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hres, sqrt_vecL2NormSq_smul, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (gklSigma_nonneg A b ℓ), abs_of_nonneg (gklRho_nonneg A b (ℓ - 1))]
  by_cases hσℓ : gklSigma A b ℓ = 0
  · simp [hσℓ]
  · rw [(gklV_normSq_eq_one_of_sigma_ne_zero A b hℓ hσℓ).1, Real.sqrt_one, mul_one]

end Section52GolubKahanLanczos

/-! ### 5. Lean QR Pseudoinverse and Implicit Normal-Equation Solves (Section 5.3) -/

section Section53QRPseudoinverse

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Lean QR pseudoinverse formula (lines 643–650)**: if `L_θ = Q_θ * R_θ` where `Q_θ` has
orthonormal columns (`Q_θᵀ * Q_θ = 1`) and `R_θ` is invertible (`IsUnit R_θ`), then
`L_θ.pinv = R_θ⁻¹ * Q_θᵀ`. -/
theorem pinv_eq_inv_mul_transpose_of_qr [DecidableEq n]
    {L_θ Q_θ : Matrix m n ℝ} {R_θ : Matrix n n ℝ}
    (hQR : L_θ = Q_θ * R_θ) (hQ : Q_θᵀ * Q_θ = 1) (hR : IsUnit R_θ) :
    L_θ.pinv = R_θ⁻¹ * Q_θᵀ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det R_θ).mp hR
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_; subst hQR
  have hLG : (Q_θ * R_θ) * (R_θ⁻¹ * Q_θᵀ) = Q_θ * Q_θᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R_θ, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hGL : (R_θ⁻¹ * Q_θᵀ) * (Q_θ * R_θ) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q_θᵀ, hQ, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]
  refine ⟨?_, ?_, ?_, hGL ▸ Matrix.isHermitian_one⟩
  · rw [hLG]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q_θᵀ, hQ, Matrix.one_mul]
  · rw [hGL, Matrix.one_mul]
  · rw [hLG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Full column rank (`Function.Injective L_θ.mulVec`) implies invertibility of `L_θᵀ * L_θ`. -/
theorem isUnit_transpose_mul_self_of_mulVec_injective [DecidableEq n]
    {L_θ : Matrix m n ℝ} (hL : Function.Injective L_θ.mulVec) : IsUnit (L_θᵀ * L_θ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective L_θ).mpr hL

/-- Explicit normal-equation formula `L_θ.pinv = (L_θᵀ * L_θ)⁻¹ * L_θᵀ` for full column rank. -/
theorem pinv_eq_inv_transpose_mul_self_mul_transpose [DecidableEq n]
    {L_θ : Matrix m n ℝ} (hL : Function.Injective L_θ.mulVec) :
    L_θ.pinv = (L_θᵀ * L_θ)⁻¹ * L_θᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hL

/-- **Implicit normal-equation application of `L_θ.pinv` (lines 653–656)**: when `L_θ.mulVec` is
injective, `z = L_θ.pinv *ᵥ ξ` is the unique solution of `(L_θᵀ * L_θ) *ᵥ z = L_θᵀ *ᵥ ξ`. -/
theorem pinv_mulVec_iff_normal_eq
    {L_θ : Matrix m n ℝ} (hL : Function.Injective L_θ.mulVec) (ξ : m → ℝ) (z : n → ℝ) :
    z = L_θ.pinv *ᵥ ξ ↔ (L_θᵀ * L_θ) *ᵥ z = L_θᵀ *ᵥ ξ := by
  classical
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_mulVec_injective hL)
  rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, ← Matrix.mulVec_mulVec]
  exact ⟨fun hz ↦ by
      rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec],
    fun hz ↦ by
      rw [← Matrix.one_mulVec z, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec, hz]⟩

/-- Unique solvability of `(L_θᵀ * L_θ) *ᵥ z = L_θᵀ *ᵥ ξ` by `z = L_θ.pinv *ᵥ ξ`. -/
theorem existsUnique_normal_eq_pinv_mulVec
    {L_θ : Matrix m n ℝ} (hL : Function.Injective L_θ.mulVec) (ξ : m → ℝ) :
    ∃! z : n → ℝ, (L_θᵀ * L_θ) *ᵥ z = L_θᵀ *ᵥ ξ :=
  ⟨L_θ.pinv *ᵥ ξ, (pinv_mulVec_iff_normal_eq hL ξ _).mp rfl,
    fun _ hz ↦ (pinv_mulVec_iff_normal_eq hL ξ _).mpr hz⟩

/-- **Implicit normal-equation application of `(L_θ.pinv)ᵀ` (lines 657–660)**: when `L_θ.mulVec`
is injective and `z` solves `(L_θᵀ * L_θ) *ᵥ z = y`, one has `(L_θ.pinv)ᵀ *ᵥ y = L_θ *ᵥ z`. -/
theorem transpose_pinv_mulVec_eq_mulVec_of_normal_eq
    {L_θ : Matrix m n ℝ} (hL : Function.Injective L_θ.mulVec) {y z : n → ℝ}
    (hz : (L_θᵀ * L_θ) *ᵥ z = y) :
    (L_θ.pinv)ᵀ *ᵥ y = L_θ *ᵥ z ∧ ∃! w : n → ℝ, (L_θᵀ * L_θ) *ᵥ w = y := by
  classical
  have hu := isUnit_transpose_mul_self_of_mulVec_injective hL
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hpinvT : (L_θ.pinv)ᵀ = L_θ * (L_θᵀ * L_θ)⁻¹ := by
    rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hval : (L_θ.pinv)ᵀ *ᵥ y = L_θ *ᵥ z := by
    rw [hpinvT, ← hz, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one]
  exact ⟨hval, ⟨z, hz, fun w hw ↦ Matrix.mulVec_injective_iff_isUnit.mpr hu (hw.trans hz.symm)⟩⟩

end Section53QRPseudoinverse
end Papers.arxiv_2404_05956
