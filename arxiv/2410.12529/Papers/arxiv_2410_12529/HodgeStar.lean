module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v4),
   https://arxiv.org/abs/2410.12529v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12529.SchmidtDecomposition
public import Papers.arxiv_2410_12529.WedgeProduct

/-!
# Construction, Phase Invariance, and Involution of the Entanglement Hodge Star Operator

This module formalizes Section 3.1 of *Hodge Theory for Entanglement
Cohomology* (`arXiv:2410.12529v4`) under standard Lean axioms, re-exporting
`Papers.arxiv_2410_12529.SchmidtDecomposition` and `Papers.arxiv_2410_12529.WedgeProduct`:

1. **Support square-root and Moore–Penrose inverse square-root operators**:
   `supportSqrt` ($\rho^{1/2}$) and `supportInvSqrt` ($\rho^{-1/2}$) on the support subspace of a
   positive semidefinite matrix $\rho$, together with Hermiticity, support-projection absorption,
   and mutual inverse identities on $\mathrm{im}(\rho)$.
2. **Canonical partial isometry $\Phi_{\psi, I}$ across $(I, I^c)$ and basis/phase uniqueness**:
   `schmidtCutIsometry ψ I`, its polar decomposition $\Phi_{\psi, I} = \rho_I^{-1/2} M_{\psi, I}$,
   left and right partial-isometry identities $\Phi_{\psi, I} \Phi_{\psi, I}^\dagger = s_I$ and
   $\Phi_{\psi, I}^T \overline{\Phi_{\psi, I}} = s_{I^c}$, uniqueness
   `sum_mul_eq_schmidtCutIsometry_of_schmidt` across arbitrary orthonormal Schmidt decompositions,
   and complement symmetry `schmidtCutIsometry_compl_apply`.
3. **Componentwise Hodge star `hodgeStarComp`, Schmidt matrix elements, and phase invariance**:
   `hodgeStarComp ψ I A`, Schmidt-basis matrix elements `schmidtMatrixElem ψ I A a b`, support
   expansion `restrictOp_eq_sum_schmidtMatrixElem`, Parseval trace formula
   `trace_mul_conjTranspose_eq_sum_schmidtMatrixElem`, Schmidt-basis Hodge star expansion
   `hodgeStarComp_eq_sum_schmidt`, compensating-phase invariance `hodgeStarComp_phase_invariant`,
   and support restriction `restrictOp_reducedDensity_compl_hodgeStarComp`.
4. **Global Hodge star $\ast : \Omega^k(\rho) \to \Omega^{n-k}(\rho)$, semilinear equivalence, and
   graded involution**:
   subsystem index-set transport `castSubsysOp`, double componentwise Hodge star identity
   `castSubsysOp_hodgeStarComp_hodgeStarComp`, global conjugate-linear Hodge star `hodgeStar ψ k`,
   graded involution $\ast(\ast \omega) = (-1)^{k(n-k)} \omega$ (`hodgeStar_hodgeStar_coe`,
   `hodgeStar_hodgeStar`), and bundled conjugate-linear isomorphism `hodgeStarSemilinearEquiv`.

## Main declarations

- `Papers.arxiv-2410.12529.supportSqrt`, `Papers.arxiv-2410.12529.supportInvSqrt`
- `Papers.arxiv-2410.12529.schmidtCutIsometry`,
  `Papers.arxiv-2410.12529.schmidtCutIsometry_eq_supportInvSqrt_mul`,
  `Papers.arxiv-2410.12529.sum_mul_eq_schmidtCutIsometry_of_schmidt`,
  `Papers.arxiv-2410.12529.schmidtCutIsometry_compl_apply`
- `Papers.arxiv-2410.12529.hodgeStarComp`, `Papers.arxiv-2410.12529.schmidtMatrixElem`,
  `Papers.arxiv-2410.12529.restrictOp_eq_sum_schmidtMatrixElem`,
  `Papers.arxiv-2410.12529.trace_mul_conjTranspose_eq_sum_schmidtMatrixElem`,
  `Papers.arxiv-2410.12529.hodgeStarComp_eq_sum_schmidt`,
  `Papers.arxiv-2410.12529.hodgeStarComp_phase_invariant`
- `Papers.arxiv-2410.12529.castSubsysOp`,
  `Papers.arxiv-2410.12529.castSubsysOp_hodgeStarComp_hodgeStarComp`,
  `Papers.arxiv-2410.12529.hodgeStar`, `Papers.arxiv-2410.12529.hodgeStar_hodgeStar_coe`,
  `Papers.arxiv-2410.12529.hodgeStar_hodgeStar`,
  `Papers.arxiv-2410.12529.hodgeStarSemilinearEquiv`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 3.1 (`\label{sec:hodge_star}`, Construction of Hodge Star):
  - Line 977 and Equations (69)–(72): `schmidtCutIsometry`,
    `schmidtMatrixElem`, `restrictOp_eq_sum_schmidtMatrixElem`, `hodgeStarComp`,
    `hodgeStarComp_eq_sum_schmidt`, `hodgeStar`, `hodgeStarSemilinearEquiv`.
  - Equations (73)–(77):
    `sum_mul_eq_schmidtCutIsometry_of_schmidt`, `hodgeStarComp_phase_invariant`.
  - Equation (78): `castSubsysOp_hodgeStarComp_hodgeStarComp`, `hodgeStar_hodgeStar_coe`,
    `hodgeStar_hodgeStar`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2410_12529

/-! ### 1. Support Square-Root and Inverse Square-Root Operators -/
section SupportSqrt
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- The positive square root $\rho^{1/2} = \sum_a \sqrt{\lambda_a}\,\ket{\chi_a}\bra{\chi_a}$ of a
positive semidefinite matrix $\rho$ on its support subspace. -/
def supportSqrt {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : Matrix m m ℂ :=
  Matrix.supportIsometry hρ *
    Matrix.diagonal
      (fun k : Matrix.SupportIdx hρ ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ)) *
    (Matrix.supportIsometry hρ)ᴴ
theorem supportSqrt_def {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : supportSqrt hρ =
    Matrix.supportIsometry hρ *
      Matrix.diagonal
        (fun k : Matrix.SupportIdx hρ ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ)) *
      (Matrix.supportIsometry hρ)ᴴ := by rfl
/-- The Moore–Penrose inverse square root $\rho^{-1/2} = \sum_a \lambda_a^{-1/2}
\ket{\chi_a}\bra{\chi_a}$ of a positive semidefinite matrix $\rho$ on its support subspace. -/
def supportInvSqrt {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : Matrix m m ℂ :=
  Matrix.supportIsometry hρ *
    Matrix.diagonal
      (fun k : Matrix.SupportIdx hρ ↦ ((Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))⁻¹) *
    (Matrix.supportIsometry hρ)ᴴ
theorem supportInvSqrt_def {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) : supportInvSqrt hρ =
    Matrix.supportIsometry hρ *
      Matrix.diagonal
        (fun k : Matrix.SupportIdx hρ ↦ ((Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))⁻¹) *
      (Matrix.supportIsometry hρ)ᴴ := by rfl
@[simp] theorem supportSqrt_conjTranspose {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    (supportSqrt hρ)ᴴ = supportSqrt hρ := by
  rw [supportSqrt_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 2; ext a b; by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
@[simp] theorem supportInvSqrt_conjTranspose {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    (supportInvSqrt hρ)ᴴ = supportInvSqrt hρ := by
  rw [supportInvSqrt_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 2; ext a b; by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
/-- On the support of $\rho$, $\rho^{1/2} \rho^{-1/2} = s_\rho$. -/
theorem supportSqrt_mul_supportInvSqrt {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    supportSqrt hρ * supportInvSqrt hρ = supportProj ρ := by
  let W := Matrix.supportIsometry hρ
  let D : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal (fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))
  let Dinv : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal (fun k ↦ ((Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))⁻¹)
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρ
  have hDD : D * Dinv = 1 := by
    dsimp only [D, Dinv]; rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun k : Matrix.SupportIdx hρ ↦
        (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ) *
          ((Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))⁻¹) = fun _ ↦ 1 :=
      funext fun k ↦ mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr k.2)))
    rw [hfun, Matrix.diagonal_one]
  rw [supportSqrt_def, supportInvSqrt_def, supportProj_of_posSemidef hρ]
  calc (W * D * Wᴴ) * (W * Dinv * Wᴴ)
      = W * D * (Wᴴ * W) * Dinv * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (D * Dinv) * Wᴴ := by rw [hWW, Matrix.mul_one, Matrix.mul_assoc W D Dinv]
    _ = W * Wᴴ := by rw [hDD, Matrix.mul_one]
/-- On the support of $\rho$, $\rho^{-1/2} \rho^{1/2} = s_\rho$. -/
theorem supportInvSqrt_mul_supportSqrt {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    supportInvSqrt hρ * supportSqrt hρ = supportProj ρ := by
  have h := congrArg conjTranspose (supportSqrt_mul_supportInvSqrt hρ)
  simpa only [conjTranspose_mul, supportSqrt_conjTranspose, supportInvSqrt_conjTranspose,
    supportProj_conjTranspose] using h
/-- Squaring `supportSqrt hρ` recovers $\rho$. -/
theorem supportSqrt_mul_self {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    supportSqrt hρ * supportSqrt hρ = ρ := by
  let W := Matrix.supportIsometry hρ
  let D : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal (fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρ
  have hDD : D * D = Matrix.supportState hρ := by
    dsimp only [D]; rw [Matrix.diagonal_mul_diagonal, Matrix.supportState_eq_diagonal]
    congr 1; funext k; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt k.2)]; rfl
  rw [supportSqrt_def]
  calc (W * D * Wᴴ) * (W * D * Wᴴ)
      = W * D * (Wᴴ * W) * D * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (D * D) * Wᴴ := by rw [hWW, Matrix.mul_one, Matrix.mul_assoc W D D]
    _ = ρ := by rw [hDD, Matrix.supportIsometry_conj_supportState hρ]
@[simp] theorem supportProj_mul_supportSqrt {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    supportProj ρ * supportSqrt hρ = supportSqrt hρ := by
  let W := Matrix.supportIsometry hρ
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρ
  rw [supportSqrt_def, supportProj_of_posSemidef hρ]
  calc (W * Wᴴ) * (W *
        Matrix.diagonal (fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ)) * Wᴴ)
      = W * (Wᴴ * W) *
          Matrix.diagonal (fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ)) * Wᴴ := by
        simp only [Matrix.mul_assoc]
    _ = supportSqrt hρ := by rw [hWW, Matrix.mul_one]; rfl
@[simp] theorem supportSqrt_mul_supportProj {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    supportSqrt hρ * supportProj ρ = supportSqrt hρ := by
  have h := congrArg conjTranspose (supportProj_mul_supportSqrt hρ)
  simpa only [conjTranspose_mul, supportSqrt_conjTranspose, supportProj_conjTranspose] using h
@[simp] theorem supportProj_mul_supportInvSqrt {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    supportProj ρ * supportInvSqrt hρ = supportInvSqrt hρ := by
  let W := Matrix.supportIsometry hρ
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρ
  rw [supportInvSqrt_def, supportProj_of_posSemidef hρ]
  calc (W * Wᴴ) * (W *
        Matrix.diagonal (fun k ↦ ((Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))⁻¹) * Wᴴ)
      = W * (Wᴴ * W) *
          Matrix.diagonal (fun k ↦ ((Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ))⁻¹) *
          Wᴴ := by simp only [Matrix.mul_assoc]
    _ = supportInvSqrt hρ := by rw [hWW, Matrix.mul_one]; rfl
@[simp] theorem supportInvSqrt_mul_supportProj {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    supportInvSqrt hρ * supportProj ρ = supportInvSqrt hρ := by
  have h := congrArg conjTranspose (supportProj_mul_supportInvSqrt hρ)
  simpa only [conjTranspose_mul, supportInvSqrt_conjTranspose, supportProj_conjTranspose] using h
end SupportSqrt

/-! ### 2. Canonical Partial Isometry $\Phi_{\psi, I}$ Across $(I, I^c)$ and Basis Uniqueness -/
section SchmidtCutIsometry
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
private lemma map_star_mul {l₁ l₂ l₃ : Type*} [Fintype l₂] (A : Matrix l₁ l₂ ℂ)
    (B : Matrix l₂ l₃ ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]
/-- The canonical partial isometry $\Phi_{\psi, I} = \sum_{a=1}^{S_I}
\ket{\alpha_I}\otimes\ket{\alpha_{I^c}}$ across $(I, I^c)$ obtained by setting all positive Schmidt
coefficients of $\ket{\psi}$ to $1$. -/
def schmidtCutIsometry (ψ : FullState α) (I : Finset (Fin n)) :
    Matrix (SubsysIdx α I) (SubsysIdx α Iᶜ) ℂ :=
  Matrix.of fun x z ↦ ∑ a : SchmidtIdx ψ I, schmidtLeftVec ψ I a x * schmidtRightVec ψ I a z
theorem schmidtCutIsometry_def (ψ : FullState α) (I : Finset (Fin n)) : schmidtCutIsometry ψ I =
    Matrix.of fun x z ↦ ∑ a : SchmidtIdx ψ I, schmidtLeftVec ψ I a x * schmidtRightVec ψ I a z :=
  by rfl
@[simp, grind =] theorem schmidtCutIsometry_apply (ψ : FullState α) (I : Finset (Fin n))
    (x : SubsysIdx α I) (z : SubsysIdx α Iᶜ) : schmidtCutIsometry ψ I x z =
      ∑ a : SchmidtIdx ψ I, schmidtLeftVec ψ I a x * schmidtRightVec ψ I a z := by rfl
private theorem schmidtCutIsometry_eq_supportIsometry_mul_schmidtRightMatrix (ψ : FullState α)
    (I : Finset (Fin n)) : schmidtCutIsometry ψ I =
      Matrix.supportIsometry (pureReducedPosSemidef ψ I) * schmidtRightMatrix ψ I := by
  ext x z; simp [Matrix.mul_apply]
/-- Basis-independent polar-decomposition formula $\Phi_{\psi, I} = \rho_I^{-1/2} M_{\psi, I}$. -/
theorem schmidtCutIsometry_eq_supportInvSqrt_mul (ψ : FullState α) (I : Finset (Fin n)) :
    schmidtCutIsometry ψ I = supportInvSqrt (pureReducedPosSemidef ψ I) * stateCutMatrix ψ I := by
  rw [schmidtCutIsometry_eq_supportIsometry_mul_schmidtRightMatrix, schmidtRightMatrix_eq,
    supportInvSqrt_def]
  simp only [Matrix.mul_assoc]; rfl
/-- Polar factorization $M_{\psi, I} = \rho_I^{1/2} \Phi_{\psi, I}$. -/
theorem supportSqrt_mul_schmidtCutIsometry (ψ : FullState α) (I : Finset (Fin n)) :
    supportSqrt (pureReducedPosSemidef ψ I) * schmidtCutIsometry ψ I = stateCutMatrix ψ I := by
  rw [schmidtCutIsometry_eq_supportInvSqrt_mul, ← Matrix.mul_assoc,
    supportSqrt_mul_supportInvSqrt, ← reducedSupportProj_def, reducedSupportProj_mul_stateCutMatrix]
/-- Cross product $M_{\psi, I} \Phi_{\psi, I}^\dagger = \rho_I^{1/2}$. -/
theorem stateCutMatrix_mul_conjTranspose_schmidtCutIsometry (ψ : FullState α)
    (I : Finset (Fin n)) :
    stateCutMatrix ψ I * (schmidtCutIsometry ψ I)ᴴ = supportSqrt (pureReducedPosSemidef ψ I) := by
  rw [schmidtCutIsometry_eq_supportInvSqrt_mul, conjTranspose_mul,
    supportInvSqrt_conjTranspose, ← Matrix.mul_assoc,
    ← reducedDensity_pureDensityMatrix_eq_mul_conjTranspose]
  conv_lhs => lhs; rw [← supportSqrt_mul_self (pureReducedPosSemidef ψ I)]
  rw [Matrix.mul_assoc, supportSqrt_mul_supportInvSqrt, supportSqrt_mul_supportProj]
/-- Left partial-isometry identity $\Phi_{\psi, I} \Phi_{\psi, I}^\dagger = s_I$. -/
@[simp] theorem schmidtCutIsometry_mul_conjTranspose (ψ : FullState α) (I : Finset (Fin n)) :
    schmidtCutIsometry ψ I * (schmidtCutIsometry ψ I)ᴴ =
      reducedSupportProj (pureDensityMatrix ψ) I := by
  rw [schmidtCutIsometry_eq_supportIsometry_mul_schmidtRightMatrix, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (schmidtRightMatrix ψ I),
    schmidtRightMatrix_mul_conjTranspose, Matrix.one_mul,
    ← supportProj_of_posSemidef (pureReducedPosSemidef ψ I), reducedSupportProj_def]
/-- Right partial-isometry identity $\Phi_{\psi, I}^T \overline{\Phi_{\psi, I}} = s_{I^c}$. -/
theorem transpose_schmidtCutIsometry_mul_map_star (ψ : FullState α) (I : Finset (Fin n)) :
    (schmidtCutIsometry ψ I)ᵀ * (schmidtCutIsometry ψ I).map star =
      reducedSupportProj (pureDensityMatrix ψ) Iᶜ := by
  let W := Matrix.supportIsometry (pureReducedPosSemidef ψ I)
  let R := schmidtRightMatrix ψ I
  have hWTW : Wᵀ * W.map star = 1 := by
    have h :=
      congrArg transpose (Matrix.conjTranspose_mul_supportIsometry (pureReducedPosSemidef ψ I))
    simpa only [transpose_mul, conjTranspose_transpose, transpose_one] using h
  rw [schmidtCutIsometry_eq_supportIsometry_mul_schmidtRightMatrix, transpose_mul, map_star_mul,
    reducedSupportProj_compl_eq_sum_schmidtRightVec]
  have hmul : Rᵀ * Wᵀ * (W.map star * R.map star) = Rᵀ * R.map star := by
    calc Rᵀ * Wᵀ * (W.map star * R.map star)
        = Rᵀ * (Wᵀ * W.map star) * R.map star := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * R.map star := by rw [hWTW, Matrix.mul_one]
  rw [hmul]; ext z₁ z₂; simp [R, Matrix.mul_apply, Matrix.sum_apply]
@[simp] theorem transpose_schmidtCutIsometry_mul_map_starRingEnd (ψ : FullState α)
    (I : Finset (Fin n)) :
    (schmidtCutIsometry ψ I)ᵀ * (schmidtCutIsometry ψ I).map (starRingEnd ℂ) =
      reducedSupportProj (pureDensityMatrix ψ) Iᶜ := by
  simpa only [RCLike.star_def] using transpose_schmidtCutIsometry_mul_map_star ψ I
@[simp] theorem reducedSupportProj_mul_schmidtCutIsometry (ψ : FullState α) (I : Finset (Fin n)) :
    reducedSupportProj (pureDensityMatrix ψ) I * schmidtCutIsometry ψ I = schmidtCutIsometry ψ I :=
  by rw [schmidtCutIsometry_eq_supportInvSqrt_mul, ← Matrix.mul_assoc, reducedSupportProj_def,
    supportProj_mul_supportInvSqrt]
@[simp] theorem schmidtCutIsometry_mul_transpose_reducedSupportProj_compl (ψ : FullState α)
    (I : Finset (Fin n)) :
    schmidtCutIsometry ψ I * (reducedSupportProj (pureDensityMatrix ψ) Iᶜ)ᵀ =
      schmidtCutIsometry ψ I := by
  have h1 : (schmidtCutIsometry ψ I * (schmidtCutIsometry ψ I)ᴴ) * schmidtCutIsometry ψ I =
      schmidtCutIsometry ψ I := by
    rw [schmidtCutIsometry_mul_conjTranspose, reducedSupportProj_mul_schmidtCutIsometry]
  have h2 : (schmidtCutIsometry ψ I)ᴴ * schmidtCutIsometry ψ I =
      (reducedSupportProj (pureDensityMatrix ψ) Iᶜ)ᵀ := by
    have h := congrArg transpose (transpose_schmidtCutIsometry_mul_map_star ψ I)
    ext z₁ z₂
    have hz := congr_fun₂ h z₁ z₂
    simp only [transpose_apply, Matrix.mul_apply, map_apply] at hz
    simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply]
    rw [← hz]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rwa [Matrix.mul_assoc, h2] at h1
@[simp] theorem reducedSupportProj_compl_mul_transpose_schmidtCutIsometry (ψ : FullState α)
    (I : Finset (Fin n)) :
    reducedSupportProj (pureDensityMatrix ψ) Iᶜ * (schmidtCutIsometry ψ I)ᵀ =
      (schmidtCutIsometry ψ I)ᵀ := by
  have h := congrArg transpose (schmidtCutIsometry_mul_transpose_reducedSupportProj_compl ψ I)
  simpa only [transpose_mul, transpose_transpose] using h
theorem map_star_schmidtCutIsometry_mul_reducedSupportProj_compl (ψ : FullState α)
    (I : Finset (Fin n)) :
    (schmidtCutIsometry ψ I).map star * reducedSupportProj (pureDensityMatrix ψ) Iᶜ =
      (schmidtCutIsometry ψ I).map star := by
  have h := congrArg conjTranspose
    (reducedSupportProj_compl_mul_transpose_schmidtCutIsometry ψ I)
  simpa only [conjTranspose_mul, reducedSupportProj_conjTranspose, transpose_conjTranspose] using h
@[simp] theorem map_starRingEnd_schmidtCutIsometry_mul_reducedSupportProj_compl (ψ : FullState α)
    (I : Finset (Fin n)) :
    (schmidtCutIsometry ψ I).map (starRingEnd ℂ) * reducedSupportProj (pureDensityMatrix ψ) Iᶜ =
      (schmidtCutIsometry ψ I).map (starRingEnd ℂ) := by
  simpa only [RCLike.star_def] using map_star_schmidtCutIsometry_mul_reducedSupportProj_compl ψ I
/-- **Uniqueness and Basis/Phase Invariance of `schmidtCutIsometry`**: for any orthonormal Schmidt
decomposition $(M_{\psi, I})_{x, z} = \sum_{b \in \iota} \mu_b u_b(x) v_b(z)$ with strictly
positive singular values $\mu_b > 0$ and orthonormal families $\{u_b\} \subset \mathcal{H}_I$ and
$\{v_b\} \subset \mathcal{H}_{I^c}$, the unweighted sum $\sum_{b \in \iota} u_b(x) v_b(z)$
coincides with `schmidtCutIsometry ψ I x z`. -/
theorem sum_mul_eq_schmidtCutIsometry_of_schmidt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : FullState α) (I : Finset (Fin n)) (μ : ι → ℝ) (u : ι → SubsysState α I)
    (v : ι → SubsysState α Iᶜ) (hμ : ∀ b, 0 < μ b)
    (hu : ∀ b₁ b₂, star (u b₁) ⬝ᵥ u b₂ = if b₁ = b₂ then 1 else 0)
    (hv : ∀ b₁ b₂, star (v b₁) ⬝ᵥ v b₂ = if b₁ = b₂ then 1 else 0)
    (hM : ∀ x z, stateCutMatrix ψ I x z = ∑ b : ι, (μ b : ℂ) * u b x * v b z)
    (x : SubsysIdx α I) (z : SubsysIdx α Iᶜ) :
    ∑ b : ι, u b x * v b z = schmidtCutIsometry ψ I x z := by
  let U : Matrix (SubsysIdx α I) ι ℂ := Matrix.of fun x' b ↦ u b x'
  let V : Matrix ι (SubsysIdx α Iᶜ) ℂ := Matrix.of fun b z' ↦ v b z'
  let Dμ : Matrix ι ι ℂ := Matrix.diagonal (fun b ↦ (μ b : ℂ))
  let DμInvSq : Matrix ι ι ℂ := Matrix.diagonal (fun b ↦ (((μ b : ℂ) ^ 2))⁻¹)
  let hρI := pureReducedPosSemidef ψ I
  let W := Matrix.supportIsometry hρI
  let D : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a ↦ (schmidtCoeff ψ I a : ℂ))
  let Dinv : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a ↦ ((schmidtCoeff ψ I a : ℂ))⁻¹)
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρI
  have hUHU : Uᴴ * U = 1 := by
    ext b₁ b₂
    simpa only [U, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      dotProduct, Pi.star_apply] using hu b₁ b₂
  have hVVH : V * Vᴴ = 1 := by
    ext b₁ b₂
    have h := hv b₂ b₁
    simp only [dotProduct, Pi.star_apply] at h
    simp only [V, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    calc ∑ z', v b₁ z' * star (v b₂ z')
        = ∑ z', star (v b₂ z') * v b₁ z' := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = if b₂ = b₁ then 1 else 0 := h
      _ = if b₁ = b₂ then 1 else 0 := if_congr eq_comm rfl rfl
  have hM_eq : stateCutMatrix ψ I = U * Dμ * V := by
    ext x' z'; rw [hM x' z', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [U, V, Dμ]; rw [Matrix.mul_diagonal]; simp only [Matrix.of_apply]; ring
  have hDμH : Dμᴴ = Dμ := by
    ext b₁ b₂; dsimp only [Dμ]; by_cases h12 : b₁ = b₂
    · subst h12; simp
    · have h21 : b₂ ≠ b₁ := Ne.symm h12; simp [h12, h21]
  have hρI_eq : reducedDensity (pureDensityMatrix ψ) I = U * (Dμ * Dμ) * Uᴴ := by
    rw [reducedDensity_pureDensityMatrix_eq_mul_conjTranspose, hM_eq]
    calc (U * Dμ * V) * (U * Dμ * V)ᴴ
        = U * Dμ * (V * Vᴴ) * Dμᴴ * Uᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = U * (Dμ * Dμ) * Uᴴ := by rw [hVVH, Matrix.mul_one, hDμH, Matrix.mul_assoc U Dμ Dμ]
  have hρI_mul_U : reducedDensity (pureDensityMatrix ψ) I * U = U * (Dμ * Dμ) := by
    rw [hρI_eq, Matrix.mul_assoc, hUHU, Matrix.mul_one]
  have hsI_mul_U : reducedSupportProj (pureDensityMatrix ψ) I * U = U := by
    rw [reducedSupportProj_def, (supportProj_mul_eq_self_iff hρI U).mpr]
    refine ⟨U * DμInvSq, ?_⟩
    rw [← Matrix.mul_assoc, hρI_mul_U, Matrix.mul_assoc]
    have hDD : (Dμ * Dμ) * DμInvSq = 1 := by
      dsimp only [Dμ, DμInvSq]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      have hfun : (fun b : ι ↦ (μ b : ℂ) * (μ b : ℂ) * (((μ b : ℂ) ^ 2))⁻¹) = fun _ ↦ 1 := by
        ext b; rw [← sq]
        exact mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (hμ b))))
      rw [hfun, Matrix.diagonal_one]
    rw [hDD, Matrix.mul_one]
  have hWH_ρI : Wᴴ * reducedDensity (pureDensityMatrix ψ) I = (D * D) * Wᴴ := by
    have h1 := supportSqrt_mul_self hρI
    rw [supportSqrt_def] at h1
    have hD_eq : Matrix.diagonal
        (fun k : Matrix.SupportIdx hρI ↦ (Real.sqrt (hρI.isHermitian.eigenvalues k.1) : ℂ)) = D :=
      rfl
    rw [hD_eq] at h1
    calc Wᴴ * reducedDensity (pureDensityMatrix ψ) I
        = Wᴴ * ((W * D * Wᴴ) * (W * D * Wᴴ)) := by conv_lhs => rhs; rw [← h1]
      _ = (Wᴴ * W) * D * (Wᴴ * W) * D * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = (D * D) * Wᴴ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  have hcomm_sq : (D * D) * (Wᴴ * U) = (Wᴴ * U) * (Dμ * Dμ) := by
    calc (D * D) * (Wᴴ * U)
        = (Wᴴ * reducedDensity (pureDensityMatrix ψ) I) * U := by rw [← Matrix.mul_assoc, hWH_ρI]
      _ = (Wᴴ * U) * (Dμ * Dμ) := by rw [Matrix.mul_assoc, hρI_mul_U, Matrix.mul_assoc]
  have hDinv_WH_U_Dμ : Dinv * (Wᴴ * U) * Dμ = Wᴴ * U := by
    ext a b
    have hab := congr_fun₂ hcomm_sq a b
    dsimp only [D, Dinv, Dμ] at hab ⊢
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul_diagonal,
      Matrix.mul_diagonal] at hab
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hzero : (Wᴴ * U) a b = 0
    · simp [hzero]
    · have hsq_c : (schmidtCoeff ψ I a : ℂ) * (schmidtCoeff ψ I a : ℂ) =
          (μ b : ℂ) * (μ b : ℂ) := mul_right_cancel₀ hzero (by simpa [mul_comm] using hab)
      have hsq_r : schmidtCoeff ψ I a * schmidtCoeff ψ I a = μ b * μ b := by exact_mod_cast hsq_c
      have heq_r : schmidtCoeff ψ I a = μ b := by
        have hpos1 := schmidtCoeff_pos ψ I a; have hpos2 := hμ b; nlinarith
      rw [heq_r]
      have hne : (μ b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hμ b))
      rw [mul_comm ((μ b : ℂ))⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hPhi : schmidtCutIsometry ψ I = U * V := by
    rw [schmidtCutIsometry_eq_supportInvSqrt_mul, hM_eq, supportInvSqrt_def]
    have hDinv_eq : Matrix.diagonal
        (fun k : Matrix.SupportIdx hρI ↦
          ((Real.sqrt (hρI.isHermitian.eigenvalues k.1) : ℂ))⁻¹) = Dinv := rfl
    rw [hDinv_eq]
    calc (W * Dinv * Wᴴ) * (U * Dμ * V)
        = W * (Dinv * (Wᴴ * U) * Dμ) * V := by simp only [Matrix.mul_assoc]
      _ = (W * Wᴴ) * U * V := by rw [hDinv_WH_U_Dμ]; simp only [Matrix.mul_assoc]
      _ = U * V := by rw [← supportProj_of_posSemidef hρI, ← reducedSupportProj_def, hsI_mul_U]
  have hxz := congr_fun₂ hPhi x z; rw [hxz, Matrix.mul_apply]; rfl
/-- Complement symmetry of the canonical partial isometry: $\Phi_{\psi, I^c}(z, x) =
\Phi_{\psi, I}(x, z)$ up to `subsysComplComplEquiv`. -/
theorem schmidtCutIsometry_compl_apply (ψ : FullState α) (I : Finset (Fin n))
    (z : SubsysIdx α Iᶜ) (x : SubsysIdx α Iᶜᶜ) :
    schmidtCutIsometry ψ Iᶜ z x = schmidtCutIsometry ψ I (subsysComplComplEquiv I x) z := by
  have h :=
    sum_mul_eq_schmidtCutIsometry_of_schmidt ψ Iᶜ (schmidtCoeff ψ I) (schmidtRightVec ψ I)
      (fun a x' ↦ schmidtLeftVec ψ I a (subsysComplComplEquiv I x'))
      (schmidtCoeff_pos ψ I) (dotProduct_star_schmidtRightVec ψ I)
      (fun a₁ a₂ ↦ by
        rw [← dotProduct_star_schmidtLeftVec ψ I a₁ a₂]; simp only [dotProduct, Pi.star_apply]
        exact Equiv.sum_comp (subsysComplComplEquiv I)
          fun y ↦ star (schmidtLeftVec ψ I a₁ y) * schmidtLeftVec ψ I a₂ y)
      (fun z' x' ↦ by
        rw [stateCutMatrix_compl_apply, stateCutMatrix_eq_sum_schmidt]
        exact Finset.sum_congr rfl fun a _ ↦ by ring)
      z x
  rw [← h, schmidtCutIsometry_apply]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
end SchmidtCutIsometry

/-! ### 3. Componentwise Hodge Star, Schmidt Matrix Elements, and Phase Invariance -/
section ComponentwiseHodgeStar
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
private lemma sum_swap_pair {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] (f : ι₁ → ι₂ → κ₁ → κ₂ → ℂ) :
    (∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, f i₁ i₂ k₁ k₂) =
      ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ i₂ : ι₂, ∑ i₁ : ι₁, f i₁ i₂ k₁ k₂ := by
  calc (∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, f i₁ i₂ k₁ k₂)
      = ∑ i₂ : ι₂, ∑ i₁ : ι₁, ∑ k₁ : κ₁, ∑ k₂ : κ₂, f i₁ i₂ k₁ k₂ := Finset.sum_comm
    _ = ∑ i₂ : ι₂, ∑ k₁ : κ₁, ∑ i₁ : ι₁, ∑ k₂ : κ₂, f i₁ i₂ k₁ k₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k₁ : κ₁, ∑ i₂ : ι₂, ∑ i₁ : ι₁, ∑ k₂ : κ₂, f i₁ i₂ k₁ k₂ := Finset.sum_comm
    _ = ∑ k₁ : κ₁, ∑ i₂ : ι₂, ∑ k₂ : κ₂, ∑ i₁ : ι₁, f i₁ i₂ k₁ k₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ i₂ : ι₂, ∑ i₁ : ι₁, f i₁ i₂ k₁ k₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
/-- Componentwise Hodge star operator $A \mapsto (-1)^{\sigma(I, I^c)} \Phi_{\psi, I}^T \overline{A}
\overline{\Phi_{\psi, I}}$ sending an operator $A$ on subsystem $I$ to an operator on the
complementary subsystem $I^c$. -/
def hodgeStarComp (ψ : FullState α) (I : Finset (Fin n)) (A : SubsysOp α I) : SubsysOp α Iᶜ :=
  (shuffleSign I Iᶜ : ℂ) •
    ((schmidtCutIsometry ψ I)ᵀ * A.map star * (schmidtCutIsometry ψ I).map star)
theorem hodgeStarComp_def (ψ : FullState α) (I : Finset (Fin n)) (A : SubsysOp α I) :
    hodgeStarComp ψ I A = (shuffleSign I Iᶜ : ℂ) •
      ((schmidtCutIsometry ψ I)ᵀ * A.map star * (schmidtCutIsometry ψ I).map star) := by rfl
@[simp] theorem hodgeStarComp_zero (ψ : FullState α) (I : Finset (Fin n)) :
    hodgeStarComp ψ I 0 = 0 := by simp [hodgeStarComp_def]
theorem hodgeStarComp_add (ψ : FullState α) (I : Finset (Fin n)) (A B : SubsysOp α I) :
    hodgeStarComp ψ I (A + B) = hodgeStarComp ψ I A + hodgeStarComp ψ I B := by
  have hmap : (A + B).map star = A.map star + B.map star := by ext; simp
  rw [hodgeStarComp_def, hodgeStarComp_def, hodgeStarComp_def, hmap, Matrix.mul_add,
    Matrix.add_mul, smul_add]
theorem hodgeStarComp_sub (ψ : FullState α) (I : Finset (Fin n)) (A B : SubsysOp α I) :
    hodgeStarComp ψ I (A - B) = hodgeStarComp ψ I A - hodgeStarComp ψ I B := by
  have hmap : (A - B).map star = A.map star - B.map star := by ext; simp
  rw [hodgeStarComp_def, hodgeStarComp_def, hodgeStarComp_def, hmap, Matrix.mul_sub,
    Matrix.sub_mul, smul_sub]
theorem hodgeStarComp_neg (ψ : FullState α) (I : Finset (Fin n)) (A : SubsysOp α I) :
    hodgeStarComp ψ I (-A) = -hodgeStarComp ψ I A := by
  have hmap : (-A).map star = -A.map star := by ext; simp
  rw [hodgeStarComp_def, hodgeStarComp_def, hmap, Matrix.mul_neg, Matrix.neg_mul, smul_neg]
theorem hodgeStarComp_smul (ψ : FullState α) (I : Finset (Fin n)) (c : ℂ) (A : SubsysOp α I) :
    hodgeStarComp ψ I (c • A) = star c • hodgeStarComp ψ I A := by
  have hmap : (c • A).map star = star c • A.map star := by ext; simp
  rw [hodgeStarComp_def, hodgeStarComp_def, hmap, Matrix.mul_smul, Matrix.smul_mul,
    smul_comm (shuffleSign I Iᶜ : ℂ) (star c)]
/-- Matrix element $(\omega_I)_{a, b} = \bra{\alpha_I} A \ket{\beta_I}$ of a subsystem operator $A$
in the left Schmidt basis $\{\ket{\alpha_I}\}$. -/
def schmidtMatrixElem (ψ : FullState α) (I : Finset (Fin n)) (A : SubsysOp α I)
    (a b : SchmidtIdx ψ I) : ℂ :=
  ∑ x : SubsysIdx α I, ∑ y : SubsysIdx α I,
    star (schmidtLeftVec ψ I a x) * A x y * schmidtLeftVec ψ I b y
theorem schmidtMatrixElem_def (ψ : FullState α) (I : Finset (Fin n)) (A : SubsysOp α I)
    (a b : SchmidtIdx ψ I) : schmidtMatrixElem ψ I A a b =
      ∑ x : SubsysIdx α I, ∑ y : SubsysIdx α I,
        star (schmidtLeftVec ψ I a x) * A x y * schmidtLeftVec ψ I b y := by rfl
private theorem conjTranspose_supportIsometry_mul_apply (ψ : FullState α) (I : Finset (Fin n))
    (A : SubsysOp α I) (a b : SchmidtIdx ψ I) :
    ((Matrix.supportIsometry (pureReducedPosSemidef ψ I))ᴴ * A *
        Matrix.supportIsometry (pureReducedPosSemidef ψ I)) a b =
      schmidtMatrixElem ψ I A a b := by
  simp only [Matrix.mul_apply, conjTranspose_apply, schmidtMatrixElem_def, schmidtLeftVec_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
@[simp] theorem schmidtMatrixElem_restrictOp (ψ : FullState α) (I : Finset (Fin n))
    (A : SubsysOp α I) (a b : SchmidtIdx ψ I) :
    schmidtMatrixElem ψ I (restrictOp (reducedDensity (pureDensityMatrix ψ) I) A) a b =
      schmidtMatrixElem ψ I A a b := by
  let hρI := pureReducedPosSemidef ψ I
  let W := Matrix.supportIsometry hρI
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρI
  rw [← conjTranspose_supportIsometry_mul_apply, ← conjTranspose_supportIsometry_mul_apply]
  have hmat : Wᴴ * restrictOp (reducedDensity (pureDensityMatrix ψ) I) A * W = Wᴴ * A * W := by
    rw [restrictOp_def, supportProj_of_posSemidef hρI]
    calc Wᴴ * ((W * Wᴴ) * A * (W * Wᴴ)) * W
        = (Wᴴ * W) * Wᴴ * A * W * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * A * W := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  exact congr_fun₂ hmat a b
/-- Expansion of a restricted operator $A|_{\rho_I} = \sum_{a, b} \bra{\alpha_I} A \ket{\beta_I}
\ket{\alpha_I}\bra{\beta_I}$ in the left Schmidt basis. -/
theorem restrictOp_eq_sum_schmidtMatrixElem (ψ : FullState α) (I : Finset (Fin n))
    (A : SubsysOp α I) (x y : SubsysIdx α I) :
    restrictOp (reducedDensity (pureDensityMatrix ψ) I) A x y =
      ∑ a : SchmidtIdx ψ I, ∑ b : SchmidtIdx ψ I,
        schmidtMatrixElem ψ I A a b * schmidtLeftVec ψ I a x * star (schmidtLeftVec ψ I b y) := by
  rw [restrictOp_def, ← reducedSupportProj_def, reducedSupportProj_eq_sum_schmidtLeftVec]
  simp only [Matrix.mul_apply, Matrix.sum_apply, pureDensityMatrix_apply, schmidtMatrixElem_def,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap_pair]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring
/-- Parseval identity in the left Schmidt basis: for restricted subsystem operators
$A, B \in \Omega^{|I|}(\rho_I)$, $\mathrm{Tr}(A B^\dagger) = \sum_{a, b} A_{a, b}
\overline{B_{a, b}}$. -/
theorem trace_mul_conjTranspose_eq_sum_schmidtMatrixElem (ψ : FullState α) (I : Finset (Fin n))
    {A B : SubsysOp α I} (hA : A ∈ SubsysFormSubmodule (pureDensityMatrix ψ) I)
    (hB : B ∈ SubsysFormSubmodule (pureDensityMatrix ψ) I) :
    (A * Bᴴ).trace = ∑ a : SchmidtIdx ψ I, ∑ b : SchmidtIdx ψ I,
      schmidtMatrixElem ψ I A a b * star (schmidtMatrixElem ψ I B a b) := by
  let hρI := pureReducedPosSemidef ψ I
  let W := Matrix.supportIsometry hρI
  let MA := Wᴴ * A * W
  let MB := Wᴴ * B * W
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρI
  have hA_eq : A = W * MA * Wᴴ := by
    calc A = restrictOp (reducedDensity (pureDensityMatrix ψ) I) A :=
          (mem_subsysFormSubmodule_iff.mp hA).symm
      _ = (W * Wᴴ) * A * (W * Wᴴ) := by rw [restrictOp_def, supportProj_of_posSemidef hρI]
      _ = W * MA * Wᴴ := by dsimp only [MA]; simp only [Matrix.mul_assoc]
  have hB_eq : B = W * MB * Wᴴ := by
    calc B = restrictOp (reducedDensity (pureDensityMatrix ψ) I) B :=
          (mem_subsysFormSubmodule_iff.mp hB).symm
      _ = (W * Wᴴ) * B * (W * Wᴴ) := by rw [restrictOp_def, supportProj_of_posSemidef hρI]
      _ = W * MB * Wᴴ := by dsimp only [MB]; simp only [Matrix.mul_assoc]
  have htr : (A * Bᴴ).trace = (MA * MBᴴ).trace := by
    conv_lhs => rw [hA_eq, hB_eq]
    have hmul : (W * MA * Wᴴ) * (W * MB * Wᴴ)ᴴ = W * (MA * MBᴴ) * Wᴴ := by
      calc (W * MA * Wᴴ) * (W * MB * Wᴴ)ᴴ
          = W * MA * (Wᴴ * W) * MBᴴ * Wᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = W * (MA * MBᴴ) * Wᴴ := by
            rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [conjTranspose_apply]
  dsimp only [MA, MB, W]
  rw [conjTranspose_supportIsometry_mul_apply, conjTranspose_supportIsometry_mul_apply]
/-- **Schmidt-Basis Expansion of the Hodge Star**: $(\ast \omega)_{I^c} = \sum_{a, b = 1}^{S_I}
(-1)^\sigma \overline{(\omega_I)_{a, b}} \ket{\alpha_{I^c}}\bra{\beta_{I^c}}$. -/
theorem hodgeStarComp_eq_sum_schmidt (ψ : FullState α) (I : Finset (Fin n)) (A : SubsysOp α I)
    (z₁ z₂ : SubsysIdx α Iᶜ) : hodgeStarComp ψ I A z₁ z₂ = (shuffleSign I Iᶜ : ℂ) *
      ∑ a : SchmidtIdx ψ I, ∑ b : SchmidtIdx ψ I,
        star (schmidtMatrixElem ψ I A a b) * schmidtRightVec ψ I a z₁ *
          star (schmidtRightVec ψ I b z₂) := by
  let W := Matrix.supportIsometry (pureReducedPosSemidef ψ I)
  let R := schmidtRightMatrix ψ I
  let M := Wᴴ * A * W
  have hWT : Wᵀ = Wᴴ.map star := by ext a x; simp
  have hmat : (schmidtCutIsometry ψ I)ᵀ * A.map star * (schmidtCutIsometry ψ I).map star =
      Rᵀ * M.map star * R.map star := by
    calc (schmidtCutIsometry ψ I)ᵀ * A.map star * (schmidtCutIsometry ψ I).map star
        = Rᵀ * (Wᴴ.map star * (A.map star * W.map star)) * R.map star := by
          rw [schmidtCutIsometry_eq_supportIsometry_mul_schmidtRightMatrix, transpose_mul,
            map_star_mul, hWT]
          simp only [Matrix.mul_assoc]; rfl
      _ = Rᵀ * M.map star * R.map star := by
          dsimp only [M]
          rw [← map_star_mul A W, ← map_star_mul Wᴴ (A * W), Matrix.mul_assoc Wᴴ A W]
  rw [hodgeStarComp_def, hmat, Matrix.smul_apply, smul_eq_mul]; congr 1
  simp only [R, Matrix.mul_apply, transpose_apply, map_apply, schmidtRightMatrix_apply,
    Finset.sum_mul]
  dsimp only [M, W]
  simp_rw [conjTranspose_supportIsometry_mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
/-- **Phase-Rotation Invariance of the Schmidt-Basis Hodge Star Expansion**: rotating the Schmidt
bases by compensating phases $\ket{\tilde{\alpha}_I} = e^{i\theta_a}\ket{\alpha_I}$ and
$\ket{\tilde{\alpha}_{I^c}} = e^{-i\theta_a}\ket{\alpha_{I^c}}$ leaves the Hodge star operator
unchanged. -/
theorem hodgeStarComp_phase_invariant (ψ : FullState α) (I : Finset (Fin n)) (A : SubsysOp α I)
    (θ : SchmidtIdx ψ I → ℝ) (z₁ z₂ : SubsysIdx α Iᶜ) :
    (shuffleSign I Iᶜ : ℂ) *
      (∑ a : SchmidtIdx ψ I, ∑ b : SchmidtIdx ψ I,
        star (∑ x : SubsysIdx α I, ∑ y : SubsysIdx α I,
          star (Complex.exp (Complex.I * (θ a : ℂ)) * schmidtLeftVec ψ I a x) * A x y *
            (Complex.exp (Complex.I * (θ b : ℂ)) * schmidtLeftVec ψ I b y)) *
        (Complex.exp (-Complex.I * (θ a : ℂ)) * schmidtRightVec ψ I a z₁) *
        star (Complex.exp (-Complex.I * (θ b : ℂ)) * schmidtRightVec ψ I b z₂)) =
      hodgeStarComp ψ I A z₁ z₂ := by
  rw [hodgeStarComp_eq_sum_schmidt]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hexp_star (r : ℝ) :
      star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp_star_neg (r : ℝ) :
      star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
  have hcancel (r : ℝ) :
      Complex.exp (Complex.I * (r : ℂ)) * Complex.exp (-Complex.I * (r : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (r : ℂ) + -Complex.I * (r : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hinner : (∑ x : SubsysIdx α I, ∑ y : SubsysIdx α I,
      star (Complex.exp (Complex.I * (θ a : ℂ)) * schmidtLeftVec ψ I a x) * A x y *
        (Complex.exp (Complex.I * (θ b : ℂ)) * schmidtLeftVec ψ I b y)) =
      Complex.exp (-Complex.I * (θ a : ℂ)) * Complex.exp (Complex.I * (θ b : ℂ)) *
        schmidtMatrixElem ψ I A a b := by
    rw [schmidtMatrixElem_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul, hexp_star (θ a)]; ring
  rw [hinner, star_mul, star_mul, star_mul, hexp_star_neg (θ a), hexp_star (θ b),
    hexp_star_neg (θ b)]
  trans (Complex.exp (Complex.I * (θ a : ℂ)) * Complex.exp (-Complex.I * (θ a : ℂ))) *
      (Complex.exp (Complex.I * (θ b : ℂ)) * Complex.exp (-Complex.I * (θ b : ℂ))) *
      (star (schmidtMatrixElem ψ I A a b) * schmidtRightVec ψ I a z₁ *
        star (schmidtRightVec ψ I b z₂))
  · ring
  · rw [hcancel (θ a), hcancel (θ b), one_mul, one_mul]
/-- The output of `hodgeStarComp ψ I A` is automatically restricted to the support of $\rho_{I^c}$.
-/
@[simp] theorem restrictOp_reducedDensity_compl_hodgeStarComp (ψ : FullState α)
    (I : Finset (Fin n)) (A : SubsysOp α I) :
    restrictOp (reducedDensity (pureDensityMatrix ψ) Iᶜ) (hodgeStarComp ψ I A) =
      hodgeStarComp ψ I A := by
  rw [hodgeStarComp_def, restrictOp_smul, restrictOp_def, ← reducedSupportProj_def]; congr 1
  calc reducedSupportProj (pureDensityMatrix ψ) Iᶜ *
        ((schmidtCutIsometry ψ I)ᵀ * A.map star * (schmidtCutIsometry ψ I).map star) *
        reducedSupportProj (pureDensityMatrix ψ) Iᶜ
      = (reducedSupportProj (pureDensityMatrix ψ) Iᶜ * (schmidtCutIsometry ψ I)ᵀ) *
        A.map star *
        ((schmidtCutIsometry ψ I).map star * reducedSupportProj (pureDensityMatrix ψ) Iᶜ) := by
        simp only [Matrix.mul_assoc]
    _ = (schmidtCutIsometry ψ I)ᵀ * A.map star * (schmidtCutIsometry ψ I).map star := by
        rw [reducedSupportProj_compl_mul_transpose_schmidtCutIsometry,
          map_star_schmidtCutIsometry_mul_reducedSupportProj_compl]
end ComponentwiseHodgeStar

/-! ### 4. Global Hodge Star, Semilinear Equivalence, and Graded Involution -/
section CastSubsysOp
variable {n : ℕ} {α : Fin n → Type*}
/-- Transport of a subsystem operator $A \in \mathrm{End}(\mathcal{H}_{I_1})$ along an equality of
subsystem index sets $I_1 = I_2$. -/
@[expose] def castSubsysOp {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) (A : SubsysOp α I₁) :
    SubsysOp α I₂ :=
  A.submatrix (subsysIdxEquivOfEq h.symm) (subsysIdxEquivOfEq h.symm)
theorem castSubsysOp_def {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) (A : SubsysOp α I₁) :
    castSubsysOp h A = A.submatrix (subsysIdxEquivOfEq h.symm) (subsysIdxEquivOfEq h.symm) := by
  rfl
@[simp, grind =] theorem castSubsysOp_apply {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂)
    (A : SubsysOp α I₁) (x y : SubsysIdx α I₂) :
    castSubsysOp h A x y = A (subsysIdxEquivOfEq h.symm x) (subsysIdxEquivOfEq h.symm y) := by rfl
@[simp] theorem castSubsysOp_rfl (I : Finset (Fin n)) (A : SubsysOp α I) :
    castSubsysOp rfl A = A := by rfl
@[simp] theorem castSubsysOp_zero {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) :
    castSubsysOp (α := α) h 0 = 0 := by subst h; rfl
theorem castSubsysOp_add {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) (A B : SubsysOp α I₁) :
    castSubsysOp h (A + B) = castSubsysOp h A + castSubsysOp h B := by subst h; rfl
theorem castSubsysOp_sub {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) (A B : SubsysOp α I₁) :
    castSubsysOp h (A - B) = castSubsysOp h A - castSubsysOp h B := by subst h; rfl
theorem castSubsysOp_neg {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) (A : SubsysOp α I₁) :
    castSubsysOp h (-A) = -castSubsysOp h A := by subst h; rfl
theorem castSubsysOp_smul {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) (c : ℂ) (A : SubsysOp α I₁) :
    castSubsysOp h (c • A) = c • castSubsysOp h A := by subst h; rfl
end CastSubsysOp

section GlobalHodgeStar
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- Compatibility of `castSubsysOp` with `restrictOp` on `reducedDensity`. -/
theorem restrictOp_reducedDensity_castSubsysOp {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂)
    (ρ : FullOp α) (A : SubsysOp α I₁) :
    restrictOp (reducedDensity ρ I₂) (castSubsysOp h A) =
      castSubsysOp h (restrictOp (reducedDensity ρ I₁) A) := by subst h; rfl
/-- Compatibility of `castSubsysOp` with entanglement $k$-form component evaluation. -/
theorem castSubsysOp_entanglementForm_coe {ρ : FullOp α} {k : ℕ} (ω : EntanglementForm ρ k)
    {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂) (h₁ : I₁.card = k) (h₂ : I₂.card = k) :
    castSubsysOp h (ω.1 ⟨I₁, h₁⟩) = ω.1 ⟨I₂, h₂⟩ := by subst h; rfl
/-- Congruence of `hodgeStarComp` along subsystem index-set equalities. -/
theorem castSubsysOp_hodgeStarComp_congr (ψ : FullState α) {k : ℕ}
    (ω : EntanglementForm (pureDensityMatrix ψ) k) {I₁ I₂ : Finset (Fin n)}
    (h : I₁ = I₂) (hc : I₁ᶜ = I₂ᶜ) (h₁ : I₁.card = k) (h₂ : I₂.card = k) :
    castSubsysOp hc (hodgeStarComp ψ I₁ (ω.1 ⟨I₁, h₁⟩)) =
      hodgeStarComp ψ I₂ (ω.1 ⟨I₂, h₂⟩) := by subst h; rfl
/-- **Double Componentwise Hodge Star Identity**: applying `hodgeStarComp` across $(I, I^c)$ and
then across $(I^c, I^{cc})$ recovers $(-1)^{|I|\,|I^c|} A|_{\rho_I}$. -/
theorem castSubsysOp_hodgeStarComp_hodgeStarComp (ψ : FullState α) (I : Finset (Fin n))
    (A : SubsysOp α I) :
    castSubsysOp (compl_compl I) (hodgeStarComp ψ Iᶜ (hodgeStarComp ψ I A)) =
      ((-1 : ℂ) ^ (I.card * Iᶜ.card)) •
        restrictOp (reducedDensity (pureDensityMatrix ψ) I) A := by
  let Φ := schmidtCutIsometry ψ I
  let Φc := schmidtCutIsometry ψ Iᶜ
  have hmap_inner : (hodgeStarComp ψ I A).map star = (shuffleSign I Iᶜ : ℂ) • (Φᴴ * A * Φ) := by
    ext z₁ z₂
    simp only [hodgeStarComp_def, map_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
      star_intCast, Matrix.mul_apply, transpose_apply, conjTranspose_apply, star_sum, star_star,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hcast_Φc : castSubsysOp (compl_compl I) (Φcᵀ * (Φᴴ * A * Φ) * Φc.map star) =
      (Φ * Φᴴ) * A * (Φ * Φᴴ) := by
    ext x y
    simp only [castSubsysOp_apply, Matrix.mul_apply, transpose_apply, map_apply,
      conjTranspose_apply]
    have h1 (z : SubsysIdx α Iᶜ) (u : SubsysIdx α I) :
        Φc z (subsysIdxEquivOfEq (compl_compl I).symm u) = Φ u z := by
      dsimp only [Φc, Φ]; rw [schmidtCutIsometry_compl_apply]; congr 2
    simp_rw [h1]; simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum_swap_pair]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z₂ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦ by ring
  have hsign : (shuffleSign Iᶜ Iᶜᶜ : ℂ) * (shuffleSign I Iᶜ : ℂ) = (-1 : ℂ) ^ (I.card * Iᶜ.card) :=
    by
    rw [compl_compl, mul_comm]
    exact_mod_cast shuffleSign_mul_comm_of_disjoint (disjoint_compl_right : Disjoint I Iᶜ)
  rw [hodgeStarComp_def ψ Iᶜ, hmap_inner, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    castSubsysOp_smul, hcast_Φc, hsign, schmidtCutIsometry_mul_conjTranspose,
    reducedSupportProj_def, ← restrictOp_def]
/-- The Hodge star operator $\ast : \Omega^k(\ket{\psi}\bra{\psi}) \to
\Omega^{n-k}(\ket{\psi}\bra{\psi})$ on entanglement $k$-forms. -/
def hodgeStar (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    EntanglementForm (pureDensityMatrix ψ) (n - k) :=
  ⟨fun J ↦
    if hJc : J.1ᶜ.card = k then
      castSubsysOp (compl_compl J.1) (hodgeStarComp ψ J.1ᶜ (ω.1 ⟨J.1ᶜ, hJc⟩))
    else 0,
   fun J ↦ by
    dsimp only; split_ifs with hJc
    · rw [restrictOp_reducedDensity_castSubsysOp, restrictOp_reducedDensity_compl_hodgeStarComp]
    · exact restrictOp_zero _⟩
theorem hodgeStar_def (ψ : FullState α) (k : ℕ) (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    (hodgeStar ψ k ω).1 = fun J ↦
      if hJc : J.1ᶜ.card = k then
        castSubsysOp (compl_compl J.1) (hodgeStarComp ψ J.1ᶜ (ω.1 ⟨J.1ᶜ, hJc⟩))
      else 0 := by rfl
/-- Evaluating $(\ast \omega)_{I^c}$ on the complement of a size-$k$ subsystem $I$ gives
`hodgeStarComp ψ I (ω.1 ⟨I, hI⟩)`. -/
@[simp, grind =] theorem hodgeStar_coe_compl (ψ : FullState α) {k : ℕ}
    (ω : EntanglementForm (pureDensityMatrix ψ) k) (I : Finset (Fin n)) (hI : I.card = k)
    (hIc : Iᶜ.card = n - k) :
    (hodgeStar ψ k ω).1 ⟨Iᶜ, hIc⟩ = hodgeStarComp ψ I (ω.1 ⟨I, hI⟩) := by
  have hIcc : Iᶜᶜ.card = k := by rw [compl_compl, hI]
  rw [hodgeStar_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hIcc)]
  exact castSubsysOp_hodgeStarComp_congr ψ ω (compl_compl I) (compl_compl Iᶜ) _ hI
@[simp] theorem hodgeStar_zero (ψ : FullState α) (k : ℕ) : hodgeStar ψ k 0 = 0 := by
  apply EntanglementForm.ext; intro J
  rw [hodgeStar_def]; dsimp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  split_ifs with hJc
  · change castSubsysOp (compl_compl J.1) (hodgeStarComp ψ J.1ᶜ 0) = 0
    rw [hodgeStarComp_zero, castSubsysOp_zero]
  · rfl
theorem hodgeStar_add (ψ : FullState α) (k : ℕ)
    (ω₁ ω₂ : EntanglementForm (pureDensityMatrix ψ) k) :
    hodgeStar ψ k (ω₁ + ω₂) = hodgeStar ψ k ω₁ + hodgeStar ψ k ω₂ := by
  apply EntanglementForm.ext; intro J
  simp only [Submodule.coe_add, Pi.add_apply, hodgeStar_def]
  split_ifs with hJc
  · rw [hodgeStarComp_add, castSubsysOp_add]
  · simp
theorem hodgeStar_sub (ψ : FullState α) (k : ℕ)
    (ω₁ ω₂ : EntanglementForm (pureDensityMatrix ψ) k) :
    hodgeStar ψ k (ω₁ - ω₂) = hodgeStar ψ k ω₁ - hodgeStar ψ k ω₂ := by
  apply EntanglementForm.ext; intro J
  simp only [Submodule.coe_sub, Pi.sub_apply, hodgeStar_def]
  split_ifs with hJc
  · rw [hodgeStarComp_sub, castSubsysOp_sub]
  · simp
theorem hodgeStar_neg (ψ : FullState α) (k : ℕ) (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    hodgeStar ψ k (-ω) = -hodgeStar ψ k ω := by
  apply EntanglementForm.ext; intro J
  simp only [Submodule.coe_neg, Pi.neg_apply, hodgeStar_def]
  split_ifs with hJc
  · rw [hodgeStarComp_neg, castSubsysOp_neg]
  · simp
theorem hodgeStar_smul (ψ : FullState α) (k : ℕ) (c : ℂ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    hodgeStar ψ k (c • ω) = star c • hodgeStar ψ k ω := by
  apply EntanglementForm.ext; intro J
  simp only [SetLike.val_smul, Pi.smul_apply, hodgeStar_def]
  split_ifs with hJc
  · rw [hodgeStarComp_smul, castSubsysOp_smul]
  · simp
/-- **Double Hodge Star Identity on Components ($\ast\ast = (-1)^{k(n-k)}$)**: for any entanglement
$k$-form $\omega \in \Omega^k(\ket{\psi}\bra{\psi})$ and size-$k$ subsystem $I$,
$(\ast(\ast \omega))_I = (-1)^{k(n-k)} \omega_I$. -/
theorem hodgeStar_hodgeStar_coe (ψ : FullState α) {k : ℕ}
    (ω : EntanglementForm (pureDensityMatrix ψ) k) (I : Finset (Fin n)) (hI : I.card = k)
    (hI' : I.card = n - (n - k)) :
    (hodgeStar ψ (n - k) (hodgeStar ψ k ω)).1 ⟨I, hI'⟩ =
      ((-1 : ℂ) ^ (k * (n - k))) • ω.1 ⟨I, hI⟩ := by
  have hIc : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
  rw [hodgeStar_def]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hIc), hodgeStar_coe_compl ψ ω I hI _,
    castSubsysOp_hodgeStarComp_hodgeStarComp, hI, hIc, ω.2 ⟨I, hI⟩]
/-- **Double Hodge Star Involution ($\ast\ast = (-1)^{k(n-k)}$)**: for any $k \le n$ and
$\omega \in \Omega^k(\ket{\psi}\bra{\psi})$, $\ast(\ast \omega) = (-1)^{k(n-k)} \omega$. -/
theorem hodgeStar_hodgeStar (ψ : FullState α) {k : ℕ} (hk : k ≤ n)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_sub_self hk)
      (hodgeStar ψ (n - k) (hodgeStar ψ k ω)) = ((-1 : ℂ) ^ (k * (n - k))) • ω := by
  apply EntanglementForm.ext; rintro ⟨I, hI⟩
  rw [entanglementFormCast_coe,
    hodgeStar_hodgeStar_coe ψ ω I hI (hI.trans (Nat.sub_sub_self hk).symm)]
  rfl
/-- Bundled conjugate-linear isomorphism $\ast : \Omega^k(\ket{\psi}\bra{\psi})
\simeq_{\text{conj}} \Omega^{n-k}(\ket{\psi}\bra{\psi})$ for $k \le n$. -/
def hodgeStarSemilinearEquiv (ψ : FullState α) {k : ℕ} (hk : k ≤ n) :
    EntanglementForm (pureDensityMatrix ψ) k ≃ₛₗ[starRingEnd ℂ]
      EntanglementForm (pureDensityMatrix ψ) (n - k) where
  toFun := hodgeStar ψ k
  map_add' := hodgeStar_add ψ k
  map_smul' c ω := hodgeStar_smul ψ k c ω
  invFun η :=
    ((-1 : ℂ) ^ (k * (n - k))) •
      entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_sub_self hk) (hodgeStar ψ (n - k) η)
  left_inv ω := by
    dsimp only
    rw [hodgeStar_hodgeStar ψ hk ω, smul_smul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  right_inv η := by
    dsimp only
    rw [hodgeStar_smul]
    have hstar : star ((-1 : ℂ) ^ (k * (n - k))) = (-1 : ℂ) ^ (k * (n - k)) := by simp
    rw [hstar]
    apply EntanglementForm.ext; rintro ⟨J, hJ⟩
    rw [SetLike.val_smul, Pi.smul_apply, hodgeStar_def]; dsimp only
    have hJc : Jᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin, hJ, Nat.sub_sub_self hk]
    have hJc' : Jᶜ.card = n - (n - k) := hJc.trans (Nat.sub_sub_self hk).symm
    have hJ' : J.card = n - (n - (n - k)) := by rw [Nat.sub_sub_self (Nat.sub_le n k), hJ]
    rw [dite_eq_left_of_eq_true (eq_true hJc), entanglementFormCast_coe]; dsimp only
    have hstep (hp : Jᶜ.card = n - (n - k)) : castSubsysOp (compl_compl J)
        (hodgeStarComp ψ Jᶜ ((hodgeStar ψ (n - k) η).1 ⟨Jᶜ, hp⟩)) =
        (hodgeStar ψ (n - (n - k)) (hodgeStar ψ (n - k) η)).1 ⟨J, hJ'⟩ := by
      conv_rhs => rw [hodgeStar_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hJc')]
    rw [hstep, hodgeStar_hodgeStar_coe ψ η J hJ hJ', Nat.sub_sub_self hk, mul_comm (n - k) k,
      smul_smul, ← pow_add, ← two_mul, pow_mul]
    norm_num
@[simp, grind =] theorem hodgeStarSemilinearEquiv_apply (ψ : FullState α) {k : ℕ} (hk : k ≤ n)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    hodgeStarSemilinearEquiv ψ hk ω = hodgeStar ψ k ω := by rfl
@[simp, grind =] theorem hodgeStarSemilinearEquiv_symm_apply (ψ : FullState α) {k : ℕ} (hk : k ≤ n)
    (η : EntanglementForm (pureDensityMatrix ψ) (n - k)) :
    (hodgeStarSemilinearEquiv ψ hk).symm η =
      ((-1 : ℂ) ^ (k * (n - k))) •
        entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_sub_self hk) (hodgeStar ψ (n - k) η) :=
  by rfl
end GlobalHodgeStar
end Papers.arxiv_2410_12529
