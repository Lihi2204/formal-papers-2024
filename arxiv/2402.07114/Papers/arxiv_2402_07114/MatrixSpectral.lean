module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.Defs
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Algebra.Order.Star.Real

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Spectral Bounds and Jacobi Preconditioning

Matrix spectral properties, diagonal and Jacobi-preconditioned condition numbers, and singular
value bounds on `Q̄` and `Q̂` in Das, Agarwal, Sanghavi, and Dhillon,
*Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

## Main declarations

- **Diagonal & spectral basics**: `Papers.«arxiv-2402.07114».diagPart_posDef`,
  `Papers.«arxiv-2402.07114».diagInvSqrt_posDef`, `Papers.«arxiv-2402.07114».diagInv_posDef`,
  `Papers.«arxiv-2402.07114».jacobiPrecond_posDef`,
  `Papers.«arxiv-2402.07114».isUnit_diagInvSqrt`, `Papers.«arxiv-2402.07114».isUnit_diagInv`,
  `Papers.«arxiv-2402.07114».isUnit_sqrtEigDiag`, `Papers.«arxiv-2402.07114».isUnit_qBar`,
  `Papers.«arxiv-2402.07114».isUnit_qHat`, `Papers.«arxiv-2402.07114».l2CondNumber_posDef`,
  `Papers.«arxiv-2402.07114».kappaDiag_le_l2CondNumber`,
  `Papers.«arxiv-2402.07114».kappaDiag_eq_l2CondNumber_of_diagonal`.
- **Jacobi singular values & `Q̂`**: `Papers.«arxiv-2402.07114».mu1_pos`,
  `Papers.«arxiv-2402.07114».mu2_pos`, `Papers.«arxiv-2402.07114».mu1_le_mu2`,
  `Papers.«arxiv-2402.07114».mu2_eq_opNorm_jacobiPrecond`,
  `Papers.«arxiv-2402.07114».mu1_eq_inv_opNorm_inv_jacobiPrecond`,
  `Papers.«arxiv-2402.07114».kappaBar_eq_mu2_div_mu1`,
  `Papers.«arxiv-2402.07114».one_le_kappaBar`,
  `Papers.«arxiv-2402.07114».eigenvalue_jacobiPrecond_mem_Icc`,
  `Papers.«arxiv-2402.07114».rho1_pos`, `Papers.«arxiv-2402.07114».rho2_pos`,
  `Papers.«arxiv-2402.07114».rho1_le_rho2`,
  `Papers.«arxiv-2402.07114».kappaHat_eq_rho2_div_rho1`,
  `Papers.«arxiv-2402.07114».l2CondNumber_diagInvSqrt`,
  `Papers.«arxiv-2402.07114».kappaHat_le_sqrt_kappaDiag_mul_kappaBar`.

## Source correspondence

- `definitions` (`main-adam.tex`, lines 136–142): basic spectral/diagonal/Jacobi relations,
  `kappaDiag_le_l2CondNumber`, `kappaHat_le_sqrt_kappaDiag_mul_kappaBar`, diagonal specialization.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Definitional bridges and shared spectral helpers -/

section DefinitionalBridges

/-- `eigMax hQ` as `Fintype.card (Fin d)`-indexed `eigenvalues₀ 0`. -/
theorem eigMax_eq_eigenvalues₀ {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : eigMax hQ = hQ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl

/-- `eigMin hQ` as `Fintype.card (Fin d)`-indexed `eigenvalues₀ (card - 1)`. -/
theorem eigMin_eq_eigenvalues₀ {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) :
    eigMin hQ = hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
  congrArg hQ.isHermitian.eigenvalues₀ (Fin.ext (by simp))

/-- Any invertible square matrix on `Fin d` (`d ≠ 0`) has strictly positive operator norm. -/
theorem norm_pos_of_isUnit {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) : 0 < ‖A‖ := by
  have h1 : 1 ≤ A.l2CondNumber := one_le_l2CondNumber hA
  rw [l2CondNumber_def] at h1
  by_contra! hle
  rw [le_antisymm hle (norm_nonneg A), zero_mul] at h1
  linarith

/-- The inverse of any invertible square matrix on `Fin d` (`d ≠ 0`) has strictly positive
operator norm. -/
theorem norm_inv_pos_of_isUnit {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) : 0 < ‖A⁻¹‖ := by
  have h1 : 1 ≤ A.l2CondNumber := one_le_l2CondNumber hA
  rw [l2CondNumber_def] at h1
  by_contra! hle
  rw [le_antisymm hle (norm_nonneg A⁻¹), mul_zero] at h1
  linarith

private lemma inv_diagonal_eq {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, v i ≠ 0) :
    (diagonal v)⁻¹ = diagonal (fun i ↦ (v i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hv i))

private lemma pi_norm_eq_sup'_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ‖f‖ = Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine le_antisymm ?_ ?_
  · rw [hi0]
    refine (pi_norm_le_iff_of_nonneg (hf i0)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hf i), ← hi0]
    exact Finset.le_sup' f (Finset.mem_univ i)
  · calc
      Finset.univ.sup' Finset.univ_nonempty f = f i0 := hi0
      _ = ‖f i0‖ := (Real.norm_of_nonneg (hf i0)).symm
      _ ≤ ‖f‖ := norm_le_pi_norm f i0

private lemma pi_norm_inv_eq_inv_inf'_of_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ‖fun i ↦ (f i)⁻¹‖ = (Finset.univ.inf' Finset.univ_nonempty f)⁻¹ := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty f :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf i
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin.le)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (inv_pos.mpr (hf i)).le]
    exact inv_anti₀ hmin (Finset.inf'_le f (Finset.mem_univ i))
  · calc
      (Finset.univ.inf' Finset.univ_nonempty f)⁻¹ = (f i0)⁻¹ := by rw [hi0]
      _ = ‖(f i0)⁻¹‖ := (Real.norm_of_nonneg (inv_pos.mpr (hf i0)).le).symm
      _ ≤ ‖fun i ↦ (f i)⁻¹‖ := norm_le_pi_norm (fun i ↦ (f i)⁻¹) i0

/-- Any nonzero eigenvector `A *ᵥ v = μ • v` yields a `Module.End.HasEigenvalue` witness for
`Matrix.toLin' A`. -/
private lemma hasEigenvalue_toLin'_of_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} {μ : ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hAv), hv⟩

/-- Every eigenvalue `hA.eigenvalues i` of a Hermitian real matrix `A` is an eigenvalue of
`Matrix.toLin' A`. -/
theorem hasEigenvalue_isHermitian_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) :
    Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) :=
  hasEigenvalue_toLin'_of_mulVec
    ((WithLp.ofLp_eq_zero 2).ne.mpr (hA.eigenvectorBasis.orthonormal.ne_zero i))
    (hA.mulVec_eigenvectorBasis i)

private lemma inner_single_eq_diag {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ),
      Q.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫ = Q i i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [toLpLin_apply]

end DefinitionalBridges

/-! ### Spectral, diagonal, and Jacobi-preconditioner basic properties -/

section SpectralBasics

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

/-- The diagonal part `diagPart Q` of a positive-definite matrix is positive definite. -/
theorem diagPart_posDef (hQ : Q.PosDef) : (diagPart Q).PosDef := by
  rw [diagPart_def, posDef_diagonal_iff]
  exact fun _ ↦ hQ.diag_pos

/-- The inverse square root `diagInvSqrt Q` of the diagonal of `Q` is positive definite. -/
theorem diagInvSqrt_posDef (hQ : Q.PosDef) : (diagInvSqrt Q).PosDef := by
  rw [diagInvSqrt_def, posDef_diagonal_iff]
  exact fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr hQ.diag_pos)

/-- The inverse `diagInv Q` of the diagonal of `Q` is positive definite. -/
theorem diagInv_posDef (hQ : Q.PosDef) : (diagInv Q).PosDef := by
  rw [diagInv_def, posDef_diagonal_iff]
  exact fun _ ↦ inv_pos.mpr hQ.diag_pos

/-- The Jacobi-preconditioned Hessian `jacobiPrecond Q = D^{-1/2} Q D^{-1/2}` is positive
definite whenever `Q` is positive definite. -/
theorem jacobiPrecond_posDef (hQ : Q.PosDef) : (jacobiPrecond Q).PosDef := by
  rw [jacobiPrecond_def]
  have hsym : (diagInvSqrt Q)ᴴ = diagInvSqrt Q := by
    rw [diagInvSqrt_def]; exact isHermitian_diagonal _
  have hinj : Function.Injective (diagInvSqrt Q).mulVec :=
    (diagInvSqrt_posDef hQ).mulVec_injective
  simpa only [hsym] using hQ.conjTranspose_mul_mul_same hinj

/-- `diagInvSqrt Q` is a unit when `Q` is positive definite. -/
theorem isUnit_diagInvSqrt (hQ : Q.PosDef) : IsUnit (diagInvSqrt Q) :=
  (diagInvSqrt_posDef hQ).isUnit

/-- `diagInv Q` is a unit when `Q` is positive definite. -/
theorem isUnit_diagInv (hQ : Q.PosDef) : IsUnit (diagInv Q) :=
  (diagInv_posDef hQ).isUnit

/-- `sqrtEigDiag hQ` is a unit when `Q` is positive definite. -/
theorem isUnit_sqrtEigDiag (hQ : Q.PosDef) : IsUnit (sqrtEigDiag hQ) := by
  have hpos : (sqrtEigDiag hQ).PosDef := by
    rw [sqrtEigDiag_def, posDef_diagonal_iff]
    exact fun i ↦ Real.sqrt_pos.mpr (hQ.eigenvalues_pos i)
  exact hpos.isUnit

/-- `qBar hQ` is a unit when `Q` is positive definite. -/
theorem isUnit_qBar (hQ : Q.PosDef) : IsUnit (qBar hQ) := by
  rw [qBar_def]
  have hU : IsUnit (eigVecUnitary hQ) := by
    rw [eigVecUnitary_def]
    exact isUnit_iff_exists_inv.mpr ⟨star (hQ.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ),
      Unitary.mul_star_self_of_mem hQ.isHermitian.eigenvectorUnitary.prop⟩
  exact ((isUnit_diagInvSqrt hQ).mul hU).mul (isUnit_sqrtEigDiag hQ)

/-- `qHat hQ` is a unit when `Q` is positive definite. -/
theorem isUnit_qHat (hQ : Q.PosDef) : IsUnit (qHat hQ) := by
  rw [qHat_eq_diagInvSqrt_mul_qBar hQ]
  exact (isUnit_diagInvSqrt hQ).mul (isUnit_qBar hQ)

/-- `diagInvSqrt Q * diagInvSqrt Q = diagInv Q` for positive-definite `Q`. -/
theorem diagInvSqrt_mul_diagInvSqrt {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    diagInvSqrt Q * diagInvSqrt Q = diagInv Q := by
  rw [diagInvSqrt_def, diagInv_def, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun i ↦ ?_)
  rw [← mul_inv, Real.mul_self_sqrt hQ.diag_pos.le]

section NonemptyDim

variable [NeZero d]

/-- `qMin Q ≤ Q i i` for every coordinate `i`. -/
theorem qMin_le_diag (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : qMin Q ≤ Q i i := by
  rw [qMin_def]
  exact Finset.inf'_le (fun j ↦ Q j j) (Finset.mem_univ i)

/-- `Q i i ≤ qMax Q` for every coordinate `i`. -/
theorem diag_le_qMax (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Q i i ≤ qMax Q := by
  rw [qMax_def]
  exact Finset.le_sup' (fun j ↦ Q j j) (Finset.mem_univ i)

/-- Minimum diagonal entry `qMin Q` is strictly positive for `Q.PosDef`. -/
theorem qMin_pos (hQ : Q.PosDef) : 0 < qMin Q := by
  rw [qMin_def, Finset.lt_inf'_iff]
  exact fun _ _ ↦ hQ.diag_pos

/-- Maximum diagonal entry `qMax Q` is strictly positive for `Q.PosDef`. -/
theorem qMax_pos (hQ : Q.PosDef) : 0 < qMax Q :=
  lt_of_lt_of_le hQ.diag_pos (diag_le_qMax Q ⟨0, Nat.pos_of_neZero d⟩)

/-- `qMin Q ≤ qMax Q` for every matrix on `Fin d` (`d ≠ 0`). -/
theorem qMin_le_qMax (Q : Matrix (Fin d) (Fin d) ℝ) : qMin Q ≤ qMax Q :=
  (qMin_le_diag Q ⟨0, Nat.pos_of_neZero d⟩).trans (diag_le_qMax Q ⟨0, Nat.pos_of_neZero d⟩)

/-- Diagonal condition number `kappaDiag Q` is at least `1`. -/
theorem one_le_kappaDiag (hQ : Q.PosDef) : 1 ≤ kappaDiag Q := by
  rw [kappaDiag_def]
  exact (one_le_div (qMin_pos hQ)).mpr (qMin_le_qMax Q)

/-- Smallest eigenvalue `eigMin hQ` of positive-definite `Q` is strictly positive. -/
theorem eigMin_pos (hQ : Q.PosDef) : 0 < eigMin hQ := by
  rw [eigMin_eq_eigenvalues₀, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian]
  exact hQ.eigenvalues_pos _

/-- Every eigenvalue of `Q` is bounded below by `eigMin hQ`. -/
theorem eigMin_le_eigenvalues (hQ : Q.PosDef) (i : Fin d) :
    eigMin hQ ≤ hQ.isHermitian.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [eigMin_eq_eigenvalues₀, ← e.apply_symm_apply i,
    Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian]
  exact hQ.isHermitian.eigenvalues₀_antitone
    (Fin.le_def.mpr (by dsimp; have := (e.symm i).isLt; omega))

/-- Every eigenvalue of `Q` is bounded above by `eigMax hQ`. -/
theorem eigenvalues_le_eigMax (hQ : Q.PosDef) (i : Fin d) :
    hQ.isHermitian.eigenvalues i ≤ eigMax hQ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [eigMax_eq_eigenvalues₀, ← e.apply_symm_apply i,
    Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian]
  exact hQ.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)

/-- `eigMin hQ ≤ eigMax hQ`. -/
theorem eigMin_le_eigMax (hQ : Q.PosDef) : eigMin hQ ≤ eigMax hQ := by
  rw [eigMin_eq_eigenvalues₀, eigMax_eq_eigenvalues₀]
  exact hQ.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)

/-- Largest eigenvalue `eigMax hQ` is strictly positive for `Q.PosDef`. -/
theorem eigMax_pos (hQ : Q.PosDef) : 0 < eigMax hQ :=
  (eigMin_pos hQ).trans_le (eigMin_le_eigMax hQ)

/-- The `ℓ₂` operator norm of positive-definite `Q` equals `eigMax hQ`. -/
theorem opNorm_posDef_eq_eigMax (hQ : Q.PosDef) : ‖Q‖ = eigMax hQ := by
  rw [hQ.posSemidef.l2_opNorm_eq_eigenvalues₀_zero, eigMax_eq_eigenvalues₀]

/-- The `ℓ₂` operator norm of `Q⁻¹` equals `(eigMin hQ)⁻¹` for positive-definite `Q`. -/
theorem opNorm_inv_posDef_eq_inv_eigMin (hQ : Q.PosDef) : ‖Q⁻¹‖ = (eigMin hQ)⁻¹ := by
  let U := hQ.isHermitian.eigenvectorUnitary
  let dEig := hQ.isHermitian.eigenvalues
  have hsp : Q = (U : Matrix (Fin d) (Fin d) ℝ) * diagonal dEig *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hQ.isHermitian.spectral_theorem
  let W : Matrix (Fin d) (Fin d) ℝ :=
    (U : Matrix (Fin d) (Fin d) ℝ) * diagonal (fun i ↦ (dEig i)⁻¹) *
      star (U : Matrix (Fin d) (Fin d) ℝ)
  have hQW : Q * W = 1 := by
    have hdiag : diagonal dEig * diagonal (fun i ↦ (dEig i)⁻¹) =
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hQ.eigenvalues_pos i).ne')
    calc
      Q * W = (U : Matrix _ _ ℝ) * diagonal dEig *
          (star (U : Matrix _ _ ℝ) * (U : Matrix _ _ ℝ)) *
          diagonal (fun i ↦ (dEig i)⁻¹) * star (U : Matrix _ _ ℝ) := by
        dsimp [W]; nth_rw 1 [hsp]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix _ _ ℝ) * (diagonal dEig * diagonal (fun i ↦ (dEig i)⁻¹)) *
          star (U : Matrix _ _ ℝ) := by
        rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix _ _ ℝ) * star (U : Matrix _ _ ℝ) := by rw [hdiag, Matrix.mul_one]
      _ = 1 := Unitary.coe_mul_star_self U
  have hnormW : ‖W‖ = ‖fun i ↦ (dEig i)⁻¹‖ := by
    change ‖(U : Matrix (Fin d) (Fin d) ℝ) * diagonal (fun i ↦ (dEig i)⁻¹) *
      ((star U : unitary (Matrix (Fin d) (Fin d) ℝ)) : Matrix _ _ ℝ)‖ = _
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [Matrix.inv_eq_right_inv hQW, hnormW]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (eigMin_pos hQ).le)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (inv_pos.mpr (hQ.eigenvalues_pos i)).le]
    exact inv_anti₀ (eigMin_pos hQ) (eigMin_le_eigenvalues hQ i)
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    let i0 : Fin d := e ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    have hi0 : dEig i0 = eigMin hQ := by
      dsimp [dEig, i0]
      rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian,
        eigMin_eq_eigenvalues₀]
    calc
      (eigMin hQ)⁻¹ = ‖(dEig i0)⁻¹‖ := by
        rw [hi0, Real.norm_of_nonneg (inv_nonneg.mpr (eigMin_pos hQ).le)]
      _ ≤ ‖fun i ↦ (dEig i)⁻¹‖ := norm_le_pi_norm (fun i ↦ (dEig i)⁻¹) i0

/-- Exact spectral formula `Q.l2CondNumber = eigMax hQ / eigMin hQ` for `Q.PosDef`. -/
theorem l2CondNumber_posDef (hQ : Q.PosDef) : Q.l2CondNumber = eigMax hQ / eigMin hQ := by
  rw [l2CondNumber_def, opNorm_posDef_eq_eigMax hQ, opNorm_inv_posDef_eq_inv_eigMin hQ,
    div_eq_mul_inv]

/-- Every diagonal entry of `Q` satisfies `eigMin hQ ≤ Q i i`. -/
theorem eigMin_le_diag_entry (hQ : Q.PosDef) (i : Fin d) : eigMin hQ ≤ Q i i := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hray := (hQ.isHermitian.rayleigh_sandwich_toEuclideanLin ei).1
  rwa [hei, one_pow, mul_one, inner_single_eq_diag, ← eigMin_eq_eigenvalues₀ hQ] at hray

/-- Every diagonal entry of `Q` satisfies `Q i i ≤ eigMax hQ`. -/
theorem diag_entry_le_eigMax (hQ : Q.PosDef) (i : Fin d) : Q i i ≤ eigMax hQ := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hray := (hQ.isHermitian.rayleigh_sandwich_toEuclideanLin ei).2
  rwa [hei, one_pow, mul_one, inner_single_eq_diag, ← eigMax_eq_eigenvalues₀ hQ] at hray

/-- Diagonal condition number is at most the `ℓ₂` condition number:
`kappaDiag Q ≤ Q.l2CondNumber`. -/
theorem kappaDiag_le_l2CondNumber (hQ : Q.PosDef) : kappaDiag Q ≤ Q.l2CondNumber := by
  have hmin : eigMin hQ ≤ qMin Q := by
    rw [qMin_def]
    exact Finset.le_inf' _ _ fun i _ ↦ eigMin_le_diag_entry hQ i
  have hmax : qMax Q ≤ eigMax hQ := by
    rw [qMax_def]
    exact Finset.sup'_le _ _ fun i _ ↦ diag_entry_le_eigMax hQ i
  rw [kappaDiag_def, l2CondNumber_posDef hQ]
  exact div_le_div₀ (eigMax_pos hQ).le hmax (eigMin_pos hQ) hmin

private lemma opNorm_diagonal_pos_eq_qMax {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    ‖diagonal v‖ = qMax (diagonal v) := by
  rw [l2_opNorm_diagonal, pi_norm_eq_sup'_of_nonneg (fun i ↦ (hv i).le), qMax_def]
  simp only [diagonal_apply_eq]

private lemma opNorm_inv_diagonal_pos_eq_inv_qMin {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    ‖(diagonal v)⁻¹‖ = (qMin (diagonal v))⁻¹ := by
  rw [inv_diagonal_eq (fun i ↦ (hv i).ne'), l2_opNorm_diagonal,
    pi_norm_inv_eq_inv_inf'_of_pos hv, qMin_def]
  simp only [diagonal_apply_eq]

/-- For positive-definite diagonal matrices,
`kappaDiag (diagonal v) = (diagonal v).l2CondNumber`. -/
theorem kappaDiag_eq_l2CondNumber_of_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    kappaDiag (diagonal v) = (diagonal v).l2CondNumber := by
  rw [kappaDiag_def, l2CondNumber_def, opNorm_diagonal_pos_eq_qMax hv,
    opNorm_inv_diagonal_pos_eq_inv_qMin hv, div_eq_mul_inv]

end NonemptyDim

end SpectralBasics

/-! ### Singular values and condition numbers of `qBar`, `jacobiPrecond`, and `qHat` -/

section SingularValuesAndCond

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

/-- `mu2 hQ = ‖jacobiPrecond Q‖`. -/
theorem mu2_eq_opNorm_jacobiPrecond (hQ : Q.PosDef) : mu2 hQ = ‖jacobiPrecond Q‖ := by
  rw [mu2_def, ← qBar_mul_transpose_eq_jacobiPrecond hQ]
  have h1 : ‖qBar hQ‖ = ‖(qBar hQ)ᵀ‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (l2_opNorm_conjTranspose (qBar hQ)).symm
  have h2 : ‖((qBar hQ)ᵀ)ᴴ * (qBar hQ)ᵀ‖ = ‖(qBar hQ)ᵀ‖ * ‖(qBar hQ)ᵀ‖ :=
    l2_opNorm_conjTranspose_mul_self (qBar hQ)ᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h2
  rw [h1, h2, sq]

/-- `mu1 hQ = ‖(jacobiPrecond Q)⁻¹‖⁻¹`. -/
theorem mu1_eq_inv_opNorm_inv_jacobiPrecond (hQ : Q.PosDef) :
    mu1 hQ = ‖(jacobiPrecond Q)⁻¹‖⁻¹ := by
  rw [mu1_def, ← qBar_mul_transpose_eq_jacobiPrecond hQ, Matrix.mul_inv_rev,
    ← transpose_nonsing_inv]
  have h2 : ‖((qBar hQ)⁻¹)ᴴ * (qBar hQ)⁻¹‖ = ‖(qBar hQ)⁻¹‖ * ‖(qBar hQ)⁻¹‖ :=
    l2_opNorm_conjTranspose_mul_self (qBar hQ)⁻¹
  rw [conjTranspose_eq_transpose_of_trivial] at h2
  rw [h2, ← sq, inv_pow]

/-- `kappaBar Q = mu2 hQ / mu1 hQ`. -/
theorem kappaBar_eq_mu2_div_mu1 (hQ : Q.PosDef) : kappaBar Q = mu2 hQ / mu1 hQ := by
  rw [kappaBar_def, l2CondNumber_def, mu2_eq_opNorm_jacobiPrecond hQ,
    mu1_eq_inv_opNorm_inv_jacobiPrecond hQ, div_eq_mul_inv, inv_inv]

/-- `kappaHat hQ = rho2 hQ / rho1 hQ`. -/
theorem kappaHat_eq_rho2_div_rho1 (hQ : Q.PosDef) : kappaHat hQ = rho2 hQ / rho1 hQ := by
  rw [kappaHat_def, l2CondNumber_def, rho2_def, rho1_def, div_eq_mul_inv, inv_inv]

/-- `(qBar hQ).l2CondNumber = Real.sqrt (kappaBar Q)`. -/
theorem l2CondNumber_qBar_eq_sqrt_kappaBar (hQ : Q.PosDef) :
    (qBar hQ).l2CondNumber = Real.sqrt (kappaBar Q) := by
  rw [l2CondNumber_def, kappaBar_eq_mu2_div_mu1 hQ, mu2_def, mu1_def, div_eq_mul_inv,
    inv_pow, inv_inv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

section NonemptyDim

variable [NeZero d]

/-- `0 < mu1 hQ` for `Q.PosDef` (`d ≠ 0`). -/
theorem mu1_pos (hQ : Q.PosDef) : 0 < mu1 hQ := by
  rw [mu1_def]
  exact sq_pos_of_pos (inv_pos.mpr (norm_inv_pos_of_isUnit (isUnit_qBar hQ)))

/-- `0 < mu2 hQ` for `Q.PosDef` (`d ≠ 0`). -/
theorem mu2_pos (hQ : Q.PosDef) : 0 < mu2 hQ := by
  rw [mu2_def]
  exact sq_pos_of_pos (norm_pos_of_isUnit (isUnit_qBar hQ))

/-- `mu1 hQ ≤ mu2 hQ` for `Q.PosDef` (`d ≠ 0`). -/
theorem mu1_le_mu2 (hQ : Q.PosDef) : mu1 hQ ≤ mu2 hQ := by
  have hcond : 1 ≤ (qBar hQ).l2CondNumber := one_le_l2CondNumber (isUnit_qBar hQ)
  rw [l2CondNumber_def, mul_comm] at hcond
  have hinv_pos : 0 < ‖(qBar hQ)⁻¹‖ := norm_inv_pos_of_isUnit (isUnit_qBar hQ)
  have hle : ‖(qBar hQ)⁻¹‖⁻¹ ≤ ‖qBar hQ‖ := (inv_le_iff_one_le_mul₀' hinv_pos).mpr hcond
  rw [mu1_def, mu2_def]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hinv_pos.le) hle 2

/-- `1 ≤ kappaBar Q` for `Q.PosDef` (`d ≠ 0`). -/
theorem one_le_kappaBar (hQ : Q.PosDef) : 1 ≤ kappaBar Q := by
  rw [kappaBar_def]
  exact one_le_l2CondNumber (jacobiPrecond_posDef hQ).isUnit

/-- Smallest eigenvalue of `jacobiPrecond Q` equals `mu1 hQ`. -/
theorem eigMin_jacobiPrecond_eq_mu1 (hQ : Q.PosDef) :
    eigMin (jacobiPrecond_posDef hQ) = mu1 hQ := by
  have hnorm := opNorm_inv_posDef_eq_inv_eigMin (jacobiPrecond_posDef hQ)
  rw [mu1_eq_inv_opNorm_inv_jacobiPrecond hQ, hnorm, inv_inv]

/-- Largest eigenvalue of `jacobiPrecond Q` equals `mu2 hQ`. -/
theorem eigMax_jacobiPrecond_eq_mu2 (hQ : Q.PosDef) :
    eigMax (jacobiPrecond_posDef hQ) = mu2 hQ := by
  rw [← opNorm_posDef_eq_eigMax (jacobiPrecond_posDef hQ), mu2_eq_opNorm_jacobiPrecond hQ]

/-- Every eigenvalue of `jacobiPrecond Q` lies in `[mu1 hQ, mu2 hQ]`. -/
theorem eigenvalue_jacobiPrecond_mem_Icc (hQ : Q.PosDef) (i : Fin d) :
    (jacobiPrecond_posDef hQ).isHermitian.eigenvalues i ∈ Set.Icc (mu1 hQ) (mu2 hQ) := by
  rw [← eigMin_jacobiPrecond_eq_mu1 hQ, ← eigMax_jacobiPrecond_eq_mu2 hQ]
  exact ⟨eigMin_le_eigenvalues (jacobiPrecond_posDef hQ) i,
    eigenvalues_le_eigMax (jacobiPrecond_posDef hQ) i⟩

/-- `0 < rho1 hQ` for `Q.PosDef` (`d ≠ 0`). -/
theorem rho1_pos (hQ : Q.PosDef) : 0 < rho1 hQ := by
  rw [rho1_def]
  exact inv_pos.mpr (norm_inv_pos_of_isUnit (isUnit_qHat hQ))

/-- `0 < rho2 hQ` for `Q.PosDef` (`d ≠ 0`). -/
theorem rho2_pos (hQ : Q.PosDef) : 0 < rho2 hQ := by
  rw [rho2_def]
  exact norm_pos_of_isUnit (isUnit_qHat hQ)

/-- `rho1 hQ ≤ rho2 hQ` for `Q.PosDef` (`d ≠ 0`). -/
theorem rho1_le_rho2 (hQ : Q.PosDef) : rho1 hQ ≤ rho2 hQ := by
  have hcond : 1 ≤ (qHat hQ).l2CondNumber := one_le_l2CondNumber (isUnit_qHat hQ)
  rw [l2CondNumber_def, mul_comm] at hcond
  have hinv_pos : 0 < ‖(qHat hQ)⁻¹‖ := norm_inv_pos_of_isUnit (isUnit_qHat hQ)
  rw [rho1_def, rho2_def]
  exact (inv_le_iff_one_le_mul₀' hinv_pos).mpr hcond

/-- `1 ≤ kappaHat hQ` for `Q.PosDef` (`d ≠ 0`). -/
theorem one_le_kappaHat (hQ : Q.PosDef) : 1 ≤ kappaHat hQ := by
  rw [kappaHat_def]
  exact one_le_l2CondNumber (isUnit_qHat hQ)

/-- `‖diagInvSqrt Q‖ = (Real.sqrt (qMin Q))⁻¹` for `Q.PosDef` (`d ≠ 0`). -/
theorem opNorm_diagInvSqrt (hQ : Q.PosDef) :
    ‖diagInvSqrt Q‖ = (Real.sqrt (qMin Q))⁻¹ := by
  rw [diagInvSqrt_def, l2_opNorm_diagonal,
    pi_norm_inv_eq_inv_inf'_of_pos (fun i ↦ Real.sqrt_pos.mpr hQ.diag_pos)]
  congr 1
  rw [qMin_def]
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ Q i i)
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦
    Real.sqrt_le_sqrt (Finset.inf'_le (fun j ↦ Q j j) (Finset.mem_univ i)))
  rw [hi0]
  exact Finset.inf'_le (fun j ↦ Real.sqrt (Q j j)) (Finset.mem_univ i0)

/-- `‖(diagInvSqrt Q)⁻¹‖ = Real.sqrt (qMax Q)` for `Q.PosDef` (`d ≠ 0`). -/
theorem opNorm_inv_diagInvSqrt (hQ : Q.PosDef) :
    ‖(diagInvSqrt Q)⁻¹‖ = Real.sqrt (qMax Q) := by
  rw [diagInvSqrt_def, inv_diagonal_eq (fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr hQ.diag_pos).ne')]
  simp only [inv_inv]
  rw [l2_opNorm_diagonal, pi_norm_eq_sup'_of_nonneg (fun _ ↦ Real.sqrt_nonneg _), qMax_def]
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ Q i i)
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦
    Real.sqrt_le_sqrt (Finset.le_sup' (fun j ↦ Q j j) (Finset.mem_univ i))) ?_
  rw [hi0]
  exact Finset.le_sup' (fun j ↦ Real.sqrt (Q j j)) (Finset.mem_univ i0)

/-- `(diagInvSqrt Q).l2CondNumber = Real.sqrt (kappaDiag Q)` for `Q.PosDef` (`d ≠ 0`). -/
theorem l2CondNumber_diagInvSqrt (hQ : Q.PosDef) :
    (diagInvSqrt Q).l2CondNumber = Real.sqrt (kappaDiag Q) := by
  rw [l2CondNumber_def, opNorm_diagInvSqrt hQ, opNorm_inv_diagInvSqrt hQ,
    kappaDiag_def, Real.sqrt_div (qMax_pos hQ).le, mul_comm, div_eq_mul_inv]

/-- `kappaHat hQ ≤ Real.sqrt (kappaDiag Q * kappaBar Q)`. -/
theorem kappaHat_le_sqrt_kappaDiag_mul_kappaBar (hQ : Q.PosDef) :
    kappaHat hQ ≤ Real.sqrt (kappaDiag Q * kappaBar Q) := by
  rw [kappaHat_def, qHat_eq_diagInvSqrt_mul_qBar hQ]
  refine (Matrix.l2CondNumber_mul_le (diagInvSqrt Q) (qBar hQ)).trans ?_
  rw [l2CondNumber_diagInvSqrt hQ, l2CondNumber_qBar_eq_sqrt_kappaBar hQ,
    ← Real.sqrt_mul (zero_le_one.trans (one_le_kappaDiag hQ))]

end NonemptyDim

section DiagonalCase

/-- For diagonal positive-definite `Q = diagonal v`, `jacobiPrecond (diagonal v) = 1`. -/
theorem jacobiPrecond_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    jacobiPrecond (diagonal v) = 1 := by
  rw [jacobiPrecond_def, diagInvSqrt_def, diagonal_mul_diagonal, diagonal_mul_diagonal,
    ← diagonal_one]
  refine congrArg diagonal (funext fun i ↦ ?_)
  simp only [diagonal_apply_eq]
  have hs : Real.sqrt (v i) ≠ 0 := (Real.sqrt_pos.mpr (hv i)).ne'
  calc
    (Real.sqrt (v i))⁻¹ * v i * (Real.sqrt (v i))⁻¹
      = (Real.sqrt (v i))⁻¹ * (Real.sqrt (v i) * Real.sqrt (v i)) * (Real.sqrt (v i))⁻¹ := by
        rw [Real.mul_self_sqrt (hv i).le]
    _ = 1 := by field_simp [hs]

private lemma qHat_mul_transpose_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    qHat (PosDef.diagonal hv) * (qHat (PosDef.diagonal hv))ᵀ = diagonal (fun i ↦ (v i)⁻¹) := by
  have hQ : (diagonal v).PosDef := PosDef.diagonal hv
  rw [qHat_eq_diagInvSqrt_mul_qBar hQ, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (diagInvSqrt (diagonal v)), qBar_mul_transpose_eq_jacobiPrecond hQ,
    jacobiPrecond_diagonal hv, Matrix.mul_one]
  calc
    diagInvSqrt (diagonal v) * (diagInvSqrt (diagonal v))ᵀ
      = diagInvSqrt (diagonal v) * diagInvSqrt (diagonal v) := by
        rw [diagInvSqrt_def, diagonal_transpose, ← diagInvSqrt_def]
    _ = diagInv (diagonal v) := diagInvSqrt_mul_diagInvSqrt hQ
    _ = diagonal (fun i ↦ (v i)⁻¹) := by rw [diagInv_def]; simp only [diagonal_apply_eq]

variable [NeZero d]

/-- For diagonal positive-definite `Q = diagonal v`, `kappaBar (diagonal v) = 1`. -/
theorem kappaBar_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    kappaBar (diagonal v) = 1 := by
  rw [kappaBar_def, jacobiPrecond_diagonal hv, l2CondNumber_one]

/-- For diagonal positive-definite `Q = diagonal v`, `mu2 = 1`. -/
theorem mu2_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    mu2 (PosDef.diagonal hv) = 1 := by
  rw [mu2_eq_opNorm_jacobiPrecond, jacobiPrecond_diagonal hv, ← diagonal_one, l2_opNorm_diagonal]
  simp

/-- For diagonal positive-definite `Q = diagonal v`, `mu1 = 1`. -/
theorem mu1_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    mu1 (PosDef.diagonal hv) = 1 := by
  rw [mu1_eq_inv_opNorm_inv_jacobiPrecond, jacobiPrecond_diagonal hv, inv_one, ← diagonal_one,
    l2_opNorm_diagonal]
  simp

/-- For diagonal positive-definite `Q = diagonal v`,
`rho2 = (Real.sqrt (qMin (diagonal v)))⁻¹`. -/
theorem rho2_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    rho2 (PosDef.diagonal hv) = (Real.sqrt (qMin (diagonal v)))⁻¹ := by
  have hQ : (diagonal v).PosDef := PosDef.diagonal hv
  have hsq : ‖qHat hQ‖ ^ 2 = (qMin (diagonal v))⁻¹ := by
    have h1 : ‖qHat hQ‖ = ‖(qHat hQ)ᵀ‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (l2_opNorm_conjTranspose (qHat hQ)).symm
    have h2 : ‖((qHat hQ)ᵀ)ᴴ * (qHat hQ)ᵀ‖ = ‖(qHat hQ)ᵀ‖ * ‖(qHat hQ)ᵀ‖ :=
      l2_opNorm_conjTranspose_mul_self (qHat hQ)ᵀ
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose,
      qHat_mul_transpose_diagonal hv, ← inv_diagonal_eq (fun i ↦ (hv i).ne'),
      opNorm_inv_diagonal_pos_eq_inv_qMin hv] at h2
    rw [sq, h1, ← h2]
  rw [rho2_def, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_inv]

/-- For diagonal positive-definite `Q = diagonal v`,
`rho1 = (Real.sqrt (qMax (diagonal v)))⁻¹`. -/
theorem rho1_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    rho1 (PosDef.diagonal hv) = (Real.sqrt (qMax (diagonal v)))⁻¹ := by
  have hQ : (diagonal v).PosDef := PosDef.diagonal hv
  have hsq : ‖(qHat hQ)⁻¹‖ ^ 2 = qMax (diagonal v) := by
    have hinv : ((qHat hQ) * (qHat hQ)ᵀ)⁻¹ = ((qHat hQ)⁻¹)ᴴ * (qHat hQ)⁻¹ := by
      rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, conjTranspose_eq_transpose_of_trivial]
    have hinv2 : ((qHat hQ) * (qHat hQ)ᵀ)⁻¹ = diagonal v := by
      rw [qHat_mul_transpose_diagonal hv, inv_diagonal_eq (fun i ↦ inv_ne_zero (hv i).ne')]
      simp only [inv_inv]
    have hnorm := l2_opNorm_conjTranspose_mul_self (qHat hQ)⁻¹
    rw [← hinv, hinv2, opNorm_diagonal_pos_eq_qMax hv] at hnorm
    rw [sq, ← hnorm]
  rw [rho1_def, ← Real.sqrt_sq (norm_nonneg _), hsq]

/-- For diagonal positive-definite `Q = diagonal v`,
`kappaHat (PosDef.diagonal hv) = Real.sqrt (kappaDiag (diagonal v))`. -/
theorem kappaHat_diagonal {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    kappaHat (PosDef.diagonal hv) = Real.sqrt (kappaDiag (diagonal v)) := by
  have hQ : (diagonal v).PosDef := PosDef.diagonal hv
  rw [kappaHat_eq_rho2_div_rho1 hQ, rho2_diagonal hv, rho1_diagonal hv, kappaDiag_def,
    Real.sqrt_div (qMax_pos hQ).le]
  have hmin_ne : Real.sqrt (qMin (diagonal v)) ≠ 0 := (Real.sqrt_pos.mpr (qMin_pos hQ)).ne'
  have hmax_ne : Real.sqrt (qMax (diagonal v)) ≠ 0 := (Real.sqrt_pos.mpr (qMax_pos hQ)).ne'
  field_simp [hmin_ne, hmax_ne]

end DiagonalCase

end SingularValuesAndCond

end Papers.arxiv_2402_07114
