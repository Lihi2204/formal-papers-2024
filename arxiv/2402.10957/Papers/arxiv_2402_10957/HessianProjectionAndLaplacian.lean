/-
Copyright (c) 2026 Joseph Hart, Bart van Bloemen Waanders, and the Formal Papers contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal
   Solution Sampling", arXiv:2402.10957, https://arxiv.org/abs/2402.10957. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10957.Defs
public import PaperLib.Analysis.Matrix.GeneralizedSpectrum

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hessian Projection, Laplacian-Like Priors, Weighted GSVD, and Sampling Cost (`arXiv:2402.10957`)

Formalization of the Hessian projection onto generalized eigenspaces of `(H, W_z)`, the
Laplacian-like prior precision operators and their weighted GSVD factorizations, Woodbury shifted
precision inverses, non-asymptotic rank-`q` truncation error bounds in the `M_u`-weighted operator
norm, the projected posterior optimal solution sampling rule, and the Appendix C computational cost
formulas.

## Main declarations

- **Hessian projection**: `hessianProjector`, `exists_ordered_hessian_eigenbasis`,
  `hessianProjector_idempotent`, `hessianProjector_selfAdjoint`, `hessianProjector_eq_one`,
  `hessianProjector_mul_inv_eq`, `hessianProjector_mul_inv_mulVec`.
- **Laplacian-like operators & weighted GSVD**: `laplacianOp`, `laplacianPrecision`,
  `posDef_laplacianOp`, `posDef_laplacianPrecision`, `IsWeightedGSVD`,
  `exists_isWeightedGSVD_of_posDef`, `laplacianPrecision_eq_of_weightedGSVD`,
  `laplacianPrecision_inv_eq_of_weightedGSVD`, `shiftedLaplacianPrecision_inv_eq`,
  `shiftedLaplacianPrecision_posDef`.
- **Rank-`q` truncations & operator-norm error bounds**: `truncatedLaplacianInv`,
  `truncatedShiftedLaplacianInv`, `truncatedLaplacianInvSqrt`, and their `M_u`-weighted
  `l2_opNorm` error bounds.
- **Projected posterior sampling & Appendix C cost**: `projectedPosteriorSample`,
  `projectedPosteriorSample_eq_sum_modes`, `lowFidelityCost`, `posteriorSamplingCost`,
  `lowFidelityCost_table_eq`, `posteriorSamplingCost_table_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.6: equations `\eqref{eqn:hess_gen_eig}` and
  `\eqref{eqn:proj_hess_inv}`.
- Section 5.1: weighted GSVD of `E_u⁻¹`,
  equations `\eqref{eqn:W_u_inv}` and `\eqref{eqn:W_u_shift_inv}`, rank-`q` truncations,
  Algorithm 1.
- Appendix C: low-fidelity cost `\tilde{O}`, posterior sampling cost `\tilde{P}`, Tables 4 and 5.

## Formalization Notes

- In Algorithm 1 line 7 (`main.tex` line 634), the sign in front of `P H⁻¹ B (θ_bar + θ_hat +
  θ_breve)` is printed as `+`; this formalization uses `-`, matching `\eqref{eqn:dis_sen_op}`
  (`∇_θ F(0) = -H⁻¹ B`) and lines 552, 578, and 589.
- In Section 4.6 (`main.tex` lines 583–584), the dimensions of `V` and `x` are printed with `m`
  rather than `n`; this formalization uses `V_r : Matrix (Fin n) (Fin r) ℝ` and `x : Fin n → ℝ`.
-/

public section

noncomputable section

open Matrix PaperLib PaperLib.Matrix

open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_10957

/-! ### 1. Hessian Projection (Section 4.6) -/

section HessianProjection

/-- Oblique `W_z`-orthogonal Hessian projector `P = V_r * V_rᵀ * W_z` onto the column span of
`V_r`. -/
def hessianProjector {n r : ℕ} (W_z : Matrix (Fin n) (Fin n) ℝ)
    (V_r : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.pencilProjector W_z V_r

/-- Definitional unfolding of `hessianProjector`. -/
theorem hessianProjector_def {n r : ℕ} (W_z : Matrix (Fin n) (Fin n) ℝ)
    (V_r : Matrix (Fin n) (Fin r) ℝ) :
    hessianProjector W_z V_r = Matrix.pencilProjector W_z V_r := by rfl

/-- Explicit product form `V_r * V_rᵀ * W_z` of `hessianProjector`. -/
theorem hessianProjector_eq_mul {n r : ℕ} (W_z : Matrix (Fin n) (Fin n) ℝ)
    (V_r : Matrix (Fin n) (Fin r) ℝ) :
    hessianProjector W_z V_r = V_r * V_rᵀ * W_z := by
  rw [hessianProjector_def, Matrix.pencilProjector_def]

/-- Idempotence `P * P = P` when the columns of `V_r` are `W_z`-orthonormal. -/
theorem hessianProjector_idempotent {n r : ℕ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    {V_r : Matrix (Fin n) (Fin r) ℝ} (hV : V_rᵀ * W_z * V_r = 1) :
    hessianProjector W_z V_r * hessianProjector W_z V_r = hessianProjector W_z V_r := by
  rw [hessianProjector_def]
  exact Matrix.pencilProjector_mul_self hV

/-- `W_z`-self-adjointness `W_z * P = Pᵀ * W_z` when `W_z` is symmetric. -/
theorem hessianProjector_selfAdjoint {n r : ℕ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.IsSymm) (V_r : Matrix (Fin n) (Fin r) ℝ) :
    W_z * hessianProjector W_z V_r = (hessianProjector W_z V_r)ᵀ * W_z := by
  rw [hessianProjector_def]
  exact (Matrix.transpose_pencilProjector_mul_eq hWz V_r).symm

/-- For a full `W_z`-orthonormal square basis `V`, the Hessian projector equals the identity. -/
theorem hessianProjector_eq_one {n : ℕ} {W_z V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * W_z * V = 1) :
    hessianProjector W_z V = 1 := by
  rw [hessianProjector_eq_mul]
  have hdet : IsUnit V.det := by
    have h := congrArg Matrix.det hV
    rw [det_mul, det_mul, det_transpose, det_one] at h
    exact IsUnit.of_mul_eq_one (V.det * W_z.det) (by linear_combination h)
  have hVtW : Vᵀ * W_z = V⁻¹ := (inv_eq_left_inv hV).symm
  rw [Matrix.mul_assoc, hVtW, mul_nonsing_inv V hdet]

/-- Existence of a `W_z`-orthonormal generalized eigenbasis for `(H, W_z)` with positive,
nonincreasing generalized eigenvalues `ρ`. -/
theorem exists_ordered_hessian_eigenbasis {n : ℕ} {H W_z : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (hWz : W_z.PosDef) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
      Vᵀ * W_z * V = 1 ∧ H * V = W_z * V * diagonal ρ ∧ (∀ j, 0 < ρ j) ∧ Antitone ρ := by
  have hSymm : (H - W_z).IsSymm := hH.isHermitian.isSymm.sub hWz.isHermitian.isSymm
  obtain ⟨V₀, d, hBasis, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hWz hSymm
  have hd_gt : ∀ j, -1 < d j :=
    hBasis.posDef_add_iff.mp (by simpa only [sub_add_cancel] using hH)
  let ρ₀ : Fin n → ℝ := fun j ↦ d j + 1
  let perm : Equiv.Perm (Fin n) := Tuple.sort ρ₀ * Fin.revPerm
  let V : Matrix (Fin n) (Fin n) ℝ := V₀.submatrix id perm
  let ρ : Fin n → ℝ := ρ₀ ∘ perm
  refine ⟨V, ρ, hBasis.transpose_submatrix_mul_mul_eq_one perm.injective, ?_, ?_, ?_⟩
  · have hVsub : Vᵀ * (H - W_z) * V = diagonal (d ∘ perm) := by
      ext k j
      have hentry :
          (Vᵀ * (H - W_z) * V) k j = (V₀ᵀ * (H - W_z) * V₀) (perm k) (perm j) := by
        simp [V, Matrix.mul_apply]
      rw [hentry, (isPencilEigenbasis_iff.mp hBasis).2]
      simp [diagonal_apply, perm.injective.eq_iff]
    have hBasis' : IsPencilEigenbasis (H - W_z) W_z V (d ∘ perm) :=
      isPencilEigenbasis_iff.mpr ⟨hBasis.transpose_submatrix_mul_mul_eq_one perm.injective, hVsub⟩
    calc H * V
        = (H - W_z) * V + W_z * V := by rw [← Matrix.add_mul, sub_add_cancel]
      _ = W_z * V * diagonal (d ∘ perm) + W_z * V * 1 := by
          rw [hBasis'.mul_eq_mul_diagonal, Matrix.mul_one]
      _ = W_z * V * diagonal ρ := by
          rw [← Matrix.mul_add, ← diagonal_one, diagonal_add]; rfl
  · intro j; dsimp only [ρ, ρ₀, Function.comp_apply]; linarith [hd_gt (perm j)]
  · exact (Tuple.monotone_sort ρ₀).comp_antitone Fin.rev_anti

private lemma isPencilEigenbasis_sub_of_hessian_eq {n : ℕ} {H W_z V : Matrix (Fin n) (Fin n) ℝ}
    {ρ : Fin n → ℝ} (hVWV : Vᵀ * W_z * V = 1) (hHV : H * V = W_z * V * diagonal ρ) :
    IsPencilEigenbasis (H - W_z) W_z V (fun j ↦ ρ j - 1) := by
  rw [isPencilEigenbasis_iff]
  refine ⟨hVWV, ?_⟩
  calc Vᵀ * (H - W_z) * V
      = Vᵀ * (H * V) - Vᵀ * W_z * V := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Vᵀ H V]
    _ = Vᵀ * (W_z * (V * diagonal ρ)) - 1 := by
          rw [hHV, hVWV]; simp only [Matrix.mul_assoc]
    _ = (Vᵀ * W_z * V) * diagonal ρ - 1 := by
          simp only [Matrix.mul_assoc]
    _ = diagonal (fun j ↦ ρ j - 1) := by
          rw [hVWV, Matrix.one_mul, ← diagonal_one, diagonal_sub]

/-- Matrix factorization of the projected inverse Hessian `P * H⁻¹`. -/
theorem hessianProjector_mul_inv_eq {n r : ℕ} {H W_z V : Matrix (Fin n) (Fin n) ℝ}
    {ρ : Fin n → ℝ} (hVWV : Vᵀ * W_z * V = 1) (hHV : H * V = W_z * V * diagonal ρ)
    (hH : H.PosDef) (hr : r ≤ n) {V_r : Matrix (Fin n) (Fin r) ℝ}
    (hVr : V_r = V.submatrix id (Fin.castLE hr)) :
    hessianProjector W_z V_r * H⁻¹ =
      V_r * diagonal (fun j ↦ (ρ (Fin.castLE hr j))⁻¹) * V_rᵀ := by
  have hBasis := isPencilEigenbasis_sub_of_hessian_eq hVWV hHV
  have hAddPos : ((H - W_z) + W_z).PosDef := by simpa only [sub_add_cancel] using hH
  have hproj := hBasis.pencilProjector_mul_inv_add_eq hAddPos (Fin.castLE hr)
  simp only [sub_add_cancel] at hproj
  rw [hessianProjector_def, hVr, hproj]
  congr 2; ext k j; simp [add_sub_cancel]

/-- Truncated modal expansion `(P * H⁻¹) *ᵥ x = ∑ j, ((v_j ⬝ᵥ x) / ρ_j) • v_j`. -/
theorem hessianProjector_mul_inv_mulVec {n r : ℕ} {H W_z V : Matrix (Fin n) (Fin n) ℝ}
    {ρ : Fin n → ℝ} (hVWV : Vᵀ * W_z * V = 1) (hHV : H * V = W_z * V * diagonal ρ)
    (hH : H.PosDef) (hr : r ≤ n) {V_r : Matrix (Fin n) (Fin r) ℝ}
    (hVr : V_r = V.submatrix id (Fin.castLE hr)) (x : Fin n → ℝ) :
    (hessianProjector W_z V_r * H⁻¹) *ᵥ x =
      ∑ j : Fin r, (((fun i ↦ V_r i j) ⬝ᵥ x) / ρ (Fin.castLE hr j)) •
        (fun i ↦ V_r i j) := by
  have hBasis := isPencilEigenbasis_sub_of_hessian_eq hVWV hHV
  have hAddPos : ((H - W_z) + W_z).PosDef := by simpa only [sub_add_cancel] using hH
  have hmulVec := hBasis.pencilProjector_mul_inv_add_mulVec hAddPos (Fin.castLE hr) x
  simp only [sub_add_cancel, add_sub_cancel] at hmulVec
  rw [hessianProjector_def, hVr]
  exact hmulVec

end HessianProjection

/-! ### 2. Laplacian-Like Operators, Weighted GSVD, and Woodbury Shifted Inverses (Section 5.1) -/

section LaplacianAndGSVD

/-- Laplacian-like elliptic operator `E = β • K + M`. -/
def laplacianOp {d : ℕ} (β : ℝ) (K M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  β • K + M

/-- Definitional unfolding of `laplacianOp`. -/
theorem laplacianOp_def {d : ℕ} (β : ℝ) (K M : Matrix (Fin d) (Fin d) ℝ) :
    laplacianOp β K M = β • K + M := by rfl

@[simp]
theorem laplacianOp_apply {d : ℕ} (β : ℝ) (K M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    laplacianOp β K M i j = β * K i j + M i j := by rfl

/-- Prior precision matrix `W = α⁻¹ • (Eᵀ * M⁻¹ * E)` built from `E = laplacianOp β K M`. -/
def laplacianPrecision {d : ℕ} (α β : ℝ) (K M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  α⁻¹ • ((laplacianOp β K M)ᵀ * M⁻¹ * laplacianOp β K M)

/-- Definitional unfolding of `laplacianPrecision`. -/
theorem laplacianPrecision_def {d : ℕ} (α β : ℝ) (K M : Matrix (Fin d) (Fin d) ℝ) :
    laplacianPrecision α β K M = α⁻¹ • ((laplacianOp β K M)ᵀ * M⁻¹ * laplacianOp β K M) := by rfl

/-- The Laplacian-like operator `E = β • K + M` is positive definite when `0 ≤ β`, `K.PosSemidef`,
and `M.PosDef`. -/
theorem posDef_laplacianOp {d : ℕ} {β : ℝ} {K M : Matrix (Fin d) (Fin d) ℝ}
    (hβ : 0 ≤ β) (hK : K.PosSemidef) (hM : M.PosDef) :
    (laplacianOp β K M).PosDef := by
  rw [laplacianOp_def, add_comm]; exact hM.add_posSemidef (hK.smul hβ)

/-- The precision matrix `W = α⁻¹ • (Eᵀ * M⁻¹ * E)` is positive definite when `0 < α`, `0 ≤ β`,
`K.PosSemidef`, and `M.PosDef`. -/
theorem posDef_laplacianPrecision {d : ℕ} {α β : ℝ} {K M : Matrix (Fin d) (Fin d) ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hK : K.PosSemidef) (hM : M.PosDef) :
    (laplacianPrecision α β K M).PosDef := by
  rw [laplacianPrecision_def]
  have hE : (laplacianOp β K M).PosDef := posDef_laplacianOp hβ hK hM
  have hstar : star (laplacianOp β K M) = (laplacianOp β K M)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hcongr : ((laplacianOp β K M)ᵀ * M⁻¹ * laplacianOp β K M).PosDef := by
    rw [← hstar]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hE.isUnit).mpr hM.inv
  exact hcongr.smul (inv_pos.mpr hα)

/-- Weighted generalized singular value decomposition (GSVD) of `E_inv` with left metric `M`
and right metric `M⁻¹`: `E_inv = V * diagonal π * Δᵀ * M⁻¹`, `Vᵀ * M * V = 1`,
`Δᵀ * M⁻¹ * Δ = 1`, and `∀ j, π j ≠ 0`. -/
def IsWeightedGSVD {m : ℕ} (E_inv M V Δ : Matrix (Fin m) (Fin m) ℝ) (π : Fin m → ℝ) : Prop :=
  E_inv = V * diagonal π * Δᵀ * M⁻¹ ∧ Vᵀ * M * V = 1 ∧ Δᵀ * M⁻¹ * Δ = 1 ∧ ∀ j, π j ≠ 0

/-- Definitional unfolding of `IsWeightedGSVD`. -/
theorem isWeightedGSVD_def {m : ℕ} (E_inv M V Δ : Matrix (Fin m) (Fin m) ℝ) (π : Fin m → ℝ) :
    IsWeightedGSVD E_inv M V Δ π =
      (E_inv = V * diagonal π * Δᵀ * M⁻¹ ∧ Vᵀ * M * V = 1 ∧ Δᵀ * M⁻¹ * Δ = 1 ∧
        ∀ j, π j ≠ 0) := by rfl

@[simp]
theorem isWeightedGSVD_iff {m : ℕ} {E_inv M V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ} :
    IsWeightedGSVD E_inv M V Δ π ↔
      E_inv = V * diagonal π * Δᵀ * M⁻¹ ∧ Vᵀ * M * V = 1 ∧ Δᵀ * M⁻¹ * Δ = 1 ∧
        ∀ j, π j ≠ 0 := by rfl

private lemma isUnit_of_mul_mul_eq_one {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (h : Aᵀ * B * A = 1) : IsUnit A ∧ IsUnit B := by
  have hdet := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, det_one] at hdet
  exact ⟨(isUnit_iff_isUnit_det A).mpr (IsUnit.of_mul_eq_one (B.det * A.det)
    (by linear_combination hdet)),
    (isUnit_iff_isUnit_det B).mpr (IsUnit.of_mul_eq_one (A.det * A.det)
      (by linear_combination hdet))⟩

private lemma inv_M_eq_of_transpose_mul_self {m : ℕ} {M V : Matrix (Fin m) (Fin m) ℝ}
    (hV : Vᵀ * M * V = 1) : M⁻¹ = V * Vᵀ := by
  obtain ⟨hVu, -⟩ := isUnit_of_mul_mul_eq_one hV
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hVu
  refine inv_eq_left_inv ?_
  calc (V * Vᵀ) * M
      = V * (Vᵀ * M * V) * V⁻¹ := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv V hV_det, Matrix.mul_one]
    _ = 1 := by rw [hV, Matrix.mul_one, mul_nonsing_inv V hV_det]

private lemma smul_diagonal_eq {m : ℕ} (c : ℝ) (f : Fin m → ℝ) :
    c • diagonal f = diagonal (fun j ↦ c * f j) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Existence of a weighted GSVD of `E⁻¹` with positive, nonincreasing singular values `π`
whenever `E.PosDef` and `M.PosDef`. -/
theorem exists_isWeightedGSVD_of_posDef {m : ℕ} {E M : Matrix (Fin m) (Fin m) ℝ}
    (hE : E.PosDef) (hM : M.PosDef) :
    ∃ (V Δ : Matrix (Fin m) (Fin m) ℝ) (π : Fin m → ℝ),
      IsWeightedGSVD E⁻¹ M V Δ π ∧ (∀ j, 0 < π j) ∧ Antitone π := by
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt M
  have hS_unit : IsUnit S := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hS_mul : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  let Q : Matrix (Fin m) (Fin m) ℝ := S * E⁻¹ * S
  have hQ_unit : IsUnit Q := (hS_unit.mul (isUnit_nonsing_inv_iff.mpr hE.isUnit)).mul hS_unit
  have hQt_unit : IsUnit Qᵀ := (isUnit_iff_isUnit_det Qᵀ).mpr
    (by simpa [det_transpose] using (isUnit_iff_isUnit_det Q).mp hQ_unit)
  have hQQ_pos : (Q * Qᵀ).PosDef := by
    have hstar : star Qᵀ = Q := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        transpose_transpose]
    simpa [hstar, Matrix.mul_one] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff
        (x := (1 : Matrix (Fin m) (Fin m) ℝ)) hQt_unit).mpr PosDef.one
  have hQQ_herm : (Q * Qᵀ).IsHermitian := hQQ_pos.isHermitian
  let U₁ : Matrix (Fin m) (Fin m) ℝ := hQQ_herm.eigenvectorUnitary
  let σ : Fin m → ℝ := hQQ_herm.eigenvalues
  have hU₁_diag : U₁ᵀ * (Q * Qᵀ) * U₁ = diagonal σ := by
    simpa only [U₁, σ, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose,
      Matrix.mul_assoc, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hQQ_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hσ_pos : ∀ j, 0 < σ j := hQQ_pos.eigenvalues_pos
  let perm : Equiv.Perm (Fin m) := Tuple.sort σ * Fin.revPerm
  let U₁' : Matrix (Fin m) (Fin m) ℝ := U₁.submatrix id perm
  let π : Fin m → ℝ := fun j ↦ Real.sqrt (σ (perm j))
  have hπ_pos : ∀ j, 0 < π j := fun j ↦ Real.sqrt_pos.mpr (hσ_pos (perm j))
  have hU₁'_left : U₁'ᵀ * U₁' = 1 := by
    have hU₁_t : U₁ᵀ * U₁ = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Unitary.coe_star_mul_self hQQ_herm.eigenvectorUnitary
    ext k j
    have hentry : (U₁'ᵀ * U₁') k j = (U₁ᵀ * U₁) (perm k) (perm j) := by
      simp [U₁', Matrix.mul_apply]
    rw [hentry, hU₁_t, Matrix.one_apply, Matrix.one_apply]; simp [perm.injective.eq_iff]
  have hU₁'_right : U₁' * U₁'ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mp hU₁'_left
  have hU₁'_diag : U₁'ᵀ * (Q * Qᵀ) * U₁' = diagonal (fun j ↦ σ (perm j)) := by
    ext k j
    have hentry :
        (U₁'ᵀ * (Q * Qᵀ) * U₁') k j = (U₁ᵀ * (Q * Qᵀ) * U₁) (perm k) (perm j) := by
      simp [U₁', Matrix.mul_apply]
    rw [hentry, hU₁_diag]; simp [diagonal_apply, perm.injective.eq_iff]
  let U₂ : Matrix (Fin m) (Fin m) ℝ := Qᵀ * U₁' * diagonal (fun j ↦ (π j)⁻¹)
  have hU₂t : U₂ᵀ = diagonal (fun j ↦ (π j)⁻¹) * U₁'ᵀ * Q := by
    simp [U₂, Matrix.transpose_mul, Matrix.mul_assoc]
  have hU₂_left : U₂ᵀ * U₂ = 1 := by
    calc U₂ᵀ * U₂
        = diagonal (fun j ↦ (π j)⁻¹) * (U₁'ᵀ * (Q * Qᵀ) * U₁') *
            diagonal (fun j ↦ (π j)⁻¹) := by
            rw [hU₂t]; simp only [U₂, Matrix.mul_assoc]
      _ = diagonal (fun j ↦ (π j)⁻¹ * σ (perm j) * (π j)⁻¹) := by
            rw [hU₁'_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
      _ = 1 := by
            rw [← diagonal_one]; congr 1; ext j
            have hsq : π j * π j = σ (perm j) := Real.mul_self_sqrt (hσ_pos (perm j)).le
            have hne : π j ≠ 0 := (hπ_pos j).ne'
            field_simp [hne]; linarith
  have hQ_svd : U₁' * diagonal π * U₂ᵀ = Q := by
    have hdiag_inv : diagonal π * diagonal (fun j ↦ (π j)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext j; exact mul_inv_cancel₀ (hπ_pos j).ne'
    calc U₁' * diagonal π * U₂ᵀ
        = U₁' * (diagonal π * diagonal (fun j ↦ (π j)⁻¹)) * (U₁'ᵀ * Q) := by
            rw [hU₂t]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hdiag_inv, Matrix.mul_one, ← Matrix.mul_assoc, hU₁'_right, Matrix.one_mul]
  let V : Matrix (Fin m) (Fin m) ℝ := hM.invSqrt * U₁'
  let Δ : Matrix (Fin m) (Fin m) ℝ := S * U₂
  refine ⟨V, Δ, π, ⟨?_, ?_, ?_, fun j ↦ (hπ_pos j).ne'⟩, hπ_pos,
    fun _ _ h ↦ Real.sqrt_le_sqrt ((Tuple.monotone_sort σ) (Fin.rev_anti h))⟩
  · have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
    symm
    calc V * diagonal π * Δᵀ * M⁻¹
        = hM.invSqrt * (U₁' * diagonal π * U₂ᵀ) * Sᵀ * M⁻¹ := by
            simp [V, Δ, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (hM.invSqrt * S) * E⁻¹ * ((S * S) * M⁻¹) := by
            rw [hQ_svd, hS_symm]; simp only [Q, Matrix.mul_assoc]
      _ = E⁻¹ := by
            rw [hM.invSqrt_mul_sqrt, Matrix.one_mul, hS_mul, mul_nonsing_inv M hM_det,
              Matrix.mul_one]
  · calc Vᵀ * M * V
        = U₁'ᵀ * (hM.invSqrt * M * hM.invSqrt) * U₁' := by
            simp [V, Matrix.transpose_mul, hM.isSymm_invSqrt.eq, Matrix.mul_assoc]
      _ = 1 := by rw [hM.invSqrt_mul_self_mul_invSqrt, Matrix.mul_one, hU₁'_left]
  · have hSMS : S * M⁻¹ * S = 1 := by
      rw [← hM.invSqrt_mul_invSqrt]
      calc S * (hM.invSqrt * hM.invSqrt) * S
          = (S * hM.invSqrt) * (hM.invSqrt * S) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hM.sqrt_mul_invSqrt, hM.invSqrt_mul_sqrt, Matrix.one_mul]
    calc Δᵀ * M⁻¹ * Δ
        = U₂ᵀ * (S * M⁻¹ * S) * U₂ := by
            simp [Δ, Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
      _ = 1 := by rw [hSMS, Matrix.mul_one, hU₂_left]

private lemma eq_of_isWeightedGSVD_inv {m : ℕ} {E M V Δ : Matrix (Fin m) (Fin m) ℝ}
    {π : Fin m → ℝ} (hGSVD : IsWeightedGSVD E⁻¹ M V Δ π) :
    E = Δ * diagonal (fun j ↦ (π j)⁻¹) * Vᵀ * M := by
  obtain ⟨hEinv, hV, hΔ, hπ⟩ := hGSVD
  obtain ⟨hVu, hMu⟩ := isUnit_of_mul_mul_eq_one hV
  obtain ⟨hΔu, _⟩ := isUnit_of_mul_mul_eq_one hΔ
  have hdiag_u : IsUnit (diagonal π) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ isUnit_iff_ne_zero.mpr (hπ j))
  have hΔt_u : IsUnit Δᵀ := (isUnit_iff_isUnit_det Δᵀ).mpr
    (by simpa [det_transpose] using (isUnit_iff_isUnit_det Δ).mp hΔu)
  have hEinv_u : IsUnit E⁻¹ := by
    rw [hEinv]
    exact ((hVu.mul hdiag_u).mul hΔt_u).mul (isUnit_nonsing_inv_iff.mpr hMu)
  have hE_det : IsUnit E.det :=
    (isUnit_iff_isUnit_det E).mp (isUnit_nonsing_inv_iff.mp hEinv_u)
  have hdiag_inv : diagonal (fun j ↦ (π j)⁻¹) * diagonal π = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; exact inv_mul_cancel₀ (hπ j)
  have h_left : (Δ * diagonal (fun j ↦ (π j)⁻¹) * Vᵀ * M) * E⁻¹ = 1 := by
    calc (Δ * diagonal (fun j ↦ (π j)⁻¹) * Vᵀ * M) * E⁻¹
        = Δ * diagonal (fun j ↦ (π j)⁻¹) * (Vᵀ * M * V) * diagonal π * Δᵀ * M⁻¹ := by
            rw [hEinv]; simp only [Matrix.mul_assoc]
      _ = Δ * (Δᵀ * M⁻¹) := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (diagonal _), hdiag_inv, Matrix.one_mul]
      _ = 1 := by
            have hΔtM : Δᵀ * M⁻¹ = Δ⁻¹ :=
              (inv_eq_left_inv (by simpa only [Matrix.mul_assoc] using hΔ)).symm
            rw [hΔtM, mul_nonsing_inv Δ ((isUnit_iff_isUnit_det Δ).mp hΔu)]
  calc E = (E⁻¹)⁻¹ := (nonsing_inv_nonsing_inv E hE_det).symm
    _ = Δ * diagonal (fun j ↦ (π j)⁻¹) * Vᵀ * M := inv_eq_left_inv h_left

/-- Factorization `W_u = α_u⁻¹ • (M_u * V * Π⁻² * Vᵀ * M_u)` from a weighted GSVD of
`E_u⁻¹ = (laplacianOp β_u K_u M_u)⁻¹`. -/
theorem laplacianPrecision_eq_of_weightedGSVD {m : ℕ} {α β : ℝ}
    {K M V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hGSVD : IsWeightedGSVD (laplacianOp β K M)⁻¹ M V Δ π) :
    laplacianPrecision α β K M =
      α⁻¹ • (M * V * diagonal (fun j ↦ (π j)⁻¹ ^ 2) * Vᵀ * M) := by
  have hE := eq_of_isWeightedGSVD_inv hGSVD
  obtain ⟨-, hMu⟩ := isUnit_of_mul_mul_eq_one hGSVD.2.1
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hMu
  have hMinvSymm : M⁻¹.IsSymm := by
    rw [inv_M_eq_of_transpose_mul_self hGSVD.2.1, IsSymm, transpose_mul, transpose_transpose]
  have hMsymm : M.IsSymm := by
    rw [← nonsing_inv_nonsing_inv M hM_det, IsSymm, transpose_nonsing_inv, hMinvSymm.eq]
  have hEt : (laplacianOp β K M)ᵀ = M * V * diagonal (fun j ↦ (π j)⁻¹) * Δᵀ := by
    rw [hE]; simp [Matrix.transpose_mul, hMsymm.eq, Matrix.mul_assoc]
  rw [laplacianPrecision_def]
  congr 1
  calc (laplacianOp β K M)ᵀ * M⁻¹ * laplacianOp β K M
      = (M * V * diagonal (fun j ↦ (π j)⁻¹)) * (Δᵀ * M⁻¹ * Δ) *
          (diagonal (fun j ↦ (π j)⁻¹) * Vᵀ * M) := by
          rw [hEt, hE]; simp only [Matrix.mul_assoc]
    _ = M * V * (diagonal (fun j ↦ (π j)⁻¹) * diagonal (fun j ↦ (π j)⁻¹)) * Vᵀ * M := by
          rw [hGSVD.2.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = M * V * diagonal (fun j ↦ (π j)⁻¹ ^ 2) * Vᵀ * M := by
          rw [diagonal_mul_diagonal]; congr 3; ext j; simp only [← sq]

/-- Inverse factorization `W_u⁻¹ = α_u • (V * Π² * Vᵀ)` from a weighted GSVD. -/
theorem laplacianPrecision_inv_eq_of_weightedGSVD {m : ℕ} {α β : ℝ}
    {K M V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hα : 0 < α) (hGSVD : IsWeightedGSVD (laplacianOp β K M)⁻¹ M V Δ π) :
    (laplacianPrecision α β K M)⁻¹ = α • (V * diagonal (fun j ↦ π j ^ 2) * Vᵀ) := by
  have hW := laplacianPrecision_eq_of_weightedGSVD (α := α) hGSVD
  obtain ⟨-, hMu⟩ := isUnit_of_mul_mul_eq_one hGSVD.2.1
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hMu
  have hMinv : M⁻¹ = V * Vᵀ := inv_M_eq_of_transpose_mul_self hGSVD.2.1
  have hdiag : diagonal (fun j ↦ π j ^ 2) * diagonal (fun j ↦ (π j)⁻¹ ^ 2) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j; have hne := hGSVD.2.2.2 j; field_simp [hne]
  rw [hW]
  refine inv_eq_left_inv ?_
  calc (α • (V * diagonal (fun j ↦ π j ^ 2) * Vᵀ)) *
          (α⁻¹ • (M * V * diagonal (fun j ↦ (π j)⁻¹ ^ 2) * Vᵀ * M))
      = (α * α⁻¹) • (V * diagonal (fun j ↦ π j ^ 2) * (Vᵀ * M * V) *
          diagonal (fun j ↦ (π j)⁻¹ ^ 2) * Vᵀ * M) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
    _ = V * (diagonal (fun j ↦ π j ^ 2) * diagonal (fun j ↦ (π j)⁻¹ ^ 2)) * Vᵀ * M := by
          rw [mul_inv_cancel₀ hα.ne', one_smul, hGSVD.2.1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, ← hMinv, nonsing_inv_mul M hM_det]

/-- Woodbury shifted precision inverse
`(α_d • W_u + μ • M_u)⁻¹ = α_u • (V * diagonal (fun j ↦ π j ^ 2 / (α_d + α_u * μ * π j ^ 2)) *
Vᵀ)`. -/
theorem shiftedLaplacianPrecision_inv_eq {m : ℕ} {α_u α_d β_u μ : ℝ}
    {K_u M_u V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hαu : 0 < α_u) (hαd : 0 < α_d) (hμ : 0 ≤ μ)
    (hGSVD : IsWeightedGSVD (laplacianOp β_u K_u M_u)⁻¹ M_u V Δ π) :
    (α_d • laplacianPrecision α_u β_u K_u M_u + μ • M_u)⁻¹ =
      α_u • (V * diagonal (fun j ↦ π j ^ 2 / (α_d + α_u * μ * π j ^ 2)) * Vᵀ) := by
  have hW := laplacianPrecision_eq_of_weightedGSVD (α := α_u) hGSVD
  obtain ⟨-, hMu⟩ := isUnit_of_mul_mul_eq_one hGSVD.2.1
  have hM_det : IsUnit M_u.det := (isUnit_iff_isUnit_det M_u).mp hMu
  have hMinv : M_u⁻¹ = V * Vᵀ := inv_M_eq_of_transpose_mul_self hGSVD.2.1
  have hMVVt : M_u * V * Vᵀ = 1 := by rw [Matrix.mul_assoc, ← hMinv, mul_nonsing_inv M_u hM_det]
  have hVVtM : V * Vᵀ * M_u = 1 := by rw [← hMinv, nonsing_inv_mul M_u hM_det]
  have hM_fac : M_u = M_u * V * (1 : Matrix (Fin m) (Fin m) ℝ) * Vᵀ * M_u := by
    calc M_u = (M_u * V * Vᵀ) * M_u := by rw [hMVVt, Matrix.one_mul]
      _ = M_u * V * 1 * Vᵀ * M_u := by rw [Matrix.mul_one]
  have hshift : α_d • laplacianPrecision α_u β_u K_u M_u + μ • M_u =
      M_u * V * diagonal (fun j ↦ α_d / (α_u * π j ^ 2) + μ) * Vᵀ * M_u := by
    calc α_d • laplacianPrecision α_u β_u K_u M_u + μ • M_u
        = M_u * V * ((α_d * α_u⁻¹) • diagonal (fun j ↦ (π j)⁻¹ ^ 2)) * Vᵀ * M_u +
            M_u * V * (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) * Vᵀ * M_u := by
            rw [hW, smul_smul]; conv_lhs => rhs; rw [hM_fac]
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = M_u * V * ((α_d * α_u⁻¹) • diagonal (fun j ↦ (π j)⁻¹ ^ 2) + μ • 1) * Vᵀ * M_u := by
            rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add]
      _ = M_u * V * diagonal (fun j ↦ α_d / (α_u * π j ^ 2) + μ) * Vᵀ * M_u := by
            congr 2; rw [← diagonal_one, smul_diagonal_eq, smul_diagonal_eq, diagonal_add]
            congr 1; ext j
            simp only [inv_pow, div_eq_mul_inv, mul_inv, mul_one, mul_assoc]
  rw [hshift]; refine inv_eq_left_inv ?_
  have hprod :
      α_u • (V * diagonal (fun j ↦ π j ^ 2 / (α_d + α_u * μ * π j ^ 2)) * Vᵀ) *
        (M_u * V * diagonal (fun j ↦ α_d / (α_u * π j ^ 2) + μ) * Vᵀ * M_u) =
      V * (diagonal (fun j ↦ α_u * (π j ^ 2 / (α_d + α_u * μ * π j ^ 2))) *
        diagonal (fun j ↦ α_d / (α_u * π j ^ 2) + μ)) * Vᵀ * M_u := by
    have h1 : α_u • (V * diagonal (fun j ↦ π j ^ 2 / (α_d + α_u * μ * π j ^ 2)) * Vᵀ) =
        V * diagonal (fun j ↦ α_u * (π j ^ 2 / (α_d + α_u * μ * π j ^ 2))) * Vᵀ := by
      rw [← smul_diagonal_eq, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1]
    calc (V * diagonal (fun j ↦ α_u * (π j ^ 2 / (α_d + α_u * μ * π j ^ 2))) * Vᵀ) *
            (M_u * V * diagonal (fun j ↦ α_d / (α_u * π j ^ 2) + μ) * Vᵀ * M_u)
        = V * diagonal (fun j ↦ α_u * (π j ^ 2 / (α_d + α_u * μ * π j ^ 2))) *
            (Vᵀ * M_u * V) * diagonal (fun j ↦ α_d / (α_u * π j ^ 2) + μ) * Vᵀ * M_u := by
            simp only [Matrix.mul_assoc]
      _ = V * (diagonal (fun j ↦ α_u * (π j ^ 2 / (α_d + α_u * μ * π j ^ 2))) *
            diagonal (fun j ↦ α_d / (α_u * π j ^ 2) + μ)) * Vᵀ * M_u := by
            rw [hGSVD.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, diagonal_mul_diagonal]
  have hdiag1 :
      diagonal (fun j ↦ α_u * (π j ^ 2 / (α_d + α_u * μ * π j ^ 2)) *
        (α_d / (α_u * π j ^ 2) + μ)) = 1 := by
    rw [← diagonal_one]; congr 1; ext j
    have hπj : π j ≠ 0 := hGSVD.2.2.2 j
    have hden : α_d + α_u * μ * π j ^ 2 ≠ 0 := by positivity
    field_simp [hαu.ne', hπj, hden]
  rw [hdiag1, Matrix.mul_one, hVVtM]

/-- Positive definiteness of the shifted precision `α_d • W_u + μ • M_u` when `0 < α_u`, `0 < α_d`,
`0 ≤ μ`, `0 ≤ β_u`, `K_u.PosSemidef`, and `M_u.PosDef`. -/
theorem shiftedLaplacianPrecision_posDef {m : ℕ} {α_u α_d β_u μ : ℝ}
    {K_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hαu : 0 < α_u) (hαd : 0 < α_d) (hμ : 0 ≤ μ) (hβ : 0 ≤ β_u)
    (hK : K_u.PosSemidef) (hM : M_u.PosDef) :
    (α_d • laplacianPrecision α_u β_u K_u M_u + μ • M_u).PosDef :=
  ((posDef_laplacianPrecision hαu hβ hK hM).smul hαd).add_posSemidef (hM.posSemidef.smul hμ)

end LaplacianAndGSVD

/-! ### 3. Rank-`q` Truncations and Exact Operator-Norm Error Bounds (Section 5.1) -/

section TruncationError

/-- Rank-`q` truncation of `W_u⁻¹ = α_u • (V * Π² * Vᵀ)`. -/
def truncatedLaplacianInv {m : ℕ} (α_u : ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (π : Fin m → ℝ) (q : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  α_u • (V * diagonal (fun j : Fin m ↦ if (j : ℕ) < q then π j ^ 2 else 0) * Vᵀ)

/-- Definitional unfolding of `truncatedLaplacianInv`. -/
theorem truncatedLaplacianInv_def {m : ℕ} (α_u : ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (π : Fin m → ℝ) (q : ℕ) :
    truncatedLaplacianInv α_u V π q =
      α_u • (V * diagonal (fun j : Fin m ↦ if (j : ℕ) < q then π j ^ 2 else 0) * Vᵀ) := by
  rfl

/-- Submatrix form of `truncatedLaplacianInv` for `q ≤ m`. -/
theorem truncatedLaplacianInv_eq_submatrix {m q : ℕ} (α_u : ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (π : Fin m → ℝ) (hq : q ≤ m) :
    truncatedLaplacianInv α_u V π q =
      α_u • (V.submatrix id (Fin.castLE hq) *
        diagonal (fun j : Fin q ↦ π (Fin.castLE hq j) ^ 2) *
        (V.submatrix id (Fin.castLE hq))ᵀ) := by
  rw [truncatedLaplacianInv_def]; congr 1; ext i l
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, transpose_apply, submatrix_apply, id_eq]
  have himg : (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ (j : ℕ) < q) =
      (Finset.univ : Finset (Fin q)).image (Fin.castLE hq) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  calc ∑ j : Fin m, V i j * (if (j : ℕ) < q then π j ^ 2 else 0) * V l j
      = ∑ j : Fin m, if (j : ℕ) < q then V i j * π j ^ 2 * V l j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    _ = ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ (j : ℕ) < q),
          V i j * π j ^ 2 * V l j := (Finset.sum_filter _ _).symm
    _ = ∑ j : Fin q, V i (Fin.castLE hq j) * π (Fin.castLE hq j) ^ 2 * V l (Fin.castLE hq j) := by
          rw [himg, Finset.sum_image]; intro a _ b _ hab; exact Fin.castLE_injective hq hab

/-- Rank-`q` truncation of `(α_d • W_u + μ • M_u)⁻¹`. -/
def truncatedShiftedLaplacianInv {m : ℕ} (α_u α_d μ : ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (π : Fin m → ℝ) (q : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  α_u • (V * diagonal (fun j : Fin m ↦
    if (j : ℕ) < q then π j ^ 2 / (α_d + α_u * μ * π j ^ 2) else 0) * Vᵀ)

/-- Definitional unfolding of `truncatedShiftedLaplacianInv`. -/
theorem truncatedShiftedLaplacianInv_def {m : ℕ} (α_u α_d μ : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (π : Fin m → ℝ) (q : ℕ) :
    truncatedShiftedLaplacianInv α_u α_d μ V π q =
      α_u • (V * diagonal (fun j : Fin m ↦
        if (j : ℕ) < q then π j ^ 2 / (α_d + α_u * μ * π j ^ 2) else 0) * Vᵀ) := by rfl

/-- Rank-`q` truncation of the square-root sampling factor `√α_u • (V * Π)`. -/
def truncatedLaplacianInvSqrt {m : ℕ} (α_u : ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (π : Fin m → ℝ) (q : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Real.sqrt α_u • (V * diagonal (fun j : Fin m ↦ if (j : ℕ) < q then π j else 0))

/-- Definitional unfolding of `truncatedLaplacianInvSqrt`. -/
theorem truncatedLaplacianInvSqrt_def {m : ℕ} (α_u : ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (π : Fin m → ℝ) (q : ℕ) :
    truncatedLaplacianInvSqrt α_u V π q =
      Real.sqrt α_u • (V * diagonal (fun j : Fin m ↦ if (j : ℕ) < q then π j else 0)) := by rfl

/-- When `0 ≤ α_u`, `L_q * L_qᵀ = truncatedLaplacianInv α_u V π q`. -/
theorem truncatedLaplacianInvSqrt_mul_transpose {m : ℕ} {α_u : ℝ} (hα : 0 ≤ α_u)
    (V : Matrix (Fin m) (Fin m) ℝ) (π : Fin m → ℝ) (q : ℕ) :
    truncatedLaplacianInvSqrt α_u V π q * (truncatedLaplacianInvSqrt α_u V π q)ᵀ =
      truncatedLaplacianInv α_u V π q := by
  rw [truncatedLaplacianInvSqrt_def, truncatedLaplacianInv_def, Matrix.smul_mul,
    Matrix.transpose_smul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα]
  congr 1; simp only [Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  congr 3; ext j; split_ifs <;> ring

/-- Exactness when `m ≤ q` for `truncatedLaplacianInv`. -/
theorem truncatedLaplacianInv_eq_inv_of_le {m q : ℕ} {α_u β_u : ℝ}
    {K_u M_u V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hα : 0 < α_u) (hGSVD : IsWeightedGSVD (laplacianOp β_u K_u M_u)⁻¹ M_u V Δ π)
    (hm : m ≤ q) :
    truncatedLaplacianInv α_u V π q = (laplacianPrecision α_u β_u K_u M_u)⁻¹ := by
  rw [laplacianPrecision_inv_eq_of_weightedGSVD hα hGSVD, truncatedLaplacianInv_def]
  congr 4; ext j; simp [Nat.lt_of_lt_of_le j.isLt hm]

/-- Exactness when `m ≤ q` for `truncatedShiftedLaplacianInv`. -/
theorem truncatedShiftedLaplacianInv_eq_inv_of_le {m q : ℕ} {α_u α_d β_u μ : ℝ}
    {K_u M_u V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hαu : 0 < α_u) (hαd : 0 < α_d) (hμ : 0 ≤ μ)
    (hGSVD : IsWeightedGSVD (laplacianOp β_u K_u M_u)⁻¹ M_u V Δ π) (hm : m ≤ q) :
    truncatedShiftedLaplacianInv α_u α_d μ V π q =
      (α_d • laplacianPrecision α_u β_u K_u M_u + μ • M_u)⁻¹ := by
  rw [shiftedLaplacianPrecision_inv_eq hαu hαd hμ hGSVD, truncatedShiftedLaplacianInv_def]
  congr 4; ext j; simp [Nat.lt_of_lt_of_le j.isLt hm]

/-- Exactness when `m ≤ q` for `truncatedLaplacianInvSqrt`. -/
theorem truncatedLaplacianInvSqrt_eq_full_of_le {m q : ℕ} (α_u : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (π : Fin m → ℝ) (hm : m ≤ q) :
    truncatedLaplacianInvSqrt α_u V π q = Real.sqrt α_u • (V * diagonal π) := by
  rw [truncatedLaplacianInvSqrt_def]
  congr 3; ext j; simp [Nat.lt_of_lt_of_le j.isLt hm]

private lemma l2_opNorm_orthogonal_mul {m : ℕ} (U D : Matrix (Fin m) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) : ‖U * D‖ = ‖D‖ := by
  have hsq : ‖U * D‖ * ‖U * D‖ = ‖D‖ * ‖D‖ := by
    calc ‖U * D‖ * ‖U * D‖
        = ‖(U * D)ᴴ * (U * D)‖ := (Matrix.l2_opNorm_conjTranspose_mul_self (U * D)).symm
      _ = ‖Dᴴ * (Uᵀ * U) * D‖ := by
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
            Matrix.mul_assoc]
      _ = ‖Dᴴ * D‖ := by rw [hU, Matrix.mul_one]
      _ = ‖D‖ * ‖D‖ := Matrix.l2_opNorm_conjTranspose_mul_self D
  rw [← sq, ← sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma l2_opNorm_mul_transpose_orthogonal {m : ℕ} (D U : Matrix (Fin m) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) : ‖D * Uᵀ‖ = ‖D‖ := by
  calc ‖D * Uᵀ‖
      = ‖(D * Uᵀ)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose (D * Uᵀ)).symm
    _ = ‖U * Dᴴ‖ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
          transpose_transpose]
    _ = ‖Dᴴ‖ := l2_opNorm_orthogonal_mul U Dᴴ hU
    _ = ‖D‖ := Matrix.l2_opNorm_conjTranspose D

private lemma sqrt_mul_V_orthogonal {m : ℕ} {M V : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hV : Vᵀ * M * V = 1) :
    (CFC.sqrt M * V)ᵀ * (CFC.sqrt M * V) = 1 := by
  have hS_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hS_mul : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  calc (CFC.sqrt M * V)ᵀ * (CFC.sqrt M * V)
      = Vᵀ * (CFC.sqrt M * CFC.sqrt M) * V := by
          rw [Matrix.transpose_mul, hS_symm]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hS_mul, hV]

private lemma l2_opNorm_sqrt_mul_smul_diag_sub_truncated_le {m q : ℕ} {α : ℝ}
    {M V : Matrix (Fin m) (Fin m) ℝ} {f : Fin m → ℝ}
    (hα : 0 < α) (hM : M.PosDef) (hV : Vᵀ * M * V = 1)
    (hf_nn : ∀ j, 0 ≤ f j) {B : ℝ} (hB_nn : 0 ≤ B)
    (hle : ∀ j : Fin m, ¬ ((j : ℕ) < q) → f j ≤ B) :
    ‖CFC.sqrt M *
        (α • (V * diagonal f * Vᵀ) -
          α • (V * diagonal (fun j : Fin m ↦ if (j : ℕ) < q then f j else 0) * Vᵀ)) *
        CFC.sqrt M‖ ≤ α * B := by
  have hS_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  let U : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt M * V
  have hU : Uᵀ * U = 1 := sqrt_mul_V_orthogonal hM hV
  let d : Fin m → ℝ := fun j ↦ if (j : ℕ) < q then 0 else f j
  have hdiag : diagonal f - diagonal (fun j : Fin m ↦ if (j : ℕ) < q then f j else 0) =
      diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [d, hij]; split_ifs <;> ring
  have hsub : CFC.sqrt M *
      (α • (V * diagonal f * Vᵀ) -
        α • (V * diagonal (fun j : Fin m ↦ if (j : ℕ) < q then f j else 0) * Vᵀ)) *
      CFC.sqrt M = α • (U * diagonal d * Uᵀ) := by
    rw [← smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc CFC.sqrt M * (V * diagonal f * Vᵀ -
            V * diagonal (fun j : Fin m ↦ if (j : ℕ) < q then f j else 0) * Vᵀ) * CFC.sqrt M
        = CFC.sqrt M * (V * (diagonal f -
            diagonal (fun j : Fin m ↦ if (j : ℕ) < q then f j else 0)) * Vᵀ) * CFC.sqrt M := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal d * Uᵀ := by
            rw [hdiag]; simp only [U, Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
  rw [hsub, norm_smul, Real.norm_of_nonneg hα.le, l2_opNorm_mul_transpose_orthogonal _ U hU,
    l2_opNorm_orthogonal_mul U _ hU, Matrix.l2_opNorm_diagonal]
  refine mul_le_mul_of_nonneg_left ?_ hα.le
  refine (pi_norm_le_iff_of_nonneg hB_nn).mpr fun j ↦ ?_
  dsimp only [d]; split_ifs with hj
  · simpa using hB_nn
  · rw [Real.norm_of_nonneg (hf_nn j)]; exact hle j hj

/-- Exact non-asymptotic `M_u`-weighted operator-norm error bound for rank-`q` truncation of
`W_u⁻¹`: `‖M_u^{1/2} * (W_u⁻¹ - trunc_q) * M_u^{1/2}‖ ≤ α_u * π_q ^ 2`. -/
theorem l2_opNorm_sqrt_mul_laplacianPrecision_inv_sub_truncated_le {m q : ℕ} {α_u β_u : ℝ}
    {K_u M_u V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hα : 0 < α_u) (hM : M_u.PosDef)
    (hGSVD : IsWeightedGSVD (laplacianOp β_u K_u M_u)⁻¹ M_u V Δ π)
    (hπ_nonneg : ∀ j, 0 ≤ π j) (hπ_anti : Antitone π) (hq : q < m) :
    ‖CFC.sqrt M_u *
        ((laplacianPrecision α_u β_u K_u M_u)⁻¹ - truncatedLaplacianInv α_u V π q) *
        CFC.sqrt M_u‖ ≤ α_u * π ⟨q, hq⟩ ^ 2 := by
  rw [laplacianPrecision_inv_eq_of_weightedGSVD hα hGSVD, truncatedLaplacianInv_def]
  exact l2_opNorm_sqrt_mul_smul_diag_sub_truncated_le hα hM hGSVD.2.1
    (fun _ ↦ sq_nonneg _) (sq_nonneg _) fun j hj ↦
      pow_le_pow_left₀ (hπ_nonneg j) (hπ_anti (Fin.mk_le_mk.mpr (le_of_not_gt hj))) 2

/-- Exact non-asymptotic `M_u`-weighted operator-norm error bound for rank-`q` truncation of
`(α_d • W_u + μ • M_u)⁻¹`: error is at most `(α_u / α_d) * π_q ^ 2`. -/
theorem l2_opNorm_sqrt_mul_shiftedLaplacianPrecision_inv_sub_truncated_le {m q : ℕ}
    {α_u α_d β_u μ : ℝ} {K_u M_u V Δ : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hαu : 0 < α_u) (hαd : 0 < α_d) (hμ : 0 ≤ μ) (hM : M_u.PosDef)
    (hGSVD : IsWeightedGSVD (laplacianOp β_u K_u M_u)⁻¹ M_u V Δ π)
    (hπ_nonneg : ∀ j, 0 ≤ π j) (hπ_anti : Antitone π) (hq : q < m) :
    ‖CFC.sqrt M_u *
        ((α_d • laplacianPrecision α_u β_u K_u M_u + μ • M_u)⁻¹ -
          truncatedShiftedLaplacianInv α_u α_d μ V π q) *
        CFC.sqrt M_u‖ ≤ (α_u / α_d) * π ⟨q, hq⟩ ^ 2 := by
  rw [shiftedLaplacianPrecision_inv_eq hαu hαd hμ hGSVD, truncatedShiftedLaplacianInv_def,
    show (α_u / α_d) * π ⟨q, hq⟩ ^ 2 = α_u * (π ⟨q, hq⟩ ^ 2 / α_d) by ring]
  refine l2_opNorm_sqrt_mul_smul_diag_sub_truncated_le hαu hM hGSVD.2.1
    (fun j ↦ div_nonneg (sq_nonneg _) (by positivity)) (div_nonneg (sq_nonneg _) hαd.le)
    fun j hj ↦ ?_
  have hnum : π j ^ 2 ≤ π ⟨q, hq⟩ ^ 2 :=
    pow_le_pow_left₀ (hπ_nonneg j) (hπ_anti (Fin.mk_le_mk.mpr (le_of_not_gt hj))) 2
  have hden : α_d ≤ α_d + α_u * μ * π j ^ 2 := by
    linarith [mul_nonneg (mul_nonneg hαu.le hμ) (sq_nonneg (π j))]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hαd hden).trans
    (div_le_div_of_nonneg_right hnum hαd.le)

/-- Exact non-asymptotic `M_u`-weighted operator-norm error bound for rank-`q` truncation of the
square-root sampling factor `√α_u • (V * Π)`: error is at most `√α_u * π_q`. -/
theorem l2_opNorm_sqrt_mul_laplacianPrecision_invSqrt_sub_truncated_le {m q : ℕ} {α_u : ℝ}
    {M_u V : Matrix (Fin m) (Fin m) ℝ} {π : Fin m → ℝ}
    (hM : M_u.PosDef) (hV : Vᵀ * M_u * V = 1)
    (hπ_nonneg : ∀ j, 0 ≤ π j) (hπ_anti : Antitone π) (hq : q < m) :
    ‖CFC.sqrt M_u * (Real.sqrt α_u • (V * diagonal π) - truncatedLaplacianInvSqrt α_u V π q)‖ ≤
      Real.sqrt α_u * π ⟨q, hq⟩ := by
  let U : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt M_u * V
  have hU : Uᵀ * U = 1 := sqrt_mul_V_orthogonal hM hV
  let d : Fin m → ℝ := fun j ↦ if (j : ℕ) < q then 0 else π j
  have hdiag : diagonal π - diagonal (fun j : Fin m ↦ if (j : ℕ) < q then π j else 0) =
      diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [d, hij]; split_ifs <;> ring
  have hsub : CFC.sqrt M_u *
      (Real.sqrt α_u • (V * diagonal π) - truncatedLaplacianInvSqrt α_u V π q) =
      Real.sqrt α_u • (U * diagonal d) := by
    rw [truncatedLaplacianInvSqrt_def, ← smul_sub, Matrix.mul_smul, ← Matrix.mul_sub, hdiag,
      Matrix.mul_assoc]
  rw [hsub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α_u),
    l2_opNorm_orthogonal_mul U _ hU, Matrix.l2_opNorm_diagonal]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg α_u)
  refine (pi_norm_le_iff_of_nonneg (hπ_nonneg ⟨q, hq⟩)).mpr fun j ↦ ?_
  dsimp only [d]; split_ifs with hj
  · simpa using hπ_nonneg ⟨q, hq⟩
  · rw [Real.norm_of_nonneg (hπ_nonneg j)]
    exact hπ_anti (Fin.mk_le_mk.mpr (le_of_not_gt hj))

end TruncationError

/-! ### 4. Projected Posterior Optimal Solution Sampling (Algorithm 1) and Appendix C Costs -/

section AlgorithmAndCosts

/-- Projected posterior optimal solution sample
`z̃ - (P * H⁻¹ * B) *ᵥ (θ_bar + θ_hat + θ_breve)` (Algorithm 1 line 7, with the `-` sign matching
`\eqref{eqn:dis_sen_op}`). -/
def projectedPosteriorSample {m n : ℕ} (ztilde : Fin n → ℝ)
    (P H : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (ThetaIdx m n) ℝ)
    (θ_bar θ_hat θ_breve : ThetaIdx m n → ℝ) : Fin n → ℝ :=
  ztilde - (P * H⁻¹ * B) *ᵥ (θ_bar + θ_hat + θ_breve)

/-- Definitional unfolding of `projectedPosteriorSample`. -/
theorem projectedPosteriorSample_def {m n : ℕ} (ztilde : Fin n → ℝ)
    (P H : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (ThetaIdx m n) ℝ)
    (θ_bar θ_hat θ_breve : ThetaIdx m n → ℝ) :
    projectedPosteriorSample ztilde P H B θ_bar θ_hat θ_breve =
      ztilde - (P * H⁻¹ * B) *ᵥ (θ_bar + θ_hat + θ_breve) := by rfl

/-- Modal expansion of `projectedPosteriorSample` via the rank-`r` Hessian projector `P` and
generalized eigenbasis `(V, ρ)` of `(H, W_z)`. -/
theorem projectedPosteriorSample_eq_sum_modes {m n r : ℕ} {H W_z V : Matrix (Fin n) (Fin n) ℝ}
    {ρ : Fin n → ℝ} (hVWV : Vᵀ * W_z * V = 1) (hHV : H * V = W_z * V * diagonal ρ)
    (hH : H.PosDef) (hr : r ≤ n) {V_r : Matrix (Fin n) (Fin r) ℝ}
    (hVr : V_r = V.submatrix id (Fin.castLE hr)) (ztilde : Fin n → ℝ)
    (B : Matrix (Fin n) (ThetaIdx m n) ℝ) (θ_bar θ_hat θ_breve : ThetaIdx m n → ℝ) :
    projectedPosteriorSample ztilde (hessianProjector W_z V_r) H B θ_bar θ_hat θ_breve =
      ztilde - ∑ j : Fin r,
        (((fun i ↦ V_r i j) ⬝ᵥ (B *ᵥ (θ_bar + θ_hat + θ_breve))) / ρ (Fin.castLE hr j)) •
          (fun i ↦ V_r i j) := by
  rw [projectedPosteriorSample_def, ← mulVec_mulVec,
    hessianProjector_mul_inv_mulVec hVWV hHV hH hr hVr]

/-- When using the full basis `V` (`r = n`), `projectedPosteriorSample` recovers the exact
unprojected posterior optimal solution sample `z̃ - (H⁻¹ * B) *ᵥ (θ_bar + θ_hat + θ_breve)`. -/
theorem projectedPosteriorSample_full_eq {m n : ℕ} {W_z V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * W_z * V = 1) (ztilde : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (ThetaIdx m n) ℝ) (θ_bar θ_hat θ_breve : ThetaIdx m n → ℝ) :
    projectedPosteriorSample ztilde (hessianProjector W_z V) H B θ_bar θ_hat θ_breve =
      ztilde - (H⁻¹ * B) *ᵥ (θ_bar + θ_hat + θ_breve) := by
  rw [projectedPosteriorSample_def, hessianProjector_eq_one hV, Matrix.one_mul]

/-- Total computational cost `Õ` of low-fidelity Newton-CG optimization in PDE solves:
`n_iter * f_tilde + n_iter * (1 + 2 * n_adj) * a_tilde`. -/
def lowFidelityCost (n_iter n_adj f_tilde a_tilde : ℝ) : ℝ :=
  n_iter * f_tilde + n_iter * (1 + 2 * n_adj) * a_tilde

/-- Definitional unfolding of `lowFidelityCost`. -/
theorem lowFidelityCost_def (n_iter n_adj f_tilde a_tilde : ℝ) :
    lowFidelityCost n_iter n_adj f_tilde a_tilde =
      n_iter * f_tilde + n_iter * (1 + 2 * n_adj) * a_tilde := by rfl

/-- Total computational cost `P̃` of Algorithm 1 posterior sampling in PDE solves:
`N * f + (s + 1 + 4 * r + 4 * l_H) * a_tilde + 2 * (q + l_E) * e_u +
(s + 4 * r + 4 * l_H + 2 * N) * e_z`. -/
def posteriorSamplingCost (N s q r l_E l_H f a_tilde e_u e_z : ℝ) : ℝ :=
  N * f + (s + 1 + 4 * r + 4 * l_H) * a_tilde + 2 * (q + l_E) * e_u +
    (s + 4 * r + 4 * l_H + 2 * N) * e_z

/-- Definitional unfolding of `posteriorSamplingCost`. -/
theorem posteriorSamplingCost_def (N s q r l_E l_H f a_tilde e_u e_z : ℝ) :
    posteriorSamplingCost N s q r l_E l_H f a_tilde e_u e_z =
      N * f + (s + 1 + 4 * r + 4 * l_H) * a_tilde + 2 * (q + l_E) * e_u +
        (s + 4 * r + 4 * l_H + 2 * N) * e_z := by rfl

/-- Illustrative low-fidelity optimization cost evaluation `Õ = 15900` (`1.59 × 10⁴`). -/
theorem lowFidelityCost_table_eq : lowFidelityCost 50 50 15 3 = 15900 := by
  rw [lowFidelityCost_def]; norm_num

/-- Illustrative posterior sampling cost evaluation `P̃ = 2587` (`2.587 × 10³`). -/
theorem posteriorSamplingCost_table_eq :
    posteriorSamplingCost 2 100 500 50 10 10 100 3 1 1 = 2587 := by
  rw [posteriorSamplingCost_def]; norm_num

/-- In the illustrative cost comparison, posterior sampling is strictly cheaper than low-fidelity
optimization. -/
theorem posteriorSamplingCost_lt_lowFidelityCost_table :
    posteriorSamplingCost 2 100 500 50 10 10 100 3 1 1 < lowFidelityCost 50 50 15 3 := by
  rw [posteriorSamplingCost_table_eq, lowFidelityCost_table_eq]; norm_num

end AlgorithmAndCosts

end Papers.arxiv_2402_10957
