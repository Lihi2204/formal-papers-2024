module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, "Useful Compact
   Representations for Data-Fitting", arXiv:2403.12206, https://arxiv.org/abs/2403.12206.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2403_12206.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# General Rank-Two Compact Representations and Direct-Hessian Duality

Closed-form block-partitioned compact representations for the Dennis–Moré arbitrary-parameter
rank-two inverse-Hessian and direct-Hessian quasi-Newton recurrences over finite-dimensional real
Euclidean space under standard Lean axioms, together with explicit middle-matrix inversion,
necessary and sufficient nonsingularity characterizations, storage-complexity identities,
Powell–Symmetric–Broyden specialization, and a smooth strongly convex counterexample analyzing the
swapped upper-triangular Gram factor in the direct-Hessian middle block.

## Main declarations

* **Explicit middle-matrix inversion & nonsingularity**: `compactHMiddle_mul_inv`,
  `compactHMiddleInv_mul`, `compactHMiddle_inv_eq`, `det_compactHMiddle`,
  `isUnit_compactHMiddle_iff`, `isUnit_compactHMiddle_iff_isUnit_gramUpper`,
  `diagPart_gramUpper`, and `compactHMidBlock22_eq_gramUpper_sub`.
* **Storage-count identities**: `fullCompactStorageCount` (`fullCompactStorageCount_eq`) and
  `limitedMemoryStorageCount` (`two_mul_limitedMemoryStorageCount`,
  `limitedMemoryStorageCount_linear_in_dim`).
* **Inverse-Hessian compact representation**: `compactHMatrix_eq_outer_mul_inv`,
  `rankTwoHRec_eq_compactHMatrix`, `rankTwoHRec_iterDiff_eq_compactHMatrix`,
  `compactHMatrix_mulVec_last_secant`, and `invBFGSRec_eq_compactHMatrix_self`.
* **Direct-Hessian compact representation & PSB specialization**: `compactBMiddle_mul_inv`,
  `compactBMiddleInv_mul`, `compactBMiddle_inv_eq`, `det_compactBMiddle`,
  `isUnit_compactBMiddle_iff`, `compactBMidBlock22_eq_gramUpper_sub`,
  `compactBMatrix_eq_outer_mul_inv`, `rankTwoBRec_eq_compactBMatrix`,
  `rankTwoBRec_iterDiff_eq_compactBMatrix`, `compactBMatrix_mulVec_last_secant`, and
  `psbRec_eq_compactBMatrix`.
* **Symmetric-Gram agreement & quartic counterexample**:
  `compactBMatrixLiteral_eq_compactBMatrix_of_isSymm_gram`,
  `compactBMatrixLiteral_eq_rankTwoBRec_of_le_one`,
  `compactBMatrixLiteral_eq_rankTwoBRec_of_symm_hessian`, smooth strongly convex objective
  `errataQuarticObj` with gradient `errataQuarticGrad` and Hessian `errataQuarticHessian`
  (`hasFDerivAt_errataQuarticObj`, `fderiv_errataQuarticGrad_apply`, `contDiff_errataQuarticObj`,
  `posDef_errataQuarticHessian`, `strictConvexOn_errataQuarticObj`), and the `d = 2, k = 2`
  counterexample `errataQuartic_compactBMatrixLiteral_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.12206v2`):
* `\label{sec:compactProof}`,
  `\label{eq:compactshort}`: `compactHMatrix_eq_outer_mul_inv`, `rankTwoHRec_eq_compactHMatrix`,
  `rankTwoHRec_iterDiff_eq_compactHMatrix`, `compactHMatrix_mulVec_last_secant`.
* `\label{eq:memk}`, `\label{eq:meml}` (`main.tex` lines 539–568): `diagPart_gramUpper`,
  `compactHMidBlock22_eq_gramUpper_sub`, `fullCompactStorageCount`,
  `limitedMemoryStorageCount`.
* `\label{eq:invM}`, `\label{eq:M}` (`main.tex` lines 570–591): `compactHMiddle_mul_inv`,
  `compactHMiddleInv_mul`, `compactHMiddle_inv_eq`, `det_compactHMiddle`,
  `isUnit_compactHMiddle_iff`.
* `\label{thm:compB}`, `\label{eq:compthrm2}` (`main.tex` lines 595–619):
  `compactBMiddle_inv_eq`, `isUnit_compactBMiddle_iff`, `rankTwoBRec_eq_compactBMatrix`,
  `rankTwoBRec_iterDiff_eq_compactBMatrix`, `psbRec_eq_compactBMatrix`.

## Formalization Notes

In `\label{thm:compB}` (`\label{eq:compthrm2}` of `arXiv:2403.12206v2`, `main.tex` lines 595–617),
the proof derives the direct-Hessian compact representation from `\label{thm:compH}` by
interchanging $H_0 \leftrightarrow B_0$, $Y_k \leftrightarrow S_k$, and $V_k \leftrightarrow C_k$.
Under $Y_k \leftrightarrow S_k$, the unmarked upper-triangular factor
$R_k = R_k^{SY} = \mathrm{triu}(S_k^T Y_k)$ transforms to
$R_k^{YS} = \mathrm{triu}(Y_k^T S_k) = L_k^T + D_k$, so the `(2, 2)` block of the middle matrix is
$R_k^{YS} + (R_k^{YS})^T - (D_k + S_k^T B_0 S_k) = L_k + L_k^T + D_k - S_k^T B_0 S_k$
(`compactBMidBlock22`) rather than the printed $R_k + R_k^T - (D_k + S_k^T B_0 S_k)$
(`compactBMidBlock22Literal`). The two expressions coincide whenever $S_k^T Y_k$ is symmetric
(including $k \le 1$ and exact quadratic objectives with symmetric Hessian; see
`compactBMatrixLiteral_eq_compactBMatrix_of_isSymm_gram`), but differ at $k = 2$ on the smooth
strongly convex quartic $f(u, v) = u^4 + u^2 v^2 + v^4 + u^2 + v^2$ with $B_0 = I_2$ and positive
curvature pairs (`errataQuartic_compactBMatrixLiteral_counterexample`), where
`compactBMatrixLiteral` also fails the secant equation $B_2 s_1 = y_1$.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_12206

/-! ### Explicit Middle-Matrix Inversion and Necessary/Sufficient Nonsingularity -/

private lemma fromBlocks_zero_antiDiag_mul_inv {k : ℕ}
    (R W : Matrix (Fin k) (Fin k) ℝ) (hR : IsUnit R) :
    Matrix.fromBlocks 0 R Rᵀ W *
      Matrix.fromBlocks (-R⁻¹ᵀ * W * R⁻¹) R⁻¹ᵀ R⁻¹ 0 = 1 := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hR_mul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  have hRt_mul : Rᵀ * R⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul R hdet, Matrix.transpose_one]
  have h21 : Rᵀ * (-R⁻¹ᵀ * W * R⁻¹) + W * R⁻¹ = 0 := by
    calc
      Rᵀ * (-R⁻¹ᵀ * W * R⁻¹) + W * R⁻¹
          = -((Rᵀ * R⁻¹ᵀ) * W * R⁻¹) + W * R⁻¹ := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hRt_mul, Matrix.one_mul, neg_add_cancel]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hR_mul, hRt_mul, h21,
    Matrix.fromBlocks_one]

private lemma fromBlocks_zero_antiDiag_inv_mul {k : ℕ}
    (R W : Matrix (Fin k) (Fin k) ℝ) (hR : IsUnit R) :
    Matrix.fromBlocks (-R⁻¹ᵀ * W * R⁻¹) R⁻¹ᵀ R⁻¹ 0 *
      Matrix.fromBlocks 0 R Rᵀ W = 1 := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hinv_R : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hinv_Rt : R⁻¹ᵀ * Rᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv R hdet, Matrix.transpose_one]
  have h12 : -R⁻¹ᵀ * W * R⁻¹ * R + R⁻¹ᵀ * W = 0 := by
    calc
      -R⁻¹ᵀ * W * R⁻¹ * R + R⁻¹ᵀ * W
          = -(R⁻¹ᵀ * W * (R⁻¹ * R)) + R⁻¹ᵀ * W := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hinv_R, Matrix.mul_one, neg_add_cancel]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hinv_R, hinv_Rt, h12,
    Matrix.fromBlocks_one]

/-- Right-inverse identity `compactHMiddle H₀ s y v * compactHMiddleInv H₀ s y v = 1` whenever
`v i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem compactHMiddle_mul_inv {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {v : Fin k → Fin d → ℝ}
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    compactHMiddle H₀ s y v * compactHMiddleInv H₀ s y v = 1 := by
  rw [compactHMiddle_def, compactHMiddleInv_def]
  exact fromBlocks_zero_antiDiag_mul_inv (gramUpper v y) (compactHMidBlock22 H₀ s y)
    ((isUnit_gramUpper_iff v y).mpr hvy)

/-- Left-inverse identity `compactHMiddleInv H₀ s y v * compactHMiddle H₀ s y v = 1` whenever
`v i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem compactHMiddleInv_mul {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {v : Fin k → Fin d → ℝ}
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    compactHMiddleInv H₀ s y v * compactHMiddle H₀ s y v = 1 := by
  rw [compactHMiddle_def, compactHMiddleInv_def]
  exact fromBlocks_zero_antiDiag_inv_mul (gramUpper v y) (compactHMidBlock22 H₀ s y)
    ((isUnit_gramUpper_iff v y).mpr hvy)

/-- Explicit block-inverse formula `(compactHMiddle H₀ s y v)⁻¹ = compactHMiddleInv H₀ s y v`
whenever `v i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem compactHMiddle_inv_eq {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {v : Fin k → Fin d → ℝ}
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    (compactHMiddle H₀ s y v)⁻¹ = compactHMiddleInv H₀ s y v :=
  Matrix.inv_eq_right_inv (compactHMiddle_mul_inv H₀ s y hvy)

private def blockSwapPerm (k : ℕ) (i : Fin k) : Equiv.Perm (Fin k ⊕ Fin k) :=
  Equiv.swap (Sum.inl i) (Sum.inr i)

private lemma list_prod_blockSwapPerm_apply {k : ℕ} {l : List (Fin k)} (hl : l.Nodup)
    (x : Fin k ⊕ Fin k) :
    ((l.map (blockSwapPerm k)).prod) x =
      match x with
      | Sum.inl j => if j ∈ l then Sum.inr j else Sum.inl j
      | Sum.inr j => if j ∈ l then Sum.inl j else Sum.inr j := by
  induction l with
  | nil =>
    cases x <;> simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hl']
    cases x with
    | inl j =>
      by_cases hja : j = a
      · subst hja
        simp [ha, blockSwapPerm]
      · by_cases hjl : j ∈ l
        · have hne1 : (Sum.inr j : Fin k ⊕ Fin k) ≠ Sum.inl a := Sum.inr_ne_inl
          have hne2 : (Sum.inr j : Fin k ⊕ Fin k) ≠ Sum.inr a := fun h ↦ hja (Sum.inr.inj h)
          simp [List.mem_cons, hja, hjl, blockSwapPerm, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · have hne1 : (Sum.inl j : Fin k ⊕ Fin k) ≠ Sum.inl a := fun h ↦ hja (Sum.inl.inj h)
          have hne2 : (Sum.inl j : Fin k ⊕ Fin k) ≠ Sum.inr a := Sum.inl_ne_inr
          simp [List.mem_cons, hja, hjl, blockSwapPerm, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    | inr j =>
      by_cases hja : j = a
      · subst hja
        simp [ha, blockSwapPerm]
      · by_cases hjl : j ∈ l
        · have hne1 : (Sum.inl j : Fin k ⊕ Fin k) ≠ Sum.inl a := fun h ↦ hja (Sum.inl.inj h)
          have hne2 : (Sum.inl j : Fin k ⊕ Fin k) ≠ Sum.inr a := Sum.inl_ne_inr
          simp [List.mem_cons, hja, hjl, blockSwapPerm, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · have hne1 : (Sum.inr j : Fin k ⊕ Fin k) ≠ Sum.inl a := Sum.inr_ne_inl
          have hne2 : (Sum.inr j : Fin k ⊕ Fin k) ≠ Sum.inr a := fun h ↦ hja (Sum.inr.inj h)
          simp [List.mem_cons, hja, hjl, blockSwapPerm, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma list_prod_sign_blockSwapPerm {k : ℕ} (l : List (Fin k)) :
    (((l.map (blockSwapPerm k)).map Equiv.Perm.sign).prod) = (-1 : ℤˣ) ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsa : Equiv.Perm.sign (blockSwapPerm k a) = (-1 : ℤˣ) :=
      Equiv.Perm.sign_swap Sum.inl_ne_inr
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, hsa, List.length_cons, pow_succ']

private lemma det_fromBlocks_zero_one_one_zero (k : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) 0).det = (-1 : ℝ) ^ k := by
  have hsub : Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) 0 =
      (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ).submatrix
        (Equiv.sumComm (Fin k) (Fin k)) id := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hperm : ((List.finRange k).map (blockSwapPerm k)).prod = Equiv.sumComm (Fin k) (Fin k) := by
    ext x
    rw [list_prod_blockSwapPerm_apply (List.nodup_finRange k)]
    cases x <;> simp [List.mem_finRange]
  have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) = (-1 : ℤˣ) ^ k := by
    rw [← hperm, map_list_prod, list_prod_sign_blockSwapPerm, List.length_finRange]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one, hsign]
  simp [Units.val_pow_eq_pow_val]

private lemma det_fromBlocks_zero₁₁ {k : ℕ} (B C D : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) B C D).det =
      (-1 : ℝ) ^ k * (B.det * C.det) := by
  let J : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 0 (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) 0
  have hmul : Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) B C D * J =
      Matrix.fromBlocks B 0 D C := by
    simp only [J, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, det_fromBlocks_zero_one_one_zero k, Matrix.det_fromBlocks_zero₁₂] at hdet
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) B C D).det
        = (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) B C D).det *
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [hpow, mul_one]
    _ = ((Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) B C D).det * (-1 : ℝ) ^ k) *
          (-1 : ℝ) ^ k := by ring
    _ = (-1 : ℝ) ^ k * (B.det * C.det) := by rw [hdet]; ring

/-- Determinant of `compactHMiddle H₀ s y v` expressed via `(gramUpper v y).det`. -/
theorem det_compactHMiddle_eq_neg_one_pow_mul_sq_det {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    (compactHMiddle H₀ s y v).det = (-1 : ℝ) ^ k * (gramUpper v y).det ^ 2 := by
  rw [compactHMiddle_def, det_fromBlocks_zero₁₁, Matrix.det_transpose, sq]

/-- Exact determinant formula `(compactHMiddle H₀ s y v).det = (-1) ^ k * (∏ i, v i ⬝ᵥ y i) ^ 2`. -/
theorem det_compactHMiddle {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    (compactHMiddle H₀ s y v).det = (-1 : ℝ) ^ k * (∏ i : Fin k, v i ⬝ᵥ y i) ^ 2 := by
  rw [det_compactHMiddle_eq_neg_one_pow_mul_sq_det, det_gramUpper]

/-- Necessary and sufficient nonsingularity condition for the middle matrix `compactHMiddle`:
`IsUnit (compactHMiddle H₀ s y v)` holds if and only if `v i ⬝ᵥ y i ≠ 0` for every `i : Fin k`. -/
theorem isUnit_compactHMiddle_iff {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    IsUnit (compactHMiddle H₀ s y v) ↔ ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0 := by
  have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_compactHMiddle]
  simp [hsign, Finset.prod_ne_zero_iff]

/-- `compactHMiddle H₀ s y v` is invertible iff its upper-triangular block `gramUpper v y` is. -/
theorem isUnit_compactHMiddle_iff_isUnit_gramUpper {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    IsUnit (compactHMiddle H₀ s y v) ↔ IsUnit (gramUpper v y) := by
  rw [isUnit_compactHMiddle_iff, isUnit_gramUpper_iff]

/-- Diagonal part of the upper-triangular Gram factor `gramUpper x y` equals `gramDiag x y`. -/
theorem diagPart_gramUpper {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    diagPart (gramUpper x y) = gramDiag x y := by
  ext i j
  simp only [diagPart_apply, gramUpper_apply, gramDiag_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma dotProduct_mulVec_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : Fin d → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq,
    dotProduct_comm]

/-- Residual Gram decomposition of `compactHMidBlock22`: for symmetric `H₀`, setting
`z i = s i - H₀ *ᵥ y i` gives `compactHMidBlock22 H₀ s y = R^{ZY} + (R^{ZY})ᵀ - D^{ZY}`. -/
theorem compactHMidBlock22_eq_gramUpper_sub {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin k → Fin d → ℝ) :
    compactHMidBlock22 H₀ s y =
      gramUpper (fun i ↦ s i - H₀ *ᵥ y i) y +
        (gramUpper (fun i ↦ s i - H₀ *ᵥ y i) y)ᵀ -
        gramDiag (fun i ↦ s i - H₀ *ᵥ y i) y := by
  have hsym : ∀ i j : Fin k, (H₀ *ᵥ y i) ⬝ᵥ y j = y i ⬝ᵥ (H₀ *ᵥ y j) := fun i j ↦
    dotProduct_mulVec_of_isSymm hH₀ (y i) (y j)
  ext i j
  simp only [compactHMidBlock22_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.transpose_apply, gramUpper_apply, gramDiag_apply, sub_dotProduct]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.le, ↓reduceIte, not_le.mpr hij, hij.ne, add_zero, zero_add, sub_zero, hsym i j]
  · simp only [le_refl, ↓reduceIte, hsym i i]
    ring
  · simp only [not_le.mpr hji, ↓reduceIte, hji.le, hji.ne', zero_add, sub_zero,
      dotProduct_comm (H₀ *ᵥ y j)]

/-! ### Full-History and Limited-Memory Storage Counts -/

/-- Exact scalar storage count `d + 2 d k + 2 (k (k + 1) / 2)` for a direct full-history compact
implementation storing a constant diagonal `H₀`, `d × k` matrices `V_k` and `Z_k`, and
upper-triangular `k × k` matrices `R_k^{VY}` and `R_k^{ZY}`. -/
def fullCompactStorageCount (d k : ℕ) : ℕ :=
  d + 2 * d * k + 2 * (k * (k + 1) / 2)

/-- Definitional unfolding of `fullCompactStorageCount`. -/
theorem fullCompactStorageCount_def (d k : ℕ) :
    fullCompactStorageCount d k = d + 2 * d * k + 2 * (k * (k + 1) / 2) := rfl

/-- Closed polynomial form `fullCompactStorageCount d k = d + 2 * d * k + k * (k + 1)`. -/
theorem fullCompactStorageCount_eq (d k : ℕ) :
    fullCompactStorageCount d k = d + 2 * d * k + k * (k + 1) := by
  rw [fullCompactStorageCount_def,
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))]

/-- Exact scalar storage count `1 + 3 l d + 3 (l (l + 1) / 2)` for the limited-memory compact
representation with adaptive scalar initialization `γ_k • I_d`, three `d × l` matrices `V_k, S_k,
Y_k`, and three `l × l` upper-triangular Gram factors `R_k^{VY}, R_k, R_k^{YY}`. -/
def limitedMemoryStorageCount (d l : ℕ) : ℕ :=
  1 + 3 * l * d + 3 * (l * (l + 1) / 2)

/-- Definitional unfolding of `limitedMemoryStorageCount`. -/
theorem limitedMemoryStorageCount_def (d l : ℕ) :
    limitedMemoryStorageCount d l = 1 + 3 * l * d + 3 * (l * (l + 1) / 2) := rfl

/-- Clearing the triangular factor denominator in `limitedMemoryStorageCount`. -/
theorem two_mul_limitedMemoryStorageCount (d l : ℕ) :
    2 * limitedMemoryStorageCount d l = 2 + 6 * l * d + 3 * (l * (l + 1)) := by
  have hdvd : 2 ∣ l * (l + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self l)
  have htri : 2 * (3 * (l * (l + 1) / 2)) = 3 * (l * (l + 1)) := by
    calc
      2 * (3 * (l * (l + 1) / 2)) = 3 * (2 * (l * (l + 1) / 2)) := by ring
      _ = 3 * (l * (l + 1)) := by rw [Nat.mul_div_cancel' hdvd]
  calc
    2 * limitedMemoryStorageCount d l
        = 2 + 6 * l * d + 2 * (3 * (l * (l + 1) / 2)) := by
            rw [limitedMemoryStorageCount_def]; ring
    _ = 2 + 6 * l * d + 3 * (l * (l + 1)) := by rw [htri]

/-- Affine-linear dependence of `limitedMemoryStorageCount d l` on problem dimension `d` with slope
`3 * l` and `k`-independent intercept `1 + 3 * (l * (l + 1) / 2)`. -/
theorem limitedMemoryStorageCount_linear_in_dim (d l : ℕ) :
    limitedMemoryStorageCount d l = (1 + 3 * (l * (l + 1) / 2)) + (3 * l) * d := by
  rw [limitedMemoryStorageCount_def]
  ring

/-! ### General Rank-Two Inverse-Hessian Compact Representation -/

/-- Explicit inverse form `H₀ + U_k M_k⁻¹ U_kᵀ` with `compactHMiddleInv` substituted for `M_k⁻¹`
whenever `v i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem compactHMatrix_eq_outer_mul_inv {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {v : Fin k → Fin d → ℝ}
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    compactHMatrix H₀ s y v =
      H₀ + compactHOuter H₀ s y v * compactHMiddleInv H₀ s y v * (compactHOuter H₀ s y v)ᵀ := by
  rw [compactHMatrix_def, compactHMiddle_inv_eq H₀ s y hvy]

private noncomputable def compactHGain {d k : ℕ} (v y : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  colMatrix v * (gramUpper v y)⁻¹ᵀ

private lemma compactHGain_mul_gramUpper_transpose {d k : ℕ} {v y : Fin k → Fin d → ℝ}
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    compactHGain v y * (gramUpper v y)ᵀ = colMatrix v := by
  have hdet : IsUnit (gramUpper v y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_gramUpper_iff v y).mpr hvy)
  have hRt : (gramUpper v y)⁻¹ᵀ * (gramUpper v y)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
  rw [compactHGain, Matrix.mul_assoc, hRt, Matrix.mul_one]

private lemma compactHMatrix_eq_gain {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {v : Fin k → Fin d → ℝ}
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    let K := compactHGain v y
    let Z := colMatrix (fun j ↦ s j - H₀ *ᵥ y j)
    let W := compactHMidBlock22 H₀ s y
    compactHMatrix H₀ s y v = H₀ - K * W * Kᵀ + Z * Kᵀ + K * Zᵀ := by
  intro K Z W
  have hZ : colMatrix s - H₀ * colMatrix y = Z := by
    rw [mul_colMatrix, ← colMatrix_sub]
    rfl
  have hKt : (gramUpper v y)⁻¹ * (colMatrix v)ᵀ = Kᵀ := by
    simp [K, compactHGain, Matrix.transpose_mul]
  rw [compactHMatrix_eq_outer_mul_inv H₀ s y hvy, compactHOuter_def, hZ, compactHMiddleInv_def,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero]
  have h1 : (colMatrix v * (-(gramUpper v y)⁻¹ᵀ * W * (gramUpper v y)⁻¹) +
      Z * (gramUpper v y)⁻¹) * (colMatrix v)ᵀ = -K * W * Kᵀ + Z * Kᵀ := by
    calc
      (colMatrix v * (-(gramUpper v y)⁻¹ᵀ * W * (gramUpper v y)⁻¹) +
          Z * (gramUpper v y)⁻¹) * (colMatrix v)ᵀ
          = -(colMatrix v * (gramUpper v y)⁻¹ᵀ) * W * ((gramUpper v y)⁻¹ * (colMatrix v)ᵀ) +
              Z * ((gramUpper v y)⁻¹ * (colMatrix v)ᵀ) := by
                simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -K * W * Kᵀ + Z * Kᵀ := by rw [hKt]; rfl
  rw [h1]
  change H₀ + ((-K * W * Kᵀ + Z * Kᵀ) + K * Zᵀ) = H₀ - K * W * Kᵀ + Z * Kᵀ + K * Zᵀ
  ext p p'
  simp only [Matrix.neg_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
  ring

private def padZeroCol {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin (k + 1)) ℝ :=
  Matrix.of fun p j ↦ Fin.lastCases 0 (fun m ↦ A p m) j

private lemma padZeroCol_castSucc {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (p : Fin d) (m : Fin k) :
    padZeroCol A p m.castSucc = A p m := by
  simp [padZeroCol]

private lemma padZeroCol_last {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (p : Fin d) :
    padZeroCol A p (Fin.last k) = 0 := by
  simp [padZeroCol]

private lemma compactHGain_succ {d k : ℕ} {v y : Fin (k + 1) → Fin d → ℝ}
    (hvy : ∀ i : Fin (k + 1), v i ⬝ᵥ y i ≠ 0) :
    let v₀ := v ∘ Fin.castSucc
    let y₀ := y ∘ Fin.castSucc
    let K₀ := compactHGain v₀ y₀
    let vk := v (Fin.last k)
    let yk := y (Fin.last k)
    let ρ := vk ⬝ᵥ yk
    let u : Fin (k + 1) → ℝ :=
      Fin.lastCases (1 / ρ) (fun m ↦ -(1 / ρ) * (K₀ᵀ *ᵥ yk) m)
    compactHGain v y = padZeroCol K₀ + Matrix.vecMulVec vk u := by
  intro v₀ y₀ K₀ vk yk ρ u
  have hvy₀ : ∀ i : Fin k, v₀ i ⬝ᵥ y₀ i ≠ 0 := fun i ↦ hvy i.castSucc
  have hρ : ρ ≠ 0 := hvy (Fin.last k)
  let M : Matrix (Fin d) (Fin (k + 1)) ℝ := padZeroCol K₀ + Matrix.vecMulVec vk u
  have hK₀ : K₀ * (gramUpper v₀ y₀)ᵀ = colMatrix v₀ :=
    compactHGain_mul_gramUpper_transpose hvy₀
  have hRq : gramUpper v₀ y₀ *ᵥ (K₀ᵀ *ᵥ yk) = (colMatrix v₀)ᵀ *ᵥ yk := by
    rw [Matrix.mulVec_mulVec]
    have htr : gramUpper v₀ y₀ * K₀ᵀ = (colMatrix v₀)ᵀ := by
      simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hK₀
    rw [htr]
  have hMR : M * (gramUpper v y)ᵀ = colMatrix v := by
    ext p j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction j using Fin.lastCases with
    | last =>
      have hsum : (∑ m : Fin k, M p m.castSucc * (gramUpper v y)ᵀ m.castSucc (Fin.last k)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          rw [Matrix.transpose_apply, gramUpper_apply_of_gt v y (Fin.castSucc_lt_last m), mul_zero]
      rw [hsum, zero_add, Matrix.transpose_apply, gramUpper_apply_diag]
      simp only [M, Matrix.add_apply, padZeroCol_last, Matrix.vecMulVec_apply, u,
        Fin.lastCases_last, zero_add, colMatrix_apply]
      change (vk p * (1 / ρ)) * ρ = vk p
      field_simp [hρ]
    | cast l =>
      have hcast : ∀ m : Fin k,
          (gramUpper v y)ᵀ m.castSucc l.castSucc = (gramUpper v₀ y₀)ᵀ m l := fun m ↦ by
        simp [gramUpper_apply, v₀, y₀]
      have hlast : (gramUpper v y)ᵀ (Fin.last k) l.castSucc = v₀ l ⬝ᵥ yk := by
        rw [Matrix.transpose_apply, gramUpper_apply_of_le v y (Fin.le_last l.castSucc)]
        rfl
      simp only [hcast, hlast, M, Matrix.add_apply, padZeroCol_castSucc, padZeroCol_last,
        Matrix.vecMulVec_apply, u, Fin.lastCases_castSucc, Fin.lastCases_last, zero_add]
      have hsum1 : (∑ m : Fin k, K₀ p m * (gramUpper v₀ y₀)ᵀ m l) = v₀ l p := by
        rw [← Matrix.mul_apply, hK₀, colMatrix_apply]
      have hsum2 : (∑ m : Fin k, (K₀ᵀ *ᵥ yk) m * (gramUpper v₀ y₀)ᵀ m l) = v₀ l ⬝ᵥ yk := by
        have hl := congr_fun hRq l
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, colMatrix_apply] at hl ⊢
        calc
          (∑ m : Fin k, (K₀ᵀ *ᵥ yk) m * gramUpper v₀ y₀ l m)
              = ∑ m : Fin k, gramUpper v₀ y₀ l m * (K₀ᵀ *ᵥ yk) m :=
                  Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
          _ = v₀ l ⬝ᵥ yk := hl
      have hsplit :
          (∑ m : Fin k,
              (K₀ p m + vk p * (-(1 / ρ) * (K₀ᵀ *ᵥ yk) m)) * (gramUpper v₀ y₀)ᵀ m l) =
            (∑ m : Fin k, K₀ p m * (gramUpper v₀ y₀)ᵀ m l) -
              vk p * (1 / ρ) * (∑ m : Fin k, (K₀ᵀ *ᵥ yk) m * (gramUpper v₀ y₀)ᵀ m l) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsplit, hsum1, hsum2, sub_add_cancel]
      rfl
  have hdet : IsUnit (gramUpper v y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_gramUpper_iff v y).mpr hvy)
  have hRt_inv : (gramUpper v y)ᵀ * (gramUpper v y)⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one]
  calc
    compactHGain v y = (M * (gramUpper v y)ᵀ) * (gramUpper v y)⁻¹ᵀ := by
      rw [hMR, compactHGain]
    _ = M := by rw [Matrix.mul_assoc, hRt_inv, Matrix.mul_one]

/-- **General Rank-Two Inverse-Hessian Compact Representation**: for any symmetric initial matrix
`H₀` and vector sequences `s, y, v : Fin k → Fin d → ℝ` satisfying `v i ⬝ᵥ y i ≠ 0` for all `i`,
the dense rank-two recursion `rankTwoHRec H₀ s y v` equals `compactHMatrix H₀ s y v`. -/
theorem rankTwoHRec_eq_compactHMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y v : Fin k → Fin d → ℝ)
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    rankTwoHRec H₀ s y v = compactHMatrix H₀ s y v := by
  induction k with
  | zero => rw [rankTwoHRec_zero, compactHMatrix_zero]
  | succ k ih =>
    let s₀ := s ∘ Fin.castSucc
    let y₀ := y ∘ Fin.castSucc
    let v₀ := v ∘ Fin.castSucc
    have hvy₀ : ∀ i : Fin k, v₀ i ⬝ᵥ y₀ i ≠ 0 := fun i ↦ hvy i.castSucc
    rw [rankTwoHRec_succ, ih s₀ y₀ v₀ hvy₀]
    let K₀ := compactHGain v₀ y₀
    let z : Fin (k + 1) → Fin d → ℝ := fun j ↦ s j - H₀ *ᵥ y j
    let z₀ : Fin k → Fin d → ℝ := z ∘ Fin.castSucc
    let Z₀ := colMatrix z₀
    let Z₁ := colMatrix z
    let W₀ := compactHMidBlock22 H₀ s₀ y₀
    let W₁ := compactHMidBlock22 H₀ s y
    let Hk := compactHMatrix H₀ s₀ y₀ v₀
    let sk := s (Fin.last k)
    let yk := y (Fin.last k)
    let vk := v (Fin.last k)
    let zk := z (Fin.last k)
    let ρ := vk ⬝ᵥ yk
    let q : Fin k → ℝ := K₀ᵀ *ᵥ yk
    let w : Fin k → ℝ := Z₀ᵀ *ᵥ yk
    let e : Fin (k + 1) → ℝ := Fin.lastCases 1 (fun m ↦ -q m)
    let u : Fin (k + 1) → ℝ := (1 / ρ) • e
    have hu : (Fin.lastCases (1 / ρ) (fun m ↦ -(1 / ρ) * q m) : Fin (k + 1) → ℝ) = u := by
      ext j
      induction j using Fin.lastCases <;> simp [u, e]
    have hK₁ : compactHGain v y = padZeroCol K₀ + Matrix.vecMulVec vk u := by
      have hraw : compactHGain v y = padZeroCol K₀ +
          Matrix.vecMulVec vk (Fin.lastCases (1 / ρ) (fun m ↦ -(1 / ρ) * q m)) :=
        compactHGain_succ hvy
      rwa [hu] at hraw
    have hHk_gain : Hk = H₀ - K₀ * W₀ * K₀ᵀ + Z₀ * K₀ᵀ + K₀ * Z₀ᵀ :=
      compactHMatrix_eq_gain H₀ s₀ y₀ hvy₀
    have hH₁_gain : compactHMatrix H₀ s y v =
        H₀ - compactHGain v y * W₁ * (compactHGain v y)ᵀ +
          Z₁ * (compactHGain v y)ᵀ + compactHGain v y * Z₁ᵀ :=
      compactHMatrix_eq_gain H₀ s y hvy
    have hsymH₀ : ∀ x : Fin d → ℝ, (H₀ *ᵥ x) ⬝ᵥ yk = x ⬝ᵥ (H₀ *ᵥ yk) := fun x ↦
      dotProduct_mulVec_of_isSymm hH₀ x yk
    have hW_cc : ∀ m l : Fin k, W₁ m.castSucc l.castSucc = W₀ m l := fun m l ↦ by
      simp [W₁, W₀, compactHMidBlock22_apply, s₀, y₀]
    have hW_cl : ∀ m : Fin k, W₁ m.castSucc (Fin.last k) = w m := fun m ↦ by
      have hlt : m.castSucc < Fin.last k := Fin.castSucc_lt_last m
      simp only [W₁, compactHMidBlock22_apply, hlt.le, ↓reduceIte, not_le.mpr hlt, hlt.ne,
        add_zero, zero_add]
      have hw : w m = z₀ m ⬝ᵥ yk := by
        simp [w, Z₀, Matrix.mulVec, dotProduct]
      rw [hw]
      simp only [z₀, z, Function.comp_apply, sub_dotProduct, hsymH₀]
      rfl
    have hW_lc : ∀ l : Fin k, W₁ (Fin.last k) l.castSucc = w l := fun l ↦ by
      have hsym_apply : W₁ (Fin.last k) l.castSucc = W₁ l.castSucc (Fin.last k) :=
        (isSymm_compactHMidBlock22 hH₀ s y).apply l.castSucc (Fin.last k)
      exact hsym_apply.trans (hW_cl l)
    have hW_ll : W₁ (Fin.last k) (Fin.last k) = zk ⬝ᵥ yk := by
      simp only [W₁, compactHMidBlock22_apply, le_refl, ↓reduceIte]
      have hzk : zk ⬝ᵥ yk = sk ⬝ᵥ yk - yk ⬝ᵥ (H₀ *ᵥ yk) := by
        simp only [zk, z, sub_dotProduct, hsymH₀]
        rfl
      linarith
    have hZe : Z₁ *ᵥ e = zk - Z₀ *ᵥ q := by
      ext p
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp [e, Z₁, Z₀, z₀, zk, Matrix.mulVec, dotProduct]
      ring
    have hWe_cast : ∀ m : Fin k, (W₁ *ᵥ e) m.castSucc = -(W₀ *ᵥ q) m + w m := fun m ↦ by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [e, Fin.lastCases_castSucc, Fin.lastCases_last, hW_cc, hW_cl, mul_one,
        Matrix.mulVec, dotProduct]
      have hneg : (∑ x : Fin k, W₀ m x * -q x) = -(∑ x : Fin k, W₀ m x * q x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ mul_neg _ _
      rw [hneg]
    have hWe_last : (W₁ *ᵥ e) (Fin.last k) = -(w ⬝ᵥ q) + zk ⬝ᵥ yk := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [e, Fin.lastCases_castSucc, Fin.lastCases_last, hW_lc, hW_ll, mul_one,
        dotProduct]
      have hneg : (∑ x : Fin k, w x * -q x) = -(∑ x : Fin k, w x * q x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ mul_neg _ _
      rw [hneg]
    have hAWe : padZeroCol K₀ *ᵥ (W₁ *ᵥ e) = K₀ *ᵥ w - K₀ *ᵥ (W₀ *ᵥ q) := by
      ext p
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, padZeroCol_last, zero_mul, add_zero]
      simp only [padZeroCol_castSucc, hWe_cast]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hr_eq : sk - Hk *ᵥ yk = (Z₁ *ᵥ e) - padZeroCol K₀ *ᵥ (W₁ *ᵥ e) := by
      have hHk_yk : Hk *ᵥ yk = H₀ *ᵥ yk - K₀ *ᵥ (W₀ *ᵥ q) + Z₀ *ᵥ q + K₀ *ᵥ w := by
        rw [hHk_gain, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hHk_yk, hZe, hAWe]
      ext p
      simp only [Pi.sub_apply, Pi.add_apply, zk, z, sk, yk]
      ring
    have heWe : e ⬝ᵥ (W₁ *ᵥ e) = (sk - Hk *ᵥ yk) ⬝ᵥ yk := by
      have hdot_lhs : e ⬝ᵥ (W₁ *ᵥ e) = q ⬝ᵥ (W₀ *ᵥ q) - q ⬝ᵥ w - w ⬝ᵥ q + zk ⬝ᵥ yk := by
        rw [dotProduct, Fin.sum_univ_castSucc, hWe_last]
        simp only [e, Fin.lastCases_castSucc, Fin.lastCases_last, hWe_cast, one_mul, dotProduct]
        have hsum : (∑ x : Fin k, -q x * (-(W₀ *ᵥ q) x + w x)) =
            (∑ x : Fin k, q x * (W₀ *ᵥ q) x) - (∑ x : Fin k, q x * w x) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum]
        ring
      have hK_dot : ∀ x : Fin k → ℝ, (K₀ *ᵥ x) ⬝ᵥ yk = x ⬝ᵥ q := fun x ↦ by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      have hZ_dot : (Z₀ *ᵥ q) ⬝ᵥ yk = q ⬝ᵥ w := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      have hdot_rhs : (sk - Hk *ᵥ yk) ⬝ᵥ yk =
          zk ⬝ᵥ yk + (W₀ *ᵥ q) ⬝ᵥ q - q ⬝ᵥ w - w ⬝ᵥ q := by
        rw [hr_eq, hZe, hAWe, sub_dotProduct (zk - Z₀ *ᵥ q), sub_dotProduct zk,
          sub_dotProduct (K₀ *ᵥ w), hZ_dot, hK_dot w, hK_dot (W₀ *ᵥ q)]
        ring
      rw [hdot_lhs, hdot_rhs, dotProduct_comm q (W₀ *ᵥ q)]
      ring
    have hA_W_At : padZeroCol K₀ * W₁ * (padZeroCol K₀)ᵀ = K₀ * W₀ * K₀ᵀ := by
      ext p p'
      have h1 : (padZeroCol K₀ * W₁ * (padZeroCol K₀)ᵀ) p p' =
          ∑ m : Fin (k + 1), padZeroCol K₀ p m *
            (∑ l : Fin (k + 1), W₁ m l * padZeroCol K₀ p' l) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [h1, Fin.sum_univ_castSucc, padZeroCol_last, zero_mul, add_zero]
      simp only [padZeroCol_castSucc]
      have hinner : ∀ m : Fin k,
          (∑ l : Fin (k + 1), W₁ m.castSucc l * padZeroCol K₀ p' l) =
            ∑ l : Fin k, W₀ m l * K₀ p' l := fun m ↦ by
        rw [Fin.sum_univ_castSucc, padZeroCol_last, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [padZeroCol_castSucc, hW_cc]
      simp only [hinner]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have hZ_At : Z₁ * (padZeroCol K₀)ᵀ = Z₀ * K₀ᵀ := by
      ext p p'
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [Matrix.mul_apply, padZeroCol_castSucc, padZeroCol_last, Z₁, Z₀, z₀]
    have hA_Zt : padZeroCol K₀ * Z₁ᵀ = K₀ * Z₀ᵀ := by
      simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hZ_At
    have hW₁_symm : W₁ᵀ = W₁ := (isSymm_compactHMidBlock22 hH₀ s y).eq
    have hW_vt : W₁ * (Matrix.vecMulVec vk u)ᵀ =
        Matrix.vecMulVec ((1 / ρ) • (W₁ *ᵥ e)) vk := by
      ext m q'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, u,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h_AW_vt : ∀ q₁ q₂ : Fin d,
        (padZeroCol K₀ * W₁ * (Matrix.vecMulVec vk u)ᵀ) q₁ q₂ =
          (1 / ρ) * (padZeroCol K₀ *ᵥ (W₁ *ᵥ e)) q₁ * vk q₂ := fun q₁ q₂ ↦ by
      rw [Matrix.mul_assoc, hW_vt]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hH₁_gain, hK₁]
    ext p p'
    have h_v_Zt : (Matrix.vecMulVec vk u * Z₁ᵀ) p p' = (1 / ρ) * vk p * (Z₁ *ᵥ e) p' := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, u,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h_Z_vt : (Z₁ * (Matrix.vecMulVec vk u)ᵀ) p p' = (1 / ρ) * (Z₁ *ᵥ e) p * vk p' := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, u,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h_v_WAt : (Matrix.vecMulVec vk u * W₁ * (padZeroCol K₀)ᵀ) p p' =
        (1 / ρ) * vk p * (padZeroCol K₀ *ᵥ (W₁ *ᵥ e)) p' := by
      have h1 : Matrix.vecMulVec vk u * W₁ * (padZeroCol K₀)ᵀ =
          (padZeroCol K₀ * W₁ * (Matrix.vecMulVec vk u)ᵀ)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW₁_symm, Matrix.mul_assoc]
      have hentry := congr_fun (congr_fun h1 p) p'
      rw [hentry, Matrix.transpose_apply, h_AW_vt p' p]
      ring
    have h_v_W_vt : (Matrix.vecMulVec vk u * W₁ * (Matrix.vecMulVec vk u)ᵀ) p p' =
        ((e ⬝ᵥ (W₁ *ᵥ e)) / ρ ^ 2) * (vk p * vk p') := by
      rw [Matrix.mul_assoc, hW_vt]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, u, Pi.smul_apply, smul_eq_mul,
        dotProduct]
      calc
        ∑ j : Fin (k + 1), vk p * (1 / ρ * e j) * (1 / ρ * (W₁ *ᵥ e) j * vk p')
            = ∑ j : Fin (k + 1), (1 / ρ) ^ 2 * (vk p * vk p') * (e j * (W₁ *ᵥ e) j) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 / ρ) ^ 2 * (vk p * vk p') * ∑ j : Fin (k + 1), e j * (W₁ *ᵥ e) j := by
              rw [← Finset.mul_sum]
        _ = ((∑ j : Fin (k + 1), e j * (W₁ *ᵥ e) j) / ρ ^ 2) * (vk p * vk p') := by ring
    have hexp :
        (H₀ - (padZeroCol K₀ + Matrix.vecMulVec vk u) * W₁ *
            (padZeroCol K₀ + Matrix.vecMulVec vk u)ᵀ +
          Z₁ * (padZeroCol K₀ + Matrix.vecMulVec vk u)ᵀ +
          (padZeroCol K₀ + Matrix.vecMulVec vk u) * Z₁ᵀ) =
        (H₀ - padZeroCol K₀ * W₁ * (padZeroCol K₀)ᵀ +
            Z₁ * (padZeroCol K₀)ᵀ + padZeroCol K₀ * Z₁ᵀ) +
          (Z₁ * (Matrix.vecMulVec vk u)ᵀ - padZeroCol K₀ * W₁ * (Matrix.vecMulVec vk u)ᵀ) +
          (Matrix.vecMulVec vk u * Z₁ᵀ - Matrix.vecMulVec vk u * W₁ * (padZeroCol K₀)ᵀ) -
          Matrix.vecMulVec vk u * W₁ * (Matrix.vecMulVec vk u)ᵀ := by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [hexp]
    simp only [Matrix.sub_apply, Matrix.add_apply, hA_W_At, hZ_At, hA_Zt, ← hHk_gain,
      h_Z_vt, h_AW_vt, h_v_Zt, h_v_WAt, h_v_W_vt, heWe, rankTwoHUpdate_apply]
    have hr_p : (sk - Hk *ᵥ yk) p = (Z₁ *ᵥ e) p - (padZeroCol K₀ *ᵥ (W₁ *ᵥ e)) p :=
      congr_fun hr_eq p
    have hr_p' : (sk - Hk *ᵥ yk) p' = (Z₁ *ᵥ e) p' - (padZeroCol K₀ *ᵥ (W₁ *ᵥ e)) p' :=
      congr_fun hr_eq p'
    change Hk p p' + 1 / ρ * ((sk - Hk *ᵥ yk) p * vk p' + vk p * (sk - Hk *ᵥ yk) p') -
        ((sk - Hk *ᵥ yk) ⬝ᵥ yk) / ρ ^ 2 * (vk p * vk p') =
      Hk p p' +
        (1 / ρ * (Z₁ *ᵥ e) p * vk p' - 1 / ρ * (padZeroCol K₀ *ᵥ (W₁ *ᵥ e)) p * vk p') +
        (1 / ρ * vk p * (Z₁ *ᵥ e) p' - 1 / ρ * vk p * (padZeroCol K₀ *ᵥ (W₁ *ᵥ e)) p') -
        ((sk - Hk *ᵥ yk) ⬝ᵥ yk) / ρ ^ 2 * (vk p * vk p')
    rw [hr_p, hr_p']
    ring

/-- Iterate-difference formulation of the general inverse-Hessian compact representation for
iterate sequence `w` and gradient sequence `g` (`s = iterDiffSeq w`, `y = iterDiffSeq g`). -/
theorem rankTwoHRec_iterDiff_eq_compactHMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (w g : Fin (k + 1) → Fin d → ℝ) (v : Fin k → Fin d → ℝ)
    (hvy : ∀ i : Fin k, v i ⬝ᵥ iterDiffSeq g i ≠ 0) :
    rankTwoHRec H₀ (iterDiffSeq w) (iterDiffSeq g) v =
      compactHMatrix H₀ (iterDiffSeq w) (iterDiffSeq g) v :=
  rankTwoHRec_eq_compactHMatrix hH₀ (iterDiffSeq w) (iterDiffSeq g) v hvy

/-- Most-recent inverse secant equation `compactHMatrix H₀ s y v *ᵥ y (Fin.last k) = s (Fin.last k)`
for symmetric `H₀` and `v i ⬝ᵥ y i ≠ 0`. -/
theorem compactHMatrix_mulVec_last_secant {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y v : Fin (k + 1) → Fin d → ℝ)
    (hvy : ∀ i : Fin (k + 1), v i ⬝ᵥ y i ≠ 0) :
    compactHMatrix H₀ s y v *ᵥ y (Fin.last k) = s (Fin.last k) := by
  rw [← rankTwoHRec_eq_compactHMatrix hH₀ s y v hvy, rankTwoHRec_succ]
  exact rankTwoHUpdate_mulVec_secant _ _ (hvy (Fin.last k))

/-- Specializing `v = s` in `compactHMatrix` recovers the multi-step inverse BFGS recursion
`invBFGSRec H₀ s y` whenever `H₀` is symmetric and `s i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem invBFGSRec_eq_compactHMatrix_self {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin k → Fin d → ℝ)
    (hsy : ∀ i : Fin k, s i ⬝ᵥ y i ≠ 0) :
    invBFGSRec H₀ s y = compactHMatrix H₀ s y s := by
  rw [← rankTwoHRec_self_eq_invBFGSRec hH₀ s y]
  exact rankTwoHRec_eq_compactHMatrix hH₀ s y s hsy

/-! ### Direct-Hessian Compact Representation and PSB Specialization -/

/-- Right-inverse identity `compactBMiddle B₀ s y c * compactBMiddleInv B₀ s y c = 1` whenever
`c i ⬝ᵥ s i ≠ 0` for all `i : Fin k`. -/
theorem compactBMiddle_mul_inv {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {c : Fin k → Fin d → ℝ}
    (hcs : ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0) :
    compactBMiddle B₀ s y c * compactBMiddleInv B₀ s y c = 1 := by
  rw [compactBMiddle_eq_compactHMiddle, compactBMiddleInv_eq_compactHMiddleInv]
  exact compactHMiddle_mul_inv B₀ y s hcs

/-- Left-inverse identity `compactBMiddleInv B₀ s y c * compactBMiddle B₀ s y c = 1` whenever
`c i ⬝ᵥ s i ≠ 0` for all `i : Fin k`. -/
theorem compactBMiddleInv_mul {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {c : Fin k → Fin d → ℝ}
    (hcs : ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0) :
    compactBMiddleInv B₀ s y c * compactBMiddle B₀ s y c = 1 := by
  rw [compactBMiddle_eq_compactHMiddle, compactBMiddleInv_eq_compactHMiddleInv]
  exact compactHMiddleInv_mul B₀ y s hcs

/-- Explicit block-inverse formula `(compactBMiddle B₀ s y c)⁻¹ = compactBMiddleInv B₀ s y c`
whenever `c i ⬝ᵥ s i ≠ 0` for all `i : Fin k`. -/
theorem compactBMiddle_inv_eq {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {c : Fin k → Fin d → ℝ}
    (hcs : ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0) :
    (compactBMiddle B₀ s y c)⁻¹ = compactBMiddleInv B₀ s y c := by
  rw [compactBMiddle_eq_compactHMiddle, compactBMiddleInv_eq_compactHMiddleInv]
  exact compactHMiddle_inv_eq B₀ y s hcs

/-- Exact determinant formula `(compactBMiddle B₀ s y c).det = (-1) ^ k * (∏ i, c i ⬝ᵥ s i) ^ 2`. -/
theorem det_compactBMiddle {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    (compactBMiddle B₀ s y c).det = (-1 : ℝ) ^ k * (∏ i : Fin k, c i ⬝ᵥ s i) ^ 2 := by
  rw [compactBMiddle_eq_compactHMiddle, det_compactHMiddle]

/-- Necessary and sufficient nonsingularity condition for `compactBMiddle`:
`IsUnit (compactBMiddle B₀ s y c)` holds if and only if `c i ⬝ᵥ s i ≠ 0` for every `i : Fin k`. -/
theorem isUnit_compactBMiddle_iff {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    IsUnit (compactBMiddle B₀ s y c) ↔ ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0 := by
  rw [compactBMiddle_eq_compactHMiddle, isUnit_compactHMiddle_iff]

/-- Residual Gram decomposition of `compactBMidBlock22` for symmetric `B₀` in terms of
`r i = y i - B₀ *ᵥ s i`. -/
theorem compactBMidBlock22_eq_gramUpper_sub {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.IsSymm) (s y : Fin k → Fin d → ℝ) :
    compactBMidBlock22 B₀ s y =
      gramUpper (fun i ↦ y i - B₀ *ᵥ s i) s +
        (gramUpper (fun i ↦ y i - B₀ *ᵥ s i) s)ᵀ -
        gramDiag (fun i ↦ y i - B₀ *ᵥ s i) s := by
  rw [compactBMidBlock22_eq_compactHMidBlock22]
  exact compactHMidBlock22_eq_gramUpper_sub hB₀ y s

/-- Explicit inverse form of `compactBMatrix` with `compactBMiddleInv` substituted for the middle
inverse whenever `c i ⬝ᵥ s i ≠ 0` for all `i : Fin k`. -/
theorem compactBMatrix_eq_outer_mul_inv {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) {c : Fin k → Fin d → ℝ}
    (hcs : ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0) :
    compactBMatrix B₀ s y c =
      B₀ + compactBOuter B₀ s y c * compactBMiddleInv B₀ s y c * (compactBOuter B₀ s y c)ᵀ := by
  rw [compactBMatrix_def, compactBMiddle_inv_eq B₀ s y hcs]

/-- **General Rank-Two Direct-Hessian Compact Representation**: for any symmetric initial matrix
`B₀` and vector sequences `s, y, c : Fin k → Fin d → ℝ` satisfying `c i ⬝ᵥ s i ≠ 0` for all `i`,
the dense rank-two recursion `rankTwoBRec B₀ s y c` equals the duality-consistent compact matrix
`compactBMatrix B₀ s y c`. -/
theorem rankTwoBRec_eq_compactBMatrix {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.IsSymm) (s y c : Fin k → Fin d → ℝ)
    (hcs : ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0) :
    rankTwoBRec B₀ s y c = compactBMatrix B₀ s y c := by
  rw [rankTwoBRec_eq_rankTwoHRec, compactBMatrix_eq_compactHMatrix]
  exact rankTwoHRec_eq_compactHMatrix hB₀ y s c hcs

/-- Iterate-difference formulation of the general direct-Hessian compact representation for
iterate sequence `w` and gradient sequence `g` (`s = iterDiffSeq w`, `y = iterDiffSeq g`). -/
theorem rankTwoBRec_iterDiff_eq_compactBMatrix {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.IsSymm) (w g : Fin (k + 1) → Fin d → ℝ) (c : Fin k → Fin d → ℝ)
    (hcs : ∀ i : Fin k, c i ⬝ᵥ iterDiffSeq w i ≠ 0) :
    rankTwoBRec B₀ (iterDiffSeq w) (iterDiffSeq g) c =
      compactBMatrix B₀ (iterDiffSeq w) (iterDiffSeq g) c :=
  rankTwoBRec_eq_compactBMatrix hB₀ (iterDiffSeq w) (iterDiffSeq g) c hcs

/-- Most-recent direct secant equation `compactBMatrix B₀ s y c *ᵥ s (Fin.last k) = y (Fin.last k)`
for symmetric `B₀` and `c i ⬝ᵥ s i ≠ 0`. -/
theorem compactBMatrix_mulVec_last_secant {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.IsSymm) (s y c : Fin (k + 1) → Fin d → ℝ)
    (hcs : ∀ i : Fin (k + 1), c i ⬝ᵥ s i ≠ 0) :
    compactBMatrix B₀ s y c *ᵥ s (Fin.last k) = y (Fin.last k) := by
  rw [← rankTwoBRec_eq_compactBMatrix hB₀ s y c hcs, rankTwoBRec_succ]
  exact rankTwoBUpdate_mulVec_secant _ _ (hcs (Fin.last k))

/-- **Powell–Symmetric–Broyden (PSB) Compact Representation**: setting `c = s` in `compactBMatrix`
recovers the multi-step PSB recursion `psbRec B₀ s y` whenever `B₀` is symmetric and every step
`s i` is nonzero. -/
theorem psbRec_eq_compactBMatrix {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.IsSymm) (s y : Fin k → Fin d → ℝ)
    (hs : ∀ i : Fin k, s i ≠ 0) :
    psbRec B₀ s y = compactBMatrix B₀ s y s := by
  rw [← rankTwoBRec_self_eq_psbRec]
  exact rankTwoBRec_eq_compactBMatrix hB₀ s y s fun i ↦ dotProduct_self_eq_zero.not.mpr (hs i)

/-! ### Symmetric-Gram Agreement for the Literal Direct-Hessian Formula -/

/-- When the cross-Gram matrix `gramMatrix s y` (`S_kᵀ Y_k`) is symmetric, the literal `(2, 2)`
block `compactBMidBlock22Literal B₀ s y` agrees with `compactBMidBlock22 B₀ s y`. -/
theorem compactBMidBlock22Literal_eq_compactBMidBlock22_of_isSymm_gram {d k : ℕ}
    (B₀ : Matrix (Fin d) (Fin d) ℝ) {s y : Fin k → Fin d → ℝ}
    (hgram : (gramMatrix s y).IsSymm) :
    compactBMidBlock22Literal B₀ s y = compactBMidBlock22 B₀ s y := by
  have hswap : gramMatrix y s = gramMatrix s y := by
    rw [← transpose_gramMatrix, hgram.eq]
  have hupper : gramUpper y s = gramUpper s y := by
    rw [gramUpper_def, gramUpper_def, hswap]
  rw [compactBMidBlock22Literal_def, compactBMidBlock22_def, hupper]

/-- When `gramMatrix s y` is symmetric, `compactBMiddleLiteral B₀ s y c` agrees with
`compactBMiddle B₀ s y c`. -/
theorem compactBMiddleLiteral_eq_compactBMiddle_of_isSymm_gram {d k : ℕ}
    (B₀ : Matrix (Fin d) (Fin d) ℝ) {s y : Fin k → Fin d → ℝ} (c : Fin k → Fin d → ℝ)
    (hgram : (gramMatrix s y).IsSymm) :
    compactBMiddleLiteral B₀ s y c = compactBMiddle B₀ s y c := by
  rw [compactBMiddleLiteral_def, compactBMiddle_def,
    compactBMidBlock22Literal_eq_compactBMidBlock22_of_isSymm_gram B₀ hgram]

/-- When `gramMatrix s y` is symmetric, the literal printed direct-Hessian formula
`compactBMatrixLiteral B₀ s y c` agrees with `compactBMatrix B₀ s y c`. -/
theorem compactBMatrixLiteral_eq_compactBMatrix_of_isSymm_gram {d k : ℕ}
    (B₀ : Matrix (Fin d) (Fin d) ℝ) {s y : Fin k → Fin d → ℝ} (c : Fin k → Fin d → ℝ)
    (hgram : (gramMatrix s y).IsSymm) :
    compactBMatrixLiteral B₀ s y c = compactBMatrix B₀ s y c := by
  rw [compactBMatrixLiteral_def, compactBMatrix_def,
    compactBMiddleLiteral_eq_compactBMiddle_of_isSymm_gram B₀ c hgram]

/-- For `k ≤ 1` updates, `gramMatrix s y` is trivially symmetric (`0 × 0` or `1 × 1`), so
`compactBMatrixLiteral B₀ s y c` equals `rankTwoBRec B₀ s y c`. -/
theorem compactBMatrixLiteral_eq_rankTwoBRec_of_le_one {d k : ℕ} (hk : k ≤ 1)
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.IsSymm) (s y c : Fin k → Fin d → ℝ)
    (hcs : ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0) :
    compactBMatrixLiteral B₀ s y c = rankTwoBRec B₀ s y c := by
  have hgram : (gramMatrix s y).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by
      have hij : i = j := by ext; omega
      rw [hij]
  rw [compactBMatrixLiteral_eq_compactBMatrix_of_isSymm_gram B₀ c hgram,
    rankTwoBRec_eq_compactBMatrix hB₀ s y c hcs]

/-- On any exact quadratic objective with symmetric Hessian `A` (`y i = A *ᵥ s i`), `S_kᵀ Y_k =
S_kᵀ A S_k` is symmetric, so `compactBMatrixLiteral B₀ s y c` equals `rankTwoBRec B₀ s y c`. -/
theorem compactBMatrixLiteral_eq_rankTwoBRec_of_symm_hessian {d k : ℕ}
    {B₀ A : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.IsSymm) (hA : A.IsSymm)
    (s y c : Fin k → Fin d → ℝ) (hy : ∀ i : Fin k, y i = A *ᵥ s i)
    (hcs : ∀ i : Fin k, c i ⬝ᵥ s i ≠ 0) :
    compactBMatrixLiteral B₀ s y c = rankTwoBRec B₀ s y c := by
  have hgram : (gramMatrix s y).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by
      rw [gramMatrix_apply, gramMatrix_apply, hy j, hy i,
        ← dotProduct_mulVec_of_isSymm hA (s i) (s j), dotProduct_comm]
  rw [compactBMatrixLiteral_eq_compactBMatrix_of_isSymm_gram B₀ c hgram,
    rankTwoBRec_eq_compactBMatrix hB₀ s y c hcs]

/-! ### Smooth Strongly Convex Quartic Counterexample at `d = 2, k = 2` -/

/-- Smooth strongly convex quartic objective
`f(x) = x₀⁴ + x₀² x₁² + x₁⁴ + x₀² + x₁²` on `ℝ²`. -/
def errataQuarticObj (x : Fin 2 → ℝ) : ℝ :=
  (x 0) ^ 4 + (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4 + (x 0) ^ 2 + (x 1) ^ 2

/-- Definitional unfolding of `errataQuarticObj`. -/
theorem errataQuarticObj_def (x : Fin 2 → ℝ) :
    errataQuarticObj x =
      (x 0) ^ 4 + (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4 + (x 0) ^ 2 + (x 1) ^ 2 := rfl

/-- Exact Euclidean gradient vector of `errataQuarticObj` at `x : Fin 2 → ℝ`. -/
def errataQuarticGrad (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![4 * (x 0) ^ 3 + 2 * x 0 * (x 1) ^ 2 + 2 * x 0,
    2 * (x 0) ^ 2 * x 1 + 4 * (x 1) ^ 3 + 2 * x 1]

/-- Definitional unfolding of `errataQuarticGrad`. -/
theorem errataQuarticGrad_def (x : Fin 2 → ℝ) :
    errataQuarticGrad x =
      ![4 * (x 0) ^ 3 + 2 * x 0 * (x 1) ^ 2 + 2 * x 0,
        2 * (x 0) ^ 2 * x 1 + 4 * (x 1) ^ 3 + 2 * x 1] := rfl

@[simp, grind =]
theorem errataQuarticGrad_apply_zero (x : Fin 2 → ℝ) :
    errataQuarticGrad x 0 = 4 * (x 0) ^ 3 + 2 * x 0 * (x 1) ^ 2 + 2 * x 0 := rfl

@[simp, grind =]
theorem errataQuarticGrad_apply_one (x : Fin 2 → ℝ) :
    errataQuarticGrad x 1 = 2 * (x 0) ^ 2 * x 1 + 4 * (x 1) ^ 3 + 2 * x 1 := rfl

/-- Exact `2 × 2` Hessian matrix of `errataQuarticObj` at `x : Fin 2 → ℝ`. -/
def errataQuarticHessian (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![12 * (x 0) ^ 2 + 2 * (x 1) ^ 2 + 2, 4 * x 0 * x 1],
              ![4 * x 0 * x 1, 2 * (x 0) ^ 2 + 12 * (x 1) ^ 2 + 2]]

/-- Definitional unfolding of `errataQuarticHessian`. -/
theorem errataQuarticHessian_def (x : Fin 2 → ℝ) :
    errataQuarticHessian x =
      Matrix.of ![![12 * (x 0) ^ 2 + 2 * (x 1) ^ 2 + 2, 4 * x 0 * x 1],
                  ![4 * x 0 * x 1, 2 * (x 0) ^ 2 + 12 * (x 1) ^ 2 + 2]] := rfl

/-- `errataQuarticObj` is smooth (`C^∞`) on `Fin 2 → ℝ`. -/
theorem contDiff_errataQuarticObj : ContDiff ℝ ⊤ errataQuarticObj := by
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 1) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  exact ((((h0.pow 4).add ((h0.pow 2).mul (h1.pow 2))).add (h1.pow 4)).add (h0.pow 2)).add
    (h1.pow 2)

/-- Fréchet derivative of `errataQuarticObj` at `x`, represented as the continuous linear functional
`v ↦ errataQuarticGrad x 0 * v 0 + errataQuarticGrad x 1 * v 1 = errataQuarticGrad x ⬝ᵥ v`. -/
theorem hasFDerivAt_errataQuarticObj (x : Fin 2 → ℝ) :
    HasFDerivAt errataQuarticObj
      (errataQuarticGrad x 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        errataQuarticGrad x 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) p₀ x := p₀.hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1) p₁ x := p₁.hasFDerivAt
  have hraw :=
    ((((h0.pow 4).add ((h0.pow 2).mul (h1.pow 2))).add (h1.pow 4)).add (h0.pow 2)).add (h1.pow 2)
  refine hraw.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, p₀, p₁, ContinuousLinearMap.proj_apply,
    errataQuarticGrad_apply_zero, errataQuarticGrad_apply_one, smul_eq_mul]
  ring

/-- Evaluating `fderiv ℝ errataQuarticObj x` on direction `v` yields `errataQuarticGrad x ⬝ᵥ v`. -/
theorem fderiv_errataQuarticObj (x v : Fin 2 → ℝ) :
    fderiv ℝ errataQuarticObj x v = errataQuarticGrad x ⬝ᵥ v := by
  rw [(hasFDerivAt_errataQuarticObj x).fderiv]
  simp [Fin.sum_univ_two, dotProduct]

/-- Directional derivative of `errataQuarticObj` at `x` along `v` equals
`errataQuarticGrad x ⬝ᵥ v`. -/
theorem hasDerivAt_errataQuarticObj_line (x v : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ errataQuarticObj (x + t • v)) (errataQuarticGrad x ⬝ᵥ v) 0 := by
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hline : HasFDerivAt (fun t : ℝ ↦ x + t • v) L 0 := by
    simpa [L] using (hasFDerivAt_const x (0 : ℝ)).add L.hasFDerivAt
  have hcomp := ((hasFDerivAt_errataQuarticObj (x + (0 : ℝ) • v)).comp (0 : ℝ) hline).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [L, Fin.sum_univ_two, dotProduct]

/-- `errataQuarticHessian x` is the Fréchet Jacobian of `errataQuarticGrad` at `x`: for each
coordinate `i : Fin 2`, `fderiv ℝ (fun z ↦ errataQuarticGrad z i) x v =
(errataQuarticHessian x *ᵥ v) i`. -/
theorem fderiv_errataQuarticGrad_apply (x v : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (fun z ↦ errataQuarticGrad z i) x v = (errataQuarticHessian x *ᵥ v) i := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) p₀ x := p₀.hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1) p₁ x := p₁.hasFDerivAt
  fin_cases i
  · change fderiv ℝ (fun z : Fin 2 → ℝ ↦ 4 * (z 0) ^ 3 + 2 * z 0 * (z 1) ^ 2 + 2 * z 0) x v =
        (errataQuarticHessian x *ᵥ v) 0
    have hfd := (((hasFDerivAt_const (4 : ℝ) x).mul (h0.pow 3)).add
      (((hasFDerivAt_const (2 : ℝ) x).mul h0).mul (h1.pow 2))).add
      ((hasFDerivAt_const (2 : ℝ) x).mul h0)
    change HasFDerivAt
      (fun z : Fin 2 → ℝ ↦ 4 * (z 0) ^ 3 + 2 * z 0 * (z 1) ^ 2 + 2 * z 0) _ x at hfd
    rw [hfd.fderiv]
    simp only [add_apply, smul_apply, zero_apply, Pi.mul_apply, p₀, p₁,
      ContinuousLinearMap.proj_apply, smul_eq_mul, errataQuarticHessian_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  · change fderiv ℝ (fun z : Fin 2 → ℝ ↦ 2 * (z 0) ^ 2 * z 1 + 4 * (z 1) ^ 3 + 2 * z 1) x v =
        (errataQuarticHessian x *ᵥ v) 1
    have hfd := ((((hasFDerivAt_const (2 : ℝ) x).mul (h0.pow 2)).mul h1).add
      ((hasFDerivAt_const (4 : ℝ) x).mul (h1.pow 3))).add
      ((hasFDerivAt_const (2 : ℝ) x).mul h1)
    change HasFDerivAt
      (fun z : Fin 2 → ℝ ↦ 2 * (z 0) ^ 2 * z 1 + 4 * (z 1) ^ 3 + 2 * z 1) _ x at hfd
    rw [hfd.fderiv]
    simp only [add_apply, smul_apply, zero_apply, Pi.mul_apply, p₀, p₁,
      ContinuousLinearMap.proj_apply, smul_eq_mul, errataQuarticHessian_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    ring

/-- `errataQuarticHessian x` is symmetric for every `x : Fin 2 → ℝ`. -/
theorem isSymm_errataQuarticHessian (x : Fin 2 → ℝ) : (errataQuarticHessian x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [errataQuarticHessian_def]

/-- Uniform strong-convexity quadratic form bound
`2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (errataQuarticHessian x *ᵥ v)` for all `x, v : Fin 2 → ℝ`. -/
theorem errataQuarticHessian_quadForm_ge (x v : Fin 2 → ℝ) :
    2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (errataQuarticHessian x *ᵥ v) := by
  simp only [errataQuarticHessian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0 * v 0), sq_nonneg (x 1 * v 1), sq_nonneg (x 1 * v 0),
    sq_nonneg (x 0 * v 1), sq_nonneg (x 0 * v 0 + x 1 * v 1)]

/-- `errataQuarticHessian x` is strictly positive definite everywhere on `ℝ²`. -/
theorem posDef_errataQuarticHessian (x : Fin 2 → ℝ) : (errataQuarticHessian x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_errataQuarticHessian x)) fun v hv ↦ ?_
  rw [star_trivial]
  have hvv : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hv
  linarith [errataQuarticHessian_quadForm_ge x v]

/-- Global Euclidean strong convexity inequality for `errataQuarticObj` with strong-convexity
parameter `m = 2`: for `0 ≤ a`, `0 ≤ b`, `a + b = 1`,
`errataQuarticObj (a • x + b • y) ≤ a * errataQuarticObj x + b * errataQuarticObj y -
a * b * ((x - y) ⬝ᵥ (x - y))`. -/
theorem errataQuarticObj_strong_convex_le {x y : Fin 2 → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    errataQuarticObj (a • x + b • y) ≤
      a * errataQuarticObj x + b * errataQuarticObj y - a * b * ((x - y) ⬝ᵥ (x - y)) := by
  have hb_eq : b = 1 - a := by linarith
  have ha_le : 0 ≤ 1 - a := by linarith
  let mu : ℝ := a * x 0 + (1 - a) * y 0
  let mv : ℝ := a * x 1 + (1 - a) * y 1
  let du : ℝ := x 0 - y 0
  let dv : ℝ := x 1 - y 1
  have hxu : x 0 = mu + (1 - a) * du := by dsimp [mu, du]; ring
  have hyu : y 0 = mu - a * du := by dsimp [mu, du]; ring
  have hxv : x 1 = mv + (1 - a) * dv := by dsimp [mv, dv]; ring
  have hyv : y 1 = mv - a * dv := by dsimp [mv, dv]; ring
  have hpow4 : ∀ m d : ℝ,
      0 ≤ a * (m + (1 - a) * d) ^ 4 + (1 - a) * (m - a * d) ^ 4 - m ^ 4 := fun m d ↦ by
    have hid : a * (m + (1 - a) * d) ^ 4 + (1 - a) * (m - a * d) ^ 4 - m ^ 4 =
        a * (1 - a) * d ^ 2 *
          ((2 * m + (1 - 2 * a) * d) ^ 2 + 2 * m ^ 2 + a * (1 - a) * d ^ 2) := by ring
    rw [hid]
    positivity
  let g₁ : ℝ := (x 0) ^ 2 + (x 1) ^ 2
  let g₂ : ℝ := (y 0) ^ 2 + (y 1) ^ 2
  let gm : ℝ := mu ^ 2 + mv ^ 2
  have hquad_id : a * g₁ + (1 - a) * g₂ - gm = a * (1 - a) * (du ^ 2 + dv ^ 2) := by
    dsimp [g₁, g₂, gm]
    rw [hxu, hyu, hxv, hyv]
    ring
  have hgm_le : gm ≤ a * g₁ + (1 - a) * g₂ := by
    have hnn : 0 ≤ a * (1 - a) * (du ^ 2 + dv ^ 2) := by positivity
    linarith
  have hgm_nonneg : 0 ≤ gm := by dsimp [gm]; positivity
  have hgm_sq : gm ^ 2 ≤ (a * g₁ + (1 - a) * g₂) ^ 2 := by
    nlinarith
  have hg_conv : 0 ≤ a * g₁ ^ 2 + (1 - a) * g₂ ^ 2 - (a * g₁ + (1 - a) * g₂) ^ 2 := by
    have hid : a * g₁ ^ 2 + (1 - a) * g₂ ^ 2 - (a * g₁ + (1 - a) * g₂) ^ 2 =
        a * (1 - a) * (g₁ - g₂) ^ 2 := by ring
    rw [hid]
    positivity
  have hu4 : 0 ≤ a * (x 0) ^ 4 + (1 - a) * (y 0) ^ 4 - mu ^ 4 := by
    rw [hxu, hyu]
    exact hpow4 mu du
  have hv4 : 0 ≤ a * (x 1) ^ 4 + (1 - a) * (y 1) ^ 4 - mv ^ 4 := by
    rw [hxv, hyv]
    exact hpow4 mv dv
  have hdecomp :
      a * errataQuarticObj x + b * errataQuarticObj y -
          a * b * ((x - y) ⬝ᵥ (x - y)) - errataQuarticObj (a • x + b • y) =
        (1 / 2) * (a * (x 0) ^ 4 + (1 - a) * (y 0) ^ 4 - mu ^ 4) +
          (1 / 2) * (a * (x 1) ^ 4 + (1 - a) * (y 1) ^ 4 - mv ^ 4) +
          (1 / 2) * (a * g₁ ^ 2 + (1 - a) * g₂ ^ 2 - gm ^ 2) +
          (a * g₁ + (1 - a) * g₂ - gm - a * (1 - a) * (du ^ 2 + dv ^ 2)) := by
    simp only [errataQuarticObj_def, hb_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, dotProduct, Fin.sum_univ_two, mu, mv, du, dv, g₁, g₂, gm]
    ring
  linarith

/-- `errataQuarticObj` is strictly convex on `Set.univ : Set (Fin 2 → ℝ)`. -/
theorem strictConvexOn_errataQuarticObj : StrictConvexOn ℝ Set.univ errataQuarticObj := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hdot : 0 < (x - y) ⬝ᵥ (x - y) := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hsub
  have hterm : 0 < a * b * ((x - y) ⬝ᵥ (x - y)) := mul_pos (mul_pos ha hb) hdot
  have hle := errataQuarticObj_strong_convex_le (x := x) (y := y) ha.le hb.le hab
  simp only [smul_eq_mul]
  linarith

/-- Concrete three-point iterate trajectory `![![0, 0], ![1, 0], ![1, 1]]` in `ℝ²` used to exhibit
the `k = 2` asymmetry of `S_2ᵀ Y_2` on `errataQuarticObj`. -/
def errataQuarticIterates : Fin 3 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 0], ![1, 1]]

/-- Definitional unfolding of `errataQuarticIterates`. -/
theorem errataQuarticIterates_def :
    errataQuarticIterates = ![![0, 0], ![1, 0], ![1, 1]] := rfl

/-- Step difference sequence `s = iterDiffSeq errataQuarticIterates` (`s 0 = ![1, 0]`,
`s 1 = ![0, 1]`). -/
def errataQuarticSteps : Fin 2 → Fin 2 → ℝ :=
  iterDiffSeq errataQuarticIterates

/-- Definitional unfolding of `errataQuarticSteps`. -/
theorem errataQuarticSteps_def :
    errataQuarticSteps = iterDiffSeq errataQuarticIterates := rfl

/-- Exact gradient difference sequence
`y = iterDiffSeq (errataQuarticGrad ∘ errataQuarticIterates)` (`y 0 = ![6, 0]`, `y 1 = ![2, 8]`). -/
def errataQuarticGradDiffs : Fin 2 → Fin 2 → ℝ :=
  iterDiffSeq (errataQuarticGrad ∘ errataQuarticIterates)

/-- Definitional unfolding of `errataQuarticGradDiffs`. -/
theorem errataQuarticGradDiffs_def :
    errataQuarticGradDiffs = iterDiffSeq (errataQuarticGrad ∘ errataQuarticIterates) := rfl

private lemma errataQuarticSteps_zero : errataQuarticSteps 0 = ![1, 0] := by
  ext j
  fin_cases j <;> norm_num [errataQuarticSteps_def, errataQuarticIterates_def]

private lemma errataQuarticSteps_one : errataQuarticSteps 1 = ![0, 1] := by
  ext j
  fin_cases j <;> norm_num [errataQuarticSteps_def, errataQuarticIterates_def]

private lemma errataQuarticGradDiffs_zero : errataQuarticGradDiffs 0 = ![6, 0] := by
  ext j
  fin_cases j <;>
    norm_num [errataQuarticGradDiffs_def, errataQuarticIterates_def, errataQuarticGrad_def]

private lemma errataQuarticGradDiffs_one : errataQuarticGradDiffs 1 = ![2, 8] := by
  ext j
  fin_cases j <;>
    norm_num [errataQuarticGradDiffs_def, errataQuarticIterates_def, errataQuarticGrad_def]

/-- Strict curvature `0 < s i ⬝ᵥ y i` along the two steps on `errataQuarticObj`. -/
theorem errataQuartic_curvature_pos (i : Fin 2) :
    0 < errataQuarticSteps i ⬝ᵥ errataQuarticGradDiffs i := by
  fin_cases i
  · change 0 < errataQuarticSteps 0 ⬝ᵥ errataQuarticGradDiffs 0
    rw [errataQuarticSteps_zero, errataQuarticGradDiffs_zero]
    norm_num [dotProduct, Fin.sum_univ_two]
  · change 0 < errataQuarticSteps 1 ⬝ᵥ errataQuarticGradDiffs 1
    rw [errataQuarticSteps_one, errataQuarticGradDiffs_one]
    norm_num [dotProduct, Fin.sum_univ_two]

/-- Strict denominator positivity `0 < c i ⬝ᵥ s i` for `c = s = errataQuarticSteps`. -/
theorem errataQuartic_denom_pos (i : Fin 2) :
    0 < errataQuarticSteps i ⬝ᵥ errataQuarticSteps i := by
  fin_cases i
  · change 0 < errataQuarticSteps 0 ⬝ᵥ errataQuarticSteps 0
    rw [errataQuarticSteps_zero]
    norm_num [dotProduct, Fin.sum_univ_two]
  · change 0 < errataQuarticSteps 1 ⬝ᵥ errataQuarticSteps 1
    rw [errataQuarticSteps_one]
    norm_num [dotProduct, Fin.sum_univ_two]

private lemma gramUpper_errataQuarticSteps_self :
    gramUpper errataQuarticSteps errataQuarticSteps = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramUpper_apply, errataQuarticSteps_zero, errataQuarticSteps_one, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply]

private lemma compactBMiddleLiteral_errataQuartic_inv :
    (compactBMiddleLiteral (1 : Matrix (Fin 2) (Fin 2) ℝ) errataQuarticSteps errataQuarticGradDiffs
        errataQuarticSteps)⁻¹ =
      Matrix.fromBlocks
        (-compactBMidBlock22Literal (1 : Matrix (Fin 2) (Fin 2) ℝ) errataQuarticSteps
          errataQuarticGradDiffs) 1 1 0 := by
  have hmul :
      compactBMiddleLiteral (1 : Matrix (Fin 2) (Fin 2) ℝ) errataQuarticSteps
          errataQuarticGradDiffs errataQuarticSteps *
        Matrix.fromBlocks
          (-compactBMidBlock22Literal (1 : Matrix (Fin 2) (Fin 2) ℝ) errataQuarticSteps
            errataQuarticGradDiffs) 1 1 0 = 1 := by
    rw [compactBMiddleLiteral_def, gramUpper_errataQuarticSteps_self, Matrix.transpose_one,
      Matrix.fromBlocks_multiply]
    simp
  exact Matrix.inv_eq_right_inv hmul

/-- On the smooth strongly convex objective `errataQuarticObj` with `B₀ = 1` (`B₀.PosDef`),
`w = errataQuarticIterates`, `s = iterDiffSeq w`, `y = iterDiffSeq (errataQuarticGrad ∘ w)`, and
`c = s`, all positive-curvature and PSB denominator conditions hold, the repaired representation
`compactBMatrix B₀ s y c` equals `rankTwoBRec B₀ s y c`, whereas the literal expression
`compactBMatrixLiteral B₀ s y c` differs from `rankTwoBRec B₀ s y c` and violates the most-recent
secant equation `B_2 *ᵥ s 1 = y 1`. -/
theorem errataQuartic_compactBMatrixLiteral_counterexample :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w := errataQuarticIterates
    let s := iterDiffSeq w
    let y := iterDiffSeq (errataQuarticGrad ∘ w)
    let c := s
    B₀.PosDef ∧
      (∀ i : Fin 2, 0 < s i ⬝ᵥ y i) ∧
      (∀ i : Fin 2, 0 < c i ⬝ᵥ s i) ∧
      compactBMatrix B₀ s y c = rankTwoBRec B₀ s y c ∧
      compactBMatrixLiteral B₀ s y c ≠ rankTwoBRec B₀ s y c ∧
      compactBMatrixLiteral B₀ s y c *ᵥ s 1 ≠ y 1 := by
  intro B₀ w s y c
  have hB₀_pd : B₀.PosDef := Matrix.PosDef.one
  have hB₀_symm : B₀.IsSymm := Matrix.isSymm_one
  have hcurv : ∀ i : Fin 2, 0 < s i ⬝ᵥ y i := errataQuartic_curvature_pos
  have hcs_pos : ∀ i : Fin 2, 0 < c i ⬝ᵥ s i := errataQuartic_denom_pos
  have hcs_ne : ∀ i : Fin 2, c i ⬝ᵥ s i ≠ 0 := fun i ↦ (hcs_pos i).ne'
  have hrep : compactBMatrix B₀ s y c = rankTwoBRec B₀ s y c :=
    (rankTwoBRec_eq_compactBMatrix hB₀_symm s y c hcs_ne).symm
  have hsec_true : rankTwoBRec B₀ s y c *ᵥ s 1 = y 1 := by
    rw [← hrep]
    exact compactBMatrix_mulVec_last_secant hB₀_symm s y c hcs_ne
  have hMinv : (compactBMiddleLiteral B₀ s y c)⁻¹ =
      Matrix.fromBlocks (-compactBMidBlock22Literal B₀ s y) 1 1 0 :=
    compactBMiddleLiteral_errataQuartic_inv
  have hlit_eq : compactBMatrixLiteral B₀ s y c =
      B₀ - compactBMidBlock22Literal B₀ s y + (colMatrix y - colMatrix s) +
        (colMatrix y - colMatrix s)ᵀ := by
    have hC : colMatrix c = 1 := by
      ext p j
      fin_cases p <;> fin_cases j <;>
        norm_num [c, s, w, ← errataQuarticSteps_def, errataQuarticSteps_zero,
          errataQuarticSteps_one, Matrix.one_apply]
    have hOuter : compactBOuter B₀ s y c = Matrix.fromCols 1 (colMatrix y - colMatrix s) := by
      rw [compactBOuter_def, hC]
      simp [B₀]
    rw [compactBMatrixLiteral_def, hOuter, Matrix.transpose_fromCols, Matrix.transpose_one,
      hMinv, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hlit_mulVec_zero : (compactBMatrixLiteral B₀ s y c *ᵥ s 1) 0 = 0 := by
    rw [hlit_eq]
    have hs1 : s 1 = ![0, 1] := errataQuarticSteps_one
    rw [hs1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply,
      Matrix.transpose_apply, compactBMidBlock22Literal_apply, colMatrix_apply, B₀,
      Matrix.one_apply]
    norm_num [s, y, w, ← errataQuarticSteps_def, ← errataQuarticGradDiffs_def,
      errataQuarticSteps_zero, errataQuarticSteps_one, errataQuarticGradDiffs_zero,
      errataQuarticGradDiffs_one, dotProduct, Fin.sum_univ_two]
  have hy1_zero : y 1 0 = 2 := by
    change errataQuarticGradDiffs 1 0 = 2
    rw [errataQuarticGradDiffs_one]
    norm_num
  have hsec_fail : compactBMatrixLiteral B₀ s y c *ᵥ s 1 ≠ y 1 := by
    intro heq
    have h0 := congr_fun heq 0
    rw [hlit_mulVec_zero, hy1_zero] at h0
    norm_num at h0
  have hmat_ne : compactBMatrixLiteral B₀ s y c ≠ rankTwoBRec B₀ s y c := by
    intro heq
    apply hsec_fail
    rw [heq, hsec_true]
  exact ⟨hB₀_pd, hcurv, hcs_pos, hrep, hmat_ne, hsec_fail⟩

end Papers.arxiv_2403_12206
