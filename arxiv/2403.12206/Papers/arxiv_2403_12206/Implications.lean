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

public import PaperLib.Optimization.FirstOrder.LBFGS
public import Papers.arxiv_2403_12206.CompactRepresentations
public import Papers.arxiv_2403_12206.Eigendecomposition
public import Papers.arxiv_2403_12206.LimitedMemory

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Implications: Decoupled, Inverse-BFGS, and Greenstadt Compact Representations

Further structural consequences and specializations of the arbitrary-parameter rank-two compact
representations over finite-dimensional real Euclidean space under standard Lean axioms:
decoupling `S_k` from `H₀ Y_k` via a `3k × 3k` block representation, exact reduction at `V_k = S_k`
to the Byrd–Nocedal–Schnabel compact inverse-BFGS formula and Nocedal's matrix-free two-loop
recursion, derivation of Greenstadt's compact inverse-Hessian representation at `V_k = Y_k` with
scaled-identity initialization `H₀ = γ • 1`, end-to-end integration bridges with bounded-memory
sliding windows and thin-QR implicit eigendecompositions, and a joint intended-domain benchmark in
dimension `d = 4` with memory `l = 2`.

## Main declarations

* **Decoupled `3k × 3k` compact representation**: `decoupledHOuter` (`decoupledHOuter_def`,
  `transpose_decoupledHOuter`), `decoupledHMiddle` (`decoupledHMiddle_def`,
  `isSymm_decoupledHMiddle`), `decoupledHMatrix` (`decoupledHMatrix_def`,
  `decoupledHMatrix_zero`, `isSymm_decoupledHMatrix`, `decoupledHMatrix_eq_outer_mul_inv`,
  `decoupledHMatrix_eq_compactHMatrix`, `rankTwoHRec_eq_decoupledHMatrix`).
* **Compact inverse-BFGS reduction & L-BFGS two-loop bridge**:
  `decoupledHMatrix_self_eq_compactIBFGSMatrix`, `compactHMatrix_self_eq_compactIBFGSMatrix`,
  `invBFGSRec_eq_compactIBFGSMatrix`, `posDef_compactIBFGSMatrix`,
  `compactIBFGSMatrix_mulVec_last_secant`, and `newestFirstPairs` (`newestFirstPairs_def`,
  `newestFirstPairs_zero`, `newestFirstPairs_succ`, `invBFGSRec_eq_lbfgsInvMatrix`,
  `compactIBFGSMatrix_mulVec_eq_lbfgsTwoLoop`, `lbfgsScaleGamma_newestFirstPairs_succ`,
  `lbfgsScaleGamma_newestFirstPairs_pos`).
* **Greenstadt's compact representation**: `greenstadtMiddle` (`greenstadtMiddle_def`,
  `isSymm_greenstadtMiddle`, `det_greenstadtMiddle`, `isUnit_greenstadtMiddle_iff_forall`,
  `isUnit_greenstadtMiddle_iff`), `greenstadtMiddleInv` (`greenstadtMiddleInv_def`,
  `greenstadtMiddle_mul_inv`, `greenstadtMiddleInv_mul`, `greenstadtMiddle_inv_eq`), and
  `greenstadtCompactMatrix` (`greenstadtCompactMatrix_def`, `greenstadtCompactMatrix_zero`,
  `isSymm_greenstadtCompactMatrix`, `greenstadtCompactMatrix_eq_decoupledHMatrix`,
  `greenstadtCompactMatrix_eq_compactHMatrix`, `rankTwoHRec_greenstadt_eq_greenstadtCompactMatrix`,
  `greenstadtCompactMatrix_sub_rankTwoHRec_eq_zero`, `greenstadtCompactMatrix_mulVec_last_secant`,
  plus `_of_dotProduct_ne_zero` variants).
* **End-to-end bridges & intended-domain `d = 4, l = 2` benchmark**: `lmWindowSlice`
  (`lmWindowSlice_def`, `lmColHistory_submatrix_eq_colMatrix_lmWindowSlice`,
  `lmProdHistory_submatrix_eq_gramMatrix_lmWindowSlice`,
  `upperPart_lmProdHistory_submatrix_eq_gramUpper_lmWindowSlice`,
  `diagPart_lmProdHistory_submatrix_eq_gramDiag_lmWindowSlice`,
  `lmWindow_compactHMatrix_eq_rankTwoHRec`), `exists_rankTwoBRec_eigendecomposition`,
  `exists_nonneg_shift_posDef_rankTwoBRec`, smooth strongly convex objective
  `benchmarkQuarticObj4D` with gradient `benchmarkQuarticGrad4D` (`contDiff_benchmarkQuarticObj4D`,
  `fderiv_benchmarkQuarticObj4D`, `strictConvexOn_benchmarkQuarticObj4D`), and
  `exists_intended_domain_compact_representations_benchmark`.

## Source correspondence

Anchored to `main.tex` and
`supplement.tex` (`arXiv:2403.12206v2`):
* `\label{sec:impl}`, `\label{app:A}` (`main.tex`
  lines 620–677, 1113–1159): `decoupledHOuter`, `decoupledHMiddle`, `decoupledHMatrix`,
  `decoupledHMatrix_eq_compactHMatrix`, `rankTwoHRec_eq_decoupledHMatrix`.
* `\label{eq:compactIBFGS}` (`main.tex` lines 234–248), `\label{cor:reductbfgs}` (`main.tex`
  lines 683–690), and `\label{sec:suppCorBFGS}`,
  `\label{eq:compBFGSRED}` (`supplement.tex` lines 32–92):
  `decoupledHMatrix_self_eq_compactIBFGSMatrix`, `compactHMatrix_self_eq_compactIBFGSMatrix`,
  `invBFGSRec_eq_compactIBFGSMatrix`, `posDef_compactIBFGSMatrix`, `newestFirstPairs`,
  `invBFGSRec_eq_lbfgsInvMatrix`, `compactIBFGSMatrix_mulVec_eq_lbfgsTwoLoop`,
  `lbfgsScaleGamma_newestFirstPairs_succ`.
* `\label{cor:compGreen}`, `\label{app:B}` (`main.tex` lines 692–746, 1161–1224):
  `greenstadtMiddle`, `greenstadtMiddleInv`, `greenstadtMiddle_inv_eq`, `det_greenstadtMiddle`,
  `isUnit_greenstadtMiddle_iff`, `greenstadtCompactMatrix`,
  `greenstadtCompactMatrix_eq_compactHMatrix`, `greenstadtCompactMatrix_eq_decoupledHMatrix`,
  `rankTwoHRec_greenstadt_eq_greenstadtCompactMatrix`,
  `greenstadtCompactMatrix_sub_rankTwoHRec_eq_zero`, `greenstadtCompactMatrix_mulVec_last_secant`.
* Cross-section integration: `lmWindowSlice`,
  `lmWindow_compactHMatrix_eq_rankTwoHRec`, `exists_rankTwoBRec_eigendecomposition`,
  `exists_intended_domain_compact_representations_benchmark`.

## Formalization Notes

None for the main statements of this module (in `\label{app:B}`, eq. `\label{eq:midGreen}` of
`arXiv:2403.12206v2`, `main.tex` line 1209, the intermediate display writes a prefactor `\gamma_k`
outside the inverse of a rescaled block whereas eq. `\label{eq:blockmidGreen}` on lines 1194–1195
carries the exact `1 / \gamma_k` and `1 / \gamma_k^2` factors whose inverse equals `N_k` in
`\label{eq:mcompGreenstadt}` without modification; see `greenstadtMiddle_inv_eq` and
`greenstadtCompactMatrix_eq_decoupledHMatrix`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_12206

/-! ### Block-Partitioned Matrix Helpers -/

private lemma mul_fromCols_eq {α β γ₁ γ₂ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B₁ : Matrix β γ₁ ℝ) (B₂ : Matrix β γ₂ ℝ) :
    A * Matrix.fromCols B₁ B₂ = Matrix.fromCols (A * B₁) (A * B₂) := by
  ext i j
  cases j <;> simp [Matrix.mul_apply]

private lemma fromBlocks_mul_fromRows_eq {α₁ α₂ β₁ β₂ γ : Type*} [Fintype β₁] [Fintype β₂]
    (A₁₁ : Matrix α₁ β₁ ℝ) (A₁₂ : Matrix α₁ β₂ ℝ)
    (A₂₁ : Matrix α₂ β₁ ℝ) (A₂₂ : Matrix α₂ β₂ ℝ)
    (B₁ : Matrix β₁ γ ℝ) (B₂ : Matrix β₂ γ ℝ) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * Matrix.fromRows B₁ B₂ =
      Matrix.fromRows (A₁₁ * B₁ + A₁₂ * B₂) (A₂₁ * B₁ + A₂₂ * B₂) := by
  ext i j
  cases i <;> simp [Matrix.mul_apply, Matrix.add_apply]

private lemma det_fromBlocks_zero₂₂ {k : ℕ} (A B C : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.fromBlocks A B C (0 : Matrix (Fin k) (Fin k) ℝ)).det =
      (-1 : ℝ) ^ k * (B.det * C.det) := by
  let J : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 0 (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) 0
  have hJ_det : J.det = (-1 : ℝ) ^ k := by
    let e : Fin k → Fin k → ℝ := fun i ↦ Pi.single i 1
    have hR : gramUpper e e = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [e]
      · simp [e, Pi.single_apply, dotProduct, hij, Ne.symm hij]
    have hW : compactHMidBlock22 (0 : Matrix (Fin k) (Fin k) ℝ) 0 e = 0 := by
      ext i j
      simp [compactHMidBlock22_apply]
    have hJ : J = compactHMiddle (0 : Matrix (Fin k) (Fin k) ℝ) 0 e e := by
      rw [compactHMiddle_def, hR, Matrix.transpose_one, hW]
    rw [hJ, det_compactHMiddle]
    have hprod : (∏ i : Fin k, e i ⬝ᵥ e i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [e]
    rw [hprod, one_pow, mul_one]
  have hmul : Matrix.fromBlocks A B C (0 : Matrix (Fin k) (Fin k) ℝ) * J =
      Matrix.fromBlocks B A 0 C := by
    simp only [J, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, hJ_det, Matrix.det_fromBlocks_zero₂₁] at hdet
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (Matrix.fromBlocks A B C (0 : Matrix (Fin k) (Fin k) ℝ)).det
        = ((Matrix.fromBlocks A B C (0 : Matrix (Fin k) (Fin k) ℝ)).det * (-1 : ℝ) ^ k) *
            (-1 : ℝ) ^ k := by
              rw [mul_assoc, hpow, mul_one]
    _ = (-1 : ℝ) ^ k * (B.det * C.det) := by rw [hdet]; ring

/-! ### Decoupled `3k × 3k` Compact Representation -/

/-- Decoupled `d × 3k` outer factor `[V_k, S_k, H₀ Y_k]` storing `S_k` and `H₀ Y_k` in separate
column blocks rather than forming `S_k - H₀ Y_k`. -/
def decoupledHOuter {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin k → Fin d → ℝ) :
    Matrix (Fin d) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
  Matrix.fromCols (Matrix.fromCols (colMatrix v) (colMatrix s)) (H₀ * colMatrix y)

/-- Definitional unfolding of `decoupledHOuter`. -/
theorem decoupledHOuter_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    decoupledHOuter H₀ s y v =
      Matrix.fromCols (Matrix.fromCols (colMatrix v) (colMatrix s)) (H₀ * colMatrix y) := rfl

@[simp, grind =]
theorem decoupledHOuter_apply_inl_inl {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    decoupledHOuter H₀ s y v p (Sum.inl (Sum.inl j)) = v j p := rfl

@[simp, grind =]
theorem decoupledHOuter_apply_inl_inr {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    decoupledHOuter H₀ s y v p (Sum.inl (Sum.inr j)) = s j p := rfl

@[simp, grind =]
theorem decoupledHOuter_apply_inr {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    decoupledHOuter H₀ s y v p (Sum.inr j) = (H₀ *ᵥ y j) p := by
  simp [decoupledHOuter_def, mul_colMatrix]

/-- For symmetric `H₀`, `(decoupledHOuter H₀ s y v)ᵀ` equals `[V_kᵀ; S_kᵀ; Y_kᵀ H₀]`. -/
theorem transpose_decoupledHOuter {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y v : Fin k → Fin d → ℝ) :
    (decoupledHOuter H₀ s y v)ᵀ =
      Matrix.fromRows (Matrix.fromRows (colMatrix v)ᵀ (colMatrix s)ᵀ)
        ((colMatrix y)ᵀ * H₀) := by
  rw [decoupledHOuter_def, Matrix.transpose_fromCols, Matrix.transpose_fromCols,
    Matrix.transpose_mul, hH₀.eq]

/-- Decoupled `3k × 3k` block middle matrix pairing `compactHMiddleInv H₀ s y v` with border
blocks `[-(R_k^{VY})⁻ᵀ; 0]` and `[-(R_k^{VY})⁻¹, 0]`. -/
noncomputable def decoupledHMiddle {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (compactHMiddleInv H₀ s y v)
    (Matrix.fromRows (-(gramUpper v y)⁻¹ᵀ) 0)
    (Matrix.fromCols (-(gramUpper v y)⁻¹) 0)
    0

/-- Definitional unfolding of `decoupledHMiddle`. -/
theorem decoupledHMiddle_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    decoupledHMiddle H₀ s y v =
      Matrix.fromBlocks
        (compactHMiddleInv H₀ s y v)
        (Matrix.fromRows (-(gramUpper v y)⁻¹ᵀ) 0)
        (Matrix.fromCols (-(gramUpper v y)⁻¹) 0)
        0 := rfl

/-- `decoupledHMiddle H₀ s y v` is symmetric whenever `H₀` is symmetric. -/
theorem isSymm_decoupledHMiddle {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y v : Fin k → Fin d → ℝ) :
    (decoupledHMiddle H₀ s y v).IsSymm := by
  have hMinv : (compactHMiddleInv H₀ s y v).IsSymm := by
    rw [Matrix.IsSymm, compactHMiddleInv_def, Matrix.fromBlocks_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_zero,
      Matrix.transpose_transpose, (isSymm_compactHMidBlock22 hH₀ s y).eq, Matrix.neg_mul,
      Matrix.mul_assoc]
  rw [Matrix.IsSymm, decoupledHMiddle_def, Matrix.fromBlocks_transpose, hMinv.eq]
  simp only [Matrix.transpose_fromRows, Matrix.transpose_fromCols, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.transpose_zero]

/-- Decoupled `3k × 3k` inverse-Hessian compact representation separating `S_k` and `H₀ Y_k`. -/
noncomputable def decoupledHMatrix {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  H₀ + decoupledHOuter H₀ s y v * decoupledHMiddle H₀ s y v *
    Matrix.fromRows (Matrix.fromRows (colMatrix v)ᵀ (colMatrix s)ᵀ) ((colMatrix y)ᵀ * H₀)

/-- Definitional unfolding of `decoupledHMatrix`. -/
theorem decoupledHMatrix_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    decoupledHMatrix H₀ s y v =
      H₀ + decoupledHOuter H₀ s y v * decoupledHMiddle H₀ s y v *
        Matrix.fromRows (Matrix.fromRows (colMatrix v)ᵀ (colMatrix s)ᵀ)
          ((colMatrix y)ᵀ * H₀) := rfl

@[simp, grind =]
theorem decoupledHMatrix_zero {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin 0 → Fin d → ℝ) :
    decoupledHMatrix H₀ s y v = H₀ := by
  ext p q
  simp [decoupledHMatrix_def, Matrix.mul_apply]

/-- `decoupledHMatrix H₀ s y v` is symmetric whenever `H₀` is symmetric. -/
theorem isSymm_decoupledHMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y v : Fin k → Fin d → ℝ) :
    (decoupledHMatrix H₀ s y v).IsSymm := by
  rw [Matrix.IsSymm, decoupledHMatrix_def, ← transpose_decoupledHOuter hH₀ s y v,
    Matrix.transpose_add, hH₀.eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_decoupledHMiddle hH₀ s y v).eq, Matrix.mul_assoc]

private def decoupleTransform (k : ℕ) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromRows
    (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
    (Matrix.fromCols (0 : Matrix (Fin k) (Fin k) ℝ) (-1 : Matrix (Fin k) (Fin k) ℝ))

private lemma decoupledHOuter_mul_decoupleTransform {d k : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin k → Fin d → ℝ) :
    decoupledHOuter H₀ s y v * decoupleTransform k = compactHOuter H₀ s y v := by
  rw [decoupledHOuter_def, decoupleTransform, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
    mul_fromCols_eq, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, compactHOuter_def]
  ext p (j | j) <;> simp [sub_eq_add_neg]

private lemma decoupleTransform_mul_compactHMiddleInv_mul_transpose {d k : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin k → Fin d → ℝ) :
    decoupleTransform k * compactHMiddleInv H₀ s y v * (decoupleTransform k)ᵀ =
      decoupledHMiddle H₀ s y v := by
  let B : Matrix (Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromCols (0 : Matrix (Fin k) (Fin k) ℝ) (-1 : Matrix (Fin k) (Fin k) ℝ)
  let M := compactHMiddleInv H₀ s y v
  have hBM : B * M = Matrix.fromCols (-(gramUpper v y)⁻¹) 0 := by
    dsimp only [B, M]
    rw [compactHMiddleInv_def, Matrix.fromCols_mul_fromBlocks]
    simp
  have hMBt : M * Bᵀ = Matrix.fromRows (-(gramUpper v y)⁻¹ᵀ) 0 := by
    dsimp only [B, M]
    rw [compactHMiddleInv_def, Matrix.transpose_fromCols, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_one, fromBlocks_mul_fromRows_eq]
    simp
  have hBMBt : B * M * Bᵀ = 0 := by
    rw [hBM]
    dsimp only [B]
    rw [Matrix.transpose_fromCols, Matrix.transpose_zero, Matrix.transpose_neg,
      Matrix.transpose_one, Matrix.fromCols_mul_fromRows]
    simp
  change Matrix.fromRows 1 B * M * (Matrix.fromRows 1 B)ᵀ = decoupledHMiddle H₀ s y v
  rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.transpose_fromRows, Matrix.transpose_one,
    Matrix.fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one, hBMBt, hBM, hMBt,
    decoupledHMiddle_def]

/-- Exact block-factorization identity expressing `decoupledHMatrix H₀ s y v` directly in terms of
`compactHOuter` and `compactHMiddleInv` for any symmetric `H₀`. -/
theorem decoupledHMatrix_eq_outer_mul_inv {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y v : Fin k → Fin d → ℝ) :
    decoupledHMatrix H₀ s y v =
      H₀ + compactHOuter H₀ s y v * compactHMiddleInv H₀ s y v *
        (compactHOuter H₀ s y v)ᵀ := by
  rw [decoupledHMatrix_def, ← transpose_decoupledHOuter hH₀ s y v,
    ← decoupleTransform_mul_compactHMiddleInv_mul_transpose H₀ s y v,
    ← decoupledHOuter_mul_decoupleTransform H₀ s y v]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Decoupled Inverse-Hessian Compact Representation**: for any symmetric `H₀` and vector
sequences `s, y, v : Fin k → Fin d → ℝ` satisfying `v i ⬝ᵥ y i ≠ 0` for all `i`, the decoupled
`3k × 3k` representation `decoupledHMatrix H₀ s y v` equals `compactHMatrix H₀ s y v`. -/
theorem decoupledHMatrix_eq_compactHMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y v : Fin k → Fin d → ℝ)
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    decoupledHMatrix H₀ s y v = compactHMatrix H₀ s y v := by
  rw [decoupledHMatrix_eq_outer_mul_inv hH₀ s y v,
    compactHMatrix_eq_outer_mul_inv H₀ s y hvy]

/-- Equivalence between the dense rank-two inverse-Hessian recursion `rankTwoHRec H₀ s y v` and
`decoupledHMatrix H₀ s y v` whenever `H₀` is symmetric and `v i ⬝ᵥ y i ≠ 0` for all `i`. -/
theorem rankTwoHRec_eq_decoupledHMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y v : Fin k → Fin d → ℝ)
    (hvy : ∀ i : Fin k, v i ⬝ᵥ y i ≠ 0) :
    rankTwoHRec H₀ s y v = decoupledHMatrix H₀ s y v := by
  rw [rankTwoHRec_eq_compactHMatrix hH₀ s y v hvy,
    decoupledHMatrix_eq_compactHMatrix hH₀ s y v hvy]

/-! ### Reduction to Compact Inverse BFGS and Two-Loop Recursion Bridge -/

private def bfgsElimL (k : ℕ) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 (-1) 1)
    0 0 (1 : Matrix (Fin k) (Fin k) ℝ)

private def bfgsElimLInv (k : ℕ) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 1 1)
    0 0 (1 : Matrix (Fin k) (Fin k) ℝ)

private lemma bfgsElimL_mul_inv (k : ℕ) :
    bfgsElimL k * bfgsElimLInv k = 1 := by
  simp [bfgsElimL, bfgsElimLInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma decoupledHOuter_self_mul_bfgsElimL {d k : ℕ}
    (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y : Fin k → Fin d → ℝ) :
    decoupledHOuter H₀ s y s * bfgsElimL k =
      Matrix.fromCols (Matrix.fromCols 0 (colMatrix s)) (H₀ * colMatrix y) := by
  rw [decoupledHOuter_def, bfgsElimL, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromBlocks]
  simp

/-- **Reduction to Compact Inverse BFGS**: setting `v = s` in `decoupledHMatrix H₀ s y s` reduces
the `3k × 3k` decoupled representation directly to the Byrd–Nocedal–Schnabel `2k × 2k` compact
inverse-BFGS formula `compactIBFGSMatrix H₀ s y` whenever `H₀` is symmetric and `s i ⬝ᵥ y i ≠ 0`
for all `i : Fin k`. -/
theorem decoupledHMatrix_self_eq_compactIBFGSMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin k → Fin d → ℝ)
    (hsy : ∀ i : Fin k, s i ⬝ᵥ y i ≠ 0) :
    decoupledHMatrix H₀ s y s = compactIBFGSMatrix H₀ s y := by
  let R := gramUpper s y
  let W := compactHMidBlock22 H₀ s y
  let N₁₁ := -R⁻¹ᵀ * W * R⁻¹
  let Rinv := R⁻¹
  let U₀ : Matrix (Fin d) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
    Matrix.fromCols (Matrix.fromCols 0 (colMatrix s)) (H₀ * colMatrix y)
  have hId : decoupledHOuter H₀ s y s = U₀ * bfgsElimLInv k := by
    calc
      decoupledHOuter H₀ s y s
          = decoupledHOuter H₀ s y s * (bfgsElimL k * bfgsElimLInv k) := by
              rw [bfgsElimL_mul_inv, Matrix.mul_one]
      _ = U₀ * bfgsElimLInv k := by
            rw [← Matrix.mul_assoc, decoupledHOuter_self_mul_bfgsElimL]
  have hMid :
      bfgsElimLInv k * decoupledHMiddle H₀ s y s * (bfgsElimLInv k)ᵀ =
        Matrix.fromBlocks
          (Matrix.fromBlocks N₁₁ (N₁₁ + Rinvᵀ) (N₁₁ + Rinv) (N₁₁ + Rinv + Rinvᵀ))
          (Matrix.fromRows (-Rinvᵀ) (-Rinvᵀ))
          (Matrix.fromCols (-Rinv) (-Rinv))
          0 := by
    rw [bfgsElimLInv, decoupledHMiddle_def, compactHMiddleInv_def, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_transpose]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      fromBlocks_mul_fromRows_eq, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rfl
  have hBlock11 :
      N₁₁ + Rinv + Rinvᵀ =
        R⁻¹ᵀ * (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y) * R⁻¹ := by
    have hdet : IsUnit R.det :=
      (Matrix.isUnit_iff_isUnit_det R).mp ((isUnit_gramUpper_iff s y).mpr hsy)
    have hR_mul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
    have hRt_mul : R⁻¹ᵀ * Rᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv R hdet, Matrix.transpose_one]
    have hRinv_eq : Rinv = R⁻¹ᵀ * Rᵀ * R⁻¹ := by
      rw [hRt_mul, Matrix.one_mul]
    have hRinvt_eq : Rinvᵀ = R⁻¹ᵀ * R * R⁻¹ := by
      rw [Matrix.mul_assoc, hR_mul, Matrix.mul_one]
    have hN : N₁₁ = -R⁻¹ᵀ * (R + Rᵀ - (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y)) *
        R⁻¹ := by
      dsimp only [N₁₁, W, R]
      rw [compactHMidBlock22_def]
    have hstep1 :
        N₁₁ + Rinv + Rinvᵀ =
          -R⁻¹ᵀ * (R + Rᵀ - (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y)) * R⁻¹ +
            R⁻¹ᵀ * Rᵀ * R⁻¹ + R⁻¹ᵀ * R * R⁻¹ :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) hN hRinv_eq) hRinvt_eq
    have hcore :
        -(R + Rᵀ - (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y)) + Rᵀ + R =
          gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y := by
      abel
    calc
      N₁₁ + Rinv + Rinvᵀ
          = -R⁻¹ᵀ * (R + Rᵀ - (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y)) * R⁻¹ +
              R⁻¹ᵀ * Rᵀ * R⁻¹ + R⁻¹ᵀ * R * R⁻¹ := hstep1
      _ = R⁻¹ᵀ *
            (-(R + Rᵀ - (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y)) + Rᵀ + R) *
            R⁻¹ := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_assoc]
      _ = R⁻¹ᵀ * (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y) * R⁻¹ := by
            rw [hcore]
  have hU_tr :
      (Matrix.fromCols (colMatrix s) (H₀ * colMatrix y))ᵀ =
        Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀) := by
    rw [Matrix.transpose_fromCols, Matrix.transpose_mul, hH₀.eq]
  rw [decoupledHMatrix_def, ← transpose_decoupledHOuter hH₀ s y s, hId]
  have hAssoc :
      U₀ * bfgsElimLInv k * decoupledHMiddle H₀ s y s * (U₀ * bfgsElimLInv k)ᵀ =
        U₀ * (bfgsElimLInv k * decoupledHMiddle H₀ s y s * (bfgsElimLInv k)ᵀ) * U₀ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hAssoc, hMid]
  dsimp only [U₀]
  rw [Matrix.transpose_fromCols, Matrix.transpose_fromCols, Matrix.transpose_zero,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows,
    mul_fromCols_eq, Matrix.add_mul, Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hBlock11]
  rw [compactIBFGSMatrix_def, ← hU_tr, compactIBFGSMiddle_def, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.add_mul]
  simp only [Matrix.mul_zero, add_zero]
  rfl

/-- Choosing `v = s` in `compactHMatrix H₀ s y s` reduces to `compactIBFGSMatrix H₀ s y` whenever
`H₀` is symmetric and `s i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem compactHMatrix_self_eq_compactIBFGSMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin k → Fin d → ℝ)
    (hsy : ∀ i : Fin k, s i ⬝ᵥ y i ≠ 0) :
    compactHMatrix H₀ s y s = compactIBFGSMatrix H₀ s y := by
  rw [← decoupledHMatrix_eq_compactHMatrix hH₀ s y s hsy,
    decoupledHMatrix_self_eq_compactIBFGSMatrix hH₀ s y hsy]

/-- **Byrd–Nocedal–Schnabel Compact Inverse-BFGS Representation**: for any symmetric initial
matrix `H₀` and pairs `(s, y)` with `s i ⬝ᵥ y i ≠ 0` for all `i : Fin k`, the multi-step inverse
BFGS recursion `invBFGSRec H₀ s y` equals `compactIBFGSMatrix H₀ s y`. -/
theorem invBFGSRec_eq_compactIBFGSMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin k → Fin d → ℝ)
    (hsy : ∀ i : Fin k, s i ⬝ᵥ y i ≠ 0) :
    invBFGSRec H₀ s y = compactIBFGSMatrix H₀ s y := by
  rw [invBFGSRec_eq_compactHMatrix_self hH₀ s y hsy,
    compactHMatrix_self_eq_compactIBFGSMatrix hH₀ s y hsy]

/-- Positive definiteness of `compactIBFGSMatrix H₀ s y` whenever `H₀.PosDef` and every curvature
inner product satisfies `0 < s i ⬝ᵥ y i`. -/
theorem posDef_compactIBFGSMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.PosDef) (s y : Fin k → Fin d → ℝ)
    (hsy : ∀ i : Fin k, 0 < s i ⬝ᵥ y i) :
    (compactIBFGSMatrix H₀ s y).PosDef := by
  have hsymm : H₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH₀.isHermitian
  rw [← invBFGSRec_eq_compactIBFGSMatrix hsymm s y (fun i ↦ (hsy i).ne')]
  exact posDef_invBFGSRec hH₀ hsy

/-- Most-recent inverse secant equation `compactIBFGSMatrix H₀ s y *ᵥ y (Fin.last k) =
s (Fin.last k)` for symmetric `H₀` and `s i ⬝ᵥ y i ≠ 0`. -/
theorem compactIBFGSMatrix_mulVec_last_secant {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin (k + 1) → Fin d → ℝ)
    (hsy : ∀ i : Fin (k + 1), s i ⬝ᵥ y i ≠ 0) :
    compactIBFGSMatrix H₀ s y *ᵥ y (Fin.last k) = s (Fin.last k) := by
  rw [← compactHMatrix_self_eq_compactIBFGSMatrix hH₀ s y hsy]
  exact compactHMatrix_mulVec_last_secant hH₀ s y s hsy

/-- Newest-first list of curvature pairs `[(s (k - 1), y (k - 1)), …, (s 0, y 0)]` bridging
`Fin k`-indexed histories `(s, y)` with `Optimization.lbfgsInvMatrix` and
`Optimization.lbfgsTwoLoop`. -/
def newestFirstPairs {d k : ℕ} (s y : Fin k → Fin d → ℝ) :
    List ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((List.finRange k).map fun i ↦ (s i, y i)).reverse

/-- Definitional unfolding of `newestFirstPairs`. -/
theorem newestFirstPairs_def {d k : ℕ} (s y : Fin k → Fin d → ℝ) :
    newestFirstPairs s y = ((List.finRange k).map fun i ↦ (s i, y i)).reverse := rfl

@[simp, grind =]
theorem newestFirstPairs_zero {d : ℕ} (s y : Fin 0 → Fin d → ℝ) :
    newestFirstPairs s y = [] := rfl

private lemma finRange_succ_eq_append (k : ℕ) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  refine List.ext_getElem (by simp) fun n hn₁ hn₂ ↦ ?_
  simp only [List.length_finRange] at hn₁
  by_cases hnk : n < k
  · rw [List.getElem_append_left (by simpa using hnk)]
    ext
    simp
  · have hnk_eq : n = k := by omega
    subst hnk_eq
    rw [List.getElem_append_right (by simp)]
    ext
    simp

@[simp, grind =]
theorem newestFirstPairs_succ {d k : ℕ} (s y : Fin (k + 1) → Fin d → ℝ) :
    newestFirstPairs s y =
      (s (Fin.last k), y (Fin.last k)) ::
        newestFirstPairs (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
  rw [newestFirstPairs_def, newestFirstPairs_def, finRange_succ_eq_append, List.map_append,
    List.map_map, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  rfl

/-- Membership characterization for `newestFirstPairs s y`. -/
theorem mem_newestFirstPairs_iff {d k : ℕ} (s y : Fin k → Fin d → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    p ∈ newestFirstPairs s y ↔ ∃ i : Fin k, p = (s i, y i) := by
  rw [newestFirstPairs_def, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, List.mem_finRange i, rfl⟩

/-- Exact matrix-level equality between `invBFGSRec H₀ s y` and
`Optimization.lbfgsInvMatrix H₀ (newestFirstPairs s y)`. -/
theorem invBFGSRec_eq_lbfgsInvMatrix {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    invBFGSRec H₀ s y = Optimization.lbfgsInvMatrix H₀ (newestFirstPairs s y) := by
  induction k with
  | zero => rw [invBFGSRec_zero, newestFirstPairs_zero, Optimization.lbfgsInvMatrix_nil]
  | succ k ih =>
    rw [invBFGSRec_succ, newestFirstPairs_succ, Optimization.lbfgsInvMatrix_cons,
      invBFGSUpdate_eq_bfgsInvUpdate, ih]

/-- **Compact Inverse-BFGS to L-BFGS Two-Loop Equivalence**: for any symmetric `H₀`, vector
histories `s, y : Fin k → Fin d → ℝ` satisfying `s i ⬝ᵥ y i ≠ 0` for all `i`, and vector
`q : Fin d → ℝ`, multiplying `compactIBFGSMatrix H₀ s y` by `q` coincides with Nocedal's
matrix-free two-loop recursion `Optimization.lbfgsTwoLoop H₀ (newestFirstPairs s y) q`. -/
theorem compactIBFGSMatrix_mulVec_eq_lbfgsTwoLoop {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin k → Fin d → ℝ)
    (hsy : ∀ i : Fin k, s i ⬝ᵥ y i ≠ 0) (q : Fin d → ℝ) :
    compactIBFGSMatrix H₀ s y *ᵥ q =
      Optimization.lbfgsTwoLoop H₀ (newestFirstPairs s y) q := by
  rw [← invBFGSRec_eq_compactIBFGSMatrix hH₀ s y hsy, invBFGSRec_eq_lbfgsInvMatrix,
    Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec]

/-- On a nonempty `(k + 1)`-pair history, `Optimization.lbfgsScaleGamma (newestFirstPairs s y)`
equals the adaptive scalar initialization `(y (Fin.last k) ⬝ᵥ s (Fin.last k)) /
(y (Fin.last k) ⬝ᵥ y (Fin.last k))`. -/
theorem lbfgsScaleGamma_newestFirstPairs_succ {d k : ℕ}
    (s y : Fin (k + 1) → Fin d → ℝ) :
    Optimization.lbfgsScaleGamma (newestFirstPairs s y) =
      (y (Fin.last k) ⬝ᵥ s (Fin.last k)) / (y (Fin.last k) ⬝ᵥ y (Fin.last k)) := by
  rw [newestFirstPairs_succ, Optimization.lbfgsScaleGamma_cons,
    dotProduct_comm (s (Fin.last k)) (y (Fin.last k))]

/-- Strict positivity of `Optimization.lbfgsScaleGamma (newestFirstPairs s y)` whenever every
pair satisfies `0 < s i ⬝ᵥ y i`. -/
theorem lbfgsScaleGamma_newestFirstPairs_pos {d k : ℕ} {s y : Fin k → Fin d → ℝ}
    (hsy : ∀ i : Fin k, 0 < s i ⬝ᵥ y i) :
    0 < Optimization.lbfgsScaleGamma (newestFirstPairs s y) := by
  refine Optimization.lbfgsScaleGamma_pos fun p hp ↦ ?_
  obtain ⟨i, rfl⟩ := (mem_newestFirstPairs_iff s y p).mp hp
  simpa only [dotProduct_comm] using hsy i

/-! ### Greenstadt's Compact Representation -/

/-- Middle `2k × 2k` block matrix `N_k` of Greenstadt's compact inverse-Hessian representation
(`v = y`, `H₀ = γ • 1`). -/
def greenstadtMiddle {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (compactHMidBlock22 (γ • 1) s y + γ • gramUpper y y + γ • (gramUpper y y)ᵀ)
    (γ • (gramUpper y y)ᵀ)
    (γ • gramUpper y y)
    0

/-- Definitional unfolding of `greenstadtMiddle`. -/
theorem greenstadtMiddle_def {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    greenstadtMiddle γ s y =
      Matrix.fromBlocks
        (compactHMidBlock22 (γ • 1) s y + γ • gramUpper y y + γ • (gramUpper y y)ᵀ)
        (γ • (gramUpper y y)ᵀ)
        (γ • gramUpper y y)
        0 := rfl

private lemma isSymm_smul_one (d : ℕ) (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- `greenstadtMiddle γ s y` is symmetric for all `γ`, `s`, and `y`. -/
theorem isSymm_greenstadtMiddle {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    (greenstadtMiddle γ s y).IsSymm := by
  have hW : (compactHMidBlock22 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) s y).IsSymm :=
    isSymm_compactHMidBlock22 (isSymm_smul_one d γ) s y
  rw [Matrix.IsSymm, greenstadtMiddle_def, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.transpose_zero, hW.eq]
  congr 1
  abel

/-- Greenstadt's inverse-Hessian compact representation matrix for `v = y` and `H₀ = γ • 1`. -/
noncomputable def greenstadtCompactMatrix {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
    Matrix.fromCols (colMatrix s) ((γ • (1 : Matrix (Fin d) (Fin d) ℝ)) * colMatrix y) *
      (greenstadtMiddle γ s y)⁻¹ *
      Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * (γ • (1 : Matrix (Fin d) (Fin d) ℝ)))

/-- Definitional unfolding of `greenstadtCompactMatrix`. -/
theorem greenstadtCompactMatrix_def {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    greenstadtCompactMatrix γ s y =
      (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        Matrix.fromCols (colMatrix s) ((γ • (1 : Matrix (Fin d) (Fin d) ℝ)) * colMatrix y) *
          (greenstadtMiddle γ s y)⁻¹ *
          Matrix.fromRows (colMatrix s)ᵀ
            ((colMatrix y)ᵀ * (γ • (1 : Matrix (Fin d) (Fin d) ℝ))) := rfl

@[simp, grind =]
theorem greenstadtCompactMatrix_zero {d : ℕ} (γ : ℝ) (s y : Fin 0 → Fin d → ℝ) :
    greenstadtCompactMatrix γ s y = γ • 1 := by
  ext p q
  simp [greenstadtCompactMatrix_def, Matrix.mul_apply]

/-- `greenstadtCompactMatrix γ s y` is symmetric for all `γ`, `s`, and `y`. -/
theorem isSymm_greenstadtCompactMatrix {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    (greenstadtCompactMatrix γ s y).IsSymm := by
  let H₀ : Matrix (Fin d) (Fin d) ℝ := γ • 1
  have hH₀ : H₀.IsSymm := isSymm_smul_one d γ
  have hNinv : (greenstadtMiddle γ s y)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_greenstadtMiddle γ s y).eq]
  have hU : (Matrix.fromCols (colMatrix s) (H₀ * colMatrix y))ᵀ =
      Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀) := by
    rw [Matrix.transpose_fromCols, Matrix.transpose_mul, hH₀.eq]
  rw [Matrix.IsSymm, greenstadtCompactMatrix_def]
  change (H₀ + Matrix.fromCols (colMatrix s) (H₀ * colMatrix y) *
      (greenstadtMiddle γ s y)⁻¹ * Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀))ᵀ =
    H₀ + Matrix.fromCols (colMatrix s) (H₀ * colMatrix y) *
      (greenstadtMiddle γ s y)⁻¹ * Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀)
  rw [← hU, Matrix.transpose_add, hH₀.eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hNinv.eq, Matrix.mul_assoc]

/-- Explicit block-inverse candidate `N_k⁻¹` for `greenstadtMiddle γ s y`. -/
noncomputable def greenstadtMiddleInv {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  let Cinv := (1 / γ) • (gramUpper y y)⁻¹
  let W₁₁ := compactHMidBlock22 (γ • 1) s y + γ • gramUpper y y + γ • (gramUpper y y)ᵀ
  Matrix.fromBlocks 0 Cinv Cinvᵀ (-Cinvᵀ * W₁₁ * Cinv)

/-- Definitional unfolding of `greenstadtMiddleInv`. -/
theorem greenstadtMiddleInv_def {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    greenstadtMiddleInv γ s y =
      let Cinv := (1 / γ) • (gramUpper y y)⁻¹
      let W₁₁ := compactHMidBlock22 (γ • 1) s y + γ • gramUpper y y + γ • (gramUpper y y)ᵀ
      Matrix.fromBlocks 0 Cinv Cinvᵀ (-Cinvᵀ * W₁₁ * Cinv) := rfl

private lemma dotProduct_self_ne_zero_iff {d : ℕ} (v : Fin d → ℝ) :
    v ⬝ᵥ v ≠ 0 ↔ v ≠ 0 :=
  dotProduct_self_eq_zero.not

/-- Right-inverse identity `greenstadtMiddle γ s y * greenstadtMiddleInv γ s y = 1` under
`γ ≠ 0` and `y i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtMiddle_mul_inv_of_dotProduct_ne_zero {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s : Fin k → Fin d → ℝ) {y : Fin k → Fin d → ℝ}
    (hyy : ∀ i : Fin k, y i ⬝ᵥ y i ≠ 0) :
    greenstadtMiddle γ s y * greenstadtMiddleInv γ s y = 1 := by
  let R := gramUpper y y
  let W₁₁ := compactHMidBlock22 (γ • 1) s y + γ • R + γ • Rᵀ
  let Cinv := (1 / γ) • R⁻¹
  have hdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp ((isUnit_gramUpper_iff y y).mpr hyy)
  have hCC : (γ • R) * Cinv = 1 := by
    dsimp only [Cinv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one_div_cancel hγ, one_smul,
      Matrix.mul_nonsing_inv R hdet]
  have hCtCt : (γ • Rᵀ) * Cinvᵀ = 1 := by
    dsimp only [Cinv]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_one_div_cancel hγ, one_smul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul R hdet,
      Matrix.transpose_one]
  have h12 : W₁₁ * Cinv + (γ • Rᵀ) * (-Cinvᵀ * W₁₁ * Cinv) = 0 := by
    calc
      W₁₁ * Cinv + (γ • Rᵀ) * (-Cinvᵀ * W₁₁ * Cinv)
          = W₁₁ * Cinv - ((γ • Rᵀ) * Cinvᵀ) * W₁₁ * Cinv := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
      _ = 0 := by rw [hCtCt, Matrix.one_mul, sub_self]
  rw [greenstadtMiddle_def, greenstadtMiddleInv_def]
  change Matrix.fromBlocks W₁₁ (γ • Rᵀ) (γ • R) 0 *
      Matrix.fromBlocks 0 Cinv Cinvᵀ (-Cinvᵀ * W₁₁ * Cinv) = 1
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hCC, hCtCt, h12,
    Matrix.fromBlocks_one]

/-- Right-inverse identity `greenstadtMiddle γ s y * greenstadtMiddleInv γ s y = 1` when `γ ≠ 0`
and `y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtMiddle_mul_inv {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s : Fin k → Fin d → ℝ) {y : Fin k → Fin d → ℝ}
    (hy : ∀ i : Fin k, y i ≠ 0) :
    greenstadtMiddle γ s y * greenstadtMiddleInv γ s y = 1 :=
  greenstadtMiddle_mul_inv_of_dotProduct_ne_zero hγ s
    (fun i ↦ (dotProduct_self_ne_zero_iff (y i)).mpr (hy i))

/-- Left-inverse identity `greenstadtMiddleInv γ s y * greenstadtMiddle γ s y = 1` when `γ ≠ 0`
and `y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtMiddleInv_mul {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s : Fin k → Fin d → ℝ) {y : Fin k → Fin d → ℝ}
    (hy : ∀ i : Fin k, y i ≠ 0) :
    greenstadtMiddleInv γ s y * greenstadtMiddle γ s y = 1 :=
  mul_eq_one_comm.mp (greenstadtMiddle_mul_inv hγ s hy)

/-- Explicit block-inverse formula `(greenstadtMiddle γ s y)⁻¹ = greenstadtMiddleInv γ s y` under
`γ ≠ 0` and `y i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtMiddle_inv_eq_of_dotProduct_ne_zero {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s : Fin k → Fin d → ℝ) {y : Fin k → Fin d → ℝ}
    (hyy : ∀ i : Fin k, y i ⬝ᵥ y i ≠ 0) :
    (greenstadtMiddle γ s y)⁻¹ = greenstadtMiddleInv γ s y :=
  Matrix.inv_eq_right_inv (greenstadtMiddle_mul_inv_of_dotProduct_ne_zero hγ s hyy)

/-- Explicit block-inverse formula `(greenstadtMiddle γ s y)⁻¹ = greenstadtMiddleInv γ s y` when
`γ ≠ 0` and `y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtMiddle_inv_eq {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s : Fin k → Fin d → ℝ) {y : Fin k → Fin d → ℝ}
    (hy : ∀ i : Fin k, y i ≠ 0) :
    (greenstadtMiddle γ s y)⁻¹ = greenstadtMiddleInv γ s y :=
  Matrix.inv_eq_right_inv (greenstadtMiddle_mul_inv hγ s hy)

/-- Exact determinant formula `(greenstadtMiddle γ s y).det =
(-1) ^ k * (γ ^ k * ∏ i, y i ⬝ᵥ y i) ^ 2`. -/
theorem det_greenstadtMiddle {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    (greenstadtMiddle γ s y).det =
      (-1 : ℝ) ^ k * (γ ^ k * ∏ i : Fin k, y i ⬝ᵥ y i) ^ 2 := by
  rw [greenstadtMiddle_def, det_fromBlocks_zero₂₂, Matrix.det_smul, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_transpose, det_gramUpper, sq]

/-- Uniform nonsingularity characterization for `greenstadtMiddle γ s y` across all `k : ℕ`:
`IsUnit (greenstadtMiddle γ s y)` holds iff `γ ≠ 0 ∧ y i ≠ 0` for every `i : Fin k`. -/
theorem isUnit_greenstadtMiddle_iff_forall {d k : ℕ} (γ : ℝ) (s y : Fin k → Fin d → ℝ) :
    IsUnit (greenstadtMiddle γ s y) ↔ ∀ i : Fin k, γ ≠ 0 ∧ y i ≠ 0 := by
  have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hprod : γ ^ k * (∏ i : Fin k, y i ⬝ᵥ y i) = ∏ i : Fin k, γ * (y i ⬝ᵥ y i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_greenstadtMiddle, hprod]
  simp [hsign, Finset.prod_ne_zero_iff]

/-- Necessary and sufficient nonsingularity condition for `greenstadtMiddle γ s y` on any nonempty
`(k + 1)`-step history: `IsUnit (greenstadtMiddle γ s y) ↔ γ ≠ 0 ∧ ∀ i : Fin (k + 1), y i ≠ 0`. -/
theorem isUnit_greenstadtMiddle_iff {d k : ℕ} (γ : ℝ) (s y : Fin (k + 1) → Fin d → ℝ) :
    IsUnit (greenstadtMiddle γ s y) ↔ γ ≠ 0 ∧ ∀ i : Fin (k + 1), y i ≠ 0 := by
  rw [isUnit_greenstadtMiddle_iff_forall]
  exact ⟨fun h ↦ ⟨(h 0).1, fun i ↦ (h i).2⟩, fun ⟨hγ, hy⟩ i ↦ ⟨hγ, hy i⟩⟩

private noncomputable def greenstadtElimL (k : ℕ) (γ : ℝ) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
    0
    (Matrix.fromCols (-(1 / γ) • (1 : Matrix (Fin k) (Fin k) ℝ)) 0)
    (1 : Matrix (Fin k) (Fin k) ℝ)

private noncomputable def greenstadtElimLInv (k : ℕ) (γ : ℝ) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
    0
    (Matrix.fromCols ((1 / γ) • (1 : Matrix (Fin k) (Fin k) ℝ)) 0)
    (1 : Matrix (Fin k) (Fin k) ℝ)

private lemma greenstadtElimL_mul_inv (k : ℕ) (γ : ℝ) :
    greenstadtElimL k γ * greenstadtElimLInv k γ = 1 := by
  rw [greenstadtElimL, greenstadtElimLInv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
  have h21 :
      Matrix.fromCols (-(1 / γ) • (1 : Matrix (Fin k) (Fin k) ℝ)) (0 : Matrix (Fin k) (Fin k) ℝ) +
        Matrix.fromCols ((1 / γ) • (1 : Matrix (Fin k) (Fin k) ℝ)) 0 = 0 := by
    ext i (j | j) <;> simp
  rw [h21, Matrix.fromBlocks_one]

private lemma decoupledHOuter_greenstadt_mul_elimL {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s y : Fin k → Fin d → ℝ) :
    decoupledHOuter (γ • 1) s y y * greenstadtElimL k γ =
      Matrix.fromCols (Matrix.fromCols 0 (colMatrix s))
        ((γ • (1 : Matrix (Fin d) (Fin d) ℝ)) * colMatrix y) := by
  have hcancel :
      colMatrix y + ((γ • (1 : Matrix (Fin d) (Fin d) ℝ)) * colMatrix y) *
          (-(1 / γ) • (1 : Matrix (Fin k) (Fin k) ℝ)) = 0 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      neg_mul, one_div_mul_cancel hγ, neg_one_smul, add_neg_cancel]
  rw [decoupledHOuter_def, greenstadtElimL, Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, mul_fromCols_eq]
  congr 1
  ext p (j | j)
  · exact congr_fun (congr_fun hcancel p) j
  · simp

/-- Equivalence between `greenstadtCompactMatrix γ s y` and `decoupledHMatrix (γ • 1) s y y`
under `γ ≠ 0` and `y i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtCompactMatrix_eq_decoupledHMatrix_of_dotProduct_ne_zero {d k : ℕ} {γ : ℝ}
    (hγ : γ ≠ 0) (s y : Fin k → Fin d → ℝ)
    (hyy : ∀ i : Fin k, y i ⬝ᵥ y i ≠ 0) :
    greenstadtCompactMatrix γ s y = decoupledHMatrix (γ • 1) s y y := by
  let H₀ : Matrix (Fin d) (Fin d) ℝ := γ • 1
  have hH₀ : H₀.IsSymm := isSymm_smul_one d γ
  let R := gramUpper y y
  let W₀ := compactHMidBlock22 H₀ s y
  let N₁₁ := -R⁻¹ᵀ * W₀ * R⁻¹
  let Rinv := R⁻¹
  let Cinv := (1 / γ) • Rinv
  let W₁₁ := W₀ + γ • R + γ • Rᵀ
  let E : Matrix (Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromCols ((1 / γ) • (1 : Matrix (Fin k) (Fin k) ℝ)) 0
  let M := compactHMiddleInv H₀ s y y
  let B₁₂ : Matrix (Fin k ⊕ Fin k) (Fin k) ℝ := Matrix.fromRows (-Rinvᵀ) 0
  let B₂₁ : Matrix (Fin k) (Fin k ⊕ Fin k) ℝ := Matrix.fromCols (-Rinv) 0
  let U₀ : Matrix (Fin d) ((Fin k ⊕ Fin k) ⊕ Fin k) ℝ :=
    Matrix.fromCols (Matrix.fromCols 0 (colMatrix s)) (H₀ * colMatrix y)
  have hId : decoupledHOuter H₀ s y y = U₀ * greenstadtElimLInv k γ := by
    calc
      decoupledHOuter H₀ s y y
          = decoupledHOuter H₀ s y y * (greenstadtElimL k γ * greenstadtElimLInv k γ) := by
              rw [greenstadtElimL_mul_inv, Matrix.mul_one]
      _ = U₀ * greenstadtElimLInv k γ := by
            rw [← Matrix.mul_assoc, decoupledHOuter_greenstadt_mul_elimL hγ s y]
  have hM_blocks : M = Matrix.fromBlocks N₁₁ Rinvᵀ Rinv 0 :=
    compactHMiddleInv_def H₀ s y y
  have hMid :
      greenstadtElimLInv k γ * decoupledHMiddle H₀ s y y * (greenstadtElimLInv k γ)ᵀ =
        Matrix.fromBlocks M (M * Eᵀ + B₁₂) (E * M + B₂₁) ((E * M + B₂₁) * Eᵀ + E * B₁₂) := by
    rw [greenstadtElimLInv, decoupledHMiddle_def, Matrix.fromBlocks_transpose]
    simp only [Matrix.transpose_one, Matrix.transpose_zero]
    change Matrix.fromBlocks 1 0 E 1 * Matrix.fromBlocks M B₁₂ B₂₁ 0 *
        Matrix.fromBlocks 1 Eᵀ 0 1 = _
    simp [Matrix.fromBlocks_multiply]
  have hSM_zero :
      (Matrix.fromCols (0 : Matrix (Fin d) (Fin k) ℝ) (colMatrix s) * M) *
        Matrix.fromRows (0 : Matrix (Fin k) (Fin d) ℝ) (colMatrix s)ᵀ =
        (0 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hM_blocks, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp
  have hSA12 :
      Matrix.fromCols (0 : Matrix (Fin d) (Fin k) ℝ) (colMatrix s) * (M * Eᵀ + B₁₂) =
        colMatrix s * Cinv := by
    dsimp only [E, B₁₂]
    rw [hM_blocks, Matrix.transpose_fromCols, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_zero, fromBlocks_mul_fromRows_eq,
      Matrix.mul_add, Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp [Cinv]
  have hA21St :
      (E * M + B₂₁) * Matrix.fromRows (0 : Matrix (Fin k) (Fin d) ℝ) (colMatrix s)ᵀ =
        Cinvᵀ * (colMatrix s)ᵀ := by
    dsimp only [E, B₂₁]
    rw [hM_blocks, Matrix.fromCols_mul_fromBlocks, Matrix.add_mul,
      Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp [Cinv]
  have hA22 :
      (E * M + B₂₁) * Eᵀ + E * B₁₂ = -Cinvᵀ * W₁₁ * Cinv := by
    have hdet : IsUnit R.det :=
      (Matrix.isUnit_iff_isUnit_det R).mp ((isUnit_gramUpper_iff y y).mpr hyy)
    have hR_mul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
    have hRt_mul : R⁻¹ᵀ * Rᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv R hdet, Matrix.transpose_one]
    have hlhs :
        (E * M + B₂₁) * Eᵀ + E * B₁₂ =
          (1 / γ) ^ 2 • N₁₁ - ((1 / γ) • Rinv) - ((1 / γ) • Rinvᵀ) := by
      dsimp only [E, B₂₁, B₁₂]
      rw [hM_blocks, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero, Matrix.add_mul,
        Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows,
        Matrix.fromCols_mul_fromRows]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, add_zero, smul_neg, smul_smul]
      rw [← sq]
      abel
    have hrhs :
        -Cinvᵀ * W₁₁ * Cinv =
          (1 / γ) ^ 2 • N₁₁ - ((1 / γ) • Rinv) - ((1 / γ) • Rinvᵀ) := by
      dsimp only [Cinv, W₁₁]
      have ht1 :
          -((1 / γ) • Rinv)ᵀ * W₀ * ((1 / γ) • Rinv) = (1 / γ) ^ 2 • N₁₁ := by
        simp only [N₁₁, Rinv, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.neg_mul, smul_neg, smul_smul, sq, Matrix.mul_assoc]
      have ht2 :
          -((1 / γ) • Rinv)ᵀ * (γ • R) * ((1 / γ) • Rinv) = -((1 / γ) • Rinvᵀ) := by
        simp only [Rinv, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.neg_mul, smul_neg, smul_smul, Matrix.mul_assoc, hR_mul, Matrix.mul_one]
        congr 2
        field_simp [hγ]
      have ht3 :
          -((1 / γ) • Rinv)ᵀ * (γ • Rᵀ) * ((1 / γ) • Rinv) = -((1 / γ) • Rinv) := by
        simp only [Rinv, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.neg_mul, smul_neg, smul_smul]
        rw [hRt_mul, Matrix.one_mul]
        congr 2
        field_simp [hγ]
      calc
        -((1 / γ) • Rinv)ᵀ * (W₀ + γ • R + γ • Rᵀ) * ((1 / γ) • Rinv)
            = -((1 / γ) • Rinv)ᵀ * W₀ * ((1 / γ) • Rinv) +
                (-((1 / γ) • Rinv)ᵀ * (γ • R) * ((1 / γ) • Rinv)) +
                (-((1 / γ) • Rinv)ᵀ * (γ • Rᵀ) * ((1 / γ) • Rinv)) := by
                  simp only [Matrix.mul_add, Matrix.add_mul]
        _ = (1 / γ) ^ 2 • N₁₁ - ((1 / γ) • Rinv) - ((1 / γ) • Rinvᵀ) := by
              rw [ht1, ht2, ht3]
              abel
    rw [hlhs, hrhs]
  have hU_tr :
      (Matrix.fromCols (colMatrix s) (H₀ * colMatrix y))ᵀ =
        Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀) := by
    rw [Matrix.transpose_fromCols, Matrix.transpose_mul, hH₀.eq]
  have hLHS :
      Matrix.fromCols (colMatrix s) (H₀ * colMatrix y) *
          Matrix.fromBlocks 0 Cinv Cinvᵀ (-Cinvᵀ * W₁₁ * Cinv) *
          (Matrix.fromCols (colMatrix s) (H₀ * colMatrix y))ᵀ =
        (H₀ * colMatrix y) * (Cinvᵀ * (colMatrix s)ᵀ) +
          (colMatrix s * Cinv + H₀ * colMatrix y * (-Cinvᵀ * W₁₁ * Cinv)) *
            (H₀ * colMatrix y)ᵀ := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, zero_add, Matrix.mul_assoc]
  have hU₀t :
      U₀ᵀ = Matrix.fromRows (Matrix.fromRows 0 (colMatrix s)ᵀ) (H₀ * colMatrix y)ᵀ := by
    dsimp only [U₀]
    rw [Matrix.transpose_fromCols, Matrix.transpose_fromCols, Matrix.transpose_zero]
  have hRHS :
      U₀ * Matrix.fromBlocks M (M * Eᵀ + B₁₂) (E * M + B₂₁) ((E * M + B₂₁) * Eᵀ + E * B₁₂) *
          U₀ᵀ =
        (H₀ * colMatrix y) * (Cinvᵀ * (colMatrix s)ᵀ) +
          (colMatrix s * Cinv + H₀ * colMatrix y * (-Cinvᵀ * W₁₁ * Cinv)) *
            (H₀ * colMatrix y)ᵀ := by
    rw [hU₀t]
    change Matrix.fromCols (Matrix.fromCols 0 (colMatrix s)) (H₀ * colMatrix y) *
        Matrix.fromBlocks M (M * Eᵀ + B₁₂) (E * M + B₂₁) ((E * M + B₂₁) * Eᵀ + E * B₁₂) *
        Matrix.fromRows (Matrix.fromRows 0 (colMatrix s)ᵀ) (H₀ * colMatrix y)ᵀ = _
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.add_mul,
      hSM_zero, zero_add, Matrix.mul_assoc (H₀ * colMatrix y), hA21St, hSA12, hA22]
  rw [greenstadtCompactMatrix_def, greenstadtMiddle_inv_eq_of_dotProduct_ne_zero hγ s hyy,
    greenstadtMiddleInv_def, decoupledHMatrix_def]
  change H₀ + Matrix.fromCols (colMatrix s) (H₀ * colMatrix y) *
        Matrix.fromBlocks 0 Cinv Cinvᵀ (-Cinvᵀ * W₁₁ * Cinv) *
        Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀) =
      H₀ + decoupledHOuter H₀ s y y * decoupledHMiddle H₀ s y y *
        Matrix.fromRows (Matrix.fromRows (colMatrix y)ᵀ (colMatrix s)ᵀ) ((colMatrix y)ᵀ * H₀)
  rw [← hU_tr, ← transpose_decoupledHOuter hH₀ s y y, hId]
  have hAssoc :
      U₀ * greenstadtElimLInv k γ * decoupledHMiddle H₀ s y y * (U₀ * greenstadtElimLInv k γ)ᵀ =
        U₀ * (greenstadtElimLInv k γ * decoupledHMiddle H₀ s y y * (greenstadtElimLInv k γ)ᵀ) *
          U₀ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hAssoc, hMid, hLHS, hRHS]

/-- **Greenstadt Compact Representation (`decoupledHMatrix` form)**: when `γ ≠ 0` and
`y i ≠ 0` for all `i : Fin k`, `greenstadtCompactMatrix γ s y` equals
`decoupledHMatrix (γ • 1) s y y`. -/
theorem greenstadtCompactMatrix_eq_decoupledHMatrix {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s y : Fin k → Fin d → ℝ) (hy : ∀ i : Fin k, y i ≠ 0) :
    greenstadtCompactMatrix γ s y = decoupledHMatrix (γ • 1) s y y :=
  greenstadtCompactMatrix_eq_decoupledHMatrix_of_dotProduct_ne_zero hγ s y
    (fun i ↦ (dotProduct_self_ne_zero_iff (y i)).mpr (hy i))

/-- Equivalence between `greenstadtCompactMatrix γ s y` and `compactHMatrix (γ • 1) s y y` under
`γ ≠ 0` and `y i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtCompactMatrix_eq_compactHMatrix_of_dotProduct_ne_zero {d k : ℕ} {γ : ℝ}
    (hγ : γ ≠ 0) (s y : Fin k → Fin d → ℝ)
    (hyy : ∀ i : Fin k, y i ⬝ᵥ y i ≠ 0) :
    greenstadtCompactMatrix γ s y = compactHMatrix (γ • 1) s y y := by
  rw [greenstadtCompactMatrix_eq_decoupledHMatrix_of_dotProduct_ne_zero hγ s y hyy,
    decoupledHMatrix_eq_compactHMatrix (isSymm_smul_one d γ) s y y hyy]

/-- **Greenstadt Compact Representation (`compactHMatrix` form)**: when `γ ≠ 0` and `y i ≠ 0` for
all `i : Fin k`, `greenstadtCompactMatrix γ s y` equals `compactHMatrix (γ • 1) s y y`. -/
theorem greenstadtCompactMatrix_eq_compactHMatrix {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s y : Fin k → Fin d → ℝ) (hy : ∀ i : Fin k, y i ≠ 0) :
    greenstadtCompactMatrix γ s y = compactHMatrix (γ • 1) s y y :=
  greenstadtCompactMatrix_eq_compactHMatrix_of_dotProduct_ne_zero hγ s y
    (fun i ↦ (dotProduct_self_ne_zero_iff (y i)).mpr (hy i))

/-- Equivalence between Greenstadt's multi-step recursion `rankTwoHRec (γ • 1) s y y` and
`greenstadtCompactMatrix γ s y` under `γ ≠ 0` and `y i ⬝ᵥ y i ≠ 0` for all `i : Fin k`. -/
theorem rankTwoHRec_greenstadt_eq_greenstadtCompactMatrix_of_dotProduct_ne_zero {d k : ℕ} {γ : ℝ}
    (hγ : γ ≠ 0) (s y : Fin k → Fin d → ℝ)
    (hyy : ∀ i : Fin k, y i ⬝ᵥ y i ≠ 0) :
    rankTwoHRec (γ • 1) s y y = greenstadtCompactMatrix γ s y := by
  rw [rankTwoHRec_eq_compactHMatrix (isSymm_smul_one d γ) s y y hyy,
    greenstadtCompactMatrix_eq_compactHMatrix_of_dotProduct_ne_zero hγ s y hyy]

/-- **Greenstadt's Compact Representation Theorem**: for `γ ≠ 0` and `y i ≠ 0` for all
`i : Fin k`, Greenstadt's dense rank-two inverse-Hessian recursion `rankTwoHRec (γ • 1) s y y`
equals `greenstadtCompactMatrix γ s y`. -/
theorem rankTwoHRec_greenstadt_eq_greenstadtCompactMatrix {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s y : Fin k → Fin d → ℝ) (hy : ∀ i : Fin k, y i ≠ 0) :
    rankTwoHRec (γ • 1) s y y = greenstadtCompactMatrix γ s y :=
  rankTwoHRec_greenstadt_eq_greenstadtCompactMatrix_of_dotProduct_ne_zero hγ s y
    (fun i ↦ (dotProduct_self_ne_zero_iff (y i)).mpr (hy i))

/-- Exact zero matrix discrepancy `greenstadtCompactMatrix γ s y - rankTwoHRec (γ • 1) s y y = 0`
in exact real arithmetic when `γ ≠ 0` and `y i ≠ 0` for all `i : Fin k`. -/
theorem greenstadtCompactMatrix_sub_rankTwoHRec_eq_zero {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s y : Fin k → Fin d → ℝ) (hy : ∀ i : Fin k, y i ≠ 0) :
    greenstadtCompactMatrix γ s y - rankTwoHRec (γ • 1) s y y = 0 := by
  rw [rankTwoHRec_greenstadt_eq_greenstadtCompactMatrix hγ s y hy, sub_self]

/-- Most-recent inverse secant equation `greenstadtCompactMatrix γ s y *ᵥ y (Fin.last k) =
s (Fin.last k)` under `γ ≠ 0` and `y i ⬝ᵥ y i ≠ 0` for all `i : Fin (k + 1)`. -/
theorem greenstadtCompactMatrix_mulVec_last_secant_of_dotProduct_ne_zero {d k : ℕ} {γ : ℝ}
    (hγ : γ ≠ 0) (s y : Fin (k + 1) → Fin d → ℝ)
    (hyy : ∀ i : Fin (k + 1), y i ⬝ᵥ y i ≠ 0) :
    greenstadtCompactMatrix γ s y *ᵥ y (Fin.last k) = s (Fin.last k) := by
  rw [greenstadtCompactMatrix_eq_compactHMatrix_of_dotProduct_ne_zero hγ s y hyy]
  exact compactHMatrix_mulVec_last_secant (isSymm_smul_one d γ) s y y hyy

/-- Exact zero secant residual `greenstadtCompactMatrix γ s y *ᵥ y (Fin.last k) = s (Fin.last k)`
in exact real arithmetic when `γ ≠ 0` and `y i ≠ 0` for all `i : Fin (k + 1)`. -/
theorem greenstadtCompactMatrix_mulVec_last_secant {d k : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (s y : Fin (k + 1) → Fin d → ℝ) (hy : ∀ i : Fin (k + 1), y i ≠ 0) :
    greenstadtCompactMatrix γ s y *ᵥ y (Fin.last k) = s (Fin.last k) :=
  greenstadtCompactMatrix_mulVec_last_secant_of_dotProduct_ne_zero hγ s y
    (fun i ↦ (dotProduct_self_ne_zero_iff (y i)).mpr (hy i))

/-! ### Limited-Memory Window and Direct-Recursion Eigendecomposition Bridges -/

/-- Active `l`-step limited-memory window slice `j ↦ x (k - l + j.1)` extracting the `l` most
recent vectors `{x_{k - l}, …, x_{k - 1}}` at step `k`. -/
def lmWindowSlice {d : ℕ} (l k : ℕ) (x : ℕ → Fin d → ℝ) : Fin l → Fin d → ℝ :=
  fun j ↦ x (k - l + j.1)

/-- Definitional unfolding of `lmWindowSlice`. -/
theorem lmWindowSlice_def {d : ℕ} (l k : ℕ) (x : ℕ → Fin d → ℝ) :
    lmWindowSlice l k x = fun j ↦ x (k - l + j.1) := rfl

@[simp, grind =]
theorem lmWindowSlice_apply {d : ℕ} (l k : ℕ) (x : ℕ → Fin d → ℝ) (j : Fin l) :
    lmWindowSlice l k x j = x (k - l + j.1) := rfl

/-- In the saturated regime `l ≤ k`, reindexing `lmColHistory d l x k` along
`lmWindowLen_eq_right hlk` yields `colMatrix (lmWindowSlice l k x)`. -/
theorem lmColHistory_submatrix_eq_colMatrix_lmWindowSlice {d l k : ℕ} (x : ℕ → Fin d → ℝ)
    (hlk : l ≤ k) :
    (lmColHistory d l x k).submatrix id (finCongr (lmWindowLen_eq_right hlk).symm) =
      colMatrix (lmWindowSlice l k x) :=
  lmColHistory_eq_colMatrix_of_ge x hlk

/-- In the saturated regime `l ≤ k`, reindexing `lmProdHistory d l x y k` along
`lmWindowLen_eq_right hlk` yields `gramMatrix (lmWindowSlice l k x) (lmWindowSlice l k y)`. -/
theorem lmProdHistory_submatrix_eq_gramMatrix_lmWindowSlice {d l k : ℕ} (x y : ℕ → Fin d → ℝ)
    (hlk : l ≤ k) :
    let e := finCongr (lmWindowLen_eq_right hlk).symm
    (lmProdHistory d l x y k).submatrix e e =
      gramMatrix (lmWindowSlice l k x) (lmWindowSlice l k y) := by
  intro e
  have hlen : lmWindowLen l k = l := lmWindowLen_eq_right hlk
  ext i j
  rw [Matrix.submatrix_apply, lmProdHistory_apply, gramMatrix_apply,
    lmWindowSlice_apply, lmWindowSlice_apply]
  have hi : k - lmWindowLen l k + (e i).1 = k - l + i.1 := by
    change k - lmWindowLen l k + i.1 = k - l + i.1
    omega
  have hj : k - lmWindowLen l k + (e j).1 = k - l + j.1 := by
    change k - lmWindowLen l k + j.1 = k - l + j.1
    omega
  rw [hi, hj]

/-- Upper-triangular part of the reindexed product history buffer `lmProdHistory d l x y k`
coincides with `gramUpper (lmWindowSlice l k x) (lmWindowSlice l k y)` whenever `l ≤ k`. -/
theorem upperPart_lmProdHistory_submatrix_eq_gramUpper_lmWindowSlice {d l k : ℕ}
    (x y : ℕ → Fin d → ℝ) (hlk : l ≤ k) :
    let e := finCongr (lmWindowLen_eq_right hlk).symm
    upperPart ((lmProdHistory d l x y k).submatrix e e) =
      gramUpper (lmWindowSlice l k x) (lmWindowSlice l k y) := by
  intro e
  rw [lmProdHistory_submatrix_eq_gramMatrix_lmWindowSlice x y hlk, gramUpper_def]

/-- Diagonal part of the reindexed product history buffer `lmProdHistory d l x y k` coincides with
`gramDiag (lmWindowSlice l k x) (lmWindowSlice l k y)` whenever `l ≤ k`. -/
theorem diagPart_lmProdHistory_submatrix_eq_gramDiag_lmWindowSlice {d l k : ℕ}
    (x y : ℕ → Fin d → ℝ) (hlk : l ≤ k) :
    let e := finCongr (lmWindowLen_eq_right hlk).symm
    diagPart ((lmProdHistory d l x y k).submatrix e e) =
      gramDiag (lmWindowSlice l k x) (lmWindowSlice l k y) := by
  intro e
  rw [lmProdHistory_submatrix_eq_gramMatrix_lmWindowSlice x y hlk, gramDiag_def]

/-- **Limited-Memory Window Compact Representation Bridge**: for `l ≤ k`, symmetric `H₀`, and
sequences `s_seq, y_seq, v_seq : ℕ → Fin d → ℝ` whose active `l`-step window satisfies
`v_seq (k - l + j.1) ⬝ᵥ y_seq (k - l + j.1) ≠ 0`, the incrementally maintained buffers
`lmColHistory` and `lmProdHistory` supply all column and Gram factors of the window compact
matrices `compactHMatrix` and `decoupledHMatrix`, both of which equal the `l`-step recursion
`rankTwoHRec` on the window slices. -/
theorem lmWindow_compactHMatrix_eq_rankTwoHRec {d l k : ℕ} (hlk : l ≤ k)
    {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s_seq y_seq v_seq : ℕ → Fin d → ℝ)
    (hvy : ∀ j : Fin l, v_seq (k - l + j.1) ⬝ᵥ y_seq (k - l + j.1) ≠ 0) :
    let e := finCongr (lmWindowLen_eq_right hlk).symm
    let s_win := lmWindowSlice l k s_seq
    let y_win := lmWindowSlice l k y_seq
    let v_win := lmWindowSlice l k v_seq
    (lmColHistory d l s_seq k).submatrix id e = colMatrix s_win ∧
      (lmColHistory d l y_seq k).submatrix id e = colMatrix y_win ∧
      (lmColHistory d l v_seq k).submatrix id e = colMatrix v_win ∧
      upperPart ((lmProdHistory d l v_seq y_seq k).submatrix e e) = gramUpper v_win y_win ∧
      upperPart ((lmProdHistory d l s_seq y_seq k).submatrix e e) = gramUpper s_win y_win ∧
      diagPart ((lmProdHistory d l s_seq y_seq k).submatrix e e) = gramDiag s_win y_win ∧
      compactHMatrix H₀ s_win y_win v_win = rankTwoHRec H₀ s_win y_win v_win ∧
      decoupledHMatrix H₀ s_win y_win v_win = rankTwoHRec H₀ s_win y_win v_win := by
  intro e s_win y_win v_win
  have hvy_win : ∀ j : Fin l, v_win j ⬝ᵥ y_win j ≠ 0 := hvy
  exact ⟨lmColHistory_submatrix_eq_colMatrix_lmWindowSlice s_seq hlk,
    lmColHistory_submatrix_eq_colMatrix_lmWindowSlice y_seq hlk,
    lmColHistory_submatrix_eq_colMatrix_lmWindowSlice v_seq hlk,
    upperPart_lmProdHistory_submatrix_eq_gramUpper_lmWindowSlice v_seq y_seq hlk,
    upperPart_lmProdHistory_submatrix_eq_gramUpper_lmWindowSlice s_seq y_seq hlk,
    diagPart_lmProdHistory_submatrix_eq_gramDiag_lmWindowSlice s_seq y_seq hlk,
    (rankTwoHRec_eq_compactHMatrix hH₀ s_win y_win v_win hvy_win).symm,
    (rankTwoHRec_eq_decoupledHMatrix hH₀ s_win y_win v_win hvy_win).symm⟩

/-- **Direct-Recursion Implicit Eigendecomposition Bridge**: whenever `2 * l ≤ d` and
`c i ⬝ᵥ s i ≠ 0` for all `i : Fin l`, the multi-step direct-Hessian recursion
`rankTwoBRec ((1 / γ) • 1) s y c` has a nonsingular reindexed `2l × 2l` middle matrix and admits
the complete thin-QR implicit orthogonal eigendecomposition and trust-region shift
positive-definiteness characterization. -/
theorem exists_rankTwoBRec_eigendecomposition {d l : ℕ} (hl : 2 * l ≤ d) (γ : ℝ)
    (s y c : Fin l → Fin d → ℝ) (hcs : ∀ i : Fin l, c i ⬝ᵥ s i ≠ 0) :
    ∃ (Q : Matrix (Fin d) (Fin (2 * l)) ℝ)
      (R P_hat : Matrix (Fin (2 * l)) (Fin (2 * l)) ℝ)
      (lam_hat : Fin (2 * l) → ℝ)
      (P₂ : Matrix (Fin d) (Fin (d - 2 * l)) ℝ),
      let J := compactBOuterReindex γ s y c
      let K := compactBMiddleReindex γ s y c
      let P₁ := Q * P_hat
      let P := implicitEigenSquareP hl P₁ P₂
      let B := rankTwoBRec ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c
      IsUnit K ∧
        IsThinQR J Q R ∧
        IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat ∧
        IsOrthogonalCompletion P₁ P₂ ∧
        Pᵀ * P = 1 ∧
        P * Pᵀ = 1 ∧
        B = P * Matrix.diagonal (implicitEigenvalues hl γ lam_hat) * Pᵀ ∧
        B * P₁ = P₁ * Matrix.diagonal (fun i ↦ lam_hat i + 1 / γ) ∧
        B * P₂ = (1 / γ) • P₂ ∧
        (1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - P₁ * P₁ᵀ) ∧
        (1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - Q * Qᵀ) ∧
        (∀ σ : ℝ,
          (B + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ↔
            (∀ i : Fin (2 * l), 0 < lam_hat i + 1 / γ + σ) ∧ (2 * l < d → 0 < 1 / γ + σ)) := by
  have hB₀ : ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := isSymm_smul_one d (1 / γ)
  have hB_eq :
      rankTwoBRec ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c =
        compactBMatrix ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c :=
    rankTwoBRec_eq_compactBMatrix hB₀ s y c hcs
  have hK_unit : IsUnit (compactBMiddleReindex γ s y c) := by
    have hMid_unit :
        IsUnit (compactBMiddle ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c) :=
      (isUnit_compactBMiddle_iff _ s y c).mpr hcs
    rw [Matrix.isUnit_iff_isUnit_det] at hMid_unit ⊢
    rw [compactBMiddleReindex_def, Matrix.det_submatrix_equiv_self]
    exact hMid_unit
  obtain ⟨Q, R, P_hat, lam_hat, P₂, hQR, hEig, hComp, hPtP, hPPt, hB, hBP₁, hBP₂,
      hProj₁, hProjQ, hPos⟩ :=
    exists_compactBMatrix_eigendecomposition hl γ s y c
  refine ⟨Q, R, P_hat, lam_hat, P₂, hK_unit, hQR, hEig, hComp, hPtP, hPPt, ?_, ?_, ?_,
    hProj₁, hProjQ, ?_⟩
  · rwa [hB_eq]
  · rwa [hB_eq]
  · rwa [hB_eq]
  · intro σ
    rw [hB_eq]
    exact hPos σ

/-- Existence of a nonnegative trust-region shift `σ ≥ 0` making
`rankTwoBRec ((1 / γ) • 1) s y c + σ • 1` positive definite whenever `2 * l ≤ d` and
`c i ⬝ᵥ s i ≠ 0` for all `i : Fin l`. -/
theorem exists_nonneg_shift_posDef_rankTwoBRec {d l : ℕ} (hl : 2 * l ≤ d) (γ : ℝ)
    (s y c : Fin l → Fin d → ℝ) (hcs : ∀ i : Fin l, c i ⬝ᵥ s i ≠ 0) :
    ∃ σ : ℝ, 0 ≤ σ ∧
      (rankTwoBRec ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c +
        σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [rankTwoBRec_eq_compactBMatrix (isSymm_smul_one d (1 / γ)) s y c hcs]
  exact exists_nonneg_shift_posDef_compactBMatrix hl γ s y c

/-! ### Joint Intended-Domain Benchmark in Dimension `d = 4` with Memory `l = 2` -/

/-- Smooth strongly convex non-quadratic objective on `ℝ⁴` lifting `errataQuarticObj` on the first
two coordinates via `F(x) = errataQuarticObj(x₀, x₁) + x₂⁴ + x₃⁴ + x₂² + x₃²`. -/
def benchmarkQuarticObj4D (x : Fin 4 → ℝ) : ℝ :=
  errataQuarticObj ![x 0, x 1] + (x 2) ^ 4 + (x 3) ^ 4 + (x 2) ^ 2 + (x 3) ^ 2

/-- Definitional unfolding of `benchmarkQuarticObj4D`. -/
theorem benchmarkQuarticObj4D_def (x : Fin 4 → ℝ) :
    benchmarkQuarticObj4D x =
      errataQuarticObj ![x 0, x 1] + (x 2) ^ 4 + (x 3) ^ 4 + (x 2) ^ 2 + (x 3) ^ 2 := rfl

/-- Exact Euclidean gradient of `benchmarkQuarticObj4D` on `ℝ⁴`. -/
def benchmarkQuarticGrad4D (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![errataQuarticGrad ![x 0, x 1] 0,
    errataQuarticGrad ![x 0, x 1] 1,
    4 * (x 2) ^ 3 + 2 * x 2,
    4 * (x 3) ^ 3 + 2 * x 3]

/-- Definitional unfolding of `benchmarkQuarticGrad4D`. -/
theorem benchmarkQuarticGrad4D_def (x : Fin 4 → ℝ) :
    benchmarkQuarticGrad4D x =
      ![errataQuarticGrad ![x 0, x 1] 0,
        errataQuarticGrad ![x 0, x 1] 1,
        4 * (x 2) ^ 3 + 2 * x 2,
        4 * (x 3) ^ 3 + 2 * x 3] := rfl

/-- `benchmarkQuarticObj4D` is smooth (`C^∞`) on `Fin 4 → ℝ`. -/
theorem contDiff_benchmarkQuarticObj4D : ContDiff ℝ ⊤ benchmarkQuarticObj4D := by
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 0) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 1) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1
  have h2 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 2) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2
  have h3 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 3) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3
  have hpoly : benchmarkQuarticObj4D = fun x : Fin 4 → ℝ ↦
      ((x 0) ^ 4 + (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4 + (x 0) ^ 2 + (x 1) ^ 2) +
        (x 2) ^ 4 + (x 3) ^ 4 + (x 2) ^ 2 + (x 3) ^ 2 := by
    ext x
    simp [benchmarkQuarticObj4D_def, errataQuarticObj_def]
  rw [hpoly]
  exact ((((((((h0.pow 4).add ((h0.pow 2).mul (h1.pow 2))).add (h1.pow 4)).add
    (h0.pow 2)).add (h1.pow 2)).add (h2.pow 4)).add (h3.pow 4)).add (h2.pow 2)).add (h3.pow 2)

/-- Evaluating `fderiv ℝ benchmarkQuarticObj4D x` along `v` equals
`benchmarkQuarticGrad4D x ⬝ᵥ v`. -/
theorem fderiv_benchmarkQuarticObj4D (x v : Fin 4 → ℝ) :
    fderiv ℝ benchmarkQuarticObj4D x v = benchmarkQuarticGrad4D x ⬝ᵥ v := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  have hp : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ ↦ z i) (p i) x :=
    fun i ↦ (p i).hasFDerivAt
  have hraw :=
    ((((((((((hp 0).pow 4).add (((hp 0).pow 2).mul ((hp 1).pow 2))).add ((hp 1).pow 4)).add
      ((hp 0).pow 2)).add ((hp 1).pow 2)).add ((hp 2).pow 4)).add ((hp 3).pow 4)).add
      ((hp 2).pow 2)).add ((hp 3).pow 2))
  let gL : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    benchmarkQuarticGrad4D x 0 • p 0 + benchmarkQuarticGrad4D x 1 • p 1 +
      benchmarkQuarticGrad4D x 2 • p 2 + benchmarkQuarticGrad4D x 3 • p 3
  have hfd : HasFDerivAt benchmarkQuarticObj4D gL x := by
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp [benchmarkQuarticObj4D_def, errataQuarticObj_def]
    · ext w
      simp only [gL, add_apply, FunLike.coe_smul, Pi.smul_apply,
        p, ContinuousLinearMap.proj_apply, smul_eq_mul, benchmarkQuarticGrad4D_def,
        errataQuarticGrad_apply_zero, errataQuarticGrad_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change _ =
        (4 * x 0 ^ 3 + 2 * x 0 * x 1 ^ 2 + 2 * x 0) * w 0 +
          (2 * x 0 ^ 2 * x 1 + 4 * x 1 ^ 3 + 2 * x 1) * w 1 +
          (4 * x 2 ^ 3 + 2 * x 2) * w 2 +
          (4 * x 3 ^ 3 + 2 * x 3) * w 3
      ring
  rw [hfd.fderiv]
  simp [gL, p, dotProduct, Fin.sum_univ_four]

/-- `benchmarkQuarticObj4D` is strictly convex on `Set.univ : Set (Fin 4 → ℝ)`. -/
theorem strictConvexOn_benchmarkQuarticObj4D :
    StrictConvexOn ℝ Set.univ benchmarkQuarticObj4D := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hdot : 0 < (x - y) ⬝ᵥ (x - y) := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hsub
  have hterm : 0 < a * b * ((x - y) ⬝ᵥ (x - y)) := mul_pos (mul_pos ha hb) hdot
  have h01 := errataQuarticObj_strong_convex_le (x := ![x 0, x 1]) (y := ![y 0, y 1])
    ha.le hb.le hab
  have h2 := errataQuarticObj_strong_convex_le (x := ![x 2, 0]) (y := ![y 2, 0])
    ha.le hb.le hab
  have h3 := errataQuarticObj_strong_convex_le (x := ![x 3, 0]) (y := ![y 3, 0])
    ha.le hb.le hab
  have heq01 : a • (![x 0, x 1] : Fin 2 → ℝ) + b • ![y 0, y 1] =
      ![(a • x + b • y) 0, (a • x + b • y) 1] := by ext j; fin_cases j <;> simp
  have heq2 : a • (![x 2, 0] : Fin 2 → ℝ) + b • ![y 2, 0] = ![(a • x + b • y) 2, 0] := by
    ext j; fin_cases j <;> simp
  have heq3 : a • (![x 3, 0] : Fin 2 → ℝ) + b • ![y 3, 0] = ![(a • x + b • y) 3, 0] := by
    ext j; fin_cases j <;> simp
  rw [heq01] at h01
  rw [heq2] at h2
  rw [heq3] at h3
  have hval : ∀ z : Fin 4 → ℝ,
      benchmarkQuarticObj4D z =
        errataQuarticObj ![z 0, z 1] + errataQuarticObj ![z 2, 0] +
          errataQuarticObj ![z 3, 0] := fun z ↦ by
    simp only [benchmarkQuarticObj4D_def, errataQuarticObj_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hab_norm :
      a * b * ((![x 0, x 1] - ![y 0, y 1]) ⬝ᵥ (![x 0, x 1] - ![y 0, y 1])) +
        a * b * ((![x 2, 0] - ![y 2, 0]) ⬝ᵥ (![x 2, 0] - ![y 2, 0])) +
        a * b * ((![x 3, 0] - ![y 3, 0]) ⬝ᵥ (![x 3, 0] - ![y 3, 0])) =
        a * b * ((x - y) ⬝ᵥ (x - y)) := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hval (a • x + b • y), hval x, hval y]
  simp only [smul_eq_mul]
  linarith

/-- Concrete four-dimensional iterate sequence exercising both the growing (`k = 2`) and sliding
(`k = 3`, `l = 2`) windows on `benchmarkQuarticObj4D`. -/
def benchmarkTraj4D : ℕ → Fin 4 → ℝ
  | 0 => ![-1, 0, 0, 0]
  | 1 => ![0, 0, 0, 0]
  | 2 => ![1, 0, 1, 0]
  | _ + 3 => ![1, 1, 1, 1]

/-- Definitional unfolding of `benchmarkTraj4D`. -/
theorem benchmarkTraj4D_def (n : ℕ) :
    benchmarkTraj4D n =
      match n with
      | 0 => ![-1, 0, 0, 0]
      | 1 => ![0, 0, 0, 0]
      | 2 => ![1, 0, 1, 0]
      | _ + 3 => ![1, 1, 1, 1] := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl

/-- **Joint Intended-Domain Non-Vacuity Benchmark (`d = 4`, `l = 2`, `2 * l ≤ d`)**: on a single
trajectory generated from exact gradients of the smooth strongly convex non-quadratic objective
`benchmarkQuarticObj4D` on `ℝ⁴` with memory `l = 2` at step `k = 3`, simultaneously witnesses:
1. Non-symmetry `¬ (gramMatrix s y).IsSymm`, strict adaptive scaling `0 < γ`, strict curvature
   `0 < s i ⬝ᵥ y i`, and non-vanishing vectors `y i ≠ 0`, `c i ≠ 0`;
2. Nonsingularity of `compactHMiddle`, `greenstadtMiddle`, and `compactBMiddle`, together with
   simultaneous validity of the general inverse-Hessian compact formula, the decoupled `3l × 3l`
   formula, the positive-definite Byrd–Nocedal–Schnabel compact inverse-BFGS formula and its
   two-loop equivalence, Greenstadt's compact formula and exact secant equation, and the
   duality-consistent direct-Hessian and PSB compact formulas;
3. Existence of the thin-QR implicit orthogonal eigendecomposition on
   `rankTwoBRec ((1 / γ) • 1) s y c`; and
4. Exact agreement of `colUpdateSlide` and `prodUpdateSlide` with the active `l = 2` window Gram
   and upper-triangular factors. -/
theorem exists_intended_domain_compact_representations_benchmark :
    let s_seq : ℕ → Fin 4 → ℝ := fun n ↦ benchmarkTraj4D (n + 1) - benchmarkTraj4D n
    let y_seq : ℕ → Fin 4 → ℝ := fun n ↦
      benchmarkQuarticGrad4D (benchmarkTraj4D (n + 1)) -
        benchmarkQuarticGrad4D (benchmarkTraj4D n)
    let s : Fin 2 → Fin 4 → ℝ := lmWindowSlice 2 3 s_seq
    let y : Fin 2 → Fin 4 → ℝ := lmWindowSlice 2 3 y_seq
    let v : Fin 2 → Fin 4 → ℝ := ![![1, 0, 2, 0], ![0, 2, 0, 1]]
    let c : Fin 2 → Fin 4 → ℝ := s
    let γ : ℝ := Optimization.lbfgsScaleGamma (newestFirstPairs s y)
    let H₀ : Matrix (Fin 4) (Fin 4) ℝ := γ • 1
    let B₀ : Matrix (Fin 4) (Fin 4) ℝ := (1 / γ) • 1
    let S_prev : Matrix (Fin 4) (Fin 2) ℝ := colMatrix (lmWindowSlice 2 2 s_seq)
    let Y_prev : Matrix (Fin 4) (Fin 2) ℝ := colMatrix (lmWindowSlice 2 2 y_seq)
    ContDiff ℝ ⊤ benchmarkQuarticObj4D ∧
      StrictConvexOn ℝ Set.univ benchmarkQuarticObj4D ∧
      ¬ (gramMatrix s y).IsSymm ∧
      0 < γ ∧
      (∀ i : Fin 2, 0 < s i ⬝ᵥ y i) ∧
      (∀ i : Fin 2, 0 < v i ⬝ᵥ y i) ∧
      (∀ i : Fin 2, y i ≠ 0) ∧
      (∀ i : Fin 2, c i ≠ 0) ∧
      IsUnit (compactHMiddle H₀ s y v) ∧
      IsUnit (greenstadtMiddle γ s y) ∧
      IsUnit (compactBMiddle B₀ s y c) ∧
      rankTwoHRec H₀ s y v = compactHMatrix H₀ s y v ∧
      compactHMatrix H₀ s y v = decoupledHMatrix H₀ s y v ∧
      invBFGSRec H₀ s y = compactIBFGSMatrix H₀ s y ∧
      (compactIBFGSMatrix H₀ s y).PosDef ∧
      (∀ q : Fin 4 → ℝ,
        compactIBFGSMatrix H₀ s y *ᵥ q = Optimization.lbfgsTwoLoop H₀ (newestFirstPairs s y) q) ∧
      rankTwoHRec H₀ s y y = greenstadtCompactMatrix γ s y ∧
      greenstadtCompactMatrix γ s y *ᵥ y (Fin.last 1) = s (Fin.last 1) ∧
      rankTwoBRec B₀ s y c = compactBMatrix B₀ s y c ∧
      compactBMatrix B₀ s y c = psbRec B₀ s y ∧
      (∃ (Q : Matrix (Fin 4) (Fin 4) ℝ) (R P_hat : Matrix (Fin 4) (Fin 4) ℝ)
          (lam_hat : Fin 4 → ℝ) (P₂ : Matrix (Fin 4) (Fin 0) ℝ),
        let P₁ := Q * P_hat
        let P := implicitEigenSquareP (by decide : 2 * 2 ≤ 4) P₁ P₂
        IsThinQR (compactBOuterReindex γ s y c) Q R ∧
          IsSmallSymmEigen (R * (compactBMiddleReindex γ s y c)⁻¹ * Rᵀ) P_hat lam_hat ∧
          IsOrthogonalCompletion P₁ P₂ ∧
          rankTwoBRec B₀ s y c =
            P * Matrix.diagonal (implicitEigenvalues (by decide : 2 * 2 ≤ 4) γ lam_hat) * Pᵀ) ∧
      colUpdateSlide S_prev (s_seq 2) = colMatrix s ∧
      colUpdateSlide Y_prev (y_seq 2) = colMatrix y ∧
      prodUpdateSlide (S_prevᵀ * Y_prev) S_prev Y_prev (s_seq 2) (y_seq 2) = gramMatrix s y ∧
      prodUpdateSlide (upperPart (S_prevᵀ * Y_prev)) S_prev 0 (s_seq 2) (y_seq 2) =
        gramUpper s y := by
  intro s_seq y_seq s y v c γ H₀ B₀ S_prev Y_prev
  have hs0 : s 0 = ![1, 0, 1, 0] := by
    ext j; fin_cases j <;> norm_num [s, s_seq, lmWindowSlice_def, benchmarkTraj4D]
  have hs1 : s 1 = ![0, 1, 0, 1] := by
    ext j; fin_cases j <;> norm_num [s, s_seq, lmWindowSlice_def, benchmarkTraj4D]
  have hy0 : y 0 = ![6, 0, 6, 0] := by
    ext j
    fin_cases j <;>
      norm_num [y, y_seq, lmWindowSlice_def, benchmarkTraj4D, benchmarkQuarticGrad4D_def,
        errataQuarticGrad_def]
  have hy1 : y 1 = ![2, 8, 0, 6] := by
    ext j
    fin_cases j <;>
      norm_num [y, y_seq, lmWindowSlice_def, benchmarkTraj4D, benchmarkQuarticGrad4D_def,
        errataQuarticGrad_def]
  have hgram_not_symm : ¬ (gramMatrix s y).IsSymm := by
    intro hsym
    have h01 := hsym.apply 0 1
    rw [gramMatrix_apply, gramMatrix_apply, hs0, hs1, hy0, hy1] at h01
    norm_num [dotProduct, Fin.sum_univ_four] at h01
  have hcurv : ∀ i : Fin 2, 0 < s i ⬝ᵥ y i := by
    intro i; fin_cases i
    · change 0 < s 0 ⬝ᵥ y 0; rw [hs0, hy0]; norm_num [dotProduct, Fin.sum_univ_four]
    · change 0 < s 1 ⬝ᵥ y 1; rw [hs1, hy1]; norm_num [dotProduct, Fin.sum_univ_four]
  have hvcurv : ∀ i : Fin 2, 0 < v i ⬝ᵥ y i := by
    intro i; fin_cases i
    · change 0 < v 0 ⬝ᵥ y 0; rw [hy0]; norm_num [v, dotProduct, Fin.sum_univ_four]
    · change 0 < v 1 ⬝ᵥ y 1; rw [hy1]; norm_num [v, dotProduct, Fin.sum_univ_four]
  have hy_ne : ∀ i : Fin 2, y i ≠ 0 := fun i h0 ↦ by
    have h := hcurv i; rw [h0, dotProduct_zero] at h; exact lt_irrefl 0 h
  have hc_ne : ∀ i : Fin 2, c i ≠ 0 := fun i h0 ↦ by
    have h := hcurv i; change s i = 0 at h0; rw [h0, zero_dotProduct] at h; exact lt_irrefl 0 h
  have hcs_ne : ∀ i : Fin 2, c i ⬝ᵥ s i ≠ 0 := fun i ↦
    (dotProduct_self_ne_zero_iff (s i)).mpr (hc_ne i)
  have hγ_pos : 0 < γ := lbfgsScaleGamma_newestFirstPairs_pos hcurv
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hH₀_symm : H₀.IsSymm := isSymm_smul_one 4 γ
  have hH₀_pd : H₀.PosDef := (Matrix.PosDef.one (n := Fin 4) (R := ℝ)).smul hγ_pos
  have hB₀_symm : B₀.IsSymm := isSymm_smul_one 4 (1 / γ)
  have hvy_ne : ∀ i : Fin 2, v i ⬝ᵥ y i ≠ 0 := fun i ↦ (hvcurv i).ne'
  have hsy_ne : ∀ i : Fin 2, s i ⬝ᵥ y i ≠ 0 := fun i ↦ (hcurv i).ne'
  obtain ⟨Q, R, P_hat, lam_hat, P₂, _, hQR, hEig, hComp, _, _, hBeig, _, _, _, _, _⟩ :=
    exists_rankTwoBRec_eigendecomposition (by decide : 2 * 2 ≤ 4) γ s y c hcs_ne
  have hSlideS : colUpdateSlide S_prev (s_seq 2) = colMatrix s := by
    rw [colUpdateSlide_colMatrix]; refine colMatrix_ext_iff.mpr ?_; ext i p; fin_cases i <;> rfl
  have hSlideY : colUpdateSlide Y_prev (y_seq 2) = colMatrix y := by
    rw [colUpdateSlide_colMatrix]; refine colMatrix_ext_iff.mpr ?_; ext i p; fin_cases i <;> rfl
  have hSlideGram :
      prodUpdateSlide (S_prevᵀ * Y_prev) S_prev Y_prev (s_seq 2) (y_seq 2) = gramMatrix s y := by
    rw [prodUpdateSlide_eq_mul, hSlideS, hSlideY, gramMatrix_def]
  have hSlideUpper :
      prodUpdateSlide (upperPart (S_prevᵀ * Y_prev)) S_prev 0 (s_seq 2) (y_seq 2) =
        gramUpper s y := by
    rw [prodUpdateSlide_upperPart_mul, hSlideS, hSlideY, gramUpper_def, gramMatrix_def]
  exact ⟨contDiff_benchmarkQuarticObj4D, strictConvexOn_benchmarkQuarticObj4D, hgram_not_symm,
    hγ_pos, hcurv, hvcurv, hy_ne, hc_ne,
    (isUnit_compactHMiddle_iff H₀ s y v).mpr hvy_ne,
    (isUnit_greenstadtMiddle_iff γ s y).mpr ⟨hγ_ne, hy_ne⟩,
    (isUnit_compactBMiddle_iff B₀ s y c).mpr hcs_ne,
    rankTwoHRec_eq_compactHMatrix hH₀_symm s y v hvy_ne,
    (decoupledHMatrix_eq_compactHMatrix hH₀_symm s y v hvy_ne).symm,
    invBFGSRec_eq_compactIBFGSMatrix hH₀_symm s y hsy_ne,
    posDef_compactIBFGSMatrix hH₀_pd s y hcurv,
    compactIBFGSMatrix_mulVec_eq_lbfgsTwoLoop hH₀_symm s y hsy_ne,
    rankTwoHRec_greenstadt_eq_greenstadtCompactMatrix hγ_ne s y hy_ne,
    greenstadtCompactMatrix_mulVec_last_secant hγ_ne s y hy_ne,
    rankTwoBRec_eq_compactBMatrix hB₀_symm s y c hcs_ne,
    (psbRec_eq_compactBMatrix hB₀_symm s y hc_ne).symm,
    ⟨Q, R, P_hat, lam_hat, P₂, hQR, hEig, hComp, hBeig⟩,
    hSlideS, hSlideY, hSlideGram, hSlideUpper⟩

end Papers.arxiv_2403_12206
