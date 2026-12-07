module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ramadan, Mihai Anitescu,
   "Dampening parameter distributional shifts under robust control and gain scheduling",
   arXiv:2411.16566 (v2), https://arxiv.org/abs/2411.16566. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Matrix.Order

/-!
# State-Input Covariance, Schur Epigraph LMI, and Jeffreys Divergence Regularization

This module formalizes the state-input covariance parametrization, partitioned matrix inverse,
Schur complement epigraph LMI, and Jeffreys divergence regularization theory from Section 4.1
of Ramadan and Anitescu, *Dampening parameter distributional shifts under robust control and
gain scheduling* (`arXiv:2411.16566v2`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.16566».designCov`,
  `Papers.«arxiv-2411.16566».isSymm_designCov`,
  `Papers.«arxiv-2411.16566».posDef_designCov`: steady-state closed-loop state-input covariance
  `\Gamma_{des}`, its symmetry, and its positive definiteness for `\Sigma \succ 0` and `V \succ 0`.
* `Papers.«arxiv-2411.16566».designCovInvFormula`,
  `Papers.«arxiv-2411.16566».designCov_mul_invFormula`,
  `Papers.«arxiv-2411.16566».inv_designCov_eq`: explicit block inverse of `\Gamma_{des}`.
* `Papers.«arxiv-2411.16566».noiseBlock`,
  `Papers.«arxiv-2411.16566».stateInputCol`,
  `Papers.«arxiv-2411.16566».designCov_eq_factor_add_noiseBlock`,
  `Papers.«arxiv-2411.16566».designCovEpigraphLMI`,
  `Papers.«arxiv-2411.16566».posSemidef_designCovEpigraphLMI_iff`: rank-factorization identity
  under `L = K \Sigma` and Schur complement LMI equivalence for `\Gamma_{des} \preceq Z_1`.
* `Papers.«arxiv-2411.16566».jeffreysReg`,
  `Papers.«arxiv-2411.16566».jeffreysReg_eq_toReal_jeffreysDiv`,
  `Papers.«arxiv-2411.16566».jeffreysReg_self`,
  `Papers.«arxiv-2411.16566».jeffreysReg_ge_self`,
  `Papers.«arxiv-2411.16566».jeffreysReg_eq_self_iff`,
  `Papers.«arxiv-2411.16566».posDef_convexComb`,
  `Papers.«arxiv-2411.16566».convexOn_jeffreysReg`: Jeffreys divergence regularization `F`,
  connection to `InformationTheory.jeffreysDiv` between zero-mean multivariate Gaussians,
  global optimality and uniqueness at `\Gamma_{des} = \Gamma_{data}`, and convexity on `S_{++}^m`.
* `Papers.«arxiv-2411.16566».trace_gammaData_mul_inv_designCov_eq`: block-trace decomposition of
  `\mathrm{tr}(\Gamma_{data} \Gamma_{des}^{-1})` used for the data-conforming LMI relaxation.

## Source correspondence

* `\eqref{eq:design covariance}` in `main.tex`:
  `designCov`, `isSymm_designCov`, `posDef_designCov`.
* Partitioned inverse display in Section 4.1 of `main.tex`:
  `designCovInvFormula`, `designCov_mul_invFormula`, `inv_designCov_eq`.
* `\eqref{eq:Z_1 LMI}` in `main.tex`:
  `noiseBlock`, `stateInputCol`, `designCov_eq_factor_add_noiseBlock`, `designCovEpigraphLMI`,
  `posSemidef_designCovEpigraphLMI_iff`.
* `\eqref{eq:F}` and `\eqref{eq:state-input-data-conforming Robust LQR problem}` in
  `main.tex`: `jeffreysReg`, `jeffreysReg_eq_toReal_jeffreysDiv`,
  `jeffreysReg_self`, `jeffreysReg_ge_self`, `jeffreysReg_eq_self_iff`, `posDef_convexComb`,
  `convexOn_jeffreysReg`, `trace_gammaData_mul_inv_designCov_eq`.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2411_16566

/-! ### 1. Design State-Input Covariance, Partitioned Inverse, and Schur Epigraph LMI -/

section DesignCovariance

/-- Steady-state closed-loop state-input covariance matrix
`[S, S * Kᵀ; K * S, K * S * Kᵀ + V]` under `u_k = K x_k + v_k`. -/
def designCov {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) :
    Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ :=
  Matrix.fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + V)

/-- Definitional unfolding of `designCov`. -/
theorem designCov_def {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) :
    designCov S K V = Matrix.fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + V) := rfl

@[simp, grind =]
theorem designCov_apply_inl_inl {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) (i j : Fin rx) :
    designCov S K V (Sum.inl i) (Sum.inl j) = S i j := rfl

@[simp, grind =]
theorem designCov_apply_inl_inr {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i : Fin rx) (j : Fin ru) :
    designCov S K V (Sum.inl i) (Sum.inr j) = (S * Kᵀ) i j := rfl

@[simp, grind =]
theorem designCov_apply_inr_inl {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i : Fin ru) (j : Fin rx) :
    designCov S K V (Sum.inr i) (Sum.inl j) = (K * S) i j := rfl

@[simp, grind =]
theorem designCov_apply_inr_inr {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) (i j : Fin ru) :
    designCov S K V (Sum.inr i) (Sum.inr j) = (K * S * Kᵀ) i j + V i j := rfl

/-- The design state-input covariance `designCov S K V` is symmetric whenever `S` and `V` are
symmetric. -/
theorem isSymm_designCov {rx ru : ℕ} {S : Matrix (Fin rx) (Fin rx) ℝ}
    (K : Matrix (Fin ru) (Fin rx) ℝ) {V : Matrix (Fin ru) (Fin ru) ℝ}
    (hS : S.IsSymm) (hV : V.IsSymm) :
    (designCov S K V).IsSymm := by
  rw [designCov, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
  refine ⟨hS.eq, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hS.eq]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq]
  · rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS.eq, hV.eq, Matrix.mul_assoc]

private theorem dotProduct_mulVec_designCov {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (x : Fin rx → ℝ) (y : Fin ru → ℝ) :
    Sum.elim x y ⬝ᵥ (designCov S K V *ᵥ Sum.elim x y) =
      (x + Kᵀ *ᵥ y) ⬝ᵥ (S *ᵥ (x + Kᵀ *ᵥ y)) + y ⬝ᵥ (V *ᵥ y) := by
  have hdot : ∀ (a₁ a₂ : Fin rx → ℝ) (b₁ b₂ : Fin ru → ℝ),
      Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
    intro a₁ a₂ b₁ b₂
    simp [dotProduct, Fintype.sum_sum_type]
  rw [designCov, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hdot]
  simp only [Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add, add_dotProduct,
    ← Matrix.mulVec_mulVec]
  have hyK : ∀ w : Fin rx → ℝ, y ⬝ᵥ (K *ᵥ w) = (Kᵀ *ᵥ y) ⬝ᵥ w := by
    intro w
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hyK (S *ᵥ x), hyK (S *ᵥ (Kᵀ *ᵥ y))]
  ring

/-- The design state-input covariance `designCov S K V` is positive definite whenever `S` and `V`
are positive definite. -/
theorem posDef_designCov {rx ru : ℕ} {S : Matrix (Fin rx) (Fin rx) ℝ}
    (K : Matrix (Fin ru) (Fin rx) ℝ) {V : Matrix (Fin ru) (Fin ru) ℝ}
    (hS : S.PosDef) (hV : V.PosDef) :
    (designCov S K V).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_designCov K hS.isHermitian.isSymm
      hV.isHermitian.isSymm)) fun z hz ↦ ?_
  have hz_eq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
  rw [hz_eq, star_trivial, dotProduct_mulVec_designCov]
  set x : Fin rx → ℝ := z ∘ Sum.inl
  set y : Fin ru → ℝ := z ∘ Sum.inr
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro hx0
      apply hz
      rw [hz_eq, hx0, hy]
      ext i
      rcases i with i | i <;> rfl
    have hxy : x + Kᵀ *ᵥ y ≠ 0 := by simpa [hy] using hx
    have h1 : 0 < (x + Kᵀ *ᵥ y) ⬝ᵥ (S *ᵥ (x + Kᵀ *ᵥ y)) := by
      simpa using hS.dotProduct_mulVec_pos hxy
    simpa [hy] using h1
  · have h1 : 0 ≤ (x + Kᵀ *ᵥ y) ⬝ᵥ (S *ᵥ (x + Kᵀ *ᵥ y)) := by
      simpa using hS.posSemidef.dotProduct_mulVec_nonneg (x + Kᵀ *ᵥ y)
    have h2 : 0 < y ⬝ᵥ (V *ᵥ y) := by
      simpa using hV.dotProduct_mulVec_pos hy
    exact add_pos_of_nonneg_of_pos h1 h2

/-- Explicit partitioned inverse formula for `designCov S K V`. -/
noncomputable def designCovInvFormula {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) :
    Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ :=
  Matrix.fromBlocks (S⁻¹ + Kᵀ * V⁻¹ * K) (-(Kᵀ * V⁻¹)) (-(V⁻¹ * K)) V⁻¹

/-- Definitional unfolding of `designCovInvFormula`. -/
theorem designCovInvFormula_def {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) :
    designCovInvFormula S K V =
      Matrix.fromBlocks (S⁻¹ + Kᵀ * V⁻¹ * K) (-(Kᵀ * V⁻¹)) (-(V⁻¹ * K)) V⁻¹ := rfl

@[simp, grind =]
theorem designCovInvFormula_apply_inl_inl {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) (i j : Fin rx) :
    designCovInvFormula S K V (Sum.inl i) (Sum.inl j) =
      S⁻¹ i j + (Kᵀ * V⁻¹ * K) i j := rfl

@[simp, grind =]
theorem designCovInvFormula_apply_inl_inr {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i : Fin rx) (j : Fin ru) :
    designCovInvFormula S K V (Sum.inl i) (Sum.inr j) = -((Kᵀ * V⁻¹) i j) := rfl

@[simp, grind =]
theorem designCovInvFormula_apply_inr_inl {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i : Fin ru) (j : Fin rx) :
    designCovInvFormula S K V (Sum.inr i) (Sum.inl j) = -((V⁻¹ * K) i j) := rfl

@[simp, grind =]
theorem designCovInvFormula_apply_inr_inr {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ) (i j : Fin ru) :
    designCovInvFormula S K V (Sum.inr i) (Sum.inr j) = V⁻¹ i j := rfl

/-- Right-inverse verification `designCov S K V * designCovInvFormula S K V = 1` for `S, V ≻ 0`. -/
theorem designCov_mul_invFormula {rx ru : ℕ} {S : Matrix (Fin rx) (Fin rx) ℝ}
    (K : Matrix (Fin ru) (Fin rx) ℝ) {V : Matrix (Fin ru) (Fin ru) ℝ}
    (hS : S.PosDef) (hV : V.PosDef) :
    designCov S K V * designCovInvFormula S K V = 1 := by
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ (IsUnit.mk0 S.det hS.det_pos.ne')
  have hV_inv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ (IsUnit.mk0 V.det hV.det_pos.ne')
  rw [designCov, designCovInvFormula, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_add, hS_inv, Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
    abel
  · rw [Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel]
  · rw [Matrix.mul_add, Matrix.mul_assoc K S S⁻¹, hS_inv, Matrix.mul_one, Matrix.add_mul,
      Matrix.mul_neg, Matrix.mul_neg V (V⁻¹ * K), ← Matrix.mul_assoc V V⁻¹ K, hV_inv,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    abel
  · rw [Matrix.mul_neg, Matrix.add_mul, hV_inv]
    simp only [Matrix.mul_assoc]
    abel

/-- Exact partitioned matrix inverse `(designCov S K V)⁻¹ = designCovInvFormula S K V` for
`S, V ≻ 0`. -/
theorem inv_designCov_eq {rx ru : ℕ} {S : Matrix (Fin rx) (Fin rx) ℝ}
    (K : Matrix (Fin ru) (Fin rx) ℝ) {V : Matrix (Fin ru) (Fin ru) ℝ}
    (hS : S.PosDef) (hV : V.PosDef) :
    (designCov S K V)⁻¹ = designCovInvFormula S K V := by
  have hmul : designCov S K V * designCovInvFormula S K V = 1 :=
    designCov_mul_invFormula K hS hV
  have hdet : IsUnit (designCov S K V).det :=
    IsUnit.mk0 _ (posDef_designCov K hS hV).det_pos.ne'
  calc
    (designCov S K V)⁻¹
      = (designCov S K V)⁻¹ * 1 := (mul_one _).symm
    _ = (designCov S K V)⁻¹ * (designCov S K V * designCovInvFormula S K V) := by rw [hmul]
    _ = ((designCov S K V)⁻¹ * designCov S K V) * designCovInvFormula S K V :=
        (Matrix.mul_assoc _ _ _).symm
    _ = 1 * designCovInvFormula S K V := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = designCovInvFormula S K V := one_mul _

/-- Block-diagonal exploration noise covariance `\mathrm{block\text{-}diag}(0, V)`. -/
def noiseBlock {ru : ℕ} (rx : ℕ) (V : Matrix (Fin ru) (Fin ru) ℝ) :
    Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ :=
  Matrix.fromBlocks 0 0 0 V

/-- Definitional unfolding of `noiseBlock`. -/
theorem noiseBlock_def {ru : ℕ} (rx : ℕ) (V : Matrix (Fin ru) (Fin ru) ℝ) :
    noiseBlock rx V = Matrix.fromBlocks 0 0 0 V := rfl

@[simp, grind =]
theorem noiseBlock_apply_inl_inl {ru : ℕ} (rx : ℕ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i j : Fin rx) :
    noiseBlock rx V (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem noiseBlock_apply_inl_inr {ru : ℕ} (rx : ℕ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i : Fin rx) (j : Fin ru) :
    noiseBlock rx V (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem noiseBlock_apply_inr_inl {ru : ℕ} (rx : ℕ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i : Fin ru) (j : Fin rx) :
    noiseBlock rx V (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem noiseBlock_apply_inr_inr {ru : ℕ} (rx : ℕ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (i j : Fin ru) :
    noiseBlock rx V (Sum.inr i) (Sum.inr j) = V i j := rfl

private theorem isSymm_noiseBlock {ru : ℕ} (rx : ℕ) {V : Matrix (Fin ru) (Fin ru) ℝ}
    (hV : V.IsSymm) : (noiseBlock rx V).IsSymm := by
  simp only [noiseBlock, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hV.eq]

/-- Stacked block column `[S; L]` under the change of variables `L = K * S`. -/
def stateInputCol {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) :
    Matrix (Fin rx ⊕ Fin ru) (Fin rx) ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ S i j) (fun i j ↦ L i j))

/-- Definitional unfolding of `stateInputCol`. -/
theorem stateInputCol_def {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) :
    stateInputCol S L = Matrix.of (Sum.elim (fun i j ↦ S i j) (fun i j ↦ L i j)) := rfl

@[simp, grind =]
theorem stateInputCol_apply_inl {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) (i j : Fin rx) :
    stateInputCol S L (Sum.inl i) j = S i j := rfl

@[simp, grind =]
theorem stateInputCol_apply_inr {rx ru : ℕ} (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) (i : Fin ru) (j : Fin rx) :
    stateInputCol S L (Sum.inr i) j = L i j := rfl

private theorem stateInputCol_mul_mul_transpose {rx ru : ℕ}
    (S : Matrix (Fin rx) (Fin rx) ℝ) (L : Matrix (Fin ru) (Fin rx) ℝ)
    (M : Matrix (Fin rx) (Fin rx) ℝ) :
    stateInputCol S L * M * (stateInputCol S L)ᵀ =
      Matrix.fromBlocks (S * M * Sᵀ) (S * M * Lᵀ) (L * M * Sᵀ) (L * M * Lᵀ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_apply]

/-- Rank factorization of `designCov S K V` under the change of variables `K = L * S⁻¹`. -/
theorem designCov_eq_factor_add_noiseBlock {rx ru : ℕ} {S : Matrix (Fin rx) (Fin rx) ℝ}
    (hS : S.PosDef) (K L : Matrix (Fin ru) (Fin rx) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) (hK : K = L * S⁻¹) :
    designCov S K V =
      stateInputCol S L * S⁻¹ * (stateInputCol S L)ᵀ + noiseBlock rx V := by
  have hS_symm : Sᵀ = S := hS.isHermitian.eq
  have hS_inv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.eq
  have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ (IsUnit.mk0 S.det hS.det_pos.ne')
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ (IsUnit.mk0 S.det hS.det_pos.ne')
  rw [stateInputCol_mul_mul_transpose, noiseBlock, Matrix.fromBlocks_add, designCov, hK,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hS_mul, Matrix.one_mul, hS_symm, add_zero]
  · rw [Matrix.transpose_mul, hS_inv_symm, ← Matrix.mul_assoc, hS_mul, Matrix.one_mul, add_zero]
  · rw [hS_symm, add_zero]
  · rw [Matrix.transpose_mul, hS_inv_symm, Matrix.mul_assoc L S⁻¹ S, hS_inv_mul,
      Matrix.mul_one, ← Matrix.mul_assoc]

/-- Epigraph LMI block matrix for `designCov S (L * S⁻¹) V ≤ Z₁`. -/
def designCovEpigraphLMI {rx ru : ℕ}
    (Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ)
    (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) :
    Matrix ((Fin rx ⊕ Fin ru) ⊕ Fin rx) ((Fin rx ⊕ Fin ru) ⊕ Fin rx) ℝ :=
  Matrix.fromBlocks (Z₁ - noiseBlock rx V) (stateInputCol S L) (stateInputCol S L)ᵀ S

/-- Definitional unfolding of `designCovEpigraphLMI`. -/
theorem designCovEpigraphLMI_def {rx ru : ℕ}
    (Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ)
    (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) :
    designCovEpigraphLMI Z₁ V S L =
      Matrix.fromBlocks (Z₁ - noiseBlock rx V) (stateInputCol S L) (stateInputCol S L)ᵀ S :=
  rfl

@[simp, grind =]
theorem designCovEpigraphLMI_apply_inl_inl {rx ru : ℕ}
    (Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ)
    (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) (i j : Fin rx ⊕ Fin ru) :
    designCovEpigraphLMI Z₁ V S L (Sum.inl i) (Sum.inl j) =
      Z₁ i j - noiseBlock rx V i j := rfl

@[simp, grind =]
theorem designCovEpigraphLMI_apply_inl_inr {rx ru : ℕ}
    (Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ)
    (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) (i : Fin rx ⊕ Fin ru) (j : Fin rx) :
    designCovEpigraphLMI Z₁ V S L (Sum.inl i) (Sum.inr j) = stateInputCol S L i j := rfl

@[simp, grind =]
theorem designCovEpigraphLMI_apply_inr_inl {rx ru : ℕ}
    (Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ)
    (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) (i : Fin rx) (j : Fin rx ⊕ Fin ru) :
    designCovEpigraphLMI Z₁ V S L (Sum.inr i) (Sum.inl j) = stateInputCol S L j i := rfl

@[simp, grind =]
theorem designCovEpigraphLMI_apply_inr_inr {rx ru : ℕ}
    (Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ)
    (S : Matrix (Fin rx) (Fin rx) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) (i j : Fin rx) :
    designCovEpigraphLMI Z₁ V S L (Sum.inr i) (Sum.inr j) = S i j := rfl

/-- Schur complement equivalence between the epigraph LMI `designCovEpigraphLMI Z₁ V S L ⪰ 0`
and the Loewner bound `designCov S (L * S⁻¹) V ≤ Z₁`. -/
theorem posSemidef_designCovEpigraphLMI_iff {rx ru : ℕ}
    {Z₁ : Matrix (Fin rx ⊕ Fin ru) (Fin rx ⊕ Fin ru) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ}
    {S : Matrix (Fin rx) (Fin rx) ℝ}
    (L : Matrix (Fin ru) (Fin rx) ℝ)
    (hS : S.PosDef) (hV : V.IsSymm) (hZ₁ : Z₁.IsSymm) :
    (designCovEpigraphLMI Z₁ V S L).PosSemidef ↔ designCov S (L * S⁻¹) V ≤ Z₁ := by
  let _ := hS.isUnit.invertible
  have hB : (stateInputCol S L)ᴴ = (stateInputCol S L)ᵀ := rfl
  have hsub : Z₁ - noiseBlock rx V - stateInputCol S L * S⁻¹ * (stateInputCol S L)ᵀ =
      Z₁ - designCov S (L * S⁻¹) V := by
    rw [designCov_eq_factor_add_noiseBlock hS (L * S⁻¹) L V rfl, sub_sub,
      add_comm (noiseBlock rx V) _]
  have hHerm_lhs : (designCovEpigraphLMI Z₁ V S L).IsHermitian := by
    rw [designCovEpigraphLMI, ← hB, Matrix.isHermitian_fromBlocks_iff]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hZ₁.sub (isSymm_noiseBlock rx hV)),
      rfl, (conjTranspose_conjTranspose _).symm, hS.isHermitian⟩
  have hHerm_rhs : (Z₁ - designCov S (L * S⁻¹) V).IsHermitian := by
    rw [← hsub]
    refine Matrix.isHermitian_iff_isSymm.mpr ((hZ₁.sub (isSymm_noiseBlock rx hV)).sub ?_)
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm_lhs, and_iff_right hHerm_rhs]
  constructor
  · intro h x
    have hx := h (Sum.elim x (-((S⁻¹ * (stateInputCol S L)ᴴ) *ᵥ x)))
    rw [designCovEpigraphLMI, ← hB, star_trivial, dotProduct_mulVec] at hx
    have hschur := Matrix.schur_complement_eq₂₂ (Z₁ - noiseBlock rx V) (stateInputCol S L)
      x (-((S⁻¹ * (stateInputCol S L)ᴴ) *ᵥ x)) hS.isHermitian
    simp only [star_trivial] at hschur
    rw [hschur, add_neg_cancel, dotProduct_zero, zero_add, ← dotProduct_mulVec, hB, hsub] at hx
    simpa using hx
  · intro h z
    rw [← Sum.elim_comp_inl_inr z, designCovEpigraphLMI, ← hB, star_trivial, dotProduct_mulVec]
    have hschur := Matrix.schur_complement_eq₂₂ (Z₁ - noiseBlock rx V) (stateInputCol S L)
      (z ∘ Sum.inl) (z ∘ Sum.inr) hS.isHermitian
    simp only [star_trivial] at hschur
    rw [hschur, ← dotProduct_mulVec, ← dotProduct_mulVec, hB, hsub]
    have h1 : 0 ≤ ((S⁻¹ * (stateInputCol S L)ᵀ) *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr) ⬝ᵥ
        (S *ᵥ ((S⁻¹ * (stateInputCol S L)ᵀ) *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr)) := by
      rw [← star_trivial ((S⁻¹ * (stateInputCol S L)ᵀ) *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr)]
      exact hS.posSemidef.dotProduct_mulVec_nonneg _
    have h2 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ ((Z₁ - designCov S (L * S⁻¹) V) *ᵥ (z ∘ Sum.inl)) := by
      rw [← star_trivial (z ∘ Sum.inl)]
      exact h (z ∘ Sum.inl)
    exact add_nonneg h1 h2

end DesignCovariance

/-! ### 2. Jeffreys Divergence Regularization `F(Γ_des)` -/

section JeffreysRegularization

/-- Jeffreys divergence regularization objective
`F(Γ_des) = \mathrm{tr}(Γ_{data}^{-1} Γ_{des} + Γ_{data} Γ_{des}^{-1})`. -/
noncomputable def jeffreysReg {m : ℕ} (Γ_data Γ_des : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (Γ_data⁻¹ * Γ_des + Γ_data * Γ_des⁻¹).trace

/-- Definitional unfolding of `jeffreysReg`. -/
theorem jeffreysReg_def {m : ℕ} (Γ_data Γ_des : Matrix (Fin m) (Fin m) ℝ) :
    jeffreysReg Γ_data Γ_des = (Γ_data⁻¹ * Γ_des + Γ_data * Γ_des⁻¹).trace := rfl

/-- Symmetry of `jeffreysReg` in its two matrix arguments. -/
theorem jeffreysReg_symm {m : ℕ} (Γ_data Γ_des : Matrix (Fin m) (Fin m) ℝ) :
    jeffreysReg Γ_data Γ_des = jeffreysReg Γ_des Γ_data := by
  rw [jeffreysReg, jeffreysReg, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm Γ_data⁻¹ Γ_des, Matrix.trace_mul_comm Γ_data Γ_des⁻¹, add_comm]

/-- Relation between `jeffreysReg Γ_data Γ_des` and the Jeffreys divergence between the centered
multivariate Gaussian laws `N(0, Γ_des)` and `N(0, Γ_data)`. -/
theorem jeffreysReg_eq_toReal_jeffreysDiv {m : ℕ}
    {Γ_data Γ_des : Matrix (Fin m) (Fin m) ℝ}
    (hdata : Γ_data.PosDef) (hdes : Γ_des.PosDef) :
    jeffreysReg Γ_data Γ_des =
      2 * (InformationTheory.jeffreysDiv
        (ProbabilityTheory.multivariateGaussian 0 Γ_des)
        (ProbabilityTheory.multivariateGaussian 0 Γ_data)).toReal + 2 * (m : ℝ) := by
  rw [InformationTheory.toReal_jeffreysDiv_multivariateGaussian 0 0 hdes hdata]
  simp only [sub_self, map_zero, inner_zero_right, add_zero, Fintype.card_fin]
  rw [jeffreysReg, Matrix.trace_add, Matrix.trace_mul_comm Γ_des⁻¹ Γ_data]
  ring

/-- Value of `jeffreysReg` at `Γ_des = Γ_data`. -/
@[simp, grind =]
theorem jeffreysReg_self {m : ℕ} {Γ_data : Matrix (Fin m) (Fin m) ℝ}
    (hdata : Γ_data.PosDef) :
    jeffreysReg Γ_data Γ_data = 2 * (m : ℝ) := by
  have h1 : Γ_data⁻¹ * Γ_data = 1 :=
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 Γ_data.det hdata.det_pos.ne')
  have h2 : Γ_data * Γ_data⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 Γ_data.det hdata.det_pos.ne')
  rw [jeffreysReg, h1, h2, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
  ring

@[simp, grind =]
theorem jeffreysReg_one_one (m : ℕ) :
    jeffreysReg (1 : Matrix (Fin m) (Fin m) ℝ) 1 = 2 * (m : ℝ) :=
  jeffreysReg_self Matrix.PosDef.one

private theorem cfc_sqrt_isSymm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq

private theorem cfc_sqrt_mul_self_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A := by
  simpa [sq] using CFC.sq_sqrt A hA.posSemidef.nonneg

private theorem cfc_sqrt_mul_inv_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A⁻¹ = 1 := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := cfc_sqrt_mul_self_of_posDef hA
  have hdet : IsUnit (CFC.sqrt A).det := by
    have hmul : (CFC.sqrt A).det * (CFC.sqrt A).det = A.det := by
      rw [← Matrix.det_mul, hsq]
    exact IsUnit.of_mul_eq_one ((CFC.sqrt A).det * (A.det)⁻¹) (by
      rw [← mul_assoc, hmul, mul_inv_cancel₀ hA.det_pos.ne'])
  rw [← hA.posSemidef.inv_sqrt]
  exact Matrix.mul_nonsing_inv _ hdet

private theorem jeffreysReg_sub_self_eq_trace_gram {m : ℕ}
    {Γ_data Γ_des : Matrix (Fin m) (Fin m) ℝ}
    (hdata : Γ_data.PosDef) (hdes : Γ_des.PosDef) :
    let D : Matrix (Fin m) (Fin m) ℝ :=
      CFC.sqrt Γ_data⁻¹ * CFC.sqrt Γ_des - (CFC.sqrt Γ_des⁻¹ * CFC.sqrt Γ_data)ᵀ
    jeffreysReg Γ_data Γ_des - jeffreysReg Γ_data Γ_data = (Dᵀ * D).trace := by
  intro D
  let _ := hdes.isUnit.invertible
  set X : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt Γ_data⁻¹ * CFC.sqrt Γ_des
  set Y : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt Γ_des⁻¹ * CFC.sqrt Γ_data
  have hYX : Y * X = 1 := by
    calc
      Y * X
        = CFC.sqrt Γ_des⁻¹ * (CFC.sqrt Γ_data * CFC.sqrt Γ_data⁻¹) * CFC.sqrt Γ_des := by
          simp only [X, Y, Matrix.mul_assoc]
      _ = CFC.sqrt Γ_des⁻¹ * 1 * CFC.sqrt Γ_des := by rw [cfc_sqrt_mul_inv_of_posDef hdata]
      _ = CFC.sqrt Γ_des⁻¹ * CFC.sqrt Γ_des := by rw [mul_one]
      _ = 1 := by
          have h := cfc_sqrt_mul_inv_of_posDef hdes.inv
          rwa [Matrix.inv_inv_of_invertible Γ_des] at h
  have hXYt : Xᵀ * Yᵀ = 1 := by
    rw [← Matrix.transpose_mul, hYX, Matrix.transpose_one]
  have hXtX : (Xᵀ * X).trace = (Γ_data⁻¹ * Γ_des).trace := by
    have h1 : Xᵀ * X = CFC.sqrt Γ_des * Γ_data⁻¹ * CFC.sqrt Γ_des := by
      simp only [X, Matrix.transpose_mul, cfc_sqrt_isSymm]
      rw [Matrix.mul_assoc (CFC.sqrt Γ_des) (CFC.sqrt Γ_data⁻¹),
        ← Matrix.mul_assoc (CFC.sqrt Γ_data⁻¹) (CFC.sqrt Γ_data⁻¹),
        cfc_sqrt_mul_self_of_posDef hdata.inv, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (CFC.sqrt Γ_des * Γ_data⁻¹) (CFC.sqrt Γ_des),
      ← Matrix.mul_assoc, cfc_sqrt_mul_self_of_posDef hdes, Matrix.trace_mul_comm]
  have hYYt : (Y * Yᵀ).trace = (Γ_data * Γ_des⁻¹).trace := by
    have h1 : Y * Yᵀ = CFC.sqrt Γ_des⁻¹ * Γ_data * CFC.sqrt Γ_des⁻¹ := by
      simp only [Y, Matrix.transpose_mul, cfc_sqrt_isSymm]
      rw [Matrix.mul_assoc (CFC.sqrt Γ_des⁻¹) (CFC.sqrt Γ_data),
        ← Matrix.mul_assoc (CFC.sqrt Γ_data) (CFC.sqrt Γ_data),
        cfc_sqrt_mul_self_of_posDef hdata, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (CFC.sqrt Γ_des⁻¹ * Γ_data) (CFC.sqrt Γ_des⁻¹),
      ← Matrix.mul_assoc, cfc_sqrt_mul_self_of_posDef hdes.inv, Matrix.trace_mul_comm]
  have hDtD : Dᵀ * D = Xᵀ * X - 1 - 1 + Y * Yᵀ := by
    change (X - Yᵀ)ᵀ * (X - Yᵀ) = Xᵀ * X - 1 - 1 + Y * Yᵀ
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, sub_mul, mul_sub, mul_sub,
      hXYt, hYX]
    abel
  rw [hDtD, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hXtX, hYYt,
    Matrix.trace_one, Fintype.card_fin, jeffreysReg_self hdata, jeffreysReg, Matrix.trace_add]
  ring

/-- Global optimality of `Γ_des = Γ_data` for the Jeffreys divergence regularizer
`jeffreysReg Γ_data`. -/
theorem jeffreysReg_ge_self {m : ℕ} {Γ_data Γ_des : Matrix (Fin m) (Fin m) ℝ}
    (hdata : Γ_data.PosDef) (hdes : Γ_des.PosDef) :
    jeffreysReg Γ_data Γ_data ≤ jeffreysReg Γ_data Γ_des := by
  rw [← sub_nonneg, jeffreysReg_sub_self_eq_trace_gram hdata hdes]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- Uniqueness of the global minimizer `Γ_des = Γ_data` for `jeffreysReg Γ_data` on `S_{++}^m`. -/
theorem jeffreysReg_eq_self_iff {m : ℕ} {Γ_data Γ_des : Matrix (Fin m) (Fin m) ℝ}
    (hdata : Γ_data.PosDef) (hdes : Γ_des.PosDef) :
    jeffreysReg Γ_data Γ_des = jeffreysReg Γ_data Γ_data ↔ Γ_des = Γ_data := by
  let _ := hdes.isUnit.invertible
  rw [← sub_eq_zero, jeffreysReg_sub_self_eq_trace_gram hdata hdes]
  set D : Matrix (Fin m) (Fin m) ℝ :=
    CFC.sqrt Γ_data⁻¹ * CFC.sqrt Γ_des - (CFC.sqrt Γ_des⁻¹ * CFC.sqrt Γ_data)ᵀ
  change (Dᴴ * D).trace = 0 ↔ Γ_des = Γ_data
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    have hmul := congrArg (fun M ↦ CFC.sqrt Γ_data * M * CFC.sqrt Γ_des) h
    change CFC.sqrt Γ_data * (CFC.sqrt Γ_data⁻¹ * CFC.sqrt Γ_des) * CFC.sqrt Γ_des =
      CFC.sqrt Γ_data * (CFC.sqrt Γ_des⁻¹ * CFC.sqrt Γ_data)ᵀ * CFC.sqrt Γ_des at hmul
    rw [Matrix.transpose_mul, cfc_sqrt_isSymm, cfc_sqrt_isSymm] at hmul
    have hlhs : CFC.sqrt Γ_data * (CFC.sqrt Γ_data⁻¹ * CFC.sqrt Γ_des) * CFC.sqrt Γ_des =
        Γ_des := by
      rw [← Matrix.mul_assoc (CFC.sqrt Γ_data), cfc_sqrt_mul_inv_of_posDef hdata, one_mul,
        cfc_sqrt_mul_self_of_posDef hdes]
    have hrhs : CFC.sqrt Γ_data * (CFC.sqrt Γ_data * CFC.sqrt Γ_des⁻¹) * CFC.sqrt Γ_des =
        Γ_data := by
      have hinv : CFC.sqrt Γ_des⁻¹ * CFC.sqrt Γ_des = 1 := by
        have h1 := cfc_sqrt_mul_inv_of_posDef hdes.inv
        rwa [Matrix.inv_inv_of_invertible Γ_des] at h1
      rw [← Matrix.mul_assoc (CFC.sqrt Γ_data), cfc_sqrt_mul_self_of_posDef hdata,
        Matrix.mul_assoc Γ_data, hinv, mul_one]
    rwa [hlhs, hrhs] at hmul
  · rintro rfl
    rw [Matrix.transpose_mul, cfc_sqrt_isSymm, cfc_sqrt_isSymm]
    have h1 := cfc_sqrt_mul_inv_of_posDef hdes
    have h2 : CFC.sqrt Γ_des⁻¹ * CFC.sqrt Γ_des = 1 := by
      have h := cfc_sqrt_mul_inv_of_posDef hdes.inv
      rwa [Matrix.inv_inv_of_invertible Γ_des] at h
    rw [h1, h2]

/-- Positive definiteness is preserved under convex combinations. -/
theorem posDef_convexComb {m : ℕ} {Γ₁ Γ₂ : Matrix (Fin m) (Fin m) ℝ}
    (h₁ : Γ₁.PosDef) (h₂ : Γ₂.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((1 - t) • Γ₁ + t • Γ₂).PosDef := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀'
  · simpa using h₁
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
  · simpa using h₂
  exact (h₁.smul (sub_pos.mpr ht₁')).add (h₂.smul ht₀')

private theorem inv_convexComb_le {m : ℕ} {Γ₁ Γ₂ : Matrix (Fin m) (Fin m) ℝ}
    (h₁ : Γ₁.PosDef) (h₂ : Γ₂.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((1 - t) • Γ₁ + t • Γ₂)⁻¹ ≤ (1 - t) • Γ₁⁻¹ + t • Γ₂⁻¹ := by
  have hblock : ∀ X : Matrix (Fin m) (Fin m) ℝ, X.PosDef →
      (Matrix.fromBlocks X⁻¹ 1 1 X).PosSemidef := by
    intro X hX
    let _ := hX.isUnit.invertible
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 := Matrix.conjTranspose_one
    nth_rw 2 [← h1]
    rw [Matrix.PosDef.fromBlocks₂₂ X⁻¹ 1 hX, h1, one_mul, mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  have h1m : (Matrix.fromBlocks Γ₁⁻¹ 1 1 Γ₁).PosSemidef := hblock Γ₁ h₁
  have h2m : (Matrix.fromBlocks Γ₂⁻¹ 1 1 Γ₂).PosSemidef := hblock Γ₂ h₂
  have hcomb : ((1 - t) • Matrix.fromBlocks Γ₁⁻¹ 1 1 Γ₁ +
      t • Matrix.fromBlocks Γ₂⁻¹ 1 1 Γ₂).PosSemidef :=
    (h1m.smul (sub_nonneg.mpr ht₁)).add (h2m.smul ht₀)
  have hcomb_eq : (1 - t) • Matrix.fromBlocks Γ₁⁻¹ 1 1 Γ₁ +
      t • Matrix.fromBlocks Γ₂⁻¹ 1 1 Γ₂ =
      Matrix.fromBlocks ((1 - t) • Γ₁⁻¹ + t • Γ₂⁻¹) 1 1 ((1 - t) • Γ₁ + t • Γ₂) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp
    · simp [← add_mul]
    · simp [← add_mul]
    · simp
  rw [hcomb_eq] at hcomb
  have hC : ((1 - t) • Γ₁ + t • Γ₂).PosDef := posDef_convexComb h₁ h₂ ht₀ ht₁
  let _ := hC.isUnit.invertible
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 := Matrix.conjTranspose_one
  nth_rw 2 [← h1] at hcomb
  rw [Matrix.PosDef.fromBlocks₂₂ ((1 - t) • Γ₁⁻¹ + t • Γ₂⁻¹) 1 hC,
    h1, one_mul, mul_one] at hcomb
  exact Matrix.le_iff.mpr hcomb

/-- Convexity of the Jeffreys divergence regularization function `jeffreysReg Γ_data` on the
cone of positive definite matrices `S_{++}^m`. -/
theorem convexOn_jeffreysReg {m : ℕ} {Γ_data Γ₁ Γ₂ : Matrix (Fin m) (Fin m) ℝ}
    (hdata : Γ_data.PosDef) (h₁ : Γ₁.PosDef) (h₂ : Γ₂.PosDef)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    jeffreysReg Γ_data ((1 - t) • Γ₁ + t • Γ₂) ≤
      (1 - t) * jeffreysReg Γ_data Γ₁ + t * jeffreysReg Γ_data Γ₂ := by
  set C : Matrix (Fin m) (Fin m) ℝ := (1 - t) • Γ₁ + t • Γ₂
  have hlin : (Γ_data⁻¹ * C).trace =
      (1 - t) * (Γ_data⁻¹ * Γ₁).trace + t * (Γ_data⁻¹ * Γ₂).trace := by
    dsimp only [C]
    rw [mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hinv_psd : ((1 - t) • Γ₁⁻¹ + t • Γ₂⁻¹ - C⁻¹).PosSemidef :=
    Matrix.le_iff.mp (inv_convexComb_le h₁ h₂ ht₀ ht₁)
  set S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt Γ_data
  have hS_conj : Sᴴ = S := cfc_sqrt_isSymm Γ_data
  have hS_sq : S * S = Γ_data := cfc_sqrt_mul_self_of_posDef hdata
  have hquad : 0 ≤ (S * ((1 - t) • Γ₁⁻¹ + t • Γ₂⁻¹ - C⁻¹) * S).trace := by
    simpa only [hS_conj] using (hinv_psd.mul_mul_conjTranspose_same S).trace_nonneg
  have hquad_eq : (S * ((1 - t) • Γ₁⁻¹ + t • Γ₂⁻¹ - C⁻¹) * S).trace =
      (1 - t) * (Γ_data * Γ₁⁻¹).trace + t * (Γ_data * Γ₂⁻¹).trace -
        (Γ_data * C⁻¹).trace := by
    rw [Matrix.trace_mul_comm (S * ((1 - t) • Γ₁⁻¹ + t • Γ₂⁻¹ - C⁻¹)) S,
      ← Matrix.mul_assoc, hS_sq, mul_sub, mul_add, mul_smul_comm, mul_smul_comm,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  rw [hquad_eq, sub_nonneg] at hquad
  rw [jeffreysReg, jeffreysReg, jeffreysReg, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, hlin]
  linarith

private theorem trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Block-trace decomposition of `\mathrm{tr}(Γ_{data} (designCov S K V)^{-1})` separating
the quadratic control-gain mismatch term, `\mathrm{tr}(Σ_{data} S^{-1})`, and the Schur
complement residual term. -/
theorem trace_gammaData_mul_inv_designCov_eq {rx ru : ℕ}
    {S_data : Matrix (Fin rx) (Fin rx) ℝ}
    {S : Matrix (Fin rx) (Fin rx) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ}
    (hSd : S_data.PosDef) (hS : S.PosDef) (hV : V.PosDef)
    (H_data : Matrix (Fin rx) (Fin ru) ℝ)
    (M_data : Matrix (Fin ru) (Fin ru) ℝ)
    (K : Matrix (Fin ru) (Fin rx) ℝ) :
    (Matrix.fromBlocks S_data H_data H_dataᵀ M_data * (designCov S K V)⁻¹).trace =
      (V⁻¹ * (K - H_dataᵀ * S_data⁻¹) * S_data * (K - H_dataᵀ * S_data⁻¹)ᵀ).trace +
        (S_data * S⁻¹).trace +
        (V⁻¹ * (M_data - H_dataᵀ * S_data⁻¹ * H_data)).trace := by
  rw [inv_designCov_eq K hS hV, designCovInvFormula, Matrix.fromBlocks_multiply,
    trace_fromBlocks]
  have hSd_inv_symm : (S_data⁻¹)ᵀ = S_data⁻¹ := hSd.inv.isHermitian.eq
  have hSd_mul : S_data * S_data⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 S_data.det hSd.det_pos.ne')
  have hSd_inv_mul : S_data⁻¹ * S_data = 1 :=
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 S_data.det hSd.det_pos.ne')
  have hquad_alg :
      V⁻¹ * (K - H_dataᵀ * S_data⁻¹) * S_data * (K - H_dataᵀ * S_data⁻¹)ᵀ +
        V⁻¹ * (M_data - H_dataᵀ * S_data⁻¹ * H_data) =
      V⁻¹ * (K * S_data * Kᵀ - K * H_data - H_dataᵀ * Kᵀ + M_data) := by
    have hE1 : (K - H_dataᵀ * S_data⁻¹) * S_data = K * S_data - H_dataᵀ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hSd_inv_mul, Matrix.mul_one]
    have hE2 : (K - H_dataᵀ * S_data⁻¹)ᵀ = Kᵀ - S_data⁻¹ * H_data := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hSd_inv_symm]
    rw [Matrix.mul_assoc V⁻¹ _ S_data, hE1, hE2,
      Matrix.mul_assoc V⁻¹ (K * S_data - H_dataᵀ) (Kᵀ - S_data⁻¹ * H_data), ← Matrix.mul_add]
    congr 1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc (K * S_data) S_data⁻¹ H_data, Matrix.mul_assoc K S_data S_data⁻¹, hSd_mul,
      Matrix.mul_one, Matrix.mul_assoc H_dataᵀ S_data⁻¹ H_data]
    abel
  rw [add_right_comm _ (S_data * S⁻¹).trace _, ← Matrix.trace_add, hquad_alg]
  have h1 : (S_data * (S⁻¹ + Kᵀ * V⁻¹ * K) + H_data * -(V⁻¹ * K)).trace =
      (S_data * S⁻¹).trace + (V⁻¹ * (K * S_data * Kᵀ)).trace -
        (V⁻¹ * (K * H_data)).trace := by
    rw [Matrix.mul_add, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg]
    have ht1 : (S_data * (Kᵀ * V⁻¹ * K)).trace = (V⁻¹ * (K * S_data * Kᵀ)).trace := by
      rw [Matrix.mul_assoc Kᵀ V⁻¹ K, ← Matrix.mul_assoc S_data Kᵀ (V⁻¹ * K),
        Matrix.trace_mul_comm (S_data * Kᵀ) (V⁻¹ * K),
        Matrix.mul_assoc V⁻¹ K (S_data * Kᵀ), ← Matrix.mul_assoc K S_data Kᵀ]
    have ht2 : (H_data * (V⁻¹ * K)).trace = (V⁻¹ * (K * H_data)).trace := by
      rw [Matrix.trace_mul_comm H_data (V⁻¹ * K), Matrix.mul_assoc V⁻¹ K H_data]
    rw [ht1, ht2]
    ring
  have h2 : (H_dataᵀ * -(Kᵀ * V⁻¹) + M_data * V⁻¹).trace =
      (V⁻¹ * M_data).trace - (V⁻¹ * (H_dataᵀ * Kᵀ)).trace := by
    rw [Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg]
    have ht3 : (H_dataᵀ * (Kᵀ * V⁻¹)).trace = (V⁻¹ * (H_dataᵀ * Kᵀ)).trace := by
      rw [← Matrix.mul_assoc H_dataᵀ Kᵀ V⁻¹, Matrix.trace_mul_comm (H_dataᵀ * Kᵀ) V⁻¹]
    have ht4 : (M_data * V⁻¹).trace = (V⁻¹ * M_data).trace :=
      Matrix.trace_mul_comm M_data V⁻¹
    rw [ht3, ht4]
    ring
  rw [h1, h2]
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_sub]
  ring

end JeffreysRegularization

end Papers.arxiv_2411_16566
