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

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Papers.arxiv_2402_10957.BayesianConditioning

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Data Gram Spectrum, Complement Subspace, and Sampling Formulas (`arXiv:2402.10957`)

Positive definiteness and eigendecomposition of the `N × N` data Gram matrix `G` under Assumption 1
(Section 4.2–4.3 and Appendix B), existence and orthonormal-basis completeness of the
`(n - N + 1)`-dimensional data-uninformed complement vectors `{z̆_k}` under Assumptions 1 and 2
(Section 4.3 and Appendix B), and closed-form expressions for the posterior mean and sample
components in Theorems 4.1 and 4.2.

## Main declarations

- `card_le_of_linearIndependent`, `posDef_dataGramMatrix`, `IsGramEigenbasis`,
  `exists_isGramEigenbasis`: `N ≤ n`, positive definiteness of `G`, and existence of an
  orthonormal eigenbasis `(Γ, μ)` under Assumption 1 (`LinearIndependent ℝ z`).
- `dataInputMatrix`, `gramVecY`, `gramScalarS`, `meanScalarA`, `meanScalarB`, `precondDataU`,
  `shiftedDataU`, `posteriorMeanFormula`: closed-form quantities of Theorem 4.1.
- `IsComplementBasis`, `dataCenteredSubspace`, `finrank_dataCenteredSubspace`,
  `finrank_orthogonal_dataCenteredSubspace`, `orthonormalBasis_orthogonal_of_isComplementBasis`,
  `exists_isComplementBasis`: existence and completeness of `{z̆_k}` under Assumptions 1 and 2.
- `breveScalarS`, `breveVecY`, `posteriorHatVec`, `posteriorBreveVec`: closed-form sample
  components of Theorem 4.2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.2 (`Defining the likelihood`): Assumption 1.
- Section 4.3: Assumption 2 and definitions in
  Theorems 4.1 and 4.2.
- Appendix B: dimension and orthogonality properties of `span {W_z^{-1/2} (z_ℓ - z̃)}_{ℓ=2}^N`
  and `{z̆_k}_{k=1}^{n-N+1}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_10957

/-! ### 1. Data Gram Matrix Positive Definiteness and Spectrum (Assumption 1) -/

section DataGram

variable {n N : ℕ}

/-- Under Assumption 1 (`LinearIndependent ℝ z`), the number of high-fidelity input points `N`
satisfies `N ≤ n`. -/
theorem card_le_of_linearIndependent {z : Fin N → Fin n → ℝ} (hz : LinearIndependent ℝ z) :
    N ≤ n := by
  simpa using hz.fintype_card_le_finrank

/-- **Positive definiteness of the data Gram matrix `G`** under Assumption 1
(`LinearIndependent ℝ z`) and positive-definite `W_z`. -/
theorem posDef_dataGramMatrix {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (ztilde : Fin n → ℝ) :
    (dataGramMatrix W_z z ztilde).PosDef := by
  have hWz_inv : W_z⁻¹.PosDef := hWz.inv
  have hWz_inv_symm : W_z⁻¹.IsSymm := hWz_inv.isHermitian.isSymm
  have hsymm : (dataGramMatrix W_z z ztilde).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext ℓ₁ ℓ₂
    simp only [transpose_apply, dataGramMatrix_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWz_inv_symm.eq,
      dotProduct_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  let e : Fin N → ℝ := fun _ ↦ 1
  let Zc : Matrix (Fin n) (Fin N) ℝ := Matrix.of fun k ℓ ↦ z ℓ k - ztilde k
  have hquad : v ⬝ᵥ (dataGramMatrix W_z z ztilde *ᵥ v) =
      (e ⬝ᵥ v) ^ 2 + (Zc *ᵥ v) ⬝ᵥ (W_z⁻¹ *ᵥ (Zc *ᵥ v)) := by
    have hG : dataGramMatrix W_z z ztilde = vecMulVec e e + Zcᵀ * W_z⁻¹ * Zc :=
      dataGramMatrix_eq_vecMulVec_add W_z z ztilde
    rw [hG, add_mulVec, dotProduct_add]
    congr 1
    · simp only [mulVec, dotProduct, vecMulVec_apply, e, one_mul, ← Finset.sum_mul]
      ring
    · rw [Matrix.mul_assoc, mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
  rw [hquad]
  have h1 : 0 ≤ (e ⬝ᵥ v) ^ 2 := sq_nonneg (e ⬝ᵥ v)
  have h2 : 0 ≤ (Zc *ᵥ v) ⬝ᵥ (W_z⁻¹ *ᵥ (Zc *ᵥ v)) :=
    hWz_inv.posSemidef.dotProduct_mulVec_nonneg (Zc *ᵥ v)
  by_contra hgt
  have hle : (e ⬝ᵥ v) ^ 2 + (Zc *ᵥ v) ⬝ᵥ (W_z⁻¹ *ᵥ (Zc *ᵥ v)) ≤ 0 := le_of_not_gt hgt
  have he0 : e ⬝ᵥ v = 0 := by
    have hsq0 : (e ⬝ᵥ v) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hZc0 : Zc *ᵥ v = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hWz_inv).2 hne
    simp only [star_trivial] at hpos
    linarith
  have hsum : ∑ ℓ : Fin N, v ℓ • z ℓ = 0 := by
    ext k
    have hk := congr_fun hZc0 k
    have hek : (∑ ℓ : Fin N, v ℓ) * ztilde k = 0 := by
      have hsum_v : ∑ ℓ : Fin N, v ℓ = 0 := by
        simpa [e, dotProduct] using he0
      rw [hsum_v, zero_mul]
    simp only [Zc, mulVec, dotProduct, Matrix.of_apply, mul_comm _ (v _), Pi.zero_apply] at hk
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hk
    rw [hek, sub_zero] at hk
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
  exact hv (funext (Fintype.linearIndependent_iff.mp hz v hsum))

/-- Orthonormal spectral decomposition `G * Γ = Γ * diagonal μ` with `Γᵀ * Γ = 1` and `μ_i > 0`
for the `N × N` data Gram matrix `G`. -/
def IsGramEigenbasis (G Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) : Prop :=
  Γᵀ * Γ = 1 ∧ G * Γ = Γ * diagonal μ ∧ ∀ i, 0 < μ i

/-- Definitional unfolding of `IsGramEigenbasis`. -/
theorem isGramEigenbasis_def (G Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) :
    IsGramEigenbasis G Γ μ =
      (Γᵀ * Γ = 1 ∧ G * Γ = Γ * diagonal μ ∧ ∀ i, 0 < μ i) := by
  rfl

@[simp]
theorem isGramEigenbasis_iff (G Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) :
    IsGramEigenbasis G Γ μ ↔
      Γᵀ * Γ = 1 ∧ G * Γ = Γ * diagonal μ ∧ ∀ i, 0 < μ i := by
  rfl

theorem IsGramEigenbasis.transpose_mul_self {G Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (h : IsGramEigenbasis G Γ μ) : Γᵀ * Γ = 1 :=
  h.1

theorem IsGramEigenbasis.mul_eq {G Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (h : IsGramEigenbasis G Γ μ) : G * Γ = Γ * diagonal μ :=
  h.2.1

theorem IsGramEigenbasis.pos {G Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (h : IsGramEigenbasis G Γ μ) (i : Fin N) : 0 < μ i :=
  h.2.2 i

theorem IsGramEigenbasis.mul_transpose_self {G Γ : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (h : IsGramEigenbasis G Γ μ) : Γ * Γᵀ = 1 :=
  mul_eq_one_comm.mpr h.1

theorem IsGramEigenbasis.eq_mul_diagonal_mul_transpose {G Γ : Matrix (Fin N) (Fin N) ℝ}
    {μ : Fin N → ℝ} (h : IsGramEigenbasis G Γ μ) : G = Γ * diagonal μ * Γᵀ := by
  calc G = G * (Γ * Γᵀ) := by rw [h.mul_transpose_self, Matrix.mul_one]
    _ = (G * Γ) * Γᵀ := by rw [Matrix.mul_assoc]
    _ = Γ * diagonal μ * Γᵀ := by rw [h.2.1]

/-- Existence of an orthonormal eigenbasis `(Γ, μ)` for any positive-definite `G`. -/
theorem exists_isGramEigenbasis {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) :
    ∃ (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ), IsGramEigenbasis G Γ μ := by
  obtain ⟨Γ, μ, hΓ⟩ := exists_isWeightedEigenbasis hG (Matrix.PosDef.one (n := Fin N) (R := ℝ))
  have hΓ' := isWeightedEigenbasis_iff.mp hΓ
  have h1 : Γᵀ * Γ = 1 := by simpa using hΓ'.1
  refine ⟨Γ, μ, h1, ?_, hΓ'.2.2⟩
  calc G * Γ = (Γ * diagonal μ * Γᵀ) * Γ := by
        simpa using congrArg (· * Γ) hΓ.eq_mul_diagonal_mul_transpose
    _ = Γ * diagonal μ * (Γᵀ * Γ) := by rw [Matrix.mul_assoc]
    _ = Γ * diagonal μ := by rw [h1, Matrix.mul_one]

end DataGram

/-! ### 2. Posterior Mean and Sample Component Expressions & Complement Subspace -/

section SharedFormulasAndComplement

variable {m n N : ℕ}

/-- Matrix `Z = [z_1, ..., z_N] ∈ ℝ^{n × N}` of high-fidelity evaluation inputs. -/
def dataInputMatrix (z : Fin N → Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun k ℓ ↦ z ℓ k

/-- Definitional unfolding of `dataInputMatrix`. -/
theorem dataInputMatrix_def (z : Fin N → Fin n → ℝ) :
    dataInputMatrix z = Matrix.of fun k ℓ ↦ z ℓ k := by rfl

@[simp]
theorem dataInputMatrix_apply (z : Fin N → Fin n → ℝ) (k : Fin n) (ℓ : Fin N) :
    dataInputMatrix z k ℓ = z ℓ k := by rfl

/-- Vector `y_i = Z g_i - (eᵀ g_i) z̃` (Section 4.3 line 416 and `\eqref{eqn:w_vecs}`). -/
def gramVecY (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (g_i : Fin N → ℝ) : Fin n → ℝ :=
  dataInputMatrix z *ᵥ g_i - ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i) • ztilde

/-- Definitional unfolding of `gramVecY`. -/
theorem gramVecY_def (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (g_i : Fin N → ℝ) :
    gramVecY z ztilde g_i =
      dataInputMatrix z *ᵥ g_i - ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i) • ztilde := by
  rfl

theorem gramVecY_eq_sum (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (g_i : Fin N → ℝ) :
    gramVecY z ztilde g_i = ∑ ℓ : Fin N, g_i ℓ • (z ℓ - ztilde) := by
  ext k
  simp only [gramVecY_def, Pi.sub_apply, mulVec, dotProduct, dataInputMatrix_apply, one_mul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Scalar `s_i = (eᵀ g_i) - y_iᵀ W_z⁻¹ z̃` (Section 4.3 line 416 and `\eqref{eqn:w_vecs}`). -/
def gramScalarS (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (g_i : Fin N → ℝ) : ℝ :=
  (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i - gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ ztilde)

/-- Definitional unfolding of `gramScalarS`. -/
theorem gramScalarS_def (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (g_i : Fin N → ℝ) :
    gramScalarS W_z z ztilde g_i =
      (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i - gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ ztilde) := by
  rfl

/-- Scalar `a_ℓ = 1 - z̃ᵀ W_z⁻¹ (z_ℓ - z̃)` in Theorem 4.1 (line 445). -/
def meanScalarA (W_z : Matrix (Fin n) (Fin n) ℝ) (ztilde z_ℓ : Fin n → ℝ) : ℝ :=
  1 - ztilde ⬝ᵥ (W_z⁻¹ *ᵥ (z_ℓ - ztilde))

/-- Definitional unfolding of `meanScalarA`. -/
theorem meanScalarA_def (W_z : Matrix (Fin n) (Fin n) ℝ) (ztilde z_ℓ : Fin n → ℝ) :
    meanScalarA W_z ztilde z_ℓ = 1 - ztilde ⬝ᵥ (W_z⁻¹ *ᵥ (z_ℓ - ztilde)) := by rfl

/-- Scalar `b_{i,ℓ} = (z_ℓ - z̃)ᵀ W_z⁻¹ Z g_i + (eᵀ g_i) a_ℓ` in Theorem 4.1 (line 445). -/
def meanScalarB (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde z_ℓ : Fin n → ℝ) (g_i : Fin N → ℝ) : ℝ :=
  (z_ℓ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (dataInputMatrix z *ᵥ g_i)) +
    ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i) * meanScalarA W_z ztilde z_ℓ

/-- Definitional unfolding of `meanScalarB`. -/
theorem meanScalarB_def (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde z_ℓ : Fin n → ℝ) (g_i : Fin N → ℝ) :
    meanScalarB W_z z ztilde z_ℓ g_i =
      (z_ℓ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (dataInputMatrix z *ᵥ g_i)) +
        ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i) * meanScalarA W_z ztilde z_ℓ := by
  rfl

/-- Equivalent centered form `b_{i,ℓ} = (eᵀ g_i) + (z_ℓ - z̃)ᵀ W_z⁻¹ y_i` for symmetric `W_z`. -/
theorem meanScalarB_eq {W_z : Matrix (Fin n) (Fin n) ℝ} (hWz : W_z.IsSymm)
    (z : Fin N → Fin n → ℝ) (ztilde z_ℓ : Fin n → ℝ) (g_i : Fin N → ℝ) :
    meanScalarB W_z z ztilde z_ℓ g_i =
      (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i +
        (z_ℓ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i) := by
  have hsymm : ztilde ⬝ᵥ (W_z⁻¹ *ᵥ (z_ℓ - ztilde)) = (z_ℓ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ ztilde) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWz.inv.eq, dotProduct_comm]
  rw [meanScalarB_def, meanScalarA_def, hsymm, gramVecY_def, mulVec_sub, mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- Preconditioned state data vector `u_ℓ = W_u⁻¹ M_u d_ℓ` in Theorem 4.1 (line 446). -/
def precondDataU (W_u M_u : Matrix (Fin m) (Fin m) ℝ) (d_ℓ : Fin m → ℝ) : Fin m → ℝ :=
  W_u⁻¹ *ᵥ (M_u *ᵥ d_ℓ)

/-- Definitional unfolding of `precondDataU`. -/
theorem precondDataU_def (W_u M_u : Matrix (Fin m) (Fin m) ℝ) (d_ℓ : Fin m → ℝ) :
    precondDataU W_u M_u d_ℓ = W_u⁻¹ *ᵥ (M_u *ᵥ d_ℓ) := by rfl

/-- Shifted state vector `u_{i,ℓ} = (α_d W_u + μ_i M_u)⁻¹ M_u u_ℓ` in Theorem 4.1 (line 446). -/
def shiftedDataU (α_d μ_i : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ) (u_ℓ : Fin m → ℝ) :
    Fin m → ℝ :=
  (α_d • W_u + μ_i • M_u)⁻¹ *ᵥ (M_u *ᵥ u_ℓ)

/-- Definitional unfolding of `shiftedDataU`. -/
theorem shiftedDataU_def (α_d μ_i : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ) (u_ℓ : Fin m → ℝ) :
    shiftedDataU α_d μ_i W_u M_u u_ℓ = (α_d • W_u + μ_i • M_u)⁻¹ *ᵥ (M_u *ᵥ u_ℓ) := by
  rfl

/-- Closed-form Kronecker-sum formula for the posterior mean `θ̄` in Theorem 4.1. -/
def posteriorMeanFormula (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ) :
    ThetaIdx m n → ℝ :=
  α_d⁻¹ • ∑ ℓ : Fin N,
    (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
     vec2 (meanScalarA W_z ztilde (z ℓ) • u_ℓ)
       (kronVec u_ℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ (z ℓ - ztilde)))) -
     ∑ i : Fin N,
       let g_i : Fin N → ℝ := fun r ↦ Γ r i
       let u_iℓ := shiftedDataU α_d (μ i) W_u M_u u_ℓ
       meanScalarB W_z z ztilde (z ℓ) g_i •
         vec2 (gramScalarS W_z z ztilde g_i • u_iℓ)
           (kronVec u_iℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i))))

/-- Definitional unfolding of `posteriorMeanFormula`. -/
theorem posteriorMeanFormula_def (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ) :
    posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d =
      α_d⁻¹ • ∑ ℓ : Fin N,
        (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
         vec2 (meanScalarA W_z ztilde (z ℓ) • u_ℓ)
           (kronVec u_ℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ (z ℓ - ztilde)))) -
         ∑ i : Fin N,
           let g_i : Fin N → ℝ := fun r ↦ Γ r i
           let u_iℓ := shiftedDataU α_d (μ i) W_u M_u u_ℓ
           meanScalarB W_z z ztilde (z ℓ) g_i •
             vec2 (gramScalarS W_z z ztilde g_i • u_iℓ)
               (kronVec u_iℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)))) := by
  rfl

/-- Orthonormal set `{z̆_1, ..., z̆_{n-N+1}} ⊂ ℝ^n` orthogonal to
`{W_z^{-1/2} (z_ℓ - z̃)}_{ℓ=2}^N` (Section 4.3 line 455). -/
def IsComplementBasis (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ) : Prop :=
  (∀ k₁ k₂, z_breve k₁ ⬝ᵥ z_breve k₂ = if k₁ = k₂ then 1 else 0) ∧
    ∀ k (ℓ : Fin N), (ℓ : ℕ) ≠ 0 → z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z ℓ - ztilde)) = 0

/-- Definitional unfolding of `IsComplementBasis`. -/
theorem isComplementBasis_def (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ) :
    IsComplementBasis W_z z ztilde z_breve =
      ((∀ k₁ k₂, z_breve k₁ ⬝ᵥ z_breve k₂ = if k₁ = k₂ then 1 else 0) ∧
        ∀ k (ℓ : Fin N), (ℓ : ℕ) ≠ 0 →
          z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z ℓ - ztilde)) = 0) := by
  rfl

@[simp]
theorem isComplementBasis_iff (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ) :
    IsComplementBasis W_z z ztilde z_breve ↔
      (∀ k₁ k₂, z_breve k₁ ⬝ᵥ z_breve k₂ = if k₁ = k₂ then 1 else 0) ∧
        ∀ k (ℓ : Fin N), (ℓ : ℕ) ≠ 0 →
          z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z ℓ - ztilde)) = 0 := by
  rfl

/-- Under Assumption 2 (`z ⟨0, hN⟩ = ztilde`), every `z_breve k` in `IsComplementBasis` is
orthogonal to `W_z^{-1/2} (z ℓ - z̃)` for all `ℓ : Fin N` (including `ℓ = 0`). -/
theorem IsComplementBasis.dotProduct_inv_sqrt_sub_eq_zero
    {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hb : IsComplementBasis W_z z ztilde z_breve) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (k : Fin (n - N + 1)) (ℓ : Fin N) :
    z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z ℓ - ztilde)) = 0 := by
  by_cases hℓ : (ℓ : ℕ) = 0
  · have hℓ_eq : ℓ = ⟨0, hN⟩ := Fin.ext hℓ
    subst hℓ_eq
    simp [hz0]
  · exact hb.2 k ℓ hℓ

/-- Data-informed subspace `span {W_z^{-1/2} (z_ℓ - z̃) | ℓ ≥ 1}` inside
`EuclideanSpace ℝ (Fin n)`. -/
def dataCenteredSubspace (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    (Set.range fun j : Fin (N - 1) ↦
      WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde)))

/-- Definitional unfolding of `dataCenteredSubspace`. -/
theorem dataCenteredSubspace_def (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) :
    dataCenteredSubspace W_z z ztilde =
      Submodule.span ℝ
        (Set.range fun j : Fin (N - 1) ↦
          WithLp.toLp 2
            ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde))) := by
  rfl

private theorem linearIndependent_centeredData {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde) :
    LinearIndependent ℝ (fun j : Fin (N - 1) ↦
      WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hS : (CFC.sqrt W_z)⁻¹ = hWz.invSqrt := hWz.invSqrt_def.symm
  have hmul : CFC.sqrt W_z *ᵥ (∑ i : Fin (N - 1),
      c i • ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - ztilde))) = 0 := by
    have hc' : ∑ i : Fin (N - 1),
        c i • ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - ztilde)) = 0 := by
      ext k
      have hk := congr_fun (congrArg WithLp.ofLp hc) k
      simpa [Finset.sum_apply] using hk
    rw [hc', mulVec_zero]
  have hcancel : ∀ i : Fin (N - 1),
      CFC.sqrt W_z *ᵥ
          ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - ztilde)) =
        z ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - ztilde := fun i ↦ by
    rw [mulVec_mulVec, hS, hWz.sqrt_mul_invSqrt, one_mulVec]
  simp only [mulVec_sum, mulVec_smul, hcancel] at hmul
  let coeff : Fin N → ℝ := fun ℓ ↦
    if h0 : ℓ.1 = 0 then -∑ i : Fin (N - 1), c i
    else c ⟨ℓ.1 - 1, by omega⟩
  have hcomb : ∑ ℓ : Fin N, coeff ℓ • z ℓ = 0 := by
    have hsplit : ∑ ℓ : Fin N, coeff ℓ • z ℓ =
        coeff ⟨0, hN⟩ • z ⟨0, hN⟩ +
          ∑ i : Fin (N - 1),
            coeff ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ •
              z ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
      cases N with
      | zero => exact absurd hN (lt_irrefl 0)
      | succ M => exact Fin.sum_univ_succ fun ℓ : Fin (M + 1) ↦ coeff ℓ • z ℓ
    rw [hsplit]
    have h0_coeff : coeff ⟨0, hN⟩ = -∑ i : Fin (N - 1), c i := by simp [coeff]
    have hi_coeff : ∀ i : Fin (N - 1),
        coeff ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ = c i := fun i ↦ by
      simp [coeff]
    simp only [h0_coeff, hi_coeff, hz0, neg_smul]
    ext k
    have hk := congr_fun hmul k
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Pi.zero_apply] at hk ⊢
    linarith
  have hcoeff0 := Fintype.linearIndependent_iff.mp hz coeff hcomb
    ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
  simpa [coeff] using hcoeff0

/-- Dimension of `dataCenteredSubspace` equals `N - 1` under Assumptions 1 and 2. -/
theorem finrank_dataCenteredSubspace {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde) :
    Module.finrank ℝ (dataCenteredSubspace W_z z ztilde) = N - 1 := by
  rw [dataCenteredSubspace_def,
    finrank_span_eq_card (linearIndependent_centeredData hWz hz hN hz0), Fintype.card_fin]

/-- Dimension of `(dataCenteredSubspace W_z z ztilde)ᗮ` equals `n - N + 1` under Assumptions 1
and 2. -/
theorem finrank_orthogonal_dataCenteredSubspace {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde) :
    Module.finrank ℝ (dataCenteredSubspace W_z z ztilde)ᗮ = n - N + 1 := by
  have hle : N ≤ n := card_le_of_linearIndependent hz
  have hsum := Submodule.finrank_add_finrank_orthogonal (dataCenteredSubspace W_z z ztilde)
  rw [finrank_dataCenteredSubspace hWz hz hN hz0, finrank_euclideanSpace_fin] at hsum
  omega

/-- Every `IsComplementBasis` forms an `OrthonormalBasis` of
`(dataCenteredSubspace W_z z ztilde)ᗮ` under Assumptions 1 and 2. -/
def orthonormalBasis_orthogonal_of_isComplementBasis
    {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve) :
    OrthonormalBasis (Fin (n - N + 1)) ℝ (dataCenteredSubspace W_z z ztilde)ᗮ := by
  have hle : N ≤ n := card_le_of_linearIndependent hz
  have : Nonempty (Fin (n - N + 1)) := ⟨⟨0, by omega⟩⟩
  let w : Fin (n - N + 1) → (dataCenteredSubspace W_z z ztilde)ᗮ := fun k ↦
    ⟨WithLp.toLp 2 (z_breve k), by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [dataCenteredSubspace_def] at hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩
        rw [real_inner_comm]
        have hdot := hb.2 k ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ (by simp)
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
          mul_comm (z_breve k _)] using hdot
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; simp [inner_smul_left, hx]⟩
  have hortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    have hdot := hb.1 k₁ k₂
    simpa only [Submodule.coe_inner, w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct, mul_comm (z_breve k₁ _)] using hdot
  have hcard : Fintype.card (Fin (n - N + 1)) =
      Module.finrank ℝ (dataCenteredSubspace W_z z ztilde)ᗮ := by
    rw [Fintype.card_fin, finrank_orthogonal_dataCenteredSubspace hWz hz hN hz0]
  exact (basisOfOrthonormalOfCardEqFinrank hortho hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hortho)

@[simp]
theorem coe_orthonormalBasis_orthogonal_of_isComplementBasis
    {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve) (k : Fin (n - N + 1)) :
    ((orthonormalBasis_orthogonal_of_isComplementBasis hWz hz hN hz0 hb k :
        (dataCenteredSubspace W_z z ztilde)ᗮ) : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (z_breve k) := by
  simp [orthonormalBasis_orthogonal_of_isComplementBasis]

/-- **Existence of an orthonormal complement basis `{z̆_k}`** under Assumptions 1 and 2
(Section 4.3 line 455 and Appendix B line 1011). -/
theorem exists_isComplementBasis {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde) :
    ∃ z_breve : Fin (n - N + 1) → Fin n → ℝ, IsComplementBasis W_z z ztilde z_breve := by
  let B := (stdOrthonormalBasis ℝ (dataCenteredSubspace W_z z ztilde)ᗮ).reindex
    (finCongr (finrank_orthogonal_dataCenteredSubspace hWz hz hN hz0))
  refine ⟨fun k ↦ ((B k : (dataCenteredSubspace W_z z ztilde)ᗮ) :
      EuclideanSpace ℝ (Fin n)).ofLp, ?_, ?_⟩
  · intro k₁ k₂
    have h := orthonormal_iff_ite.mp B.orthonormal k₁ k₂
    simpa only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct, mul_comm] using h
  · intro k ℓ hℓ
    have hpos : 0 < ℓ.1 := Nat.pos_of_ne_zero hℓ
    let j : Fin (N - 1) := ⟨ℓ.1 - 1, by omega⟩
    have hj_mem : WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z ℓ - ztilde)) ∈
        dataCenteredSubspace W_z z ztilde := by
      rw [dataCenteredSubspace_def]
      refine Submodule.subset_span ⟨j, ?_⟩
      have hfin : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin N) = ℓ := by ext; dsimp [j]; omega
      dsimp only
      rw [hfin]
    have horth := (Submodule.mem_orthogonal _ _).mp (B k).2 _ hj_mem
    rw [real_inner_comm] at horth
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      horth

/-- Scalar `s̆_k = -z̃ᵀ W_z^{-1/2} z̆_k` in Theorem 4.2 (line 487). -/
def breveScalarS (W_z : Matrix (Fin n) (Fin n) ℝ) (ztilde z_breve_k : Fin n → ℝ) : ℝ :=
  -(ztilde ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve_k))

/-- Definitional unfolding of `breveScalarS`. -/
theorem breveScalarS_def (W_z : Matrix (Fin n) (Fin n) ℝ) (ztilde z_breve_k : Fin n → ℝ) :
    breveScalarS W_z ztilde z_breve_k = -(ztilde ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve_k)) := by
  rfl

/-- Vector `y̆_k = M_z⁻¹ W_z^{-1/2} z̆_k` in Theorem 4.2 (line 488). -/
def breveVecY (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z_breve_k : Fin n → ℝ) : Fin n → ℝ :=
  M_z⁻¹ *ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve_k)

/-- Definitional unfolding of `breveVecY`. -/
theorem breveVecY_def (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z_breve_k : Fin n → ℝ) :
    breveVecY W_z M_z z_breve_k = M_z⁻¹ *ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve_k) := by
  rfl

/-- Data-informed posterior sample component `θ̂` in Theorem 4.2 (,
lines 466–472). -/
def posteriorHatVec (α_d : ℝ) (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ)
    (u_hat : Fin N → Fin m → ℝ) : ThetaIdx m n → ℝ :=
  Real.sqrt α_d • ∑ i : Fin N, (Real.sqrt (μ i))⁻¹ •
    (let g_i : Fin N → ℝ := fun r ↦ Γ r i
     vec2 (gramScalarS W_z z ztilde g_i • u_hat i)
       (kronVec (u_hat i) (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i))))

/-- Definitional unfolding of `posteriorHatVec`. -/
theorem posteriorHatVec_def (α_d : ℝ) (W_z M_z : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (u_hat : Fin N → Fin m → ℝ) :
    posteriorHatVec α_d W_z M_z z ztilde Γ μ u_hat =
      Real.sqrt α_d • ∑ i : Fin N, (Real.sqrt (μ i))⁻¹ •
        (let g_i : Fin N → ℝ := fun r ↦ Γ r i
         vec2 (gramScalarS W_z z ztilde g_i • u_hat i)
           (kronVec (u_hat i) (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)))) := by
  rfl

/-- Complement (prior-informed) posterior sample component `θ̆` in Theorem 4.2
(, lines 476–483). -/
def posteriorBreveVec (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (u_breve : Fin (n - N + 1) → Fin m → ℝ) :
    ThetaIdx m n → ℝ :=
  ∑ k : Fin (n - N + 1),
    vec2 (breveScalarS W_z ztilde (z_breve k) • u_breve k)
      (kronVec (u_breve k) (breveVecY W_z M_z (z_breve k)))

/-- Definitional unfolding of `posteriorBreveVec`. -/
theorem posteriorBreveVec_def (W_z M_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (u_breve : Fin (n - N + 1) → Fin m → ℝ) :
    posteriorBreveVec W_z M_z ztilde z_breve u_breve =
      ∑ k : Fin (n - N + 1),
        vec2 (breveScalarS W_z ztilde (z_breve k) • u_breve k)
          (kronVec (u_breve k) (breveVecY W_z M_z (z_breve k))) := by
  rfl

end SharedFormulasAndComplement

end Papers.arxiv_2402_10957
