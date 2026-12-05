module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng
   Liu, Jianhua Yuan, "A New Adaptive Balanced Augmented Lagrangian Method with Application to
   ISAC Beamforming Design", arXiv:2410.15358 (v1), https://arxiv.org/abs/2410.15358. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15358.CustomizedABALMatrix
public import Papers.arxiv_2410_15358.CustomizedSubproblems
public import PaperLib.Analysis.Matrix.SchurLoewner

import Mathlib.Data.Matrix.Block
import PaperLib.LinearAlgebra.Matrix.TraceInverse

/-!
# Customized ABAL Iteration for ISAC Beamforming and Schur-Complement Dual Inversion

Formalizes Section III-B (`\eqref{equ:customized}`) and Appendix B (`\label{appendix:customized}`,
`\eqref{equ:update:xy:}`, `\eqref{inverse}`) of Wu et al. (`arXiv:2410.15358v1`) under standard
Lean axioms, building on the vectorization and block operators from `CustomizedABALMatrix` and the
closed-form subproblem operators (Lemmas 1 and 2) from `CustomizedSubproblems`.

## Main declarations

* Block normal matrix & Schur inversion: `channelGramSq`, `schurT12`, `schurNormalTopLeft`,
  `schurNormalBotRight`, `schurNormalFromBlocks`, `schurMat`, `balNormalMat_blockD_eq_fromBlocks`,
  `posDef_schurNormalFromBlocks`, `schurMat_ofReal_eq_matrix_schurComplement`,
  `posDef_schurMat_complex`, `posDef_schurMat`, `isUnit_schurMat`, `schurNormalBlockInv`,
  `schurNormalFromBlocks_mul_blockInv`, `balNormalSolve_blockD_eq_schur`, `dualSys_iff_schur`.
* Problem `(6)` to `(1)` & Lemma 1 / Lemma 2 proximal bridges: `beamformingVecObjW`,
  `beamformingVecObjZ`, `beamformingVecObj`,
  `isLinearEqOptimal_beamformingVecObj_iff_isProb2Optimal`, `isProxPoint_beamformingVecObj_iff`,
  `isProxPoint_beamformingVecObjW_iff_eq_projBeamformingSetW`,
  `isProxPoint_beamformingVecObjZ_iff_eq_proxTraceInv`.
* Customized ABAL step & end-to-end equivalence: `customizedWTilde`, `customizedZTilde`,
  `isHermitian_customizedWTilde`, `isHermitian_customizedZTilde`, `customizedEta`,
  `customizedEta_eq_abalEta`, `customizedResidualR`, `customizedResidualMatR`, `customizedMuNext`,
  `customizedLamNext`, `IsCustomizedABALStep`, `isCustomizedABALStep_iff_isABALStep`,
  `isCustomizedABALStep_closedForm_iff_isABALStep`.
* Source discrepancy counterexamples: `customizedMuNextLiteral`,
  `eq11_mu_update_literal_counterexample`, `eq11_H_adjoint_literal_counterexample`.

## Formalization Notes

* Display `\eqref{equ:customized}` (line 363) writes `τ_t r^{t+1}` instead of
  `(K + 2 + θ^2) r^{t+1}` from `\eqref{inverse}` (`eq11_mu_update_literal_counterexample`).
* Display `\eqref{equ:customized}` (lines 357 and 364) writes `Hᴴ Diag(·) H` instead of
  `H Diag(·) Hᴴ = ∑_k (·)_k Q_k` (`eq11_H_adjoint_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2410_15358

open Matrix Complex
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace

variable {N K : ℕ}

/-! ### Section 1: Block Normal Matrix, Schur Complement `L`, and Inverse Formula -/

section SchurInversion

variable (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)

/-- Elementwise squared Gram matrix `|Hᴴ H|^2 ∈ ℝ^{K × K}` with `(i, j)`-entry `|h_iᴴ h_j|^2`. -/
def channelGramSq : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ Complex.normSq (star (h i).ofLp ⬝ᵥ (h j).ofLp)
@[simp, grind =] theorem channelGramSq_apply (i j : Fin K) :
    channelGramSq h i j = Complex.normSq (star (h i).ofLp ⬝ᵥ (h j).ofLp) := by rfl

private lemma trace_channelMat_mul_channelMat (i j : Fin K) :
    ((channelMat (h i))ᴴ * channelMat (h j)).trace = ((channelGramSq h i j : ℝ) : ℂ) := by
  rw [trace_conjTranspose_channelMat_mul, channelGramSq_apply, ← Complex.mul_conj]
  simp only [dotProduct, mulVec, channelMat_apply, Pi.star_apply, map_sum, map_mul,
    Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Off-diagonal coupling block `T_{12} ∈ ℂ^{K × N^2}` with `k`-th row `(ρ_k + 1) vec(Q_k)ᴴ`. -/
noncomputable def schurT12 : Matrix (Fin K) (Fin (N * N)) ℂ :=
  Matrix.of fun k α ↦
    ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * star ((vecMat (channelMat (h k))).ofLp α)
@[simp, grind =] theorem schurT12_apply (k : Fin K) (α : Fin (N * N)) :
    schurT12 h Γ k α =
      ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * star ((vecMat (channelMat (h k))).ofLp α) := by rfl

/-- Top-left block `A_1 A_1ᴴ + |Hᴴ H|^2 + θ^2 I_K` of the regularized normal matrix. -/
noncomputable def schurNormalTopLeft (θ : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦
    (((if i = j then (sinrFactor (Γ i)) ^ 2 * channelGramSq h i i + θ ^ 2 else 0) +
      channelGramSq h i j : ℝ) : ℂ)
@[simp, grind =] theorem schurNormalTopLeft_apply (θ : ℝ) (i j : Fin K) :
    schurNormalTopLeft h Γ θ i j =
      (((if i = j then (sinrFactor (Γ i)) ^ 2 * channelGramSq h i i + θ ^ 2 else 0) +
        channelGramSq h i j : ℝ) : ℂ) := by rfl

/-- Bottom-right scalar block `(K + 2 + θ^2) I_{N^2}` of the regularized normal matrix. -/
def schurNormalBotRight (N K : ℕ) (θ : ℝ) : Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  (((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (N * N)) (Fin (N * N)) ℂ)
theorem schurNormalBotRight_def (N K : ℕ) (θ : ℝ) :
    schurNormalBotRight N K θ =
      (((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (N * N)) (Fin (N * N)) ℂ) := by rfl

private lemma schurDenom_complex_ne_zero (K : ℕ) (θ : ℝ) :
    (((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  have h0 : ((K : ℝ) + 2 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  exact_mod_cast h0

/-- Exact inverse of the scalar bottom-right block `(K + 2 + θ^2) I_{N^2}`. -/
theorem inv_schurNormalBotRight (N K : ℕ) (θ : ℝ) :
    (schurNormalBotRight N K θ)⁻¹ =
      ((((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin (N * N)) (Fin (N * N)) ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [schurNormalBotRight_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one,
    mul_inv_cancel₀ (schurDenom_complex_ne_zero K θ), one_smul]

/-- Block-partitioned regularized normal matrix from Appendix B lines 598–616. -/
noncomputable def schurNormalFromBlocks (θ : ℝ) :
    Matrix (Fin K ⊕ Fin (N * N)) (Fin K ⊕ Fin (N * N)) ℂ :=
  Matrix.fromBlocks (schurNormalTopLeft h Γ θ) (schurT12 h Γ) (schurT12 h Γ)ᴴ
    (schurNormalBotRight N K θ)
theorem schurNormalFromBlocks_def (θ : ℝ) :
    schurNormalFromBlocks h Γ θ =
      Matrix.fromBlocks (schurNormalTopLeft h Γ θ) (schurT12 h Γ) (schurT12 h Γ)ᴴ
        (schurNormalBotRight N K θ) := by rfl

private lemma blockA1_mul_conjTranspose (i j : Fin K) :
    (blockA1 h Γ * (blockA1 h Γ)ᴴ) i j =
      if i = j then (((sinrFactor (Γ i)) ^ 2 * channelGramSq h i i : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, blockA1_apply_finProd]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), Finset.sum_eq_single i.castSucc]
    · simp only [↓reduceIte]
      have hterm : ∀ α : Fin (N * N),
          ((sinrFactor (Γ i) : ℝ) : ℂ) * star ((vecMat (channelMat (h i))).ofLp α) *
            star (((sinrFactor (Γ i) : ℝ) : ℂ) * star ((vecMat (channelMat (h i))).ofLp α)) =
          (((sinrFactor (Γ i)) ^ 2 : ℝ) : ℂ) *
            (star ((vecMat (channelMat (h i))).ofLp α) * (vecMat (channelMat (h i))).ofLp α) :=
        fun α ↦ by rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum, sum_star_vecMat_mul_vecMat, trace_channelMat_mul_channelMat]
      push_cast; ring
    · intro m _ hm; simp [hm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ (hij h0).elim)]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases hm : m = i.castSucc
    · have hmj : m ≠ j.castSucc := fun hc ↦ hij (Fin.castSucc_injective K (hm.symm.trans hc))
      rw [ite_eq_right_iff.mpr (fun h0 ↦ (hmj h0).elim), star_zero, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ (hm h0).elim), zero_mul]

private lemma blockB1_mul_conjTranspose (i j : Fin K) :
    (blockB1 h * (blockB1 h)ᴴ) i j = ((channelGramSq h i j : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, ← trace_channelMat_mul_channelMat h i j, ← sum_star_vecMat_mul_vecMat]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [Matrix.conjTranspose_apply, blockB1_apply, blockB1_apply, star_neg, star_star, neg_mul_neg]

private lemma blockA1_mul_blockA2_conjTranspose (k : Fin K) (α : Fin (N * N)) :
    (blockA1 h Γ * (blockA2 N K)ᴴ) k α =
      ((sinrFactor (Γ k) : ℝ) : ℂ) * star ((vecMat (channelMat (h k))).ofLp α) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, blockA1_apply_finProd, blockA2_apply_finProd]
  rw [Finset.sum_eq_single k.castSucc]
  · simp only [↓reduceIte]; rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro m _ hm; simp [hm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma blockB1_mul_blockB2_conjTranspose (k : Fin K) (α : Fin (N * N)) :
    (blockB1 h * (blockB2 N)ᴴ) k α = star ((vecMat (channelMat (h k))).ofLp α) := by
  rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply, blockB1_apply, blockB2_apply]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα; simp [Ne.symm hβα]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma blockA2_mul_conjTranspose (N K : ℕ) (α β : Fin (N * N)) :
    (blockA2 N K * (blockA2 N K)ᴴ) α β = if α = β then (((K : ℝ) + 1 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, blockA2_apply_finProd]
  have hinner : ∀ _ : Fin (K + 1),
      (∑ γ : Fin (N * N),
        (if α = γ then (1 : ℂ) else 0) * star (if β = γ then (1 : ℂ) else 0)) =
        if α = β then 1 else 0 := fun _ ↦ by
    rw [Finset.sum_eq_single α]
    · by_cases hαβ : α = β <;> simp [hαβ, eq_comm]
    · intro γ _ hγα; simp [Ne.symm hγα]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun m _ ↦ hinner m, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hαβ : α = β <;> simp [hαβ]

/-- Exact block decomposition of `balNormalMat (blockD h Γ) θ` reindexed by `dualIdxEquiv N K`
(Appendix B lines 598–616). -/
theorem balNormalMat_blockD_eq_fromBlocks (θ : ℝ) :
    (balNormalMat (blockD h Γ) θ).submatrix (dualIdxEquiv N K) (dualIdxEquiv N K) =
      schurNormalFromBlocks h Γ θ := by
  have hDD : ∀ r₁ r₂ : Fin (K + N * N),
      (blockD h Γ * (blockD h Γ)ᴴ) r₁ r₂ =
        (blockA h Γ * (blockA h Γ)ᴴ) r₁ r₂ + (blockB h * (blockB h)ᴴ) r₁ r₂ := fun r₁ r₂ ↦ by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (primalIdxEquiv N K), Fintype.sum_sum_type]
    simp only [Matrix.conjTranspose_apply, blockD_apply_inl, blockD_apply_inr, Matrix.mul_apply]
  ext (i | α) (j | β)
  · simp only [Matrix.submatrix_apply, balNormalMat_apply, hDD, schurNormalFromBlocks_def,
      Matrix.fromBlocks_apply₁₁, schurNormalTopLeft_apply]
    have hA : (blockA h Γ * (blockA h Γ)ᴴ) (dualIdxEquiv N K (Sum.inl i))
        (dualIdxEquiv N K (Sum.inl j)) = (blockA1 h Γ * (blockA1 h Γ)ᴴ) i j := by
      simp [Matrix.mul_apply]
    have hB : (blockB h * (blockB h)ᴴ) (dualIdxEquiv N K (Sum.inl i))
        (dualIdxEquiv N K (Sum.inl j)) = (blockB1 h * (blockB1 h)ᴴ) i j := by
      simp [Matrix.mul_apply]
    rw [hA, hB, blockA1_mul_conjTranspose, blockB1_mul_conjTranspose, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]; ring
  · simp only [Matrix.submatrix_apply, balNormalMat_apply, hDD, schurNormalFromBlocks_def,
      Matrix.fromBlocks_apply₁₂, schurT12_apply]
    have hA : (blockA h Γ * (blockA h Γ)ᴴ) (dualIdxEquiv N K (Sum.inl i))
        (dualIdxEquiv N K (Sum.inr β)) = (blockA1 h Γ * (blockA2 N K)ᴴ) i β := by
      simp [Matrix.mul_apply]
    have hB : (blockB h * (blockB h)ᴴ) (dualIdxEquiv N K (Sum.inl i))
        (dualIdxEquiv N K (Sum.inr β)) = (blockB1 h * (blockB2 N)ᴴ) i β := by
      simp [Matrix.mul_apply]
    rw [hA, hB, blockA1_mul_blockA2_conjTranspose, blockB1_mul_blockB2_conjTranspose,
      Matrix.one_apply_ne (by simp)]
    push_cast; ring
  · simp only [Matrix.submatrix_apply, balNormalMat_apply, hDD, schurNormalFromBlocks_def,
      Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, schurT12_apply]
    have hA : (blockA h Γ * (blockA h Γ)ᴴ) (dualIdxEquiv N K (Sum.inr α))
        (dualIdxEquiv N K (Sum.inl j)) = star ((blockA1 h Γ * (blockA2 N K)ᴴ) j α) := by
      rw [← (isHermitian_mul_conjTranspose_self (blockA h Γ)).apply]; simp [Matrix.mul_apply]
    have hB : (blockB h * (blockB h)ᴴ) (dualIdxEquiv N K (Sum.inr α))
        (dualIdxEquiv N K (Sum.inl j)) = star ((blockB1 h * (blockB2 N)ᴴ) j α) := by
      rw [← (isHermitian_mul_conjTranspose_self (blockB h)).apply]; simp [Matrix.mul_apply]
    rw [hA, hB, blockA1_mul_blockA2_conjTranspose, blockB1_mul_blockB2_conjTranspose,
      Matrix.one_apply_ne (by simp), mul_zero, add_zero, star_mul', star_mul', star_star,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  · simp only [Matrix.submatrix_apply, balNormalMat_apply, hDD, schurNormalFromBlocks_def,
      Matrix.fromBlocks_apply₂₂, schurNormalBotRight_def, Matrix.smul_apply, smul_eq_mul]
    have hA : (blockA h Γ * (blockA h Γ)ᴴ) (dualIdxEquiv N K (Sum.inr α))
        (dualIdxEquiv N K (Sum.inr β)) = (blockA2 N K * (blockA2 N K)ᴴ) α β := by
      simp [Matrix.mul_apply]
    have hB : (blockB h * (blockB h)ᴴ) (dualIdxEquiv N K (Sum.inr α))
        (dualIdxEquiv N K (Sum.inr β)) = (blockB2 N * (blockB2 N)ᴴ) α β := by
      simp [Matrix.mul_apply]
    have hB2 : (blockB2 N * (blockB2 N)ᴴ) α β = if α = β then 1 else 0 := by
      rw [blockB2_def, conjTranspose_neg, conjTranspose_one, neg_mul_neg, one_mul, Matrix.one_apply]
    rw [hA, hB, blockA2_mul_conjTranspose, hB2, Matrix.one_apply, Matrix.one_apply]
    by_cases hαβ : α = β <;> simp [hαβ]; ring

/-- For `θ ≠ 0`, `schurNormalFromBlocks h Γ θ` is strictly positive definite. -/
theorem posDef_schurNormalFromBlocks {θ : ℝ} (hθ : θ ≠ 0) :
    (schurNormalFromBlocks h Γ θ).PosDef := by
  rw [← balNormalMat_blockD_eq_fromBlocks]
  exact (posDef_balNormalMat (blockD h Γ) hθ).submatrix (dualIdxEquiv N K).injective

/-- The `K × K` real Schur complement `L = θ^2 I_K + |Hᴴ H|^2 ⊙ (Diag(ρ ⊙ ρ) + S)`
from Section III-B and Appendix B line 619. -/
noncomputable def schurMat (θ : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then θ ^ 2 else 0) +
      channelGramSq h i j *
        ((if i = j then (sinrFactor (Γ i)) ^ 2 else 0) +
          (1 - (sinrFactor (Γ i) + 1) * (sinrFactor (Γ j) + 1) / ((K : ℝ) + 2 + θ ^ 2)))
@[simp, grind =] theorem schurMat_apply (θ : ℝ) (i j : Fin K) :
    schurMat h Γ θ i j =
      (if i = j then θ ^ 2 else 0) +
        channelGramSq h i j *
          ((if i = j then (sinrFactor (Γ i)) ^ 2 else 0) +
            (1 - (sinrFactor (Γ i) + 1) * (sinrFactor (Γ j) + 1) /
              ((K : ℝ) + 2 + θ ^ 2))) := by rfl

private lemma schurT12_mul_conjTranspose (i j : Fin K) :
    (schurT12 h Γ * (schurT12 h Γ)ᴴ) i j =
      (((sinrFactor (Γ i) + 1) * (sinrFactor (Γ j) + 1) * channelGramSq h i j : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ α : Fin (N * N),
      schurT12 h Γ i α * (schurT12 h Γ)ᴴ α j =
        (((sinrFactor (Γ i) + 1) * (sinrFactor (Γ j) + 1) : ℝ) : ℂ) *
          (star ((vecMat (channelMat (h i))).ofLp α) * (vecMat (channelMat (h j))).ofLp α) :=
    fun α ↦ by
      rw [Matrix.conjTranspose_apply, schurT12_apply, schurT12_apply, star_mul', star_star,
        Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_star_vecMat_mul_vecMat, trace_channelMat_mul_channelMat]
  push_cast; ring

/-- Exact identity between `(schurMat h Γ θ).map Complex.ofReal` and `Matrix.schurComplement`. -/
theorem schurMat_ofReal_eq_matrix_schurComplement (θ : ℝ) :
    (schurMat h Γ θ).map Complex.ofReal =
      Matrix.schurComplement (schurNormalTopLeft h Γ θ) (schurT12 h Γ)
        (schurNormalBotRight N K θ) := by
  rw [Matrix.schurComplement_def, inv_schurNormalBotRight, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]
  ext i j
  simp only [Matrix.map_apply, schurMat_apply, Matrix.sub_apply, schurNormalTopLeft_apply,
    Matrix.smul_apply, smul_eq_mul, schurT12_mul_conjTranspose]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- For `θ ≠ 0`, `(schurMat h Γ θ).map Complex.ofReal` is strictly positive definite via
`Matrix.posDef_schurComplement_of_fromBlocks`. -/
theorem posDef_schurMat_complex {θ : ℝ} (hθ : θ ≠ 0) :
    ((schurMat h Γ θ).map Complex.ofReal).PosDef := by
  rw [schurMat_ofReal_eq_matrix_schurComplement]
  exact Matrix.posDef_schurComplement_of_fromBlocks (posDef_schurNormalFromBlocks h Γ hθ)

/-- For `θ ≠ 0`, the real `K × K` Schur complement `schurMat h Γ θ` is strictly positive
definite. -/
theorem posDef_schurMat {θ : ℝ} (hθ : θ ≠ 0) : (schurMat h Γ θ).PosDef := by
  have hC := posDef_schurMat_complex h Γ hθ
  have hHerm : (schurMat h Γ θ).IsHermitian := by
    ext i j; have hij := hC.isHermitian.apply i j
    simp only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal] at hij
    exact Complex.ofReal_injective hij
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hpos := hC.dotProduct_mulVec_pos (x := fun k ↦ (x k : ℂ))
    (fun h0 ↦ hx (funext fun k ↦ Complex.ofReal_injective (congrFun h0 k)))
  have heq : star (fun k ↦ (x k : ℂ)) ⬝ᵥ ((schurMat h Γ θ).map Complex.ofReal *ᵥ fun k ↦ (x k : ℂ))
      = ((star x ⬝ᵥ (schurMat h Γ θ *ᵥ x) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [heq] at hpos; exact_mod_cast hpos

/-- For `θ ≠ 0`, both `schurMat h Γ θ` and its complex embedding are invertible. -/
theorem isUnit_schurMat {θ : ℝ} (hθ : θ ≠ 0) :
    IsUnit (schurMat h Γ θ) ∧ IsUnit ((schurMat h Γ θ).map Complex.ofReal) :=
  ⟨(posDef_schurMat h Γ hθ).isUnit, (posDef_schurMat_complex h Γ hθ).isUnit⟩

/-- For `θ ≠ 0`, inversion of `schurMat h Γ θ` commutes with `Complex.ofReal`. -/
theorem inv_schurMat_map_ofReal {θ : ℝ} (hθ : θ ≠ 0) :
    ((schurMat h Γ θ).map Complex.ofReal)⁻¹ = (schurMat h Γ θ)⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul : (schurMat h Γ θ).map Complex.ofReal * (schurMat h Γ θ)⁻¹.map Complex.ofReal =
      (schurMat h Γ θ * (schurMat h Γ θ)⁻¹).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_schurMat h Γ hθ).isUnit)]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Explicit block inverse matrix from Appendix B line 628. -/
noncomputable def schurNormalBlockInv (θ : ℝ) :
    Matrix (Fin K ⊕ Fin (N * N)) (Fin K ⊕ Fin (N * N)) ℂ :=
  let cInv : ℂ := (((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ)⁻¹
  let LInv : Matrix (Fin K) (Fin K) ℂ := ((schurMat h Γ θ).map Complex.ofReal)⁻¹
  let T : Matrix (Fin K) (Fin (N * N)) ℂ := schurT12 h Γ
  Matrix.fromBlocks LInv (-(cInv • (LInv * T))) (-(cInv • (Tᴴ * LInv)))
    ((cInv ^ 2) • (Tᴴ * LInv * T) + cInv • (1 : Matrix (Fin (N * N)) (Fin (N * N)) ℂ))

/-- Exact matrix block-inverse identity `(A Aᴴ + B Bᴴ + θ^2 I) * M_inv = I` from Appendix B
`\eqref{inverse}` for `θ ≠ 0`. -/
theorem schurNormalFromBlocks_mul_blockInv {θ : ℝ} (hθ : θ ≠ 0) :
    schurNormalFromBlocks h Γ θ * schurNormalBlockInv h Γ θ = 1 := by
  set c : ℂ := (((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ)
  have hc : c ≠ 0 := schurDenom_complex_ne_zero K θ
  set Lc : Matrix (Fin K) (Fin K) ℂ := (schurMat h Γ θ).map Complex.ofReal
  set T : Matrix (Fin K) (Fin (N * N)) ℂ := schurT12 h Γ
  change Matrix.fromBlocks (schurNormalTopLeft h Γ θ) T Tᴴ (c • 1) *
    Matrix.fromBlocks Lc⁻¹ (-(c⁻¹ • (Lc⁻¹ * T))) (-(c⁻¹ • (Tᴴ * Lc⁻¹)))
      ((c⁻¹ ^ 2) • (Tᴴ * Lc⁻¹ * T) + c⁻¹ • 1) = 1
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hLL : Lc * Lc⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_schurMat_complex h Γ hθ).isUnit)
  have hA : schurNormalTopLeft h Γ θ = Lc + c⁻¹ • (T * Tᴴ) := by
    have hsc := schurMat_ofReal_eq_matrix_schurComplement h Γ θ
    rw [Matrix.schurComplement_def, inv_schurNormalBotRight, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul] at hsc
    exact eq_add_of_sub_eq hsc.symm
  congr 1
  · rw [hA, Matrix.add_mul, hLL, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, add_neg_cancel_right]
  · rw [hA, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, ← Matrix.mul_assoc, hLL,
      Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, smul_add, neg_add, smul_smul, show c⁻¹ * c⁻¹ = c⁻¹ ^ 2 from (sq c⁻¹).symm]
    simp only [Matrix.mul_assoc]; abel
  · rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hc, one_smul, add_neg_cancel]
  · rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul,
      smul_smul, sq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, one_smul]
    simp only [Matrix.mul_assoc]; abel

/-- Action of `schurT12 h Γ` on `vecMat R`: the `k`-th entry is `(ρ_k + 1) (Hᴴ R H)_{k,k}`. -/
theorem schurT12_mulVec_vecMat (R : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    (schurT12 h Γ *ᵥ (vecMat R).ofLp) k =
      ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * ((channelStack h)ᴴ * R * channelStack h) k k := by
  rw [channelStack_conjTranspose_mul_mul_diag, ← sum_star_vecMat_mul_vecMat,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [schurT12_apply, mul_assoc]

/-- Action of `(schurT12 h Γ)ᴴ` on `q : Fin K → ℂ` matricizes to `H Diag((ρ + 1) ⊙ q) Hᴴ`. -/
theorem matOfVec_schurT12_conjTranspose_mulVec (q : Fin K → ℂ) :
    matOfVec (WithLp.toLp 2 ((schurT12 h Γ)ᴴ *ᵥ q)) =
      channelStack h * Matrix.diagonal (fun k ↦ ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * q k) *
        (channelStack h)ᴴ := by
  rw [channelStack_mul_diagonal_mul_conjTranspose]
  ext i j; simp only [matOfVec_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    schurT12_apply, vecMat_ofLp_matIdxEquiv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]; ring

/-- Exact block-inversion vector formula `\eqref{inverse}` for `balNormalSolve (blockD h Γ) θ`. -/
theorem balNormalSolve_blockD_eq_schur {θ : ℝ} (hθ : θ ≠ 0) (r : Fin K → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    let cInv : ℂ := (((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ)⁻¹
    let q : Fin K → ℂ :=
      ((schurMat h Γ θ).map Complex.ofReal)⁻¹ *ᵥ (r - cInv • (schurT12 h Γ *ᵥ (vecMat R).ofLp))
    balNormalSolve (blockD h Γ) θ (vecDual r R) =
      vecDual q (cInv • (R - channelStack h *
        Matrix.diagonal (fun k ↦ ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * q k) *
          (channelStack h)ᴴ)) := by
  intro cInv q; symm; rw [← matVec_balNormalMat_eq_iff (blockD h Γ) hθ]
  set c : ℂ := (((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ)
  have hc : c ≠ 0 := schurDenom_complex_ne_zero K θ
  set Lc : Matrix (Fin K) (Fin K) ℂ := (schurMat h Γ θ).map Complex.ofReal
  set T : Matrix (Fin K) (Fin (N * N)) ℂ := schurT12 h Γ
  set Q : Matrix (Fin N) (Fin N) ℂ := cInv • (R - channelStack h *
    Matrix.diagonal (fun k ↦ ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * q k) * (channelStack h)ᴴ)
  have hQvec : (vecMat Q).ofLp = cInv • ((vecMat R).ofLp - Tᴴ *ᵥ q) := by
    have hT : vecMat (channelStack h *
        Matrix.diagonal (fun k ↦ ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * q k) * (channelStack h)ᴴ) =
        WithLp.toLp 2 (Tᴴ *ᵥ q) := by
      rw [← matOfVec_schurT12_conjTranspose_mulVec h Γ q, vecMat_matOfVec]
    ext α; simp only [Q, vecMat_smul_complex, vecMat_sub, hT, PiLp.smul_apply, PiLp.sub_apply]; rfl
  have hLL : Lc * Lc⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_schurMat_complex h Γ hθ).isUnit)
  have hA : schurNormalTopLeft h Γ θ = Lc + cInv • (T * Tᴴ) := by
    have hsc := schurMat_ofReal_eq_matrix_schurComplement h Γ θ
    rw [Matrix.schurComplement_def, inv_schurNormalBotRight, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul] at hsc
    exact eq_add_of_sub_eq hsc.symm
  have hsub : ∀ s₁ s₂, balNormalMat (blockD h Γ) θ (dualIdxEquiv N K s₁) (dualIdxEquiv N K s₂) =
      schurNormalFromBlocks h Γ θ s₁ s₂ := fun s₁ s₂ ↦ by
    rw [← balNormalMat_blockD_eq_fromBlocks h Γ θ]; rfl
  ext idx; rcases (dualIdxEquiv N K).surjective idx with ⟨k | α, rfl⟩
  · rw [matVec_apply, vecDual_ofLp_inl, Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp (dualIdxEquiv N K), Fintype.sum_sum_type]
    simp only [vecDual_ofLp_inl, vecDual_ofLp_inr, hsub, schurNormalFromBlocks_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    change (schurNormalTopLeft h Γ θ *ᵥ q) k + (T *ᵥ (vecMat Q).ofLp) k = r k
    rw [hA, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQvec,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.sub_apply]
    have hLq : (Lc *ᵥ q) k = r k - cInv * (T *ᵥ (vecMat R).ofLp) k := by
      have : Lc *ᵥ q = r - cInv • (T *ᵥ (vecMat R).ofLp) := by
        change Lc *ᵥ (Lc⁻¹ *ᵥ (r - cInv • (T *ᵥ (vecMat R).ofLp))) = _
        rw [Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec]
      simpa using congrFun this k
    rw [hLq]; simp only [smul_eq_mul]; ring
  · rw [matVec_apply, vecDual_ofLp_inr, Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp (dualIdxEquiv N K), Fintype.sum_sum_type]
    simp only [vecDual_ofLp_inl, vecDual_ofLp_inr, hsub, schurNormalFromBlocks_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    change (Tᴴ *ᵥ q) α + (schurNormalBotRight N K θ *ᵥ (vecMat Q).ofLp) α = (vecMat R).ofLp α
    rw [schurNormalBotRight_def, Matrix.smul_mulVec, Matrix.one_mulVec, hQvec, smul_smul]
    change (Tᴴ *ᵥ q) α + ((c * cInv) • ((vecMat R).ofLp - Tᴴ *ᵥ q)) α = (vecMat R).ofLp α
    rw [mul_inv_cancel₀ hc, one_smul, Pi.sub_apply]; ring

/-- Exact equivalence between `(D Dᴴ + θ^2 I) [dμ; vec(dΛ)] = τ⁻¹ [r; vec(R)]` and the repaired
Schur-complement formulas for `dμ` and `dΛ`. -/
theorem dualSys_iff_schur {θ τ : ℝ} (hθ : θ ≠ 0) (hτ : τ ≠ 0)
    (dμ r : Fin K → ℂ) (dΛ R : Matrix (Fin N) (Fin N) ℂ) :
    matVec (balNormalMat (blockD h Γ) θ) (vecDual dμ dΛ) = (τ⁻¹ : ℝ) • vecDual r R ↔
      dμ = (((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) : ℂ) •
        (((schurMat h Γ θ).map Complex.ofReal)⁻¹ *ᵥ
          ((((K : ℝ) + 2 + θ ^ 2 : ℝ) : ℂ) • r -
            fun k ↦ ((channelStack h)ᴴ * R * channelStack h) k k *
              ((sinrFactor (Γ k) + 1 : ℝ) : ℂ))) ∧
      dΛ = (((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) : ℂ) •
        (R - (τ : ℂ) • (channelStack h *
          Matrix.diagonal (fun k ↦ dμ k * ((sinrFactor (Γ k) + 1 : ℝ) : ℂ)) *
            (channelStack h)ᴴ)) := by
  set c : ℝ := (K : ℝ) + 2 + θ ^ 2
  have hcC : (c : ℂ) ≠ 0 := schurDenom_complex_ne_zero K θ
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  rw [matVec_balNormalMat_eq_iff (blockD h Γ) hθ, balNormalSolve_smul,
    balNormalSolve_blockD_eq_schur h Γ hθ r R]
  set q : Fin K → ℂ :=
    ((schurMat h Γ θ).map Complex.ofReal)⁻¹ *ᵥ (r - (c : ℂ)⁻¹ • (schurT12 h Γ *ᵥ (vecMat R).ofLp))
  rw [← vecDual_smul, vecDual_eq_iff]
  have hq_eq : (τ⁻¹ : ℝ) • q =
      (((τ * c)⁻¹ : ℝ) : ℂ) • (((schurMat h Γ θ).map Complex.ofReal)⁻¹ *ᵥ
        ((c : ℂ) • r - fun k ↦ ((channelStack h)ᴴ * R * channelStack h) k k *
          ((sinrFactor (Γ k) + 1 : ℝ) : ℂ))) := by
    have hinner : r - (c : ℂ)⁻¹ • (schurT12 h Γ *ᵥ (vecMat R).ofLp) =
        (c : ℂ)⁻¹ • ((c : ℂ) • r - fun k ↦ ((channelStack h)ᴴ * R * channelStack h) k k *
          ((sinrFactor (Γ k) + 1 : ℝ) : ℂ)) := by
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, schurT12_mulVec_vecMat]
      field_simp [hcC]
    change ((τ⁻¹ : ℝ) : ℂ) • q = _
    simp only [q, hinner, Matrix.mulVec_smul, smul_smul]; congr 1; push_cast; rw [mul_inv]
  rw [hq_eq]
  have hΛ_eq : dμ = (((τ * c)⁻¹ : ℝ) : ℂ) • (((schurMat h Γ θ).map Complex.ofReal)⁻¹ *ᵥ
        ((c : ℂ) • r - fun k ↦ ((channelStack h)ᴴ * R * channelStack h) k k *
          ((sinrFactor (Γ k) + 1 : ℝ) : ℂ))) →
      (τ⁻¹ : ℝ) • ((c : ℂ)⁻¹ • (R - channelStack h *
          Matrix.diagonal (fun k ↦ ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * q k) *
            (channelStack h)ᴴ)) =
        (((τ * c)⁻¹ : ℝ) : ℂ) • (R - (τ : ℂ) • (channelStack h *
            Matrix.diagonal (fun k ↦ dμ k * ((sinrFactor (Γ k) + 1 : ℝ) : ℂ)) *
              (channelStack h)ᴴ)) := fun hdμ ↦ by
    have hdiag : (fun k ↦ ((sinrFactor (Γ k) + 1 : ℝ) : ℂ) * q k) =
        (τ : ℂ) • (fun k ↦ dμ k * ((sinrFactor (Γ k) + 1 : ℝ) : ℂ)) := by
      ext k; have hk : dμ k = ((τ⁻¹ : ℝ) : ℂ) * q k := by rw [hdμ, ← hq_eq]; rfl
      simp only [Pi.smul_apply, smul_eq_mul, hk]; push_cast; field_simp [hτC]
    rw [hdiag, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    congr 1; push_cast; rw [mul_inv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (hΛ_eq h1)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (hΛ_eq h1).symm⟩⟩

end SchurInversion

/-! ### Section 2: Vectorized Objective, Problem `(6)` Bridge, and Proximal Maps -/

/-- Indicator objective `f_1(x) = I_{𝒲}(unvecW x)` on vectorized `W`-blocks. -/
noncomputable def beamformingVecObjW (PT : ℝ)
    (x : EuclideanSpace ℂ (Fin ((K + 1) * (N * N)))) : EReal :=
  Optimization.erealIndicator (beamformingSetW (N := N) (K := K) PT) (unvecW x)
theorem beamformingVecObjW_def (PT : ℝ) (x : EuclideanSpace ℂ (Fin ((K + 1) * (N * N)))) :
    beamformingVecObjW PT x =
      Optimization.erealIndicator (beamformingSetW (N := N) (K := K) PT) (unvecW x) := by rfl
@[simp, grind =] theorem beamformingVecObjW_vecW (PT : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    beamformingVecObjW PT (vecW W) = Optimization.erealIndicator (beamformingSetW PT) W := by
  rw [beamformingVecObjW_def, unvecW_vecW]

/-- Trace-inverse objective `f_2(y) = tr(mat(y)⁻¹) + I_{ℍ_{++}}(mat(y))` on vectorized `Z`. -/
noncomputable def beamformingVecObjZ (y : EuclideanSpace ℂ (Fin (N * N))) : EReal :=
  @ite EReal (matOfVec y).PosDef (Classical.propDecidable _)
    ((traceInvObj (matOfVec y) : ℝ) : EReal) ⊤
theorem beamformingVecObjZ_def (y : EuclideanSpace ℂ (Fin (N * N))) :
    beamformingVecObjZ y = @ite EReal (matOfVec y).PosDef (Classical.propDecidable _)
      ((traceInvObj (matOfVec y) : ℝ) : EReal) ⊤ := by rfl
@[simp, grind =] theorem beamformingVecObjZ_vecMat (Z : Matrix (Fin N) (Fin N) ℂ) :
    beamformingVecObjZ (vecMat Z) =
      @ite EReal Z.PosDef (Classical.propDecidable _) ((traceInvObj Z : ℝ) : EReal) ⊤ := by
  rw [beamformingVecObjZ_def, matOfVec_vecMat]

/-- Separable vectorized objective `f(u) = f_1(x) + f_2(y)` for problem `(6)` (`\eqref{eq:prob2}`)
on `EuclideanSpace ℂ (Fin ((K + 2) * (N * N)))`. -/
noncomputable def beamformingVecObj (PT : ℝ)
    (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N)))) : EReal :=
  Optimization.erealIndicator (beamformingSetW (N := N) (K := K) PT) (unvecPrimalW u) +
    @ite EReal (unvecPrimalZ u).PosDef (Classical.propDecidable _)
      ((traceInvObj (unvecPrimalZ u) : ℝ) : EReal) ⊤
theorem beamformingVecObj_def (PT : ℝ) (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N)))) :
    beamformingVecObj PT u =
      Optimization.erealIndicator (beamformingSetW (N := N) (K := K) PT) (unvecPrimalW u) +
        @ite EReal (unvecPrimalZ u).PosDef (Classical.propDecidable _)
          ((traceInvObj (unvecPrimalZ u) : ℝ) : EReal) ⊤ := by rfl
@[simp, grind =] theorem beamformingVecObj_vecPrimal (PT : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    beamformingVecObj PT (vecPrimal W Z) =
      beamformingVecObjW PT (vecW W) + beamformingVecObjZ (vecMat Z) := by
  rw [beamformingVecObj_def, unvecPrimalW_vecPrimal, unvecPrimalZ_vecPrimal,
    beamformingVecObjW_vecW, beamformingVecObjZ_vecMat]

private lemma ereal_add_ne_bot_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all [← EReal.coe_add]

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all [← EReal.coe_add]

private lemma ereal_le_of_add_coe_le_add_coe {a b : EReal} {c : ℝ}
    (h : a + (c : EReal) ≤ b + (c : EReal)) : a ≤ b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp_all [← EReal.coe_add, EReal.bot_add]

private lemma beamformingVecObjW_ne_bot (PT : ℝ)
    (x : EuclideanSpace ℂ (Fin ((K + 1) * (N * N)))) : beamformingVecObjW PT x ≠ ⊥ := by
  rw [beamformingVecObjW_def]; exact Optimization.erealIndicator_ne_bot _ _

private lemma beamformingVecObjZ_ne_bot (y : EuclideanSpace ℂ (Fin (N * N))) :
    beamformingVecObjZ y ≠ ⊥ := by
  rw [beamformingVecObjZ_def]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]

private lemma beamformingVecObj_ne_bot (PT : ℝ)
    (u : EuclideanSpace ℂ (Fin ((K + 2) * (N * N)))) : beamformingVecObj PT u ≠ ⊥ := by
  rw [← vecPrimal_unvecPrimal u, beamformingVecObj_vecPrimal]
  exact ereal_add_ne_bot_of_ne_bot (beamformingVecObjW_ne_bot PT _) (beamformingVecObjZ_ne_bot _)

private lemma beamformingVecObjZ_of_posDef {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosDef) :
    beamformingVecObjZ (vecMat Z) = ((traceInvObj Z : ℝ) : EReal) := by
  rw [beamformingVecObjZ_vecMat]; cases Classical.propDecidable Z.PosDef with
  | isTrue _ => rfl | isFalse hn => exact (hn hZ).elim

private lemma beamformingVecObjZ_of_not_posDef {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : ¬ Z.PosDef) :
    beamformingVecObjZ (vecMat Z) = ⊤ := by
  rw [beamformingVecObjZ_vecMat]; cases Classical.propDecidable Z.PosDef with
  | isTrue hp => exact (hZ hp).elim | isFalse _ => rfl

private lemma beamformingVecObjW_ne_top_iff (PT : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    beamformingVecObjW PT (vecW W) ≠ ⊤ ↔ W ∈ beamformingSetW PT := by
  rw [beamformingVecObjW_vecW, ne_eq, Optimization.erealIndicator_eq_top_iff, not_not]

private lemma beamformingVecObjZ_ne_top_iff (Z : Matrix (Fin N) (Fin N) ℂ) :
    beamformingVecObjZ (vecMat Z) ≠ ⊤ ↔ Z.PosDef := by
  by_cases hZ : Z.PosDef
  · rw [beamformingVecObjZ_of_posDef hZ]; exact ⟨fun _ ↦ hZ, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [beamformingVecObjZ_of_not_posDef hZ]; simp [hZ]

private lemma beamformingVecObj_vecPrimal_of_mem {PT : ℝ}
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} {Z : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ beamformingSetW PT) (hZ : Z.PosDef) :
    beamformingVecObj PT (vecPrimal W Z) = ((traceInvObj Z : ℝ) : EReal) := by
  rw [beamformingVecObj_vecPrimal, beamformingVecObjW_vecW, Optimization.erealIndicator_of_mem hW,
    zero_add, beamformingVecObjZ_of_posDef hZ]

private lemma matVec_blockD_vecPrimal_eq_blockRHS_iff
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ) (σC2 : ℝ)
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} {Z : Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k : Fin (K + 1), (W k).IsHermitian) (hZ : Z.IsHermitian) :
    matVec (blockD h Γ) (vecPrimal W Z) = blockRHS N K σC2 ↔
      (∀ k : Fin K, opA h Γ W Z k = σC2) ∧ opB W Z = 0 := by
  rw [← sub_eq_zero, matVec_blockD_vecPrimal h Γ σC2 hW hZ, ← vecDual_zero, vecDual_eq_iff]
  refine and_congr ⟨fun h0 k ↦ ?_, fun h0 ↦ funext fun k ↦ by simp [h0 k]⟩ Iff.rfl
  have hk := congrFun h0 k; simp only [Pi.zero_apply, Complex.ofReal_eq_zero, sub_eq_zero] at hk
  exact hk

/-- Exact optimality equivalence between the vectorized linear-equality problem
`IsLinearEqOptimal (beamformingVecObj PT) (blockD h Γ) (blockRHS N K σC2) (vecPrimal W Z)` and the
auxiliary-variable splitting problem `IsProb2Optimal h Γ σC2 PT W Z`. -/
theorem isLinearEqOptimal_beamformingVecObj_iff_isProb2Optimal
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ) (σC2 PT : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    IsLinearEqOptimal (beamformingVecObj PT) (blockD h Γ) (blockRHS N K σC2) (vecPrimal W Z) ↔
      IsProb2Optimal h Γ σC2 PT W Z := by
  rw [isLinearEqOptimal_def, isProb2Optimal_def]
  have hFeasIff : ∀ (W' : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
      (Z' : Matrix (Fin N) (Fin N) ℂ),
      (matVec (blockD h Γ) (vecPrimal W' Z') = blockRHS N K σC2 ∧
        beamformingVecObj PT (vecPrimal W' Z') ≠ ⊤) ↔
        IsProb2Feasible h Γ σC2 PT W' Z' := fun W' Z' ↦ by
    rw [beamformingVecObj_vecPrimal,
      ereal_add_ne_top_iff (beamformingVecObjW_ne_bot PT _) (beamformingVecObjZ_ne_bot _),
      beamformingVecObjW_ne_top_iff, beamformingVecObjZ_ne_top_iff, isProb2Feasible_def]
    constructor
    · rintro ⟨hEq, hW', hZ'⟩
      have hLin := (matVec_blockD_vecPrimal_eq_blockRHS_iff h Γ σC2
        (fun k ↦ ((mem_beamformingSetW_iff PT W').mp hW').1 k |>.isHermitian)
        hZ'.isHermitian).mp hEq
      exact ⟨hW', hZ', hLin.1, hLin.2⟩
    · rintro ⟨hW', hZ', hA, hB⟩
      exact ⟨(matVec_blockD_vecPrimal_eq_blockRHS_iff h Γ σC2
        (fun k ↦ ((mem_beamformingSetW_iff PT W').mp hW').1 k |>.isHermitian)
        hZ'.isHermitian).mpr ⟨hA, hB⟩, hW', hZ'⟩
  constructor
  · rintro ⟨hEq, _, hTop, hMin⟩
    have hFeas : IsProb2Feasible h Γ σC2 PT W Z := (hFeasIff W Z).mp ⟨hEq, hTop⟩
    obtain ⟨hWmem, hZpd, _, _⟩ := (isProb2Feasible_def h Γ σC2 PT W Z).mp hFeas
    refine ⟨hFeas, fun W' Z' hFeas' ↦ ?_⟩
    obtain ⟨hW'mem, hZ'pd, _, _⟩ := (isProb2Feasible_def h Γ σC2 PT W' Z').mp hFeas'
    have hle := hMin (vecPrimal W' Z') ((hFeasIff W' Z').mpr hFeas').1
    rw [beamformingVecObj_vecPrimal_of_mem hWmem hZpd,
      beamformingVecObj_vecPrimal_of_mem hW'mem hZ'pd, EReal.coe_le_coe_iff] at hle
    exact hle
  · rintro ⟨hFeas, hMin⟩
    obtain ⟨hEq, hTop⟩ := (hFeasIff W Z).mpr hFeas
    obtain ⟨hWmem, hZpd, _, _⟩ := (isProb2Feasible_def h Γ σC2 PT W Z).mp hFeas
    refine ⟨hEq, beamformingVecObj_ne_bot PT _, hTop, fun u hu ↦ ?_⟩
    by_cases huTop : beamformingVecObj PT u = ⊤
    · rw [huTop]; exact le_top
    · rw [← vecPrimal_unvecPrimal u] at hu huTop ⊢
      have hFeas' := (hFeasIff (unvecPrimalW u) (unvecPrimalZ u)).mp ⟨hu, huTop⟩
      obtain ⟨hW'mem, hZ'pd, _, _⟩ :=
        (isProb2Feasible_def h Γ σC2 PT (unvecPrimalW u) (unvecPrimalZ u)).mp hFeas'
      rw [beamformingVecObj_vecPrimal_of_mem hWmem hZpd,
        beamformingVecObj_vecPrimal_of_mem hW'mem hZ'pd, EReal.coe_le_coe_iff]
      exact hMin (unvecPrimalW u) (unvecPrimalZ u) hFeas'

/-- Exact proximal decoupling for `beamformingVecObj PT`: `IsProxPoint` on `(W, Z)` splits into
independent proximal steps on `W` and `Z`. -/
theorem isProxPoint_beamformingVecObj_iff (PT τ : ℝ)
    (WTilde WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (ZTilde ZNext : Matrix (Fin N) (Fin N) ℂ) :
    IsProxPoint (beamformingVecObj PT) τ (vecPrimal WTilde ZTilde) (vecPrimal WNext ZNext) ↔
      IsProxPoint (beamformingVecObjW PT) τ (vecW WTilde) (vecW WNext) ∧
      IsProxPoint beamformingVecObjZ τ (vecMat ZTilde) (vecMat ZNext) := by
  simp only [isProxPoint_def, Optimization.mem_erealSubdifferential_iff,
    beamformingVecObj_vecPrimal]
  have hWbot : beamformingVecObjW PT (vecW WNext) ≠ ⊥ := beamformingVecObjW_ne_bot PT _
  have hZbot : beamformingVecObjZ (vecMat ZNext) ≠ ⊥ := beamformingVecObjZ_ne_bot _
  have hinner : ∀ (W' : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z' : Matrix (Fin N) (Fin N) ℂ),
      ⟪(τ⁻¹ : ℝ) • (vecPrimal WTilde ZTilde - vecPrimal WNext ZNext),
          vecPrimal W' Z' - vecPrimal WNext ZNext⟫_ℝ =
        ⟪(τ⁻¹ : ℝ) • (vecW WTilde - vecW WNext), vecW W' - vecW WNext⟫_ℝ +
        ⟪(τ⁻¹ : ℝ) • (vecMat ZTilde - vecMat ZNext), vecMat Z' - vecMat ZNext⟫_ℝ := fun W' Z' ↦ by
    rw [← vecPrimal_sub, ← vecPrimal_sub, ← vecPrimal_smul, inner_vecPrimal_real,
      ← vecW_sub, ← vecW_sub, ← vecW_smul, inner_vecW_real,
      ← vecMat_sub, ← vecMat_sub, ← vecMat_smul, inner_vecMat_real]
  constructor
  · rintro ⟨_, htop, hle⟩
    obtain ⟨hWtop, hZtop⟩ := (ereal_add_ne_top_iff hWbot hZbot).mp htop
    refine ⟨⟨hWbot, hWtop, fun x' ↦ ?_⟩, ⟨hZbot, hZtop, fun y' ↦ ?_⟩⟩
    · have h1 := hle (vecPrimal (unvecW x') ZNext)
      rw [beamformingVecObj_vecPrimal, vecW_unvecW, hinner, sub_self, inner_zero_right,
        add_zero, ← EReal.coe_toReal hZtop hZbot] at h1
      refine ereal_le_of_add_coe_le_add_coe (c := (beamformingVecObjZ (vecMat ZNext)).toReal) ?_
      simpa [add_assoc, add_comm, add_left_comm] using h1
    · have h1 := hle (vecPrimal WNext (matOfVec y'))
      rw [beamformingVecObj_vecPrimal, vecMat_matOfVec, hinner, sub_self, inner_zero_right,
        zero_add, ← EReal.coe_toReal hWtop hWbot] at h1
      refine ereal_le_of_add_coe_le_add_coe (c := (beamformingVecObjW PT (vecW WNext)).toReal) ?_
      simpa [add_assoc, add_comm, add_left_comm] using h1
  · rintro ⟨⟨_, hWtop, hWle⟩, ⟨_, hZtop, hZle⟩⟩
    refine ⟨ereal_add_ne_bot_of_ne_bot hWbot hZbot,
      (ereal_add_ne_top_iff hWbot hZbot).mpr ⟨hWtop, hZtop⟩, fun w ↦ ?_⟩
    rw [← vecPrimal_unvecPrimal w, beamformingVecObj_vecPrimal, hinner, EReal.coe_add]
    have hsum := add_le_add (hWle (vecW (unvecPrimalW w))) (hZle (vecMat (unvecPrimalZ w)))
    rw [← EReal.coe_toReal hWtop hWbot, ← EReal.coe_toReal hZtop hZbot] at hsum ⊢
    simpa [← EReal.coe_add, add_assoc, add_comm, add_left_comm] using hsum

private lemma nonpos_of_le_mul_for_Ioo {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t < 1 → δ ≤ t * C) : δ ≤ 0 := by
  by_contra hlt; push Not at hlt
  set t : ℝ := min (1 / 2) (δ / (2 * (C + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hlt (by linarith))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htC : t * C ≤ (δ / (2 * (C + 1))) * C :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hC
  have hlt2 : (δ / (2 * (C + 1))) * C < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1))]; nlinarith
  linarith [h t ht0 ht1]

/-- Exact characterization of the `W`-block proximal step via `projBeamformingSetW`: for `0 < PT`,
`0 < N`, `0 < τ`, and Hermitian `WTilde`, `IsProxPoint (beamformingVecObjW PT) τ (vecW WTilde)`
holds at `vecW WNext` iff `WNext = projBeamformingSetW PT WTilde`. -/
theorem isProxPoint_beamformingVecObjW_iff_eq_projBeamformingSetW {PT τ : ℝ}
    (hPT : 0 < PT) (hN : 0 < N) (hτ : 0 < τ)
    {WTilde : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hWTilde : ∀ k : Fin (K + 1), (WTilde k).IsHermitian)
    (WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) :
    IsProxPoint (beamformingVecObjW PT) τ (vecW WTilde) (vecW WNext) ↔
      WNext = projBeamformingSetW PT WTilde := by
  set WStar := projBeamformingSetW PT WTilde
  have hWStar_mem : WStar ∈ beamformingSetW PT :=
    projBeamformingSetW_mem_beamformingSetW hPT hN hWTilde
  constructor
  · intro hProx
    have hWNext_mem : WNext ∈ beamformingSetW PT :=
      (beamformingVecObjW_ne_top_iff PT WNext).mp
        (Optimization.mem_erealSubdifferential_iff.mp hProx).2.1
    have hmin := isProxPoint_minimizes hProx hτ (vecW WStar)
    rw [beamformingVecObjW_vecW, Optimization.erealIndicator_of_mem hWNext_mem, zero_add,
      beamformingVecObjW_vecW, Optimization.erealIndicator_of_mem hWStar_mem, zero_add,
      EReal.coe_le_coe_iff] at hmin
    have hnorm_le : ‖vecW WNext - vecW WTilde‖ ^ 2 ≤ ‖vecW WStar - vecW WTilde‖ ^ 2 :=
      le_of_mul_le_mul_left hmin (by positivity : (0 : ℝ) < 1 / (2 * τ))
    rw [← vecW_sub, norm_vecW_sq, ← vecW_sub, norm_vecW_sq] at hnorm_le
    exact (projBeamformingSetW_unique hPT hN hWTilde hWNext_mem).mp
      (le_antisymm hnorm_le (projBeamformingSetW_isMinOn hPT hN hWTilde hWNext_mem))
  · rintro rfl
    rw [isProxPoint_def, Optimization.mem_erealSubdifferential_iff]
    refine ⟨beamformingVecObjW_ne_bot PT _,
      (beamformingVecObjW_ne_top_iff PT WStar).mpr hWStar_mem, fun x ↦ ?_⟩
    rw [beamformingVecObjW_vecW, Optimization.erealIndicator_of_mem hWStar_mem, zero_add,
      ← vecW_unvecW x]
    set W := unvecW x
    by_cases hW : W ∈ beamformingSetW PT
    · rw [beamformingVecObjW_vecW, Optimization.erealIndicator_of_mem hW,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff, real_inner_smul_left]
      obtain ⟨hWStar_psd, hWStar_pow⟩ := (mem_beamformingSetW_iff PT WStar).mp hWStar_mem
      obtain ⟨hW_psd, hW_pow⟩ := (mem_beamformingSetW_iff PT W).mp hW
      have h2le : 2 * ⟪vecW WTilde - vecW WStar, vecW W - vecW WStar⟫_ℝ ≤ 0 := by
        refine nonpos_of_le_mul_for_Ioo (sq_nonneg ‖vecW W - vecW WStar‖) fun t ht0 ht1 ↦ ?_
        set Wt : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ := (1 - t) • WStar + t • W
        have hWt_mem : Wt ∈ beamformingSetW PT := by
          rw [mem_beamformingSetW_iff]
          refine ⟨fun k ↦ (posSemidef_real_smul (hWStar_psd k) (by linarith)).add
            (posSemidef_real_smul (hW_psd k) ht0.le), ?_⟩
          rw [totalPower_def]
          have hsum : (∑ k : Fin (K + 1), ((Wt k).trace).re) =
              (1 - t) * totalPower WStar + t * totalPower W := by
            simp only [Wt, Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul,
              Complex.add_re, Complex.smul_re, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, totalPower_def]
          rw [hsum, hWStar_pow, hW_pow]; ring
        have hmin := projBeamformingSetW_isMinOn hPT hN hWTilde hWt_mem
        have hsq1 : ∑ k : Fin (K + 1), hermInner (WStar k - WTilde k) (WStar k - WTilde k) =
            ‖vecW WStar - vecW WTilde‖ ^ 2 := by rw [← vecW_sub, norm_vecW_sq]; rfl
        have hsq2 : ∑ k : Fin (K + 1), hermInner (Wt k - WTilde k) (Wt k - WTilde k) =
            ‖vecW Wt - vecW WTilde‖ ^ 2 := by rw [← vecW_sub, norm_vecW_sq]; rfl
        rw [hsq1, hsq2] at hmin
        have hWt_vec : vecW Wt - vecW WTilde =
            (vecW WStar - vecW WTilde) + t • (vecW W - vecW WStar) := by
          dsimp only [Wt]; rw [vecW_add, vecW_smul, vecW_smul, sub_smul, one_smul, smul_sub]; abel
        rw [hWt_vec, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, ← neg_sub (vecW WTilde) (vecW WStar), inner_neg_left] at hmin
        exact le_of_mul_le_mul_left (by linarith :
          t * (2 * ⟪vecW WTilde - vecW WStar, vecW W - vecW WStar⟫_ℝ) ≤
            t * (t * ‖vecW W - vecW WStar‖ ^ 2)) ht0
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hτ.le) (by linarith)
    · rw [beamformingVecObjW_vecW, Optimization.erealIndicator_of_notMem hW]; exact le_top

/-- Exact characterization of the `Z`-block proximal step via `proxTraceInv`: for `0 < τ` and
Hermitian `ZTilde`, `IsProxPoint beamformingVecObjZ τ (vecMat ZTilde) (vecMat ZNext)` holds iff
`ZNext = proxTraceInv τ ZTilde`. -/
theorem isProxPoint_beamformingVecObjZ_iff_eq_proxTraceInv {τ : ℝ} (hτ : 0 < τ)
    {ZTilde : Matrix (Fin N) (Fin N) ℂ} (hZTilde : ZTilde.IsHermitian)
    (ZNext : Matrix (Fin N) (Fin N) ℂ) :
    IsProxPoint beamformingVecObjZ τ (vecMat ZTilde) (vecMat ZNext) ↔
      ZNext = proxTraceInv τ ZTilde := by
  set ZStar := proxTraceInv τ ZTilde
  have hZStar_pd : ZStar.PosDef := proxTraceInv_posDef hZTilde hτ
  constructor
  · intro hProx
    have hZNext_pd : ZNext.PosDef :=
      (beamformingVecObjZ_ne_top_iff ZNext).mp
        (Optimization.mem_erealSubdifferential_iff.mp hProx).2.1
    have hmin := isProxPoint_minimizes hProx hτ (vecMat ZStar)
    rw [beamformingVecObjZ_of_posDef hZNext_pd, beamformingVecObjZ_of_posDef hZStar_pd,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← vecMat_sub, norm_vecMat_sq,
      ← vecMat_sub, norm_vecMat_sq, one_div_mul_eq_div, one_div_mul_eq_div] at hmin
    exact (proxTraceInv_unique hZTilde hτ hZNext_pd).mp
      (le_antisymm hmin (proxTraceInv_isMinOn_posDef hZTilde hτ hZNext_pd))
  · rintro rfl
    rw [isProxPoint_def, Optimization.mem_erealSubdifferential_iff]
    refine ⟨beamformingVecObjZ_ne_bot _, (beamformingVecObjZ_ne_top_iff ZStar).mpr hZStar_pd,
      fun y ↦ ?_⟩
    rw [beamformingVecObjZ_of_posDef hZStar_pd, ← vecMat_matOfVec y]
    set Z := matOfVec y
    by_cases hZ : Z.PosDef
    · rw [beamformingVecObjZ_of_posDef hZ, ← EReal.coe_add, EReal.coe_le_coe_iff,
        real_inner_smul_left]
      have hsub : τ⁻¹ * ⟪vecMat ZTilde - vecMat ZStar, vecMat Z - vecMat ZStar⟫_ℝ -
          (traceInvObj Z - traceInvObj ZStar) ≤ 0 := by
        refine nonpos_of_le_mul_for_Ioo (div_nonneg (sq_nonneg ‖vecMat Z - vecMat ZStar‖)
          (by positivity : (0 : ℝ) ≤ 2 * τ)) fun t ht0 ht1 ↦ ?_
        set Zt : Matrix (Fin N) (Fin N) ℂ := (1 - t) • ZStar + t • Z
        have hZt_pd : Zt.PosDef :=
          (posDef_real_smul hZStar_pd (by linarith)).add (posDef_real_smul hZ ht0)
        have hmin := proxTraceInv_isMinOn_posDef hZTilde hτ hZt_pd
        have hconv : traceInvObj Zt ≤ (1 - t) * traceInvObj ZStar + t * traceInvObj Z := by
          simpa [traceInvObj_def] using
            hZStar_pd.trace_inv_convex_comb_le hZ (by linarith) ht0.le (by ring)
        rw [show hermInner (ZStar - ZTilde) (ZStar - ZTilde) = ‖vecMat ZStar - vecMat ZTilde‖ ^ 2
            by rw [← vecMat_sub, norm_vecMat_sq],
          show hermInner (Zt - ZTilde) (Zt - ZTilde) = ‖vecMat Zt - vecMat ZTilde‖ ^ 2
            by rw [← vecMat_sub, norm_vecMat_sq]] at hmin
        have hZt_vec : vecMat Zt - vecMat ZTilde =
            (vecMat ZStar - vecMat ZTilde) + t • (vecMat Z - vecMat ZStar) := by
          dsimp only [Zt]
          rw [vecMat_add, vecMat_smul, vecMat_smul, sub_smul, one_smul, smul_sub]; abel
        rw [hZt_vec, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, ← neg_sub (vecMat ZTilde) (vecMat ZStar), inner_neg_left,
          norm_neg] at hmin
        have hdiv : (‖vecMat ZTilde - vecMat ZStar‖ ^ 2 +
              2 * (t * -⟪vecMat ZTilde - vecMat ZStar, vecMat Z - vecMat ZStar⟫_ℝ) +
              t ^ 2 * ‖vecMat Z - vecMat ZStar‖ ^ 2) / (2 * τ) =
            ‖vecMat ZTilde - vecMat ZStar‖ ^ 2 / (2 * τ) -
              t * (τ⁻¹ * ⟪vecMat ZTilde - vecMat ZStar, vecMat Z - vecMat ZStar⟫_ℝ) +
              t * (t * (‖vecMat Z - vecMat ZStar‖ ^ 2 / (2 * τ))) := by
          field_simp [hτ.ne']; ring
        rw [hdiv] at hmin
        exact le_of_mul_le_mul_left (by linarith :
          t * (τ⁻¹ * ⟪vecMat ZTilde - vecMat ZStar, vecMat Z - vecMat ZStar⟫_ℝ -
            (traceInvObj Z - traceInvObj ZStar)) ≤
            t * (t * (‖vecMat Z - vecMat ZStar‖ ^ 2 / (2 * τ)))) ht0
      linarith
    · rw [beamformingVecObjZ_of_not_posDef hZ]; exact le_top

/-! ### Section 3: Customized ABAL Iteration and Equivalence with `IsABALStep` -/

section CustomizedIteration

variable (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)

/-- Line 1 of `\eqref{equ:customized}`: primal gradient-like point `W̃^t` for the `W`-blocks. -/
noncomputable def customizedWTilde (τPrev : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ :=
  fun k ↦ Fin.lastCases (W (Fin.last K) - τPrev • Λ)
    (fun j ↦ W j.castSucc - (τPrev * sinrFactor (Γ j) * μ j) • channelMat (h j) - τPrev • Λ) k
@[simp, grind =] theorem customizedWTilde_castSucc (τPrev : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ)
    (j : Fin K) : customizedWTilde h Γ τPrev W μ Λ j.castSucc =
      W j.castSucc - (τPrev * sinrFactor (Γ j) * μ j) • channelMat (h j) - τPrev • Λ := by
  simp [customizedWTilde]
@[simp, grind =] theorem customizedWTilde_last (τPrev : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) :
    customizedWTilde h Γ τPrev W μ Λ (Fin.last K) = W (Fin.last K) - τPrev • Λ := by
  simp [customizedWTilde]

/-- Line 3 of `\eqref{equ:customized}` (with repaired `H Diag(μ) Hᴴ`):
`Z̃^t = Z^t + τ_{t-1} H Diag(μ^t) Hᴴ + τ_{t-1} Λ^t`. -/
noncomputable def customizedZTilde (τPrev : ℝ) (Z : Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Z + τPrev • (channelStack h * Matrix.diagonal (fun k ↦ (μ k : ℂ)) * (channelStack h)ᴴ) +
    τPrev • Λ
theorem customizedZTilde_def (τPrev : ℝ) (Z : Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) :
    customizedZTilde h τPrev Z μ Λ =
      Z + τPrev • (channelStack h * Matrix.diagonal (fun k ↦ (μ k : ℂ)) * (channelStack h)ᴴ) +
        τPrev • Λ := by rfl

private lemma isHermitian_real_smul {M : Matrix (Fin N) (Fin N) ℂ} (c : ℝ) (hM : M.IsHermitian) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- For Hermitian `W` and `Λ` and real `μ`, every block of `customizedWTilde` is Hermitian. -/
theorem isHermitian_customizedWTilde (τPrev : ℝ)
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} {Λ : Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k : Fin (K + 1), (W k).IsHermitian) (hΛ : Λ.IsHermitian) (μ : Fin K → ℝ)
    (k : Fin (K + 1)) : (customizedWTilde h Γ τPrev W μ Λ k).IsHermitian := by
  refine k.lastCases ?_ fun j ↦ ?_
  · rw [customizedWTilde_last]; exact (hW (Fin.last K)).sub (isHermitian_real_smul τPrev hΛ)
  · rw [customizedWTilde_castSucc]
    exact ((hW j.castSucc).sub (isHermitian_real_smul _ (isHermitian_channelMat (h j)))).sub
      (isHermitian_real_smul τPrev hΛ)

/-- For Hermitian `Z` and `Λ` and real `μ`, `customizedZTilde` is Hermitian. -/
theorem isHermitian_customizedZTilde (τPrev : ℝ) {Z Λ : Matrix (Fin N) (Fin N) ℂ}
    (hZ : Z.IsHermitian) (hΛ : Λ.IsHermitian) (μ : Fin K → ℝ) :
    (customizedZTilde h τPrev Z μ Λ).IsHermitian := by
  rw [customizedZTilde_def, channelStack_mul_diagonal_mul_conjTranspose]
  have hsum : (∑ k : Fin K, (μ k : ℂ) • channelMat (h k)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (isHermitian_channelMat (h k)).eq]
  exact (hZ.add (isHermitian_real_smul τPrev hsum)).add (isHermitian_real_smul τPrev hΛ)

/-- Vectorization of `(customizedWTilde, customizedZTilde)` equals `u - τPrev • Dᴴ [μ; vec(Λ)]`. -/
theorem vecPrimal_customizedTilde (τPrev : ℝ) (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) :
    vecPrimal (customizedWTilde h Γ τPrev W μ Λ) (customizedZTilde h τPrev Z μ Λ) =
      vecPrimal W Z - τPrev • matAdjVec (blockD h Γ) (vecDual (fun k ↦ (μ k : ℂ)) Λ) := by
  rw [← vecPrimal_unvecPrimal (matAdjVec (blockD h Γ) (vecDual (fun k ↦ (μ k : ℂ)) Λ)),
    ← vecPrimal_smul, ← vecPrimal_sub, vecPrimal_eq_iff]
  constructor
  · ext k i j; rw [Pi.sub_apply, Pi.smul_apply, matAdjVec_blockD_vecDual_W]
    refine k.lastCases ?_ fun m ↦ ?_
    · simp [customizedWTilde_last]
    · simp only [customizedWTilde_castSucc, Fin.lastCases_castSucc, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
  · rw [matAdjVec_blockD_vecDual_Z, customizedZTilde_def]
    simp only [smul_neg, sub_neg_eq_add, smul_add, add_assoc]

/-- Line 5 of `\eqref{equ:customized}`: adaptive stepsize ratio `η_t` in matrix Frobenius norms. -/
noncomputable def customizedEta (ηLow ηHigh θ τPrev : ℝ)
    (WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (ZNext : Matrix (Fin N) (Fin N) ℂ)
    (dW : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (dZ : Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  projInterval ηLow ηHigh
    (Real.sqrt ((∑ k : Fin (K + 1), hermInner (WNext k) (WNext k)) + hermInner ZNext ZNext) /
      Real.sqrt ((∑ k : Fin (K + 1), hermInner (dW k) (dW k)) + hermInner dZ dZ +
        θ ^ 2 * τPrev ^ 2 * (hermInner Λ Λ + ∑ k : Fin K, (μ k) ^ 2)))

/-- Exact equality between `customizedEta` and `abalEta` on vectorized variables. -/
theorem customizedEta_eq_abalEta (ηLow ηHigh θ τPrev : ℝ)
    (WTilde WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (ZTilde ZNext : Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) :
    customizedEta ηLow ηHigh θ τPrev WNext ZNext (WNext - WTilde) (ZNext - ZTilde) μ Λ =
      abalEta ηLow ηHigh θ τPrev (vecPrimal WTilde ZTilde) (vecPrimal WNext ZNext)
        (vecDual (fun k ↦ (μ k : ℂ)) Λ) := by
  change projInterval ηLow ηHigh _ = _; rw [abalEta_def]; congr 1
  have hnum : Real.sqrt ((∑ k, hermInner (WNext k) (WNext k)) + hermInner ZNext ZNext) =
      ‖vecPrimal WNext ZNext‖ := by rw [← norm_vecPrimal_sq, Real.sqrt_sq (norm_nonneg _)]
  have hdiff : (∑ k, hermInner ((WNext - WTilde) k) ((WNext - WTilde) k)) +
      hermInner (ZNext - ZTilde) (ZNext - ZTilde) =
      ‖vecPrimal WNext ZNext - vecPrimal WTilde ZTilde‖ ^ 2 := by
    rw [← vecPrimal_sub, norm_vecPrimal_sq]
  have hlam : θ ^ 2 * τPrev ^ 2 * (hermInner Λ Λ + ∑ k : Fin K, (μ k) ^ 2) =
      ‖(θ * τPrev) • vecDual (fun k ↦ (μ k : ℂ)) Λ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_vecDual_sq]
    have hμ : (∑ k : Fin K, ‖(μ k : ℂ)‖ ^ 2) = ∑ k : Fin K, (μ k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hμ]; ring
  rw [hnum, hdiff, hlam]

/-- Line 7 of `\eqref{equ:customized}`: extrapolated SINR residual `r^{t+1}`. -/
noncomputable def customizedResidualR (σC2 κ : ℝ)
    (W WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Z ZNext : Matrix (Fin N) (Fin N) ℂ) : Fin K → ℝ :=
  fun k ↦ (1 + κ) * opA h Γ WNext ZNext k - κ * opA h Γ W Z k - σC2
@[simp, grind =] theorem customizedResidualR_apply (σC2 κ : ℝ)
    (W WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Z ZNext : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    customizedResidualR h Γ σC2 κ W WNext Z ZNext k =
      (1 + κ) * opA h Γ WNext ZNext k - κ * opA h Γ W Z k - σC2 := by rfl

/-- Line 8 of `\eqref{equ:customized}`: extrapolated consensus residual `R^{t+1}`. -/
noncomputable def customizedResidualMatR (κ : ℝ)
    (W WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Z ZNext : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 + κ) • opB WNext ZNext - κ • opB W Z
theorem customizedResidualMatR_def (κ : ℝ)
    (W WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Z ZNext : Matrix (Fin N) (Fin N) ℂ) :
    customizedResidualMatR κ W WNext Z ZNext = (1 + κ) • opB WNext ZNext - κ • opB W Z := by rfl

/-- For Hermitian `(W, Z, WNext, ZNext)`, `customizedResidualMatR` is Hermitian. -/
theorem isHermitian_customizedResidualMatR (κ : ℝ)
    {W WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} {Z ZNext : Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W k).IsHermitian) (hZ : Z.IsHermitian)
    (hWNext : ∀ k, (WNext k).IsHermitian) (hZNext : ZNext.IsHermitian) :
    (customizedResidualMatR κ W WNext Z ZNext).IsHermitian := by
  have htot : ∀ {V : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ},
      (∀ k, (V k).IsHermitian) → (totalCov V).IsHermitian := fun hV ↦ by
    rw [Matrix.IsHermitian, totalCov_def, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hV k).eq
  rw [customizedResidualMatR_def, opB_def, opB_def]
  exact (isHermitian_real_smul (1 + κ) ((htot hWNext).sub hZNext)).sub
    (isHermitian_real_smul κ ((htot hW).sub hZ))

/-- Exact identity between `abalResidual` and `[r^{t+1}; vec(R^{t+1})]` on Hermitian iterates. -/
theorem abalResidual_blockD_eq_vecDual (σC2 κ : ℝ)
    {W WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} {Z ZNext : Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W k).IsHermitian) (hZ : Z.IsHermitian)
    (hWNext : ∀ k, (WNext k).IsHermitian) (hZNext : ZNext.IsHermitian) :
    abalResidual (blockD h Γ) (blockRHS N K σC2) κ (vecPrimal W Z) (vecPrimal WNext ZNext) =
      vecDual (fun k ↦ ((customizedResidualR h Γ σC2 κ W WNext Z ZNext k : ℝ) : ℂ))
        (customizedResidualMatR κ W WNext Z ZNext) := by
  have hcomb : abalResidual (blockD h Γ) (blockRHS N K σC2) κ (vecPrimal W Z)
      (vecPrimal WNext ZNext) =
      (1 + κ) • (matVec (blockD h Γ) (vecPrimal WNext ZNext) - blockRHS N K σC2) -
        κ • (matVec (blockD h Γ) (vecPrimal W Z) - blockRHS N K σC2) := by
    rw [abalResidual_def, matVec_add, matVec_smul, matVec_sub, smul_sub, smul_sub, smul_sub,
      add_smul, one_smul, add_smul, one_smul]; abel
  rw [hcomb, matVec_blockD_vecPrimal h Γ σC2 hWNext hZNext, matVec_blockD_vecPrimal h Γ σC2 hW hZ,
    ← vecDual_smul, ← vecDual_smul, ← vecDual_sub, vecDual_eq_iff]
  refine ⟨funext fun k ↦ ?_, rfl⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, customizedResidualR_apply]
  push_cast; ring

/-- Repaired line 9 of `\eqref{equ:customized}`:
`μ^{t+1} = μ^t + (τ (K + 2 + θ^2))⁻¹ L⁻¹ ((K + 2 + θ^2) r - diag(Hᴴ R H) ⊙ (ρ + 1))`. -/
noncomputable def customizedMuNext (θ τ : ℝ) (μ r : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) : Fin K → ℝ :=
  μ + ((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) •
    ((schurMat h Γ θ)⁻¹ *ᵥ
      (((K : ℝ) + 2 + θ ^ 2) • r -
        fun k ↦ (((channelStack h)ᴴ * R * channelStack h) k k).re * (sinrFactor (Γ k) + 1)))
theorem customizedMuNext_def (θ τ : ℝ) (μ r : Fin K → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    customizedMuNext h Γ θ τ μ r R =
      μ + ((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) •
        ((schurMat h Γ θ)⁻¹ *ᵥ
          (((K : ℝ) + 2 + θ ^ 2) • r -
            fun k ↦ (((channelStack h)ᴴ * R * channelStack h) k k).re *
              (sinrFactor (Γ k) + 1))) := by rfl

/-- Repaired line 10 of `\eqref{equ:customized}` (with `H Diag(·) Hᴴ`):
`Λ^{t+1} = Λ^t + (τ (K + 2 + θ^2))⁻¹ (R - τ H Diag((μ^{t+1} - μ^t) ⊙ (ρ + 1)) Hᴴ)`. -/
noncomputable def customizedLamNext (θ τ : ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ)
    (μ μNext : Fin K → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Λ + ((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) •
    (R - τ • (channelStack h *
      Matrix.diagonal (fun k ↦ (((μNext k - μ k) * (sinrFactor (Γ k) + 1) : ℝ) : ℂ)) *
        (channelStack h)ᴴ))
theorem customizedLamNext_def (θ τ : ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) (μ μNext : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    customizedLamNext h Γ θ τ Λ μ μNext R =
      Λ + ((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) •
        (R - τ • (channelStack h *
          Matrix.diagonal (fun k ↦ (((μNext k - μ k) * (sinrFactor (Γ k) + 1) : ℝ) : ℂ)) *
            (channelStack h)ᴴ)) := by rfl

/-- Full 10-line customized ABAL single-step relation `\eqref{equ:customized}` (with repaired
dual updates from Appendix B `\eqref{inverse}`). -/
def IsCustomizedABALStep (σC2 PT θ ηLow ηHigh ω τPrev : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) (τNext : ℝ)
    (WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (ZNext : Matrix (Fin N) (Fin N) ℂ)
    (μNext : Fin K → ℝ) (ΛNext : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  let WTilde := customizedWTilde h Γ τPrev W μ Λ
  let ZTilde := customizedZTilde h τPrev Z μ Λ
  let η := customizedEta ηLow ηHigh θ τPrev WNext ZNext (WNext - WTilde) (ZNext - ZTilde) μ Λ
  let κ := abalKappa ω η
  let r := customizedResidualR h Γ σC2 κ W WNext Z ZNext
  let R := customizedResidualMatR κ W WNext Z ZNext
  IsProxPoint (beamformingVecObjW PT) τPrev (vecW WTilde) (vecW WNext) ∧
    IsProxPoint beamformingVecObjZ τPrev (vecMat ZTilde) (vecMat ZNext) ∧
    τNext = κ * τPrev ∧
    μNext = customizedMuNext h Γ θ τNext μ r R ∧
    ΛNext = customizedLamNext h Γ θ τNext Λ μ μNext R
theorem isCustomizedABALStep_def (σC2 PT θ ηLow ηHigh ω τPrev : ℝ)
    (W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin K → ℝ) (Λ : Matrix (Fin N) (Fin N) ℂ) (τNext : ℝ)
    (WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ) (ZNext : Matrix (Fin N) (Fin N) ℂ)
    (μNext : Fin K → ℝ) (ΛNext : Matrix (Fin N) (Fin N) ℂ) :
    IsCustomizedABALStep h Γ σC2 PT θ ηLow ηHigh ω τPrev W Z μ Λ τNext WNext ZNext μNext ΛNext ↔
      let WTilde := customizedWTilde h Γ τPrev W μ Λ
      let ZTilde := customizedZTilde h τPrev Z μ Λ
      let η := customizedEta ηLow ηHigh θ τPrev WNext ZNext (WNext - WTilde) (ZNext - ZTilde) μ Λ
      let κ := abalKappa ω η
      let r := customizedResidualR h Γ σC2 κ W WNext Z ZNext
      let R := customizedResidualMatR κ W WNext Z ZNext
      IsProxPoint (beamformingVecObjW PT) τPrev (vecW WTilde) (vecW WNext) ∧
        IsProxPoint beamformingVecObjZ τPrev (vecMat ZTilde) (vecMat ZNext) ∧
        τNext = κ * τPrev ∧
        μNext = customizedMuNext h Γ θ τNext μ r R ∧
        ΛNext = customizedLamNext h Γ θ τNext Λ μ μNext R := by rfl

private lemma ofReal_diag_channelStack_of_isHermitian
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (k : Fin K) :
    ((((channelStack h)ᴴ * R * channelStack h) k k).re : ℂ) =
      ((channelStack h)ᴴ * R * channelStack h) k k := by
  rw [channelStack_conjTranspose_mul_mul_diag]
  exact Complex.ext rfl (by simp [trace_conjTranspose_channelMat_mul_im (h k) hR])

private lemma ofReal_comp_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (fun i ↦ ((M *ᵥ v) i : ℂ)) = M.map Complex.ofReal *ᵥ (fun j ↦ (v j : ℂ)) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- End-to-end equivalence between `IsCustomizedABALStep` (`\eqref{equ:customized}`) and
`IsABALStep` applied to `(beamformingVecObj PT, blockD h Γ, blockRHS)` on Hermitian iterates with
real `μ`, `θ ≠ 0`, and `τNext ≠ 0`. -/
theorem isCustomizedABALStep_iff_isABALStep (σC2 PT θ ηLow ηHigh ω τPrev : ℝ)
    {W WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} {Z ZNext : Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W k).IsHermitian) (hZ : Z.IsHermitian)
    (hWNext : ∀ k, (WNext k).IsHermitian) (hZNext : ZNext.IsHermitian)
    (μ μNext : Fin K → ℝ) (Λ ΛNext : Matrix (Fin N) (Fin N) ℂ)
    {τNext : ℝ} (hθ : θ ≠ 0) (hτNext : τNext ≠ 0) :
    IsCustomizedABALStep h Γ σC2 PT θ ηLow ηHigh ω τPrev W Z μ Λ τNext WNext ZNext μNext ΛNext ↔
      IsABALStep (beamformingVecObj PT) (blockD h Γ) (blockRHS N K σC2) θ ηLow ηHigh ω τPrev
        (vecPrimal W Z) (vecDual (fun k ↦ (μ k : ℂ)) Λ)
        (vecPrimal WNext ZNext) (vecDual (fun k ↦ (μNext k : ℂ)) ΛNext) τNext := by
  rw [isCustomizedABALStep_def, isABALStep_def]; dsimp only
  rw [← vecPrimal_customizedTilde h Γ τPrev W Z μ Λ,
    ← customizedEta_eq_abalEta ηLow ηHigh θ τPrev, isProxPoint_beamformingVecObj_iff]
  set η := customizedEta ηLow ηHigh θ τPrev WNext ZNext
    (WNext - customizedWTilde h Γ τPrev W μ Λ) (ZNext - customizedZTilde h τPrev Z μ Λ) μ Λ
  set κ := abalKappa ω η
  set r := customizedResidualR h Γ σC2 κ W WNext Z ZNext
  set R := customizedResidualMatR κ W WNext Z ZNext
  set c : ℝ := (K : ℝ) + 2 + θ ^ 2
  have hR : R.IsHermitian := isHermitian_customizedResidualMatR κ hW hZ hWNext hZNext
  have hdual :
      (μNext = customizedMuNext h Γ θ τNext μ r R ∧
        ΛNext = customizedLamNext h Γ θ τNext Λ μ μNext R) ↔
      vecDual (fun k ↦ (μNext k : ℂ)) ΛNext =
        abalLamNext (blockD h Γ) (blockRHS N K σC2) θ τNext κ
          (vecPrimal W Z) (vecPrimal WNext ZNext) (vecDual (fun k ↦ (μ k : ℂ)) Λ) := by
    rw [abalLamNext_eq_iff (blockD h Γ) (blockRHS N K σC2) hθ hτNext,
      abalResidual_blockD_eq_vecDual h Γ σC2 κ hW hZ hWNext hZNext, ← vecDual_sub]
    have hscale : ∀ x y : EuclideanSpace ℂ (Fin (K + N * N)),
        τNext • x = y ↔ x = (τNext⁻¹ : ℝ) • y := fun x y ↦
      ⟨fun h1 ↦ by rw [← h1, smul_smul, inv_mul_cancel₀ hτNext, one_smul],
       fun h1 ↦ by rw [h1, smul_smul, mul_inv_cancel₀ hτNext, one_smul]⟩
    rw [hscale, dualSys_iff_schur h Γ hθ hτNext]
    have hμ_iff :
        μNext = customizedMuNext h Γ θ τNext μ r R ↔
          (fun k ↦ (μNext k : ℂ)) - (fun k ↦ (μ k : ℂ)) =
            (((τNext * c)⁻¹ : ℝ) : ℂ) • (((schurMat h Γ θ).map Complex.ofReal)⁻¹ *ᵥ
              ((c : ℂ) • (fun k ↦ (r k : ℂ)) -
                fun k ↦ ((channelStack h)ᴴ * R * channelStack h) k k *
                  ((sinrFactor (Γ k) + 1 : ℝ) : ℂ))) := by
      rw [customizedMuNext_def, ← sub_eq_iff_eq_add']
      have hrhs :
          (fun k ↦ ((((τNext * c)⁻¹ : ℝ) • ((schurMat h Γ θ)⁻¹ *ᵥ (c • r -
              fun k ↦ (((channelStack h)ᴴ * R * channelStack h) k k).re *
                (sinrFactor (Γ k) + 1)))) k : ℂ)) =
          (((τNext * c)⁻¹ : ℝ) : ℂ) • (((schurMat h Γ θ).map Complex.ofReal)⁻¹ *ᵥ
              ((c : ℂ) • (fun k ↦ (r k : ℂ)) -
                fun k ↦ ((channelStack h)ᴴ * R * channelStack h) k k *
                  ((sinrFactor (Γ k) + 1 : ℝ) : ℂ))) := by
        rw [inv_schurMat_map_ofReal h Γ hθ]
        ext k; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        congr 1; rw [congrFun (ofReal_comp_mulVec (schurMat h Γ θ)⁻¹ _) k]
        congr 1; ext j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_mul, ofReal_diag_channelStack_of_isHermitian h hR j]
      rw [← hrhs]
      constructor
      · intro h1; ext k; rw [Pi.sub_apply, ← Complex.ofReal_sub]
        exact congrArg Complex.ofReal (congrFun h1 k)
      · intro h1; ext k; have hk := congrFun h1 k
        simp only [Pi.sub_apply, ← Complex.ofReal_sub] at hk; exact Complex.ofReal_injective hk
    have hΛ_iff :
        ΛNext = customizedLamNext h Γ θ τNext Λ μ μNext R ↔
          ΛNext - Λ = (((τNext * c)⁻¹ : ℝ) : ℂ) •
            (R - (τNext : ℂ) • (channelStack h * Matrix.diagonal (fun k ↦
              (((fun j ↦ (μNext j : ℂ)) - fun j ↦ (μ j : ℂ)) k) *
                ((sinrFactor (Γ k) + 1 : ℝ) : ℂ)) * (channelStack h)ᴴ)) := by
      rw [customizedLamNext_def, ← sub_eq_iff_eq_add']
      have hdiag : (fun k ↦ (((μNext k - μ k) * (sinrFactor (Γ k) + 1) : ℝ) : ℂ)) =
          (fun k ↦ (((fun j ↦ (μNext j : ℂ)) - fun j ↦ (μ j : ℂ)) k) *
            ((sinrFactor (Γ k) + 1 : ℝ) : ℂ)) := by ext k; simp
      rw [hdiag]; rfl
    exact and_congr hμ_iff hΛ_iff
  tauto

/-- End-to-end equivalence between the closed-form customized ABAL step (evaluating the `W`- and
`Z`-subproblems via `projBeamformingSetW` and `proxTraceInv` together with the repaired
Schur-complement dual updates) and `IsABALStep` on `(beamformingVecObj PT, blockD h Γ, blockRHS)`.
Hermiticity of `(WNext, ZNext)` is derived automatically on both sides. -/
theorem isCustomizedABALStep_closedForm_iff_isABALStep (σC2 PT θ ηLow ηHigh ω τPrev : ℝ)
    (hPT : 0 < PT) (hN : 0 < N) (hτPrev : 0 < τPrev)
    {W : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ} {Z Λ : Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k : Fin (K + 1), (W k).IsHermitian) (hZ : Z.IsHermitian) (hΛ : Λ.IsHermitian)
    (μ μNext : Fin K → ℝ) (WNext : Fin (K + 1) → Matrix (Fin N) (Fin N) ℂ)
    (ZNext ΛNext : Matrix (Fin N) (Fin N) ℂ) {τNext : ℝ} (hθ : θ ≠ 0) (hτNext : τNext ≠ 0) :
    (let WTilde := customizedWTilde h Γ τPrev W μ Λ
     let ZTilde := customizedZTilde h τPrev Z μ Λ
     let η := customizedEta ηLow ηHigh θ τPrev WNext ZNext (WNext - WTilde) (ZNext - ZTilde) μ Λ
     let κ := abalKappa ω η
     let r := customizedResidualR h Γ σC2 κ W WNext Z ZNext
     let R := customizedResidualMatR κ W WNext Z ZNext
     WNext = projBeamformingSetW PT WTilde ∧
       ZNext = proxTraceInv τPrev ZTilde ∧
       τNext = κ * τPrev ∧
       μNext = customizedMuNext h Γ θ τNext μ r R ∧
       ΛNext = customizedLamNext h Γ θ τNext Λ μ μNext R) ↔
      IsABALStep (beamformingVecObj PT) (blockD h Γ) (blockRHS N K σC2) θ ηLow ηHigh ω τPrev
        (vecPrimal W Z) (vecDual (fun k ↦ (μ k : ℂ)) Λ)
        (vecPrimal WNext ZNext) (vecDual (fun k ↦ (μNext k : ℂ)) ΛNext) τNext := by
  set WTilde := customizedWTilde h Γ τPrev W μ Λ
  set ZTilde := customizedZTilde h τPrev Z μ Λ
  have hWTilde : ∀ k : Fin (K + 1), (WTilde k).IsHermitian :=
    isHermitian_customizedWTilde h Γ τPrev hW hΛ μ
  have hZTilde : ZTilde.IsHermitian := isHermitian_customizedZTilde h τPrev hZ hΛ μ
  have hWStarHerm : ∀ k : Fin (K + 1), (projBeamformingSetW PT WTilde k).IsHermitian := fun k ↦
    (((mem_beamformingSetW_iff PT _).mp
      (projBeamformingSetW_mem_beamformingSetW hPT hN hWTilde)).1 k).isHermitian
  have hZStarHerm : (proxTraceInv τPrev ZTilde).IsHermitian :=
    (proxTraceInv_posDef hZTilde hτPrev).isHermitian
  constructor
  · rintro ⟨hWNextEq, hZNextEq, hτEq, hμEq, hΛEq⟩
    have hWNext : ∀ k, (WNext k).IsHermitian := fun k ↦ by rw [hWNextEq]; exact hWStarHerm k
    have hZNext : ZNext.IsHermitian := by rw [hZNextEq]; exact hZStarHerm
    refine (isCustomizedABALStep_iff_isABALStep h Γ σC2 PT θ ηLow ηHigh ω τPrev
      hW hZ hWNext hZNext μ μNext Λ ΛNext hθ hτNext).mp ?_
    rw [isCustomizedABALStep_def]
    exact ⟨(isProxPoint_beamformingVecObjW_iff_eq_projBeamformingSetW
        hPT hN hτPrev hWTilde WNext).mpr hWNextEq,
      (isProxPoint_beamformingVecObjZ_iff_eq_proxTraceInv hτPrev hZTilde ZNext).mpr hZNextEq,
      hτEq, hμEq, hΛEq⟩
  · intro hABAL
    have hProx := (isABALStep_def _ _ _ _ _ _ _ _ _ _ _ _ _).mp hABAL |>.1
    rw [← vecPrimal_customizedTilde h Γ τPrev W Z μ Λ,
      isProxPoint_beamformingVecObj_iff] at hProx
    have hWNextEq : WNext = projBeamformingSetW PT WTilde :=
      (isProxPoint_beamformingVecObjW_iff_eq_projBeamformingSetW
        hPT hN hτPrev hWTilde WNext).mp hProx.1
    have hZNextEq : ZNext = proxTraceInv τPrev ZTilde :=
      (isProxPoint_beamformingVecObjZ_iff_eq_proxTraceInv hτPrev hZTilde ZNext).mp hProx.2
    have hWNext : ∀ k, (WNext k).IsHermitian := fun k ↦ by rw [hWNextEq]; exact hWStarHerm k
    have hZNext : ZNext.IsHermitian := by rw [hZNextEq]; exact hZStarHerm
    have hCust := (isCustomizedABALStep_iff_isABALStep h Γ σC2 PT θ ηLow ηHigh ω τPrev
      hW hZ hWNext hZNext μ μNext Λ ΛNext hθ hτNext).mpr hABAL
    rw [isCustomizedABALStep_def] at hCust
    exact ⟨hWNextEq, hZNextEq, hCust.2.2.1, hCust.2.2.2.1, hCust.2.2.2.2⟩

end CustomizedIteration

/-! ### Section 4: Erratum 3 Counterexamples (Literal `\eqref{equ:customized}`) -/

/-- Literal line-363 formula for `μ^{t+1}` from `\eqref{equ:customized}`, which writes
`τ • r` in the numerator instead of `(K + 2 + θ^2) • r`. -/
noncomputable def customizedMuNextLiteral (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (θ τ : ℝ) (μ r : Fin K → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) : Fin K → ℝ :=
  μ + ((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) •
    ((schurMat h Γ θ)⁻¹ *ᵥ
      (τ • r -
        fun k ↦ (((channelStack h)ᴴ * R * channelStack h) k k).re * (sinrFactor (Γ k) + 1)))
theorem customizedMuNextLiteral_def (h : Fin K → EuclideanSpace ℂ (Fin N)) (Γ : Fin K → ℝ)
    (θ τ : ℝ) (μ r : Fin K → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    customizedMuNextLiteral h Γ θ τ μ r R =
      μ + ((τ * ((K : ℝ) + 2 + θ ^ 2))⁻¹ : ℝ) •
        ((schurMat h Γ θ)⁻¹ *ᵥ
          (τ • r -
            fun k ↦ (((channelStack h)ᴴ * R * channelStack h) k k).re *
              (sinrFactor (Γ k) + 1))) := by rfl

/-- Erratum 3 (part 1) counterexample: for `beamformingWitnessChannel` (`N = K = 2`) with
`Γ = 1`, `θ = 1`, `τ = 1 ≠ 5 = K + 2 + θ^2`, `r = 1`, `R = 0`, `customizedMuNextLiteral` disagrees
with `customizedMuNext` and fails `\eqref{dualupdate}` / `\eqref{inverse}`. -/
theorem eq11_mu_update_literal_counterexample :
    let h := beamformingWitnessChannel
    let Γ : Fin 2 → ℝ := fun _ ↦ 1
    let μLit := customizedMuNextLiteral h Γ 1 1 0 (fun _ ↦ 1) 0
    let μRep := customizedMuNext h Γ 1 1 0 (fun _ ↦ 1) 0
    let ΛLit := customizedLamNext h Γ 1 1 0 0 μLit 0
    μLit ≠ μRep ∧
      matVec (balNormalMat (blockD h Γ) 1) (vecDual (fun k ↦ (μLit k : ℂ)) ΛLit) ≠
        (1⁻¹ : ℝ) • vecDual (fun _ : Fin 2 ↦ (1 : ℂ)) (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h Γ μLit μRep ΛLit
  set L := schurMat h Γ 1
  have hLL : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_schurMat h Γ one_ne_zero).isUnit)
  have h5 : ((2 : ℕ) : ℝ) + 2 + 1 ^ 2 = 5 := by norm_num
  have h0 : (fun k : Fin 2 ↦ (((channelStack h)ᴴ * (0 : Matrix (Fin 2) (Fin 2) ℂ) *
      channelStack h) k k).re * (sinrFactor (Γ k) + 1)) = 0 := by ext k; simp
  have hLit : μLit = (1 / 5 : ℝ) • (L⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) := by
    change customizedMuNextLiteral h Γ 1 1 0 (fun _ ↦ 1) 0 = _
    rw [customizedMuNextLiteral_def, h5, h0, sub_zero, zero_add, one_smul]; norm_num; rfl
  have hRep : μRep = L⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    change customizedMuNext h Γ 1 1 0 (fun _ ↦ 1) 0 = _
    rw [customizedMuNext_def, h5, h0, sub_zero, zero_add, Matrix.mulVec_smul, smul_smul]
    norm_num; rfl
  have hne : μLit ≠ μRep := fun heq ↦ by
    have hv : L⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
      ext k; have hk := congrFun heq k
      rw [hLit, hRep, Pi.smul_apply, smul_eq_mul] at hk; simp only [Pi.zero_apply]; linarith
    have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
      calc (fun _ : Fin 2 ↦ (1 : ℝ))
        _ = (L * L⁻¹) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) := by rw [hLL, Matrix.one_mulVec]
        _ = L *ᵥ (L⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    exact one_ne_zero (congrFun h1 0)
  refine ⟨hne, fun hsys ↦ hne ?_⟩
  have hschur := (dualSys_iff_schur h Γ one_ne_zero one_ne_zero
    (fun k ↦ (μLit k : ℂ)) (fun _ ↦ (1 : ℂ)) ΛLit 0).mp hsys
  ext k; have hk := congrFun hschur.1 k
  rw [inv_schurMat_map_ofReal h Γ one_ne_zero, h5] at hk
  have h0C : (fun j : Fin 2 ↦ ((channelStack h)ᴴ * (0 : Matrix (Fin 2) (Fin 2) ℂ) *
      channelStack h) j j * ((sinrFactor (Γ j) + 1 : ℝ) : ℂ)) = 0 := by ext j; simp
  rw [h0C, sub_zero, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul] at hk
  have hrepC : (μRep k : ℂ) = (L⁻¹.map Complex.ofReal *ᵥ (fun _ : Fin 2 ↦ (1 : ℂ))) k := by
    rw [hRep]; exact congrFun (ofReal_comp_mulVec L⁻¹ (fun _ : Fin 2 ↦ (1 : ℝ))) k
  exact Complex.ofReal_injective (by rw [hk, hrepC]; push_cast; ring)

/-- Non-Hermitian `N = 2, K = 2` channel pair `h_0 = (1, 0)`, `h_1 = (1, 1)` certifying Erratum 3
(part 2) on `Hᴴ Diag(μ) H` versus `H Diag(μ) Hᴴ`. -/
noncomputable def nonHermitianWitnessChannel (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (if k = 0 then ![1, 0] else ![1, 1])
theorem nonHermitianWitnessChannel_def (k : Fin 2) :
    nonHermitianWitnessChannel k = WithLp.toLp 2 (if k = 0 then ![1, 0] else ![1, 1]) := by rfl

/-- Erratum 3 (part 2) counterexample: for `H = [[1, 1], [0, 1]]` and `μ = (0, 1)`, the literal
`Hᴴ Diag(μ) H` from lines 357 and 364 of `\eqref{equ:customized}` disagrees with
`H Diag(μ) Hᴴ = ∑_k μ_k Q_k` and with `-unvecPrimalZ (matAdjVec (blockD h Γ) (vecDual μ 0))`. -/
theorem eq11_H_adjoint_literal_counterexample (Γ : Fin 2 → ℝ) :
    let h := nonHermitianWitnessChannel
    let H := channelStack h
    let μ : Fin 2 → ℂ := ![0, 1]
    Hᴴ * Matrix.diagonal μ * H ≠ H * Matrix.diagonal μ * Hᴴ ∧
      Hᴴ * Matrix.diagonal μ * H ≠
        -unvecPrimalZ (matAdjVec (blockD h Γ) (vecDual μ 0)) := by
  intro h H μ
  have hLHS : (Hᴴ * Matrix.diagonal μ * H) 0 0 = 0 := by
    simp [H, h, μ, nonHermitianWitnessChannel_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hRHS : (H * Matrix.diagonal μ * Hᴴ) 0 0 = 1 := by
    simp [H, h, μ, nonHermitianWitnessChannel_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : Hᴴ * Matrix.diagonal μ * H ≠ H * Matrix.diagonal μ * Hᴴ := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    rw [hLHS, hRHS] at h00; exact zero_ne_one h00
  refine ⟨hne, ?_⟩; rw [matAdjVec_blockD_vecDual_Z, add_zero, neg_neg]; exact hne

end Papers.arxiv_2410_15358
