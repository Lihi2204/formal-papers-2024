module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N. Chaudhury, "FISTA
   Iterates Converge Linearly for Denoiser-Driven Regularization", arXiv:2411.10808,
   https://arxiv.org/abs/2411.10808. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2411_10808.Spectral

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Block Companion Matrices and Spectral Bounds for PnP and RED Operators

This module formalizes under standard Lean axioms the `2n × 2n` block companion matrices for
inertial iterations, strict contractivity of the limiting FISTA companion matrix when
`σ(P) ⊆ [0, 1)`, isometric characterization of fixed points of symmetric matrices with spectrum in
`[0, 1]`, and spectral inclusion in `[0, 1)` for the Plug-and-Play and Regularization-by-Denoising
iteration operators from Sinha and Chaudhury (`arXiv:2411.10808v1`).

## Main declarations

* `Papers.arxiv_2411_10808.doubleFinEquiv`, `Papers.arxiv_2411_10808.pairBlockVec`,
  `Papers.arxiv_2411_10808.fstBlockVec`, `Papers.arxiv_2411_10808.sndBlockVec`: stacked `2n`
  block-vector packing, projections, and linear-convergence projections.
* `Papers.arxiv_2411_10808.alphaCompanionMatrix`,
  `Papers.arxiv_2411_10808.fistaCompanionMatrix`,
  `Papers.arxiv_2411_10808.realSpectralRadius_fistaCompanionMatrix_lt_one`: the `2n × 2n` block
  companion matrices for inertial iterations and strict contractivity of the limiting companion
  matrix when `σ(P) ⊆ [0, 1)`.
* `Papers.arxiv_2411_10808.norm_toEuclideanLin_eq_iff_fixed`: for symmetric `M` with
  `σ(M) ⊆ [0, 1]`, `‖M x‖ = ‖x‖` holds if and only if `M x = x`.
* `Papers.arxiv_2411_10808.pnpOperator`, `Papers.arxiv_2411_10808.redOperator`,
  `Papers.arxiv_2411_10808.posDef_one_add_smul_transpose_mul_self`,
  `Papers.arxiv_2411_10808.isUnit_one_add_smul_transpose_mul_self`,
  `Papers.arxiv_2411_10808.mul_inv_one_add_smul_transpose_mul_self`,
  `Papers.arxiv_2411_10808.inv_mul_one_add_smul_transpose_mul_self`,
  `Papers.arxiv_2411_10808.complexSpectrum_pnpOperator_subset_Ico`,
  `Papers.arxiv_2411_10808.complexSpectrum_redOperator_subset_Ico`: spectral inclusion in
  `[0, 1)` for the PnP and RED iteration operators and invertibility of `1 + μ Aᵀ A`.

## Source correspondence

* Proposition 3.2 (`\label{rholt1}`, lines 428–463): `fistaCompanionMatrix`,
  `realSpectralRadius_fistaCompanionMatrix_lt_one`.
* Proposition 3.4 (`\label{prop2}`, lines 480–483): `norm_toEuclideanLin_le_of_isSymm`,
  `norm_toEuclideanLin_eq_iff_fixed`.
* Lemma 3.3 (`\label{lemma2}`, lines 468–512): `pnpOperator`, `redOperator`,
  `complexSpectrum_pnpOperator_subset_Ico`, `complexSpectrum_pnpOperator_subset_Ico_of_mem_Ioo`,
  `complexSpectrum_redOperator_subset_Ico`.

## Formalization Notes

* In `\label{lemma2}` (`manuscript.tex`, line 475 and proof line 507), the source states
  `σ(P_{μ,θ}) ⊂ [0, 1)` for `θ ∈ [0, 1]`, asserting `fix(θ W + (1 - θ) I) = fix(W)`. At the
  endpoint `θ = 0`, `W_0 = I_n` has fixed-point set `ℝ^n`, so any nonzero `x ∈ ker(A)` satisfies
  `P_{μ,0} x = x` and produces `1 ∈ σ(P_{μ,0})`. `complexSpectrum_redOperator_subset_Ico` repairs
  the hypothesis to `θ ∈ Set.Ioc 0 1` (`θ ∈ (0, 1]`); downstream applications use `θ = 1 / L` with
  `L ≥ 1`, which lies in `(0, 1]`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2411_10808

/-! ### Block Companion Matrix and Spectral Contraction -/

/-- Canonical equivalence `(Fin n ⊕ Fin n) ≃ Fin (2 * n)`. -/
def doubleFinEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Definitional characterization of `doubleFinEquiv`. -/
theorem doubleFinEquiv_def (n : ℕ) :
    doubleFinEquiv n = finSumFinEquiv.trans (finCongr (two_mul n).symm) := rfl

/-- Stacked block vector `(x₁, x₂) ∈ EuclideanSpace ℝ (Fin (2 * n))`. -/
noncomputable def pairBlockVec {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp ∘ (doubleFinEquiv n).symm)

/-- Definitional characterization of `pairBlockVec`. -/
theorem pairBlockVec_def {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    pairBlockVec x₁ x₂ = WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp ∘ (doubleFinEquiv n).symm) := rfl

/-- Underlying coordinate function of `pairBlockVec`. -/
@[simp, grind =]
theorem ofLp_pairBlockVec {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    (pairBlockVec x₁ x₂).ofLp = Sum.elim x₁.ofLp x₂.ofLp ∘ (doubleFinEquiv n).symm := rfl

/-- First `n`-dimensional block projection from `EuclideanSpace ℝ (Fin (2 * n))`. -/
noncomputable def fstBlockVec {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (doubleFinEquiv n (Sum.inl i)))

/-- Definitional characterization of `fstBlockVec`. -/
theorem fstBlockVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n))) :
    fstBlockVec z = WithLp.toLp 2 (fun i ↦ z.ofLp (doubleFinEquiv n (Sum.inl i))) := rfl

/-- Second `n`-dimensional block projection from `EuclideanSpace ℝ (Fin (2 * n))`. -/
noncomputable def sndBlockVec {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (doubleFinEquiv n (Sum.inr i)))

/-- Definitional characterization of `sndBlockVec`. -/
theorem sndBlockVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n))) :
    sndBlockVec z = WithLp.toLp 2 (fun i ↦ z.ofLp (doubleFinEquiv n (Sum.inr i))) := rfl

/-- Projecting the first block of `pairBlockVec x₁ x₂` recovers `x₁`. -/
@[simp, grind =]
theorem fstBlockVec_pairBlockVec {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    fstBlockVec (pairBlockVec x₁ x₂) = x₁ :=
  PiLp.ext fun _ ↦ by simp [fstBlockVec_def]

/-- Projecting the second block of `pairBlockVec x₁ x₂` recovers `x₂`. -/
@[simp, grind =]
theorem sndBlockVec_pairBlockVec {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    sndBlockVec (pairBlockVec x₁ x₂) = x₂ :=
  PiLp.ext fun _ ↦ by simp [sndBlockVec_def]

/-- Reassembling `(fstBlockVec z, sndBlockVec z)` recovers `z`. -/
@[simp, grind =]
theorem pairBlockVec_fst_snd {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n))) :
    pairBlockVec (fstBlockVec z) (sndBlockVec z) = z := by
  apply PiLp.ext
  intro idx
  rw [ofLp_pairBlockVec, Function.comp_apply]
  rcases h : (doubleFinEquiv n).symm idx with i | i
  · have hidx : doubleFinEquiv n (Sum.inl i) = idx :=
      ((doubleFinEquiv n).eq_symm_apply).mp h.symm
    simp [fstBlockVec_def, hidx]
  · have hidx : doubleFinEquiv n (Sum.inr i) = idx :=
      ((doubleFinEquiv n).eq_symm_apply).mp h.symm
    simp [sndBlockVec_def, hidx]

/-- `fstBlockVec` commutes with vector subtraction. -/
@[simp]
theorem fstBlockVec_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n))) :
    fstBlockVec (z₁ - z₂) = fstBlockVec z₁ - fstBlockVec z₂ :=
  PiLp.ext fun _ ↦ rfl

/-- `sndBlockVec` commutes with vector subtraction. -/
@[simp]
theorem sndBlockVec_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n))) :
    sndBlockVec (z₁ - z₂) = sndBlockVec z₁ - sndBlockVec z₂ :=
  PiLp.ext fun _ ↦ rfl

/-- `pairBlockVec` commutes with vector addition. -/
@[simp]
theorem pairBlockVec_add {n : ℕ} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    pairBlockVec (x₁ + y₁) (x₂ + y₂) = pairBlockVec x₁ x₂ + pairBlockVec y₁ y₂ := by
  apply PiLp.ext
  intro idx
  change (Sum.elim (x₁ + y₁).ofLp (x₂ + y₂).ofLp ((doubleFinEquiv n).symm idx)) =
    (pairBlockVec x₁ x₂).ofLp idx + (pairBlockVec y₁ y₂).ofLp idx
  rw [ofLp_pairBlockVec, ofLp_pairBlockVec, Function.comp_apply, Function.comp_apply]
  cases (doubleFinEquiv n).symm idx <;> rfl

/-- Pythagorean identity for `pairBlockVec`: `‖pairBlockVec x₁ x₂‖² = ‖x₁‖² + ‖x₂‖²`. -/
theorem norm_sq_pairBlockVec {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖pairBlockVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← (doubleFinEquiv n).sum_comp]
  simp [Fintype.sum_sum_type]

/-- The norm of `fstBlockVec z` is at most `‖z‖`. -/
theorem norm_fstBlockVec_le {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖fstBlockVec z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hz := norm_sq_pairBlockVec (fstBlockVec z) (sndBlockVec z)
  rw [pairBlockVec_fst_snd] at hz
  linarith [sq_nonneg ‖sndBlockVec z‖]

/-- The norm of `sndBlockVec z` is at most `‖z‖`. -/
theorem norm_sndBlockVec_le {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖sndBlockVec z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hz := norm_sq_pairBlockVec (fstBlockVec z) (sndBlockVec z)
  rw [pairBlockVec_fst_snd] at hz
  linarith [sq_nonneg ‖fstBlockVec z‖]

/-- Linear convergence of a `2n`-dimensional state sequence to `pairBlockVec xStar yStar` implies
linear convergence of its first `n`-dimensional block to `xStar`. -/
theorem ConvergesLinearlyTo.fstBlockVec {n : ℕ} {z : ℕ → EuclideanSpace ℝ (Fin (2 * n))}
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (h : ConvergesLinearlyTo z (pairBlockVec xStar yStar)) :
    ConvergesLinearlyTo (fun k ↦ Papers.arxiv_2411_10808.fstBlockVec (z k)) xStar := by
  rw [convergesLinearlyTo_iff_norm] at h ⊢
  obtain ⟨K, hK, C, hC, β, hβ, hbound⟩ := h
  refine ⟨K, hK, C, hC, β, hβ, fun k hk ↦ ?_⟩
  calc ‖Papers.arxiv_2411_10808.fstBlockVec (z k) - xStar‖
      = ‖Papers.arxiv_2411_10808.fstBlockVec (z k - pairBlockVec xStar yStar)‖ := by
        rw [fstBlockVec_sub, fstBlockVec_pairBlockVec]
    _ ≤ ‖z k - pairBlockVec xStar yStar‖ := norm_fstBlockVec_le _
    _ ≤ C * β ^ k := hbound k hk

/-- Linear convergence of a `2n`-dimensional state sequence to `pairBlockVec xStar yStar` implies
linear convergence of its second `n`-dimensional block to `yStar`. -/
theorem ConvergesLinearlyTo.sndBlockVec {n : ℕ} {z : ℕ → EuclideanSpace ℝ (Fin (2 * n))}
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (h : ConvergesLinearlyTo z (pairBlockVec xStar yStar)) :
    ConvergesLinearlyTo (fun k ↦ Papers.arxiv_2411_10808.sndBlockVec (z k)) yStar := by
  rw [convergesLinearlyTo_iff_norm] at h ⊢
  obtain ⟨K, hK, C, hC, β, hβ, hbound⟩ := h
  refine ⟨K, hK, C, hC, β, hβ, fun k hk ↦ ?_⟩
  calc ‖Papers.arxiv_2411_10808.sndBlockVec (z k) - yStar‖
      = ‖Papers.arxiv_2411_10808.sndBlockVec (z k - pairBlockVec xStar yStar)‖ := by
        rw [sndBlockVec_sub, sndBlockVec_pairBlockVec]
    _ ≤ ‖z k - pairBlockVec xStar yStar‖ := norm_sndBlockVec_le _
    _ ≤ C * β ^ k := hbound k hk

/-- Time-varying `2n × 2n` inertial companion matrix with momentum parameter `α` and operator `P`:
`[[ (1 + α) P, -α P ], [ I, 0 ]]`. -/
def alphaCompanionMatrix {n : ℕ} (α : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (Matrix.fromBlocks ((1 + α) • P) (-α • P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).reindex
    (doubleFinEquiv n) (doubleFinEquiv n)

/-- Definitional characterization of `alphaCompanionMatrix`. -/
theorem alphaCompanionMatrix_def {n : ℕ} (α : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    alphaCompanionMatrix α P =
      (Matrix.fromBlocks ((1 + α) • P) (-α • P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).reindex
        (doubleFinEquiv n) (doubleFinEquiv n) := rfl

/-- Limiting `2n × 2n` FISTA companion matrix `[[ 2 P, -P ], [ I, 0 ]]` corresponding to `α = 1`.
-/
def fistaCompanionMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (Matrix.fromBlocks ((2 : ℝ) • P) (-P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).reindex
    (doubleFinEquiv n) (doubleFinEquiv n)

/-- Definitional characterization of `fistaCompanionMatrix`. -/
theorem fistaCompanionMatrix_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    fistaCompanionMatrix P =
      (Matrix.fromBlocks ((2 : ℝ) • P) (-P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).reindex
        (doubleFinEquiv n) (doubleFinEquiv n) := rfl

/-- At `α = 1`, `alphaCompanionMatrix 1 P` equals `fistaCompanionMatrix P`. -/
@[simp]
theorem alphaCompanionMatrix_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    alphaCompanionMatrix 1 P = fistaCompanionMatrix P := by
  ext i j
  simp only [alphaCompanionMatrix_def, fistaCompanionMatrix_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rcases (doubleFinEquiv n).symm i with a | a <;>
    rcases (doubleFinEquiv n).symm j with b | b
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.fromBlocks_apply₁₂, neg_smul, one_smul]
  · rfl
  · rfl

/-- Action of `alphaCompanionMatrix α P` on a stacked block vector `pairBlockVec x₁ x₂`. -/
@[simp, grind =]
theorem toEuclideanLin_alphaCompanionMatrix_pairBlockVec {n : ℕ} (α : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (alphaCompanionMatrix α P) (pairBlockVec x₁ x₂) =
      pairBlockVec ((1 + α) • Matrix.toEuclideanLin P x₁ - α • Matrix.toEuclideanLin P x₂) x₁ := by
  apply PiLp.ext
  intro idx
  change ((Matrix.fromBlocks ((1 + α) • P) (-α • P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).reindex
    (doubleFinEquiv n) (doubleFinEquiv n) *ᵥ
      (Sum.elim x₁.ofLp x₂.ofLp ∘ (doubleFinEquiv n).symm)) idx = _
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  have hcomp : ((Sum.elim x₁.ofLp x₂.ofLp ∘ (doubleFinEquiv n).symm) ∘ doubleFinEquiv n) =
      Sum.elim x₁.ofLp x₂.ofLp := funext fun s ↦ by simp
  rw [hcomp, Matrix.fromBlocks_mulVec]
  have hinl : Sum.elim x₁.ofLp x₂.ofLp ∘ Sum.inl = x₁.ofLp := rfl
  have hinr : Sum.elim x₁.ofLp x₂.ofLp ∘ Sum.inr = x₂.ofLp := rfl
  rw [hinl, hinr, ofLp_pairBlockVec, Function.comp_apply]
  rcases hidx : (doubleFinEquiv n).symm idx with i | i
  · simp [Matrix.smul_mulVec, Matrix.neg_mulVec, sub_eq_add_neg, hidx]
  · simp [hidx]

/-- Action of `fistaCompanionMatrix P` on a stacked block vector `pairBlockVec x₁ x₂`. -/
@[simp, grind =]
theorem toEuclideanLin_fistaCompanionMatrix_pairBlockVec {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (fistaCompanionMatrix P) (pairBlockVec x₁ x₂) =
      pairBlockVec ((2 : ℝ) • Matrix.toEuclideanLin P x₁ - Matrix.toEuclideanLin P x₂) x₁ := by
  rw [← alphaCompanionMatrix_one, toEuclideanLin_alphaCompanionMatrix_pairBlockVec]
  norm_num

/-- If `α k → 1`, then `alphaCompanionMatrix (α k) P` converges to `fistaCompanionMatrix P`. -/
theorem tendsto_alphaCompanionMatrix {n : ℕ} {α : ℕ → ℝ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun k ↦ alphaCompanionMatrix (α k) P)
      Filter.atTop (𝓝 (fistaCompanionMatrix P)) := by
  rw [← alphaCompanionMatrix_one P]
  have hcont : Continuous (fun t : ℝ ↦ alphaCompanionMatrix t P) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [alphaCompanionMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (doubleFinEquiv n).symm i with a | a <;>
      rcases (doubleFinEquiv n).symm j with b | b
    · change Continuous (fun t : ℝ ↦ (1 + t) * P a b)
      fun_prop
    · simp only [Matrix.fromBlocks_apply₁₂, neg_smul, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      fun_prop
    · exact continuous_const
    · exact continuous_const
  exact (hcont.tendsto 1).comp hα

/-- Every complex eigenvalue of the `Fin n ⊕ Fin n` block companion matrix
`Matrix.fromBlocks (2 • P) (-P) 1 0` has modulus strictly less than `1` when `σ(P) ⊆ [0, 1)`. -/
theorem norm_lt_one_of_mem_spectrum_fromBlocks_companion {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : complexSpectrum P ⊆ Complex.ofReal '' Set.Ico 0 1) {z : ℂ}
    (hz : z ∈ spectrum ℂ
      ((Matrix.fromBlocks ((2 : ℝ) • P) (-P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).map
        Complex.ofReal)) :
    ‖z‖ < 1 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  by_cases hz_half : 2 * z - 1 = 0
  · have hzeq : z = 1 / 2 := eq_div_of_mul_eq (by norm_num) (by linear_combination hz_half)
    rw [hzeq]; norm_num
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
  obtain ⟨v, hv, hEig⟩ := hz
  let PC : Matrix (Fin n) (Fin n) ℂ := P.map Complex.ofReal
  have hblocks :
      (Matrix.fromBlocks ((2 : ℝ) • P) (-P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).map
        Complex.ofReal =
        Matrix.fromBlocks ((2 : ℂ) • PC) (-PC) (1 : Matrix (Fin n) (Fin n) ℂ) 0 := by
    ext (i | i) (j | j)
    · simp [PC]
    · simp [PC]
    · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
      split_ifs <;> simp
    · simp
  rw [hblocks, Matrix.fromBlocks_mulVec] at hEig
  let v₁ : Fin n → ℂ := v ∘ Sum.inl
  let v₂ : Fin n → ℂ := v ∘ Sum.inr
  have hv_or : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
    by_contra! h
    exact hv (funext fun s ↦ by
      cases s with | inl i => exact congrFun h.1 i | inr i => exact congrFun h.2 i)
  have htop : (2 : ℂ) • (PC *ᵥ v₁) + (-PC) *ᵥ v₂ = z • v₁ := by
    ext i
    have hi := congrFun hEig (Sum.inl i)
    simpa [v₁, v₂, Matrix.smul_mulVec] using hi
  have hbot : v₁ = z • v₂ := by
    ext i
    have hi := congrFun hEig (Sum.inr i)
    simpa [v₁, v₂] using hi
  have hv₂_ne : v₂ ≠ 0 := fun hv₂ ↦ hv_or.elim (fun h1 ↦ h1 (by simp [hbot, hv₂])) (fun h2 ↦ h2 hv₂)
  have hv₁_ne : v₁ ≠ 0 := hbot ▸ smul_ne_zero hz0 hv₂_ne
  have hP_eig : (2 * z - 1) • (PC *ᵥ v₁) = (z ^ 2) • v₁ := by
    have hmul := congrArg (z • ·) htop
    rw [smul_add, smul_smul, Matrix.neg_mulVec, smul_neg, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_smul, ← hbot, smul_smul] at hmul
    calc (2 * z - 1) • (PC *ᵥ v₁)
        = (z * 2) • (PC *ᵥ v₁) + -(PC *ᵥ v₁) := by rw [sub_smul, one_smul, mul_comm, sub_eq_add_neg]
      _ = (z * z) • v₁ := by
        simpa only [Matrix.mulVec_smul, smul_smul] using hmul
      _ = (z ^ 2) • v₁ := by rw [sq]
  let μ : ℂ := z ^ 2 / (2 * z - 1)
  have hμ_eig : PC *ᵥ v₁ = μ • v₁ := by
    simpa [smul_smul, inv_mul_cancel₀ hz_half, μ, div_eq_inv_mul] using
      congrArg ((2 * z - 1)⁻¹ • ·) hP_eig
  obtain ⟨r, ⟨hr₀, hr₁⟩, hr_eq⟩ := hP (mem_complexSpectrum_iff.mpr ⟨v₁, hv₁_ne, hμ_eig⟩)
  have hquad : z ^ 2 - ((2 * r : ℝ) : ℂ) * z + (r : ℂ) = 0 := by
    have hmul := (eq_div_iff hz_half).mp hr_eq
    push_cast
    linear_combination -hmul
  have him : 2 * z.im * (z.re - r) = 0 := by
    have h := congrArg Complex.im hquad
    simp only [Complex.sub_im, Complex.add_im, sq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im] at h
    linarith
  have hre : z.re ^ 2 - z.im ^ 2 - 2 * r * z.re + r = 0 := by
    have h := congrArg Complex.re hquad
    simp only [Complex.sub_re, Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have hnsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_apply]
    rcases mul_eq_zero.mp him with h2im | hre_r
    · have him0 : z.im = 0 := by linarith
      have hr0 : (z.re - r) ^ 2 + r * (1 - r) = 0 := by nlinarith [him0, hre]
      have hnonneg1 : 0 ≤ (z.re - r) ^ 2 := sq_nonneg _
      have hnonneg2 : 0 ≤ r * (1 - r) := mul_nonneg hr₀ (by linarith)
      nlinarith
    · nlinarith
  have hsq : ‖z‖ ^ 2 < 1 := by rwa [Complex.sq_norm]
  nlinarith [norm_nonneg z]

/-- If `complexSpectrum P ⊆ [0, 1)`, then `realSpectralRadius (fistaCompanionMatrix P) < 1`. -/
theorem realSpectralRadius_fistaCompanionMatrix_lt_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : complexSpectrum P ⊆ Complex.ofReal '' Set.Ico 0 1) :
    realSpectralRadius (fistaCompanionMatrix P) < 1 := by
  rw [realSpectralRadius_lt_iff zero_lt_one]
  intro z hz
  have hmap : (fistaCompanionMatrix P).map Complex.ofReal =
      Matrix.reindexAlgEquiv ℂ ℂ (doubleFinEquiv n)
        ((Matrix.fromBlocks ((2 : ℝ) • P) (-P) (1 : Matrix (Fin n) (Fin n) ℝ) 0).map
          Complex.ofReal) := by
    ext i j
    simp [fistaCompanionMatrix_def]
  rw [complexSpectrum_def, hmap, AlgEquiv.spectrum_eq] at hz
  exact norm_lt_one_of_mem_spectrum_fromBlocks_companion hP hz

/-! ### Isometric Action Characterization and Spectral Bounds for PnP and RED Operators -/

private theorem isHermitian_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hM

/-- A symmetric matrix `M` whose spectrum lies in `[0, 1]` is nonexpansive in the Euclidean norm:
`‖M x‖ ≤ ‖x‖` for every `x`. -/
theorem norm_toEuclideanLin_le_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hσ : complexSpectrum M ⊆ Complex.ofReal '' Set.Icc 0 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin M x‖ ≤ ‖x‖ := by
  have hH := isHermitian_of_isSymm hM
  let b := hH.eigenvectorBasis
  have heig_mem : ∀ i : Fin n, hH.eigenvalues i ∈ Set.Icc 0 1 := fun i ↦ by
    have hi : (hH.eigenvalues i : ℂ) ∈ complexSpectrum M := by
      rw [complexSpectrum_eq_image_eigenvalues hH]
      exact ⟨hH.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    obtain ⟨t, ht, hteq⟩ := hσ hi
    rwa [← Complex.ofReal_injective hteq]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← b.repr.norm_map (Matrix.toEuclideanLin M x), ← b.repr.norm_map x,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [repr_eigenvectorBasis_toEuclideanLin hH x i, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, mul_pow]
  have hi := heig_mem i
  have hle1 : (hH.eigenvalues i) ^ 2 ≤ 1 := by nlinarith [hi.1, hi.2]
  nlinarith [sq_nonneg ((b.repr x).ofLp i)]

/-- For a symmetric matrix `M` with `complexSpectrum M ⊆ [0, 1]`, `‖M x‖ = ‖x‖` holds if and only
if `M x = x`. -/
theorem norm_toEuclideanLin_eq_iff_fixed {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hσ : complexSpectrum M ⊆ Complex.ofReal '' Set.Icc 0 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin M x‖ = ‖x‖ ↔ Matrix.toEuclideanLin M x = x := by
  refine ⟨fun hnorm ↦ ?_, fun hx ↦ by rw [hx]⟩
  have hH := isHermitian_of_isSymm hM
  let b := hH.eigenvectorBasis
  have heig_mem : ∀ i : Fin n, hH.eigenvalues i ∈ Set.Icc 0 1 := fun i ↦ by
    have hi : (hH.eigenvalues i : ℂ) ∈ complexSpectrum M := by
      rw [complexSpectrum_eq_image_eigenvalues hH]
      exact ⟨hH.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    obtain ⟨t, ht, hteq⟩ := hσ hi
    rwa [← Complex.ofReal_injective hteq]
  have hsq : ‖b.repr (Matrix.toEuclideanLin M x)‖ ^ 2 = ‖b.repr x‖ ^ 2 := by
    rw [b.repr.norm_map, b.repr.norm_map, hnorm]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  have hdiff : (∑ i : Fin n, (1 - (hH.eigenvalues i) ^ 2) * ((b.repr x).ofLp i) ^ 2) = 0 := by
    have hterm : (∑ i : Fin n, ‖(b.repr (Matrix.toEuclideanLin M x)).ofLp i‖ ^ 2) =
        ∑ i : Fin n, (hH.eigenvalues i) ^ 2 * ((b.repr x).ofLp i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [repr_eigenvectorBasis_toEuclideanLin hH x i, Real.norm_eq_abs, sq_abs, mul_pow]
    have hterm2 : (∑ i : Fin n, ‖(b.repr x).ofLp i‖ ^ 2) =
        ∑ i : Fin n, ((b.repr x).ofLp i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hterm, hterm2] at hsq
    have hsub : (∑ i : Fin n, ((b.repr x).ofLp i) ^ 2) -
        (∑ i : Fin n, (hH.eigenvalues i) ^ 2 * ((b.repr x).ofLp i) ^ 2) = 0 := by linarith
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with i
    ring
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (1 - (hH.eigenvalues i) ^ 2) * ((b.repr x).ofLp i) ^ 2 := fun i _ ↦ by
    have hi := heig_mem i
    exact mul_nonneg (by nlinarith [hi.1, hi.2]) (sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
  apply b.repr.injective
  apply PiLp.ext
  intro i
  change (b.repr (Matrix.toEuclideanLin M x)).ofLp i = (b.repr x).ofLp i
  rw [repr_eigenvectorBasis_toEuclideanLin hH x i]
  rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hlam | hc
  · have hi := heig_mem i
    have hlam1 : hH.eigenvalues i = 1 := by nlinarith [hi.1]
    rw [hlam1, one_mul]
  · have hc0 : (b.repr x).ofLp i = 0 := sq_eq_zero_iff.mp hc
    change hH.eigenvalues i * (b.repr x).ofLp i = (b.repr x).ofLp i
    rw [hc0, mul_zero]

/-- The Plug-and-Play linear iteration operator `P_γ = W * (I - γ Aᵀ A)`. -/
def pnpOperator {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  W * (1 - γ • (Aᵀ * A))

/-- Definitional characterization of `pnpOperator`. -/
theorem pnpOperator_def {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ) :
    pnpOperator W A γ = W * (1 - γ • (Aᵀ * A)) := rfl

/-- Action of `pnpOperator W A γ` on `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem toEuclideanLin_pnpOperator {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (pnpOperator W A γ) x =
      Matrix.toEuclideanLin W (x - γ • Matrix.toEuclideanLin (Aᵀ * A) x) := by
  apply PiLp.ext
  intro i
  change ((W * (1 - γ • (Aᵀ * A))) *ᵥ x.ofLp) i =
    (W *ᵥ (x.ofLp - γ • ((Aᵀ * A) *ᵥ x.ofLp))) i
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- The Regularization-by-Denoising linear iteration operator
`P_{μ,θ} = (I + μ Aᵀ A)⁻¹ * (θ W + (1 - θ) I)`. -/
noncomputable def redOperator {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (μ θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + μ • (Aᵀ * A))⁻¹ * (θ • W + (1 - θ) • 1)

/-- Definitional characterization of `redOperator`. -/
theorem redOperator_def {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (μ θ : ℝ) :
    redOperator W A μ θ = (1 + μ • (Aᵀ * A))⁻¹ * (θ • W + (1 - θ) • 1) := rfl

/-- For `μ ≥ 0`, the regularized Gram matrix `1 + μ • (Aᵀ * A)` is positive definite. -/
theorem posDef_one_add_smul_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (1 + μ • (Aᵀ * A)).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((posSemidef_transpose_mul_self A).smul hμ)

/-- For `μ ≥ 0`, the regularized Gram matrix `1 + μ • (Aᵀ * A)` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    IsUnit (1 + μ • (Aᵀ * A)) :=
  (posDef_one_add_smul_transpose_mul_self A hμ).isUnit

/-- Right inverse identity `(1 + μ • (Aᵀ * A)) * (1 + μ • (Aᵀ * A))⁻¹ = 1` for `μ ≥ 0`. -/
theorem mul_inv_one_add_smul_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (1 + μ • (Aᵀ * A)) * (1 + μ • (Aᵀ * A))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_smul_transpose_mul_self A hμ))

/-- Left inverse identity `(1 + μ • (Aᵀ * A))⁻¹ * (1 + μ • (Aᵀ * A)) = 1` for `μ ≥ 0`. -/
theorem inv_mul_one_add_smul_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (1 + μ • (Aᵀ * A))⁻¹ * (1 + μ • (Aᵀ * A)) = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_smul_transpose_mul_self A hμ))

private theorem star_dotProduct_map_ofReal_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (w : Fin n → ℂ) :
    star w ⬝ᵥ (M.map Complex.ofReal *ᵥ w) =
      (((fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Matrix.map_apply,
      Complex.ofReal_re, Complex.ofReal_im, Pi.star_apply, RCLike.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hsum1 : (∑ i : Fin n, ∑ j : Fin n, (w i).re * (M i j * (w j).im)) =
        ∑ i : Fin n, ∑ j : Fin n, (w i).im * (M i j * (w j).re) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM.apply i j]
      ring
    have hmul_im : ∀ i j : Fin n,
        ((star w i) * ((M.map Complex.ofReal i j) * w j)).im =
          (w i).re * (M i j * (w j).im) - (w i).im * (M i j * (w j).re) := fun i j ↦ by
      simp [RCLike.star_def, Complex.mul_im, Complex.mul_re]
      ring
    simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Finset.mul_sum, hmul_im,
      Complex.ofReal_im]
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, ((w i).re * (M i j * (w j).im) - (w i).im * (M i j * (w j).re))) =
        (∑ j : Fin n, (w i).re * (M i j * (w j).im)) -
        (∑ j : Fin n, (w i).im * (M i j * (w j).re)) := fun i ↦ by
      rw [← Finset.sum_sub_distrib]
    have houter :
        (∑ x : Fin n, ((∑ x_1 : Fin n, (w x).re * (M x x_1 * (w x_1).im)) -
          (∑ x_1 : Fin n, (w x).im * (M x x_1 * (w x_1).re)))) =
        (∑ x : Fin n, ∑ x_1 : Fin n, (w x).re * (M x x_1 * (w x_1).im)) -
        (∑ x : Fin n, ∑ x_1 : Fin n, (w x).im * (M x x_1 * (w x_1).re)) := by
      rw [← Finset.sum_sub_distrib]
    calc ∑ x : Fin n, ∑ x_1 : Fin n,
          ((w x).re * (M x x_1 * (w x_1).im) - (w x).im * (M x x_1 * (w x_1).re))
        = ∑ x : Fin n, ((∑ x_1 : Fin n, (w x).re * (M x x_1 * (w x_1).im)) -
            (∑ x_1 : Fin n, (w x).im * (M x x_1 * (w x_1).re))) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = (∑ x : Fin n, ∑ x_1 : Fin n, (w x).re * (M x x_1 * (w x_1).im)) -
          (∑ x : Fin n, ∑ x_1 : Fin n, (w x).im * (M x x_1 * (w x_1).re)) := houter
      _ = 0 := by rw [hsum1, sub_self]

private theorem complexSpectrum_mul_posDef_subset_Ici {n : ℕ}
    {T S : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) (hS : S.PosDef) :
    complexSpectrum (T * S) ⊆ Complex.ofReal '' Set.Ici 0 := by
  intro z hz
  obtain ⟨v, hv, hEig⟩ := mem_complexSpectrum_iff.mp hz
  let TC : Matrix (Fin n) (Fin n) ℂ := T.map Complex.ofReal
  let SC : Matrix (Fin n) (Fin n) ℂ := S.map Complex.ofReal
  have hmul : (T * S).map Complex.ofReal = TC * SC := Complex.ofRealHom.mapMatrix.map_mul T S
  rw [hmul, ← Matrix.mulVec_mulVec] at hEig
  let w : Fin n → ℂ := SC *ᵥ v
  have hTw : star w ⬝ᵥ (TC *ᵥ w) = z * (star v ⬝ᵥ (SC *ᵥ v)) := by
    rw [hEig, dotProduct_smul, smul_eq_mul]
    congr 1
    have hSH : SCᴴ = SC := (hS.isHermitian.map_ofReal : SC.IsHermitian)
    calc star (SC *ᵥ v) ⬝ᵥ v = (star v ᵥ* SCᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (SC *ᵥ v) := by rw [hSH, Matrix.dotProduct_mulVec]
  let wRe : Fin n → ℝ := fun i ↦ (w i).re
  let wIm : Fin n → ℝ := fun i ↦ (w i).im
  let vRe : Fin n → ℝ := fun i ↦ (v i).re
  let vIm : Fin n → ℝ := fun i ↦ (v i).im
  let r₁ : ℝ := wRe ⬝ᵥ (T *ᵥ wRe) + wIm ⬝ᵥ (T *ᵥ wIm)
  let r₂ : ℝ := vRe ⬝ᵥ (S *ᵥ vRe) + vIm ⬝ᵥ (S *ᵥ vIm)
  have hr₁_nonneg : 0 ≤ r₁ :=
    add_nonneg (hT.dotProduct_mulVec_nonneg wRe) (hT.dotProduct_mulVec_nonneg wIm)
  have hv_or : vRe ≠ 0 ∨ vIm ≠ 0 := by
    by_contra! h
    exact hv (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hr₂_pos : 0 < r₂ := by
    rcases hv_or with hvRe | hvIm
    · exact add_pos_of_pos_of_nonneg
        (hS.dotProduct_mulVec_pos hvRe) (hS.posSemidef.dotProduct_mulVec_nonneg vIm)
    · exact add_pos_of_nonneg_of_pos
        (hS.posSemidef.dotProduct_mulVec_nonneg vRe) (hS.dotProduct_mulVec_pos hvIm)
  rw [star_dotProduct_map_ofReal_mulVec hT.isHermitian.isSymm w,
    star_dotProduct_map_ofReal_mulVec hS.isHermitian.isSymm v] at hTw
  change (r₁ : ℂ) = z * (r₂ : ℂ) at hTw
  have hz_eq : z = ((r₁ / r₂ : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hr₂_pos.ne') hTw.symm
  exact ⟨r₁ / r₂, div_nonneg hr₁_nonneg hr₂_pos.le, hz_eq.symm⟩

/-- For a symmetric admissible denoiser `(W, A)` and step size `γ > 0` satisfying
`γ * gramMaxEigenvalue A < 1`, the PnP iteration operator has complex spectrum strictly inside
`[0, 1)`. -/
theorem complexSpectrum_pnpOperator_subset_Ico {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hγ₀ : 0 < γ) (hγ₁ : γ * gramMaxEigenvalue A < 1) :
    complexSpectrum (pnpOperator W A γ) ⊆ Complex.ofReal '' Set.Ico 0 1 := by
  let G : Matrix (Fin n) (Fin n) ℝ := 1 - γ • (Aᵀ * A)
  have hGSymm : G.IsSymm := Matrix.isSymm_one.sub ((isHermitian_transpose_mul_self A).isSymm.smul γ)
  have hGHerm : G.IsHermitian := isHermitian_of_isSymm hGSymm
  have hW_psd : W.PosSemidef := by
    rw [isHermitian_posSemidef_iff_complexSpectrum_subset_Ici (isHermitian_of_isSymm hW)]
    exact hWA.spectrum_subset.trans (Set.image_mono Set.Icc_subset_Ici_self)
  have hG_quad : ∀ x : EuclideanSpace ℝ (Fin n),
      x.ofLp ⬝ᵥ (G *ᵥ x.ofLp) = ‖x‖ ^ 2 - γ * ‖Matrix.toEuclideanLin A x‖ ^ 2 := fun x ↦ by
    rw [norm_toEuclideanLin_sq_eq_inner_gram, PiLp.inner_apply, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply]
    change x.ofLp ⬝ᵥ ((1 - γ • (Aᵀ * A)) *ᵥ x.ofLp) =
      (x.ofLp ⬝ᵥ x.ofLp) - γ * (((Aᵀ * A) *ᵥ x.ofLp) ⬝ᵥ x.ofLp)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_comm ((Aᵀ * A) *ᵥ x.ofLp) x.ofLp]
  have hG_pd : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hGHerm fun v hv ↦ ?_
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    change 0 < x.ofLp ⬝ᵥ (G *ᵥ x.ofLp)
    rw [hG_quad x]
    have hmul : γ * ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (γ * gramMaxEigenvalue A) * ‖x‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_toEuclideanLin_sq_le_gramMaxEigenvalue A x) hγ₀.le
    nlinarith
  have hG_spec : complexSpectrum G ⊆ Complex.ofReal '' Set.Icc 0 1 := by
    rw [complexSpectrum_eq_image_eigenvalues hGHerm,
      Set.image_subset_image_iff Complex.ofReal_injective, Set.range_subset_iff]
    intro i
    refine ⟨(hG_pd.eigenvalues_pos i).le, ?_⟩
    let u := hGHerm.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hGHerm.eigenvectorBasis.orthonormal.1 i
    have heq := hGHerm.eigenvalues_eq i
    have hnonneg : 0 ≤ γ * ‖Matrix.toEuclideanLin A u‖ ^ 2 := by positivity
    have hquad := hG_quad u
    rw [hu_norm, one_pow] at hquad
    rw [heq]
    simpa [u, star_trivial] using (by linarith : u.ofLp ⬝ᵥ (G *ᵥ u.ofLp) ≤ 1)
  intro z hz
  obtain ⟨r, hr₀, rfl⟩ := complexSpectrum_mul_posDef_subset_Ici hW_psd hG_pd hz
  refine ⟨r, ⟨hr₀, ?_⟩, rfl⟩
  by_contra! hr₁
  obtain ⟨x, hx_ne, hx_eig⟩ := exists_real_eigenvector_of_ofReal_mem_complexSpectrum hz
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hWG : Matrix.toEuclideanLin (pnpOperator W A γ) x =
      Matrix.toEuclideanLin W (Matrix.toEuclideanLin G x) :=
    PiLp.ext fun i ↦ by
      change ((W * G) *ᵥ x.ofLp) i = (W *ᵥ (G *ᵥ x.ofLp)) i
      rw [← Matrix.mulVec_mulVec]
  have hnorm_eq : r * ‖x‖ = ‖Matrix.toEuclideanLin W (Matrix.toEuclideanLin G x)‖ := by
    rw [← abs_of_nonneg hr₀, ← Real.norm_eq_abs, ← norm_smul, ← hx_eig, hWG]
  have hle₁ := norm_toEuclideanLin_le_of_isSymm hW hWA.spectrum_subset (Matrix.toEuclideanLin G x)
  have hle₂ := norm_toEuclideanLin_le_of_isSymm hGSymm hG_spec x
  have hr_le : ‖x‖ ≤ r * ‖x‖ := le_mul_of_one_le_left hx_pos.le hr₁
  have hGx : Matrix.toEuclideanLin G x = x :=
    (norm_toEuclideanLin_eq_iff_fixed hGSymm hG_spec x).mp (by linarith)
  have hWx : Matrix.toEuclideanLin W x = x := by
    rw [hGx] at hnorm_eq hle₁
    exact (norm_toEuclideanLin_eq_iff_fixed hW hWA.spectrum_subset x).mp (by linarith)
  have hAx0 : Matrix.toEuclideanLin A x = 0 := by
    have hsub : x - γ • Matrix.toEuclideanLin (Aᵀ * A) x = x := by
      have hGlin : Matrix.toEuclideanLin G x = x - γ • Matrix.toEuclideanLin (Aᵀ * A) x :=
        PiLp.ext fun i ↦ by
          change ((1 - γ • (Aᵀ * A)) *ᵥ x.ofLp) i = (x.ofLp - γ • ((Aᵀ * A) *ᵥ x.ofLp)) i
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rwa [← hGlin]
    have hgram0 := (smul_eq_zero.mp (sub_eq_self.mp hsub)).resolve_left hγ₀.ne'
    exact (toEuclideanLin_transpose_mul_self_eq_zero_iff A x).mp hgram0
  exact hx_ne (hWA.eq_zero_of_ker_of_fixed hAx0 hWx)

/-- Interval form of `complexSpectrum_pnpOperator_subset_Ico`: for any
`γ ∈ (0, 1 / gramMaxEigenvalue A)`, `complexSpectrum (pnpOperator W A γ) ⊆ [0, 1)`. -/
theorem complexSpectrum_pnpOperator_subset_Ico_of_mem_Ioo {m n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hγ : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue A)) :
    complexSpectrum (pnpOperator W A γ) ⊆ Complex.ofReal '' Set.Ico 0 1 := by
  have hL_pos : 0 < gramMaxEigenvalue A := by
    by_contra! hL0
    have hzero : gramMaxEigenvalue A = 0 := le_antisymm hL0 (gramMaxEigenvalue_nonneg A)
    have := hγ.1.trans hγ.2
    simp [hzero] at this
  exact complexSpectrum_pnpOperator_subset_Ico hW hWA hγ.1 ((lt_div_iff₀ hL_pos).mp hγ.2)

/-- For a symmetric admissible denoiser `(W, A)`, `θ ∈ (0, 1]`, and `μ > 0`, the RED iteration
operator `redOperator W A μ θ` has complex spectrum strictly inside `[0, 1)`. -/
theorem complexSpectrum_redOperator_subset_Ico {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ θ : ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hθ : θ ∈ Set.Ioc 0 1) (hμ : 0 < μ) :
    complexSpectrum (redOperator W A μ θ) ⊆ Complex.ofReal '' Set.Ico 0 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + μ • (Aᵀ * A)
  let H : Matrix (Fin n) (Fin n) ℝ := M⁻¹
  let Wθ : Matrix (Fin n) (Fin n) ℝ := θ • W + (1 - θ) • 1
  have hMSymm : M.IsSymm := Matrix.isSymm_one.add ((isHermitian_transpose_mul_self A).isSymm.smul μ)
  have hHSymm : H.IsSymm := by
    dsimp [H]; rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hMSymm.eq]
  have hHHerm : H.IsHermitian := isHermitian_of_isSymm hHSymm
  have hWθSymm : Wθ.IsSymm := (hW.smul θ).add (Matrix.isSymm_one.smul (1 - θ))
  have hWθHerm : Wθ.IsHermitian := isHermitian_of_isSymm hWθSymm
  have hM_pd : M.PosDef := posDef_one_add_smul_transpose_mul_self A hμ.le
  have hMH : M * H = 1 := mul_inv_one_add_smul_transpose_mul_self A hμ.le
  have hHM : H * M = 1 := inv_mul_one_add_smul_transpose_mul_self A hμ.le
  have hH_unit : IsUnit H := IsUnit.of_mul_eq_one M hHM
  have hH_pd : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHHerm fun v hv ↦ ?_
    have hHv_ne : H *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (M * H) *ᵥ v := by rw [hMH]
        _ = M *ᵥ (H *ᵥ v) := (Matrix.mulVec_mulVec v M H).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have heq : v ⬝ᵥ (H *ᵥ v) = (H *ᵥ v) ⬝ᵥ (M *ᵥ (H *ᵥ v)) := by
      calc v ⬝ᵥ (H *ᵥ v) = ((M * H) *ᵥ v) ⬝ᵥ (H *ᵥ v) := by rw [hMH, Matrix.one_mulVec]
        _ = (M *ᵥ (H *ᵥ v)) ⬝ᵥ (H *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
        _ = (H *ᵥ v) ⬝ᵥ (M *ᵥ (H *ᵥ v)) := dotProduct_comm _ _
    exact heq ▸ hM_pd.dotProduct_mulVec_pos hHv_ne
  have hWθ_spec : complexSpectrum Wθ ⊆ Complex.ofReal '' Set.Icc 0 1 := by
    intro z hz
    have hz' := hz
    rw [complexSpectrum_eq_image_eigenvalues hWθHerm] at hz'
    obtain ⟨r, _, rfl⟩ := hz'
    obtain ⟨u, hu_ne, hu_eig⟩ := exists_real_eigenvector_of_ofReal_mem_complexSpectrum hz
    have hWu : Matrix.toEuclideanLin W u = ((r - (1 - θ)) / θ) • u := by
      have hlin : θ • Matrix.toEuclideanLin W u + (1 - θ) • u = r • u := by
        rw [← hu_eig]
        refine PiLp.ext fun i ↦ ?_
        change (θ * (W *ᵥ u.ofLp) i + (1 - θ) * u.ofLp i) = (((θ • W + (1 - θ) • 1) *ᵥ u.ofLp) i)
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
      have hsub : θ • Matrix.toEuclideanLin W u = (r - (1 - θ)) • u := by
        rw [sub_smul, ← hlin, add_sub_cancel_right]
      simpa [smul_smul, inv_mul_cancel₀ hθ.1.ne', div_eq_inv_mul] using congrArg (θ⁻¹ • ·) hsub
    have hmemW : (((r - (1 - θ)) / θ : ℝ) : ℂ) ∈ complexSpectrum W := by
      rw [ofReal_mem_complexSpectrum_iff_mem_spectrum_real,
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      exact ⟨u.ofLp, fun h0 ↦ hu_ne (WithLp.ofLp_injective 2 h0), congrArg WithLp.ofLp hWu⟩
    obtain ⟨t, ⟨ht₀, ht₁⟩, hteq⟩ := hWA.spectrum_subset hmemW
    have hrt : r - (1 - θ) = t * θ := (div_eq_iff hθ.1.ne').mp (Complex.ofReal_injective hteq).symm
    exact ⟨r, ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩, rfl⟩
  have hWθ_psd : Wθ.PosSemidef := by
    rw [isHermitian_posSemidef_iff_complexSpectrum_subset_Ici hWθHerm]
    exact hWθ_spec.trans (Set.image_mono Set.Icc_subset_Ici_self)
  have hH_spec : complexSpectrum H ⊆ Complex.ofReal '' Set.Icc 0 1 := by
    intro z hz
    have hz' := hz
    rw [complexSpectrum_eq_image_eigenvalues hHHerm] at hz'
    obtain ⟨r, _, rfl⟩ := hz'
    obtain ⟨t, ht, hteq⟩ := (isHermitian_posDef_iff_complexSpectrum_subset_Ioi hHHerm).mp hH_pd hz
    have hr_pos : 0 < r := Complex.ofReal_injective hteq ▸ ht
    obtain ⟨u, hu_ne, hu_eig⟩ := exists_real_eigenvector_of_ofReal_mem_complexSpectrum hz
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hMu : u = r • Matrix.toEuclideanLin M u := by
      have h1 : Matrix.toEuclideanLin M (Matrix.toEuclideanLin H u) = u :=
        PiLp.ext fun i ↦ by
          change (M *ᵥ (H *ᵥ u.ofLp)) i = u.ofLp i
          rw [Matrix.mulVec_mulVec, hMH, Matrix.one_mulVec]
      rw [hu_eig, map_smul] at h1
      exact h1.symm
    have hinner : ‖u‖ ^ 2 = r * (‖u‖ ^ 2 + μ * ‖Matrix.toEuclideanLin A u‖ ^ 2) := by
      have h2 := congrArg (fun v ↦ ⟪u, v⟫_ℝ) hMu
      rw [real_inner_self_eq_norm_sq, real_inner_smul_right] at h2
      have hMu_expand : Matrix.toEuclideanLin M u = u + μ • Matrix.toEuclideanLin (Aᵀ * A) u :=
        PiLp.ext fun i ↦ by
          change ((1 + μ • (Aᵀ * A)) *ᵥ u.ofLp) i = (u.ofLp + μ • ((Aᵀ * A) *ᵥ u.ofLp)) i
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rwa [hMu_expand, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
        ← norm_toEuclideanLin_sq_eq_inner_gram] at h2
    have hnonneg : 0 ≤ μ * ‖Matrix.toEuclideanLin A u‖ ^ 2 := by positivity
    exact ⟨r, ⟨hr_pos.le, by nlinarith⟩, rfl⟩
  have hsim : redOperator W A μ θ = H * (Wθ * H) * H⁻¹ := by
    dsimp [redOperator, H, Wθ, M]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit), Matrix.mul_one]
  intro z hz
  have hz_sim : z ∈ complexSpectrum (Wθ * H) := by
    rwa [hsim, complexSpectrum_conj_isUnit hH_unit] at hz
  obtain ⟨r, hr₀, rfl⟩ := complexSpectrum_mul_posDef_subset_Ici hWθ_psd hH_pd hz_sim
  refine ⟨r, ⟨hr₀, ?_⟩, rfl⟩
  by_contra! hr₁
  obtain ⟨x, hx_ne, hx_eig⟩ := exists_real_eigenvector_of_ofReal_mem_complexSpectrum hz
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hHWθ : Matrix.toEuclideanLin (redOperator W A μ θ) x =
      Matrix.toEuclideanLin H (Matrix.toEuclideanLin Wθ x) :=
    PiLp.ext fun i ↦ by
      change ((H * Wθ) *ᵥ x.ofLp) i = (H *ᵥ (Wθ *ᵥ x.ofLp)) i
      rw [← Matrix.mulVec_mulVec]
  have hnorm_eq : r * ‖x‖ = ‖Matrix.toEuclideanLin H (Matrix.toEuclideanLin Wθ x)‖ := by
    rw [← abs_of_nonneg hr₀, ← Real.norm_eq_abs, ← norm_smul, ← hx_eig, hHWθ]
  have hle₁ := norm_toEuclideanLin_le_of_isSymm hHSymm hH_spec (Matrix.toEuclideanLin Wθ x)
  have hle₂ := norm_toEuclideanLin_le_of_isSymm hWθSymm hWθ_spec x
  have hr_le : ‖x‖ ≤ r * ‖x‖ := le_mul_of_one_le_left hx_pos.le hr₁
  have hWθx : Matrix.toEuclideanLin Wθ x = x :=
    (norm_toEuclideanLin_eq_iff_fixed hWθSymm hWθ_spec x).mp (by linarith)
  have hHx : Matrix.toEuclideanLin H x = x := by
    rw [hWθx] at hnorm_eq hle₁
    exact (norm_toEuclideanLin_eq_iff_fixed hHSymm hH_spec x).mp (by linarith)
  have hWx : Matrix.toEuclideanLin W x = x := by
    have hexpand : Matrix.toEuclideanLin Wθ x = θ • Matrix.toEuclideanLin W x + (1 - θ) • x :=
      PiLp.ext fun i ↦ by
        change ((θ • W + (1 - θ) • 1) *ᵥ x.ofLp) i = (θ • (W *ᵥ x.ofLp) + (1 - θ) • x.ofLp) i
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hexpand] at hWθx
    have hdiff : θ • (Matrix.toEuclideanLin W x - x) = 0 := by
      have h1 : (1 - θ) • x = x - θ • x := by rw [sub_smul, one_smul]
      rw [h1] at hWθx
      have hWθx' : θ • Matrix.toEuclideanLin W x - θ • x = 0 := sub_eq_zero.mpr <| by
        calc θ • Matrix.toEuclideanLin W x
            = (θ • Matrix.toEuclideanLin W x + (x - θ • x)) - (x - θ • x) := by abel
          _ = x - (x - θ • x) := by rw [hWθx]
          _ = θ • x := by abel
      rwa [smul_sub]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hθ.1.ne')
  have hAx0 : Matrix.toEuclideanLin A x = 0 := by
    have hMx : Matrix.toEuclideanLin M x = x := by
      calc Matrix.toEuclideanLin M x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin H x) := by
            rw [hHx]
        _ = x := PiLp.ext fun i ↦ by
            change (M *ᵥ (H *ᵥ x.ofLp)) i = x.ofLp i
            rw [Matrix.mulVec_mulVec, hMH, Matrix.one_mulVec]
    have hexpand : Matrix.toEuclideanLin M x = x + μ • Matrix.toEuclideanLin (Aᵀ * A) x :=
      PiLp.ext fun i ↦ by
        change ((1 + μ • (Aᵀ * A)) *ᵥ x.ofLp) i = (x.ofLp + μ • ((Aᵀ * A) *ᵥ x.ofLp)) i
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hexpand] at hMx
    have hsmul : μ • Matrix.toEuclideanLin (Aᵀ * A) x = 0 := by
      have := congrArg (· - x) hMx
      simpa using this
    have hgram0 := (smul_eq_zero.mp hsmul).resolve_left hμ.ne'
    exact (toEuclideanLin_transpose_mul_self_eq_zero_iff A x).mp hgram0
  exact hx_ne (hWA.eq_zero_of_ker_of_fixed hAx0 hWx)

end Papers.arxiv_2411_10808
