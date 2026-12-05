module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Gorbunov, Nikolay Yudin, Vera
   Soboleva, Aibek Alanov, Alexey Naumov, Maxim Rakhuba, "Group and Shuffle: Efficient
   Structured Orthogonal Parametrization", arXiv:2406.10019 (v1),
   https://arxiv.org/abs/2406.10019. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Papers.arxiv_2406_10019.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Orthogonal Fine-Tuning, GSOFT, and Double GSOFT

This module formalizes the orthogonal fine-tuning (OFT), Group-and-Shuffle orthogonal fine-tuning
(GSOFT), and two-sided orthogonal fine-tuning (Double GSOFT) constructions from
`arXiv:2406.10019v1`, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2406.10019».oftCayleyBlock`: Cayley block `(1 + K) * (1 - K)⁻¹` and its identity
  `oftCayleyBlock_eq_realCayley_neg : oftCayleyBlock K = Matrix.realCayley (-K)`.
- `Papers.«arxiv-2406.10019».oftBlockMatrix`: block-diagonal OFT parametrization and orthogonality.
- `Papers.«arxiv-2406.10019».oftForward`, `Papers.«arxiv-2406.10019».oft_preserves_neuron_gram`:
  forward pass `y = (Q * W0)ᵀ *ᵥ x` and preservation of the neuron Gram matrix `W0ᵀ * W0`.
- `Papers.«arxiv-2406.10019».gsoftMatrix`: $\mathcal{GS}(P^\top, P, I)$ orthogonal fine-tuning
  matrix `Pᵀ * L * P * R` with $P = P_{(r, br)}$ and Cayley blocks, membership in `InGSClass`,
  orthogonality, identity initialization at `K = 0`, and zero-overhead weight merging.
- `Papers.«arxiv-2406.10019».singleSidedOFT_isFullSVD`,
  `Papers.«arxiv-2406.10019».doubleGSOFTForward`, `Papers.«arxiv-2406.10019».doubleGSOFT_isFullSVD`,
  `Papers.«arxiv-2406.10019».doubleGSOFT_witness`: SVD adaptation for single-sided OFT and
  two-sided Double GSOFT together with an explicit non-diagonal $4 \times 4$ witness.

## Source correspondence

- Section 2 (`\label{sec:oft}`, `arxiv.tex:125-143`): `oftCayleyBlock`, `oftBlockMatrix`,
  `oftForward`, `oft_preserves_neuron_gram`.
- Section 6.1 (`\label{seq:gsoft}`, `arxiv.tex:419-428`): `gsoftMatrix`,
  `gsoftMatrix_mem_inGSClass`, `gsoftMatrix_mem_orthogonalGroup`, `gsoftMatrix_init_eq_one`,
  `gsoft_weight_merge`.
- Section 6.2 (`arxiv.tex:430-438`): `singleSidedOFT_isFullSVD`, `doubleGSOFTForward`,
  `doubleGSOFT_isFullSVD`, `doubleGSOFT_singularValues_eq`, `doubleGSOFT_witness`.
-/

public section

namespace Papers.arxiv_2406_10019

open scoped Matrix

/-! ### Section 2: OFT and Cayley Parametrization -/

section OFT

/-- Cayley parametrization `(1 + K) * (1 - K)⁻¹` used for orthogonal blocks in OFT and GSOFT. -/
noncomputable def oftCayleyBlock {b : ℕ} (K : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b) (Fin b) ℝ :=
  (1 + K) * (1 - K)⁻¹

/-- Definitional unfolding of `oftCayleyBlock`. -/
theorem oftCayleyBlock_def {b : ℕ} (K : Matrix (Fin b) (Fin b) ℝ) :
    oftCayleyBlock K = (1 + K) * (1 - K)⁻¹ := by rfl

/-- Relates `oftCayleyBlock K = (1 + K) * (1 - K)⁻¹` to `Matrix.realCayley (-K)`. -/
theorem oftCayleyBlock_eq_realCayley_neg {b : ℕ} (K : Matrix (Fin b) (Fin b) ℝ) :
    oftCayleyBlock K = Matrix.realCayley (-K) := by
  rw [oftCayleyBlock_def, Matrix.realCayley_def, sub_neg_eq_add, sub_eq_add_neg]

/-- The Cayley transform of a skew-symmetric block is an orthogonal matrix. -/
theorem oftCayleyBlock_mem_orthogonalGroup {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ}
    (hK : K.IsSkewSymm) :
    oftCayleyBlock K ∈ Matrix.orthogonalGroup (Fin b) ℝ := by
  rw [oftCayleyBlock_eq_realCayley_neg]
  exact hK.neg.realCayley_mem_orthogonalGroup

/-- At `K = 0`, `oftCayleyBlock` evaluates to the identity matrix. -/
@[simp]
theorem oftCayleyBlock_zero {b : ℕ} :
    oftCayleyBlock (0 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  rw [oftCayleyBlock_eq_realCayley_neg, neg_zero, Matrix.realCayley_zero]

/-- Block-diagonal OFT matrix `diag(oftCayleyBlock (K 0), ..., oftCayleyBlock (K (r - 1)))`. -/
noncomputable def oftBlockMatrix {r b : ℕ} (K : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (r * b)) (Fin (r * b)) ℝ :=
  blockDiagMatrix fun i ↦ oftCayleyBlock (K i)

/-- Definitional unfolding of `oftBlockMatrix`. -/
theorem oftBlockMatrix_def {r b : ℕ} (K : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    oftBlockMatrix K = blockDiagMatrix fun i ↦ oftCayleyBlock (K i) := by rfl

/-- Diagonal blocks of `oftBlockMatrix K` are the Cayley blocks `oftCayleyBlock (K i)`. -/
@[simp]
theorem extractBlock_oftBlockMatrix_eq {r b : ℕ} (K : Fin r → Matrix (Fin b) (Fin b) ℝ)
    (i : Fin r) :
    extractBlock (oftBlockMatrix K) i i = oftCayleyBlock (K i) :=
  extractBlock_blockDiagMatrix_eq _ i

/-- Off-diagonal blocks of `oftBlockMatrix K` vanish. -/
theorem extractBlock_oftBlockMatrix_ne {r b : ℕ} (K : Fin r → Matrix (Fin b) (Fin b) ℝ)
    {i j : Fin r} (hij : i ≠ j) :
    extractBlock (oftBlockMatrix K) i j = 0 :=
  extractBlock_blockDiagMatrix_ne _ hij

/-- If every block parameter `K i` is skew-symmetric, then `oftBlockMatrix K` is orthogonal. -/
theorem oftBlockMatrix_mem_orthogonalGroup {r b : ℕ} {K : Fin r → Matrix (Fin b) (Fin b) ℝ}
    (hK : ∀ i : Fin r, (K i).IsSkewSymm) :
    oftBlockMatrix K ∈ Matrix.orthogonalGroup (Fin (r * b)) ℝ :=
  blockDiagMatrix_mem_orthogonalGroup fun i ↦ oftCayleyBlock_mem_orthogonalGroup (hK i)

/-- Initializing all skew-symmetric parameters `K` to zero yields the identity matrix. -/
@[simp]
theorem oftBlockMatrix_zero_eq_one {r b : ℕ} :
    oftBlockMatrix (0 : Fin r → Matrix (Fin b) (Fin b) ℝ) = 1 := by
  rw [oftBlockMatrix_def]
  simp

/-- Forward pass `y = (Q * W0)ᵀ *ᵥ x` of orthogonal fine-tuning. -/
def oftForward {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (W0 : Matrix (Fin d) (Fin n) ℝ) :
    (Fin d → ℝ) → (Fin n → ℝ) :=
  fun x ↦ (Q * W0)ᵀ *ᵥ x

/-- Definitional unfolding of `oftForward`. -/
theorem oftForward_def {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (W0 : Matrix (Fin d) (Fin n) ℝ) :
    oftForward Q W0 = fun x ↦ (Q * W0)ᵀ *ᵥ x := by rfl

/-- Evaluation of `oftForward` on an input vector `x`. -/
@[simp]
theorem oftForward_apply {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (W0 : Matrix (Fin d) (Fin n) ℝ) (x : Fin d → ℝ) :
    oftForward Q W0 x = (Q * W0)ᵀ *ᵥ x := by rfl

/-- Orthogonal fine-tuning preserves the Gram matrix `(Q * W0)ᵀ * (Q * W0) = W0ᵀ * W0` of neuron
weight columns. -/
theorem oft_preserves_neuron_gram {d n : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (W0 : Matrix (Fin d) (Fin n) ℝ) :
    (Q * W0)ᵀ * (Q * W0) = W0ᵀ * W0 := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  calc (Q * W0)ᵀ * (Q * W0)
      = W0ᵀ * (Qᵀ * Q) * W0 := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = W0ᵀ * ((1 : Matrix (Fin d) (Fin d) ℝ) * W0) := by rw [hQtQ, Matrix.mul_assoc]
    _ = W0ᵀ * W0 := by rw [Matrix.one_mul]

/-- Orthogonal fine-tuning preserves pairwise inner products (hence norms and angles) of all
columns of `W0`. -/
theorem oft_preserves_col_dotProduct {d n : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (W0 : Matrix (Fin d) (Fin n) ℝ)
    (j₁ j₂ : Fin n) :
    dotProduct (fun i ↦ (Q * W0) i j₁) (fun i ↦ (Q * W0) i j₂) =
      dotProduct (fun i ↦ W0 i j₁) (fun i ↦ W0 i j₂) := by
  have hgram := congrFun (congrFun (oft_preserves_neuron_gram hQ W0) j₁) j₂
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hgram

end OFT

/-! ### Section 6.1: GSOFT Parametrization -/

section GSOFT

/-- GSOFT fine-tuning matrix `Q = Pᵀ * L * P * R` in $\mathcal{GS}(P^\top, P, I)$, where
$P = P_{(r, r b)}$ is the transpose permutation and `L`, `R` are Cayley-parametrized block-diagonal
matrices. -/
noncomputable def gsoftMatrix (r b : ℕ) (hr : 0 < r)
    (KL KR : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (r * b)) (Fin (r * b)) ℝ :=
  let σ := transposePerm r (r * b) hr ⟨b, rfl⟩
  gsMatrix rfl σ⁻¹ σ 1 (fun i ↦ oftCayleyBlock (KL i)) (fun j ↦ oftCayleyBlock (KR j))

/-- Definitional unfolding of `gsoftMatrix` in terms of `gsMatrix`. -/
theorem gsoftMatrix_def (r b : ℕ) (hr : 0 < r)
    (KL KR : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    gsoftMatrix r b hr KL KR =
      gsMatrix rfl (transposePerm r (r * b) hr ⟨b, rfl⟩)⁻¹
        (transposePerm r (r * b) hr ⟨b, rfl⟩) 1
        (fun i ↦ oftCayleyBlock (KL i)) (fun j ↦ oftCayleyBlock (KR j)) := by rfl

/-- Explicit product expansion `gsoftMatrix r b hr KL KR = Pᵀ * L * P * R` with
`P = transposePermMatrix r (r * b) hr ⟨b, rfl⟩`. -/
theorem gsoftMatrix_eq (r b : ℕ) (hr : 0 < r)
    (KL KR : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    let P := transposePermMatrix r (r * b) hr ⟨b, rfl⟩
    gsoftMatrix r b hr KL KR = Pᵀ * oftBlockMatrix KL * P * oftBlockMatrix KR := by
  intro P
  rw [gsoftMatrix_def, gsMatrix_def, permMat_one, Matrix.mul_one, ← permMat_transpose,
    ← transposePermMatrix_def]
  have hsub :
      (blockDiagMatrix (fun j ↦ oftCayleyBlock (KR j))).submatrix (Fin.cast rfl) id =
        oftBlockMatrix KR := by
    ext i j
    rfl
  rw [hsub, ← oftBlockMatrix_def]
  simp only [← Matrix.mul_assoc]
  rfl

/-- `gsoftMatrix r b hr KL KR` belongs to $\mathcal{GS}(P^\top, P, I)$. -/
theorem gsoftMatrix_mem_inGSClass (r b : ℕ) (hr : 0 < r)
    (KL KR : Fin r → Matrix (Fin b) (Fin b) ℝ) :
    let P := transposePermMatrix r (r * b) hr ⟨b, rfl⟩
    InGSClass r r b b b b rfl Pᵀ P 1 (gsoftMatrix r b hr KL KR) := by
  intro P
  have h := gsMatrix_mem_inGSClass rfl (transposePerm r (r * b) hr ⟨b, rfl⟩)⁻¹
    (transposePerm r (r * b) hr ⟨b, rfl⟩) 1
    (fun i ↦ oftCayleyBlock (KL i)) (fun j ↦ oftCayleyBlock (KR j))
  rwa [← permMat_transpose, ← transposePermMatrix_def, permMat_one] at h

/-- When all block parameters `KL i` and `KR j` are skew-symmetric, `gsoftMatrix r b hr KL KR`
lies in `Matrix.orthogonalGroup (Fin (r * b)) ℝ`. -/
theorem gsoftMatrix_mem_orthogonalGroup (r b : ℕ) (hr : 0 < r)
    {KL KR : Fin r → Matrix (Fin b) (Fin b) ℝ}
    (hKL : ∀ i : Fin r, (KL i).IsSkewSymm) (hKR : ∀ j : Fin r, (KR j).IsSkewSymm) :
    gsoftMatrix r b hr KL KR ∈ Matrix.orthogonalGroup (Fin (r * b)) ℝ := by
  rw [gsoftMatrix_eq]
  have hP : transposePermMatrix r (r * b) hr ⟨b, rfl⟩ ∈
      Matrix.orthogonalGroup (Fin (r * b)) ℝ :=
    transposePermMatrix_mem_orthogonalGroup r (r * b) hr ⟨b, rfl⟩
  have hPt : (transposePermMatrix r (r * b) hr ⟨b, rfl⟩)ᵀ ∈
      Matrix.orthogonalGroup (Fin (r * b)) ℝ := by
    rw [transposePermMatrix_def, permMat_transpose]
    exact permMat_mem_orthogonalGroup _
  have hL := oftBlockMatrix_mem_orthogonalGroup hKL
  have hR := oftBlockMatrix_mem_orthogonalGroup hKR
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hPt hL) hP) hR

/-- Initializing `KL = 0` and `KR = 0` sets the GSOFT transform to the identity matrix. -/
@[simp]
theorem gsoftMatrix_init_eq_one (r b : ℕ) (hr : 0 < r) :
    gsoftMatrix r b hr 0 0 = 1 := by
  rw [gsoftMatrix_eq, oftBlockMatrix_zero_eq_one, Matrix.mul_one, Matrix.mul_one,
    transposePermMatrix_def, permMat_transpose, ← permMat_mul, inv_mul_cancel, permMat_one]

/-- Zero-overhead weight merging for GSOFT: forwarding through `gsoftMatrix` and `W0` coincides
with forwarding through the merged weight matrix `W' = gsoftMatrix r b hr KL KR * W0`. -/
theorem gsoft_weight_merge {r b n : ℕ} (hr : 0 < r)
    (KL KR : Fin r → Matrix (Fin b) (Fin b) ℝ)
    (W0 : Matrix (Fin (r * b)) (Fin n) ℝ) (x : Fin (r * b) → ℝ) :
    let Q := gsoftMatrix r b hr KL KR
    let W' := Q * W0
    oftForward Q W0 x = W'ᵀ *ᵥ x := by
  rfl

end GSOFT

/-! ### Section 6.2: Double GSOFT and SVD Adaptation -/

section DoubleGSOFT

/-- Single-sided orthogonal fine-tuning adapts only the left singular matrix `U ↦ Q * U` while
leaving the singular values `s` and right singular matrix `V` unchanged. -/
theorem singleSidedOFT_isFullSVD {m n : ℕ} {D : Matrix.FullSVD m n}
    {W0 : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD W0)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ({ U := Q * D.U, s := D.s, V := D.V } : Matrix.FullSVD m n).IsFullSVD (Q * W0) := by
  rcases (Matrix.FullSVD.isFullSVD_iff D W0).mp hD with ⟨hU, hV, hs0, hsanti, hW0⟩
  rw [Matrix.FullSVD.isFullSVD_iff]
  refine ⟨Submonoid.mul_mem _ hQ hU, hV, hs0, hsanti, ?_⟩
  have hsig : ({ U := Q * D.U, s := D.s, V := D.V } : Matrix.FullSVD m n).sigmaMatrix =
      D.sigmaMatrix := by
    ext i j
    simp [Matrix.FullSVD.sigmaMatrix_apply]
  rw [Matrix.FullSVD.eval_def, hsig, hW0, Matrix.FullSVD.eval_def]
  simp only [Matrix.mul_assoc]

/-- Forward pass `z = (QU * W0 * QV)ᵀ *ᵥ x` of two-sided Double GSOFT fine-tuning. -/
def doubleGSOFTForward {m n : ℕ} (QU : Matrix (Fin m) (Fin m) ℝ)
    (QV : Matrix (Fin n) (Fin n) ℝ) (W0 : Matrix (Fin m) (Fin n) ℝ) :
    (Fin m → ℝ) → (Fin n → ℝ) :=
  fun x ↦ (QU * W0 * QV)ᵀ *ᵥ x

/-- Definitional unfolding of `doubleGSOFTForward`. -/
theorem doubleGSOFTForward_def {m n : ℕ} (QU : Matrix (Fin m) (Fin m) ℝ)
    (QV : Matrix (Fin n) (Fin n) ℝ) (W0 : Matrix (Fin m) (Fin n) ℝ) :
    doubleGSOFTForward QU QV W0 = fun x ↦ (QU * W0 * QV)ᵀ *ᵥ x := by rfl

/-- Evaluation of `doubleGSOFTForward` on an input vector `x`. -/
@[simp]
theorem doubleGSOFTForward_apply {m n : ℕ} (QU : Matrix (Fin m) (Fin m) ℝ)
    (QV : Matrix (Fin n) (Fin n) ℝ) (W0 : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) :
    doubleGSOFTForward QU QV W0 x = (QU * W0 * QV)ᵀ *ᵥ x := by rfl

/-- Two-sided orthogonal fine-tuning `W0 ↦ QU * W0 * QV` adapts both the left singular matrix
`U ↦ QU * U` and the right singular matrix `V ↦ QVᵀ * V` while preserving all singular values
`D.s`. -/
theorem doubleGSOFT_isFullSVD {m n : ℕ} {D : Matrix.FullSVD m n}
    {W0 : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD W0)
    {QU : Matrix (Fin m) (Fin m) ℝ} (hQU : QU ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {QV : Matrix (Fin n) (Fin n) ℝ} (hQV : QV ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ({ U := QU * D.U, s := D.s, V := QVᵀ * D.V } : Matrix.FullSVD m n).IsFullSVD
      (QU * W0 * QV) := by
  rcases (Matrix.FullSVD.isFullSVD_iff D W0).mp hD with ⟨hU, hV, hs0, hsanti, hW0⟩
  have hQVt : QVᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQV
  rw [Matrix.FullSVD.isFullSVD_iff]
  refine ⟨Submonoid.mul_mem _ hQU hU, Submonoid.mul_mem _ hQVt hV, hs0, hsanti, ?_⟩
  have hsig :
      ({ U := QU * D.U, s := D.s, V := QVᵀ * D.V } : Matrix.FullSVD m n).sigmaMatrix =
        D.sigmaMatrix := by
    ext i j
    simp [Matrix.FullSVD.sigmaMatrix_apply]
  rw [Matrix.FullSVD.eval_def, hsig, Matrix.transpose_mul, Matrix.transpose_transpose, hW0,
    Matrix.FullSVD.eval_def]
  simp only [Matrix.mul_assoc]

/-- Two-sided orthogonal transformation `W0 ↦ QU * W0 * QV` leaves all singular values
invariant. -/
theorem doubleGSOFT_singularValues_eq {m n : ℕ} (W0 : Matrix (Fin m) (Fin n) ℝ)
    {QU : Matrix (Fin m) (Fin m) ℝ} (hQU : QU ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {QV : Matrix (Fin n) (Fin n) ℝ} (hQV : QV ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (i : Fin (min m n)) :
    (Matrix.toEuclideanLin (QU * W0 * QV)).singularValues i =
      (Matrix.toEuclideanLin W0).singularValues i := by
  let D := Matrix.canonicalFullSVD W0
  have hD : D.IsFullSVD W0 := Matrix.isFullSVD_canonicalFullSVD W0
  have hD' := doubleGSOFT_isFullSVD hD hQU hQV
  rw [← hD'.singularValues_eq i, ← hD.singularValues_eq i]

private noncomputable def witnessSkewBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / 2; -1 / 2, 0]

private noncomputable def witnessOrthoBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 5, 4 / 5; -4 / 5, 3 / 5]

private lemma witnessSkewBlock_isSkewSymm : witnessSkewBlock.IsSkewSymm := by
  apply Matrix.IsSkewSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [witnessSkewBlock] <;> norm_num

private lemma oftCayleyBlock_witnessSkewBlock :
    oftCayleyBlock witnessSkewBlock = witnessOrthoBlock := by
  have hmul : (1 - witnessSkewBlock) * !![(4 : ℝ) / 5, 2 / 5; -2 / 5, 4 / 5] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessSkewBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet : IsUnit (1 - witnessSkewBlock).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  have hinv : (1 - witnessSkewBlock)⁻¹ = !![(4 : ℝ) / 5, 2 / 5; -2 / 5, 4 / 5] := by
    calc (1 - witnessSkewBlock)⁻¹
        = (1 - witnessSkewBlock)⁻¹ *
            ((1 - witnessSkewBlock) * !![(4 : ℝ) / 5, 2 / 5; -2 / 5, 4 / 5]) := by
          rw [hmul, Matrix.mul_one]
      _ = ((1 - witnessSkewBlock)⁻¹ * (1 - witnessSkewBlock)) *
            !![(4 : ℝ) / 5, 2 / 5; -2 / 5, 4 / 5] := by
          rw [← Matrix.mul_assoc]
      _ = !![(4 : ℝ) / 5, 2 / 5; -2 / 5, 4 / 5] := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [oftCayleyBlock_def, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessSkewBlock, witnessOrthoBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma transposePerm_two_four_apply (i : Fin 4) :
    transposePerm 2 4 (by decide) ⟨2, rfl⟩ i = ![0, 2, 1, 3] i := by
  rw [Fin.ext_iff, transposePerm_apply_val]
  fin_cases i <;> decide

private lemma transposePerm_two_four_inv_apply (i : Fin 4) :
    (transposePerm 2 4 (by decide) ⟨2, rfl⟩)⁻¹ i = ![0, 2, 1, 3] i := by
  rw [Fin.ext_iff, Equiv.Perm.inv_def, transposePerm_symm_apply_val]
  fin_cases i <;> decide

/-- Concrete nontrivial non-diagonal $4 \times 4$ ($r = 2, b = 2$) Double GSOFT witness where
both `QU` and `QV` are dense non-diagonal GSOFT orthogonal matrices, both the left and right
singular matrices strictly change (even up to arbitrary scalar multiples of the leading singular
vectors), and all singular values `(4, 3, 2, 1)` are preserved. -/
theorem doubleGSOFT_witness :
    ∃ (KL KR : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (W0 : Matrix (Fin 4) (Fin 4) ℝ)
      (D0 D1 : Matrix.FullSVD 4 4),
      (∀ i, (KL i).IsSkewSymm) ∧ (∀ j, (KR j).IsSkewSymm) ∧
      let Q := gsoftMatrix 2 2 (by decide) KL KR
      Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (∀ i j, Q i j ≠ 0) ∧
      D0.IsFullSVD W0 ∧ D1.IsFullSVD (Q * W0 * Q) ∧
      D1.s = D0.s ∧
      D1.U ≠ D0.U ∧ D1.V ≠ D0.V ∧
      (∀ c : ℝ, (fun i ↦ D1.U i 0) ≠ c • (fun i ↦ D0.U i 0)) ∧
      (∀ c : ℝ, (fun j ↦ D1.V j 0) ≠ c • (fun j ↦ D0.V j 0)) := by
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessSkewBlock
  let W0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![4, 3, 2, 1]
  let D0 : Matrix.FullSVD 4 4 := ⟨1, ![4, 3, 2, 1], 1⟩
  let Q := gsoftMatrix 2 2 (by decide) K K
  let D1 : Matrix.FullSVD 4 4 := ⟨Q * D0.U, D0.s, Qᵀ * D0.V⟩
  have hK : ∀ i : Fin 2, (K i).IsSkewSymm := fun _ ↦ witnessSkewBlock_isSkewSymm
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    gsoftMatrix_mem_orthogonalGroup 2 2 (by decide) hK hK
  have hD0 : D0.IsFullSVD W0 := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [D0]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | norm_num [D0]
    · ext i j
      rw [Matrix.FullSVD.eval_def]
      simp only [D0, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      fin_cases i <;> fin_cases j <;>
        simp [W0, Matrix.FullSVD.sigmaMatrix_apply]
  have hD1 : D1.IsFullSVD (Q * W0 * Q) := doubleGSOFT_isFullSVD hD0 hQ hQ
  let B : Matrix (Fin 4) (Fin 4) ℝ := blockDiagMatrix fun _ : Fin 2 ↦ witnessOrthoBlock
  have hQ_eq : Q =
      (transposePermMatrix 2 4 (by decide) ⟨2, rfl⟩)ᵀ * B *
        transposePermMatrix 2 4 (by decide) ⟨2, rfl⟩ * B := by
    change gsoftMatrix 2 2 (by decide) K K = _
    rw [gsoftMatrix_eq]
    have hB : oftBlockMatrix K = B := by
      rw [oftBlockMatrix_def]
      congr 1
      funext i
      exact oftCayleyBlock_witnessSkewBlock
    rw [hB]
  have hB_entry : ∀ i j : Fin 4, B i j =
      if i.1 / 2 = j.1 / 2 then witnessOrthoBlock ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
        ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by
    intro i j
    change blockDiagMatrix (fun _ : Fin 2 ↦ witnessOrthoBlock) i j = _
    rw [blockDiagMatrix_apply]
    have hblk : ((blockProdEquiv 2 2).symm i).2 = ((blockProdEquiv 2 2).symm j).2 ↔
        i.1 / 2 = j.1 / 2 := by
      rw [Fin.ext_iff, blockProdEquiv_symm_snd_val 2 2 i, blockProdEquiv_symm_snd_val 2 2 j]
    split_ifs with h₁ h₂ h₂
    · have hi1 : ((blockProdEquiv 2 2).symm i).1 = ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
        rw [Fin.ext_iff, blockProdEquiv_symm_fst_val 2 2 i]
      have hj1 : ((blockProdEquiv 2 2).symm j).1 = ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
        rw [Fin.ext_iff, blockProdEquiv_symm_fst_val 2 2 j]
      rw [hi1, hj1]
    · exact absurd (hblk.mp h₁) h₂
    · exact absurd (hblk.mpr h₂) h₁
    · rfl
  have hQ_entry : ∀ i j : Fin 4,
      Q i j = ∑ k : Fin 4,
        B (transposePerm 2 4 (by decide) ⟨2, rfl⟩ i)
          (transposePerm 2 4 (by decide) ⟨2, rfl⟩ k) * B k j := by
    intro i j
    rw [hQ_eq, transposePermMatrix_def, permMat_transpose, permMat_mul_eq, mul_permMat_eq,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.of_apply]
  have hQ_10 : Q 1 0 = -12 / 25 := by
    rw [hQ_entry, Fin.sum_univ_four]
    simp only [transposePerm_two_four_apply, hB_entry]
    norm_num [witnessOrthoBlock]
  have hQ_01 : Q 0 1 = 12 / 25 := by
    rw [hQ_entry, Fin.sum_univ_four]
    simp only [transposePerm_two_four_apply, hB_entry]
    norm_num [witnessOrthoBlock]
  have hQ_dense : ∀ i j : Fin 4, Q i j ≠ 0 := by
    intro i j
    rw [hQ_entry, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [transposePerm_two_four_apply, hB_entry] <;>
      norm_num [witnessOrthoBlock]
  have hU_col : ∀ c : ℝ, (fun i ↦ D1.U i 0) ≠ c • (fun i ↦ D0.U i 0) := by
    intro c hc
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, D1, D0, Matrix.mul_one, Matrix.one_apply_ne
      (show (1 : Fin 4) ≠ 0 by decide), mul_zero] at h1
    rw [hQ_10] at h1
    norm_num at h1
  have hV_col : ∀ c : ℝ, (fun j ↦ D1.V j 0) ≠ c • (fun j ↦ D0.V j 0) := by
    intro c hc
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, D1, D0, Matrix.mul_one, Matrix.transpose_apply,
      Matrix.one_apply_ne (show (1 : Fin 4) ≠ 0 by decide), mul_zero] at h1
    rw [hQ_01] at h1
    norm_num at h1
  have hU_ne : D1.U ≠ D0.U := by
    intro h
    apply hU_col 1
    funext i
    simp [h]
  have hV_ne : D1.V ≠ D0.V := by
    intro h
    apply hV_col 1
    funext j
    simp [h]
  exact ⟨K, K, W0, D0, D1, hK, hK, hQ, hQ_dense, hD0, hD1, rfl, hU_ne, hV_ne, hU_col, hV_col⟩

end DoubleGSOFT

end Papers.arxiv_2406_10019
