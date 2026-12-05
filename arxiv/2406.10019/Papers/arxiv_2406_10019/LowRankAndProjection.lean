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
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2406_10019.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Low-Rank Block Characterization and Frobenius Projection for $\mathcal{GS}$ Matrices

This module formalizes Section 3 (`fig:gs_example`, `prop:lr`, `fig:gslr`, `alg:projection`) of
`arXiv:2406.10019v1`: the motivating Group-and-Shuffle example, a genuine counterexample to the
literal division-by-block-count formula in Proposition 1, the repaired block-wise low-rank
decomposition over wires grouped by block size, block rank bounds, constructive block packing,
and SVD-based Frobenius projection onto $\mathcal{GS}(P_L, P, P_R)$.

## Main declarations

- `Papers.«arxiv-2406.10019».gsExamplePerm`, `Papers.«arxiv-2406.10019».gsExamplePermMatrix`,
  `Papers.«arxiv-2406.10019».gsExample_mem_inGSClass`, `Papers.«arxiv-2406.10019».gsExample_mulVec`:
  explicit verification of the $6 \times 6$ forward-pass example ($k_L = 2, k_R = 3$).
- `Papers.«arxiv-2406.10019».gsWireFilter`, `Papers.«arxiv-2406.10019».gsWireCount`,
  `Papers.«arxiv-2406.10019».extractBlock_gsMatrix_one_eq_sum`,
  `Papers.«arxiv-2406.10019».prop_lr_repaired`: exact rank-one sum per block and arithmetic form.
- `Papers.«arxiv-2406.10019».prop_lr_literal_counterexample`,
  `Papers.«arxiv-2406.10019».fig_gslr_example`: counterexample to the literal block-count
  division formula and verification of $A_{0,0} = u_0 v_2^\top + u_2 v_4^\top$.
- `Papers.«arxiv-2406.10019».rank_extractBlock_gsMatrix_one_le`,
  `Papers.«arxiv-2406.10019».rank_extractBlock_of_inGSClass`,
  `Papers.«arxiv-2406.10019».gsClass_all_blocks_rank_eq`: block rank upper bounds and arbitrary
  uniform block-rank realizability.
- `Papers.«arxiv-2406.10019».packLeftEquiv`, `Papers.«arxiv-2406.10019».packRightEquiv`,
  `Papers.«arxiv-2406.10019».packBlocksL`, `Papers.«arxiv-2406.10019».packBlocksR`,
  `Papers.«arxiv-2406.10019».packBlocks_gsMatrix`: exact block-matrix packing into $L$ and $R$.
- `Papers.«arxiv-2406.10019».gsProjection`, `Papers.«arxiv-2406.10019».gsProjection_mem_inGSClass`,
  `Papers.«arxiv-2406.10019».gsProjection_is_argmin`: truncated-SVD projection onto
  $\mathcal{GS}(P_L, P, P_R)$ and global Frobenius optimality.

## Source correspondence

- Section 3, Figure 1 (`fig:gs_example`, `arxiv.tex:199-217`): `gsExamplePerm`,
  `gsExamplePermMatrix`, `gsExample_mem_inGSClass`, `gsExample_mulVec`.
- Section 3, Proposition 1 (`prop:lr`, `arxiv.tex:233-241`, proof `arxiv.tex:649-696`) and
  Figure 2 (`fig:gslr`, `arxiv.tex:243-269`): `prop_lr_literal_counterexample`, `fig_gslr_example`,
  `extractBlock_gsMatrix_one_eq_sum`, `prop_lr_repaired`.
- Appendix C (`\label{sec:comp_monarch}`, `arxiv.tex:706`): `gsClass_all_blocks_rank_eq`.
- Section 3, Algorithm 1 (`alg:projection`, `arxiv.tex:270-295`): `gsProjection`,
  `gsProjection_mem_inGSClass`, `extractBlock_gsProjection`, `gsProjection_is_argmin`.
-/

public section

namespace Papers.arxiv_2406_10019

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Motivating $6 \times 6$ Group-and-Shuffle Example (`fig:gs_example`) -/

section FigGSExample

/-- The transpose permutation on `Fin 6` for `k = 2, n = 6`, mapping `0↦0, 1↦3, 2↦1, 3↦4,
4↦2, 5↦5`. -/
def gsExamplePerm : Equiv.Perm (Fin 6) :=
  transposePerm 2 6 (by decide) ⟨3, by decide⟩

theorem gsExamplePerm_def :
    gsExamplePerm = transposePerm 2 6 (by decide) ⟨3, by decide⟩ := by rfl

/-- The `6 × 6` permutation matrix associated with `gsExamplePerm`. -/
def gsExamplePermMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  transposePermMatrix 2 6 (by decide) ⟨3, by decide⟩

theorem gsExamplePermMatrix_def :
    gsExamplePermMatrix = transposePermMatrix 2 6 (by decide) ⟨3, by decide⟩ := by rfl

theorem gsExamplePermMatrix_eq_permMat :
    gsExamplePermMatrix = permMat gsExamplePerm := by
  rw [gsExamplePermMatrix_def, transposePermMatrix_def, gsExamplePerm_def]

theorem gsExamplePerm_values :
    (gsExamplePerm 0).1 = 0 ∧ (gsExamplePerm 1).1 = 3 ∧
    (gsExamplePerm 2).1 = 1 ∧ (gsExamplePerm 3).1 = 4 ∧
    (gsExamplePerm 4).1 = 2 ∧ (gsExamplePerm 5).1 = 5 := by
  simp [gsExamplePerm_def]

/-- Any `L : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` and `R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ` form
a `6 × 6` matrix in `InGSClass 2 3 3 3 2 2 _ 1 gsExamplePermMatrix 1`. -/
theorem gsExample_mem_inGSClass
    (L : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
    InGSClass 2 3 3 3 2 2 (by decide) 1 gsExamplePermMatrix 1
      (gsMatrix (by decide) 1 gsExamplePerm 1 L R) := by
  rw [← permMat_one, gsExamplePermMatrix_eq_permMat]
  exact gsMatrix_mem_inGSClass (by decide) 1 gsExamplePerm 1 L R

/-- Forward-pass action `x ↦ L *ᵥ (P *ᵥ (R *ᵥ x))` for the `6 × 6` example. -/
theorem gsExample_mulVec
    (L : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 6 → ℝ) :
    gsMatrix (by decide) 1 gsExamplePerm 1 L R *ᵥ x =
      blockDiagMatrix L *ᵥ (gsExamplePermMatrix *ᵥ (blockDiagMatrix R *ᵥ x)) := by
  have hRsub : (blockDiagMatrix R).submatrix (Fin.cast (rfl : 2 * 3 = 3 * 2)) id =
      blockDiagMatrix R := by
    ext i j
    rfl
  rw [gsMatrix_def, permMat_one, Matrix.one_mul, Matrix.mul_one, hRsub,
    ← gsExamplePermMatrix_eq_permMat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

end FigGSExample

/-! ### Wire Partition, Repaired Low-Rank Block Decomposition, and Counterexample -/

section LowRankDecomposition

/-- Column `j` of the block-diagonal left matrix `L` as a vector in `Fin bL₁ → ℝ`. -/
def leftBlockCol {kL bL₁ bL₂ : ℕ} (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (j : Fin (kL * bL₂)) : Fin bL₁ → ℝ :=
  fun r ↦ L ((blockProdEquiv kL bL₂).symm j).2 r ((blockProdEquiv kL bL₂).symm j).1

theorem leftBlockCol_def {kL bL₁ bL₂ : ℕ} (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (j : Fin (kL * bL₂)) :
    leftBlockCol L j =
      fun r ↦ L ((blockProdEquiv kL bL₂).symm j).2 r ((blockProdEquiv kL bL₂).symm j).1 := by
  rfl

@[simp]
theorem leftBlockCol_apply {kL bL₁ bL₂ : ℕ} (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (j : Fin (kL * bL₂)) (r : Fin bL₁) :
    leftBlockCol L j r =
      L ((blockProdEquiv kL bL₂).symm j).2 r ((blockProdEquiv kL bL₂).symm j).1 := by
  rfl

/-- Row `i` of the block-diagonal right matrix `R` as a vector in `Fin bR₂ → ℝ`. -/
def rightBlockRow {kR bR₁ bR₂ : ℕ} (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ)
    (i : Fin (kR * bR₁)) : Fin bR₂ → ℝ :=
  fun c ↦ R ((blockProdEquiv kR bR₁).symm i).2 ((blockProdEquiv kR bR₁).symm i).1 c

theorem rightBlockRow_def {kR bR₁ bR₂ : ℕ} (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ)
    (i : Fin (kR * bR₁)) :
    rightBlockRow R i =
      fun c ↦ R ((blockProdEquiv kR bR₁).symm i).2 ((blockProdEquiv kR bR₁).symm i).1 c := by
  rfl

@[simp]
theorem rightBlockRow_apply {kR bR₁ bR₂ : ℕ} (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ)
    (i : Fin (kR * bR₁)) (c : Fin bR₂) :
    rightBlockRow R i c =
      R ((blockProdEquiv kR bR₁).symm i).2 ((blockProdEquiv kR bR₁).symm i).1 c := by
  rfl

/-- The finset of inner wire indices `i : Fin (kR * bR₁)` originating in right block `k₂` and
routed by `σ` into left block `k₁`. -/
def gsWireFilter {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) (k₂ : Fin kR) :
    Finset (Fin (kR * bR₁)) :=
  Finset.univ.filter fun i ↦
    ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm i))).2 = k₁ ∧
      ((blockProdEquiv kR bR₁).symm i).2 = k₂

theorem gsWireFilter_def {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) (k₂ : Fin kR) :
    gsWireFilter hs σ k₁ k₂ =
      Finset.univ.filter fun i ↦
        ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm i))).2 = k₁ ∧
          ((blockProdEquiv kR bR₁).symm i).2 = k₂ := by
  rfl

@[simp]
theorem mem_gsWireFilter {kL kR bL₂ bR₁ : ℕ} {hs : kL * bL₂ = kR * bR₁}
    {σ : Equiv.Perm (Fin (kL * bL₂))} {k₁ : Fin kL} {k₂ : Fin kR} {i : Fin (kR * bR₁)} :
    i ∈ gsWireFilter hs σ k₁ k₂ ↔
      ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm i))).2 = k₁ ∧
        ((blockProdEquiv kR bR₁).symm i).2 = k₂ := by
  simp [gsWireFilter_def]

/-- Number of inner wires routed by `σ` from right block `k₂` to left block `k₁`. -/
def gsWireCount {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) (k₂ : Fin kR) : ℕ :=
  (gsWireFilter hs σ k₁ k₂).card

theorem gsWireCount_def {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) (k₂ : Fin kR) :
    gsWireCount hs σ k₁ k₂ = (gsWireFilter hs σ k₁ k₂).card := by rfl

/-- Equivalence enumerating the wires in `gsWireFilter hs σ k₁ k₂` by `Fin (gsWireCount ...)`. -/
noncomputable def gsWireEquiv {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) (k₂ : Fin kR) :
    {i : Fin (kR * bR₁) // i ∈ gsWireFilter hs σ k₁ k₂} ≃ Fin (gsWireCount hs σ k₁ k₂) :=
  (gsWireFilter hs σ k₁ k₂).equivFin.trans (finCongr (gsWireCount_def hs σ k₁ k₂).symm)

theorem gsWireFilter_eq_div_filter {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) (k₂ : Fin kR) :
    gsWireFilter hs σ k₁ k₂ =
      Finset.univ.filter fun i : Fin (kR * bR₁) ↦
        (σ (Fin.cast hs.symm i)).1 / bL₂ = k₁.1 ∧ i.1 / bR₁ = k₂.1 := by
  ext i
  simp only [mem_gsWireFilter, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, blockProdEquiv_symm_snd_val]

theorem gsMatrix_one_perm_reduction {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁))) (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ) :
    (permMat σL)ᵀ * gsMatrix hs σL σ σR L R * (permMat σR)ᵀ =
      gsMatrix hs 1 σ 1 L R := by
  simp only [gsMatrix_def, permMat_one, Matrix.one_mul, Matrix.mul_one, permMat_transpose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permMat_mul, inv_mul_cancel, permMat_one,
    Matrix.one_mul, Matrix.mul_assoc, ← permMat_mul, mul_inv_cancel, permMat_one, Matrix.mul_one]

/-- Exact block-wise rank-one sum decomposition for a matrix in $\mathcal{GS}(1, P, 1)$. -/
theorem extractBlock_gsMatrix_one_eq_sum {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ}
    (hs : kL * bL₂ = kR * bR₁) (σ : Equiv.Perm (Fin (kL * bL₂)))
    (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    extractBlock (gsMatrix hs 1 σ 1 L R) k₁ k₂ =
      ∑ i ∈ gsWireFilter hs σ k₁ k₂,
        Matrix.vecMulVec (leftBlockCol L (σ (Fin.cast hs.symm i))) (rightBlockRow R i) := by
  ext r c
  simp only [extractBlock_apply, gsMatrix_def, permMat_one, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  let e : Fin (kR * bR₁) ≃ Fin (kL * bL₂) :=
    Equiv.trans (finCongr hs.symm) σ
  rw [← e.sum_comp, gsWireFilter_def, Finset.sum_filter]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : e i = σ (Fin.cast hs.symm i) := rfl
  rw [he, permMat_mul_eq]
  have hcast : Fin.cast hs (σ⁻¹ (σ (Fin.cast hs.symm i))) = i := by
    ext
    simp
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hcast, blockDiagMatrix_apply,
    Equiv.symm_apply_apply]
  by_cases h₁ : k₁ = ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm i))).2
  · by_cases h₂ : ((blockProdEquiv kR bR₁).symm i).2 = k₂
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h₁ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h₂ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h₁.symm, h₂⟩ h),
        Matrix.vecMulVec_apply, leftBlockCol_apply, rightBlockRow_apply, ← h₁]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h₂), mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h₂), Matrix.zero_apply]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h₁), zero_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm h₁), Matrix.zero_apply]

/-- Arithmetic block-rank-one decomposition: every block `(k₁, k₂)` of `gsMatrix hs 1 σ 1 L R`
equals the sum of rank-one outer products `u_{σ(i)} v_iᵀ` over wires satisfying
`σ(i) / bL₂ = k₁ ∧ i / bR₁ = k₂`. -/
theorem prop_lr_repaired {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ}
    (hs : kL * bL₂ = kR * bR₁) (σ : Equiv.Perm (Fin (kL * bL₂)))
    (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    extractBlock (gsMatrix hs 1 σ 1 L R) k₁ k₂ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (kR * bR₁) ↦
          (σ (Fin.cast hs.symm i)).1 / bL₂ = k₁.1 ∧ i.1 / bR₁ = k₂.1),
        Matrix.vecMulVec (leftBlockCol L (σ (Fin.cast hs.symm i))) (rightBlockRow R i) := by
  rw [extractBlock_gsMatrix_one_eq_sum, gsWireFilter_eq_div_filter]

/-- Explicit `Fin 12` map mapping `2 ↦ 0` and `4 ↦ 2` while routing all other indices of
block `0` of `R` (`0, 1, 3, 5`) outside block `0` of `L`. -/
def figGslrPermFun (i : Fin 12) : Fin 12 :=
  ![3, 6, 0, 9, 2, 4, 7, 10, 1, 5, 8, 11] i

private def figGslrInvFun (j : Fin 12) : Fin 12 :=
  ![2, 8, 4, 0, 5, 9, 1, 6, 10, 3, 7, 11] j

/-- Explicit permutation on `Fin 12` for the `4 × 2` block illustration. -/
def figGslrPerm : Equiv.Perm (Fin 12) where
  toFun := figGslrPermFun
  invFun := figGslrInvFun
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl

theorem figGslrPerm_apply (i : Fin 12) :
    figGslrPerm i = figGslrPermFun i := by rfl

/-- Verification of the `3 × 6` leading block formula `A_{0,0} = u_0 v_2ᵀ + u_2 v_4ᵀ`. -/
theorem fig_gslr_example
    (L : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (R : Fin 2 → Matrix (Fin 6) (Fin 6) ℝ) :
    extractBlock (gsMatrix (kL := 4) (kR := 2) (bL₁ := 3) (bL₂ := 3) (bR₁ := 6) (bR₂ := 6)
      (by decide) 1 figGslrPerm 1 L R) 0 0 =
      Matrix.vecMulVec (leftBlockCol L 0) (rightBlockRow R 2) +
        Matrix.vecMulVec (leftBlockCol L 2) (rightBlockRow R 4) := by
  rw [extractBlock_gsMatrix_one_eq_sum]
  have hfilt : gsWireFilter (kL := 4) (kR := 2) (bL₂ := 3) (bR₁ := 6) (by decide)
      figGslrPerm 0 0 = {2, 4} := by
    rw [gsWireFilter_eq_div_filter]
    ext i
    fin_cases i <;> decide
  rw [hfilt, Finset.sum_pair (by decide)]
  ext r c
  rfl

/-- Counterexample refuting the literal division-by-block-count formula
(`⌊σ(i)/kL⌋ = k₁ ∧ ⌊i/kR⌋ = k₂`) at `kL = 4, kR = 2, bL = 3, bR = 6` with `figGslrPerm`. -/
theorem prop_lr_literal_counterexample :
    ∃ (kL kR bL₁ bL₂ bR₁ bR₂ : ℕ) (hs : kL * bL₂ = kR * bR₁)
      (σ : Equiv.Perm (Fin (kL * bL₂)))
      (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
      (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ)
      (k₁ : Fin kL) (k₂ : Fin kR),
      extractBlock (gsMatrix hs 1 σ 1 L R) k₁ k₂ ≠
        ∑ i ∈ Finset.univ.filter (fun i : Fin (kR * bR₁) ↦
            (σ (Fin.cast hs.symm i)).1 / kL = k₁.1 ∧ i.1 / kR = k₂.1),
          Matrix.vecMulVec (leftBlockCol L (σ (Fin.cast hs.symm i))) (rightBlockRow R i) := by
  let L : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun k r c ↦ if k = 0 ∧ r = 0 ∧ c = 2 then 1 else 0
  let R : Fin 2 → Matrix (Fin 6) (Fin 6) ℝ :=
    fun k r c ↦ if k = 0 ∧ r = 4 ∧ c = 0 then 1 else 0
  refine ⟨4, 2, 3, 3, 6, 6, by decide, figGslrPerm, L, R, 0, 0, ?_⟩
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [fig_gslr_example] at h00
  have hlit :
      (Finset.univ.filter fun i : Fin (2 * 6) ↦
        (figGslrPerm (Fin.cast (by decide) i)).1 / 4 = (0 : Fin 4).1 ∧
          i.1 / 2 = (0 : Fin 2).1) = {0} := by
    ext i
    fin_cases i <;> decide
  rw [hlit, Finset.sum_singleton] at h00
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at h00
  have hL0 : leftBlockCol L 0 0 = 0 := by
    rw [leftBlockCol_apply]
    have h0' : ((blockProdEquiv 4 3).symm 0).1 = 0 := by
      rw [Fin.ext_iff, blockProdEquiv_symm_fst_val]; decide
    rw [h0']
    simp [L]
  have hL2 : leftBlockCol L 2 0 = 1 := by
    rw [leftBlockCol_apply]
    have h1' : ((blockProdEquiv 4 3).symm 2).2 = 0 := by
      rw [Fin.ext_iff, blockProdEquiv_symm_snd_val]; decide
    have h2' : ((blockProdEquiv 4 3).symm 2).1 = 2 := by
      rw [Fin.ext_iff, blockProdEquiv_symm_fst_val]; decide
    rw [h1', h2']
    simp [L]
  have hR4 : rightBlockRow R 4 0 = 1 := by
    rw [rightBlockRow_apply]
    have h1' : ((blockProdEquiv 2 6).symm 4).2 = 0 := by
      rw [Fin.ext_iff, blockProdEquiv_symm_snd_val]; decide
    have h2' : ((blockProdEquiv 2 6).symm 4).1 = 4 := by
      rw [Fin.ext_iff, blockProdEquiv_symm_fst_val]; decide
    rw [h1', h2']
    simp [R]
  have hR0 : rightBlockRow R 0 0 = 0 := by
    rw [rightBlockRow_apply]
    have h2' : ((blockProdEquiv 2 6).symm 0).1 = 0 := by
      rw [Fin.ext_iff, blockProdEquiv_symm_fst_val]; decide
    rw [h2']
    simp [R]
  rw [hL0, hL2, hR4, hR0] at h00
  norm_num at h00

end LowRankDecomposition

/-! ### Block Rank Upper Bounds and Constructive Block Packing -/

section RankAndPacking

private lemma rank_sum_le {ι m n : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le (f a) (∑ x ∈ s, f x)).trans (Nat.add_le_add_left ih _)

/-- Each block `(k₁, k₂)` of `gsMatrix hs 1 σ 1 L R` has rank at most `gsWireCount hs σ k₁ k₂`. -/
theorem rank_extractBlock_gsMatrix_one_le {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ}
    (hs : kL * bL₂ = kR * bR₁) (σ : Equiv.Perm (Fin (kL * bL₂)))
    (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    (extractBlock (gsMatrix hs 1 σ 1 L R) k₁ k₂).rank ≤ gsWireCount hs σ k₁ k₂ := by
  rw [extractBlock_gsMatrix_one_eq_sum]
  refine (rank_sum_le _ _).trans ?_
  calc ∑ i ∈ gsWireFilter hs σ k₁ k₂,
          (Matrix.vecMulVec (leftBlockCol L (σ (Fin.cast hs.symm i)))
            (rightBlockRow R i)).rank
      ≤ ∑ _i ∈ gsWireFilter hs σ k₁ k₂, 1 :=
        Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _
    _ = gsWireCount hs σ k₁ k₂ := by simp [gsWireCount_def]

/-- Block rank upper bound for any matrix in $\mathcal{GS}(P_L, P, P_R)$. -/
theorem rank_extractBlock_of_inGSClass {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ}
    {hs : kL * bL₂ = kR * bR₁} {σL : Equiv.Perm (Fin (kL * bL₁))}
    {σ : Equiv.Perm (Fin (kL * bL₂))} {σR : Equiv.Perm (Fin (kR * bR₂))}
    {A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ}
    (hA : InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs (permMat σL) (permMat σ) (permMat σR) A)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    (extractBlock ((permMat σL)ᵀ * A * (permMat σR)ᵀ) k₁ k₂).rank ≤
      gsWireCount hs σ k₁ k₂ := by
  obtain ⟨L, R, rfl⟩ := (inGSClass_iff_exists_gsMatrix hs σL σ σR A).mp hA
  rw [gsMatrix_one_perm_reduction]
  exact rank_extractBlock_gsMatrix_one_le hs σ L R k₁ k₂

private lemma sigma_gsWireEquiv_eq {kL kR bL₂ bR₁ : ℕ} {hs : kL * bL₂ = kR * bR₁}
    {σ : Equiv.Perm (Fin (kL * bL₂))} {k₁ : Fin kL}
    {k₂' k₂ : Fin kR} (hk : k₂' = k₂)
    {i : Fin (kR * bR₁)} {hi' : i ∈ gsWireFilter hs σ k₁ k₂'}
    {w : {x : Fin (kR * bR₁) // x ∈ gsWireFilter hs σ k₁ k₂}}
    (hx : i = w.1) :
    (⟨k₂', gsWireEquiv hs σ k₁ k₂' ⟨i, hi'⟩⟩ :
        Σ k : Fin kR, Fin (gsWireCount hs σ k₁ k)) =
      ⟨k₂, gsWireEquiv hs σ k₁ k₂ w⟩ := by
  subst hk
  exact congrArg (Sigma.mk k₂') (congrArg _ (Subtype.ext hx))

private lemma sigma_gsWireEquiv_eq_left {kL kR bL₂ bR₁ : ℕ} {hs : kL * bL₂ = kR * bR₁}
    {σ : Equiv.Perm (Fin (kL * bL₂))} {k₂ : Fin kR}
    {k₁' k₁ : Fin kL} (hk : k₁' = k₁)
    {i : Fin (kR * bR₁)} {hi' : i ∈ gsWireFilter hs σ k₁' k₂}
    {w : {x : Fin (kR * bR₁) // x ∈ gsWireFilter hs σ k₁ k₂}}
    (hx : i = w.1) :
    (⟨k₁', gsWireEquiv hs σ k₁' k₂ ⟨i, hi'⟩⟩ :
        Σ k : Fin kL, Fin (gsWireCount hs σ k k₂)) =
      ⟨k₁, gsWireEquiv hs σ k₁ k₂ w⟩ := by
  subst hk
  exact congrArg (Sigma.mk k₁') (congrArg _ (Subtype.ext hx))

/-- Equivalence partitioning the column offsets `Fin bL₂` of left block `k₁` across right blocks
`k₂` and local wire indices `Fin (gsWireCount hs σ k₁ k₂)`. -/
noncomputable def packLeftEquiv {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) :
    (Σ k₂ : Fin kR, Fin (gsWireCount hs σ k₁ k₂)) ≃ Fin bL₂ where
  toFun p :=
    let w := (gsWireEquiv hs σ k₁ p.1).symm p.2
    ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm w.1))).1
  invFun c :=
    let j := blockProdEquiv kL bL₂ (c, k₁)
    let i := Fin.cast hs (σ⁻¹ j)
    let k₂ := ((blockProdEquiv kR bR₁).symm i).2
    have hi : i ∈ gsWireFilter hs σ k₁ k₂ := by
      have hcast : Fin.cast hs.symm i = σ⁻¹ j := by ext; rfl
      simp [mem_gsWireFilter, hcast, j, k₂]
    ⟨k₂, gsWireEquiv hs σ k₁ k₂ ⟨i, hi⟩⟩
  left_inv p := by
    rcases p with ⟨k₂, t⟩
    dsimp only
    let w := (gsWireEquiv hs σ k₁ k₂).symm t
    have hw : w.1 ∈ gsWireFilter hs σ k₁ k₂ := w.2
    have hwL : ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm w.1))).2 = k₁ :=
      (mem_gsWireFilter.mp hw).1
    have hwR : ((blockProdEquiv kR bR₁).symm w.1).2 = k₂ :=
      (mem_gsWireFilter.mp hw).2
    have hprod :
        (((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm w.1))).1, k₁) =
          (blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm w.1)) :=
      Prod.ext rfl hwL.symm
    have hi :
        Fin.cast hs (σ⁻¹ (blockProdEquiv kL bL₂
          (((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm w.1))).1, k₁))) = w.1 := by
      rw [hprod, Equiv.apply_symm_apply]
      ext
      simp
    have hk₂ :
        ((blockProdEquiv kR bR₁).symm
          (Fin.cast hs (σ⁻¹ (blockProdEquiv kL bL₂
            (((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm w.1))).1, k₁))))).2 = k₂ := by
      rw [hi, hwR]
    conv_rhs => rw [← (gsWireEquiv hs σ k₁ k₂).apply_symm_apply t]
    exact sigma_gsWireEquiv_eq hk₂ hi
  right_inv c := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    have hcast :
        Fin.cast hs.symm (Fin.cast hs (σ⁻¹ (blockProdEquiv kL bL₂ (c, k₁)))) =
          σ⁻¹ (blockProdEquiv kL bL₂ (c, k₁)) := by
      ext
      rfl
    rw [hcast]
    simp

theorem packLeftEquiv_apply {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL)
    (p : Σ k₂ : Fin kR, Fin (gsWireCount hs σ k₁ k₂)) :
    packLeftEquiv hs σ k₁ p =
      ((blockProdEquiv kL bL₂).symm
        (σ (Fin.cast hs.symm ((gsWireEquiv hs σ k₁ p.1).symm p.2).1))).1 := by rfl

theorem packLeftEquiv_symm_of_mem {kL kR bL₂ bR₁ : ℕ} {hs : kL * bL₂ = kR * bR₁}
    {σ : Equiv.Perm (Fin (kL * bL₂))} {k₁ : Fin kL} {k₂ : Fin kR}
    {i : Fin (kR * bR₁)} (hi : i ∈ gsWireFilter hs σ k₁ k₂) :
    (packLeftEquiv hs σ k₁).symm
        ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm i))).1 =
      ⟨k₂, gsWireEquiv hs σ k₁ k₂ ⟨i, hi⟩⟩ := by
  rw [Equiv.symm_apply_eq, packLeftEquiv_apply, Equiv.symm_apply_apply]

/-- Equivalence partitioning the row offsets `Fin bR₁` of right block `k₂` across left blocks
`k₁` and local wire indices `Fin (gsWireCount hs σ k₁ k₂)`. -/
noncomputable def packRightEquiv {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₂ : Fin kR) :
    (Σ k₁ : Fin kL, Fin (gsWireCount hs σ k₁ k₂)) ≃ Fin bR₁ where
  toFun p :=
    let w := (gsWireEquiv hs σ p.1 k₂).symm p.2
    ((blockProdEquiv kR bR₁).symm w.1).1
  invFun r :=
    let i := blockProdEquiv kR bR₁ (r, k₂)
    let k₁ := ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm i))).2
    have hi : i ∈ gsWireFilter hs σ k₁ k₂ := by
      simp [mem_gsWireFilter, i, k₁]
    ⟨k₁, gsWireEquiv hs σ k₁ k₂ ⟨i, hi⟩⟩
  left_inv p := by
    rcases p with ⟨k₁, t⟩
    dsimp only
    let w := (gsWireEquiv hs σ k₁ k₂).symm t
    have hw : w.1 ∈ gsWireFilter hs σ k₁ k₂ := w.2
    have hwL : ((blockProdEquiv kL bL₂).symm (σ (Fin.cast hs.symm w.1))).2 = k₁ :=
      (mem_gsWireFilter.mp hw).1
    have hwR : ((blockProdEquiv kR bR₁).symm w.1).2 = k₂ :=
      (mem_gsWireFilter.mp hw).2
    have hprod :
        (((blockProdEquiv kR bR₁).symm w.1).1, k₂) = (blockProdEquiv kR bR₁).symm w.1 :=
      Prod.ext rfl hwR.symm
    have hi : blockProdEquiv kR bR₁ (((blockProdEquiv kR bR₁).symm w.1).1, k₂) = w.1 := by
      rw [hprod, Equiv.apply_symm_apply]
    have hk₁ :
        ((blockProdEquiv kL bL₂).symm
          (σ (Fin.cast hs.symm
            (blockProdEquiv kR bR₁ (((blockProdEquiv kR bR₁).symm w.1).1, k₂))))).2 = k₁ := by
      rw [hi, hwL]
    conv_rhs => rw [← (gsWireEquiv hs σ k₁ k₂).apply_symm_apply t]
    exact sigma_gsWireEquiv_eq_left hk₁ hi
  right_inv r := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    simp

theorem packRightEquiv_apply {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₂ : Fin kR)
    (p : Σ k₁ : Fin kL, Fin (gsWireCount hs σ k₁ k₂)) :
    packRightEquiv hs σ k₂ p =
      ((blockProdEquiv kR bR₁).symm
        ((gsWireEquiv hs σ p.1 k₂).symm p.2).1).1 := by rfl

theorem packRightEquiv_symm_of_mem {kL kR bL₂ bR₁ : ℕ} {hs : kL * bL₂ = kR * bR₁}
    {σ : Equiv.Perm (Fin (kL * bL₂))} {k₁ : Fin kL} {k₂ : Fin kR}
    {i : Fin (kR * bR₁)} (hi : i ∈ gsWireFilter hs σ k₁ k₂) :
    (packRightEquiv hs σ k₂).symm ((blockProdEquiv kR bR₁).symm i).1 =
      ⟨k₁, gsWireEquiv hs σ k₁ k₂ ⟨i, hi⟩⟩ := by
  rw [Equiv.symm_apply_eq, packRightEquiv_apply, Equiv.symm_apply_apply]

theorem sum_gsWireCount_left {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₁ : Fin kL) :
    ∑ k₂ : Fin kR, gsWireCount hs σ k₁ k₂ = bL₂ := by
  have hcard := Fintype.card_congr (packLeftEquiv hs σ k₁)
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

theorem sum_gsWireCount_right {kL kR bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂))) (k₂ : Fin kR) :
    ∑ k₁ : Fin kL, gsWireCount hs σ k₁ k₂ = bR₁ := by
  have hcard := Fintype.card_congr (packRightEquiv hs σ k₂)
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

/-- Packs per-block left factors `U k₁ k₂ : Matrix (Fin bL₁) (Fin (gsWireCount hs σ k₁ k₂)) ℝ`
into block-diagonal factors `L k₁ : Matrix (Fin bL₁) (Fin bL₂) ℝ`. -/
noncomputable def packBlocksL {kL kR bL₁ bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (U : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bL₁) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₁ : Fin kL) : Matrix (Fin bL₁) (Fin bL₂) ℝ :=
  Matrix.of fun r c ↦
    let p := (packLeftEquiv hs σ k₁).symm c
    U k₁ p.1 r p.2

theorem packBlocksL_def {kL kR bL₁ bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (U : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bL₁) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₁ : Fin kL) :
    packBlocksL hs σ U k₁ =
      Matrix.of fun r c ↦
        let p := (packLeftEquiv hs σ k₁).symm c
        U k₁ p.1 r p.2 := by rfl

@[simp]
theorem packBlocksL_apply {kL kR bL₁ bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (U : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bL₁) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₁ : Fin kL) (r : Fin bL₁) (c : Fin bL₂) :
    packBlocksL hs σ U k₁ r c =
      U k₁ ((packLeftEquiv hs σ k₁).symm c).1 r ((packLeftEquiv hs σ k₁).symm c).2 := by rfl

/-- Packs per-block right factors `V k₁ k₂ : Matrix (Fin bR₂) (Fin (gsWireCount hs σ k₁ k₂)) ℝ`
into block-diagonal factors `R k₂ : Matrix (Fin bR₁) (Fin bR₂) ℝ`. -/
noncomputable def packBlocksR {kL kR bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (V : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bR₂) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₂ : Fin kR) : Matrix (Fin bR₁) (Fin bR₂) ℝ :=
  Matrix.of fun row c ↦
    let p := (packRightEquiv hs σ k₂).symm row
    V p.1 k₂ c p.2

theorem packBlocksR_def {kL kR bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (V : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bR₂) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₂ : Fin kR) :
    packBlocksR hs σ V k₂ =
      Matrix.of fun row c ↦
        let p := (packRightEquiv hs σ k₂).symm row
        V p.1 k₂ c p.2 := by rfl

@[simp]
theorem packBlocksR_apply {kL kR bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (V : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bR₂) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₂ : Fin kR) (row : Fin bR₁) (c : Fin bR₂) :
    packBlocksR hs σ V k₂ row c =
      V ((packRightEquiv hs σ k₂).symm row).1 k₂ c ((packRightEquiv hs σ k₂).symm row).2 := by rfl

theorem packBlocksL_eq_submatrix {kL kR bL₁ bL₂ bR₁ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (U : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bL₁) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₁ : Fin kL) :
    packBlocksL hs σ U k₁ =
      (Matrix.of fun r (p : Σ k₂ : Fin kR, Fin (gsWireCount hs σ k₁ k₂)) ↦
        U k₁ p.1 r p.2).submatrix id (packLeftEquiv hs σ k₁).symm := by rfl

theorem packBlocksR_transpose_eq_submatrix {kL kR bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (V : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bR₂) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₂ : Fin kR) :
    (packBlocksR hs σ V k₂)ᵀ =
      (Matrix.of fun c (p : Σ k₁ : Fin kL, Fin (gsWireCount hs σ k₁ k₂)) ↦
        V p.1 k₂ c p.2).submatrix id (packRightEquiv hs σ k₂).symm := by rfl

/-- Packing arbitrary factor pairs `(U k₁ k₂, V k₁ k₂)` reproduces `U k₁ k₂ * (V k₁ k₂)ᵀ` in
each `(k₁, k₂)` block of `gsMatrix hs 1 σ 1 (packBlocksL hs σ U) (packBlocksR hs σ V)`. -/
theorem packBlocks_gsMatrix {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (U : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bL₁) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (V : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bR₂) (Fin (gsWireCount hs σ k₁ k₂)) ℝ)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    extractBlock (gsMatrix hs 1 σ 1 (packBlocksL hs σ U) (packBlocksR hs σ V)) k₁ k₂ =
      U k₁ k₂ * (V k₁ k₂)ᵀ := by
  rw [extractBlock_gsMatrix_one_eq_sum]
  ext r c
  rw [Matrix.sum_apply, Matrix.mul_apply, ← Finset.sum_coe_sort (gsWireFilter hs σ k₁ k₂)]
  refine Fintype.sum_equiv (gsWireEquiv hs σ k₁ k₂) _ _ fun ⟨i, hi⟩ ↦ ?_
  have hL :
      leftBlockCol (packBlocksL hs σ U) (σ (Fin.cast hs.symm i)) r =
        U k₁ k₂ r (gsWireEquiv hs σ k₁ k₂ ⟨i, hi⟩) := by
    rw [leftBlockCol_apply, (mem_gsWireFilter.mp hi).1, packBlocksL_apply,
      packLeftEquiv_symm_of_mem hi]
  have hR :
      rightBlockRow (packBlocksR hs σ V) i c =
        V k₁ k₂ c (gsWireEquiv hs σ k₁ k₂ ⟨i, hi⟩) := by
    rw [rightBlockRow_apply, (mem_gsWireFilter.mp hi).2, packBlocksR_apply,
      packRightEquiv_symm_of_mem hi]
  simp only [Matrix.vecMulVec_apply, hL, hR]
  rfl

private noncomputable def prefixOrthoCols (m r : ℕ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun row t ↦ if row.1 = t.1 then 1 else 0

private lemma prefixOrthoCols_transpose_mul {m r : ℕ} (hr : r ≤ m) :
    (prefixOrthoCols m r)ᵀ * prefixOrthoCols m r = 1 := by
  ext t₁ t₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ht : t₁ = t₂
  · subst ht
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    let row₀ : Fin m := ⟨t₁.1, lt_of_lt_of_le t₁.2 hr⟩
    rw [Finset.sum_eq_single row₀]
    · simp [prefixOrthoCols, row₀]
    · intro row _ hne
      simp only [Matrix.transpose_apply, prefixOrthoCols, Matrix.of_apply]
      have hne' : row.1 ≠ t₁.1 := fun h ↦ hne (Fin.ext h)
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    refine Finset.sum_eq_zero fun row _ ↦ ?_
    simp only [Matrix.transpose_apply, prefixOrthoCols, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; exact ht (Fin.ext (by omega))
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-- Arbitrary uniform block-rank realizability (`arxiv.tex:706`): for any block counts `kL, kR`
and target rank `r ≤ min bL₁ bR₂`, there exists a permutation matrix `P` and a matrix
`A ∈ InGSClass kL kR bL₁ (kR * r) (kL * r) bR₂ _ 1 P 1 A` such that every `bL₁ × bR₂` block of
`A` has rank equal to `r`. -/
theorem gsClass_all_blocks_rank_eq {kL kR bL₁ bR₂ r : ℕ} (hr₁ : r ≤ bL₁) (hr₂ : r ≤ bR₂) :
    ∃ (P : Matrix (Fin (kL * (kR * r))) (Fin (kL * (kR * r))) ℝ)
      (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ),
      InGSClass kL kR bL₁ (kR * r) (kL * r) bR₂ (mul_left_comm kL kR r) 1 P 1 A ∧
        ∀ (k₁ : Fin kL) (k₂ : Fin kR), (extractBlock A k₁ k₂).rank = r := by
  have hs : kL * (kR * r) = kR * (kL * r) := mul_left_comm kL kR r
  let eR : Fin (kR * (kL * r)) ≃ Fin r × Fin kL × Fin kR :=
    (blockProdEquiv kR (kL * r)).symm.trans
      ((Equiv.prodCongr (blockProdEquiv kL r).symm (Equiv.refl (Fin kR))).trans
        (Equiv.prodAssoc (Fin r) (Fin kL) (Fin kR)))
  let eL : Fin (kL * (kR * r)) ≃ Fin r × Fin kL × Fin kR :=
    (blockProdEquiv kL (kR * r)).symm.trans
      ((Equiv.prodCongr (blockProdEquiv kR r).symm (Equiv.refl (Fin kL))).trans
        ((Equiv.prodAssoc (Fin r) (Fin kR) (Fin kL)).trans
          (Equiv.prodCongr (Equiv.refl (Fin r)) (Equiv.prodComm (Fin kR) (Fin kL)))))
  let σ : Equiv.Perm (Fin (kL * (kR * r))) := ((finCongr hs).trans eR).trans eL.symm
  have hσ_mem : ∀ i : Fin (kR * (kL * r)), ∀ k₁ : Fin kL, ∀ k₂ : Fin kR,
      i ∈ gsWireFilter hs σ k₁ k₂ ↔ (eR i).2 = (k₁, k₂) := by
    intro i k₁ k₂
    have hcast : Fin.cast hs.symm i = (finCongr hs).symm i := rfl
    have hσi : σ (Fin.cast hs.symm i) = eL.symm (eR i) := by
      dsimp only [σ]
      rw [hcast, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    have heL : ((blockProdEquiv kL (kR * r)).symm (eL.symm (eR i))).2 = (eR i).2.1 := by
      have hfst : ∀ x, ((blockProdEquiv kL (kR * r)).symm x).2 = (eL x).2.1 := fun _ ↦ rfl
      rw [hfst, Equiv.apply_symm_apply]
    have heR : ((blockProdEquiv kR (kL * r)).symm i).2 = (eR i).2.2 := rfl
    rw [mem_gsWireFilter, hσi, heL, heR, Prod.ext_iff]
  have hcnt : ∀ (k₁ : Fin kL) (k₂ : Fin kR), gsWireCount hs σ k₁ k₂ = r := by
    intro k₁ k₂
    rw [gsWireCount_def]
    calc (gsWireFilter hs σ k₁ k₂).card
        = (Finset.univ : Finset (Fin r)).card := by
          refine Finset.card_bij (fun i _ ↦ (eR i).1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro i₁ hi₁ i₂ hi₂ h1
            have h21 := (hσ_mem i₁ k₁ k₂).mp (Finset.mem_coe.mp hi₁)
            have h22 := (hσ_mem i₂ k₁ k₂).mp (Finset.mem_coe.mp hi₂)
            exact eR.injective (Prod.ext h1 (h21.trans h22.symm))
          · intro t _
            refine ⟨eR.symm (t, (k₁, k₂)), ?_, ?_⟩
            · rw [hσ_mem, Equiv.apply_symm_apply]
            · simp
      _ = r := Fintype.card_fin r
  let U0 := prefixOrthoCols bL₁ r
  let V0 := prefixOrthoCols bR₂ r
  let U := fun k₁ k₂ ↦ U0.submatrix id (finCongr (hcnt k₁ k₂))
  let V := fun k₁ k₂ ↦ V0.submatrix id (finCongr (hcnt k₁ k₂))
  let A := gsMatrix hs 1 σ 1 (packBlocksL hs σ U) (packBlocksR hs σ V)
  have hrank0 : (U0 * V0ᵀ).rank = r := by
    apply le_antisymm
    · calc (U0 * V0ᵀ).rank
          ≤ U0.rank := Matrix.rank_mul_le_left U0 V0ᵀ
        _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width U0
        _ = r := Fintype.card_fin r
    · have hprod1 : U0ᵀ * (U0 * V0ᵀ) * V0 = 1 := by
        calc U0ᵀ * (U0 * V0ᵀ) * V0 = (U0ᵀ * U0) * (V0ᵀ * V0) := by
              simp only [Matrix.mul_assoc]
          _ = 1 * 1 := by
              rw [prefixOrthoCols_transpose_mul hr₁, prefixOrthoCols_transpose_mul hr₂]
          _ = 1 := Matrix.mul_one 1
      calc r = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
        _ = (U0ᵀ * (U0 * V0ᵀ) * V0).rank := by rw [hprod1]
        _ ≤ (U0ᵀ * (U0 * V0ᵀ)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (U0 * V0ᵀ).rank := Matrix.rank_mul_le_right _ _
  refine ⟨permMat σ, A, ?_, ?_⟩
  · have hmem := gsMatrix_mem_inGSClass hs 1 σ 1 (packBlocksL hs σ U) (packBlocksR hs σ V)
    simp only [permMat_one] at hmem
    exact hmem
  · intro k₁ k₂
    have hblk : extractBlock A k₁ k₂ = U0 * V0ᵀ := by
      rw [show A = gsMatrix hs 1 σ 1 (packBlocksL hs σ U) (packBlocksR hs σ V) from rfl,
        packBlocks_gsMatrix]
      ext row col
      simp only [U, V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv (finCongr (hcnt k₁ k₂)) _ _ fun _ ↦ rfl
    rw [hblk, hrank0]

end RankAndPacking

/-! ### Algorithm 1: SVD Block Truncation Projection and Frobenius Optimality -/

section Projection

/-- Left truncated-SVD factor `U_{:, :r} Σ_{:r, :r}^{1/2}` (padded with zero columns if
`min m n < r`). -/
noncomputable def svdFactorL {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun row t ↦
    if ht : t.1 < min m n then
      (Matrix.canonicalFullSVD M).U row ⟨t.1, lt_of_lt_of_le ht (min_le_left m n)⟩ *
        Real.sqrt ((Matrix.canonicalFullSVD M).s ⟨t.1, ht⟩)
    else 0

theorem svdFactorL_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    svdFactorL M r =
      Matrix.of fun row t ↦
        if ht : t.1 < min m n then
          (Matrix.canonicalFullSVD M).U row ⟨t.1, lt_of_lt_of_le ht (min_le_left m n)⟩ *
            Real.sqrt ((Matrix.canonicalFullSVD M).s ⟨t.1, ht⟩)
        else 0 := by rfl

@[simp]
theorem svdFactorL_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (row : Fin m) (t : Fin r) :
    svdFactorL M r row t =
      if ht : t.1 < min m n then
        (Matrix.canonicalFullSVD M).U row ⟨t.1, lt_of_lt_of_le ht (min_le_left m n)⟩ *
          Real.sqrt ((Matrix.canonicalFullSVD M).s ⟨t.1, ht⟩)
      else 0 := by rfl

/-- Right truncated-SVD factor `V_{:, :r} Σ_{:r, :r}^{1/2}` (padded with zero columns if
`min m n < r`). -/
noncomputable def svdFactorR {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun col t ↦
    if ht : t.1 < min m n then
      Real.sqrt ((Matrix.canonicalFullSVD M).s ⟨t.1, ht⟩) *
        (Matrix.canonicalFullSVD M).V col ⟨t.1, lt_of_lt_of_le ht (min_le_right m n)⟩
    else 0

theorem svdFactorR_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    svdFactorR M r =
      Matrix.of fun col t ↦
        if ht : t.1 < min m n then
          Real.sqrt ((Matrix.canonicalFullSVD M).s ⟨t.1, ht⟩) *
            (Matrix.canonicalFullSVD M).V col ⟨t.1, lt_of_lt_of_le ht (min_le_right m n)⟩
        else 0 := by rfl

@[simp]
theorem svdFactorR_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (col : Fin n) (t : Fin r) :
    svdFactorR M r col t =
      if ht : t.1 < min m n then
        Real.sqrt ((Matrix.canonicalFullSVD M).s ⟨t.1, ht⟩) *
          (Matrix.canonicalFullSVD M).V col ⟨t.1, lt_of_lt_of_le ht (min_le_right m n)⟩
      else 0 := by rfl

private noncomputable def truncSigmaMatrix {m n : ℕ} (D : Matrix.FullSVD m n) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    if h : a.1 = b.1 ∧ a.1 < r then
      D.s ⟨a.1, Nat.lt_min.2 ⟨a.2, h.1 ▸ b.2⟩⟩
    else 0

private lemma svdFactorL_mul_svdFactorR_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    svdFactorL M r * (svdFactorR M r)ᵀ =
      (Matrix.canonicalFullSVD M).U *
        truncSigmaMatrix (Matrix.canonicalFullSVD M) r *
        (Matrix.canonicalFullSVD M).Vᵀ := by
  let D := Matrix.canonicalFullSVD M
  have hD := Matrix.isFullSVD_canonicalFullSVD M
  have hs_nonneg : ∀ j, 0 ≤ D.s j := hD.2.2.1
  ext row col
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hRHS :
      ∑ b : Fin n, (D.U * truncSigmaMatrix D r) row b * D.Vᵀ b col =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (min m n) ↦ k.1 < r),
          D.U row ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ *
            D.s k *
            D.V col ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ := by
    have hinner : ∀ b : Fin n,
        (D.U * truncSigmaMatrix D r) row b =
          if hb : b.1 < m ∧ b.1 < r then
            D.U row ⟨b.1, hb.1⟩ * D.s ⟨b.1, Nat.lt_min.2 ⟨hb.1, b.2⟩⟩
          else 0 := by
      intro b
      rw [Matrix.mul_apply]
      split_ifs with hb
      · rw [Finset.sum_eq_single ⟨b.1, hb.1⟩]
        · simp [truncSigmaMatrix, hb.2]
        · intro a _ ha
          have hne : a.1 ≠ b.1 := fun h ↦ ha (Fin.ext h)
          simp [truncSigmaMatrix, hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases h1 : a.1 = b.1 ∧ a.1 < r
        · exfalso
          exact hb ⟨h1.1 ▸ a.2, h1.1 ▸ h1.2⟩
        · simp [truncSigmaMatrix, h1]
    have hterm :
        ∑ b : Fin n, (D.U * truncSigmaMatrix D r) row b * D.Vᵀ b col =
          ∑ b : Fin n,
            if hb : b.1 < m ∧ b.1 < r then
              D.U row ⟨b.1, hb.1⟩ * D.s ⟨b.1, Nat.lt_min.2 ⟨hb.1, b.2⟩⟩ * D.V col b
            else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hinner b, Matrix.transpose_apply]
      split_ifs <;> simp
    rw [hterm]
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.filter fun b : Fin n ↦ b.1 < m ∧ b.1 < r)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij
        (fun b hb ↦ ⟨b.1, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hb).2.1, b.2⟩⟩)
        (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
        (fun k hk ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le k.2 (min_le_left m n), (Finset.mem_filter.mp hk).2⟩,
          Fin.ext rfl⟩)
        (fun b hb ↦ ?_)
      have hbm := (Finset.mem_filter.mp hb).2
      simp [hbm]
    · intro b _ hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp [hb]
  rw [hRHS]
  have hLHS :
      ∑ t : Fin r, svdFactorL M r row t * (svdFactorR M r)ᵀ t col =
        ∑ t : Fin r,
          if ht : t.1 < min m n then
            D.U row ⟨t.1, lt_of_lt_of_le ht (min_le_left m n)⟩ *
              D.s ⟨t.1, ht⟩ *
              D.V col ⟨t.1, lt_of_lt_of_le ht (min_le_right m n)⟩
          else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.transpose_apply, svdFactorL_apply, svdFactorR_apply]
    split_ifs with ht
    · have hsq : Real.sqrt (D.s ⟨t.1, ht⟩) * Real.sqrt (D.s ⟨t.1, ht⟩) = D.s ⟨t.1, ht⟩ :=
        Real.mul_self_sqrt (hs_nonneg ⟨t.1, ht⟩)
      calc (D.U row ⟨t.1, _⟩ * Real.sqrt (D.s ⟨t.1, ht⟩)) *
              (Real.sqrt (D.s ⟨t.1, ht⟩) * D.V col ⟨t.1, _⟩)
          = D.U row ⟨t.1, _⟩ * (Real.sqrt (D.s ⟨t.1, ht⟩) * Real.sqrt (D.s ⟨t.1, ht⟩)) *
              D.V col ⟨t.1, _⟩ := by ring
        _ = D.U row ⟨t.1, _⟩ * D.s ⟨t.1, ht⟩ * D.V col ⟨t.1, _⟩ := by rw [hsq]
    · simp
  rw [hLHS]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun t : Fin r ↦ t.1 < min m n)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij
      (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
      (fun t ht ↦ ?_)
    have htm : t.1 < min m n := (Finset.mem_filter.mp ht).2
    simp [htm]
  · intro t _ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [ht]

theorem frobenius_norm_sub_svdFactor_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    ‖M - svdFactorL M r * (svdFactorR M r)ᵀ‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin M).singularValues j) ^ 2 := by
  let D := Matrix.canonicalFullSVD M
  have hD := Matrix.isFullSVD_canonicalFullSVD M
  have hM : M = D.U * D.sigmaMatrix * D.Vᵀ := hD.2.2.2.2
  have hVt : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hsub : M - svdFactorL M r * (svdFactorR M r)ᵀ =
      D.U * (D.sigmaMatrix - truncSigmaMatrix D r) * D.Vᵀ := by
    rw [svdFactorL_mul_svdFactorR_transpose]
    conv_lhs => enter [1]; rw [hM]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, frobenius_norm_mul_of_mem_orthogonalGroup_right _ hVt,
    frobenius_norm_mul_of_mem_orthogonalGroup_left hD.1, frobenius_norm_sq_eq_sum_sq]
  have hdiff : ∀ (a : Fin m) (b : Fin n),
      (D.sigmaMatrix - truncSigmaMatrix D r) a b =
        if h : a.1 = b.1 ∧ r ≤ a.1 then
          D.s ⟨a.1, Nat.lt_min.2 ⟨a.2, h.1 ▸ b.2⟩⟩
        else 0 := by
    intro a b
    rw [Matrix.sub_apply, Matrix.FullSVD.sigmaMatrix_apply, truncSigmaMatrix, Matrix.of_apply]
    by_cases hab : a.1 = b.1
    · by_cases har : a.1 < r
      · rw [dite_eq_left hab, dite_eq_left ⟨hab, har⟩, dite_eq_right (by omega), sub_self]
      · rw [dite_eq_left hab, dite_eq_right (by omega), dite_eq_left ⟨hab, by omega⟩, sub_zero]
    · rw [dite_eq_right hab, dite_eq_right (by tauto), dite_eq_right (by tauto), sub_zero]
  have hrow : ∀ a : Fin m,
      (∑ b : Fin n, (D.sigmaMatrix - truncSigmaMatrix D r) a b ^ 2) =
        if ha : a.1 < n ∧ r ≤ a.1 then
          D.s ⟨a.1, Nat.lt_min.2 ⟨a.2, ha.1⟩⟩ ^ 2
        else 0 := by
    intro a
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a.1, ha.1⟩]
      · simp [hdiff, ha.2]
      · intro b _ hb
        have hne : a.1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
        simp [hdiff, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h : a.1 = b.1 ∧ r ≤ a.1
      · exfalso
        exact ha ⟨h.1 ▸ b.2, h.2⟩
      · simp [hdiff, h]
  simp_rw [hrow]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun a : Fin m ↦ a.1 < n ∧ r ≤ a.1)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij
      (fun a ha ↦ ⟨a.1, Nat.lt_min.2 ⟨(Finset.mem_filter.mp ha).2.1, a.2⟩⟩)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min n m) → ℕ) h))
      (fun j hj ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_right n m)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le j.2 (min_le_left n m), (Finset.mem_filter.mp hj).2⟩,
        Fin.ext rfl⟩)
      (fun a ha ↦ ?_)
    have ham := (Finset.mem_filter.mp ha).2
    have hsing := hD.singularValues_eq ⟨a.1, Nat.lt_min.2 ⟨a.2, ham.1⟩⟩
    dsimp only [D] at *
    rw [dite_eq_left ham, hsing]
  · intro a _ ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [dite_eq_right ha]

theorem frobenius_norm_sub_svdFactor_sq_eq_truncatedSVD {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    ‖M - svdFactorL M r * (svdFactorR M r)ᵀ‖ ^ 2 = ‖M - M.truncatedSVD r‖ ^ 2 := by
  rw [frobenius_norm_sub_svdFactor_sq, Matrix.frobenius_norm_sub_truncatedSVD_sq]
  have hcard : min n m = min (Fintype.card (Fin n)) (Fintype.card (Fin m)) := by
    simp [Fintype.card_fin]
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j) ?_ ?_ ?_ ?_
  · intro j hj
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hj
  · intro _ _ _ _ h
    exact Fin.cast_injective hcard h
  · intro j hj
    refine ⟨Fin.cast hcard.symm j, ?_, by ext; rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hj
  · intro _ _
    rfl

/-- Blockwise truncated-SVD projection of `A` onto $\mathcal{GS}(P_L, P, P_R)$ truncating each
block `(P_Lᵀ * A * P_Rᵀ)_{k₁, k₂}` to rank `gsWireCount hs σ k₁ k₂`. -/
noncomputable def gsProjection {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ :=
  let Atilde := (permMat σL)ᵀ * A * (permMat σR)ᵀ
  let U := fun k₁ k₂ ↦ svdFactorL (extractBlock Atilde k₁ k₂) (gsWireCount hs σ k₁ k₂)
  let V := fun k₁ k₂ ↦ svdFactorR (extractBlock Atilde k₁ k₂) (gsWireCount hs σ k₁ k₂)
  gsMatrix hs σL σ σR (packBlocksL hs σ U) (packBlocksR hs σ V)

theorem gsProjection_def {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    gsProjection hs σL σ σR A =
      let Atilde := (permMat σL)ᵀ * A * (permMat σR)ᵀ
      let U := fun k₁ k₂ ↦ svdFactorL (extractBlock Atilde k₁ k₂) (gsWireCount hs σ k₁ k₂)
      let V := fun k₁ k₂ ↦ svdFactorR (extractBlock Atilde k₁ k₂) (gsWireCount hs σ k₁ k₂)
      gsMatrix hs σL σ σR (packBlocksL hs σ U) (packBlocksR hs σ V) := by rfl

/-- Membership of `gsProjection hs σL σ σR A` in $\mathcal{GS}(P_L, P, P_R)$. -/
theorem gsProjection_mem_inGSClass {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs (permMat σL) (permMat σ) (permMat σR)
      (gsProjection hs σL σ σR A) :=
  gsMatrix_mem_inGSClass hs σL σ σR _ _

/-- Each block `(k₁, k₂)` of `(permMat σL)ᵀ * gsProjection hs σL σ σR A * (permMat σR)ᵀ`
equals the rank-`gsWireCount hs σ k₁ k₂` SVD truncation of the corresponding block of `A`. -/
theorem extractBlock_gsProjection {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    extractBlock ((permMat σL)ᵀ * gsProjection hs σL σ σR A * (permMat σR)ᵀ) k₁ k₂ =
      svdFactorL (extractBlock ((permMat σL)ᵀ * A * (permMat σR)ᵀ) k₁ k₂)
          (gsWireCount hs σ k₁ k₂) *
        (svdFactorR (extractBlock ((permMat σL)ᵀ * A * (permMat σR)ᵀ) k₁ k₂)
          (gsWireCount hs σ k₁ k₂))ᵀ := by
  rw [gsProjection_def, gsMatrix_one_perm_reduction, packBlocks_gsMatrix]

/-- Each projected block achieves the optimal squared Frobenius approximation error equal to
`M.truncatedSVD (gsWireCount hs σ k₁ k₂)`. -/
theorem frobenius_norm_sub_gsProjection_block_sq {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ}
    (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ)
    (k₁ : Fin kL) (k₂ : Fin kR) :
    let M := extractBlock ((permMat σL)ᵀ * A * (permMat σR)ᵀ) k₁ k₂
    let P := extractBlock ((permMat σL)ᵀ * gsProjection hs σL σ σR A * (permMat σR)ᵀ) k₁ k₂
    ‖M - P‖ ^ 2 = ‖M - M.truncatedSVD (gsWireCount hs σ k₁ k₂)‖ ^ 2 := by
  dsimp only
  rw [extractBlock_gsProjection, frobenius_norm_sub_svdFactor_sq_eq_truncatedSVD]

/-- Global Frobenius optimality: `gsProjection` minimizes `‖A - B‖` over all
`B ∈ InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs (permMat σL) (permMat σ) (permMat σR)`. -/
theorem gsProjection_is_argmin {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    ∀ B : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ,
      InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs (permMat σL) (permMat σ) (permMat σR) B →
        ‖A - gsProjection hs σL σ σR A‖ ≤ ‖A - B‖ := by
  intro B hB
  have hL : (permMat σL)ᵀ ∈ Matrix.orthogonalGroup (Fin (kL * bL₁)) ℝ := by
    rw [permMat_transpose]
    exact permMat_mem_orthogonalGroup _
  have hR : (permMat σR)ᵀ ∈ Matrix.orthogonalGroup (Fin (kR * bR₂)) ℝ := by
    rw [permMat_transpose]
    exact permMat_mem_orthogonalGroup _
  let Atilde := (permMat σL)ᵀ * A * (permMat σR)ᵀ
  let Ptilde := (permMat σL)ᵀ * gsProjection hs σL σ σR A * (permMat σR)ᵀ
  let Btilde := (permMat σL)ᵀ * B * (permMat σR)ᵀ
  have hconj : ∀ X : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ,
      ‖A - X‖ ^ 2 = ‖Atilde - (permMat σL)ᵀ * X * (permMat σR)ᵀ‖ ^ 2 := by
    intro X
    have hmul : (permMat σL)ᵀ * (A - X) * (permMat σR)ᵀ =
        Atilde - (permMat σL)ᵀ * X * (permMat σR)ᵀ := by
      simp only [Atilde, Matrix.mul_sub, Matrix.sub_mul]
    rw [← hmul, frobenius_norm_mul_of_mem_orthogonalGroup_right _ hR,
      frobenius_norm_mul_of_mem_orthogonalGroup_left hL]
  have hsq : ‖A - gsProjection hs σL σ σR A‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
    rw [hconj (gsProjection hs σL σ σR A), hconj B,
      frobenius_norm_sq_eq_sum_extractBlock, frobenius_norm_sq_eq_sum_extractBlock]
    refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ ?_
    simp only [extractBlock_sub]
    have hPsq :
        ‖extractBlock Atilde k₁ k₂ - extractBlock Ptilde k₁ k₂‖ ^ 2 =
          ‖extractBlock Atilde k₁ k₂ -
            (extractBlock Atilde k₁ k₂).truncatedSVD (gsWireCount hs σ k₁ k₂)‖ ^ 2 :=
      frobenius_norm_sub_gsProjection_block_sq hs σL σ σR A k₁ k₂
    rw [hPsq, Matrix.frobenius_norm_sub_truncatedSVD_sq]
    exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
      (extractBlock Atilde k₁ k₂) (rank_extractBlock_of_inGSClass hB k₁ k₂)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Matrix-permutation formulation of Frobenius projection optimality for arbitrary permutation
matrices `P_L, P, P_R`. -/
theorem exists_gsProjection_is_argmin {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    {P_L : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ}
    {P : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ}
    {P_R : Matrix (Fin (kR * bR₂)) (Fin (kR * bR₂)) ℝ}
    (hL : P_L.IsPermutationMatrix) (hP : P.IsPermutationMatrix) (hR : P_R.IsPermutationMatrix)
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    ∃ A_proj : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ,
      InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs P_L P P_R A_proj ∧
      ∀ B : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ,
        InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs P_L P P_R B →
          ‖A - A_proj‖ ≤ ‖A - B‖ := by
  obtain ⟨σL, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P_L).mp hL
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P).mp hP
  obtain ⟨σR, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P_R).mp hR
  exact ⟨gsProjection hs σL σ σR A, gsProjection_mem_inGSClass hs σL σ σR A,
    gsProjection_is_argmin hs σL σ σR A⟩

end Projection

end Papers.arxiv_2406_10019
