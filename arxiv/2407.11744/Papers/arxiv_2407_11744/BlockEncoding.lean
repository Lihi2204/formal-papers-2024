module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Encoding Preliminaries and Diagonal Loading

This module formalizes Appendix A (`def: blockencode`, `eqn: action`, `lemma: improveddme`,
`lemma: product`, `lemma: tensorproduct`, `lemma: sumencoding`, `lemma: scale`) and the diagonal
block-encoding primitive (`lemma: diagonal`) of `arXiv:2407.11744` ("Improved Quantum Power Method
and Numerical Integration Using Quantum Singular Value Transformation" by Nhat A. Nghiem, Hiroki
Sukeno, Shuyu Zhang, and Tzu-Chieh Wei), together with the `n`-qubit Hadamard tensor and Hadamard
sandwich identity used in Section 3.

## Main definitions

* `Papers.arxiv_2407_11744.topLeftBlock`: top-left `(z₀, z₀)` block of a bipartite matrix.
* `Papers.arxiv_2407_11744.IsBlockEncoding`, `IsExactBlockEncoding`: `(α, ε)`-approximate and
  exact unitary block encodings (`def: blockencode`, `main.tex:628-644`).
* `Papers.arxiv_2407_11744.densityBlockEncoding`: block encoding of a reduced density matrix
  (`lemma: improveddme`, `main.tex:654-657`).
* `Papers.arxiv_2407_11744.productBlockEncoding`, `iteratedProductBlockEncoding`: block encoding
  of matrix products and powers (`lemma: product`, `main.tex:662-665`).
* `Papers.arxiv_2407_11744.tensorBlockEncoding`, `piKronecker`, `piTensorBlockEncoding`: binary
  and `m`-fold tensor products of block encodings (`lemma: tensorproduct`, `main.tex:670-673`).
* `Papers.arxiv_2407_11744.selectUnitary`, `lcuBlockEncoding`: LCU block encoding of linear
  combinations (`lemma: sumencoding`, `main.tex:681-684`).
* `Papers.arxiv_2407_11744.ryGate`: single-qubit `R_Y(θ)` rotation (`lemma: scale`,
  `main.tex:686-697`).
* `Papers.arxiv_2407_11744.diagonalBlockEncoding`, `diagonalBlockEncodingFin`: exact diagonal
  block encodings from state-preparation unitaries (`lemma: diagonal`, `main.tex:311-314`).
* `Papers.arxiv_2407_11744.hadamardTensor`: `H^{⊗ n}` on `n` qubits and its Hadamard sandwich
  identity.
-/

public section

namespace Papers.arxiv_2407_11744

open Matrix Finset Cslib.Quantum
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Helper unitary lemmas and permutation matrices -/

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : Uᴴ ∈ unitaryGroup ι ℂ :=
  ⟨by simpa [star_eq_conjTranspose] using hU.2, by simpa [star_eq_conjTranspose] using hU.1⟩

/-- Permutation unitary matrix `P_σ` sending `|x⟩ ↦ |σ x⟩`. -/
def permUnitary {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  fun y x ↦ if y = σ x then 1 else 0

@[simp]
theorem permUnitary_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (y x : ι) :
    permUnitary σ y x = if y = σ x then 1 else 0 := by
  rfl

theorem permUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : permUnitary σ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, permUnitary_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro x _ hx
    have hne : i ≠ σ x := fun h ↦ hx (by simp [h])
    simp [hne]
  · simp

/-! ### Top-left block extraction and operator norm bounds -/

/-- The `(z₀, z₀)` ancilla block `(⟨z₀| ⊗ I) U (|z₀⟩ ⊗ I)` of a bipartite matrix `U`. -/
def topLeftBlock {κ ι : Type*} (z₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) : Matrix ι ι ℂ :=
  U.submatrix (fun i ↦ (z₀, i)) (fun j ↦ (z₀, j))

@[simp]
theorem topLeftBlock_apply {κ ι : Type*} (z₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) (i j : ι) :
    topLeftBlock z₀ U i j = U (z₀, i) (z₀, j) := by
  rfl

/-- Applying a bipartite matrix `U` to `|z₀⟩ ⊗ |φ⟩` and conditioning the ancilla on `z₀` equals
applying the top-left block `topLeftBlock z₀ U` to `|φ⟩`. -/
theorem condState_toEuclideanCLM_prodState {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (z₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ)
    (φ : EuclideanSpace ℂ ι) :
    condState z₀ (toEuclideanCLM (𝕜 := ℂ) U (prodState (ket z₀) φ)) =
      toEuclideanCLM (𝕜 := ℂ) (topLeftBlock z₀ U) φ := by
  ext i
  simp only [condState_apply, Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, prodState_apply,
    ket_apply, topLeftBlock_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z₀]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Any unitary matrix has `L2` operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact le_of_eq ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v)

/-- Taking the top-left block `topLeftBlock z₀ M` does not increase the `L2` operator norm. -/
theorem l2_opNorm_topLeftBlock_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (z₀ : κ) (M : Matrix (κ × ι) (κ × ι) ℂ) :
    ‖topLeftBlock z₀ M‖ ≤ ‖M‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
  rw [← condState_toEuclideanCLM_prodState z₀ M φ]
  have hcond : ‖condState z₀ (toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ))‖ ≤
      ‖toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ)‖ := by
    have hsq : ‖condState z₀ (toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ))‖ ^ 2 ≤
        ‖toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ)‖ ^ 2 := by
      rw [norm_condState_sq, ← measureProb_univ]
      exact measureProb_le_measureProb_univ _ _
    nlinarith [norm_nonneg (condState z₀ (toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ))),
      norm_nonneg (toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ))]
  calc ‖condState z₀ (toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ))‖
      ≤ ‖toEuclideanCLM (𝕜 := ℂ) M (prodState (ket z₀) φ)‖ := hcond
    _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) M‖ * ‖prodState (ket z₀) φ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖toEuclideanCLM (𝕜 := ℂ) M‖ * ‖φ‖ := by rw [norm_prodState, norm_ket, one_mul]

/-- The top-left block of a unitary matrix is a contraction (`‖topLeftBlock z₀ U‖ ≤ 1`). -/
theorem l2_opNorm_topLeftBlock_le_one {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (z₀ : κ) {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) : ‖topLeftBlock z₀ U‖ ≤ 1 :=
  (l2_opNorm_topLeftBlock_le z₀ U).trans (l2_opNorm_le_one_of_mem_unitaryGroup hU)

/-- Auxiliary inequality: reindexing a matrix by an equivalence does not increase its `L2`
operator norm. -/
private theorem l2_opNorm_submatrix_equiv_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun k ↦ v.ofLp (e.symm k))
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hmap_norm : ‖toEuclideanCLM (𝕜 := ℂ) (A.submatrix e e) v‖ =
      ‖toEuclideanCLM (𝕜 := ℂ) A w‖ := by
    have hsq : ‖toEuclideanCLM (𝕜 := ℂ) (A.submatrix e e) v‖ ^ 2 =
        ‖toEuclideanCLM (𝕜 := ℂ) A w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, submatrix_apply, w]
      exact Fintype.sum_equiv e _ _ fun j ↦ by simp
    nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℂ) (A.submatrix e e) v),
      norm_nonneg (toEuclideanCLM (𝕜 := ℂ) A w)]
  rw [hmap_norm, ← hw_norm]
  exact ContinuousLinearMap.le_opNorm _ w

/-- The `L2` operator norm is invariant under symmetric reindexing by an equivalence. -/
theorem l2_opNorm_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  apply le_antisymm (l2_opNorm_submatrix_equiv_le e A)
  have hback : A = (A.submatrix e e).submatrix e.symm e.symm := by
    ext k l; simp
  conv_lhs => rw [hback]
  exact l2_opNorm_submatrix_equiv_le e.symm (A.submatrix e e)

/-! ### Definition 1: Block Encoding Unitary (`def: blockencode`, `main.tex:628-651`) -/

/-- An `(α, ε)`-approximate unitary block encoding of `A` with ancilla basis state `z₀`
(`def: blockencode`, `main.tex:628-644`; Definition 43 of Gilyén et al. 2019). -/
def IsBlockEncoding {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (z₀ : κ) (α ε : ℝ) (A : Matrix ι ι ℂ) (U : Matrix (κ × ι) (κ × ι) ℂ) : Prop :=
  U ∈ unitaryGroup (κ × ι) ℂ ∧ ‖A - (α : ℂ) • topLeftBlock z₀ U‖ ≤ ε

/-- An exact unitary block encoding of `A` (`α = 1`, `ε = 0`). -/
def IsExactBlockEncoding {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (z₀ : κ) (A : Matrix ι ι ℂ) (U : Matrix (κ × ι) (κ × ι) ℂ) : Prop :=
  IsBlockEncoding z₀ 1 0 A U

theorem isBlockEncoding_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (z₀ : κ) (α ε : ℝ) (A : Matrix ι ι ℂ) (U : Matrix (κ × ι) (κ × ι) ℂ) :
    IsBlockEncoding z₀ α ε A U ↔
      U ∈ unitaryGroup (κ × ι) ℂ ∧ ‖A - (α : ℂ) • topLeftBlock z₀ U‖ ≤ ε :=
  Iff.rfl

theorem isExactBlockEncoding_iff {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (z₀ : κ) (A : Matrix ι ι ℂ)
    (U : Matrix (κ × ι) (κ × ι) ℂ) :
    IsExactBlockEncoding z₀ A U ↔ U ∈ unitaryGroup (κ × ι) ℂ ∧ topLeftBlock z₀ U = A := by
  unfold IsExactBlockEncoding IsBlockEncoding
  constructor
  · rintro ⟨hU, hle⟩
    refine ⟨hU, ?_⟩
    have h0 : ‖A - topLeftBlock z₀ U‖ = 0 := by
      have : ‖A - topLeftBlock z₀ U‖ ≤ 0 := by simpa using hle
      exact le_antisymm this (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  · rintro ⟨hU, hEq⟩
    exact ⟨hU, by simp [hEq]⟩

/-- Monotonicity of block-encoding approximation error. -/
theorem IsBlockEncoding.mono_eps {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {z₀ : κ} {α ε₁ ε₂ : ℝ} {A : Matrix ι ι ℂ}
    {U : Matrix (κ × ι) (κ × ι) ℂ} (h : IsBlockEncoding z₀ α ε₁ A U) (hle : ε₁ ≤ ε₂) :
    IsBlockEncoding z₀ α ε₂ A U :=
  ⟨h.1, h.2.trans hle⟩

/-- Rescaled approximation error `‖α⁻¹ • A - topLeftBlock z₀ U‖ ≤ ε / α` for `α > 0`. -/
theorem IsBlockEncoding.norm_inv_smul_sub_topLeftBlock_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {z₀ : κ} {α ε : ℝ} {A : Matrix ι ι ℂ}
    {U : Matrix (κ × ι) (κ × ι) ℂ} (h : IsBlockEncoding z₀ α ε A U) (hα : 0 < α) :
    ‖((α⁻¹ : ℝ) : ℂ) • A - topLeftBlock z₀ U‖ ≤ ε / α := by
  have hrew : ((α⁻¹ : ℝ) : ℂ) • A - topLeftBlock z₀ U =
      ((α⁻¹ : ℝ) : ℂ) • (A - (α : ℂ) • topLeftBlock z₀ U) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hα),
      Complex.ofReal_one, one_smul]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hα)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr (le_of_lt hα))

/-- Any exactly block-encoded matrix has `L2` operator norm at most `1`. -/
theorem IsExactBlockEncoding.norm_le_one {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {z₀ : κ} {A : Matrix ι ι ℂ}
    {U : Matrix (κ × ι) (κ × ι) ℂ} (h : IsExactBlockEncoding z₀ A U) : ‖A‖ ≤ 1 := by
  rw [isExactBlockEncoding_iff] at h
  rw [← h.2]
  exact l2_opNorm_topLeftBlock_le_one z₀ h.1

/-- Natural corollary 1 (`main.tex:646`): any unitary matrix block-encodes itself. -/
theorem isExactBlockEncoding_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsExactBlockEncoding PUnit.unit U ((1 : Matrix PUnit PUnit ℂ) ⊗ₖ U) := by
  rw [isExactBlockEncoding_iff]
  refine ⟨kronecker_mem_unitary (one_mem _) hU, ?_⟩
  ext i j
  simp [topLeftBlock_apply]

/-- Natural corollary 2 (`main.tex:646`): adding an ancillary system `μ` via `I_μ ⊗ U` preserves
block encoding. -/
theorem isBlockEncoding_pad {μ κ ι : Type*} [Fintype μ] [Fintype κ] [Fintype ι]
    [DecidableEq μ] [DecidableEq κ] [DecidableEq ι] (m₀ : μ) {z₀ : κ} {α ε : ℝ}
    {A : Matrix ι ι ℂ} {U : Matrix (κ × ι) (κ × ι) ℂ} (h : IsBlockEncoding z₀ α ε A U) :
    IsBlockEncoding (m₀, z₀) α ε A
      (((1 : Matrix μ μ ℂ) ⊗ₖ U).submatrix (Equiv.prodAssoc μ κ ι) (Equiv.prodAssoc μ κ ι)) := by
  refine ⟨submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary (one_mem _) h.1), ?_⟩
  have hblk : topLeftBlock (m₀, z₀)
      (((1 : Matrix μ μ ℂ) ⊗ₖ U).submatrix (Equiv.prodAssoc μ κ ι) (Equiv.prodAssoc μ κ ι)) =
      topLeftBlock z₀ U := by
    ext i j
    simp [topLeftBlock_apply]
  rw [hblk]
  exact h.2

/-- Natural corollary 3 (`main.tex:646`): `σ_z ⊗ I_ι` is an exact block encoding of `I_ι`. -/
theorem isExactBlockEncoding_pauliZ_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsExactBlockEncoding false (1 : Matrix ι ι ℂ) (pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  rw [isExactBlockEncoding_iff]
  refine ⟨kronecker_mem_unitary pauliZ_mem_unitaryGroup (one_mem _), ?_⟩
  ext i j
  simp [topLeftBlock_apply, pauliZ_apply]

/-- Natural corollary 4 (`eqn: action`, `main.tex:649-651`): action of an exact block encoding on
`|z₀⟩ ⊗ |φ⟩` splits as `|z₀⟩ ⊗ A |φ⟩ + |Garbage⟩` with orthogonal garbage. -/
theorem blockEncoding_action {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {z₀ : κ} {A : Matrix ι ι ℂ}
    {U : Matrix (κ × ι) (κ × ι) ℂ} (h : IsExactBlockEncoding z₀ A U)
    (φ : EuclideanSpace ℂ ι) :
    ∃ g : EuclideanSpace ℂ (κ × ι),
      toEuclideanCLM (𝕜 := ℂ) U (prodState (ket z₀) φ) =
        prodState (ket z₀) (toEuclideanCLM (𝕜 := ℂ) A φ) + g ∧
      inner ℂ (prodState (ket z₀) (toEuclideanCLM (𝕜 := ℂ) A φ)) g = 0 ∧
      (∀ i : ι, g.ofLp (z₀, i) = 0) := by
  rw [isExactBlockEncoding_iff] at h
  let ψ := toEuclideanCLM (𝕜 := ℂ) U (prodState (ket z₀) φ)
  let main := prodState (ket z₀) (toEuclideanCLM (𝕜 := ℂ) A φ)
  have hg0 : ∀ i : ι, (ψ - main).ofLp (z₀, i) = 0 := by
    intro i
    have hc := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i)
      (condState_toEuclideanCLM_prodState z₀ U φ)
    rw [h.2] at hc
    simp only [PiLp.sub_apply, condState_apply, main, prodState_apply, ket_apply, ite_true,
      one_mul] at hc ⊢
    exact sub_eq_zero.mpr hc
  refine ⟨ψ - main, (add_sub_cancel main ψ).symm, ?_, hg0⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hk : k = z₀
  · subst hk
    simp [hg0 i]
  · simp [main, prodState_apply, ket_apply, hk]

/-! ### Lemma `lemma: improveddme` (Gilyén et al. 2019, Lemma 45, `main.tex:654-657`) -/

/-- The SWAP permutation matrix on `β × β`. -/
def swapMatrix (β : Type*) [DecidableEq β] : Matrix (β × β) (β × β) ℂ :=
  permUnitary (Equiv.prodComm β β)

theorem swapMatrix_mem_unitaryGroup (β : Type*) [Fintype β] [DecidableEq β] :
    swapMatrix β ∈ unitaryGroup (β × β) ℂ :=
  permUnitary_mem_unitaryGroup (Equiv.prodComm β β)

@[simp]
theorem swapMatrix_apply {β : Type*} [DecidableEq β] (p q : β × β) :
    swapMatrix β p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  simp only [swapMatrix, permUnitary_apply, Equiv.prodComm_apply, Prod.swap, Prod.ext_iff]

/-- The explicit block-encoding unitary `G = (Uᴴ ⊗ I) (I_A ⊗ SWAP) (U ⊗ I)` for a purified density
matrix `ρ = Tr_A |Φ⟩⟨Φ|` (`lemma: improveddme`, `main.tex:654-657`). -/
def densityBlockEncoding {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) *
    (((1 : Matrix α α ℂ) ⊗ₖ swapMatrix β).submatrix
      (Equiv.prodAssoc α β β) (Equiv.prodAssoc α β β)) *
    (U ⊗ₖ (1 : Matrix β β ℂ))

/-- **Lemma `lemma: improveddme`** (`main.tex:654-657`, Gilyén et al. 2019 Lemma 45):
given a unitary `U` preparing `|Φ⟩ = U (|a₀⟩ ⊗ |b₀⟩)` on `α × β`, `densityBlockEncoding U` is an
exact unitary block encoding of the reduced density matrix `ρ = Tr_A |Φ⟩⟨Φ|`, using `U`, `Uᴴ`, and
`I_A ⊗ SWAP` once each. -/
theorem lemma_improveddme {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) {U : Matrix (α × β) (α × β) ℂ} (hU : U ∈ unitaryGroup (α × β) ℂ) :
    IsExactBlockEncoding (a₀, b₀)
      (partialTraceLeft (pureState (toEuclideanCLM (𝕜 := ℂ) U (prodState (ket a₀) (ket b₀)))))
      (densityBlockEncoding U) := by
  rw [isExactBlockEncoding_iff]
  have hU_kron : U ⊗ₖ (1 : Matrix β β ℂ) ∈ unitaryGroup ((α × β) × β) ℂ :=
    kronecker_mem_unitary hU (one_mem _)
  have hUh_kron : Uᴴ ⊗ₖ (1 : Matrix β β ℂ) ∈ unitaryGroup ((α × β) × β) ℂ :=
    kronecker_mem_unitary (conjTranspose_mem_unitaryGroup hU) (one_mem _)
  have hswap : ((1 : Matrix α α ℂ) ⊗ₖ swapMatrix β).submatrix
      (Equiv.prodAssoc α β β) (Equiv.prodAssoc α β β) ∈ unitaryGroup ((α × β) × β) ℂ :=
    submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (one_mem _) (swapMatrix_mem_unitaryGroup β))
  refine ⟨mul_mem (mul_mem hUh_kron hswap) hU_kron, ?_⟩
  ext y x
  simp only [topLeftBlock_apply, densityBlockEncoding, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, swapMatrix_apply,
    conjTranspose_apply, partialTraceLeft_apply, pureState_apply, Matrix.ofLp_toEuclideanCLM,
    mulVec, dotProduct, prodState_apply, ket_apply]
  have hΦ : ∀ (a : α) (b : β),
      ∑ p : α, ∑ q : β, U (a, b) (p, q) * ((if p = a₀ then (1 : ℂ) else 0) *
        if q = b₀ then 1 else 0) = U (a, b) (a₀, b₀) := by
    intro a b
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₀]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    · intro p _ hp; simp [hp]
    · simp
  simp_rw [hΦ]
  have hinner : ∀ (a : α) (b c : β),
      (∑ a' : α, ∑ b' : β, ∑ c' : β,
        star (U (a', b') (a₀, b₀)) * (if y = c' then (1 : ℂ) else 0) *
          ((if a' = a then 1 else 0) * if b' = c ∧ c' = b then 1 else 0)) *
        (U (a, b) (a₀, b₀) * if c = x then 1 else 0) =
      if b = y ∧ c = x then star (U (a, x) (a₀, b₀)) * U (a, y) (a₀, b₀) else 0 := by
    intro a b c
    by_cases hcx : c = x
    · subst hcx
      by_cases hby : b = y
      · subst hby
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro c' _ hc'; simp [Ne.symm hc']
            · simp
          · intro b' _ hb'; refine Finset.sum_eq_zero fun c' _ ↦ ?_; simp [hb']
          · simp
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
          simp [ha']
        · simp
      · have hzero : ∑ a' : α, ∑ b' : β, ∑ c' : β,
            star (U (a', b') (a₀, b₀)) * (if y = c' then (1 : ℂ) else 0) *
              ((if a' = a then 1 else 0) * if b' = c ∧ c' = b then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦
            Finset.sum_eq_zero fun c' _ ↦ ?_
          by_cases hyc : y = c'
          · subst hyc; simp [Ne.symm hby]
          · simp [hyc]
        rw [hzero]
        simp [hby]
    · simp [hcx]
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp [mul_comm]
    · intro c _ hc; simp [hc]
    · simp
  · intro b _ hb; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hb]
  · simp

/-- Specialization of `lemma_improveddme` (`main.tex:173-174`): exact block encoding of the pure
state `|ψ⟩⟨ψ|` for `|ψ⟩ = U |b₀⟩`. -/
theorem lemma_pureState_blockEncoding {β : Type*} [Fintype β] [DecidableEq β]
    (b₀ : β) {U : Matrix β β ℂ} (hU : U ∈ unitaryGroup β ℂ) :
    ∃ W : Matrix ((Unit × β) × β) ((Unit × β) × β) ℂ,
      IsExactBlockEncoding ((), b₀)
        (pureState (toEuclideanCLM (𝕜 := ℂ) U (ket b₀))) W := by
  let U' : Matrix (Unit × β) (Unit × β) ℂ := (1 : Matrix Unit Unit ℂ) ⊗ₖ U
  have hU' : U' ∈ unitaryGroup (Unit × β) ℂ := kronecker_mem_unitary (one_mem _) hU
  refine ⟨densityBlockEncoding U', ?_⟩
  have h := lemma_improveddme () b₀ hU'
  convert h using 1
  ext y x
  simp only [partialTraceLeft_apply, pureState_apply, Fintype.sum_unique,
    Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, prodState_apply, ket_apply, U',
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul]

/-! ### Lemma `lemma: product` (Gilyén et al. 2019, Lemma 53, `main.tex:662-665`) -/

/-- Auxiliary equivalence `(κ₁ × κ₂) × ι ≃ κ₂ × (κ₁ × ι)` routing `U₁` to `(κ₁, ι)`. -/
private def prodEncEquiv₁ (κ₁ κ₂ ι : Type*) : (κ₁ × κ₂) × ι ≃ κ₂ × (κ₁ × ι) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun q := ((q.2.1, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Auxiliary equivalence `(κ₁ × κ₂) × ι ≃ κ₁ × (κ₂ × ι)` routing `U₂` to `(κ₂, ι)`. -/
private def prodEncEquiv₂ (κ₁ κ₂ ι : Type*) : (κ₁ × κ₂) × ι ≃ κ₁ × (κ₂ × ι) :=
  Equiv.prodAssoc κ₁ κ₂ ι

/-- Product of two block-encoding unitaries `U₁` (on `κ₁ × ι`) and `U₂` (on `κ₂ × ι`) acting on
separate ancilla registers `(κ₁ × κ₂) × ι` (`lemma: product`, `main.tex:662-665`). -/
def productBlockEncoding {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype ι]
    [DecidableEq κ₁] [DecidableEq κ₂]
    (U₁ : Matrix (κ₁ × ι) (κ₁ × ι) ℂ) (U₂ : Matrix (κ₂ × ι) (κ₂ × ι) ℂ) :
    Matrix ((κ₁ × κ₂) × ι) ((κ₁ × κ₂) × ι) ℂ :=
  ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ U₁).submatrix (prodEncEquiv₁ κ₁ κ₂ ι) (prodEncEquiv₁ κ₁ κ₂ ι) *
    ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ U₂).submatrix (prodEncEquiv₂ κ₁ κ₂ ι) (prodEncEquiv₂ κ₁ κ₂ ι)

theorem productBlockEncoding_mem_unitaryGroup {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype ι] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq ι]
    {U₁ : Matrix (κ₁ × ι) (κ₁ × ι) ℂ} {U₂ : Matrix (κ₂ × ι) (κ₂ × ι) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (κ₁ × ι) ℂ) (hU₂ : U₂ ∈ unitaryGroup (κ₂ × ι) ℂ) :
    productBlockEncoding U₁ U₂ ∈ unitaryGroup ((κ₁ × κ₂) × ι) ℂ :=
  mul_mem (submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary (one_mem _) hU₁))
    (submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary (one_mem _) hU₂))

/-- Exact top-left block identity for `productBlockEncoding`: the blocks multiply. -/
theorem topLeftBlock_productBlockEncoding {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype ι] [DecidableEq κ₁] [DecidableEq κ₂]
    (z₁ : κ₁) (z₂ : κ₂)
    (U₁ : Matrix (κ₁ × ι) (κ₁ × ι) ℂ) (U₂ : Matrix (κ₂ × ι) (κ₂ × ι) ℂ) :
    topLeftBlock (z₁, z₂) (productBlockEncoding U₁ U₂) =
      topLeftBlock z₁ U₁ * topLeftBlock z₂ U₂ := by
  ext i j
  simp only [topLeftBlock_apply, productBlockEncoding, Matrix.mul_apply, Fintype.sum_prod_type,
    submatrix_apply, prodEncEquiv₁, prodEncEquiv₂, Equiv.coe_fn_mk, Equiv.prodAssoc_apply,
    kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single z₁]
  · rw [Finset.sum_eq_single z₂]
    · simp
    · intro k₂ _ hk₂
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hk₂]
    · simp
  · intro k₁ _ hk₁
    refine Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hk₁]
  · simp

/-- **Lemma `lemma: product` (exact)** (`main.tex:662-665`): exact block encoding of `A₁ * A₂`. -/
theorem lemma_product_exact {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype ι]
    [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq ι]
    {z₁ : κ₁} {z₂ : κ₂} {A₁ A₂ : Matrix ι ι ℂ}
    {U₁ : Matrix (κ₁ × ι) (κ₁ × ι) ℂ} {U₂ : Matrix (κ₂ × ι) (κ₂ × ι) ℂ}
    (h₁ : IsExactBlockEncoding z₁ A₁ U₁) (h₂ : IsExactBlockEncoding z₂ A₂ U₂) :
    IsExactBlockEncoding (z₁, z₂) (A₁ * A₂) (productBlockEncoding U₁ U₂) := by
  rw [isExactBlockEncoding_iff] at h₁ h₂ ⊢
  exact ⟨productBlockEncoding_mem_unitaryGroup h₁.1 h₂.1, by
    rw [topLeftBlock_productBlockEncoding, h₁.2, h₂.2]⟩

/-- **Lemma `lemma: product` (approximate)** (`main.tex:662-665`, Gilyén et al. Lemma 53):
product of an `(α₁, ε₁)`-encoding of `A₁` and an `(α₂, ε₂)`-encoding of `A₂` is an
`(α₁ * α₂, ‖A₁‖ * ε₂ + α₂ * ε₁)`-encoding of `A₁ * A₂`. -/
theorem lemma_product {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype ι]
    [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq ι]
    {z₁ : κ₁} {z₂ : κ₂} {α₁ α₂ ε₁ ε₂ : ℝ} {A₁ A₂ : Matrix ι ι ℂ}
    {U₁ : Matrix (κ₁ × ι) (κ₁ × ι) ℂ} {U₂ : Matrix (κ₂ × ι) (κ₂ × ι) ℂ}
    (hα₂ : 0 ≤ α₂)
    (h₁ : IsBlockEncoding z₁ α₁ ε₁ A₁ U₁) (h₂ : IsBlockEncoding z₂ α₂ ε₂ A₂ U₂) :
    IsBlockEncoding (z₁, z₂) (α₁ * α₂) (‖A₁‖ * ε₂ + α₂ * ε₁)
      (A₁ * A₂) (productBlockEncoding U₁ U₂) := by
  refine ⟨productBlockEncoding_mem_unitaryGroup h₁.1 h₂.1, ?_⟩
  rw [topLeftBlock_productBlockEncoding]
  set B₁ := topLeftBlock z₁ U₁
  set B₂ := topLeftBlock z₂ U₂
  have hdecomp : A₁ * A₂ - ((α₁ * α₂ : ℝ) : ℂ) • (B₁ * B₂) =
      A₁ * (A₂ - (α₂ : ℂ) • B₂) + (A₁ - (α₁ : ℂ) • B₁) * ((α₂ : ℂ) • B₂) := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
    rw [mul_comm (α₂ : ℂ) (α₁ : ℂ)]
    abel
  rw [hdecomp]
  have hB₂ : ‖B₂‖ ≤ 1 := l2_opNorm_topLeftBlock_le_one z₂ h₂.1
  calc ‖A₁ * (A₂ - (α₂ : ℂ) • B₂) + (A₁ - (α₁ : ℂ) • B₁) * ((α₂ : ℂ) • B₂)‖
      ≤ ‖A₁ * (A₂ - (α₂ : ℂ) • B₂)‖ + ‖(A₁ - (α₁ : ℂ) • B₁) * ((α₂ : ℂ) • B₂)‖ :=
        norm_add_le _ _
    _ ≤ ‖A₁‖ * ‖A₂ - (α₂ : ℂ) • B₂‖ + ‖A₁ - (α₁ : ℂ) • B₁‖ * ‖(α₂ : ℂ) • B₂‖ :=
        add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ ≤ ‖A₁‖ * ε₂ + ε₁ * (α₂ * 1) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h₂.2 (norm_nonneg _)) ?_
        have hsmul : ‖(α₂ : ℂ) • B₂‖ ≤ α₂ * 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα₂]
          exact mul_le_mul_of_nonneg_left hB₂ hα₂
        exact mul_le_mul h₁.2 hsmul (norm_nonneg _) (le_trans (norm_nonneg _) h₁.2)
    _ = ‖A₁‖ * ε₂ + α₂ * ε₁ := by ring

/-- Recursive ancilla index type for the `k`-fold product block encoding. -/
@[expose]
def IterAnc.{u} (κ : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => κ × IterAnc κ k

instance instFintypeIterAnc.{u} {κ : Type u} [Fintype κ] : (k : ℕ) → Fintype (IterAnc κ k)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | k + 1 => @instFintypeProd _ _ _ (instFintypeIterAnc k)

instance instDecidableEqIterAnc.{u} {κ : Type u} [DecidableEq κ] :
    (k : ℕ) → DecidableEq (IterAnc κ k)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | k + 1 => @instDecidableEqProd _ _ _ (instDecidableEqIterAnc k)

/-- Distinguished zero ancilla state in `IterAnc κ k`. -/
def iterAncZero.{u} {κ : Type u} (z₀ : κ) : (k : ℕ) → IterAnc κ k
  | 0 => PUnit.unit
  | k + 1 => (z₀, iterAncZero z₀ k)

/-- `k`-fold iterated product block encoding (`U_{A^k}` from `U_A`, `main.tex:149`). -/
def iteratedProductBlockEncoding.{u, v} {κ : Type u} {ι : Type v} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (U : Matrix (κ × ι) (κ × ι) ℂ) :
    (k : ℕ) → Matrix (IterAnc κ k × ι) (IterAnc κ k × ι) ℂ
  | 0 => (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)
  | k + 1 => productBlockEncoding U (iteratedProductBlockEncoding U k)

/-- The `k`-fold product of a `(1, ε)`-block-encoding of `A` (with `‖A‖ ≤ 1`) is a
`(1, k * ε)`-block-encoding of `A ^ k` (`main.tex:149-150`). -/
theorem isBlockEncoding_iteratedProduct.{u, v} {κ : Type u} {ι : Type v} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {z₀ : κ} {ε : ℝ} {A : Matrix ι ι ℂ}
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hA : ‖A‖ ≤ 1) (hε : 0 ≤ ε)
    (hU : IsBlockEncoding z₀ 1 ε A U) :
    ∀ k : ℕ, IsBlockEncoding (iterAncZero z₀ k) 1 (k * ε) (A ^ k)
      (iteratedProductBlockEncoding U k)
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, pow_zero, iterAncZero, iteratedProductBlockEncoding]
    exact isExactBlockEncoding_self (one_mem (unitaryGroup ι ℂ))
  | k + 1 => by
    have ih := isBlockEncoding_iteratedProduct hA hε hU k
    have hprod := lemma_product (α₁ := 1) (α₂ := 1) zero_le_one hU ih
    simp only [one_mul, Nat.cast_add, Nat.cast_one, pow_succ', iterAncZero,
      iteratedProductBlockEncoding] at hprod ⊢
    refine hprod.mono_eps ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hε]

/-! ### Lemma `lemma: tensorproduct` (Camps–Van Beeumen, `main.tex:670-673`) -/

/-- Middle-register SWAP equivalence `(κ₁ × κ₂) × (ι₁ × ι₂) ≃ (κ₁ × ι₁) × (κ₂ × ι₂)`. -/
private def tensorSwapEquiv (κ₁ κ₂ ι₁ ι₂ : Type*) :
    (κ₁ × κ₂) × (ι₁ × ι₂) ≃ (κ₁ × ι₁) × (κ₂ × ι₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor product of two block-encoding unitaries `U₁` and `U₂` (`lemma: tensorproduct`,
`main.tex:670-673`). -/
def tensorBlockEncoding {κ₁ κ₂ ι₁ ι₂ : Type*}
    (U₁ : Matrix (κ₁ × ι₁) (κ₁ × ι₁) ℂ) (U₂ : Matrix (κ₂ × ι₂) (κ₂ × ι₂) ℂ) :
    Matrix ((κ₁ × κ₂) × (ι₁ × ι₂)) ((κ₁ × κ₂) × (ι₁ × ι₂)) ℂ :=
  (U₁ ⊗ₖ U₂).submatrix (tensorSwapEquiv κ₁ κ₂ ι₁ ι₂) (tensorSwapEquiv κ₁ κ₂ ι₁ ι₂)

theorem topLeftBlock_tensorBlockEncoding {κ₁ κ₂ ι₁ ι₂ : Type*} (z₁ : κ₁) (z₂ : κ₂)
    (U₁ : Matrix (κ₁ × ι₁) (κ₁ × ι₁) ℂ) (U₂ : Matrix (κ₂ × ι₂) (κ₂ × ι₂) ℂ) :
    topLeftBlock (z₁, z₂) (tensorBlockEncoding U₁ U₂) =
      topLeftBlock z₁ U₁ ⊗ₖ topLeftBlock z₂ U₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- **Lemma `lemma: tensorproduct` (binary)** (`main.tex:670-673`): exact block encoding of
`M₁ ⊗ₖ M₂` using `U₁`, `U₂`, and a register SWAP. -/
theorem lemma_tensorproduct_two {κ₁ κ₂ ι₁ ι₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {z₁ : κ₁} {z₂ : κ₂} {M₁ : Matrix ι₁ ι₁ ℂ} {M₂ : Matrix ι₂ ι₂ ℂ}
    {U₁ : Matrix (κ₁ × ι₁) (κ₁ × ι₁) ℂ} {U₂ : Matrix (κ₂ × ι₂) (κ₂ × ι₂) ℂ}
    (h₁ : IsExactBlockEncoding z₁ M₁ U₁) (h₂ : IsExactBlockEncoding z₂ M₂ U₂) :
    IsExactBlockEncoding (z₁, z₂) (M₁ ⊗ₖ M₂) (tensorBlockEncoding U₁ U₂) := by
  rw [isExactBlockEncoding_iff] at h₁ h₂ ⊢
  refine ⟨submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary h₁.1 h₂.1), ?_⟩
  rw [topLeftBlock_tensorBlockEncoding, h₁.2, h₂.2]

/-- Finite `m`-fold Kronecker product of matrices `M : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ`. -/
def piKronecker {m : ℕ} {ι : Fin m → Type*} (M : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ) :
    Matrix (∀ r : Fin m, ι r) (∀ r : Fin m, ι r) ℂ :=
  fun f g ↦ ∏ r : Fin m, M r (f r) (g r)

@[simp]
theorem piKronecker_apply {m : ℕ} {ι : Fin m → Type*}
    (M : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ) (f g : ∀ r : Fin m, ι r) :
    piKronecker M f g = ∏ r : Fin m, M r (f r) (g r) := by
  rfl

theorem piKronecker_conjTranspose {m : ℕ} {ι : Fin m → Type*}
    (M : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ) :
    (piKronecker M)ᴴ = piKronecker (fun r ↦ (M r)ᴴ) := by
  ext f g
  simp [piKronecker_apply, conjTranspose_apply]

theorem piKronecker_mul {m : ℕ} {ι : Fin m → Type*} [∀ r, Fintype (ι r)]
    (A B : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ) :
    piKronecker A * piKronecker B = piKronecker (fun r ↦ A r * B r) := by
  ext f g
  simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r h ↦ A r (f r) h * B r h (g r))]

theorem piKronecker_one {m : ℕ} {ι : Fin m → Type*} [∀ r, DecidableEq (ι r)] :
    piKronecker (fun r : Fin m ↦ (1 : Matrix (ι r) (ι r) ℂ)) = 1 := by
  ext f g
  simp only [piKronecker_apply, Matrix.one_apply, funext_iff]
  by_cases h : ∀ r, f r = g r
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨r₀, hr₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

theorem piKronecker_mem_unitaryGroup {m : ℕ} {ι : Fin m → Type*}
    [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
    {U : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ}
    (hU : ∀ r, U r ∈ unitaryGroup (ι r) ℂ) :
    piKronecker U ∈ unitaryGroup (∀ r : Fin m, ι r) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, piKronecker_conjTranspose, piKronecker_mul]
  have h1 : (fun r ↦ U r * (U r)ᴴ) = fun r ↦ (1 : Matrix (ι r) (ι r) ℂ) := by
    funext r
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp (hU r))
  rw [h1, piKronecker_one]

/-- Register reindexing `((∀ r, κ r) × (∀ r, ι r)) ≃ (∀ r, κ r × ι r)`. -/
private def piProdEquiv {m : ℕ} (κ ι : Fin m → Type*) :
    ((∀ r : Fin m, κ r) × (∀ r : Fin m, ι r)) ≃ (∀ r : Fin m, κ r × ι r) where
  toFun p r := (p.1 r, p.2 r)
  invFun q := (fun r ↦ (q r).1, fun r ↦ (q r).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `m`-fold tensor product of block-encoding unitaries (`lemma: tensorproduct`,
`main.tex:670-673`). -/
def piTensorBlockEncoding {m : ℕ} {κ ι : Fin m → Type*}
    (U : ∀ r : Fin m, Matrix (κ r × ι r) (κ r × ι r) ℂ) :
    Matrix ((∀ r : Fin m, κ r) × (∀ r : Fin m, ι r))
      ((∀ r : Fin m, κ r) × (∀ r : Fin m, ι r)) ℂ :=
  (piKronecker U).submatrix (piProdEquiv κ ι) (piProdEquiv κ ι)

theorem topLeftBlock_piTensorBlockEncoding {m : ℕ} {κ ι : Fin m → Type*}
    (z₀ : ∀ r : Fin m, κ r)
    (U : ∀ r : Fin m, Matrix (κ r × ι r) (κ r × ι r) ℂ) :
    topLeftBlock z₀ (piTensorBlockEncoding U) =
      piKronecker (fun r ↦ topLeftBlock (z₀ r) (U r)) := by
  ext f g
  rfl

/-- **Lemma `lemma: tensorproduct` (`m`-fold)** (`main.tex:670-673`, Camps–Van Beeumen 2020):
given exact block encodings `U r` of `M r` for `r : Fin m`, `piTensorBlockEncoding U` is an exact
unitary block encoding of `⨂ r, M r`. -/
theorem lemma_tensorproduct {m : ℕ} {κ ι : Fin m → Type*}
    [∀ r, Fintype (κ r)] [∀ r, Fintype (ι r)]
    [∀ r, DecidableEq (κ r)] [∀ r, DecidableEq (ι r)]
    {z₀ : ∀ r : Fin m, κ r} {M : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ}
    {U : ∀ r : Fin m, Matrix (κ r × ι r) (κ r × ι r) ℂ}
    (hU : ∀ r, IsExactBlockEncoding (z₀ r) (M r) (U r)) :
    IsExactBlockEncoding z₀ (piKronecker M) (piTensorBlockEncoding U) := by
  rw [isExactBlockEncoding_iff]
  refine ⟨submatrix_equiv_mem_unitary.mpr
    (piKronecker_mem_unitaryGroup fun r ↦ ((isExactBlockEncoding_iff _ _ _).mp (hU r)).1), ?_⟩
  rw [topLeftBlock_piTensorBlockEncoding]
  congr 1
  funext r
  exact ((isExactBlockEncoding_iff _ _ _).mp (hU r)).2

/-- `piKronecker` of diagonal matrices is diagonal with entries `∏ r, d r (f r)`. -/
theorem piKronecker_diagonal {m : ℕ} {ι : Fin m → Type*} [∀ r, DecidableEq (ι r)]
    (d : ∀ r : Fin m, ι r → ℂ) :
    piKronecker (fun r ↦ diagonal (d r)) = diagonal (fun f ↦ ∏ r, d r (f r)) := by
  ext f g
  simp only [piKronecker_apply, diagonal_apply, funext_iff]
  by_cases h : ∀ r, f r = g r
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨r₀, hr₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

/-- Helper: `‖A ⊗ₖ I_κ‖ ≤ ‖A‖`. -/
private theorem l2_opNorm_kronecker_one_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) :
    ‖A ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm (s := univ) (t := univ),
    Finset.sum_comm (s := univ) (t := univ) (f := fun i k ↦ ‖v.ofLp (i, k)‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ v.ofLp (i, k))
  have hstep : ‖toEuclideanCLM (𝕜 := ℂ) A w‖ ≤ ‖A‖ * ‖w‖ := by
    rw [Matrix.cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ w
  have hsq : ‖toEuclideanCLM (𝕜 := ℂ) A w‖ ^ 2 ≤ (‖A‖ * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hstep 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
  refine le_trans (le_of_eq ?_) hsq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.ofLp_toEuclideanCLM, kronecker_one_mulVec_apply, w]

/-- `L2` operator norm of `A ⊗ₖ B` is at most `‖A‖ * ‖B‖`. -/
theorem l2_opNorm_kronecker_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have h2 : ‖(1 : Matrix ι ι ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
    have hswap : (1 : Matrix ι ι ℂ) ⊗ₖ B =
        (B ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) := by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp [mul_comm]
    rw [hswap, l2_opNorm_submatrix_equiv]
    exact l2_opNorm_kronecker_one_le B
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [hfac]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul (l2_opNorm_kronecker_one_le A) h2 (norm_nonneg _) (norm_nonneg _))

/-- `L2` operator norm of `piKronecker M` is bounded by `∏ r, ‖M r‖`. -/
theorem l2_opNorm_piKronecker_le : ∀ {m : ℕ} {ι : Fin m → Type*}
    [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
    (M : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ),
    ‖piKronecker M‖ ≤ ∏ r : Fin m, ‖M r‖
  | 0, ι, _, _, M => by
    have h1 : piKronecker M = 1 := by
      ext f g
      have hfg : f = g := Subsingleton.elim f g
      subst hfg
      simp [piKronecker_apply]
    rw [h1, Fin.prod_univ_zero]
    exact l2_opNorm_le_one_of_mem_unitaryGroup (one_mem _)
  | m + 1, ι, _, _, M => by
    let e : (∀ r : Fin (m + 1), ι r) ≃ ι 0 × (∀ r : Fin m, ι r.succ) :=
      (Fin.consEquiv ι).symm
    have hsub : piKronecker M =
        (M 0 ⊗ₖ piKronecker (fun r : Fin m ↦ M r.succ)).submatrix e e := by
      ext f g
      simp only [piKronecker_apply, submatrix_apply, kroneckerMap_apply, Fin.prod_univ_succ, e,
        Fin.consEquiv_symm_apply, Fin.tail]
    rw [hsub, l2_opNorm_submatrix_equiv, Fin.prod_univ_succ]
    exact (l2_opNorm_kronecker_le _ _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_piKronecker_le _) (norm_nonneg _))

/-- Telescoping perturbation bound for `piKronecker`: if `‖M r‖ ≤ 1` and `‖N r‖ ≤ 1` for all `r`,
then `‖piKronecker M - piKronecker N‖ ≤ ∑ r, ‖M r - N r‖`. -/
theorem l2_opNorm_piKronecker_sub_le : ∀ {m : ℕ} {ι : Fin m → Type*}
    [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
    {M N : ∀ r : Fin m, Matrix (ι r) (ι r) ℂ},
    (∀ r, ‖M r‖ ≤ 1) → (∀ r, ‖N r‖ ≤ 1) →
    ‖piKronecker M - piKronecker N‖ ≤ ∑ r : Fin m, ‖M r - N r‖
  | 0, ι, _, _, M, N, _, _ => by
    have hMN : piKronecker M = piKronecker N := by
      ext f g; simp [piKronecker_apply]
    simp [hMN]
  | m + 1, ι, _, _, M, N, hM, hN => by
    let e : (∀ r : Fin (m + 1), ι r) ≃ ι 0 × (∀ r : Fin m, ι r.succ) :=
      (Fin.consEquiv ι).symm
    have hMsub : piKronecker M =
        (M 0 ⊗ₖ piKronecker (fun r : Fin m ↦ M r.succ)).submatrix e e := by
      ext f g
      simp only [piKronecker_apply, submatrix_apply, kroneckerMap_apply, Fin.prod_univ_succ, e,
        Fin.consEquiv_symm_apply, Fin.tail]
    have hNsub : piKronecker N =
        (N 0 ⊗ₖ piKronecker (fun r : Fin m ↦ N r.succ)).submatrix e e := by
      ext f g
      simp only [piKronecker_apply, submatrix_apply, kroneckerMap_apply, Fin.prod_univ_succ, e,
        Fin.consEquiv_symm_apply, Fin.tail]
    have hsub : piKronecker M - piKronecker N =
        ((M 0 - N 0) ⊗ₖ piKronecker (fun r : Fin m ↦ M r.succ) +
          N 0 ⊗ₖ (piKronecker (fun r : Fin m ↦ M r.succ) -
            piKronecker (fun r : Fin m ↦ N r.succ))).submatrix e e := by
      rw [hMsub, hNsub]
      ext f g
      change (M 0 (e f).1 (e g).1 * piKronecker (fun r : Fin m ↦ M r.succ) (e f).2 (e g).2) -
          (N 0 (e f).1 (e g).1 * piKronecker (fun r : Fin m ↦ N r.succ) (e f).2 (e g).2) =
        (M 0 (e f).1 (e g).1 - N 0 (e f).1 (e g).1) *
            piKronecker (fun r : Fin m ↦ M r.succ) (e f).2 (e g).2 +
          N 0 (e f).1 (e g).1 *
            (piKronecker (fun r : Fin m ↦ M r.succ) (e f).2 (e g).2 -
              piKronecker (fun r : Fin m ↦ N r.succ) (e f).2 (e g).2)
      ring
    rw [hsub, l2_opNorm_submatrix_equiv, Fin.sum_univ_succ]
    have hMtail : ‖piKronecker (fun r : Fin m ↦ M r.succ)‖ ≤ 1 := by
      refine (l2_opNorm_piKronecker_le _).trans ?_
      have hprod_le : ∀ {k : ℕ} (f : Fin k → ℝ), (∀ r, 0 ≤ f r) → (∀ r, f r ≤ 1) →
          ∏ r : Fin k, f r ≤ 1 := by
        intro k
        induction k with
        | zero => intro _ _ _; simp
        | succ k ih =>
          intro f hf0 hf1
          rw [Fin.prod_univ_succ]
          have htail := ih (fun r ↦ f r.succ) (fun r ↦ hf0 r.succ) (fun r ↦ hf1 r.succ)
          have hnn : 0 ≤ ∏ r : Fin k, f r.succ := Finset.prod_nonneg fun r _ ↦ hf0 r.succ
          nlinarith [hf1 0, hf0 0]
      exact hprod_le _ (fun r ↦ norm_nonneg _) (fun r ↦ hM r.succ)
    have hih := l2_opNorm_piKronecker_sub_le (fun r ↦ hM r.succ) (fun r ↦ hN r.succ)
    calc ‖(M 0 - N 0) ⊗ₖ piKronecker (fun r : Fin m ↦ M r.succ) +
            N 0 ⊗ₖ (piKronecker (fun r : Fin m ↦ M r.succ) -
              piKronecker (fun r : Fin m ↦ N r.succ))‖
        ≤ ‖(M 0 - N 0) ⊗ₖ piKronecker (fun r : Fin m ↦ M r.succ)‖ +
          ‖N 0 ⊗ₖ (piKronecker (fun r : Fin m ↦ M r.succ) -
            piKronecker (fun r : Fin m ↦ N r.succ))‖ := norm_add_le _ _
      _ ≤ ‖M 0 - N 0‖ * ‖piKronecker (fun r : Fin m ↦ M r.succ)‖ +
          ‖N 0‖ * ‖piKronecker (fun r : Fin m ↦ M r.succ) -
            piKronecker (fun r : Fin m ↦ N r.succ)‖ :=
        add_le_add (l2_opNorm_kronecker_le _ _) (l2_opNorm_kronecker_le _ _)
      _ ≤ ‖M 0 - N 0‖ * 1 + 1 * ∑ r : Fin m, ‖M r.succ - N r.succ‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hMtail (norm_nonneg _))
          (mul_le_mul (hN 0) hih (norm_nonneg _) zero_le_one)
      _ = ‖M 0 - N 0‖ + ∑ r : Fin m, ‖M r.succ - N r.succ‖ := by ring

/-! ### Lemma `lemma: sumencoding` (LCU, Gilyén et al. Lemma 52, `main.tex:681-684`) -/

/-- The `SELECT` unitary `∑_t |t⟩⟨t| ⊗ U_t` acting on `(τ × κ) × ι`. -/
def selectUnitary {τ κ ι : Type*} [DecidableEq τ]
    (U : τ → Matrix (κ × ι) (κ × ι) ℂ) : Matrix ((τ × κ) × ι) ((τ × κ) × ι) ℂ :=
  fun p q ↦ if p.1.1 = q.1.1 then U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0

theorem selectUnitary_mem_unitaryGroup {τ κ ι : Type*} [Fintype τ] [Fintype κ] [Fintype ι]
    [DecidableEq τ] [DecidableEq κ] [DecidableEq ι]
    {U : τ → Matrix (κ × ι) (κ × ι) ℂ} (hU : ∀ t, U t ∈ unitaryGroup (κ × ι) ℂ) :
    selectUnitary U ∈ unitaryGroup ((τ × κ) × ι) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext ⟨⟨t₁, k₁⟩, i₁⟩ ⟨⟨t₂, k₂⟩, i₂⟩
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, selectUnitary,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases ht : t₁ = t₂
  · subst ht
    rw [Finset.sum_eq_single t₁]
    · simp only [↓reduceIte, Prod.mk.injEq, true_and]
      have hunit := congrFun (congrFun (mem_unitaryGroup_iff.mp (hU t₁)) (k₁, i₁)) (k₂, i₂)
      simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
        Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq] at hunit
      simpa only [Prod.mk.injEq] using hunit
    · intro t _ hne; refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Ne.symm hne]
    · simp
  · simp only [Prod.mk.injEq, ht, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : t₁ = t
    · subst h1; simp [Ne.symm ht]
    · simp [h1]

/-- LCU block-encoding unitary `(P_Lᴴ ⊗ I_{κ×ι}) · SELECT(U) · (P_R ⊗ I_{κ×ι})`. -/
def lcuBlockEncoding {τ κ ι : Type*} [Fintype τ] [Fintype κ] [Fintype ι]
    [DecidableEq τ] [DecidableEq κ] [DecidableEq ι]
    (P_L P_R : Matrix τ τ ℂ) (U : τ → Matrix (κ × ι) (κ × ι) ℂ) :
    Matrix ((τ × κ) × ι) ((τ × κ) × ι) ℂ :=
  ((P_Lᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)).submatrix
      (Equiv.prodAssoc τ κ ι) (Equiv.prodAssoc τ κ ι)) *
    selectUnitary U *
    ((P_R ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)).submatrix
      (Equiv.prodAssoc τ κ ι) (Equiv.prodAssoc τ κ ι))

theorem topLeftBlock_lcuBlockEncoding {τ κ ι : Type*} [Fintype τ] [Fintype κ] [Fintype ι]
    [DecidableEq τ] [DecidableEq κ] [DecidableEq ι]
    (t₀ : τ) (z₀ : κ) (P_L P_R : Matrix τ τ ℂ) (U : τ → Matrix (κ × ι) (κ × ι) ℂ) :
    topLeftBlock (t₀, z₀) (lcuBlockEncoding P_L P_R U) =
      ∑ t : τ, (star (P_L t t₀) * P_R t t₀) • topLeftBlock z₀ (U t) := by
  ext i j
  simp only [topLeftBlock_apply, lcuBlockEncoding, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, submatrix_apply, Equiv.prodAssoc_apply,
    kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, selectUnitary, Prod.mk.injEq]
  have hstep : ∀ t : τ, ∀ k : κ, ∀ l : ι,
      (∑ t' : τ, ∑ k' : κ, ∑ l' : ι,
        star (P_L t' t₀) * (if z₀ = k' ∧ i = l' then (1 : ℂ) else 0) *
          if t' = t then U t' (k', l') (k, l) else 0) *
        (P_R t t₀ * if k = z₀ ∧ l = j then 1 else 0) =
      if k = z₀ ∧ l = j then star (P_L t t₀) * P_R t t₀ * U t (z₀, i) (z₀, j) else 0 := by
    intro t k l
    by_cases hkl : k = z₀ ∧ l = j
    · rcases hkl with ⟨hk, hl⟩
      rw [hk, hl]
      rw [Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single z₀]
        · rw [Finset.sum_eq_single i]
          · simp [mul_comm, mul_left_comm]
          · intro l' _ hl'; simp [Ne.symm hl']
          · simp
        · intro k' _ hk'; refine Finset.sum_eq_zero fun l' _ ↦ ?_; simp [Ne.symm hk']
        · simp
      · intro t' _ ht'; refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
        simp [ht']
      · simp
    · simp [hkl]
  simp_rw [hstep]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single z₀]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  · intro k _ hk; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [hk]
  · simp

/-- Any unit vector `v ∈ ℂ^τ` can be realized as column `t₀` of a unitary matrix `P ∈ U(τ)`,
constructed explicitly via a complex Householder reflection. -/
theorem exists_unitary_col_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    (t₀ : τ) {v : EuclideanSpace ℂ τ} (hv : ‖v‖ = 1) :
    ∃ P : Matrix τ τ ℂ, P ∈ unitaryGroup τ ℂ ∧ ∀ t, P t t₀ = v.ofLp t := by
  let ω : ℂ := if v.ofLp t₀ = 0 then 1 else -((‖v.ofLp t₀‖ : ℂ) / v.ofLp t₀)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases h0 : v.ofLp t₀ = 0
    · simp [ω, h0]
    · simp [ω, h0]
  have hω_mul : ω * v.ofLp t₀ = -(‖v.ofLp t₀‖ : ℂ) := by
    by_cases h0 : v.ofLp t₀ = 0
    · simp [ω, h0]
    · simp only [ω, h0, ↓reduceIte, neg_mul]
      rw [div_mul_cancel₀ _ h0]
  have hω_star_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
    norm_num
  let u : EuclideanSpace ℂ τ := ket t₀ - ω • v
  have hv_sq : ∑ t : τ, star (v.ofLp t) * v.ofLp t = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    have hcast : ((∑ t : τ, ‖v.ofLp t‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h1]; norm_num
    rw [Complex.ofReal_sum] at hcast
    rw [← hcast]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hu_dot : ∑ t : τ, star (u.ofLp t) * u.ofLp t = ((2 * (1 + ‖v.ofLp t₀‖) : ℝ) : ℂ) := by
    have hsum : ∀ t : τ, star (u.ofLp t) * u.ofLp t =
        (if t = t₀ then (1 : ℂ) else 0) - (if t = t₀ then ω * v.ofLp t else 0) -
          (if t = t₀ then star (ω * v.ofLp t) else 0) + star (v.ofLp t) * v.ofLp t := by
      intro t
      have hu_t : u.ofLp t = (if t = t₀ then (1 : ℂ) else 0) - ω * v.ofLp t := by
        simp [u, ket_apply]
      rw [hu_t, star_sub, star_mul']
      by_cases ht : t = t₀
      · subst ht
        simp only [↓reduceIte, star_one]
        linear_combination (star (v.ofLp t) * v.ofLp t) * hω_star_mul
      · simp only [ht, ↓reduceIte, star_zero, zero_sub, neg_mul, mul_neg, neg_neg, sub_zero,
          zero_add]
        linear_combination (star (v.ofLp t) * v.ofLp t) * hω_star_mul
    rw [Finset.sum_congr rfl fun t _ ↦ hsum t]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hv_sq, hω_mul, star_neg]
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  set c : ℝ := 2 * (1 + ‖v.ofLp t₀‖)
  have hc_pos : 0 < c := by positivity
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  let H : Matrix τ τ ℂ := 1 - ((2 / c : ℝ) : ℂ) • pureState u
  have hH_herm : H.IsHermitian := by
    have hpu_herm : (pureState u)ᴴ = pureState u := by
      ext i j
      simp [pureState_apply, mul_comm]
    change (1 - ((2 / c : ℝ) : ℂ) • pureState u)ᴴ = 1 - ((2 / c : ℝ) : ℂ) • pureState u
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hpu_herm]
  have hH_sq : H * H = 1 := by
    have hpu_sq : pureState u * pureState u = (c : ℂ) • pureState u := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ k : τ, u.ofLp i * star (u.ofLp k) * (u.ofLp k * star (u.ofLp j))
          = u.ofLp i * (∑ k : τ, star (u.ofLp k) * u.ofLp k) * star (u.ofLp j) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (c : ℂ) * (u.ofLp i * star (u.ofLp j)) := by rw [hu_dot]; ring
    simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hpu_sq,
      smul_smul]
    have hcoef : ((2 / c : ℝ) : ℂ) * (((2 / c : ℝ) : ℂ) * (c : ℂ)) =
        ((2 / c : ℝ) : ℂ) + ((2 / c : ℝ) : ℂ) := by
      push_cast
      field_simp [hc_ne]
      ring
    rw [hcoef, add_smul]
    abel
  have hH_unit : H ∈ unitaryGroup τ ℂ := hH_herm.mem_unitaryGroup_of_mul_self hH_sq
  let P : Matrix τ τ ℂ := (star ω) • H
  refine ⟨P, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    simp only [P, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_star]
    rw [mul_comm ω (star ω), hω_star_mul, one_smul]
    exact mem_unitaryGroup_iff.mp hH_unit
  · intro t
    have hut₀ : star (u.ofLp t₀) = ((1 + ‖v.ofLp t₀‖ : ℝ) : ℂ) := by
      have : u.ofLp t₀ = 1 - ω * v.ofLp t₀ := by simp [u, ket_apply]
      rw [this, hω_mul, sub_neg_eq_add, star_add, star_one, Complex.star_def, Complex.conj_ofReal]
      push_cast
      rfl
    have hcoeff : ((2 / c : ℝ) : ℂ) * ((1 + ‖v.ofLp t₀‖ : ℝ) : ℂ) = 1 := by
      have h1 : (1 + ‖v.ofLp t₀‖ : ℝ) ≠ 0 := by positivity
      have h1r : (2 / c : ℝ) * (1 + ‖v.ofLp t₀‖) = 1 := by
        simp only [c]
        field_simp [h1]
      exact_mod_cast h1r
    have hHt : H t t₀ = ω * v.ofLp t := by
      change (1 : Matrix τ τ ℂ) t t₀ - ((2 / c : ℝ) : ℂ) * pureState u t t₀ = ω * v.ofLp t
      simp only [Matrix.one_apply, pureState_apply, hut₀]
      have hu_t : u.ofLp t = (if t = t₀ then (1 : ℂ) else 0) - ω * v.ofLp t := by
        simp [u, ket_apply]
      rw [hu_t]
      linear_combination -(((if t = t₀ then (1 : ℂ) else 0) - ω * v.ofLp t) * hcoeff)
    simp only [P, Matrix.smul_apply, smul_eq_mul, hHt, ← mul_assoc, hω_star_mul, one_mul]

/-- **Lemma `lemma: sumencoding` (weighted LCU)** (`main.tex:433, 681-684`, Gilyén et al. Lemma 52):
given `(1, ε)`-block-encodings `U t` of `M t` and nonzero weights `y : τ → ℂ` with
`α = ∑ t, ‖y t‖ > 0`, there exist state-preparation unitaries `P_L, P_R` such that
`lcuBlockEncoding P_L P_R U` is a `(1, ε)`-block-encoding of `∑ t, (y t / α) • M t`. -/
theorem lemma_sumencoding_weighted {τ κ ι : Type*} [Fintype τ] [Fintype κ] [Fintype ι]
    [DecidableEq τ] [DecidableEq κ] [DecidableEq ι]
    (t₀ : τ) {z₀ : κ} {ε : ℝ}
    (y : τ → ℂ) (hα : 0 < ∑ t : τ, ‖y t‖)
    {M : τ → Matrix ι ι ℂ} {U : τ → Matrix (κ × ι) (κ × ι) ℂ}
    (hU : ∀ t, IsBlockEncoding z₀ 1 ε (M t) (U t)) :
    ∃ P_L P_R : Matrix τ τ ℂ,
      P_L ∈ unitaryGroup τ ℂ ∧ P_R ∈ unitaryGroup τ ℂ ∧
      IsBlockEncoding (t₀, z₀) 1 ε
        (∑ t : τ, (y t / ((∑ s : τ, ‖y s‖ : ℝ) : ℂ)) • M t)
        (lcuBlockEncoding P_L P_R U) := by
  set α : ℝ := ∑ s : τ, ‖y s‖
  let vL : EuclideanSpace ℂ τ := WithLp.toLp 2 (fun t ↦ (Real.sqrt (‖y t‖ / α) : ℂ))
  let vR : EuclideanSpace ℂ τ := WithLp.toLp 2 (fun t ↦
    if y t = 0 then 0 else (y t / (‖y t‖ : ℂ)) * (Real.sqrt (‖y t‖ / α) : ℂ))
  have hvL_norm : ‖vL‖ = 1 := by
    have hsq : ‖vL‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ t : τ, ‖vL.ofLp t‖ ^ 2 = ‖y t‖ / α := fun t ↦ by
        simp only [vL, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sq_sqrt (div_nonneg (norm_nonneg _) (le_of_lt hα))
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self (ne_of_gt hα)
    nlinarith [norm_nonneg vL]
  have hvR_norm : ‖vR‖ = 1 := by
    have hsq : ‖vR‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ t : τ, ‖vR.ofLp t‖ ^ 2 = ‖y t‖ / α := fun t ↦ by
        by_cases hy : y t = 0
        · simp [vR, hy]
        · have hny : ‖y t‖ ≠ 0 := norm_ne_zero_iff.mpr hy
          simp only [vR, hy, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
            div_self hny, one_mul]
          exact Real.sq_sqrt (div_nonneg (norm_nonneg _) (le_of_lt hα))
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self (ne_of_gt hα)
    nlinarith [norm_nonneg vR]
  obtain ⟨P_L, hPL, hPL_col⟩ := exists_unitary_col_eq t₀ hvL_norm
  obtain ⟨P_R, hPR, hPR_col⟩ := exists_unitary_col_eq t₀ hvR_norm
  refine ⟨P_L, P_R, hPL, hPR, ?_⟩
  have hunit : lcuBlockEncoding P_L P_R U ∈ unitaryGroup ((τ × κ) × ι) ℂ := by
    refine mul_mem (mul_mem ?_ (selectUnitary_mem_unitaryGroup fun t ↦ (hU t).1)) ?_
    · exact submatrix_equiv_mem_unitary.mpr
        (kronecker_mem_unitary (conjTranspose_mem_unitaryGroup hPL) (one_mem _))
    · exact submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary hPR (one_mem _))
  refine ⟨hunit, ?_⟩
  rw [Complex.ofReal_one, one_smul, topLeftBlock_lcuBlockEncoding]
  have hcoeff : ∀ t : τ, star (P_L t t₀) * P_R t t₀ = y t / (α : ℂ) := by
    intro t
    rw [hPL_col t, hPR_col t]
    by_cases hy : y t = 0
    · simp [vL, vR, hy]
    · simp only [vL, vR, hy, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (‖y t‖ / α) : ℝ) : ℂ) * ((Real.sqrt (‖y t‖ / α) : ℝ) : ℂ) =
          ((‖y t‖ / α : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (norm_nonneg _) (le_of_lt hα))]
      have hny : (‖y t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
      calc ((Real.sqrt (‖y t‖ / α) : ℝ) : ℂ) *
            (y t / (‖y t‖ : ℂ) * ((Real.sqrt (‖y t‖ / α) : ℝ) : ℂ))
          = (y t / (‖y t‖ : ℂ)) * (((Real.sqrt (‖y t‖ / α) : ℝ) : ℂ) *
              ((Real.sqrt (‖y t‖ / α) : ℝ) : ℂ)) := by ring
        _ = (y t / (‖y t‖ : ℂ)) * ((‖y t‖ : ℂ) / (α : ℂ)) := by
            rw [hsq, Complex.ofReal_div]
        _ = y t / (α : ℂ) := by field_simp [hny]
  simp_rw [hcoeff, ← Finset.sum_sub_distrib, ← smul_sub]
  calc ‖∑ t : τ, (y t / (α : ℂ)) • (M t - topLeftBlock z₀ (U t))‖
      ≤ ∑ t : τ, ‖(y t / (α : ℂ)) • (M t - topLeftBlock z₀ (U t))‖ := norm_sum_le _ _
    _ ≤ ∑ t : τ, (‖y t‖ / α) * ε := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα)]
        have hUt : ‖M t - topLeftBlock z₀ (U t)‖ ≤ ε := by simpa using (hU t).2
        exact mul_le_mul_of_nonneg_left hUt (div_nonneg (norm_nonneg _) (le_of_lt hα))
    _ = ε := by
        rw [← Finset.sum_mul, ← Finset.sum_div, div_self (ne_of_gt hα), one_mul]

/-- **Lemma `lemma: sumencoding` (uniform signed)** (`main.tex:681-684`): given exact block
encodings `U i` of `M i` (`i : Fin m`, `m > 0`) and signs `σ : Fin m → ℤ` with `|σ i| = 1`,
constructs an exact unitary block encoding of `(1 / m) ∑ i, σ i • M i`. -/
theorem lemma_sumencoding {m : ℕ} (hm : 0 < m) {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {z₀ : κ}
    (σ : Fin m → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {M : Fin m → Matrix ι ι ℂ} {U : Fin m → Matrix (κ × ι) (κ × ι) ℂ}
    (hU : ∀ i, IsExactBlockEncoding z₀ (M i) (U i)) :
    ∃ W : Matrix ((Fin m × κ) × ι) ((Fin m × κ) × ι) ℂ,
      IsExactBlockEncoding (⟨0, hm⟩, z₀)
        (((m : ℂ)⁻¹) • ∑ i : Fin m, (σ i : ℂ) • M i) W := by
  have hnorm : ∀ i : Fin m, ‖(σ i : ℂ)‖ = 1 := fun i ↦ by
    rcases hσ i with h | h <;> simp [h]
  have hsum : ∑ i : Fin m, ‖(σ i : ℂ)‖ = (m : ℝ) := by
    simp_rw [hnorm]
    simp
  have hpos : 0 < ∑ i : Fin m, ‖(σ i : ℂ)‖ := by
    rw [hsum]; exact Nat.cast_pos.mpr hm
  obtain ⟨P_L, P_R, _, _, hbe⟩ :=
    lemma_sumencoding_weighted ⟨0, hm⟩ (fun i ↦ (σ i : ℂ)) hpos hU
  refine ⟨lcuBlockEncoding P_L P_R U, ?_⟩
  have htarget : ((m : ℂ)⁻¹) • ∑ i : Fin m, (σ i : ℂ) • M i =
      ∑ t : Fin m, ((σ t : ℂ) / ((∑ s : Fin m, ‖(σ s : ℂ)‖ : ℝ) : ℂ)) • M t := by
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul, Complex.ofReal_natCast]
  rw [htarget]
  exact hbe

/-! ### Lemma `lemma: scale` (`main.tex:686-697`) -/

/-- Single-qubit `R_Y(θ)` rotation matrix (`main.tex:691-696`). -/
noncomputable def ryGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

theorem ryGate_mem_unitaryGroup (θ : ℝ) : ryGate θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  set c : ℝ := Real.cos (θ / 2)
  set s : ℝ := Real.sin (θ / 2)
  have htrig : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq (θ / 2)
  ext b c'
  cases b <;> cases c' <;>
    simp only [ryGate, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, of_apply,
      Fintype.sum_bool, Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- `R_Y(2 arccos(1/p)) ⊗ I_ι` is an exact block encoding of `(1/p) • I_ι` (`main.tex:697`). -/
theorem isExactBlockEncoding_ryGate_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 ≤ p) :
    IsExactBlockEncoding false (((p⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
      (ryGate (2 * Real.arccos p⁻¹) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  rw [isExactBlockEncoding_iff]
  refine ⟨kronecker_mem_unitary (ryGate_mem_unitaryGroup _) (one_mem _), ?_⟩
  have h1 : p⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · linarith [inv_nonneg.mpr (zero_le_one.trans hp)]
    · exact inv_le_one_of_one_le₀ hp
  ext i j
  simp only [topLeftBlock_apply, kroneckerMap_apply, ryGate, of_apply,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arccos h1.1 h1.2,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- **Lemma `lemma: scale`** (`main.tex:686-697`): given an `(α, ε)`-block-encoding `U` of `A` and
`p ≥ 1`, scaling via `R_Y(2 arccos(1/p))` produces an `(α, ε / p)`-block-encoding of `(1/p) • A`
using one additional ancilla qubit and `O(1)` gates. -/
theorem lemma_scale {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {z₀ : κ} {α ε p : ℝ} (hp : 1 ≤ p)
    {A : Matrix ι ι ℂ} {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : IsBlockEncoding z₀ α ε A U) :
    IsBlockEncoding (false, z₀) α (ε / p) (((p⁻¹ : ℝ) : ℂ) • A)
      (productBlockEncoding (ryGate (2 * Real.arccos p⁻¹) ⊗ₖ (1 : Matrix ι ι ℂ)) U) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hscale := isExactBlockEncoding_ryGate_scale (ι := ι) hp
  refine ⟨productBlockEncoding_mem_unitaryGroup hscale.1 hU.1, ?_⟩
  rw [topLeftBlock_productBlockEncoding, ((isExactBlockEncoding_iff _ _ _).mp hscale).2,
    Matrix.smul_mul, one_mul, ← smul_comm, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hU.2 (inv_nonneg.mpr (le_of_lt hp_pos))

/-! ### Lemma `lemma: diagonal` (Rattew–Rebentrost 2023, `main.tex:311-314`) -/

/-- Bitwise XOR copy permutation `|a, j⟩ ↦ |a ⊕ j, j⟩` on `(Fin n → Bool) × (Fin n → Bool)`
(implemented by `n` parallel CNOT gates). -/
def xorCopyEquiv (n : ℕ) :
    Equiv.Perm ((Fin n → Bool) × (Fin n → Bool)) where
  toFun p := (fun r ↦ xor (p.1 r) (p.2 r), p.2)
  invFun p := (fun r ↦ xor (p.1 r) (p.2 r), p.2)
  left_inv p := by
    ext r
    · simp
    · rfl
  right_inv p := by
    ext r
    · simp
    · rfl

/-- The unitary matrix of `xorCopyEquiv n`. -/
def xorCopyMatrix (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  permUnitary (xorCopyEquiv n)

theorem xorCopyMatrix_mem_unitaryGroup (n : ℕ) :
    xorCopyMatrix n ∈ unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  permUnitary_mem_unitaryGroup (xorCopyEquiv n)

/-- Exact diagonal block-encoding unitary `V_copy · (U ⊗ I)` (`lemma: diagonal`,
`main.tex:311-314`). -/
def diagonalBlockEncoding {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  xorCopyMatrix n * (U ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))

/-- **Lemma `lemma: diagonal`** (`main.tex:311-314`, Rattew–Rebentrost 2023):
given an `n`-qubit state-preparation unitary `U` preparing `|ψ⟩ = U |0⟩`, `diagonalBlockEncoding U`
is an exact unitary block encoding of `diag(ψ)` using `U` once, `n` CNOT gates, and `n` ancilla
qubits. -/
theorem lemma_diagonal {n : ℕ} {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ) :
    IsExactBlockEncoding (fun _ : Fin n ↦ false)
      (diagonal (fun j : Fin n → Bool ↦ U j (fun _ ↦ false)))
      (diagonalBlockEncoding U) := by
  rw [isExactBlockEncoding_iff]
  refine ⟨mul_mem (xorCopyMatrix_mem_unitaryGroup n) (kronecker_mem_unitary hU (one_mem _)), ?_⟩
  ext i j
  simp only [topLeftBlock_apply, diagonalBlockEncoding, Matrix.mul_apply, Fintype.sum_prod_type,
    xorCopyMatrix, permUnitary_apply, xorCopyEquiv, Equiv.coe_fn_mk, kroneckerMap_apply,
    Matrix.one_apply, diagonal_apply]
  have h1 : ∀ a b : Fin n → Bool,
      ((if (fun _ ↦ false, i) = (fun r ↦ xor (a r) (b r), b) then (1 : ℂ) else 0) *
        (U a (fun _ ↦ false) * if b = j then 1 else 0)) =
      if a = j ∧ b = j ∧ j = i then U j (fun _ ↦ false) else 0 := by
    intro a b
    by_cases hbj : b = j
    · subst hbj
      by_cases hji : b = i
      · subst hji
        have hxor : (fun _ : Fin n ↦ false) = (fun r ↦ xor (a r) (b r)) ↔ a = b := by
          constructor
          · intro h; funext r
            have hr := congrFun h r
            cases ha : a r <;> cases hb : b r <;> simp [ha, hb] at hr ⊢
          · rintro rfl; funext r; simp
        simp only [Prod.mk.injEq, and_true, hxor, ↓reduceIte, mul_one]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      · simp [Ne.symm hji, hji]
    · simp [hbj]
  simp_rw [h1]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [ha]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hij]

/-- Modular subtraction copy permutation `|a, j⟩ ↦ |a - j, j⟩` on `Fin N × Fin N`. -/
def finCopyEquiv (N : ℕ) [NeZero N] : Equiv.Perm (Fin N × Fin N) where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by
    ext
    · simp
    · rfl
  right_inv p := by
    ext
    · simp
    · rfl

/-- Exact diagonal block-encoding unitary for general dimension `N > 0` (`Fin N`). -/
def diagonalBlockEncodingFin {N : ℕ} [NeZero N] (U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  permUnitary (finCopyEquiv N) * (U ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Dimension-general version of `lemma_diagonal` on `Fin N` (`N > 0`): exact block encoding of
`diagonal (fun j ↦ U j 0)`. -/
theorem lemma_diagonal_fin {N : ℕ} [NeZero N] {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    IsExactBlockEncoding (0 : Fin N)
      (diagonal (fun j : Fin N ↦ U j 0)) (diagonalBlockEncodingFin U) := by
  rw [isExactBlockEncoding_iff]
  refine ⟨mul_mem (permUnitary_mem_unitaryGroup (finCopyEquiv N))
    (kronecker_mem_unitary hU (one_mem _)), ?_⟩
  ext i j
  simp only [topLeftBlock_apply, diagonalBlockEncodingFin, Matrix.mul_apply, Fintype.sum_prod_type,
    permUnitary_apply, finCopyEquiv, Equiv.coe_fn_mk, kroneckerMap_apply,
    Matrix.one_apply, diagonal_apply]
  have h1 : ∀ a b : Fin N,
      ((if (0, i) = (a - b, b) then (1 : ℂ) else 0) * (U a 0 * if b = j then 1 else 0)) =
      if a = j ∧ b = j ∧ j = i then U j 0 else 0 := by
    intro a b
    by_cases hbj : b = j
    · subst hbj
      by_cases hji : b = i
      · subst hji
        have hsub : (0 : Fin N) = a - b ↔ a = b := by
          rw [eq_comm, sub_eq_zero]
        simp only [Prod.mk.injEq, and_true, hsub, ↓reduceIte, mul_one]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      · simp [Ne.symm hji, hji]
    · simp [hbj]
  simp_rw [h1]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [ha]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hij]

/-! ### `n`-Qubit Hadamard Tensor `H^{⊗ n}` and Hadamard Sandwich Identity -/

/-- The `n`-qubit Hadamard transform `H^{⊗ n}` on `Fin n → Bool`. -/
noncomputable def hadamardTensor (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  piKronecker (fun _ : Fin n ↦ Gate.hadamardMatrix)

theorem hadamardTensor_mem_unitaryGroup (n : ℕ) :
    hadamardTensor n ∈ unitaryGroup (Fin n → Bool) ℂ :=
  piKronecker_mem_unitaryGroup fun _ ↦ Gate.hadamardMatrix_mem_unitaryGroup

theorem hadamardTensor_isHermitian (n : ℕ) : (hadamardTensor n).IsHermitian := by
  change (piKronecker (fun _ : Fin n ↦ Gate.hadamardMatrix))ᴴ = _
  rw [piKronecker_conjTranspose]
  congr 1
  funext _
  exact Gate.star_hadamardMatrix

theorem hadamardTensor_mul_self (n : ℕ) : hadamardTensor n * hadamardTensor n = 1 := by
  have h := mem_unitaryGroup_iff.mp (hadamardTensor_mem_unitaryGroup n)
  rw [star_eq_conjTranspose, hadamardTensor_isHermitian n] at h
  exact h

private theorem sqrt_two_pow (n : ℕ) : Real.sqrt 2 ^ n = Real.sqrt (2 ^ n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

/-- `H^{⊗ n} |0^n⟩` has uniform amplitude `(√(2^n))⁻¹` on every computational basis state. -/
theorem hadamardTensor_apply_zero (n : ℕ) (x : Fin n → Bool) :
    hadamardTensor n x (fun _ ↦ false) = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp only [hadamardTensor, piKronecker_apply, Gate.hadamardMatrix, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.ofReal_pow, inv_pow, sqrt_two_pow]

/-- `H^{⊗ n}` row `0` equals column `0`: `(H^{⊗ n})_{0, x} = (√(2^n))⁻¹`. -/
theorem hadamardTensor_zero_apply (n : ℕ) (x : Fin n → Bool) :
    hadamardTensor n (fun _ ↦ false) x = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp only [hadamardTensor, piKronecker_apply, Gate.hadamardMatrix, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.ofReal_pow, inv_pow, sqrt_two_pow]

/-- **Hadamard sandwich identity** (`main.tex:491-493`):
`⟨0^n| H^{⊗ n} diag(v) H^{⊗ n} |0^n⟩ = (2^n)⁻¹ ∑_x v(x)`. -/
theorem hadamardTensor_sandwich_diagonal (n : ℕ) (v : (Fin n → Bool) → ℂ) :
    (hadamardTensor n * diagonal v * hadamardTensor n) (fun _ ↦ false) (fun _ ↦ false) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) * ∑ x : Fin n → Bool, v x := by
  simp only [Matrix.mul_apply, diagonal_apply, hadamardTensor_zero_apply, hadamardTensor_apply_zero]
  have h1 : ∀ x : Fin n → Bool,
      (∑ y : Fin n → Bool,
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * if y = x then v y else 0) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) * v x := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hsq : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ n : ℕ) : ℂ)⁻¹) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
        push_cast
        rfl
      calc (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * v x *
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)
          = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) * v x := by ring
        _ = (((2 ^ n : ℕ) : ℂ)⁻¹) * v x := by rw [hsq]
    · intro y _ hy; simp [hy]
    · simp
  simp_rw [h1, ← Finset.mul_sum]

/-- **Block-encoding Hadamard sandwich amplitude** (`main.tex:496-502`):
for any exact block encoding `U` of `diag(v)`,
`⟨z₀, 0^n| (I ⊗ H^{⊗ n}) U (I ⊗ H^{⊗ n}) |z₀, 0^n⟩ = (2^n)⁻¹ ∑_x v(x)`. -/
theorem blockEncoding_hadamard_amplitude {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) {z₀ : κ} {v : (Fin n → Bool) → ℂ}
    {U : Matrix (κ × (Fin n → Bool)) (κ × (Fin n → Bool)) ℂ}
    (hU : IsExactBlockEncoding z₀ (diagonal v) U) :
    (((1 : Matrix κ κ ℂ) ⊗ₖ hadamardTensor n) * U *
      ((1 : Matrix κ κ ℂ) ⊗ₖ hadamardTensor n))
      (z₀, fun _ ↦ false) (z₀, fun _ ↦ false) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) * ∑ x : Fin n → Bool, v x := by
  rw [isExactBlockEncoding_iff] at hU
  have hblk : topLeftBlock z₀ (((1 : Matrix κ κ ℂ) ⊗ₖ hadamardTensor n) * U *
      ((1 : Matrix κ κ ℂ) ⊗ₖ hadamardTensor n)) =
      hadamardTensor n * topLeftBlock z₀ U * hadamardTensor n := by
    ext i j
    simp only [topLeftBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single z₀]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single z₀]
      · simp
      · intro k _ hk; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [Ne.symm hk]
      · simp
    · intro k _ hk; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [hk]
    · simp
  have := congrFun (congrFun hblk (fun _ ↦ false)) (fun _ ↦ false)
  simp only [topLeftBlock_apply] at this
  rw [this, hU.2, hadamardTensor_sandwich_diagonal]

end Papers.arxiv_2407_11744
