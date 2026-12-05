module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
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
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Block Encoding Primitives (Appendix A of arXiv:2412.18309)

Formalizes Definition 1 (`def: blockencode`), Equation (`eqn: action`), and the block-encoding
composition lemmas from Appendix A of Nhat A. Nghiem, "Simple Quantum Gradient Descent Without
Coherent Oracle Access" (`arXiv:2412.18309`, `main.tex:728-807`):

- `topLeftBlock`, `IsBlockEncoding`, `IsExactBlockEncoding`: Definition 1 (`def: blockencode`)
  under Mathlib's `ℓ²` operator norm (`Matrix.Norms.L2Operator`).
- `exactBlockEncoding_self`, `IsBlockEncoding.padAncilla`,
  `exactBlockEncoding_pauliZ_kronecker_one`, `blockEncoding_action_orthogonal_garbage`:
  corollaries of Definition 1 and Equation (`eqn: action`).
- `densityMatrixBlockEncoding` and `lemma_improveddme`: exact block encoding of a density matrix
  `ρ = Tr_A |Φ⟩⟨Φ|` (`lemma: improveddme`, Gilyén et al. 2019 Lemma 45).
- `prodBlockEncoding`, `lemma_product_exact`, `lemma_product_approx`: block encoding of matrix
  products (`lemma: product`, Gilyén et al. 2019 Lemma 53).
- `tensorProdBlockEncoding`, `piTensorProdBlockEncoding`, `lemma_tensorproduct`: block encoding
  of tensor products (`lemma: tensorproduct`, Camps–Van Beeumen 2020).
- `ryGate`, `scaleBlockEncoding`, `lemma_scale_exact`, `lemma_scale_approx`: scaling a block
  encoding by `1/p` or any real factor `c ∈ [-1, 1]` (`lemma: scale`).
- `dftMatrix`, `lcuBlockEncoding`, `lemma_sumencoding_exact`, `lemma_sumencoding_approx`: linear
  combination of unitaries (`lemma: sumencoding`, Childs–Wiebe 2012 / Gilyén et al. 2019 Lemma 52).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_18309

open Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

section Core

variable {α β ι : Type*}

/-- The all-zeros computational basis state `|0^a⟩` on `a` ancilla qubits. -/
@[expose] def qubitZero (a : ℕ) : Fin a → Bool := fun _ ↦ false

theorem qubitZero_apply (a : ℕ) (i : Fin a) : qubitZero a i = false := by rfl

/-- Permutation matrix `P_σ` with `(P_σ)_{i, j} = δ_{i, σ j}`. -/
def permMat [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

@[simp]
theorem permMat_apply [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    permMat σ i j = if i = σ j then 1 else 0 := by rfl

/-- The permutation matrix of any bijection on a finite type is unitary. -/
theorem permMat_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    permMat σ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    permMat_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [eq_comm]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk ((Equiv.eq_symm_apply σ).mpr h.symm)
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Top-left block `⟨z₀| ⊗ I · U · |z₀⟩ ⊗ I` extracted from a bipartite matrix `U`. -/
def topLeftBlock (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) : Matrix ι ι ℂ :=
  U.submatrix (fun i ↦ (z₀, i)) (fun j ↦ (z₀, j))

@[simp]
theorem topLeftBlock_apply (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) (i j : ι) :
    topLeftBlock z₀ U i j = U (z₀, i) (z₀, j) := by rfl

@[simp]
theorem topLeftBlock_one [DecidableEq α] [DecidableEq ι] (z₀ : α) :
    topLeftBlock z₀ (1 : Matrix (α × ι) (α × ι) ℂ) = 1 := by
  ext i j
  simp [topLeftBlock_apply, Matrix.one_apply]

@[simp]
theorem topLeftBlock_conjTranspose (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock z₀ Uᴴ = (topLeftBlock z₀ U)ᴴ := by
  ext i j
  simp [topLeftBlock_apply, Matrix.conjTranspose_apply]

@[simp]
theorem topLeftBlock_add (z₀ : α) (U V : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock z₀ (U + V) = topLeftBlock z₀ U + topLeftBlock z₀ V := by
  ext i j
  simp [topLeftBlock_apply]

@[simp]
theorem topLeftBlock_smul (z₀ : α) (c : ℂ) (U : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock z₀ (c • U) = c • topLeftBlock z₀ U := by
  ext i j
  simp [topLeftBlock_apply]

@[simp]
theorem topLeftBlock_kronecker (z₀ : α) (A : Matrix α α ℂ) (B : Matrix ι ι ℂ) :
    topLeftBlock z₀ (A ⊗ₖ B) = A z₀ z₀ • B := by
  ext i j
  simp [topLeftBlock_apply, Matrix.kroneckerMap_apply]

/-- A unitary matrix `U` has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_unitary_le_one [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact le_of_eq ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v)

/-- Left multiplication by a unitary preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_mul [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖U * A‖ = ‖A‖ := by
  apply le_antisymm
  · exact (Matrix.l2_opNorm_mul U A).trans
      (mul_le_of_le_one_left (norm_nonneg A) (l2_opNorm_unitary_le_one hU))
  · have hUinv : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    calc ‖A‖ = ‖Uᴴ * (U * A)‖ := by rw [← Matrix.mul_assoc, hUinv, Matrix.one_mul]
      _ ≤ ‖Uᴴ‖ * ‖U * A‖ := Matrix.l2_opNorm_mul Uᴴ (U * A)
      _ = ‖U‖ * ‖U * A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 * ‖U * A‖ := mul_le_mul_of_nonneg_right (l2_opNorm_unitary_le_one hU) (norm_nonneg _)
      _ = ‖U * A‖ := one_mul _

/-- Right multiplication by a unitary preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_unitary [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ‖A * U‖ = ‖A‖ := by
  have hUs : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  rw [← Matrix.l2_opNorm_conjTranspose (A * U), Matrix.conjTranspose_mul,
    l2_opNorm_unitary_mul hUs, Matrix.l2_opNorm_conjTranspose]

/-- Extracting the top-left block cannot increase the `ℓ²` operator norm. -/
theorem l2_opNorm_topLeftBlock_le [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) :
    ‖topLeftBlock z₀ U‖ ≤ ‖U‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ (α × ι) := prodState (ket z₀) v
  have hw : ‖w‖ = ‖v‖ := by
    simp [w, norm_prodState, norm_ket]
  have hbound : ‖Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) U w‖ ≤
      ‖Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) U‖ * ‖v‖ := by
    simpa [hw] using (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) U).le_opNorm w
  have hproj : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (topLeftBlock z₀ U) v‖ ≤
      ‖Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) U w‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (topLeftBlock z₀ U) v‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) U w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsub : ∀ i : ι,
          ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (topLeftBlock z₀ U) v).ofLp i‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) U w).ofLp (z₀, i)‖ ^ 2 := by
        intro i
        congr 2
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, topLeftBlock_apply, w]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single z₀]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [prodState_apply, ket_apply]
        · intro a _ ha
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [prodState_apply, ket_apply, ha]
        · intro hmem
          exact (hmem (Finset.mem_univ z₀)).elim
      simp_rw [hsub]
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun a : α ↦ ∑ i : ι,
        ‖(Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) U w).ofLp (a, i)‖ ^ 2)
        (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ z₀)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact hproj.trans hbound

/-- The top-left block of a unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_topLeftBlock_le_one [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (z₀ : α) {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ unitaryGroup (α × ι) ℂ) :
    ‖topLeftBlock z₀ U‖ ≤ 1 :=
  (l2_opNorm_topLeftBlock_le z₀ U).trans (l2_opNorm_unitary_le_one hU)

/-- An `(s, ε)`-block encoding of `A` with ancilla index type `α` and zero ancilla `z₀`
(Definition 1 `def: blockencode`, `main.tex:732-748`, and Definition 43 of Gilyén et al. 2019). -/
structure IsBlockEncoding [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (z₀ : α) (s ε : ℝ) (A : Matrix ι ι ℂ) (U : Matrix (α × ι) (α × ι) ℂ) : Prop where
  /-- The block-encoding matrix `U` is unitary. -/
  unitary : U ∈ unitaryGroup (α × ι) ℂ
  /-- The scaled top-left block approximates `A` within `ε` in `ℓ²` operator norm. -/
  approx : ‖A - (s : ℂ) • topLeftBlock z₀ U‖ ≤ ε

/-- An exact `(1, 0)`-block encoding of `A` with ancilla zero state `z₀`
(Definition 1 `def: blockencode`, `main.tex:732-744`). -/
structure IsExactBlockEncoding [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (z₀ : α) (A : Matrix ι ι ℂ) (U : Matrix (α × ι) (α × ι) ℂ) : Prop where
  /-- The block-encoding matrix `U` is unitary. -/
  unitary : U ∈ unitaryGroup (α × ι) ℂ
  /-- The top-left block equals `A` identically. -/
  block_eq : topLeftBlock z₀ U = A

/-- Every exact block encoding is a `(1, ε)`-block encoding for any `ε ≥ 0`. -/
theorem IsExactBlockEncoding.toIsBlockEncoding [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (h : IsExactBlockEncoding z₀ A U) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBlockEncoding z₀ 1 ε A U where
  unitary := h.unitary
  approx := by simpa [h.block_eq] using hε

/-- A `(1, 0)`-block encoding is equivalent to an exact block encoding. -/
theorem isBlockEncoding_one_zero_iff [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (z₀ : α) (A : Matrix ι ι ℂ) (U : Matrix (α × ι) (α × ι) ℂ) :
    IsBlockEncoding z₀ 1 0 A U ↔ IsExactBlockEncoding z₀ A U where
  mp h :=
    { unitary := h.unitary
      block_eq := by
        have h0 : ‖A - topLeftBlock z₀ U‖ = 0 :=
          le_antisymm (by simpa using h.approx) (norm_nonneg _)
        exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm }
  mpr h := h.toIsBlockEncoding le_rfl

/-- An `(s, ε)`-block encoding is also an `(s, ε')`-block encoding for any `ε ≤ ε'`. -/
theorem IsBlockEncoding.mono_eps [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {z₀ : α} {s ε ε' : ℝ} {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (h : IsBlockEncoding z₀ s ε A U) (hε : ε ≤ ε') :
    IsBlockEncoding z₀ s ε' A U where
  unitary := h.unitary
  approx := h.approx.trans hε

/-- Any exact block-encoded matrix is a contraction (`‖A‖ ≤ 1`). -/
theorem IsExactBlockEncoding.norm_le_one [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {z₀ : α} {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (h : IsExactBlockEncoding z₀ A U) : ‖A‖ ≤ 1 := by
  rw [← h.block_eq]
  exact l2_opNorm_topLeftBlock_le_one z₀ h.unitary

/-- Submatrix reindexing by a bijection preserves unitarity. -/
theorem submatrix_equiv_mem_unitaryGroup {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (e : γ ≃ δ) {M : Matrix δ δ ℂ} (hM : M ∈ unitaryGroup δ ℂ) :
    M.submatrix e e ∈ unitaryGroup γ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hM' := Matrix.mem_unitaryGroup_iff.mp hM
  ext p q
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.one_apply]
  rw [Equiv.sum_comp e (fun x ↦ M (e p) x * star (M (e q) x))]
  have hentry := congr_fun (congr_fun hM' (e p)) (e q)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] at hentry
  rw [hentry]
  simp [e.injective.eq_iff]

/-- Reindexing the ancilla register by an equivalence preserves block encoding. -/
def reindexAncilla (e : α ≃ β) (U : Matrix (α × ι) (α × ι) ℂ) : Matrix (β × ι) (β × ι) ℂ :=
  U.submatrix (Equiv.prodCongr e.symm (Equiv.refl ι)) (Equiv.prodCongr e.symm (Equiv.refl ι))

/-- Reindexing an ancilla register preserves unitarity. -/
theorem reindexAncilla_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (e : α ≃ β) {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : U ∈ unitaryGroup (α × ι) ℂ) :
    reindexAncilla e U ∈ unitaryGroup (β × ι) ℂ :=
  submatrix_equiv_mem_unitaryGroup (Equiv.prodCongr e.symm (Equiv.refl ι)) hU

@[simp]
theorem topLeftBlock_reindexAncilla (e : α ≃ β) (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock (e z₀) (reindexAncilla e U) = topLeftBlock z₀ U := by
  ext i j
  simp [topLeftBlock_apply, reindexAncilla]

/-- Reindexing the ancilla register preserves `(s, ε)`-block encodings. -/
theorem IsBlockEncoding.reindexAncilla [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (e : α ≃ β) {z₀ : α} {s ε : ℝ} {A : Matrix ι ι ℂ}
    {U : Matrix (α × ι) (α × ι) ℂ} (h : IsBlockEncoding z₀ s ε A U) :
    IsBlockEncoding (e z₀) s ε A (Papers.arxiv_2412_18309.reindexAncilla e U) where
  unitary := reindexAncilla_mem_unitaryGroup e h.unitary
  approx := by simpa using h.approx

/-- Reindexing the ancilla register preserves exact block encodings. -/
theorem IsExactBlockEncoding.reindexAncilla [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (e : α ≃ β) {z₀ : α} {A : Matrix ι ι ℂ}
    {U : Matrix (α × ι) (α × ι) ℂ} (h : IsExactBlockEncoding z₀ A U) :
    IsExactBlockEncoding (e z₀) A (Papers.arxiv_2412_18309.reindexAncilla e U) where
  unitary := reindexAncilla_mem_unitaryGroup e h.unitary
  block_eq := by simpa using h.block_eq

/-- Conjugate transpose distributes over Kronecker product. -/
theorem kronecker_conjTranspose (A : Matrix α α ℂ) (B : Matrix ι ι ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext p q
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

/-- Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {U : Matrix α α ℂ} {V : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup α ℂ) (hV : V ∈ unitaryGroup ι ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU' := Matrix.mem_unitaryGroup_iff.mp hU
  have hV' := Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.star_eq_conjTranspose, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hU', hV',
    Matrix.one_kronecker_one]

/-- Natural corollary 1 (`main.tex:750`): any unitary matrix exact-block-encodes itself. -/
theorem exactBlockEncoding_self [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsExactBlockEncoding () U ((1 : Matrix Unit Unit ℂ) ⊗ₖ U) where
  unitary := kronecker_mem_unitaryGroup (one_mem _) hU
  block_eq := by simp

/-- Natural corollary 2 (`main.tex:750`): padding a block encoding with an extra ancilla `β`
via `I_β ⊗ U` preserves the block encoding. -/
def padAncilla (β : Type*) [DecidableEq β] (U : Matrix (α × ι) (α × ι) ℂ) :
    Matrix ((β × α) × ι) ((β × α) × ι) ℂ :=
  ((1 : Matrix β β ℂ) ⊗ₖ U).submatrix (Equiv.prodAssoc β α ι) (Equiv.prodAssoc β α ι)

theorem padAncilla_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : U ∈ unitaryGroup (α × ι) ℂ) :
    padAncilla β U ∈ unitaryGroup ((β × α) × ι) ℂ :=
  submatrix_equiv_mem_unitaryGroup (Equiv.prodAssoc β α ι)
    (kronecker_mem_unitaryGroup (one_mem _) hU)

@[simp]
theorem topLeftBlock_padAncilla [DecidableEq β] (w₀ : β) (z₀ : α)
    (U : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock (w₀, z₀) (padAncilla β U) = topLeftBlock z₀ U := by
  ext i j
  simp [topLeftBlock_apply, padAncilla, Matrix.kroneckerMap_apply]

/-- Padding a block encoding with an unused ancilla register preserves `(s, ε)`-block encodings. -/
theorem IsBlockEncoding.padAncilla [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (w₀ : β) {z₀ : α} {s ε : ℝ} {A : Matrix ι ι ℂ}
    {U : Matrix (α × ι) (α × ι) ℂ} (h : IsBlockEncoding z₀ s ε A U) :
    IsBlockEncoding (w₀, z₀) s ε A (Papers.arxiv_2412_18309.padAncilla β U) where
  unitary := padAncilla_mem_unitaryGroup h.unitary
  approx := by simpa using h.approx

/-- Natural corollary 3 (`main.tex:750`): `σ_z ⊗ I` exact-block-encodes `I` with 1 ancilla qubit. -/
theorem exactBlockEncoding_pauliZ_kronecker_one [Fintype ι] [DecidableEq ι] :
    IsExactBlockEncoding false (1 : Matrix ι ι ℂ) (pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) where
  unitary := kronecker_mem_unitaryGroup pauliZ_mem_unitaryGroup (one_mem _)
  block_eq := by simp [pauliZ_apply]

/-- Equation (`eqn: action`, `main.tex:753`): applying an exact block encoding `U` of `A` to
`|z₀⟩ ⊗ |φ⟩` produces `|z₀⟩ ⊗ A|φ⟩ + |Garbage⟩`, where `|Garbage⟩` is orthogonal to every
state `|z₀⟩ ⊗ |ψ⟩` in the ancilla-zero subspace. -/
theorem blockEncoding_action_orthogonal_garbage [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (h : IsExactBlockEncoding z₀ A U) (φ : EuclideanSpace ℂ ι) :
    ∃ garbage : EuclideanSpace ℂ (α × ι),
      unitaryEquiv ⟨U, h.unitary⟩ (prodState (ket z₀) φ) =
        prodState (ket z₀) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A φ) + garbage ∧
      (∀ ψ : EuclideanSpace ℂ ι, inner ℂ (prodState (ket z₀) ψ) garbage = 0) := by
  let out : EuclideanSpace ℂ (α × ι) := unitaryEquiv ⟨U, h.unitary⟩ (prodState (ket z₀) φ)
  let sig : EuclideanSpace ℂ (α × ι) :=
    prodState (ket z₀) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A φ)
  refine ⟨out - sig, (add_sub_cancel sig out).symm, fun ψ ↦ ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z₀]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hout : out.ofLp (z₀, i) = sig.ofLp (z₀, i) := by
      simp only [out, sig, unitaryEquiv_apply, prodState_apply, ket_apply, ite_true, one_mul,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single z₀]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hentry : U (z₀, i) (z₀, j) = A i j := by
          have := congr_fun (congr_fun h.block_eq i) j
          simpa [topLeftBlock_apply] using this
        simp [hentry]
      · intro a _ ha
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [ha]
      · intro hmem
        exact (hmem (Finset.mem_univ z₀)).elim
    simp [hout]
  · intro a _ ha
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [prodState_apply, ket_apply, ha]
  · intro hmem
    exact (hmem (Finset.mem_univ z₀)).elim

end Core

section DensityMatrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The permutation swapping the two `β`-registers in `(α × β) × β`. -/
def swapRightPerm (α β : Type*) : Equiv.Perm ((α × β) × β) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit block-encoding unitary for `ρ = Tr_A |Φ⟩⟨Φ|` from a state-preparation unitary `U`
satisfying `|Φ⟩ = U(|zA⟩ ⊗ |zB⟩)` (`lemma: improveddme`, Gilyén et al. 2019 Lemma 45).
Uses `U`, `Uᴴ`, and one `SWAP` on the two copies of `β`. -/
def densityMatrixBlockEncoding (U : Matrix (α × β) (α × β) ℂ) :
    Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * permMat (swapRightPerm α β) * (U ⊗ₖ (1 : Matrix β β ℂ))

theorem densityMatrixBlockEncoding_mem_unitaryGroup {U : Matrix (α × β) (α × β) ℂ}
    (hU : U ∈ unitaryGroup (α × β) ℂ) :
    densityMatrixBlockEncoding U ∈ unitaryGroup ((α × β) × β) ℂ := by
  have h1 : Uᴴ ⊗ₖ (1 : Matrix β β ℂ) ∈ unitaryGroup ((α × β) × β) ℂ :=
    kronecker_mem_unitaryGroup (Unitary.star_mem hU) (one_mem _)
  have h2 : permMat (swapRightPerm α β) ∈ unitaryGroup ((α × β) × β) ℂ :=
    permMat_mem_unitaryGroup (swapRightPerm α β)
  have h3 : U ⊗ₖ (1 : Matrix β β ℂ) ∈ unitaryGroup ((α × β) × β) ℂ :=
    kronecker_mem_unitaryGroup hU (one_mem _)
  exact mul_mem (mul_mem h1 h2) h3

/-- Lemma (`lemma: improveddme`, `main.tex:758-761`, Gilyén et al. 2019 Lemma 45):
given a unitary `U` preparing `|Φ⟩ = U(|zA⟩ ⊗ |zB⟩)`, `densityMatrixBlockEncoding U` is an exact
block encoding of the reduced density matrix `ρ = Tr_A |Φ⟩⟨Φ|` using `U` and `Uᴴ` once each. -/
theorem lemma_improveddme {U : Matrix (α × β) (α × β) ℂ} (hU : U ∈ unitaryGroup (α × β) ℂ)
    (zA : α) (zB : β) :
    IsExactBlockEncoding (zA, zB)
      (partialTraceLeft (pureState (Matrix.toEuclideanCLM (n := α × β) (𝕜 := ℂ) U (ket (zA, zB)))))
      (densityMatrixBlockEncoding U) where
  unitary := densityMatrixBlockEncoding_mem_unitaryGroup hU
  block_eq := by
    ext i j
    simp only [topLeftBlock_apply, densityMatrixBlockEncoding, partialTraceLeft_apply,
      pureState_apply, toEuclideanCLM_ket, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      permMat_apply, swapRightPerm, Equiv.coe_fn_mk]
    calc
      ∑ x : (α × β) × β,
          (∑ y : (α × β) × β,
            star (U y.1 (zA, zB)) * (if i = y.2 then 1 else 0) *
              if y = ((x.1.1, x.2), x.1.2) then 1 else 0) *
          (U x.1 (zA, zB) * if x.2 = j then 1 else 0)
        = ∑ x : (α × β) × β,
            (star (U (x.1.1, x.2) (zA, zB)) * (if i = x.1.2 then 1 else 0)) *
            (U x.1 (zA, zB) * if x.2 = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single ((x.1.1, x.2), x.1.2)]
          · simp
          · intro y _ hy
            simp [hy]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
      _ = ∑ a : α, ∑ b₁ : β, ∑ b₂ : β,
            (star (U (a, b₂) (zA, zB)) * (if i = b₁ then 1 else 0)) *
            (U (a, b₁) (zA, zB) * if b₂ = j then 1 else 0) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      _ = ∑ a : α, U (a, i) (zA, zB) * star (U (a, j) (zA, zB)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [mul_comm]
            · intro b₂ _ hb₂
              simp [hb₂]
            · intro hmem
              exact (hmem (Finset.mem_univ j)).elim
          · intro b₁ _ hb₁
            refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
            simp [Ne.symm hb₁]
          · intro hmem
            exact (hmem (Finset.mem_univ i)).elim

/-- Pure-state specialization of `lemma_improveddme` (`main.tex:187`): given a state-preparation
unitary `U` preparing `|φ⟩ = U |zB⟩`, there is an exact block encoding of `|φ⟩⟨φ|`. -/
def pureStateBlockEncoding (U : Matrix β β ℂ) : Matrix (β × β) (β × β) ℂ :=
  reindexAncilla (Equiv.punitProd β) (densityMatrixBlockEncoding ((1 : Matrix Unit Unit ℂ) ⊗ₖ U))

theorem pureStateBlockEncoding_exact {U : Matrix β β ℂ} (hU : U ∈ unitaryGroup β ℂ) (zB : β) :
    IsExactBlockEncoding zB
      (pureState (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) U (ket zB)))
      (pureStateBlockEncoding U) := by
  have h1 : (1 : Matrix Unit Unit ℂ) ⊗ₖ U ∈ unitaryGroup (Unit × β) ℂ :=
    kronecker_mem_unitaryGroup (one_mem _) hU
  have hmain := (lemma_improveddme h1 () zB).reindexAncilla (Equiv.punitProd β)
  have hmat :
      partialTraceLeft (pureState (Matrix.toEuclideanCLM (n := Unit × β) (𝕜 := ℂ)
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ U) (ket ((), zB)))) =
      pureState (Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) U (ket zB)) := by
    ext i j
    simp [partialTraceLeft_apply, pureState_apply, toEuclideanCLM_ket, Matrix.kroneckerMap_apply]
  simpa [pureStateBlockEncoding, hmat] using hmain

end DensityMatrix

section Product

variable {α₁ α₂ ι : Type*}

/-- Embeds `U₁` acting on `α₁ × ι` into `(α₁ × α₂) × ι` by acting as identity on `α₂`. -/
def embedLeftAncilla [DecidableEq α₂] (U₁ : Matrix (α₁ × ι) (α₁ × ι) ℂ) :
    Matrix ((α₁ × α₂) × ι) ((α₁ × α₂) × ι) ℂ :=
  let e : ((α₁ × α₂) × ι) ≃ (α₂ × (α₁ × ι)) :=
    { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
      invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ((1 : Matrix α₂ α₂ ℂ) ⊗ₖ U₁).submatrix e e

/-- Embeds `U₂` acting on `α₂ × ι` into `(α₁ × α₂) × ι` by acting as identity on `α₁`. -/
def embedRightAncilla [DecidableEq α₁] (U₂ : Matrix (α₂ × ι) (α₂ × ι) ℂ) :
    Matrix ((α₁ × α₂) × ι) ((α₁ × α₂) × ι) ℂ :=
  padAncilla α₁ U₂

/-- Block encoding of `A₁ * A₂` from block encodings `U₁` of `A₁` and `U₂` of `A₂`
(`lemma: product`, `main.tex:773-776`, Gilyén et al. 2019 Lemma 53). Uses `U₁` and `U₂` once. -/
def prodBlockEncoding [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype ι]
    (U₁ : Matrix (α₁ × ι) (α₁ × ι) ℂ) (U₂ : Matrix (α₂ × ι) (α₂ × ι) ℂ) :
    Matrix ((α₁ × α₂) × ι) ((α₁ × α₂) × ι) ℂ :=
  embedLeftAncilla U₁ * embedRightAncilla U₂

theorem prodBlockEncoding_mem_unitaryGroup [Fintype α₁] [DecidableEq α₁] [Fintype α₂]
    [DecidableEq α₂] [Fintype ι] [DecidableEq ι] {U₁ : Matrix (α₁ × ι) (α₁ × ι) ℂ}
    {U₂ : Matrix (α₂ × ι) (α₂ × ι) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (α₁ × ι) ℂ) (hU₂ : U₂ ∈ unitaryGroup (α₂ × ι) ℂ) :
    prodBlockEncoding U₁ U₂ ∈ unitaryGroup ((α₁ × α₂) × ι) ℂ := by
  refine mul_mem ?_ (padAncilla_mem_unitaryGroup hU₂)
  let e : ((α₁ × α₂) × ι) ≃ (α₂ × (α₁ × ι)) :=
    { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
      invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact submatrix_equiv_mem_unitaryGroup e (kronecker_mem_unitaryGroup (one_mem _) hU₁)

@[simp]
theorem topLeftBlock_prodBlockEncoding [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype ι] (z₁ : α₁) (z₂ : α₂)
    (U₁ : Matrix (α₁ × ι) (α₁ × ι) ℂ) (U₂ : Matrix (α₂ × ι) (α₂ × ι) ℂ) :
    topLeftBlock (z₁, z₂) (prodBlockEncoding U₁ U₂) =
      topLeftBlock z₁ U₁ * topLeftBlock z₂ U₂ := by
  ext i j
  simp only [topLeftBlock_apply, prodBlockEncoding, embedLeftAncilla, embedRightAncilla,
    padAncilla, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z₁]
  · rw [Finset.sum_eq_single z₂]
    · simp
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Ne.symm ha₂]
    · intro hmem
      exact (hmem (Finset.mem_univ z₂)).elim
  · intro a₁ _ ha₁
    refine Finset.sum_eq_zero fun a₂ _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [ha₁]
  · intro hmem
    exact (hmem (Finset.mem_univ z₁)).elim

/-- Lemma (`lemma: product`, `main.tex:773-776`, exact case): `prodBlockEncoding U₁ U₂` is an exact
block encoding of `A₁ * A₂`. -/
theorem lemma_product_exact [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype ι] [DecidableEq ι] {z₁ : α₁} {z₂ : α₂} {A₁ A₂ : Matrix ι ι ℂ}
    {U₁ : Matrix (α₁ × ι) (α₁ × ι) ℂ} {U₂ : Matrix (α₂ × ι) (α₂ × ι) ℂ}
    (h₁ : IsExactBlockEncoding z₁ A₁ U₁) (h₂ : IsExactBlockEncoding z₂ A₂ U₂) :
    IsExactBlockEncoding (z₁, z₂) (A₁ * A₂) (prodBlockEncoding U₁ U₂) where
  unitary := prodBlockEncoding_mem_unitaryGroup h₁.unitary h₂.unitary
  block_eq := by simp [h₁.block_eq, h₂.block_eq]

/-- Lemma (`lemma: product`, `main.tex:773-776`, approximate case): error propagation for
block-encoded matrix multiplication. -/
theorem lemma_product_approx [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype ι] [DecidableEq ι] {z₁ : α₁} {z₂ : α₂} {s₁ s₂ ε₁ ε₂ : ℝ} {A₁ A₂ : Matrix ι ι ℂ}
    {U₁ : Matrix (α₁ × ι) (α₁ × ι) ℂ} {U₂ : Matrix (α₂ × ι) (α₂ × ι) ℂ}
    (h₁ : IsBlockEncoding z₁ s₁ ε₁ A₁ U₁) (h₂ : IsBlockEncoding z₂ s₂ ε₂ A₂ U₂)
    (hs₁ : 0 ≤ s₁) :
    IsBlockEncoding (z₁, z₂) (s₁ * s₂) (ε₁ * ‖A₂‖ + s₁ * ε₂) (A₁ * A₂)
      (prodBlockEncoding U₁ U₂) where
  unitary := prodBlockEncoding_mem_unitaryGroup h₁.unitary h₂.unitary
  approx := by
    rw [topLeftBlock_prodBlockEncoding]
    have hsplit :
        A₁ * A₂ - ((s₁ * s₂ : ℝ) : ℂ) • (topLeftBlock z₁ U₁ * topLeftBlock z₂ U₂) =
        (A₁ - (s₁ : ℂ) • topLeftBlock z₁ U₁) * A₂ +
          ((s₁ : ℂ) • topLeftBlock z₁ U₁) * (A₂ - (s₂ : ℂ) • topLeftBlock z₂ U₂) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul, Complex.ofReal_mul]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit]
    calc
      ‖(A₁ - (s₁ : ℂ) • topLeftBlock z₁ U₁) * A₂ +
          ((s₁ : ℂ) • topLeftBlock z₁ U₁) * (A₂ - (s₂ : ℂ) • topLeftBlock z₂ U₂)‖
        ≤ ‖(A₁ - (s₁ : ℂ) • topLeftBlock z₁ U₁) * A₂‖ +
            ‖((s₁ : ℂ) • topLeftBlock z₁ U₁) * (A₂ - (s₂ : ℂ) • topLeftBlock z₂ U₂)‖ :=
          norm_add_le _ _
      _ ≤ ‖A₁ - (s₁ : ℂ) • topLeftBlock z₁ U₁‖ * ‖A₂‖ +
            ‖(s₁ : ℂ) • topLeftBlock z₁ U₁‖ * ‖A₂ - (s₂ : ℂ) • topLeftBlock z₂ U₂‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ ε₁ * ‖A₂‖ + s₁ * ε₂ := by
          have hb₁ : ‖(s₁ : ℂ) • topLeftBlock z₁ U₁‖ ≤ s₁ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₁]
            exact mul_le_of_le_one_right hs₁ (l2_opNorm_topLeftBlock_le_one z₁ h₁.unitary)
          gcongr
          · exact h₁.approx
          · exact h₂.approx

/-- Conjugating a block-encoded matrix by a unitary `V` preserves unitarity and conjugates the
encoded top-left block without adding ancillas. -/
def conjBlockEncoding [Fintype α₁] [DecidableEq α₁] [Fintype ι]
    (V : Matrix ι ι ℂ) (U : Matrix (α₁ × ι) (α₁ × ι) ℂ) :
    Matrix (α₁ × ι) (α₁ × ι) ℂ :=
  ((1 : Matrix α₁ α₁ ℂ) ⊗ₖ V) * U * ((1 : Matrix α₁ α₁ ℂ) ⊗ₖ Vᴴ)

theorem conjBlockEncoding_mem_unitaryGroup [Fintype α₁] [DecidableEq α₁] [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℂ} {U : Matrix (α₁ × ι) (α₁ × ι) ℂ}
    (hV : V ∈ unitaryGroup ι ℂ) (hU : U ∈ unitaryGroup (α₁ × ι) ℂ) :
    conjBlockEncoding V U ∈ unitaryGroup (α₁ × ι) ℂ :=
  mul_mem (mul_mem (kronecker_mem_unitaryGroup (one_mem _) hV) hU)
    (kronecker_mem_unitaryGroup (one_mem _) (Unitary.star_mem hV))

@[simp]
theorem topLeftBlock_conjBlockEncoding [Fintype α₁] [DecidableEq α₁] [Fintype ι]
    (z₁ : α₁) (V : Matrix ι ι ℂ) (U : Matrix (α₁ × ι) (α₁ × ι) ℂ) :
    topLeftBlock z₁ (conjBlockEncoding V U) = V * topLeftBlock z₁ U * Vᴴ := by
  ext i j
  simp only [topLeftBlock_apply, conjBlockEncoding, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z₁]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z₁]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm ha]
    · intro hmem
      exact (hmem (Finset.mem_univ z₁)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [ha]
  · intro hmem
    exact (hmem (Finset.mem_univ z₁)).elim

theorem IsExactBlockEncoding.conj [Fintype α₁] [DecidableEq α₁] [Fintype ι] [DecidableEq ι]
    {z₁ : α₁} {A V : Matrix ι ι ℂ} {U : Matrix (α₁ × ι) (α₁ × ι) ℂ}
    (hV : V ∈ unitaryGroup ι ℂ) (h : IsExactBlockEncoding z₁ A U) :
    IsExactBlockEncoding z₁ (V * A * Vᴴ) (conjBlockEncoding V U) where
  unitary := conjBlockEncoding_mem_unitaryGroup hV h.unitary
  block_eq := by simp [h.block_eq]

theorem IsBlockEncoding.conj [Fintype α₁] [DecidableEq α₁] [Fintype ι] [DecidableEq ι]
    {z₁ : α₁} {s ε : ℝ} {A V : Matrix ι ι ℂ} {U : Matrix (α₁ × ι) (α₁ × ι) ℂ}
    (hV : V ∈ unitaryGroup ι ℂ) (h : IsBlockEncoding z₁ s ε A U) :
    IsBlockEncoding z₁ s ε (V * A * Vᴴ) (conjBlockEncoding V U) where
  unitary := conjBlockEncoding_mem_unitaryGroup hV h.unitary
  approx := by
    rw [topLeftBlock_conjBlockEncoding]
    have hEq : V * A * Vᴴ - (s : ℂ) • (V * topLeftBlock z₁ U * Vᴴ) =
        V * (A - (s : ℂ) • topLeftBlock z₁ U) * Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hVs : Vᴴ ∈ unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem hV
    rw [hEq, l2_opNorm_mul_unitary _ hVs, l2_opNorm_unitary_mul hV]
    exact h.approx

end Product

section TensorProduct

variable {α₁ α₂ ι₁ ι₂ : Type*}

/-- Coordinate rearrangement `((α₁ × α₂) × (ι₁ × ι₂)) ≃ ((α₁ × ι₁) × (α₂ × ι₂))` realizing the
SWAP network in `lemma: tensorproduct` (`main.tex:778-783`). -/
def tensorSwapEquiv (α₁ α₂ ι₁ ι₂ : Type*) :
    ((α₁ × α₂) × (ι₁ × ι₂)) ≃ ((α₁ × ι₁) × (α₂ × ι₂)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary block encoding of `M₁ ⊗ₖ M₂` via parallel application of `U₁`, `U₂` and coordinate
SWAPs (`lemma: tensorproduct`, Camps–Van Beeumen 2020). -/
def tensorProdBlockEncoding (U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ)
    (U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ) :
    Matrix ((α₁ × α₂) × (ι₁ × ι₂)) ((α₁ × α₂) × (ι₁ × ι₂)) ℂ :=
  (U₁ ⊗ₖ U₂).submatrix (tensorSwapEquiv α₁ α₂ ι₁ ι₂) (tensorSwapEquiv α₁ α₂ ι₁ ι₂)

theorem tensorProdBlockEncoding_mem_unitaryGroup [Fintype α₁] [DecidableEq α₁] [Fintype α₂]
    [DecidableEq α₂] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ} {U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (α₁ × ι₁) ℂ) (hU₂ : U₂ ∈ unitaryGroup (α₂ × ι₂) ℂ) :
    tensorProdBlockEncoding U₁ U₂ ∈ unitaryGroup ((α₁ × α₂) × (ι₁ × ι₂)) ℂ :=
  submatrix_equiv_mem_unitaryGroup (tensorSwapEquiv α₁ α₂ ι₁ ι₂)
    (kronecker_mem_unitaryGroup hU₁ hU₂)

@[simp]
theorem topLeftBlock_tensorProdBlockEncoding (z₁ : α₁) (z₂ : α₂)
    (U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ) (U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ) :
    topLeftBlock (z₁, z₂) (tensorProdBlockEncoding U₁ U₂) =
      topLeftBlock z₁ U₁ ⊗ₖ topLeftBlock z₂ U₂ := by
  ext i j
  simp [topLeftBlock_apply, tensorProdBlockEncoding, tensorSwapEquiv, Matrix.kroneckerMap_apply]

/-- Binary case of `lemma: tensorproduct` (`main.tex:778-783`). -/
theorem lemma_tensorproduct_two [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {z₁ : α₁} {z₂ : α₂} {M₁ : Matrix ι₁ ι₁ ℂ} {M₂ : Matrix ι₂ ι₂ ℂ}
    {U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ} {U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ}
    (h₁ : IsExactBlockEncoding z₁ M₁ U₁) (h₂ : IsExactBlockEncoding z₂ M₂ U₂) :
    IsExactBlockEncoding (z₁, z₂) (M₁ ⊗ₖ M₂) (tensorProdBlockEncoding U₁ U₂) where
  unitary := tensorProdBlockEncoding_mem_unitaryGroup h₁.unitary h₂.unitary
  block_eq := by simp [h₁.block_eq, h₂.block_eq]

/-- Multi-factor Kronecker product of matrices over a finite index type `κ`. -/
def piKronecker {κ : Type*} [Fintype κ] {γ : κ → Type*}
    (M : ∀ k, Matrix (γ k) (γ k) ℂ) : Matrix (∀ k, γ k) (∀ k, γ k) ℂ :=
  Matrix.of fun r c ↦ ∏ k, M k (r k) (c k)

@[simp]
theorem piKronecker_apply {κ : Type*} [Fintype κ] {γ : κ → Type*}
    (M : ∀ k, Matrix (γ k) (γ k) ℂ) (r c : ∀ k, γ k) :
    piKronecker M r c = ∏ k, M k (r k) (c k) := by rfl

theorem piKronecker_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {γ : κ → Type*} [∀ k, Fintype (γ k)] [∀ k, DecidableEq (γ k)]
    {U : ∀ k, Matrix (γ k) (γ k) ℂ} (hU : ∀ k, U k ∈ unitaryGroup (γ k) ℂ) :
    piKronecker U ∈ unitaryGroup (∀ k, γ k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext r c
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    piKronecker, Matrix.of_apply, Matrix.one_apply]
  calc
    ∑ x : ∀ k, γ k, (∏ k, U k (r k) (x k)) * star (∏ k, U k (c k) (x k))
      = ∑ x : ∀ k, γ k, ∏ k, (U k (r k) (x k) * star (U k (c k) (x k))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [star_prod, ← Finset.prod_mul_distrib]
    _ = ∏ k, ∑ y : γ k, U k (r k) y * star (U k (c k) y) :=
        (Fintype.prod_sum fun k y ↦ U k (r k) y * star (U k (c k) y)).symm
    _ = ∏ k, (if r k = c k then (1 : ℂ) else 0) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp (hU k)) (r k)) (c k)
        simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] using hk
    _ = if r = c then 1 else 0 := by
        by_cases hrc : r = c
        · subst hrc
          simp
        · simp only [hrc, ite_false]
          have ⟨k, hk⟩ : ∃ k, r k ≠ c k := by
            by_contra hall
            push Not at hall
            exact hrc (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Multi-factor block encoding of `⨂_{i=1}^m M_i` using parallel single uses of `{U_i}`
and coordinate rearrangement (`lemma: tensorproduct`, `main.tex:778-783`). -/
def piTensorProdBlockEncoding {κ : Type*} [Fintype κ] {αs ιs : κ → Type*}
    (U : ∀ k, Matrix (αs k × ιs k) (αs k × ιs k) ℂ) :
    Matrix ((∀ k, αs k) × (∀ k, ιs k)) ((∀ k, αs k) × (∀ k, ιs k)) ℂ :=
  let e : ((∀ k, αs k) × (∀ k, ιs k)) ≃ (∀ k, αs k × ιs k) :=
    { toFun := fun p k ↦ (p.1 k, p.2 k)
      invFun := fun q ↦ (fun k ↦ (q k).1, fun k ↦ (q k).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (piKronecker U).submatrix e e

/-- Lemma (`lemma: tensorproduct`, `main.tex:778-783`, Camps–Van Beeumen 2020):
parallel block encoding of an `m`-fold tensor product `⨂_{k} M_k`. -/
theorem lemma_tensorproduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {αs ιs : κ → Type*} [∀ k, Fintype (αs k)] [∀ k, DecidableEq (αs k)]
    [∀ k, Fintype (ιs k)] [∀ k, DecidableEq (ιs k)]
    (z : ∀ k, αs k) (M : ∀ k, Matrix (ιs k) (ιs k) ℂ)
    (U : ∀ k, Matrix (αs k × ιs k) (αs k × ιs k) ℂ)
    (hU : ∀ k, IsExactBlockEncoding (z k) (M k) (U k)) :
    IsExactBlockEncoding z (piKronecker M) (piTensorProdBlockEncoding U) where
  unitary := by
    let e : ((∀ k, αs k) × (∀ k, ιs k)) ≃ (∀ k, αs k × ιs k) :=
      { toFun := fun p k ↦ (p.1 k, p.2 k)
        invFun := fun q ↦ (fun k ↦ (q k).1, fun k ↦ (q k).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact submatrix_equiv_mem_unitaryGroup e (piKronecker_mem_unitaryGroup fun k ↦ (hU k).unitary)
  block_eq := by
    ext r c
    simp only [topLeftBlock_apply, piTensorProdBlockEncoding, piKronecker, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.coe_fn_mk]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk := congr_fun (congr_fun (hU k).block_eq (r k)) (c k)
    simpa [topLeftBlock_apply] using hk

end TensorProduct

section Scale

variable {α ι : Type*}

/-- Single-qubit `R_Y(θ)` rotation gate (`main.tex:802-805`):
`[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

@[simp]
theorem ryGate_false_false (θ : ℝ) : ryGate θ false false = (Real.cos (θ / 2) : ℂ) := by rfl

theorem ryGate_mem_unitaryGroup (θ : ℝ) : ryGate θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, ryGate, Matrix.of_apply, Matrix.one_apply,
      Complex.star_def, Complex.conj_ofReal, map_neg, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- Block encoding scaled by a real factor `c ∈ [-1, 1]` via `R_Y(2 arccos c) ⊗ U`
(`lemma: scale`, `main.tex:796-807`), adding 1 ancilla qubit and `O(1)` gates. -/
noncomputable def scaleBlockEncoding (c : ℝ) (U : Matrix (α × ι) (α × ι) ℂ) :
    Matrix ((Bool × α) × ι) ((Bool × α) × ι) ℂ :=
  (ryGate (2 * Real.arccos c) ⊗ₖ U).submatrix (Equiv.prodAssoc Bool α ι) (Equiv.prodAssoc Bool α ι)

theorem scaleBlockEncoding_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (c : ℝ) {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ unitaryGroup (α × ι) ℂ) :
    scaleBlockEncoding c U ∈ unitaryGroup ((Bool × α) × ι) ℂ :=
  submatrix_equiv_mem_unitaryGroup (Equiv.prodAssoc Bool α ι)
    (kronecker_mem_unitaryGroup (ryGate_mem_unitaryGroup _) hU)

@[simp]
theorem topLeftBlock_scaleBlockEncoding {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock (false, z₀) (scaleBlockEncoding c U) = (c : ℂ) • topLeftBlock z₀ U := by
  ext i j
  simp only [topLeftBlock_apply, scaleBlockEncoding, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, ryGate_false_false, Matrix.smul_apply,
    smul_eq_mul]
  have hcos : Real.cos (2 * Real.arccos c / 2) = c := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos hc1 hc2]
  rw [hcos]

/-- General scaling lemma for any real factor `c ∈ [-1, 1]` (exact case). -/
theorem lemma_scale_real_exact [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) {z₀ : α}
    {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (h : IsExactBlockEncoding z₀ A U) :
    IsExactBlockEncoding (false, z₀) ((c : ℂ) • A) (scaleBlockEncoding c U) where
  unitary := scaleBlockEncoding_mem_unitaryGroup c h.unitary
  block_eq := by simp [topLeftBlock_scaleBlockEncoding hc1 hc2, h.block_eq]

/-- General scaling lemma for any real factor `c ∈ [-1, 1]` (approximate case). -/
theorem lemma_scale_real_approx [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) {z₀ : α} {s ε : ℝ}
    {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (h : IsBlockEncoding z₀ s ε A U) :
    IsBlockEncoding (false, z₀) s (|c| * ε) ((c : ℂ) • A) (scaleBlockEncoding c U) where
  unitary := scaleBlockEncoding_mem_unitaryGroup c h.unitary
  approx := by
    rw [topLeftBlock_scaleBlockEncoding hc1 hc2]
    have hEq : (c : ℂ) • A - (s : ℂ) • ((c : ℂ) • topLeftBlock z₀ U) =
        (c : ℂ) • (A - (s : ℂ) • topLeftBlock z₀ U) := by
      rw [smul_sub, smul_comm]
    rw [hEq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.approx (abs_nonneg c)

/-- Lemma (`lemma: scale`, `main.tex:796-799`): given an exact block encoding of `A` and `p ≥ 1`,
`scaleBlockEncoding p⁻¹ U` is an exact block encoding of `(1 / p) • A` using 1 extra ancilla qubit
and 1 single-qubit `R_Y` gate. -/
theorem lemma_scale_exact [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 ≤ p) {z₀ : α} {A : Matrix ι ι ℂ}
    {U : Matrix (α × ι) (α × ι) ℂ} (h : IsExactBlockEncoding z₀ A U) :
    IsExactBlockEncoding (false, z₀) (((p⁻¹ : ℝ) : ℂ) • A) (scaleBlockEncoding p⁻¹ U) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1 : -1 ≤ p⁻¹ := by linarith [inv_pos.mpr hp0]
  have h2 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  exact lemma_scale_real_exact h1 h2 h

/-- Approximate version of `lemma: scale`: scaling by `1 / p` (`p ≥ 1`) preserves `ε`-error. -/
theorem lemma_scale_approx [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 ≤ p) {z₀ : α} {s ε : ℝ} {A : Matrix ι ι ℂ}
    {U : Matrix (α × ι) (α × ι) ℂ} (h : IsBlockEncoding z₀ s ε A U) :
    IsBlockEncoding (false, z₀) s ε (((p⁻¹ : ℝ) : ℂ) • A) (scaleBlockEncoding p⁻¹ U) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1 : -1 ≤ p⁻¹ := by linarith [inv_pos.mpr hp0]
  have h2 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hsc := lemma_scale_real_approx h1 h2 h
  have hε : 0 ≤ ε := (norm_nonneg _).trans h.approx
  have hle : |p⁻¹| * ε ≤ ε := by
    rw [abs_of_pos (inv_pos.mpr hp0)]
    exact mul_le_of_le_one_left hε h2
  exact hsc.mono_eps hle

end Scale

section LCU

variable {α ι : Type*}

/-- Unitary `m × m` discrete Fourier transform matrix whose `0`-th column is uniformly `1 / √m`. -/
noncomputable def dftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k ↦
    ((Real.sqrt m)⁻¹ : ℝ) *
      Complex.exp (2 * Real.pi * Complex.I * ((j.1 * k.1 : ℕ) : ℂ) / (m : ℂ))

theorem dftMatrix_apply_zero (m : ℕ) (hm : 0 < m) (j : Fin m) :
    dftMatrix m j ⟨0, hm⟩ = ((Real.sqrt m)⁻¹ : ℝ) := by
  simp [dftMatrix]

private theorem sum_root_of_unity {m : ℕ} (hm : 0 < m) (a b : Fin m) :
    ∑ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (m : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((b.1 * k.1 : ℕ) : ℂ) / (m : ℂ))) =
      if a = b then (m : ℂ) else 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a.1 : ℂ) - (b.1 : ℂ)) / (m : ℂ))
  have hterm : ∀ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (m : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((b.1 * k.1 : ℕ) : ℂ) / (m : ℂ))) =
      ω ^ k.1 := by
    intro k
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k)]
  by_cases hab : a = b
  · subst hab
    simp [ω]
  · simp only [hab, ite_false]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      have hrat : ((a.1 : ℂ) - (b.1 : ℂ)) / (m : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          2 * ↑Real.pi * Complex.I * (((a.1 : ℂ) - (b.1 : ℂ)) / (m : ℂ))
            = 2 * ↑Real.pi * Complex.I * ((a.1 : ℂ) - (b.1 : ℂ)) / (m : ℂ) := by ring
          _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
          _ = 2 * ↑Real.pi * Complex.I * (n : ℂ) := by ring
      have hmul : (a.1 : ℂ) - (b.1 : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp hrat
      have hint : (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) := by
        push_cast
        exact hmul
      have hZ : (a.1 : ℤ) - (b.1 : ℤ) = n * (m : ℤ) := Int.cast_injective hint
      have ha : (a.1 : ℤ) < m := Int.ofNat_lt.mpr a.2
      have hb : (b.1 : ℤ) < m := Int.ofNat_lt.mpr b.2
      have hne0 : (a.1 : ℤ) - (b.1 : ℤ) ≠ 0 := by
        intro h0
        apply hab
        apply Fin.ext
        omega
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hZ
        exact hne0 hZ
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · have : n * (m : ℤ) ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ n * (m : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hω_ne]
    have hωm : ω ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * ((a.1 : ℂ) - (b.1 : ℂ)) / (m : ℂ)) =
          ((a.1 : ℤ) - (b.1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [hmC]
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [hωm, sub_self, zero_div]

theorem dftMatrix_mem_unitaryGroup {m : ℕ} (hm : 0 < m) :
    dftMatrix m ∈ unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    dftMatrix, Matrix.of_apply, Matrix.one_apply]
  have hsum :
      ∑ k : Fin m,
        (((Real.sqrt m)⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (m : ℂ)) *
          star ((((Real.sqrt m)⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((b.1 * k.1 : ℕ) : ℂ) / (m : ℂ))) =
      (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * (((Real.sqrt m)⁻¹ : ℝ) : ℂ) *
        ∑ k : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (m : ℂ)) *
            star (Complex.exp (2 * Real.pi * Complex.I * ((b.1 * k.1 : ℕ) : ℂ) / (m : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    ring
  rw [hsum, sum_root_of_unity hm a b]
  have hsq : (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * (((Real.sqrt m)⁻¹ : ℝ) : ℂ) = ((m : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hsq]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  by_cases hab : a = b
  · simp [hab, hmC]
  · simp [hab]

/-- Block-diagonal `SELECT` unitary controlled by `Fin m`. -/
def selectUnitary {m : ℕ} (U : Fin m → Matrix (α × ι) (α × ι) ℂ) :
    Matrix ((Fin m × α) × ι) ((Fin m × α) × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 then U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0

theorem selectUnitary_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m : ℕ} {U : Fin m → Matrix (α × ι) (α × ι) ℂ}
    (hU : ∀ k, U k ∈ unitaryGroup (α × ι) ℂ) :
    selectUnitary U ∈ unitaryGroup ((Fin m × α) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext p q
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    selectUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1.1]
  · by_cases hpq : p.1.1 = q.1.1
    · simp only [hpq, ite_true]
      have hprod :
          ∑ a : α, ∑ i : ι, U q.1.1 (p.1.2, p.2) (a, i) * star (U q.1.1 (q.1.2, q.2) (a, i)) =
          if (p.1.2, p.2) = (q.1.2, q.2) then 1 else 0 := by
        have hsum : ∑ x : α × ι, U q.1.1 (p.1.2, p.2) x * star (U q.1.1 (q.1.2, q.2) x) =
            ∑ a : α, ∑ i : ι, U q.1.1 (p.1.2, p.2) (a, i) * star (U q.1.1 (q.1.2, q.2) (a, i)) :=
          Fintype.sum_prod_type _
        rw [← hsum]
        have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp (hU q.1.1))
          (p.1.2, p.2)) (q.1.2, q.2)
        simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] using h
      rw [hprod]
      by_cases hrest : p.1.2 = q.1.2 ∧ p.2 = q.2
      · have hpqe : p = q := by
          rcases p with ⟨⟨p1, p2⟩, p3⟩
          rcases q with ⟨⟨q1, q2⟩, q3⟩
          simp only at hpq hrest
          simp [hpq, hrest.1, hrest.2]
        simp [hpqe]
      · have hpqne : p ≠ q := by
          intro h
          apply hrest
          exact ⟨by simp [h], by simp [h]⟩
        have hpair : (p.1.2, p.2) ≠ (q.1.2, q.2) := by
          intro h
          exact hrest ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        simp [hpair, hpqne]
    · have hpqne : p ≠ q := fun h ↦ hpq (by simp [h])
      simp only [hpqne, ite_false]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Ne.symm hpq]
  · intro k _ hk
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Ne.symm hk]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- LCU block encoding of `(1 / m) ∑ k, σ k • M k` for unit-modulus coefficients `σ k`
(in particular `σ k ∈ {±1}`), using each `U k` once (`lemma: sumencoding`, `main.tex:791-794`). -/
noncomputable def lcuBlockEncoding [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m : ℕ} (σ : Fin m → ℂ) (U : Fin m → Matrix (α × ι) (α × ι) ℂ) :
    Matrix ((Fin m × α) × ι) ((Fin m × α) × ι) ℂ :=
  let P := dftMatrix m
  let Pσ := Matrix.diagonal σ * P
  let lift (Q : Matrix (Fin m) (Fin m) ℂ) : Matrix ((Fin m × α) × ι) ((Fin m × α) × ι) ℂ :=
    (Q ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)).submatrix
      (Equiv.prodAssoc (Fin m) α ι) (Equiv.prodAssoc (Fin m) α ι)
  lift Pᴴ * selectUnitary U * lift Pσ

theorem lcuBlockEncoding_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m)
    {σ : Fin m → ℂ} (hσ : ∀ k, ‖σ k‖ = 1)
    {U : Fin m → Matrix (α × ι) (α × ι) ℂ} (hU : ∀ k, U k ∈ unitaryGroup (α × ι) ℂ) :
    lcuBlockEncoding σ U ∈ unitaryGroup ((Fin m × α) × ι) ℂ := by
  have hP : dftMatrix m ∈ unitaryGroup (Fin m) ℂ := dftMatrix_mem_unitaryGroup hm
  have hD : Matrix.diagonal σ ∈ unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, Pi.star_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hσ a, one_pow, Complex.ofReal_one]
    · simp [hab]
  have hL := submatrix_equiv_mem_unitaryGroup (Equiv.prodAssoc (Fin m) α ι)
    (kronecker_mem_unitaryGroup (Unitary.star_mem hP) (one_mem _))
  have hR := submatrix_equiv_mem_unitaryGroup (Equiv.prodAssoc (Fin m) α ι)
    (kronecker_mem_unitaryGroup (mul_mem hD hP) (one_mem _))
  exact mul_mem (mul_mem hL (selectUnitary_mem_unitaryGroup hU)) hR

@[simp]
theorem topLeftBlock_lcuBlockEncoding [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m) (σ : Fin m → ℂ) (z₀ : α)
    (U : Fin m → Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock (⟨0, hm⟩, z₀) (lcuBlockEncoding σ U) =
      ((m : ℂ)⁻¹) • ∑ k : Fin m, σ k • topLeftBlock z₀ (U k) := by
  ext i j
  simp only [topLeftBlock_apply, lcuBlockEncoding, selectUnitary, Matrix.mul_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hPσ : ∀ k : Fin m,
      (∑ x : Fin m, (if k = x then σ k else 0) * dftMatrix m x ⟨0, hm⟩) =
      σ k * ((Real.sqrt m)⁻¹ : ℝ) := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp [dftMatrix_apply_zero m hm k]
    · intro x _ hxk
      simp [Ne.symm hxk]
    · intro hmem
      exact (hmem (Finset.mem_univ k)).elim
  have hsq : (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * (((Real.sqrt m)⁻¹ : ℝ) : ℂ) = ((m : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hinner : ∀ k : Fin m, ∀ a : α, ∀ l : ι,
      (∑ x : (Fin m × α) × ι,
        star (dftMatrix m x.1.1 ⟨0, hm⟩) * (if (z₀, i) = (x.1.2, x.2) then 1 else 0) *
          if x.1.1 = k then U x.1.1 (x.1.2, x.2) (a, l) else 0) *
      ((∑ x : Fin m, (if k = x then σ k else 0) * dftMatrix m x ⟨0, hm⟩) *
        if (a, l) = (z₀, j) then 1 else 0) =
      if a = z₀ ∧ l = j then ((m : ℂ)⁻¹) * (σ k * U k (z₀, i) (z₀, j)) else 0 := by
    intro k a l
    rw [hPσ k]
    by_cases hal : a = z₀ ∧ l = j
    · rcases hal with ⟨ha0, hl0⟩
      subst ha0; subst hl0
      simp only [and_self, ite_true, mul_one]
      rw [Finset.sum_eq_single ((k, a), i)]
      · simp only [ite_true, mul_one, dftMatrix_apply_zero m hm k, Complex.star_def,
          Complex.conj_ofReal]
        calc
          (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * U k (a, i) (a, l) * (σ k * (((Real.sqrt m)⁻¹ : ℝ) : ℂ))
            = (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * (((Real.sqrt m)⁻¹ : ℝ) : ℂ) *
                (σ k * U k (a, i) (a, l)) := by ring
          _ = (m : ℂ)⁻¹ * (σ k * U k (a, i) (a, l)) := by rw [hsq]
      · intro x _ hx
        by_cases h1 : x.1.1 = k
        · by_cases h2 : (a, i) = (x.1.2, x.2)
          · exfalso
            apply hx
            rcases x with ⟨⟨x1, x2⟩, x3⟩
            simp only [Prod.mk.injEq] at h1 h2
            simp [h1, h2.1, h2.2]
          · simp [h2]
        · simp [h1]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · have hpair : (a, l) ≠ (z₀, j) := fun h ↦ hal ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp [hal, hpair]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single z₀]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · intro hmem
      exact (hmem (Finset.mem_univ j)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [ha]
  · intro hmem
    exact (hmem (Finset.mem_univ z₀)).elim

/-- Lemma (`lemma: sumencoding`, `main.tex:791-794`, exact case): linear combination of `m`
block-encoded matrices with unit-modulus weights `σ k` (e.g. `±1`). -/
theorem lemma_sumencoding_exact [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m)
    {σ : Fin m → ℂ} (hσ : ∀ k, ‖σ k‖ = 1) {z₀ : α}
    {M : Fin m → Matrix ι ι ℂ} {U : Fin m → Matrix (α × ι) (α × ι) ℂ}
    (hU : ∀ k, IsExactBlockEncoding z₀ (M k) (U k)) :
    IsExactBlockEncoding (⟨0, hm⟩, z₀) (((m : ℂ)⁻¹) • ∑ k : Fin m, σ k • M k)
      (lcuBlockEncoding σ U) where
  unitary := lcuBlockEncoding_mem_unitaryGroup hm hσ fun k ↦ (hU k).unitary
  block_eq := by
    rw [topLeftBlock_lcuBlockEncoding]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hU k).block_eq]

/-- Lemma (`lemma: sumencoding`, `main.tex:791-794`, approximate case): averaging `m`
`ε`-approximated block encodings preserves the error bound `ε`. -/
theorem lemma_sumencoding_approx [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m)
    {σ : Fin m → ℂ} (hσ : ∀ k, ‖σ k‖ = 1) {z₀ : α} {s ε : ℝ}
    {M : Fin m → Matrix ι ι ℂ} {U : Fin m → Matrix (α × ι) (α × ι) ℂ}
    (hU : ∀ k, IsBlockEncoding z₀ s ε (M k) (U k)) :
    IsBlockEncoding (⟨0, hm⟩, z₀) s ε (((m : ℂ)⁻¹) • ∑ k : Fin m, σ k • M k)
      (lcuBlockEncoding σ U) where
  unitary := lcuBlockEncoding_mem_unitaryGroup hm hσ fun k ↦ (hU k).unitary
  approx := by
    rw [topLeftBlock_lcuBlockEncoding]
    have hEq :
        ((m : ℂ)⁻¹) • ∑ k : Fin m, σ k • M k -
          (s : ℂ) • (((m : ℂ)⁻¹) • ∑ k : Fin m, σ k • topLeftBlock z₀ (U k)) =
        ((m : ℂ)⁻¹) • ∑ k : Fin m, σ k • (M k - (s : ℂ) • topLeftBlock z₀ (U k)) := by
      rw [smul_comm (s : ℂ) ((m : ℂ)⁻¹), ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_sub, smul_comm (s : ℂ) (σ k)]
    rw [hEq, norm_smul, norm_inv, Complex.norm_natCast]
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    calc
      (m : ℝ)⁻¹ * ‖∑ k : Fin m, σ k • (M k - (s : ℂ) • topLeftBlock z₀ (U k))‖
        ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, ‖σ k • (M k - (s : ℂ) • topLeftBlock z₀ (U k))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt hmpos))
      _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, ε := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (inv_nonneg.mpr (le_of_lt hmpos))
          rw [norm_smul, hσ k, one_mul]
          exact (hU k).approx
      _ = ε := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hmpos)]

/-- Binary difference `(1 / 2) (A - B)` via `lcuBlockEncoding` with signs `(+1, -1)`
(used in Step 3 of Algorithm 2 and Step 4 of Algorithm 3). -/
noncomputable def halfDiffBlockEncoding [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (U₁ U₂ : Matrix (α × ι) (α × ι) ℂ) :
    Matrix ((Fin 2 × α) × ι) ((Fin 2 × α) × ι) ℂ :=
  lcuBlockEncoding (fun k : Fin 2 ↦ if k.1 = 0 then (1 : ℂ) else -1)
    (fun k ↦ if k.1 = 0 then U₁ else U₂)

theorem halfDiffBlockEncoding_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {U₁ U₂ : Matrix (α × ι) (α × ι) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (α × ι) ℂ) (hU₂ : U₂ ∈ unitaryGroup (α × ι) ℂ) :
    halfDiffBlockEncoding U₁ U₂ ∈ unitaryGroup ((Fin 2 × α) × ι) ℂ :=
  lcuBlockEncoding_mem_unitaryGroup (by decide : 0 < 2)
    (fun k ↦ by fin_cases k <;> simp)
    (fun k ↦ by fin_cases k <;> simpa)

theorem topLeftBlock_halfDiffBlockEncoding [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (z₀ : α) (U₁ U₂ : Matrix (α × ι) (α × ι) ℂ) :
    topLeftBlock ((⟨0, by decide⟩ : Fin 2), z₀) (halfDiffBlockEncoding U₁ U₂) =
      ((2 : ℂ)⁻¹) • (topLeftBlock z₀ U₁ - topLeftBlock z₀ U₂) := by
  rw [halfDiffBlockEncoding, topLeftBlock_lcuBlockEncoding]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

end LCU

end Papers.arxiv_2412_18309
