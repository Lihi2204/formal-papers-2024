module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahel Vahedi Noori, Bin Hu, Geir Dullerud, Peter Seiler, "A Complete Set of Quadratic Constraints
for Repeated ReLU and Generalizations", arXiv:2407.06888 (v2), https://arxiv.org/abs/2407.06888.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_06888.Defs
import Mathlib.Analysis.Convex.Birkhoff
import Papers.arxiv_2407_06888.CompleteQCs

/-!
# Complete and Doubly Hyperdominant Incremental QCs for Repeated ReLU (`arXiv:2407.06888v2`)

Formalizes the incremental quadratic constraint (QC) results for `repeatedRelu` in
`Papers.arxiv_2407_06888` under standard Lean axioms.

## Main declarations

- **Standard diagonal incremental QCs** (`incQcSet1`, $\mathcal{M}_1^{\mathrm{inc}}$):
  `relu_satisfiesIncQC_of_mem_incQcSet1`, `relu_satisfiesIncQCSet_incQcSet1`, and
  `incQcSet1_subset_completeIncQCSet`.
- **Complete incremental QC characterization** (`completeIncQCSet`,
  $\mathcal{M}_c^{\mathrm{inc}}$): `relu_satisfiesIncQC_iff_mem_completeIncQCSet` and
  `completeIncQCSet_eq_setOf_satisfiesIncQC`.
- **Scalar incremental inequality**: `scalar_relu_incQC_ineq`.
- **Symmetric zero-row-sum doubly hyperdominant rank-one decomposition**:
  `doublyHyperdominant_zeroRowSum_eq_sum_rankOne`, proved via Birkhoff–von Neumann
  (`exists_eq_sum_perm_of_mem_doublyStochastic`).
- **Doubly hyperdominant incremental QCs** (`incQcSet2`, $\mathcal{M}_2^{\mathrm{inc}}$):
  `relu_satisfiesIncQC_of_mem_incQcSet2`, `relu_satisfiesIncQCSet_incQcSet2`,
  `incQcSet2_subset_completeIncQCSet`, and the nontrivial $3 \times 3$ witness
  `exists_nontrivial_mem_incQcSet2_fin_three`.

## Source correspondence

- Section 2.3: `relu_satisfiesIncQC_of_mem_incQcSet1`,
  `relu_satisfiesIncQCSet_incQcSet1`.
- Section 3.3, Theorem 3:
  `relu_satisfiesIncQC_iff_mem_completeIncQCSet`, `completeIncQCSet_eq_setOf_satisfiesIncQC`,
  `incQcSet1_subset_completeIncQCSet`.
- Section 3.4, Proposition 2: `scalar_relu_incQC_ineq`.
- Section 3.4 & Appendix B, Lemma 4:
  `doublyHyperdominant_zeroRowSum_eq_sum_rankOne`.
- Section 3.4, Theorem 4: `relu_satisfiesIncQC_of_mem_incQcSet2`,
  `relu_satisfiesIncQCSet_incQcSet2`, `incQcSet2_subset_completeIncQCSet`,
  `exists_nontrivial_mem_incQcSet2_fin_three`.
-/

namespace Papers.arxiv_2407_06888

open Matrix

public section

/-! ### Private Linear-Algebra and Slope Helpers -/

private lemma sumElim_dotProduct_sumElim {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct]

private lemma dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * B * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma fromBlocks_zero_diag_quadForm {n : ℕ} (Q₁ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₁ : Q₁.IsDiag) (v w : Fin n → ℝ) :
    Sum.elim v w ⬝ᵥ (Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) *ᵥ Sum.elim v w) =
      2 * ∑ i : Fin n, Q₁ i i * (w i * (v i - w i)) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hsymm : v ⬝ᵥ (Q₁ *ᵥ w) = w ⬝ᵥ (Q₁ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ₁.isSymm, dotProduct_comm]
  rw [hsymm, ← hQ₁.diagonal_diag]
  simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma diag_nonneg_of_posSemidef {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.PosSemidef) (i : Fin n) : 0 ≤ T i i := by
  classical
  have h := hT.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma relu_diff_slope_nonneg (v₁ v₂ : ℝ) :
    0 ≤ (Real.relu v₁ - Real.relu v₂) * ((v₁ - v₂) - (Real.relu v₁ - Real.relu v₂)) := by
  rcases le_total 0 v₁ with h1 | h1 <;> rcases le_total 0 v₂ with h2 | h2
  · rw [Real.relu_of_nonneg h1, Real.relu_of_nonneg h2]; nlinarith
  · rw [Real.relu_of_nonneg h1, Real.relu_of_nonpos h2]; nlinarith
  · rw [Real.relu_of_nonpos h1, Real.relu_of_nonneg h2]; nlinarith
  · rw [Real.relu_of_nonpos h1, Real.relu_of_nonpos h2]; nlinarith

/-! ### Standard Diagonal Incremental QCs ($\mathcal{M}_1^{\mathrm{inc}}$) -/

/-- Every matrix in $\mathcal{M}_1^{\mathrm{inc}}$ is symmetric. -/
theorem isSymm_of_mem_incQcSet1 {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ incQcSet1 n) :
    M.IsSymm := by
  rcases mem_incQcSet1_iff.mp hM with ⟨T₁, hT₁, _, rfl⟩
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_smul, hT₁.isSymm]

/-- Every matrix in $\mathcal{M}_1^{\mathrm{inc}}$ defines a valid incremental quadratic
constraint for `repeatedRelu`. -/
theorem relu_satisfiesIncQC_of_mem_incQcSet1 {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ incQcSet1 n) :
    SatisfiesIncQC M (repeatedRelu n) := by
  rcases mem_incQcSet1_iff.mp hM with ⟨T₁, hT₁_diag, hT₁_psd, rfl⟩
  rw [satisfiesIncQC_iff]
  intro v₁ v₂
  rw [fromBlocks_zero_diag_quadForm T₁ hT₁_diag]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  refine mul_nonneg (diag_nonneg_of_posSemidef hT₁_psd i) ?_
  simp only [Pi.sub_apply, repeatedRelu_apply]
  exact relu_diff_slope_nonneg (v₁ i) (v₂ i)

/-- Repeated ReLU satisfies all incremental quadratic constraints in
$\mathcal{M}_1^{\mathrm{inc}}$. -/
theorem relu_satisfiesIncQCSet_incQcSet1 (n : ℕ) :
    SatisfiesIncQCSet (incQcSet1 n) (repeatedRelu n) :=
  fun _ hM ↦ relu_satisfiesIncQC_of_mem_incQcSet1 hM

/-! ### Complete Set of Incremental QCs ($\mathcal{M}_c^{\mathrm{inc}}$) -/

private def incSumEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n + i.1, by omega⟩)
  invFun k := if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [i.2]
    · simp [show ¬(n + i.1 < n) by omega]
  right_inv k := by
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp; omega)

private def incLiftJ (n : ℕ) : Matrix (Fin n) (Fin (2 * n)) ℝ :=
  (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (-1)).submatrix id (incSumEquiv n).symm

private lemma incLiftJ_mulVec (n : ℕ) (z : Fin (2 * n) → ℝ) (i : Fin n) :
    (incLiftJ n *ᵥ z) i =
      z (incSumEquiv n (Sum.inl i)) - z (incSumEquiv n (Sum.inr i)) := by
  classical
  simp only [incLiftJ, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (incSumEquiv n)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.one_apply, Matrix.neg_apply, ite_mul, one_mul, zero_mul,
    neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private def incLiftR (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin (2 * n) ⊕ Fin (2 * n)) ℝ :=
  Matrix.fromBlocks (incLiftJ n) 0 0 (incLiftJ n)

private lemma incLiftR_mulVec_sumElim (n : ℕ) (z₁ z₂ : Fin (2 * n) → ℝ) :
    incLiftR n *ᵥ Sum.elim z₁ z₂ = Sum.elim (incLiftJ n *ᵥ z₁) (incLiftJ n *ᵥ z₂) := by
  rw [incLiftR, Matrix.fromBlocks_mulVec]
  simp

private lemma satisfiesIncQC_iff_satisfiesQC_lift (n : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    SatisfiesIncQC M (repeatedRelu n) ↔
      SatisfiesQC ((incLiftR n)ᵀ * M * incLiftR n) (repeatedRelu (2 * n)) := by
  rw [satisfiesIncQC_iff, satisfiesQC_iff]
  constructor
  · intro hInc v₂n
    rw [dotProduct_transpose_mul_mul_mulVec, incLiftR_mulVec_sumElim]
    let v₁ : Fin n → ℝ := fun i ↦ v₂n (incSumEquiv n (Sum.inl i))
    let v₂ : Fin n → ℝ := fun i ↦ v₂n (incSumEquiv n (Sum.inr i))
    have h₁ : incLiftJ n *ᵥ v₂n = v₁ - v₂ := funext fun i ↦ incLiftJ_mulVec n v₂n i
    have h₂ : incLiftJ n *ᵥ repeatedRelu (2 * n) v₂n =
        repeatedRelu n v₁ - repeatedRelu n v₂ := by
      ext i
      rw [incLiftJ_mulVec]
      simp [v₁, v₂, repeatedRelu_apply]
    rw [h₁, h₂]
    exact hInc v₁ v₂
  · intro hQC v₁ v₂
    let v₂n : Fin (2 * n) → ℝ := fun k ↦ Sum.elim v₁ v₂ ((incSumEquiv n).symm k)
    have h₁ : incLiftJ n *ᵥ v₂n = v₁ - v₂ := by
      ext i
      rw [incLiftJ_mulVec]
      simp [v₂n]
    have h₂ : incLiftJ n *ᵥ repeatedRelu (2 * n) v₂n =
        repeatedRelu n v₁ - repeatedRelu n v₂ := by
      ext i
      rw [incLiftJ_mulVec]
      simp [v₂n, repeatedRelu_apply]
    have hq := hQC v₂n
    rw [dotProduct_transpose_mul_mul_mulVec, incLiftR_mulVec_sumElim, h₁, h₂] at hq
    exact hq

private lemma completeIncQCLift_mulVec_sumElim {n : ℕ} (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x₂ : Fin n → ℝ) :
    completeIncQCLift D₁ D₂ *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (fun i ↦ (D₁ *ᵥ x₁) i - (D₂ *ᵥ x₂) i)
        (fun i ↦ (1 / 2 : ℝ) * ((1 + D₁) *ᵥ x₁) i -
          (1 / 2 : ℝ) * ((1 + D₂) *ᵥ x₂) i) := by
  rw [completeIncQCLift_def, Matrix.fromBlocks_mulVec]
  ext z
  cases z with
  | inl i =>
    simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec,
      Pi.add_apply, Pi.neg_apply]
    ring
  | inr i =>
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma incLiftR_mul_completeQCLift_mulVec (n : ℕ) (s x : Fin (2 * n) → ℝ) :
    incLiftR n *ᵥ (completeQCLift (Matrix.diagonal s) *ᵥ x) =
      completeIncQCLift
        (Matrix.diagonal fun i ↦ s (incSumEquiv n (Sum.inl i)))
        (Matrix.diagonal fun i ↦ s (incSumEquiv n (Sum.inr i))) *ᵥ
        Sum.elim (fun i ↦ x (incSumEquiv n (Sum.inl i)))
          (fun i ↦ x (incSumEquiv n (Sum.inr i))) := by
  rw [completeQCLift_def, Matrix.fromRows_mulVec, incLiftR_mulVec_sumElim,
    completeIncQCLift_mulVec_sumElim]
  ext z
  cases z with
  | inl i =>
    rw [Sum.elim_inl, Sum.elim_inl, incLiftJ_mulVec, Matrix.mulVec_diagonal,
      Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  | inr i =>
    rw [Sum.elim_inr, Sum.elim_inr, incLiftJ_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]

private lemma dotProduct_completeIncQCBlock_mulVec {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n ⊕ Fin n → ℝ) :
    x ⬝ᵥ (completeIncQCBlock M D₁ D₂ *ᵥ x) =
      (completeIncQCLift D₁ D₂ *ᵥ x) ⬝ᵥ (M *ᵥ (completeIncQCLift D₁ D₂ *ᵥ x)) := by
  rw [completeIncQCBlock_def, dotProduct_transpose_mul_mul_mulVec]

/-- Repeated ReLU satisfies the incremental quadratic constraint defined by a symmetric matrix
$M$ if and only if $M \in \mathcal{M}_c^{\mathrm{inc}}$. -/
theorem relu_satisfiesIncQC_iff_mem_completeIncQCSet {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm) :
    SatisfiesIncQC M (repeatedRelu n) ↔ M ∈ completeIncQCSet n := by
  have hSymmLift : ((incLiftR n)ᵀ * M * incLiftR n).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM, Matrix.mul_assoc]
  rw [satisfiesIncQC_iff_satisfiesQC_lift, relu_satisfiesQC_iff_mem_completeQCSet hSymmLift,
    mem_completeQCSet_iff, mem_completeIncQCSet_iff]
  refine ⟨fun ⟨_, hMc⟩ ↦ ⟨hM, fun D₁ D₂ hD₁ hD₂ x hx ↦ ?_⟩,
    fun ⟨_, hMic⟩ ↦ ⟨hSymmLift, fun D hD x hx ↦ ?_⟩⟩
  · rcases isSignDiag_iff.mp hD₁ with ⟨s₁, hs₁, rfl⟩
    rcases isSignDiag_iff.mp hD₂ with ⟨s₂, hs₂, rfl⟩
    let s : Fin (2 * n) → ℝ := fun k ↦ Sum.elim s₁ s₂ ((incSumEquiv n).symm k)
    let x' : Fin (2 * n) → ℝ := fun k ↦ Sum.elim (fun i ↦ x (Sum.inl i))
      (fun i ↦ x (Sum.inr i)) ((incSumEquiv n).symm k)
    have hD : IsSignDiag (Matrix.diagonal s) := isSignDiag_diagonal fun k ↦ by
      cases hk : (incSumEquiv n).symm k with
      | inl i => simpa [s, hk] using hs₁ i
      | inr i => simpa [s, hk] using hs₂ i
    have hx' : ∀ k, 0 ≤ x' k := fun k ↦ by
      cases hk : (incSumEquiv n).symm k with
      | inl i => simpa [x', hk] using hx (Sum.inl i)
      | inr i => simpa [x', hk] using hx (Sum.inr i)
    have hcop := hMc (Matrix.diagonal s) hD x' hx'
    rw [dotProduct_completeQCBlock_mulVec, dotProduct_transpose_mul_mul_mulVec,
      incLiftR_mul_completeQCLift_mulVec] at hcop
    have hs1_eq : (fun i ↦ s (incSumEquiv n (Sum.inl i))) = s₁ := by ext i; simp [s]
    have hs2_eq : (fun i ↦ s (incSumEquiv n (Sum.inr i))) = s₂ := by ext i; simp [s]
    have hx_eq : Sum.elim (fun i ↦ x' (incSumEquiv n (Sum.inl i)))
        (fun i ↦ x' (incSumEquiv n (Sum.inr i))) = x := by
      ext z; cases z <;> simp [x']
    rw [hs1_eq, hs2_eq, hx_eq, ← dotProduct_completeIncQCBlock_mulVec] at hcop
    exact hcop
  · rcases isSignDiag_iff.mp hD with ⟨s, hs, rfl⟩
    let s₁ : Fin n → ℝ := fun i ↦ s (incSumEquiv n (Sum.inl i))
    let s₂ : Fin n → ℝ := fun i ↦ s (incSumEquiv n (Sum.inr i))
    have hD₁ : IsSignDiag (Matrix.diagonal s₁) :=
      isSignDiag_diagonal fun i ↦ hs (incSumEquiv n (Sum.inl i))
    have hD₂ : IsSignDiag (Matrix.diagonal s₂) :=
      isSignDiag_diagonal fun i ↦ hs (incSumEquiv n (Sum.inr i))
    let x' : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i ↦ x (incSumEquiv n (Sum.inl i)))
      (fun i ↦ x (incSumEquiv n (Sum.inr i)))
    have hx' : ∀ z, 0 ≤ x' z := fun z ↦ by
      cases z with
      | inl i => exact hx _
      | inr i => exact hx _
    have hcop := hMic (Matrix.diagonal s₁) (Matrix.diagonal s₂) hD₁ hD₂ x' hx'
    rw [dotProduct_completeIncQCBlock_mulVec] at hcop
    rw [dotProduct_completeQCBlock_mulVec, dotProduct_transpose_mul_mul_mulVec,
      incLiftR_mul_completeQCLift_mulVec]
    exact hcop

/-- Set characterization of $\mathcal{M}_c^{\mathrm{inc}}$ as the set of symmetric matrices
defining valid incremental QCs for `repeatedRelu n`. -/
theorem completeIncQCSet_eq_setOf_satisfiesIncQC (n : ℕ) :
    completeIncQCSet n = { M | M.IsSymm ∧ SatisfiesIncQC M (repeatedRelu n) } := by
  ext M
  rw [Set.mem_ofPred_eq]
  exact ⟨fun hM ↦ ⟨hM.1, (relu_satisfiesIncQC_iff_mem_completeIncQCSet hM.1).mpr hM⟩,
    fun ⟨hSymm, hInc⟩ ↦ (relu_satisfiesIncQC_iff_mem_completeIncQCSet hSymm).mp hInc⟩

/-- $\mathcal{M}_1^{\mathrm{inc}} \subseteq \mathcal{M}_c^{\mathrm{inc}}$. -/
theorem incQcSet1_subset_completeIncQCSet (n : ℕ) :
    incQcSet1 n ⊆ completeIncQCSet n :=
  fun _ hM ↦ (relu_satisfiesIncQC_iff_mem_completeIncQCSet (isSymm_of_mem_incQcSet1 hM)).mp
    (relu_satisfiesIncQC_of_mem_incQcSet1 hM)

/-! ### Scalar Incremental QC Inequality & Doubly Hyperdominant Decomposition -/

/-- Pairwise incremental inequality for scalar `Real.relu` used to prove soundness of
$\mathcal{M}_2^{\mathrm{inc}}$. -/
theorem scalar_relu_incQC_ineq (v₁ v₁' v₂ v₂' : ℝ) :
    0 ≤ ((v₁ - v₁') - (v₂ - v₂')) ^ 2 +
      2 * (Real.relu v₁ - Real.relu v₁') * (Real.relu v₂ - Real.relu v₂') := by
  set dv₁ : ℝ := v₁ - v₁'
  set dv₂ : ℝ := v₂ - v₂'
  set dw₁ : ℝ := Real.relu v₁ - Real.relu v₁'
  set dw₂ : ℝ := Real.relu v₂ - Real.relu v₂'
  have hs₁ : 0 ≤ dw₁ * (dv₁ - dw₁) := relu_diff_slope_nonneg v₁ v₁'
  have hs₂ : 0 ≤ dw₂ * (dv₂ - dw₂) := relu_diff_slope_nonneg v₂ v₂'
  have hb₁ : (0 ≤ dv₁ → 0 ≤ dw₁ ∧ dw₁ ≤ dv₁) ∧ (dv₁ ≤ 0 → dv₁ ≤ dw₁ ∧ dw₁ ≤ 0) :=
    ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun h ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hb₂ : (0 ≤ dv₂ → 0 ≤ dw₂ ∧ dw₂ ≤ dv₂) ∧ (dv₂ ≤ 0 → dv₂ ≤ dw₂ ∧ dw₂ ≤ 0) :=
    ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun h ↦ ⟨by nlinarith, by nlinarith⟩⟩
  rcases le_total 0 dv₁ with h1 | h1 <;> rcases le_total 0 dv₂ with h2 | h2
  · obtain ⟨h1a, _⟩ := hb₁.1 h1
    obtain ⟨h2a, _⟩ := hb₂.1 h2
    nlinarith [sq_nonneg (dv₁ - dv₂)]
  · obtain ⟨h1a, h1b⟩ := hb₁.1 h1
    obtain ⟨h2a, h2b⟩ := hb₂.2 h2
    have hprod : dv₁ * dv₂ ≤ dw₁ * dw₂ := by nlinarith
    nlinarith [sq_nonneg dv₁, sq_nonneg dv₂]
  · obtain ⟨h1a, h1b⟩ := hb₁.2 h1
    obtain ⟨h2a, h2b⟩ := hb₂.1 h2
    have hprod : dv₁ * dv₂ ≤ dw₁ * dw₂ := by nlinarith
    nlinarith [sq_nonneg dv₁, sq_nonneg dv₂]
  · obtain ⟨_, h1b⟩ := hb₁.2 h1
    obtain ⟨_, h2b⟩ := hb₂.2 h2
    nlinarith [sq_nonneg (dv₁ - dv₂)]

private lemma doublyHyperdominant_zeroRowSum_diag_nonneg {n : ℕ}
    {T₂ : Matrix (Fin n) (Fin n) ℝ} (hDH : IsDoublyHyperdominant T₂)
    (hRow : ∀ i, ∑ k, T₂ i k = 0) (i : Fin n) : 0 ≤ T₂ i i := by
  have hsum : T₂ i i + ∑ k ∈ Finset.univ.erase i, T₂ i k = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hRow i
  have hnonneg : 0 ≤ ∑ k ∈ Finset.univ.erase i, (-T₂ i k) :=
    Finset.sum_nonneg fun k hk ↦
      neg_nonneg.mpr (hDH.offDiag_nonpos (Finset.ne_of_mem_erase hk).symm)
  rw [Finset.sum_neg_distrib] at hnonneg
  linarith

private lemma exists_pos_diag_of_doublyHyperdominant_zeroRowSum_ne_zero {n : ℕ}
    {T₂ : Matrix (Fin n) (Fin n) ℝ} (hDH : IsDoublyHyperdominant T₂)
    (hRow : ∀ i, ∑ k, T₂ i k = 0) (hne : T₂ ≠ 0) : ∃ i : Fin n, 0 < T₂ i i := by
  by_contra! hle
  apply hne
  ext i j
  have hdiag : T₂ i i = 0 :=
    le_antisymm (hle i) (doublyHyperdominant_zeroRowSum_diag_nonneg hDH hRow i)
  have hsum_erase : ∑ k ∈ Finset.univ.erase i, (-T₂ i k) = 0 := by
    have hsum : T₂ i i + ∑ k ∈ Finset.univ.erase i, T₂ i k = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hRow i
    rw [Finset.sum_neg_distrib]
    linarith
  rw [Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; exact hdiag
  · have hmem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
      neg_nonneg.mpr (hDH.offDiag_nonpos (Finset.ne_of_mem_erase hk).symm)).mp hsum_erase
    linarith [hall j hmem]

private lemma two_smul_one_sub_perm_sub_transpose_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - σ.permMatrix ℝ - (σ.permMatrix ℝ)ᵀ =
      ∑ i : Fin n, Matrix.vecMulVec (Pi.single i (1 : ℝ) - Pi.single (σ i) 1)
        (Pi.single i 1 - Pi.single (σ i) 1) := by
  classical
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  have hring : ∀ i : Fin n,
      ((if a = i then (1 : ℝ) else 0) - (if a = σ i then 1 else 0)) *
          ((if b = i then 1 else 0) - (if b = σ i then 1 else 0)) =
        (if a = i then 1 else 0) * (if b = i then 1 else 0) +
          (if a = σ i then 1 else 0) * (if b = σ i then 1 else 0) -
          (if a = i then 1 else 0) * (if b = σ i then 1 else 0) -
          (if a = σ i then 1 else 0) * (if b = i then 1 else 0) :=
    fun _ ↦ by ring
  simp_rw [hring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin n, (if a = i then (1 : ℝ) else 0) * (if b = i then 1 else 0) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [Ne.symm hia])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp [eq_comm]
  have hs2 : ∑ i : Fin n, (if a = σ i then (1 : ℝ) else 0) * (if b = σ i then 1 else 0) =
      if a = b then 1 else 0 := by
    rw [Equiv.sum_comp σ (fun j ↦ (if a = j then (1 : ℝ) else 0) * (if b = j then 1 else 0))]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [Ne.symm hia])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp [eq_comm]
  have hs3 : ∑ i : Fin n, (if a = i then (1 : ℝ) else 0) * (if b = σ i then 1 else 0) =
      if σ a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [Ne.symm hia])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp [eq_comm]
  have hs4 : ∑ i : Fin n, (if a = σ i then (1 : ℝ) else 0) * (if b = i then 1 else 0) =
      if σ b = a then 1 else 0 := by
    rw [Finset.sum_eq_single b (fun i _ hib ↦ by simp [Ne.symm hib])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp [eq_comm]
  rw [hs1, hs2, hs3, hs4]
  ring

/-- Any symmetric doubly hyperdominant matrix $T_2$ with zero row sums decomposes as a conical
combination of symmetric rank-one Laplacian matrices $(e_i - e_j)(e_i - e_j)^\top$. -/
theorem doublyHyperdominant_zeroRowSum_eq_sum_rankOne {n : ℕ}
    {T₂ : Matrix (Fin n) (Fin n) ℝ} (hSymm : T₂.IsSymm)
    (hDH : IsDoublyHyperdominant T₂) (hRow : ∀ i, ∑ k, T₂ i k = 0) :
    ∃ lam : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ lam i j) ∧
      T₂ = ∑ i : Fin n, ∑ j : Fin n,
        lam i j • Matrix.vecMulVec (Pi.single i (1 : ℝ) - Pi.single j 1)
          (Pi.single i 1 - Pi.single j 1) := by
  classical
  by_cases hzero : T₂ = 0
  · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, by simp [hzero]⟩
  obtain ⟨i₀, hi₀⟩ := exists_pos_diag_of_doublyHyperdominant_zeroRowSum_ne_zero hDH hRow hzero
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let r : ℝ := Finset.univ.sup' huniv (fun i ↦ T₂ i i)
  have hle_r : ∀ i : Fin n, T₂ i i ≤ r :=
    fun i ↦ Finset.le_sup' (fun i ↦ T₂ i i) (Finset.mem_univ i)
  have hr_pos : 0 < r := lt_of_lt_of_le hi₀ (hle_r i₀)
  let R : Matrix (Fin n) (Fin n) ℝ := r⁻¹ • (r • (1 : Matrix (Fin n) (Fin n) ℝ) - T₂)
  have hR_symm : R.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hSymm.eq]
  have hR_row : ∀ i, ∑ j, R i j = 1 := by
    intro i
    simp only [R, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hRow i, sub_zero]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hR_ds : R ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, hR_row, fun j ↦ ?_⟩
    · simp only [R, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr hr_pos.le) ?_
      by_cases hij : i = j
      · subst hij; simp [hle_r i]
      · simp [hij, hDH.offDiag_nonpos hij]
    · simp_rw [← Matrix.transpose_apply R j, hR_symm.eq]
      exact hR_row j
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hR_ds
  have hT₂_eq_R : T₂ = r • ((1 : Matrix (Fin n) (Fin n) ℝ) - R) := by
    ext a b
    simp only [R, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, sub_sub_cancel]
  have hR_symm_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - R + (1 - Rᵀ) =
      ∑ σ : Equiv.Perm (Fin n),
        w σ • ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          σ.permMatrix ℝ - (σ.permMatrix ℝ)ᵀ) := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = ∑ σ : Equiv.Perm (Fin n), w σ • 1 := by
      rw [← Finset.sum_smul, hw_sum, one_smul]
    have hw_eq_t : ∑ σ : Equiv.Perm (Fin n), w σ • (σ.permMatrix ℝ)ᵀ = Rᵀ := by
      rw [← hw_eq, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ Matrix.transpose_smul (w σ) (σ.permMatrix ℝ)
    have hL1 : (1 : Matrix (Fin n) (Fin n) ℝ) - R =
        (∑ σ : Equiv.Perm (Fin n), w σ • 1) -
          ∑ σ : Equiv.Perm (Fin n), w σ • σ.permMatrix ℝ := by
      conv_lhs => rw [h1, ← hw_eq]
    have hL2 : (1 : Matrix (Fin n) (Fin n) ℝ) - Rᵀ =
        (∑ σ : Equiv.Perm (Fin n), w σ • 1) -
          ∑ σ : Equiv.Perm (Fin n), w σ • (σ.permMatrix ℝ)ᵀ := by
      conv_lhs => rw [h1, ← hw_eq_t]
    rw [hL1, hL2]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hT₂_perm : T₂ = ∑ σ : Equiv.Perm (Fin n),
      ((r * w σ) / 2) •
        ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - σ.permMatrix ℝ - (σ.permMatrix ℝ)ᵀ) := by
    have hhalf : T₂ = (r / 2) • ((1 : Matrix (Fin n) (Fin n) ℝ) - R + (1 - Rᵀ)) := by
      rw [hR_symm.eq, ← two_smul ℝ (1 - R), smul_smul]
      conv_lhs => rw [hT₂_eq_R]
      congr 1
      ring
    rw [hhalf, hR_symm_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    Matrix.vecMulVec (Pi.single i (1 : ℝ) - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
  let lam : Fin n → Fin n → ℝ := fun i j ↦
    ∑ σ : Equiv.Perm (Fin n), if σ i = j then (r * w σ) / 2 else 0
  refine ⟨lam, fun i j ↦ Finset.sum_nonneg fun σ _ ↦ ?_, ?_⟩
  · split_ifs
    · exact div_nonneg (mul_nonneg hr_pos.le (hw_nonneg σ)) (by norm_num)
    · exact le_rfl
  · calc
      T₂ = ∑ σ : Equiv.Perm (Fin n), ((r * w σ) / 2) • ∑ i : Fin n, E i (σ i) := by
            rw [hT₂_perm]
            exact Finset.sum_congr rfl fun σ _ ↦ by rw [two_smul_one_sub_perm_sub_transpose_eq σ]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, ((r * w σ) / 2) • E i (σ i) := by
            exact Finset.sum_congr rfl fun σ _ ↦ Finset.smul_sum ..
      _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), ((r * w σ) / 2) • E i (σ i) :=
            Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, lam i j • E i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [lam, Finset.sum_smul, ite_smul, zero_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.sum_ite_eq,
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ (σ i)) h]

/-! ### Doubly Hyperdominant Incremental QCs ($\mathcal{M}_2^{\mathrm{inc}}$) and Witness -/

/-- Every matrix in $\mathcal{M}_2^{\mathrm{inc}}$ is symmetric. -/
theorem isSymm_of_mem_incQcSet2 {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ incQcSet2 n) :
    M.IsSymm := by
  rcases mem_incQcSet2_iff.mp hM with ⟨T₂, S₂, hT₂_symm, _, hS₂_diag, _, _, rfl⟩
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_sub, hT₂_symm.eq, hS₂_diag.isSymm.eq]

private lemma dotProduct_vecMulVec_mulVec {n : ℕ} (u a b w : Fin n → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec a b *ᵥ w) = (u ⬝ᵥ a) * (b ⬝ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private lemma dotProduct_vecMulVec_self {n : ℕ} (u x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
  rw [dotProduct_vecMulVec_mulVec, dotProduct_comm x u, sq]

private lemma dotProduct_symmPair_mulVec {n : ℕ} (i j : Fin n) (w : Fin n → ℝ) :
    w ⬝ᵥ ((Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j 1) +
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single i 1)) *ᵥ w) =
      2 * (w i * w j) := by
  classical
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec]
  have hdot : ∀ k : Fin n, (w ⬝ᵥ Pi.single k (1 : ℝ)) = w k := fun k ↦ by
    simp [dotProduct, Pi.single_apply]
  have hdot' : ∀ k : Fin n, (Pi.single k (1 : ℝ) ⬝ᵥ w) = w k := fun k ↦ by
    simp [dotProduct, Pi.single_apply]
  rw [hdot i, hdot j, hdot' i, hdot' j]
  ring

/-- Every matrix in $\mathcal{M}_2^{\mathrm{inc}}$ defines a valid incremental quadratic
constraint for `repeatedRelu`. -/
theorem relu_satisfiesIncQC_of_mem_incQcSet2 {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ incQcSet2 n) :
    SatisfiesIncQC M (repeatedRelu n) := by
  classical
  rcases mem_incQcSet2_iff.mp hM with ⟨T₂, S₂, hT₂_symm, hT₂_dh, hS₂_diag, hS₂_eq, hT₂_row, rfl⟩
  obtain ⟨lam, hlam_nonneg, hT₂_decomp⟩ :=
    doublyHyperdominant_zeroRowSum_eq_sum_rankOne hT₂_symm hT₂_dh hT₂_row
  let lam' : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 0 else lam i j
  have hlam'_nonneg : ∀ i j, 0 ≤ lam' i j := fun i j ↦ by
    dsimp [lam']
    split_ifs <;> [exact le_rfl; exact hlam_nonneg i j]
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    Matrix.vecMulVec (Pi.single i (1 : ℝ) - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
  have hT₂_eq : T₂ = ∑ i : Fin n, ∑ j : Fin n, lam' i j • E i j := by
    rw [hT₂_decomp]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [lam']
    split_ifs with hij
    · subst hij
      simp [E]
    · rfl
  let F : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j 1) +
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single i 1)
  have hS₂_sub_T₂ : S₂ - T₂ = ∑ i : Fin n, ∑ j : Fin n, lam' i j • F i j := by
    ext a b
    by_cases hab : a = b
    · subst hab
      have hS_diag : S₂ a a = T₂ a a := hS₂_eq a
      have hsub_zero : (S₂ - T₂) a a = 0 := by simp [hS_diag]
      have hF_zero : ∀ i j : Fin n, lam' i j * F i j a a = 0 := by
        intro i j
        dsimp [lam']
        split_ifs with hij
        · simp
        · have : F i j a a = 0 := by
            simp only [F, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply]
            by_cases hai : a = i <;> by_cases haj : a = j
            · exact absurd (hai.symm.trans haj) hij
            · simp [hai, hij]
            · simp [haj, Ne.symm hij]
            · simp [hai, haj]
          simp [this]
      simp only [hsub_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hF_zero i j
    · have hS_zero : S₂ a b = 0 := hS₂_diag hab
      rw [Matrix.sub_apply, hS_zero, zero_sub, hT₂_eq]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [lam']
      split_ifs with hij
      · simp
      · have hEF : -E i j a b = F i j a b := by
          simp only [E, F, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply,
            Matrix.add_apply]
          have h1 : (if a = i then (1 : ℝ) else 0) * (if b = i then 1 else 0) = 0 := by
            split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hab
            · simp
            · simp
            · simp
          have h2 : (if a = j then (1 : ℝ) else 0) * (if b = j then 1 else 0) = 0 := by
            split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hab
            · simp
            · simp
            · simp
          nlinarith
        rw [neg_mul_eq_mul_neg, hEF]
  rw [satisfiesIncQC_iff]
  intro v₁ v₂
  let dv : Fin n → ℝ := v₁ - v₂
  let dw : Fin n → ℝ := repeatedRelu n v₁ - repeatedRelu n v₂
  have hquad : Sum.elim dv dw ⬝ᵥ (Matrix.fromBlocks T₂ 0 0 (S₂ - T₂) *ᵥ Sum.elim dv dw) =
      dv ⬝ᵥ (T₂ *ᵥ dv) + dw ⬝ᵥ ((S₂ - T₂) *ᵥ dw) := by
    rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp
  have hT_quad : dv ⬝ᵥ (T₂ *ᵥ dv) =
      ∑ i : Fin n, ∑ j : Fin n, lam' i j * (dv i - dv j) ^ 2 := by
    rw [hT₂_eq]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [E]
    rw [dotProduct_vecMulVec_self]
    have hdot : (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ dv = dv i - dv j := by
      simp [dotProduct, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hdot]
  have hS_quad : dw ⬝ᵥ ((S₂ - T₂) *ᵥ dw) =
      ∑ i : Fin n, ∑ j : Fin n, lam' i j * (2 * (dw i * dw j)) := by
    rw [hS₂_sub_T₂]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_symmPair_mulVec]
  change 0 ≤ Sum.elim dv dw ⬝ᵥ (Matrix.fromBlocks T₂ 0 0 (S₂ - T₂) *ᵥ Sum.elim dv dw)
  rw [hquad, hT_quad, hS_quad, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← mul_add, ← mul_assoc]
  refine mul_nonneg (hlam'_nonneg i j) ?_
  simpa [dv, dw, repeatedRelu_apply] using scalar_relu_incQC_ineq (v₁ i) (v₂ i) (v₁ j) (v₂ j)

/-- Repeated ReLU satisfies all incremental quadratic constraints in
$\mathcal{M}_2^{\mathrm{inc}}$. -/
theorem relu_satisfiesIncQCSet_incQcSet2 (n : ℕ) :
    SatisfiesIncQCSet (incQcSet2 n) (repeatedRelu n) :=
  fun _ hM ↦ relu_satisfiesIncQC_of_mem_incQcSet2 hM

/-- $\mathcal{M}_2^{\mathrm{inc}} \subseteq \mathcal{M}_c^{\mathrm{inc}}$. -/
theorem incQcSet2_subset_completeIncQCSet (n : ℕ) :
    incQcSet2 n ⊆ completeIncQCSet n :=
  fun _ hM ↦ (relu_satisfiesIncQC_iff_mem_completeIncQCSet (isSymm_of_mem_incQcSet2 hM)).mp
    (relu_satisfiesIncQC_of_mem_incQcSet2 hM)

/-- Nontrivial $3 \times 3$ intended-domain witness in
$\mathcal{M}_2^{\mathrm{inc}} \cap \mathcal{M}_c^{\mathrm{inc}} \setminus
\mathcal{M}_1^{\mathrm{inc}}$. -/
theorem exists_nontrivial_mem_incQcSet2_fin_three :
    ∃ M₂ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ,
      M₂ ∈ incQcSet2 3 ∧ M₂ ∈ completeIncQCSet 3 ∧ M₂ ∉ incQcSet1 3 ∧
        SatisfiesIncQC M₂ (repeatedRelu 3) := by
  let T₂ : Matrix (Fin 3) (Fin 3) ℝ := ![![2, -1, -1], ![-1, 3, -2], ![-1, -2, 3]]
  let S₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 3]
  have hT₂_symm : T₂.IsSymm := by
    rw [Matrix.IsSymm]
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [T₂]
  have hT₂_row : ∀ i : Fin 3, ∑ k : Fin 3, T₂ i k = 0 := by
    intro i
    fin_cases i <;> simp [T₂, Fin.sum_univ_three] <;> norm_num
  have hT₂_dh : IsDoublyHyperdominant T₂ := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ (hT₂_row i).ge, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [T₂] at hij ⊢
    · fin_cases j <;> simp [T₂, Fin.sum_univ_three] <;> norm_num
  have hS₂_diag : S₂.IsDiag := Matrix.isDiag_diagonal _
  have hS₂_eq : ∀ i : Fin 3, S₂ i i = T₂ i i := by
    intro i
    fin_cases i <;> simp [S₂, T₂]
  let M₂ : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks T₂ 0 0 (S₂ - T₂)
  have hM₂_inc2 : M₂ ∈ incQcSet2 3 :=
    mem_incQcSet2_iff.mpr ⟨T₂, S₂, hT₂_symm, hT₂_dh, hS₂_diag, hS₂_eq, hT₂_row, rfl⟩
  have hM₂_comp : M₂ ∈ completeIncQCSet 3 := incQcSet2_subset_completeIncQCSet 3 hM₂_inc2
  have hM₂_not_inc1 : M₂ ∉ incQcSet1 3 := by
    intro h1
    rcases mem_incQcSet1_iff.mp h1 with ⟨T₁, _, _, hEq⟩
    have hentry := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inl 0)
    dsimp only [M₂] at hentry
    rw [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁] at hentry
    simp [T₂] at hentry
  exact ⟨M₂, hM₂_inc2, hM₂_comp, hM₂_not_inc1, relu_satisfiesIncQC_of_mem_incQcSet2 hM₂_inc2⟩

end

end Papers.arxiv_2407_06888
