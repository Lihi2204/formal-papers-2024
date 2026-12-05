module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Representation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Sparse ReLU Network Counts, Concatenation Bounds, ReLU Identity, and Vectorization

This module formalizes Section 4.1 (sparse $\ell_0$ parameter counts, concatenation bounds,
affine output post-processing, and explicit $\{-1, 1\}$-valued ReLU identity networks) together
with Section 4.2's column-major matrix vectorization/matricization and transpose-permutation
operations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_06834.nnzMatrix`, `Papers.arxiv_2404_06834.nnzVec`,
  `Papers.arxiv_2404_06834.layerNnz`, `Papers.arxiv_2404_06834.nnzLayer`,
  `Papers.arxiv_2404_06834.nnzCount`, `Papers.arxiv_2404_06834.layerNnz_le_paramCount`,
  `Papers.arxiv_2404_06834.nnzCount_le_paramCount`: layerwise and total $\ell_0$ non-zero
  parameter counts and dense-capacity bounds.
* `Papers.arxiv_2404_06834.realizeRelu`, `Papers.arxiv_2404_06834.realizeReluAt`,
  `Papers.arxiv_2404_06834.continuous_realizeRelu`,
  `Papers.arxiv_2404_06834.realizeReluAt_comp`: Euclidean ReLU realizations.
* `Papers.arxiv_2404_06834.IsRowAtMostOneNonzero`,
  `Papers.arxiv_2404_06834.IsColAtMostOneNonzero`,
  `Papers.arxiv_2404_06834.nnzCount_colSparse_comp_le`,
  `Papers.arxiv_2404_06834.nnzCount_singleRow_comp_le`,
  `Papers.arxiv_2404_06834.nnzCount_equivMatrix_comp`,
  `Papers.arxiv_2404_06834.scaleShiftLastLayer`,
  `Papers.arxiv_2404_06834.nnzCount_scaleShiftLastLayer_le`,
  `Papers.arxiv_2404_06834.nnzCount_comp_rowSparse_le`,
  `Papers.arxiv_2404_06834.dupMatrix`, `Papers.arxiv_2404_06834.dup₂Matrix`:
  concatenation sparsity preservation and block duplication matrices.
* `Papers.arxiv_2404_06834.reluIdNet`, `Papers.arxiv_2404_06834.HasUnitSignedParams`,
  `Papers.arxiv_2404_06834.length_reluIdNet`, `Papers.arxiv_2404_06834.realizeRelu_reluIdNet`,
  `Papers.arxiv_2404_06834.nnzCount_reluIdNet_le`,
  `Papers.arxiv_2404_06834.hasUnitSignedParams_reluIdNet`:
  explicit $\{-1, 1\}$-valued ReLU identity networks.
* `Papers.arxiv_2404_06834.colMajorEquiv`, `Papers.arxiv_2404_06834.vecMat`,
  `Papers.arxiv_2404_06834.matrVec`, `Papers.arxiv_2404_06834.nnzVec_vecMat_one`,
  `Papers.arxiv_2404_06834.norm_sq_vecMat`, `Papers.arxiv_2404_06834.opNorm_le_norm_vecMat`,
  `Papers.arxiv_2404_06834.norm_vecMat_le_sqrt_mul_opNorm`,
  `Papers.arxiv_2404_06834.transposePermMatrix`,
  `Papers.arxiv_2404_06834.matrVec_realizeRelu_transposePermMatrix_comp`:
  column-major matrix vectorization/matricization, Frobenius-spectral inequalities, and
  transpose-permutation invariance.

## Source correspondence

* Section 4.1, Definition 1: `nnzMatrix`, `nnzVec`, `layerNnz`, `nnzLayer`, `nnzCount`,
  `realizeRelu`, `realizeReluAt`.
* Section 4.1, Definition 2 and Lemma 1 (`lemma: M of concatenation`):
  `IsColAtMostOneNonzero`, `IsRowAtMostOneNonzero`, `nnzLayer_singleRow_comp_le`,
  `nnzCount_singleRow_comp_le`, `nnzLayer_colSparse_comp_le`, `nnzCount_colSparse_comp_le`,
  `scaleShiftLastLayer`, `nnzLayer_comp_rowSparse_le`, `nnzCount_comp_rowSparse_le`,
  `dupMatrix`, `dup₂Matrix`.
* Section 4.1, Lemma 2: `reluIdNet`, `HasUnitSignedParams`, `realizeRelu_reluIdNet`,
  `nnzCount_reluIdNet_le`, `hasUnitSignedParams_reluIdNet`.
* Section 4.2, Definition 5: `colMajorEquiv`, `vecMat`, `matrVec`, `transposePermMatrix`,
  `matrVec_realizeRelu_transposePermMatrix_comp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_06834

/-! ### Sparse $\ell_0$ Parameter Counts and Euclidean ReLU Realizations -/

/-- Number of nonzero entries $\|W\|_0$ of a real $m \times n$ matrix. -/
noncomputable def nnzMatrix {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  {p : Fin m × Fin n | W p.1 p.2 ≠ 0}.ncard

lemma nnzMatrix_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    nnzMatrix W = {p : Fin m × Fin n | W p.1 p.2 ≠ 0}.ncard := rfl

/-- Number of nonzero entries $\|b\|_0$ of a vector $b \in \mathbb{R}^m$. -/
noncomputable def nnzVec {m : ℕ} (b : Fin m → ℝ) : ℕ :=
  {i : Fin m | b i ≠ 0}.ncard

lemma nnzVec_def {m : ℕ} (b : Fin m → ℝ) : nnzVec b = {i : Fin m | b i ≠ 0}.ncard := rfl

/-- Number of nonzero parameters $\|W\|_0 + \|b\|_0$ of a single affine layer. -/
noncomputable def layerNnz {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℕ :=
  nnzMatrix L.weight + nnzVec L.bias

lemma layerNnz_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    layerNnz L = nnzMatrix L.weight + nnzVec L.bias := rfl

@[simp, grind =] lemma layerNnz_mk {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) :
    layerNnz ⟨W, b⟩ = nnzMatrix W + nnzVec b := rfl

lemma nnzVec_eq_sum_ite {m : ℕ} (b : Fin m → ℝ) :
    nnzVec b = ∑ i : Fin m, if b i ≠ 0 then 1 else 0 := by
  classical
  have hset : ({i : Fin m | b i ≠ 0} : Set (Fin m)) =
      ↑(Finset.univ.filter fun i : Fin m ↦ b i ≠ 0) := by ext i; simp
  rw [nnzVec_def, hset, Set.ncard_coe_finset, Finset.card_filter]

lemma nnzMatrix_eq_sum_ite {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    nnzMatrix W = ∑ i : Fin m, ∑ j : Fin n, if W i j ≠ 0 then 1 else 0 := by
  classical
  have hset : ({p : Fin m × Fin n | W p.1 p.2 ≠ 0} : Set (Fin m × Fin n)) =
      ↑(Finset.univ.filter fun p : Fin m × Fin n ↦ W p.1 p.2 ≠ 0) := by ext p; simp
  rw [nnzMatrix_def, hset, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type]

@[simp, grind =] lemma nnzVec_zero {m : ℕ} : nnzVec (0 : Fin m → ℝ) = 0 := by
  simp [nnzVec_eq_sum_ite]

@[simp, grind =] lemma nnzMatrix_zero {m n : ℕ} : nnzMatrix (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [nnzMatrix_eq_sum_ite]

@[grind =] lemma layerNnz_zero {m n : ℕ} :
    layerNnz (⟨0, 0⟩ : NeuralNetwork.AffineLayer m n) = 0 := by simp [layerNnz]

lemma nnzVec_le_dim {m : ℕ} (b : Fin m → ℝ) : nnzVec b ≤ m := by
  classical
  calc nnzVec b = ∑ i : Fin m, if b i ≠ 0 then 1 else 0 := nnzVec_eq_sum_ite b
    _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = m := by simp

lemma nnzMatrix_le_mul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : nnzMatrix W ≤ m * n := by
  classical
  calc nnzMatrix W = ∑ i : Fin m, ∑ j : Fin n, if W i j ≠ 0 then 1 else 0 := nnzMatrix_eq_sum_ite W
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, 1 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = m * n := by simp

/-- The $\ell_0$ non-zero count of any affine layer is bounded by its dense parameter capacity. -/
theorem layerNnz_le_paramCount {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    layerNnz L ≤ L.paramCount := by
  rw [layerNnz_def, NeuralNetwork.AffineLayer.paramCount_eq]
  linarith [nnzMatrix_le_mul L.weight, nnzVec_le_dim L.bias]

@[simp, grind =] lemma nnzMatrix_one (n : ℕ) : nnzMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = n := by
  classical
  rw [nnzMatrix_eq_sum_ite]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, if (1 : Matrix (Fin n) (Fin n) ℝ) i j ≠ 0 then 1 else 0) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne' hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]; simp

lemma nnzVec_add_le {m : ℕ} (u v : Fin m → ℝ) : nnzVec (u + v) ≤ nnzVec u + nnzVec v := by
  classical
  rw [nnzVec_eq_sum_ite, nnzVec_eq_sum_ite, nnzVec_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hu : u i = 0 <;> by_cases hv : v i = 0 <;> split_ifs <;> simp_all

lemma nnzVec_smul_le {m : ℕ} (c : ℝ) (v : Fin m → ℝ) : nnzVec (c • v) ≤ nnzVec v := by
  classical
  rw [nnzVec_eq_sum_ite, nnzVec_eq_sum_ite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h₁ h₂
  · rfl
  · exact False.elim (h₁ (by simp [not_not.mp h₂]))
  · exact Nat.zero_le _
  · rfl

lemma nnzMatrix_smul_le {m n : ℕ} (c : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    nnzMatrix (c • W) ≤ nnzMatrix W := by
  classical
  rw [nnzMatrix_eq_sum_ite, nnzMatrix_eq_sum_ite]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₁ h₂
  · rfl
  · exact False.elim (h₁ (by simp [not_not.mp h₂]))
  · exact Nat.zero_le _
  · rfl

@[simp, grind =] lemma nnzMatrix_transpose {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    nnzMatrix Wᵀ = nnzMatrix W := by
  classical rw [nnzMatrix_eq_sum_ite, nnzMatrix_eq_sum_ite, Finset.sum_comm]; rfl

@[simp, grind =] lemma nnzVec_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (v : Fin n → ℝ) :
    nnzVec (v ∘ e) = nnzVec v := by
  classical
  rw [nnzVec_eq_sum_ite, nnzVec_eq_sum_ite]
  exact Equiv.sum_comp e fun i ↦ if v i ≠ 0 then 1 else 0

@[simp, grind =] lemma nnzMatrix_submatrix_equiv {m n m' n' : ℕ}
    (er : Fin m' ≃ Fin m) (ec : Fin n' ≃ Fin n) (W : Matrix (Fin m) (Fin n) ℝ) :
    nnzMatrix (W.submatrix er ec) = nnzMatrix W := by
  classical
  rw [nnzMatrix_eq_sum_ite, nnzMatrix_eq_sum_ite]
  refine (Equiv.sum_comp er fun i ↦ ∑ j : Fin n', if W i (ec j) ≠ 0 then 1 else 0).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp ec fun j ↦ if W i j ≠ 0 then 1 else 0

/-- Number of nonzero parameters $M_{i+1}(\Phi)$ in the $i$-th affine layer ($0$-indexed) of $\Phi$,
returning $0$ for $i \ge \Phi.\mathrm{length}$. -/
noncomputable def nnzLayer (Φ : NeuralNetwork.ANN) (i : ℕ) : ℕ :=
  if i < Φ.length then layerNnz (Φ.layerAt i) else 0

lemma nnzLayer_def (Φ : NeuralNetwork.ANN) (i : ℕ) :
    nnzLayer Φ i = if i < Φ.length then layerNnz (Φ.layerAt i) else 0 := rfl

lemma nnzLayer_of_lt {Φ : NeuralNetwork.ANN} {i : ℕ} (hi : i < Φ.length) :
    nnzLayer Φ i = layerNnz (Φ.layerAt i) := ite_eq_left hi

lemma nnzLayer_eq_zero_of_le {Φ : NeuralNetwork.ANN} {i : ℕ} (hi : Φ.length ≤ i) :
    nnzLayer Φ i = 0 := ite_eq_right (not_lt.mpr hi)

private lemma layerNnz_chain_layerAt_of_le {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    ∀ {i : ℕ}, c.length ≤ i → layerNnz (c.layerAt i) = 0 := by
  induction c with
  | single _ => rintro (_ | _) hi <;> [simp at hi; exact layerNnz_zero]
  | cons _ _ ih => rintro (_ | _) hi <;> [simp at hi; exact ih (by simp at hi; omega)]

/-- The 0-indexed layerwise nonzero count agrees with `layerNnz (Φ.layerAt i)` for every `i`. -/
theorem nnzLayer_eq_layerNnz (Φ : NeuralNetwork.ANN) (i : ℕ) :
    nnzLayer Φ i = layerNnz (Φ.layerAt i) := by
  rw [nnzLayer_def]; split_ifs with hi
  · rfl
  · exact (layerNnz_chain_layerAt_of_le Φ.chain (not_lt.mp hi)).symm

@[simp, grind =] lemma nnzLayer_mk_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (i : ℕ) :
    nnzLayer (NeuralNetwork.ANN.mk m n (NeuralNetwork.ANNChain.single L)) i =
      if i = 0 then layerNnz L else 0 := by cases i <;> simp [nnzLayer_def]

@[simp, grind =] lemma nnzLayer_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (i : ℕ) :
    nnzLayer (NeuralNetwork.ANN.single L) i = if i = 0 then layerNnz L else 0 :=
  nnzLayer_mk_single L i

@[simp, grind =] lemma nnzLayer_mk_cons_zero {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    nnzLayer (NeuralNetwork.ANN.mk m n (NeuralNetwork.ANNChain.cons head tail)) 0 =
      layerNnz head := by simp [nnzLayer_eq_layerNnz]

@[simp, grind =] lemma nnzLayer_mk_cons_succ {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (i : ℕ) :
    nnzLayer (NeuralNetwork.ANN.mk m n (NeuralNetwork.ANNChain.cons head tail)) (i + 1) =
      nnzLayer (NeuralNetwork.ANN.mk k n tail) i := by simp [nnzLayer_eq_layerNnz]

@[simp, grind =] lemma nnzLayer_mk_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : NeuralNetwork.ANNChain m n) (i : ℕ) :
    nnzLayer (NeuralNetwork.ANN.mk m' n' (c.cast hm hn)) i =
      nnzLayer (NeuralNetwork.ANN.mk m n c) i := by subst hm; subst hn; rfl

/-- Total number of nonzero parameters $M(\Phi) := \sum_{i=0}^{L(\Phi)-1} M_{i+1}(\Phi)$. -/
noncomputable def nnzCount (Φ : NeuralNetwork.ANN) : ℕ :=
  ∑ i ∈ Finset.range Φ.length, nnzLayer Φ i

lemma nnzCount_def (Φ : NeuralNetwork.ANN) :
    nnzCount Φ = ∑ i ∈ Finset.range Φ.length, nnzLayer Φ i := rfl

@[simp, grind =] lemma nnzCount_mk_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nnzCount (NeuralNetwork.ANN.mk m n (NeuralNetwork.ANNChain.single L)) = layerNnz L := by
  simp [nnzCount_def]

@[simp, grind =] lemma nnzCount_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nnzCount (NeuralNetwork.ANN.single L) = layerNnz L := nnzCount_mk_single L

@[simp, grind =] lemma nnzCount_mk_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    nnzCount (NeuralNetwork.ANN.mk m n (NeuralNetwork.ANNChain.cons head tail)) =
      layerNnz head + nnzCount (NeuralNetwork.ANN.mk k n tail) := by
  rw [nnzCount_def, NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons,
    Finset.sum_range_succ', add_comm]; simp [nnzCount_def]

@[simp, grind =] lemma nnzCount_mk_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : NeuralNetwork.ANNChain m n) :
    nnzCount (NeuralNetwork.ANN.mk m' n' (c.cast hm hn)) =
      nnzCount (NeuralNetwork.ANN.mk m n c) := by subst hm; subst hn; rfl

@[simp, grind =] lemma nnzCount_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    nnzCount (NeuralNetwork.ANN.affineANN W b) = nnzMatrix W + nnzVec b := by
  rw [NeuralNetwork.ANN.affineANN_def, nnzCount_single, layerNnz_mk]

@[simp, grind =] lemma nnzCount_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    nnzCount (NeuralNetwork.ANN.matrixANN W) = nnzMatrix W := by
  rw [NeuralNetwork.ANN.matrixANN_def, nnzCount_affineANN, nnzVec_zero, add_zero]

lemma nnzLayer_le_dimAt_mul {Φ : NeuralNetwork.ANN} {i : ℕ} (hi : i < Φ.length) :
    nnzLayer Φ i ≤ Φ.dimAt (i + 1) * (Φ.dimAt i + 1) := by
  rw [nnzLayer_of_lt hi]; simpa using layerNnz_le_paramCount (Φ.layerAt i)

/-- Total $\ell_0$ non-zero parameter count `nnzCount Φ` never exceeds `Φ.paramCount`. -/
theorem nnzCount_le_paramCount (Φ : NeuralNetwork.ANN) : nnzCount Φ ≤ Φ.paramCount := by
  rw [nnzCount_def, NeuralNetwork.ANN.paramCount_eq_sum_dimAt]
  exact Finset.sum_le_sum fun i hi ↦ nnzLayer_le_dimAt_mul (Finset.mem_range.mp hi)

/-- Euclidean ReLU realization $R(\Phi) : \mathbb{R}^{n_0} \to \mathbb{R}^{n_L}$ of $\Phi$. -/
def realizeRelu (Φ : NeuralNetwork.ANN)
    (x : EuclideanSpace ℝ (Fin Φ.inDim)) : EuclideanSpace ℝ (Fin Φ.outDim) :=
  WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp)

lemma realizeRelu_def (Φ : NeuralNetwork.ANN) (x : EuclideanSpace ℝ (Fin Φ.inDim)) :
    realizeRelu Φ x = WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp) := rfl

@[simp, grind =] lemma ofLp_realizeRelu (Φ : NeuralNetwork.ANN)
    (x : EuclideanSpace ℝ (Fin Φ.inDim)) :
    (realizeRelu Φ x).ofLp = Φ.realize NeuralNetwork.relu x.ofLp := rfl

lemma max_zero_eq_relu (x : ℝ) : max 0 x = NeuralNetwork.relu x := max_comm 0 x

/-- Dimension-transported Euclidean ReLU realization along `hin : Φ.inDim = m` and
`hout : Φ.outDim = n`. -/
def realizeReluAt (Φ : NeuralNetwork.ANN) {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Φ.realizeAt NeuralNetwork.relu hin hout x.ofLp)

lemma realizeReluAt_def (Φ : NeuralNetwork.ANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : EuclideanSpace ℝ (Fin m)) :
    realizeReluAt Φ hin hout x = WithLp.toLp 2 (Φ.realizeAt NeuralNetwork.relu hin hout x.ofLp) :=
  rfl

@[simp, grind =] lemma ofLp_realizeReluAt (Φ : NeuralNetwork.ANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : EuclideanSpace ℝ (Fin m)) :
    (realizeReluAt Φ hin hout x).ofLp = Φ.realizeAt NeuralNetwork.relu hin hout x.ofLp := rfl

@[simp, grind =] lemma realizeReluAt_rfl (Φ : NeuralNetwork.ANN)
    (x : EuclideanSpace ℝ (Fin Φ.inDim)) : realizeReluAt Φ rfl rfl x = realizeRelu Φ x := rfl

/-- The Euclidean ReLU realization `realizeRelu Φ` is continuous. -/
theorem continuous_realizeRelu (Φ : NeuralNetwork.ANN) : Continuous (realizeRelu Φ) :=
  (PiLp.continuous_toLp 2 _).comp
    ((Φ.continuous_realize NeuralNetwork.continuous_relu).comp (PiLp.continuous_ofLp 2 _))

/-- The dimension-transported Euclidean ReLU realization `realizeReluAt Φ hin hout` is
continuous. -/
theorem continuous_realizeReluAt (Φ : NeuralNetwork.ANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) : Continuous (realizeReluAt Φ hin hout) :=
  (PiLp.continuous_toLp 2 _).comp
    ((Φ.continuous_realizeAt NeuralNetwork.continuous_relu hin hout).comp
      (PiLp.continuous_ofLp 2 _))

/-- Functoriality of Euclidean ReLU realization under serial composition `Φ₁.comp Φ₂ h`. -/
@[simp, grind =] theorem realizeRelu_comp (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    (x : EuclideanSpace ℝ (Fin Φ₂.inDim)) :
    realizeRelu (Φ₁.comp Φ₂ h) x =
      realizeRelu Φ₁ (WithLp.toLp 2 (NeuralNetwork.castVec h (realizeRelu Φ₂ x).ofLp)) := by
  apply PiLp.ext; intro i
  change ((Φ₁.comp Φ₂ h).realize NeuralNetwork.relu x.ofLp) i =
    (Φ₁.realize NeuralNetwork.relu
      (NeuralNetwork.castVec h (Φ₂.realize NeuralNetwork.relu x.ofLp))) i
  rw [NeuralNetwork.ANN.realize_comp]

/-- Dimension-transported functoriality of `realizeReluAt` under serial composition. -/
theorem realizeReluAt_comp (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    {d₀ d₁ d₂ : ℕ} (hin₂ : Φ₂.inDim = d₀) (hout₂ : Φ₂.outDim = d₁)
    (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂) (x : EuclideanSpace ℝ (Fin d₀)) :
    realizeReluAt (Φ₁.comp Φ₂ h) hin₂ hout₁ x =
      realizeReluAt Φ₁ hin₁ hout₁ (realizeReluAt Φ₂ hin₂ hout₂ x) := by
  apply PiLp.ext; intro i
  exact congrFun (NeuralNetwork.ANN.realizeAt_comp Φ₁ Φ₂ h NeuralNetwork.relu
    hin₂ hout₂ hin₁ hout₁ x.ofLp) i

/-! ### Concatenation Sparsity Bounds and Output-Layer Rescaling -/

/-- Predicate asserting that every row of a matrix $W$ has at most one nonzero entry. -/
def IsRowAtMostOneNonzero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, {j : Fin n | W i j ≠ 0}.Subsingleton

lemma isRowAtMostOneNonzero_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    IsRowAtMostOneNonzero W ↔ ∀ i : Fin m, {j : Fin n | W i j ≠ 0}.Subsingleton := Iff.rfl

lemma isRowAtMostOneNonzero_iff {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    IsRowAtMostOneNonzero W ↔
      ∀ (i : Fin m) {j₁ j₂ : Fin n}, W i j₁ ≠ 0 → W i j₂ ≠ 0 → j₁ = j₂ :=
  ⟨fun h i _ _ h₁ h₂ ↦ h i h₁ h₂, fun h i _ h₁ _ h₂ ↦ h i h₁ h₂⟩

/-- Predicate asserting that every column of a matrix $W$ has at most one nonzero entry. -/
def IsColAtMostOneNonzero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, {i : Fin m | W i j ≠ 0}.Subsingleton

lemma isColAtMostOneNonzero_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    IsColAtMostOneNonzero W ↔ ∀ j : Fin n, {i : Fin m | W i j ≠ 0}.Subsingleton := Iff.rfl

lemma isColAtMostOneNonzero_iff {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    IsColAtMostOneNonzero W ↔
      ∀ (j : Fin n) {i₁ i₂ : Fin m}, W i₁ j ≠ 0 → W i₂ j ≠ 0 → i₁ = i₂ :=
  ⟨fun h j _ _ h₁ h₂ ↦ h j h₁ h₂, fun h j _ h₁ _ h₂ ↦ h j h₁ h₂⟩

lemma isColAtMostOneNonzero_iff_transpose {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    IsColAtMostOneNonzero W ↔ IsRowAtMostOneNonzero Wᵀ := Iff.rfl

lemma isColAtMostOneNonzero_singleRow {n : ℕ} (W : Matrix (Fin 1) (Fin n) ℝ) :
    IsColAtMostOneNonzero W := by
  rw [isColAtMostOneNonzero_iff]; intro _ i₁ i₂ _ _; exact Subsingleton.elim i₁ i₂

lemma isColAtMostOneNonzero_smul_one (n : ℕ) (c : ℝ) :
    IsColAtMostOneNonzero (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [isColAtMostOneNonzero_iff]; intro j i₁ i₂ h₁ h₂
  have hi₁ : i₁ = j := by by_contra hne; exact h₁ (by simp [Matrix.one_apply_ne hne])
  have hi₂ : i₂ = j := by by_contra hne; exact h₂ (by simp [Matrix.one_apply_ne hne])
  exact hi₁.trans hi₂.symm

lemma isRowAtMostOneNonzero_smul_one (n : ℕ) (c : ℝ) :
    IsRowAtMostOneNonzero (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have h := (isColAtMostOneNonzero_iff_transpose (c • (1 : Matrix (Fin n) (Fin n) ℝ))).mp
    (isColAtMostOneNonzero_smul_one n c)
  simpa using h

private lemma nnzMatrix_mul_le_of_colSparse {m k n : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : IsColAtMostOneNonzero W) (A : Matrix (Fin k) (Fin n) ℝ) :
    nnzMatrix (W * A) ≤ nnzMatrix A := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : W * A = 0 := by ext i j; simp [Matrix.mul_apply]
    simp [hzero]
  · let S : Set (Fin m × Fin n) := {p | (W * A) p.1 p.2 ≠ 0}
    let T : Set (Fin k × Fin n) := {q | A q.1 q.2 ≠ 0}
    have hex : ∀ p ∈ S, ∃ r : Fin k, W p.1 r ≠ 0 ∧ A r p.2 ≠ 0 := fun p hp ↦ by
      have hp' : (∑ r : Fin k, W p.1 r * A r p.2) ≠ 0 := hp
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
      exact ⟨r, left_ne_zero_of_mul hr, right_ne_zero_of_mul hr⟩
    let g : Fin m × Fin n → Fin k × Fin n := fun p ↦
      if hp : p ∈ S then (Classical.choose (hex p hp), p.2) else (⟨0, hk⟩, p.2)
    have hmaps : Set.MapsTo g S T := fun p hp ↦ by
      simpa [g, hp, T] using (Classical.choose_spec (hex p hp)).2
    have hinj : Set.InjOn g S := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hs₁ := Classical.choose_spec (hex p₁ hp₁)
      have hs₂ := Classical.choose_spec (hex p₂ hp₂)
      simp only [g, hp₁, hp₂, ↓reduceDIte, Prod.mk.injEq] at heq
      rw [← heq.1] at hs₂
      exact Prod.ext ((isColAtMostOneNonzero_iff W).mp hW _ hs₁.1 hs₂.1) heq.2
    rw [nnzMatrix_def, nnzMatrix_def]
    exact Nat.cast_le.mp (by
      rw [Set.coe_ncard_eq_encard, Set.coe_ncard_eq_encard]
      exact Set.encard_le_encard_of_injOn hmaps hinj)

private lemma nnzVec_mulVec_le_of_colSparse {m k : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : IsColAtMostOneNonzero W) (b : Fin k → ℝ) :
    nnzVec (W.mulVec b) ≤ nnzVec b := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : W.mulVec b = 0 := by ext i; simp [Matrix.mulVec, dotProduct]
    simp [hzero]
  · let S : Set (Fin m) := {i | W.mulVec b i ≠ 0}
    let T : Set (Fin k) := {r | b r ≠ 0}
    have hex : ∀ i ∈ S, ∃ r : Fin k, W i r ≠ 0 ∧ b r ≠ 0 := fun i hi ↦ by
      have hi' : (∑ r : Fin k, W i r * b r) ≠ 0 := hi
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
      exact ⟨r, left_ne_zero_of_mul hr, right_ne_zero_of_mul hr⟩
    let g : Fin m → Fin k := fun i ↦ if hi : i ∈ S then Classical.choose (hex i hi) else ⟨0, hk⟩
    have hmaps : Set.MapsTo g S T := fun i hi ↦ by
      simpa [g, hi, T] using (Classical.choose_spec (hex i hi)).2
    have hinj : Set.InjOn g S := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have hs₁ := Classical.choose_spec (hex i₁ hi₁)
      have hs₂ := Classical.choose_spec (hex i₂ hi₂)
      simp only [g, hi₁, hi₂, ↓reduceDIte] at heq
      rw [← heq] at hs₂
      exact (isColAtMostOneNonzero_iff W).mp hW _ hs₁.1 hs₂.1
    rw [nnzVec_def, nnzVec_def]
    exact Nat.cast_le.mp (by
      rw [Set.coe_ncard_eq_encard, Set.coe_ncard_eq_encard]
      exact Set.encard_le_encard_of_injOn hmaps hinj)

private lemma nnzMatrix_mul_le_of_rowSparse {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    {W : Matrix (Fin k) (Fin n) ℝ} (hW : IsRowAtMostOneNonzero W) :
    nnzMatrix (A * W) ≤ nnzMatrix A := by
  rw [← nnzMatrix_transpose (A * W), Matrix.transpose_mul, ← nnzMatrix_transpose A]
  exact nnzMatrix_mul_le_of_colSparse ((isColAtMostOneNonzero_iff_transpose Wᵀ).mpr hW) Aᵀ

private lemma layerNnz_matrix_comp_le_of_colSparse {d k m : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : IsColAtMostOneNonzero W) (L : NeuralNetwork.AffineLayer d k) :
    layerNnz ((⟨W, 0⟩ : NeuralNetwork.AffineLayer k m).comp L) ≤ layerNnz L := by
  rw [layerNnz_def, NeuralNetwork.AffineLayer.weight_comp,
    NeuralNetwork.AffineLayer.bias_comp, add_zero, layerNnz_def]
  exact Nat.add_le_add (nnzMatrix_mul_le_of_colSparse hW L.weight)
    (nnzVec_mulVec_le_of_colSparse hW L.bias)

private lemma layerNnz_comp_matrix_le_of_rowSparse {n m r : ℕ}
    (L : NeuralNetwork.AffineLayer m r) {W : Matrix (Fin m) (Fin n) ℝ}
    (hW : IsRowAtMostOneNonzero W) :
    layerNnz (L.comp (⟨W, 0⟩ : NeuralNetwork.AffineLayer n m)) ≤ layerNnz L := by
  rw [layerNnz_def, NeuralNetwork.AffineLayer.weight_comp,
    NeuralNetwork.AffineLayer.bias_comp, Matrix.mulVec_zero, zero_add, layerNnz_def]
  exact Nat.add_le_add_right (nnzMatrix_mul_le_of_rowSparse L.weight hW) _

private lemma nnzLayer_single_comp_chain_of_lt {d k m : ℕ} (Lw : NeuralNetwork.AffineLayer k m) :
    ∀ (c : NeuralNetwork.ANNChain d k) {i : ℕ}, i + 1 < c.length →
      nnzLayer (NeuralNetwork.ANN.mk d m ((NeuralNetwork.ANNChain.single Lw).comp c)) i =
        nnzLayer (NeuralNetwork.ANN.mk d k c) i
  | NeuralNetwork.ANNChain.single _, _, hi => by simp at hi
  | NeuralNetwork.ANNChain.cons _ _, 0, _ => by simp
  | NeuralNetwork.ANNChain.cons _ tail, i + 1, hi => by
    simp only [NeuralNetwork.ANNChain.comp_cons, nnzLayer_mk_cons_succ]
    exact nnzLayer_single_comp_chain_of_lt Lw tail (by simp at hi; omega)

/-- All non-final layers (`i + 1 < Φ.length`) are unchanged under postcomposition by
`matrixANN W`. -/
theorem nnzLayer_matrixANN_comp_of_lt {m nL : ℕ} (W : Matrix (Fin m) (Fin nL) ℝ)
    (Φ : NeuralNetwork.ANN) (h : (NeuralNetwork.ANN.matrixANN W).inDim = Φ.outDim)
    {i : ℕ} (hi : i + 1 < Φ.length) :
    nnzLayer ((NeuralNetwork.ANN.matrixANN W).comp Φ h) i = nnzLayer Φ i := by
  rcases Φ with ⟨d, k, c⟩; change nL = k at h; subst h
  exact nnzLayer_single_comp_chain_of_lt ⟨W, 0⟩ c hi

private lemma nnzLayer_colSparse_comp_chain_le {d k m : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : IsColAtMostOneNonzero W) :
    ∀ (c : NeuralNetwork.ANNChain d k) (i : ℕ),
      nnzLayer (NeuralNetwork.ANN.mk d m
        ((NeuralNetwork.ANNChain.single ⟨W, 0⟩).comp c)) i ≤
        nnzLayer (NeuralNetwork.ANN.mk d k c) i
  | NeuralNetwork.ANNChain.single L, i => by
    simp only [NeuralNetwork.ANNChain.comp_single, NeuralNetwork.ANNChain.prependComp_single,
      nnzLayer_mk_single]
    split_ifs <;> [exact layerNnz_matrix_comp_le_of_colSparse hW L; exact le_rfl]
  | NeuralNetwork.ANNChain.cons _ _, 0 => by simp
  | NeuralNetwork.ANNChain.cons _ tail, i + 1 => by
    simp only [NeuralNetwork.ANNChain.comp_cons, nnzLayer_mk_cons_succ]
    exact nnzLayer_colSparse_comp_chain_le hW tail i

/-- **Column-sparse left-multiplication bound**: postcomposing $\Phi$ with a column-sparse
`matrixANN W` does not increase any layer's $\ell_0$ count. -/
theorem nnzLayer_colSparse_comp_le {m nL : ℕ} {W : Matrix (Fin m) (Fin nL) ℝ}
    (hW : IsColAtMostOneNonzero W) (Φ : NeuralNetwork.ANN)
    (h : (NeuralNetwork.ANN.matrixANN W).inDim = Φ.outDim) (i : ℕ) :
    nnzLayer ((NeuralNetwork.ANN.matrixANN W).comp Φ h) i ≤ nnzLayer Φ i := by
  rcases Φ with ⟨d, k, c⟩; change nL = k at h; subst h
  exact nnzLayer_colSparse_comp_chain_le hW c i

/-- Total $\ell_0$ parameter bound for postcomposition with a column-sparse matrix `W`. -/
theorem nnzCount_colSparse_comp_le {m nL : ℕ} {W : Matrix (Fin m) (Fin nL) ℝ}
    (hW : IsColAtMostOneNonzero W) (Φ : NeuralNetwork.ANN)
    (h : (NeuralNetwork.ANN.matrixANN W).inDim = Φ.outDim) :
    nnzCount ((NeuralNetwork.ANN.matrixANN W).comp Φ h) ≤ nnzCount Φ := by
  have hlen : ((NeuralNetwork.ANN.matrixANN W).comp Φ h).length = Φ.length := by
    rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]; omega
  rw [nnzCount_def, nnzCount_def, hlen]
  exact Finset.sum_le_sum fun i _ ↦ nnzLayer_colSparse_comp_le hW Φ h i

/-- Layerwise $\ell_0$ parameter bound for postcomposition with a single-row matrix `W`. -/
theorem nnzLayer_singleRow_comp_le {nL : ℕ} (W : Matrix (Fin 1) (Fin nL) ℝ)
    (Φ : NeuralNetwork.ANN) (h : (NeuralNetwork.ANN.matrixANN W).inDim = Φ.outDim) (i : ℕ) :
    nnzLayer ((NeuralNetwork.ANN.matrixANN W).comp Φ h) i ≤ nnzLayer Φ i :=
  nnzLayer_colSparse_comp_le (isColAtMostOneNonzero_singleRow W) Φ h i

/-- Total $\ell_0$ parameter bound for postcomposition with a single-row matrix `W`. -/
theorem nnzCount_singleRow_comp_le {nL : ℕ} (W : Matrix (Fin 1) (Fin nL) ℝ)
    (Φ : NeuralNetwork.ANN) (h : (NeuralNetwork.ANN.matrixANN W).inDim = Φ.outDim) :
    nnzCount ((NeuralNetwork.ANN.matrixANN W).comp Φ h) ≤ nnzCount Φ :=
  nnzCount_colSparse_comp_le (isColAtMostOneNonzero_singleRow W) Φ h

/-- Scalar multiplication `ANN.scalarMul r Φ` does not increase total $\ell_0$ parameter count. -/
theorem nnzCount_scalarMul_le (r : ℝ) (Φ : NeuralNetwork.ANN) :
    nnzCount (NeuralNetwork.ANN.scalarMul r Φ) ≤ nnzCount Φ :=
  nnzCount_colSparse_comp_le (isColAtMostOneNonzero_smul_one Φ.outDim r) Φ _

private lemma layerNnz_equiv_comp {d k m : ℕ} (e : Fin m ≃ Fin k)
    (L : NeuralNetwork.AffineLayer d k) :
    layerNnz ((⟨(e.toPEquiv.toMatrix : Matrix (Fin m) (Fin k) ℝ), 0⟩ :
      NeuralNetwork.AffineLayer k m).comp L) = layerNnz L := by
  rw [layerNnz_def, NeuralNetwork.AffineLayer.weight_comp,
    NeuralNetwork.AffineLayer.bias_comp, add_zero, layerNnz_def,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_toPEquiv_mulVec]
  change nnzMatrix (L.weight.submatrix e (Equiv.refl _)) + nnzVec (L.bias ∘ e) = _
  rw [nnzMatrix_submatrix_equiv, nnzVec_comp_equiv]

private lemma nnzLayer_equiv_comp_chain {d k m : ℕ} (e : Fin m ≃ Fin k) :
    ∀ (c : NeuralNetwork.ANNChain d k) (i : ℕ),
      nnzLayer (NeuralNetwork.ANN.mk d m
        ((NeuralNetwork.ANNChain.single
          ⟨(e.toPEquiv.toMatrix : Matrix (Fin m) (Fin k) ℝ), 0⟩).comp c)) i =
        nnzLayer (NeuralNetwork.ANN.mk d k c) i
  | NeuralNetwork.ANNChain.single L, i => by
    simp [NeuralNetwork.ANNChain.comp_single, layerNnz_equiv_comp e L]
  | NeuralNetwork.ANNChain.cons _ _, 0 => by simp
  | NeuralNetwork.ANNChain.cons _ tail, i + 1 => by
    simp only [NeuralNetwork.ANNChain.comp_cons, nnzLayer_mk_cons_succ]
    exact nnzLayer_equiv_comp_chain e tail i

/-- Postcomposing by an index-bijection matrix preserves every layer's $\ell_0$ count. -/
theorem nnzLayer_equivMatrix_comp {m nL : ℕ} (e : Fin m ≃ Fin nL) (Φ : NeuralNetwork.ANN)
    (h : (NeuralNetwork.ANN.matrixANN (e.toPEquiv.toMatrix : Matrix (Fin m) (Fin nL) ℝ)).inDim =
      Φ.outDim) (i : ℕ) :
    nnzLayer ((NeuralNetwork.ANN.matrixANN
      (e.toPEquiv.toMatrix : Matrix (Fin m) (Fin nL) ℝ)).comp Φ h) i = nnzLayer Φ i := by
  rcases Φ with ⟨d, k, c⟩; change nL = k at h; subst h
  exact nnzLayer_equiv_comp_chain e c i

/-- Postcomposing by an index-bijection matrix preserves total $\ell_0$ parameter count. -/
@[simp, grind =] theorem nnzCount_equivMatrix_comp {m nL : ℕ} (e : Fin m ≃ Fin nL)
    (Φ : NeuralNetwork.ANN)
    (h : (NeuralNetwork.ANN.matrixANN (e.toPEquiv.toMatrix : Matrix (Fin m) (Fin nL) ℝ)).inDim =
      Φ.outDim) :
    nnzCount ((NeuralNetwork.ANN.matrixANN
      (e.toPEquiv.toMatrix : Matrix (Fin m) (Fin nL) ℝ)).comp Φ h) = nnzCount Φ := by
  have hlen : ((NeuralNetwork.ANN.matrixANN
      (e.toPEquiv.toMatrix : Matrix (Fin m) (Fin nL) ℝ)).comp Φ h).length = Φ.length := by
    rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]; omega
  rw [nnzCount_def, nnzCount_def, hlen]
  exact Finset.sum_congr rfl fun i _ ↦ nnzLayer_equivMatrix_comp e Φ h i

/-- Postcomposing by a permutation matrix preserves total $\ell_0$ parameter count. -/
@[grind =] theorem nnzCount_permMatrix_comp {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Φ : NeuralNetwork.ANN)
    (h : (NeuralNetwork.ANN.matrixANN (σ.permMatrix ℝ)).inDim = Φ.outDim) :
    nnzCount ((NeuralNetwork.ANN.matrixANN (σ.permMatrix ℝ)).comp Φ h) = nnzCount Φ :=
  nnzCount_equivMatrix_comp σ Φ h

/-- Rescale and shift the final affine layer `(W_L, b_L)` of a chain to
`(lam • W_L, lam • b_L + c)`. -/
def scaleShiftChain {m n : ℕ} (lam : ℝ) (c : Fin n → ℝ) :
    NeuralNetwork.ANNChain m n → NeuralNetwork.ANNChain m n
  | NeuralNetwork.ANNChain.single L =>
    NeuralNetwork.ANNChain.single ⟨lam • L.weight, lam • L.bias + c⟩
  | NeuralNetwork.ANNChain.cons head tail =>
    NeuralNetwork.ANNChain.cons head (scaleShiftChain lam c tail)

/-- Replace the output layer `(W_L, b_L)` of $\Phi$ by $(\lambda W_L, \lambda b_L + c)$. -/
def scaleShiftLastLayer (Φ : NeuralNetwork.ANN) (lam : ℝ) (c : Fin Φ.outDim → ℝ) :
    NeuralNetwork.ANN :=
  ⟨Φ.inDim, Φ.outDim, scaleShiftChain lam c Φ.chain⟩

@[simp, grind =] lemma inDim_scaleShiftLastLayer (Φ : NeuralNetwork.ANN) (lam : ℝ)
    (c : Fin Φ.outDim → ℝ) : (scaleShiftLastLayer Φ lam c).inDim = Φ.inDim := rfl

@[simp, grind =] lemma outDim_scaleShiftLastLayer (Φ : NeuralNetwork.ANN) (lam : ℝ)
    (c : Fin Φ.outDim → ℝ) : (scaleShiftLastLayer Φ lam c).outDim = Φ.outDim := rfl

private lemma length_scaleShiftChain {m n : ℕ} (lam : ℝ) (c : Fin n → ℝ) :
    ∀ ch : NeuralNetwork.ANNChain m n, (scaleShiftChain lam c ch).length = ch.length
  | NeuralNetwork.ANNChain.single _ => rfl
  | NeuralNetwork.ANNChain.cons _ tail => congrArg Nat.succ (length_scaleShiftChain lam c tail)

/-- Rescaling and shifting the output layer preserves network depth. -/
@[simp, grind =] theorem length_scaleShiftLastLayer (Φ : NeuralNetwork.ANN) (lam : ℝ)
    (c : Fin Φ.outDim → ℝ) : (scaleShiftLastLayer Φ lam c).length = Φ.length :=
  length_scaleShiftChain lam c Φ.chain

private lemma realize_scaleShiftChain {m n : ℕ} (lam : ℝ) (c : Fin n → ℝ) (a : ℝ → ℝ) :
    ∀ (ch : NeuralNetwork.ANNChain m n) (x : Fin m → ℝ),
      (scaleShiftChain lam c ch).realize a x = lam • ch.realize a x + c
  | NeuralNetwork.ANNChain.single _, _ => by
    simp [scaleShiftChain, NeuralNetwork.AffineLayer.eval_def, Matrix.smul_mulVec, smul_add,
      add_assoc]
  | NeuralNetwork.ANNChain.cons _ tail, _ => realize_scaleShiftChain lam c a tail _

/-- Coordinate realization of `scaleShiftLastLayer Φ lam c` equals `lam • Φ.realize a x + c`. -/
@[simp, grind =] theorem realize_scaleShiftLastLayer (Φ : NeuralNetwork.ANN) (lam : ℝ)
    (c : Fin Φ.outDim → ℝ) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    (scaleShiftLastLayer Φ lam c).realize a x = lam • Φ.realize a x + c := by
  rcases Φ with ⟨m, n, ch⟩; exact realize_scaleShiftChain lam c a ch x

/-- Euclidean ReLU realization of `scaleShiftLastLayer Φ lam c` equals
`lam • realizeRelu Φ x + WithLp.toLp 2 c`. -/
@[simp, grind =] theorem realizeRelu_scaleShiftLastLayer (Φ : NeuralNetwork.ANN) (lam : ℝ)
    (c : Fin Φ.outDim → ℝ) (x : EuclideanSpace ℝ (Fin Φ.inDim)) :
    realizeRelu (scaleShiftLastLayer Φ lam c) x = lam • realizeRelu Φ x + WithLp.toLp 2 c := by
  apply PiLp.ext; intro i
  change ((scaleShiftLastLayer Φ lam c).realize NeuralNetwork.relu x.ofLp) i =
    (lam • Φ.realize NeuralNetwork.relu x.ofLp + c) i
  rw [realize_scaleShiftLastLayer]

private lemma nnzCount_scaleShiftChain_le {m n : ℕ} (lam : ℝ) (c : Fin n → ℝ) :
    ∀ ch : NeuralNetwork.ANNChain m n,
      nnzCount (NeuralNetwork.ANN.mk m n (scaleShiftChain lam c ch)) ≤
        nnzCount (NeuralNetwork.ANN.mk m n ch) + nnzVec c
  | NeuralNetwork.ANNChain.single L => by
    simp only [scaleShiftChain, nnzCount_mk_single, layerNnz_def]
    have hW := nnzMatrix_smul_le lam L.weight
    have hb := (nnzVec_add_le (lam • L.bias) c).trans
      (Nat.add_le_add_right (nnzVec_smul_le lam L.bias) _)
    omega
  | NeuralNetwork.ANNChain.cons _ tail => by
    simp only [scaleShiftChain, nnzCount_mk_cons, add_assoc]
    exact Nat.add_le_add_left (nnzCount_scaleShiftChain_le lam c tail) _

/-- Total $\ell_0$ bound for output-layer affine rescaling and shift. -/
theorem nnzCount_scaleShiftLastLayer_le (Φ : NeuralNetwork.ANN) (lam : ℝ) (c : Fin Φ.outDim → ℝ) :
    nnzCount (scaleShiftLastLayer Φ lam c) ≤ nnzCount Φ + nnzVec c := by
  rcases Φ with ⟨m, n, ch⟩; exact nnzCount_scaleShiftChain_le lam c ch

/-- All layers after index `0` are unchanged under precomposition by `matrixANN W`. -/
theorem nnzLayer_comp_matrixANN_succ (Φ : NeuralNetwork.ANN) {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (h : Φ.inDim = (NeuralNetwork.ANN.matrixANN W).outDim)
    (i : ℕ) :
    nnzLayer (Φ.comp (NeuralNetwork.ANN.matrixANN W) h) (i + 1) = nnzLayer Φ (i + 1) := by
  rcases Φ with ⟨d, p, c⟩; change d = m at h; subst h
  change nnzLayer (NeuralNetwork.ANN.mk n p (c.prependComp ⟨W, 0⟩)) (i + 1) =
    nnzLayer (NeuralNetwork.ANN.mk d p c) (i + 1)
  cases c <;> simp

/-- Precomposing $\Phi$ with a row-sparse `matrixANN W` does not increase any layer's $\ell_0$
count. -/
theorem nnzLayer_comp_rowSparse_le (Φ : NeuralNetwork.ANN) {m n : ℕ}
    {W : Matrix (Fin m) (Fin n) ℝ} (hW : IsRowAtMostOneNonzero W)
    (h : Φ.inDim = (NeuralNetwork.ANN.matrixANN W).outDim) (i : ℕ) :
    nnzLayer (Φ.comp (NeuralNetwork.ANN.matrixANN W) h) i ≤ nnzLayer Φ i := by
  cases i with
  | zero =>
    rcases Φ with ⟨d, p, c⟩; change d = m at h; subst h
    change nnzLayer (NeuralNetwork.ANN.mk n p (c.prependComp ⟨W, 0⟩)) 0 ≤
      nnzLayer (NeuralNetwork.ANN.mk d p c) 0
    cases c with
    | single L => simpa using layerNnz_comp_matrix_le_of_rowSparse L hW
    | cons head _ => simpa using layerNnz_comp_matrix_le_of_rowSparse head hW
  | succ j => exact le_of_eq (nnzLayer_comp_matrixANN_succ Φ W h j)

/-- Precomposing $\Phi$ with a row-sparse `matrixANN W` does not increase total $\ell_0$ parameter
count. -/
theorem nnzCount_comp_rowSparse_le (Φ : NeuralNetwork.ANN) {m n : ℕ}
    {W : Matrix (Fin m) (Fin n) ℝ} (hW : IsRowAtMostOneNonzero W)
    (h : Φ.inDim = (NeuralNetwork.ANN.matrixANN W).outDim) :
    nnzCount (Φ.comp (NeuralNetwork.ANN.matrixANN W) h) ≤ nnzCount Φ := by
  have hlen : (Φ.comp (NeuralNetwork.ANN.matrixANN W) h).length = Φ.length := by
    rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]; omega
  rw [nnzCount_def, nnzCount_def, hlen]
  exact Finset.sum_le_sum fun i _ ↦ nnzLayer_comp_rowSparse_le Φ hW h i

/-- Vertical block-duplication matrix $[I_d; \dots; I_d] \in \mathbb{R}^{(k d) \times d}$. -/
def dupMatrix (k d : ℕ) : Matrix (Fin (k * d)) (Fin d) ℝ :=
  NeuralNetwork.ANN.extensionMatrix d k

@[simp, grind =] lemma mulVec_dupMatrix (k d : ℕ) (x : Fin d → ℝ) :
    (dupMatrix k d).mulVec x = NeuralNetwork.concatVec (fun _ : Fin k ↦ x) :=
  NeuralNetwork.ANN.mulVec_extensionMatrix d k x

/-- Every row of the vertical block-duplication matrix `dupMatrix k d` has at most one nonzero
entry. -/
theorem isRowAtMostOneNonzero_dupMatrix (k d : ℕ) : IsRowAtMostOneNonzero (dupMatrix k d) := by
  rw [isRowAtMostOneNonzero_iff]; intro idx j₁ j₂ h₁ h₂
  have hrow : ∀ j : Fin d, dupMatrix k d idx j =
      NeuralNetwork.concatVec (fun _ : Fin k ↦ Pi.single j (1 : ℝ)) idx := fun j ↦ by
    rw [← mulVec_dupMatrix k d (Pi.single j (1 : ℝ)), Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hrow j₁] at h₁
  rw [hrow j₂] at h₂
  obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [NeuralNetwork.concatVec_apply] at h₁ h₂
  have hs₁ : j₁ = s := by
    by_contra hne
    exact h₁ (by simp [Pi.single_eq_of_ne (Ne.symm hne)])
  have hs₂ : j₂ = s := by
    by_contra hne
    exact h₂ (by simp [Pi.single_eq_of_ne (Ne.symm hne)])
  exact hs₁.trans hs₂.symm

/-- Binary duplication matrix $[I_d; I_d] \in \mathbb{R}^{(d + d) \times d}$. -/
def dup₂Matrix (d : ℕ) : Matrix (Fin (d + d)) (Fin d) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ if i₁ = j then 1 else 0)
    (fun i₂ ↦ if i₂ = j then 1 else 0) i

@[simp, grind =] lemma dup₂Matrix_castAdd {d : ℕ} (i₁ j : Fin d) :
    dup₂Matrix d (Fin.castAdd d i₁) j = if i₁ = j then 1 else 0 := by
  simp [dup₂Matrix]

@[simp, grind =] lemma dup₂Matrix_addNat {d : ℕ} (i₂ j : Fin d) :
    dup₂Matrix d (i₂.addNat d) j = if i₂ = j then 1 else 0 := by
  simp only [dup₂Matrix, Matrix.of_apply]
  rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]

@[simp, grind =] lemma mulVec_dup₂Matrix (d : ℕ) (x : Fin d → ℝ) :
    (dup₂Matrix d).mulVec x = Fin.append x x := by
  ext i; cases i using Fin.addCases with
  | left i₁ => simp [Matrix.mulVec, dotProduct]
  | right i₂ =>
    simp only [Fin.natAdd_eq_addNat, Matrix.mulVec, dotProduct]
    rw [← Fin.natAdd_eq_addNat, Fin.append_right]
    simp

/-- Every row of the binary duplication matrix `dup₂Matrix d` has at most one nonzero entry. -/
theorem isRowAtMostOneNonzero_dup₂Matrix (d : ℕ) : IsRowAtMostOneNonzero (dup₂Matrix d) := by
  rw [isRowAtMostOneNonzero_iff]; intro i j₁ j₂ h₁ h₂
  cases i using Fin.addCases with
  | left i₁ =>
    simp only [dup₂Matrix_castAdd, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h₁ h₂
    exact h₁.symm.trans h₂
  | right i₂ =>
    simp only [Fin.natAdd_eq_addNat, dup₂Matrix_addNat, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at h₁ h₂
    exact h₁.symm.trans h₂

/-! ### Explicit $\{-1, 1\}$-Valued ReLU Identity Networks -/

/-- Input splitting matrix $[I_n; -I_n] \in \mathbb{R}^{(n + n) \times n}$. -/
def posNegInMatrix (n : ℕ) : Matrix (Fin (n + n)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ if i₁ = j then (1 : ℝ) else 0)
    (fun i₂ ↦ if i₂ = j then (-1 : ℝ) else 0) i

/-- Output recombination matrix $[I_n, -I_n] \in \mathbb{R}^{n \times (n + n)}$. -/
def posNegOutMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + n)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ if i = j₁ then (1 : ℝ) else 0)
    (fun j₂ ↦ if i = j₂ then (-1 : ℝ) else 0) j

@[simp, grind =] lemma posNegInMatrix_castAdd {n : ℕ} (i₁ j : Fin n) :
    posNegInMatrix n (Fin.castAdd n i₁) j = if i₁ = j then 1 else 0 := by
  simp [posNegInMatrix]

@[simp, grind =] lemma posNegInMatrix_addNat {n : ℕ} (i₂ j : Fin n) :
    posNegInMatrix n (i₂.addNat n) j = if i₂ = j then -1 else 0 := by
  simp only [posNegInMatrix, Matrix.of_apply]
  rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]

@[simp, grind =] lemma posNegOutMatrix_castAdd {n : ℕ} (i j₁ : Fin n) :
    posNegOutMatrix n i (Fin.castAdd n j₁) = if i = j₁ then 1 else 0 := by
  simp [posNegOutMatrix]

@[simp, grind =] lemma posNegOutMatrix_addNat {n : ℕ} (i j₂ : Fin n) :
    posNegOutMatrix n i (j₂.addNat n) = if i = j₂ then -1 else 0 := by
  simp only [posNegOutMatrix, Matrix.of_apply]
  rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]

@[simp, grind =] lemma mulVec_posNegInMatrix (n : ℕ) (x : Fin n → ℝ) :
    (posNegInMatrix n).mulVec x = Fin.append x (-x) := by
  ext i; cases i using Fin.addCases with
  | left i₁ => simp [Matrix.mulVec, dotProduct]
  | right i₂ =>
    simp only [Fin.natAdd_eq_addNat, Matrix.mulVec, dotProduct]
    rw [← Fin.natAdd_eq_addNat, Fin.append_right]
    simp

@[simp, grind =] lemma mulVec_posNegOutMatrix (n : ℕ) (u v : Fin n → ℝ) :
    (posNegOutMatrix n).mulVec (Fin.append u v) = u - v := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have hL : (∑ j₁ : Fin n, posNegOutMatrix n i (Fin.castAdd n j₁) *
      Fin.append u v (Fin.castAdd n j₁)) = u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j₁ _ hij; simp [hij.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hR : (∑ j₂ : Fin n, posNegOutMatrix n i (Fin.natAdd n j₂) *
      Fin.append u v (Fin.natAdd n j₂)) = -v i := by
    rw [Finset.sum_eq_single i]
    · rw [Fin.append_right, Fin.natAdd_eq_addNat, posNegOutMatrix_addNat]; simp
    · intro j₂ _ hij; simp [hij.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hL, hR, Pi.sub_apply, sub_eq_add_neg]

@[simp, grind =] lemma nnzMatrix_posNegInMatrix (n : ℕ) : nnzMatrix (posNegInMatrix n) = 2 * n := by
  classical
  rw [nnzMatrix_eq_sum_ite, Fin.sum_univ_add]
  have h₁ : ∀ i₁ : Fin n,
      (∑ j : Fin n, if posNegInMatrix n (Fin.castAdd n i₁) j ≠ 0 then 1 else 0) = 1 := fun i₁ ↦ by
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact (h (Finset.mem_univ i₁)).elim
  have h₂ : ∀ i₂ : Fin n,
      (∑ j : Fin n, if posNegInMatrix n (Fin.natAdd n i₂) j ≠ 0 then 1 else 0) = 1 := fun i₂ ↦ by
    rw [Finset.sum_eq_single i₂]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact (h (Finset.mem_univ i₂)).elim
  have hs₁ : (∑ i₁ : Fin n, ∑ j : Fin n,
      if posNegInMatrix n (Fin.castAdd n i₁) j ≠ 0 then 1 else 0) = n := by
    rw [Finset.sum_congr rfl fun i₁ _ ↦ h₁ i₁]; simp
  have hs₂ : (∑ i₂ : Fin n, ∑ j : Fin n,
      if posNegInMatrix n (Fin.natAdd n i₂) j ≠ 0 then 1 else 0) = n := by
    rw [Finset.sum_congr rfl fun i₂ _ ↦ h₂ i₂]; simp
  rw [hs₁, hs₂, two_mul]

@[simp, grind =] lemma nnzMatrix_posNegOutMatrix (n : ℕ) :
    nnzMatrix (posNegOutMatrix n) = 2 * n := by
  have htr : (posNegOutMatrix n)ᵀ = posNegInMatrix n := by
    ext j i; cases j using Fin.addCases with
    | left j₁ => simp [Matrix.transpose_apply, eq_comm]
    | right j₂ => simp [Matrix.transpose_apply, eq_comm]
  rw [← nnzMatrix_transpose, htr, nnzMatrix_posNegInMatrix]

/-- Tail chain of `k` intermediate $(n + n) \times (n + n)$ identity layers followed by
`posNegOutMatrix n`. -/
def reluIdTailChain (n : ℕ) : ℕ → NeuralNetwork.ANNChain (n + n) n
  | 0 => NeuralNetwork.ANNChain.single ⟨posNegOutMatrix n, 0⟩
  | k + 1 =>
    NeuralNetwork.ANNChain.cons ⟨(1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ), 0⟩
      (reluIdTailChain n k)

@[simp, grind =] lemma length_reluIdTailChain (n : ℕ) :
    ∀ k : ℕ, (reluIdTailChain n k).length = k + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (length_reluIdTailChain n k)

private lemma realize_reluIdTailChain (n : ℕ) :
    ∀ (k : ℕ) {u v : Fin n → ℝ}, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (reluIdTailChain n k).realize NeuralNetwork.relu (Fin.append u v) = u - v
  | 0, _, _, _, _ => by simp [reluIdTailChain, NeuralNetwork.AffineLayer.eval_def]
  | k + 1, u, v, hu, hv => by
    have hact : NeuralNetwork.multidimAct NeuralNetwork.relu
        ((⟨(1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ), 0⟩ :
          NeuralNetwork.AffineLayer (n + n) (n + n)).eval (Fin.append u v)) =
        Fin.append u v := by
      ext idx; cases idx using Fin.addCases with
      | left i₁ =>
        simp [NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.relu_eq_self_of_nonneg (hu i₁)]
      | right i₂ =>
        rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
          Matrix.one_mulVec, Fin.append_right]
        change NeuralNetwork.relu (v i₂ + 0) = v i₂
        rw [add_zero]
        exact NeuralNetwork.relu_eq_self_of_nonneg (hv i₂)
    simp only [reluIdTailChain, NeuralNetwork.ANNChain.realize_cons, hact]
    exact realize_reluIdTailChain n k hu hv

private lemma nnzCount_reluIdTailChain (n : ℕ) :
    ∀ k : ℕ, nnzCount (NeuralNetwork.ANN.mk (n + n) n (reluIdTailChain n k)) = 2 * n * (k + 1)
  | 0 => by simp [reluIdTailChain]
  | k + 1 => by
    simp only [reluIdTailChain, nnzCount_mk_cons, layerNnz_mk, nnzMatrix_one, nnzVec_zero,
      add_zero, nnzCount_reluIdTailChain n k]; ring

/-- Explicit ReLU identity network $\Phi_{n, L}^{\mathrm{Id}}$ on $\mathbb{R}^n$ of target depth
$L$ (exact when $L \ge 1$) with $\{-1, 1\}$-valued nonzero entries and
$M(\Phi_{n, L}^{\mathrm{Id}}) \le 2 n L$. -/
def reluIdNet (n L : ℕ) : NeuralNetwork.ANN :=
  ⟨n, n, if L = 1 then NeuralNetwork.ANNChain.single ⟨(1 : Matrix (Fin n) (Fin n) ℝ), 0⟩
    else NeuralNetwork.ANNChain.cons ⟨posNegInMatrix n, 0⟩ (reluIdTailChain n (L - 2))⟩

@[simp, grind =] lemma inDim_reluIdNet (n L : ℕ) : (reluIdNet n L).inDim = n := rfl
@[simp, grind =] lemma outDim_reluIdNet (n L : ℕ) : (reluIdNet n L).outDim = n := rfl

/-- Depth of `reluIdNet n L` equals `L` whenever `1 ≤ L`. -/
@[simp, grind =] theorem length_reluIdNet (n L : ℕ) (hL : 1 ≤ L) :
    (reluIdNet n L).length = L := by
  simp only [reluIdNet, NeuralNetwork.ANN.length_mk]; split_ifs with h1
  · simp [h1]
  · rw [NeuralNetwork.ANNChain.length_cons, length_reluIdTailChain]; omega

/-- Coordinate realization of `reluIdNet n L` under ReLU activation is the identity on
`Fin n → ℝ`. -/
@[simp, grind =] theorem realize_reluIdNet (n L : ℕ) (x : Fin n → ℝ) :
    (reluIdNet n L).realize NeuralNetwork.relu x = x := by
  simp only [reluIdNet, NeuralNetwork.ANN.realize_mk]; split_ifs with h1
  · simp [NeuralNetwork.AffineLayer.eval_def]
  · simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.AffineLayer.eval_def,
      mulVec_posNegInMatrix, add_zero, NeuralNetwork.multidimAct_append]
    rw [realize_reluIdTailChain n (L - 2)
      (u := NeuralNetwork.multidimAct NeuralNetwork.relu x)
      (v := NeuralNetwork.multidimAct NeuralNetwork.relu (-x))
      (fun i ↦ NeuralNetwork.relu_nonneg (x i))
      (fun i ↦ NeuralNetwork.relu_nonneg ((-x) i))]
    ext i; exact NeuralNetwork.relu_sub_relu_neg (x i)

/-- Euclidean ReLU realization of `reluIdNet n L` is the identity on `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =] theorem realizeRelu_reluIdNet (n L : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : realizeRelu (reluIdNet n L) x = x := by
  apply PiLp.ext; intro i; exact congrFun (realize_reluIdNet n L x.ofLp) i

/-- Exact $\ell_0$ parameter count of `reluIdNet n 1`. -/
@[simp, grind =] theorem nnzCount_reluIdNet_one (n : ℕ) :
    nnzCount (reluIdNet n 1) = n := by simp [reluIdNet]

/-- Exact $\ell_0$ parameter count of `reluIdNet n L` for `2 ≤ L`. -/
theorem nnzCount_reluIdNet_of_two_le (n : ℕ) {L : ℕ} (hL2 : 2 ≤ L) :
    nnzCount (reluIdNet n L) = 2 * n * L := by
  have hne : L ≠ 1 := by omega
  simp only [reluIdNet, hne, ↓reduceIte, nnzCount_mk_cons, layerNnz_mk,
    nnzMatrix_posNegInMatrix, nnzVec_zero, add_zero, nnzCount_reluIdTailChain]
  calc 2 * n + 2 * n * (L - 2 + 1) = 2 * n * (L - 2 + 1 + 1) := by ring
    _ = 2 * n * L := by rw [show L - 2 + 1 + 1 = L by omega]

/-- Upper bound `nnzCount (reluIdNet n L) ≤ 2 * n * L` for all `L ≥ 1`. -/
theorem nnzCount_reluIdNet_le (n L : ℕ) (hL : 1 ≤ L) :
    nnzCount (reluIdNet n L) ≤ 2 * n * L := by
  by_cases h1 : L = 1
  · subst h1; simp; omega
  · rw [nnzCount_reluIdNet_of_two_le n (by omega)]

/-- Predicate asserting that every nonzero weight/bias entry of every layer lies in $\{-1, 1\}$. -/
def HasUnitSignedParams (Φ : NeuralNetwork.ANN) : Prop :=
  ∀ k < Φ.length,
    (∀ i j, (Φ.layerAt k).weight i j ≠ 0 → (Φ.layerAt k).weight i j ∈ ({-1, 1} : Set ℝ)) ∧
    (∀ i, (Φ.layerAt k).bias i ≠ 0 → (Φ.layerAt k).bias i ∈ ({-1, 1} : Set ℝ))

lemma hasUnitSignedParams_def (Φ : NeuralNetwork.ANN) :
    HasUnitSignedParams Φ ↔
      ∀ k < Φ.length,
        (∀ i j, (Φ.layerAt k).weight i j ≠ 0 → (Φ.layerAt k).weight i j ∈ ({-1, 1} : Set ℝ)) ∧
        (∀ i, (Φ.layerAt k).bias i ≠ 0 → (Φ.layerAt k).bias i ∈ ({-1, 1} : Set ℝ)) := Iff.rfl

private lemma unitSigned_one {d : ℕ} (i j : Fin d) (h : (1 : Matrix (Fin d) (Fin d) ℝ) i j ≠ 0) :
    (1 : Matrix (Fin d) (Fin d) ℝ) i j ∈ ({-1, 1} : Set ℝ) := by
  by_cases hij : i = j
  · subst hij; simp
  · exact False.elim (h (Matrix.one_apply_ne hij))

private lemma unitSigned_posNegIn {n : ℕ} (i : Fin (n + n)) (j : Fin n)
    (h : posNegInMatrix n i j ≠ 0) : posNegInMatrix n i j ∈ ({-1, 1} : Set ℝ) := by
  cases i using Fin.addCases with
  | left i₁ =>
    by_cases hij : i₁ = j
    · subst hij; simp
    · exact False.elim (h (by simp [hij]))
  | right i₂ =>
    rw [Fin.natAdd_eq_addNat] at h ⊢
    by_cases hij : i₂ = j
    · subst hij; simp
    · exact False.elim (h (by simp [hij]))

private lemma unitSigned_posNegOut {n : ℕ} (i : Fin n) (j : Fin (n + n))
    (h : posNegOutMatrix n i j ≠ 0) : posNegOutMatrix n i j ∈ ({-1, 1} : Set ℝ) := by
  cases j using Fin.addCases with
  | left j₁ =>
    by_cases hij : i = j₁
    · subst hij; simp
    · exact False.elim (h (by simp [hij]))
  | right j₂ =>
    rw [Fin.natAdd_eq_addNat] at h ⊢
    by_cases hij : i = j₂
    · subst hij; simp
    · exact False.elim (h (by simp [hij]))

private lemma hasUnitSignedParams_reluIdTailChain (n : ℕ) :
    ∀ k : ℕ, HasUnitSignedParams (NeuralNetwork.ANN.mk (n + n) n (reluIdTailChain n k))
  | 0 => fun r hr ↦ by
    have hr0 : r = 0 := by simp [reluIdTailChain] at hr; omega
    subst hr0; exact ⟨fun i j h ↦ unitSigned_posNegOut i j h, fun _ h ↦ False.elim (h rfl)⟩
  | k + 1 => fun r hr ↦ match r with
    | 0 => ⟨fun i j h ↦ unitSigned_one i j h, fun _ h ↦ False.elim (h rfl)⟩
    | r' + 1 => hasUnitSignedParams_reluIdTailChain n k r' (by
        simp only [reluIdTailChain, NeuralNetwork.ANN.length_mk,
          NeuralNetwork.ANNChain.length_cons] at hr
        simpa using Nat.lt_of_succ_lt_succ hr)

/-- Every nonzero weight and bias of `reluIdNet n L` belongs to `{-1, 1}`. -/
theorem hasUnitSignedParams_reluIdNet (n L : ℕ) :
    HasUnitSignedParams (reluIdNet n L) := by
  unfold reluIdNet
  by_cases h1 : L = 1
  · subst h1; intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ⟨fun i j h ↦ unitSigned_one i j h, fun _ h ↦ False.elim (h rfl)⟩
  · simp only [h1, ↓reduceIte]; intro k hk
    cases k with
    | zero => exact ⟨fun i j h ↦ unitSigned_posNegIn i j h, fun _ h ↦ False.elim (h rfl)⟩
    | succ k' => exact hasUnitSignedParams_reluIdTailChain n (L - 2) k' (by
        simp only [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons] at hk
        simpa using Nat.lt_of_succ_lt_succ hk)

/-! ### Column-Major Matrix Vectorization and Matricization -/

/-- Column-major index bijection `(j, i) ↦ j * n + i` from `Fin k × Fin n` to `Fin (n * k)`. -/
def colMajorEquiv (n k : ℕ) : Fin k × Fin n ≃ Fin (n * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k n))

@[simp, grind =] lemma val_colMajorEquiv {n k : ℕ} (j : Fin k) (i : Fin n) :
    (colMajorEquiv n k (j, i)).val = n * j.val + i.val := by
  simp [colMajorEquiv]; ring

/-- Column-major vectorization $\mathrm{vec}(A) \in \mathbb{R}^{n k}$ of $A \in
\mathbb{R}^{n \times k}$. -/
def vecMat {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) : EuclideanSpace ℝ (Fin (n * k)) :=
  WithLp.toLp 2 fun idx ↦ A ((colMajorEquiv n k).symm idx).2 ((colMajorEquiv n k).symm idx).1

/-- Column-major matricization $\mathrm{matr}(v) \in \mathbb{R}^{n \times k}$ of
$v \in \mathbb{R}^{n k}$. -/
def matrVec {n k : ℕ} (v : EuclideanSpace ℝ (Fin (n * k))) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ v (colMajorEquiv n k (j, i))

@[simp, grind =] lemma vecMat_apply_colMajorEquiv {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (j : Fin k) (i : Fin n) : vecMat A (colMajorEquiv n k (j, i)) = A i j := by
  change A ((colMajorEquiv n k).symm (colMajorEquiv n k (j, i))).2
    ((colMajorEquiv n k).symm (colMajorEquiv n k (j, i))).1 = A i j
  rw [Equiv.symm_apply_apply]

@[simp, grind =] lemma matrVec_apply {n k : ℕ} (v : EuclideanSpace ℝ (Fin (n * k)))
    (i : Fin n) (j : Fin k) : matrVec v i j = v (colMajorEquiv n k (j, i)) := rfl

/-- `matrVec` is a left inverse to `vecMat`. -/
@[simp, grind =] theorem matrVec_vecMat {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    matrVec (vecMat A) = A := by ext i j; simp

/-- `vecMat` is a left inverse to `matrVec`. -/
@[simp, grind =] theorem vecMat_matrVec {n k : ℕ} (v : EuclideanSpace ℝ (Fin (n * k))) :
    vecMat (matrVec v) = v := by
  apply PiLp.ext; intro idx
  obtain ⟨⟨j, i⟩, rfl⟩ := (colMajorEquiv n k).surjective idx
  exact vecMat_apply_colMajorEquiv (matrVec v) j i

@[simp, grind =] lemma vecMat_zero (n k : ℕ) : vecMat (0 : Matrix (Fin n) (Fin k) ℝ) = 0 :=
  PiLp.ext fun _ ↦ rfl

@[simp, grind =] lemma matrVec_zero (n k : ℕ) :
    matrVec (0 : EuclideanSpace ℝ (Fin (n * k))) = 0 := by ext i j; rfl

@[simp, grind =] lemma vecMat_add {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) :
    vecMat (A + B) = vecMat A + vecMat B := PiLp.ext fun _ ↦ rfl

@[simp, grind =] lemma matrVec_add {n k : ℕ} (u v : EuclideanSpace ℝ (Fin (n * k))) :
    matrVec (u + v) = matrVec u + matrVec v := by ext i j; rfl

@[simp, grind =] lemma vecMat_sub {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) :
    vecMat (A - B) = vecMat A - vecMat B := PiLp.ext fun _ ↦ rfl

@[simp, grind =] lemma matrVec_sub {n k : ℕ} (u v : EuclideanSpace ℝ (Fin (n * k))) :
    matrVec (u - v) = matrVec u - matrVec v := by ext i j; rfl

@[simp, grind =] lemma vecMat_smul {n k : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
    vecMat (c • A) = c • vecMat A := PiLp.ext fun _ ↦ rfl

@[simp, grind =] lemma matrVec_smul {n k : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin (n * k))) :
    matrVec (c • v) = c • matrVec v := by ext i j; rfl

/-- Sparsity of the vectorized identity matrix: $\|\mathrm{vec}(I_n)\|_0 = n$. -/
@[simp, grind =] theorem nnzVec_vecMat_one (n : ℕ) :
    nnzVec (vecMat (1 : Matrix (Fin n) (Fin n) ℝ)).ofLp = n := by
  classical
  rw [nnzVec_eq_sum_ite, ← Equiv.sum_comp (colMajorEquiv n n), Fintype.sum_prod_type]
  have hcol : ∀ j : Fin n,
      (∑ i : Fin n, if (vecMat (1 : Matrix (Fin n) (Fin n) ℝ)).ofLp
        (colMajorEquiv n n (j, i)) ≠ 0 then 1 else 0) = 1 := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · have h1 : (vecMat (1 : Matrix (Fin n) (Fin n) ℝ)).ofLp (colMajorEquiv n n (j, j)) = 1 := by
        simp [vecMat_apply_colMajorEquiv]
      rw [h1]; simp
    · intro i _ hij
      have h0 : (vecMat (1 : Matrix (Fin n) (Fin n) ℝ)).ofLp (colMajorEquiv n n (j, i)) = 0 := by
        simp [vecMat_apply_colMajorEquiv, Matrix.one_apply_ne hij]
      rw [h0]; simp
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [Finset.sum_congr rfl fun j _ ↦ hcol j]; simp

/-- Squared Euclidean norm of `vecMat A` equals the Frobenius norm squared of `A`. -/
theorem norm_sq_vecMat {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    ‖vecMat A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin k, (A i j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp (colMajorEquiv n k),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecMat_apply_colMajorEquiv]

private lemma sum_col_sq_le_opNorm_sq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    ∑ i : Fin n, (A i j) ^ 2 ≤ ‖A‖ ^ 2 := by
  let ej : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hej : ‖ej‖ = 1 := by
    have hsq : ‖ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single j]
      · simp [ej]
      · intro l _ hlj; simp [ej, Pi.single_eq_of_ne hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    nlinarith [norm_nonneg ej]
  have hmul : ‖(WithLp.toLp 2 (A *ᵥ ej.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖A‖ := by
    have h := A.l2_opNorm_mulVec ej; rwa [hej, mul_one] at h
  have hcol : ∀ i : Fin n, (A *ᵥ ej.ofLp) i = A i j := fun i ↦ by
    change ∑ x : Fin k, A i x * (Pi.single j (1 : ℝ) : Fin k → ℝ) x = A i j
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  calc ∑ i : Fin n, (A i j) ^ 2
      = ‖(WithLp.toLp 2 (A *ᵥ ej.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [hcol]
    _ ≤ ‖A‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hmul

/-- Every matrix entry is bounded in absolute value by the spectral ($\ell^2$-operator) norm. -/
theorem abs_entry_le_opNorm {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    |A i j| ≤ ‖A‖ := by
  have hsq : |A i j| ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [sq_abs]
    exact le_trans (Finset.single_le_sum (f := fun r : Fin n ↦ (A r j) ^ 2)
      (fun r _ ↦ sq_nonneg _) (Finset.mem_univ i)) (sum_col_sq_le_opNorm_sq A j)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- The spectral norm of `A` is bounded by the Euclidean (Frobenius) norm of `vecMat A`. -/
theorem opNorm_le_norm_vecMat {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    ‖A‖ ≤ ‖vecMat A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (vecMat A)) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, norm_sq_vecMat, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hval : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap A) x) i =
      ∑ j : Fin k, A i j * x j := by
    change (A *ᵥ x.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
  rw [hval]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)

/-- The spectral norm of `matrVec v` is bounded by the Euclidean norm of `v`. -/
theorem opNorm_matrVec_le_norm {n k : ℕ} (v : EuclideanSpace ℝ (Fin (n * k))) :
    ‖matrVec v‖ ≤ ‖v‖ := by simpa using opNorm_le_norm_vecMat (matrVec v)

/-- The Frobenius norm of `A` is at most `Real.sqrt k * ‖A‖`. -/
theorem norm_vecMat_le_sqrt_col_mul_opNorm {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    ‖vecMat A‖ ≤ Real.sqrt (k : ℝ) * ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), norm_sq_vecMat, Finset.sum_comm]
  calc ∑ j : Fin k, ∑ i : Fin n, (A i j) ^ 2
      ≤ ∑ _j : Fin k, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ sum_col_sq_le_opNorm_sq A j
    _ = (k : ℝ) * ‖A‖ ^ 2 := by simp

/-- For `1 ≤ n`, the Frobenius norm of `A` is at most `Real.sqrt (n * k) * ‖A‖`. -/
theorem norm_vecMat_le_sqrt_mul_opNorm {n k : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin k) ℝ) :
    ‖vecMat A‖ ≤ Real.sqrt ((n * k : ℕ) : ℝ) * ‖A‖ := by
  refine (norm_vecMat_le_sqrt_col_mul_opNorm A).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg A)
  exact_mod_cast Nat.le_mul_of_pos_left k hn

/-- Equivalence of flattened indices taking $(i, j)$ in $A^T$ to $(j, i)$ in $A$. -/
def transposeIndexEquiv (n k : ℕ) : Fin (k * n) ≃ Fin (n * k) :=
  (colMajorEquiv k n).symm.trans ((Equiv.prodComm (Fin n) (Fin k)).trans (colMajorEquiv n k))

/-- Zero-one bijection matrix $P_{n, k} \in \mathbb{R}^{(k n) \times (n k)}$ permuting
$\mathrm{vec}(A)$ into $\mathrm{vec}(A^T)$. -/
def transposePermMatrix (n k : ℕ) : Matrix (Fin (k * n)) (Fin (n * k)) ℝ :=
  (transposeIndexEquiv n k).toPEquiv.toMatrix

/-- Multiplying `(vecMat A).ofLp` on the left by `transposePermMatrix n k` produces
`(vecMat Aᵀ).ofLp`. -/
@[simp, grind =] theorem mulVec_transposePermMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    (transposePermMatrix n k).mulVec (vecMat A).ofLp = (vecMat Aᵀ).ofLp := by
  ext idx
  rw [transposePermMatrix, PEquiv.toMatrix_toPEquiv_mulVec]
  obtain ⟨⟨i, j⟩, rfl⟩ := (colMajorEquiv k n).surjective idx
  change (vecMat A).ofLp (transposeIndexEquiv n k (colMajorEquiv k n (i, j))) =
    (vecMat Aᵀ).ofLp (colMajorEquiv k n (i, j))
  have hidx : transposeIndexEquiv n k (colMajorEquiv k n (i, j)) = colMajorEquiv n k (j, i) := by
    simp [transposeIndexEquiv]
  rw [hidx]
  exact (vecMat_apply_colMajorEquiv A j i).trans (vecMat_apply_colMajorEquiv Aᵀ i j).symm

/-- Postcomposing $\Phi$ by `matrixANN (transposePermMatrix n k)` preserves `nnzCount`. -/
@[simp, grind =] theorem nnzCount_transposePermMatrix_comp (n k : ℕ) (Φ : NeuralNetwork.ANN)
    (h : (NeuralNetwork.ANN.matrixANN (transposePermMatrix n k)).inDim = Φ.outDim) :
    nnzCount ((NeuralNetwork.ANN.matrixANN (transposePermMatrix n k)).comp Φ h) = nnzCount Φ :=
  nnzCount_equivMatrix_comp (transposeIndexEquiv n k) Φ h

/-- Matricizing the output of `(matrixANN (transposePermMatrix n k)).comp Φ h` transposes the
matricized output of `Φ`. -/
theorem matrVec_realizeRelu_transposePermMatrix_comp {n k : ℕ} (Φ : NeuralNetwork.ANN)
    (hout : Φ.outDim = n * k)
    (h : (NeuralNetwork.ANN.matrixANN (transposePermMatrix n k)).inDim = Φ.outDim := hout.symm)
    (x : EuclideanSpace ℝ (Fin Φ.inDim)) :
    matrVec (realizeRelu ((NeuralNetwork.ANN.matrixANN (transposePermMatrix n k)).comp Φ h) x) =
      (matrVec (realizeReluAt Φ rfl hout x))ᵀ := by
  have hvec : (realizeReluAt Φ rfl hout x).ofLp =
      (vecMat (matrVec (realizeReluAt Φ rfl hout x))).ofLp := by
    rw [vecMat_matrVec]
  have hmul : (realizeRelu
      ((NeuralNetwork.ANN.matrixANN (transposePermMatrix n k)).comp Φ h) x).ofLp =
      (vecMat (matrVec (realizeReluAt Φ rfl hout x))ᵀ).ofLp := by
    change ((NeuralNetwork.ANN.matrixANN (transposePermMatrix n k)).comp Φ h).realize
      NeuralNetwork.relu x.ofLp = _
    rw [NeuralNetwork.ANN.realize_matrixANN_comp]
    have hcast : NeuralNetwork.castVec (hout.symm : n * k = Φ.outDim)
        (Φ.realize NeuralNetwork.relu x.ofLp) =
        (realizeReluAt Φ rfl hout x).ofLp := by
      ext idx; rfl
    have hcast2 : NeuralNetwork.castVec (hout.symm : n * k = Φ.outDim)
        (Φ.realize NeuralNetwork.relu x.ofLp) =
        (vecMat (matrVec (realizeReluAt Φ rfl hout x))).ofLp := by
      rw [hcast, hvec]
    change (transposePermMatrix n k).mulVec
      (NeuralNetwork.castVec (hout.symm : n * k = Φ.outDim)
        (Φ.realize NeuralNetwork.relu x.ofLp)) = _
    rw [hcast2, mulVec_transposePermMatrix]
  have hlpeq : realizeRelu
      ((NeuralNetwork.ANN.matrixANN (transposePermMatrix n k)).comp Φ h) x =
      vecMat (matrVec (realizeReluAt Φ rfl hout x))ᵀ := PiLp.ext fun idx ↦ congrFun hmul idx
  rw [hlpeq, matrVec_vecMat]

end Papers.arxiv_2404_06834
