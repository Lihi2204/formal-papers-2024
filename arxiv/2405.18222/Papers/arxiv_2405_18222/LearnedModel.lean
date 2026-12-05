module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Castera, Peter Ochs, "From Learning
   to Optimize to Learning Optimization Algorithms", arXiv:2405.18222 (v1),
   https://arxiv.org/abs/2405.18222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

/-!
# Learned Optimization Algorithm Neural Network Model

This module formalizes the dimension-independent learned neural network model `M_theta` for the
learned quasi-Newton optimization algorithm of Castera and Ochs (`arXiv:2405.18222v1`), its
representation via feedforward `NeuralNetwork.ANN` blocks with zero biases and ReLU hidden
activations, its exact parameter count (`p = 216`, `n_i = 3`), its continuity, permutation
equivariance, positive scaling equivariance, failure of general orthogonal equivariance, and the
BFGS-coinciding weight initialization.

## Main declarations

- Architecture constants and parameters: `loaModelInFeatures`, `loaModelParamCount`,
  `LoaWeights`, `loaWeightsEquivFin`, `loaWeightsEquivFin_left_inv`,
  `loaWeightsEquivFin_right_inv`.
- Feedforward neural network realizations: `loaBlock1ANN`, `loaBlock2ANN`, `loaSkipANN`,
  `loaBlock1ANN_dims`, `loaBlock2ANN_dims`, `loaSkipANN_dims`, `loaBlock1`,
  `loaBlock1_eq_ann_realize`, `loaAvgFeat`, `loaConcat`, `loaBlock2`, `loaBlock2_eq_ann_realize`,
  `loaSkipLin`, `loaSkipLin_eq_ann_realize`, `loaModel`, `continuous_loaModel`.
- Symmetry and counterexample results: `loaAvgFeat_perm`, `loaModel_perm`,
  `loaModel_perm_apply`, `loaBlock1_pos_smul`, `loaAvgFeat_pos_smul`, `loaConcat_smul`,
  `loaBlock2_pos_smul`, `loaSkipLin_smul`, `loaModel_pos_smul`, `not_orthEquiv_loaModel`.
- BFGS initialization: `IsBfgsInitWeights`, `isBfgsInitWeights_iff`, `loaWeightsInit`,
  `isBfgsInitWeights_loaWeightsInit`, `loaModel_eq_col_one_of_isBfgsInit`.

## Source correspondence

From `arxiv.tex` (`arXiv:2405.18222v1`):

- `Section "The Principles of LOA"`, `Figure \label{fig::model}`, and
  `Figures/MyModel_v2.pdf`: coordinate-wise feature block (`3 -> 6 -> 12 -> 3`), cross-coordinate
  averaging and concatenation, and parallel second ReLU block (`6 -> 12 -> 1`) plus linear skip
  layer (`6 -> 1`).
- `Section "Our Learned Algorithm"`: model specification for `n_i = 3`
  input features.
- `Section "Experiments and Practical Considerations"`: BFGS
  initialization of `M_theta` with zero output weights in the second block and linear skip
  weights `(0, 0, 0, 0, 1, 0)`.
- `Appendix "On the Difficulty of Preserving Orthogonal Equivariance for LOA"` and `Appendix
  "Proof of Theorem"`:
  permutation equivariance, positive scaling equivariance, and failure of orthogonal equivariance.
- `Appendix "The Model of Algorithm"`: bias-free architecture and exact
  total parameter count `p = 216`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_18222

open scoped Matrix

@[expose] public section

/-! ### Architecture Constants and Parameter Container -/

/-- Number of input features per optimization coordinate (`n_i = 3`). -/
def loaModelInFeatures : ℕ := 3

lemma loaModelInFeatures_def : loaModelInFeatures = 3 := rfl

/-- Total number of scalar parameters in the bias-free learned model (`p = 216`). -/
def loaModelParamCount : ℕ := 216

lemma loaModelParamCount_def : loaModelParamCount = 216 := rfl

/-- Parameters of the bias-free learned optimization network `M_theta`:
- first coordinate-wise block (`3 -> 6 -> 12 -> 3`): `w1`, `w2`, `w3`;
- second coordinate-wise block (`6 -> 12 -> 1`): `w4`, `w5`;
- linear skip connection (`6 -> 1`): `wLin`. -/
@[ext]
structure LoaWeights where
  /-- First layer weights (`3 -> 6`) of the first coordinate-wise block. -/
  w1 : Matrix (Fin 6) (Fin 3) ℝ
  /-- Second layer weights (`6 -> 12`) of the first coordinate-wise block. -/
  w2 : Matrix (Fin 12) (Fin 6) ℝ
  /-- Third (output) layer weights (`12 -> 3`) of the first coordinate-wise block. -/
  w3 : Matrix (Fin 3) (Fin 12) ℝ
  /-- First layer weights (`6 -> 12`) of the second coordinate-wise block. -/
  w4 : Matrix (Fin 12) (Fin 6) ℝ
  /-- Output layer weights (`12 -> 1`) of the second coordinate-wise block. -/
  w5 : Fin 12 → ℝ
  /-- Linear skip-connection weights (`6 -> 1`). -/
  wLin : Fin 6 → ℝ

/-- Explicit equivalence flattening `LoaWeights` to a 216-dimensional parameter vector
(`6 * 3 + 12 * 6 + 3 * 12 + 12 * 6 + 12 + 6 = 216`). -/
def loaWeightsEquivFin : LoaWeights ≃ (Fin 216 → ℝ) :=
  let e1 : Fin 6 × Fin 3 ≃ Fin 18 := finProdFinEquiv
  let e2 : Fin 12 × Fin 6 ≃ Fin 72 := finProdFinEquiv
  let e3 : Fin 3 × Fin 12 ≃ Fin 36 := finProdFinEquiv
  let e4 : Fin 12 × Fin 6 ≃ Fin 72 := finProdFinEquiv
  let e12 : Fin 18 ⊕ Fin 72 ≃ Fin 90 := finSumFinEquiv
  let e123 : Fin 90 ⊕ Fin 36 ≃ Fin 126 := finSumFinEquiv
  let e1234 : Fin 126 ⊕ Fin 72 ≃ Fin 198 := finSumFinEquiv
  let e12345 : Fin 198 ⊕ Fin 12 ≃ Fin 210 := finSumFinEquiv
  let e123456 : Fin 210 ⊕ Fin 6 ≃ Fin 216 := finSumFinEquiv
  let eIdx :
      (((((Fin 6 × Fin 3) ⊕ (Fin 12 × Fin 6)) ⊕ (Fin 3 × Fin 12)) ⊕
        (Fin 12 × Fin 6)) ⊕ Fin 12) ⊕ Fin 6 ≃ Fin 216 :=
    (((((((e1.sumCongr e2).trans e12).sumCongr e3).trans e123).sumCongr e4).trans
      e1234).sumCongr (Equiv.refl (Fin 12)) |>.trans e12345).sumCongr (Equiv.refl (Fin 6))
      |>.trans e123456
  let eWeights :
      LoaWeights ≃
        ((((((Fin 6 × Fin 3) ⊕ (Fin 12 × Fin 6)) ⊕ (Fin 3 × Fin 12)) ⊕
          (Fin 12 × Fin 6)) ⊕ Fin 12) ⊕ Fin 6 → ℝ) :=
    { toFun := fun θ idx ↦ match idx with
        | .inl (.inl (.inl (.inl (.inl (i, j))))) => θ.w1 i j
        | .inl (.inl (.inl (.inl (.inr (i, j))))) => θ.w2 i j
        | .inl (.inl (.inl (.inr (i, j)))) => θ.w3 i j
        | .inl (.inl (.inr (i, j))) => θ.w4 i j
        | .inl (.inr i) => θ.w5 i
        | .inr i => θ.wLin i
      invFun := fun f ↦
        { w1 := Matrix.of fun i j ↦ f (.inl (.inl (.inl (.inl (.inl (i, j))))))
          w2 := Matrix.of fun i j ↦ f (.inl (.inl (.inl (.inl (.inr (i, j))))))
          w3 := Matrix.of fun i j ↦ f (.inl (.inl (.inl (.inr (i, j)))))
          w4 := Matrix.of fun i j ↦ f (.inl (.inl (.inr (i, j))))
          w5 := fun i ↦ f (.inl (.inr i))
          wLin := fun i ↦ f (.inr i) }
      left_inv := fun θ ↦ by ext <;> rfl
      right_inv := fun f ↦ by
        ext idx
        rcases idx with (((((⟨i, j⟩ | ⟨i, j⟩) | ⟨i, j⟩) | ⟨i, j⟩) | i) | i) <;> rfl }
  eWeights.trans (Equiv.arrowCongr eIdx (Equiv.refl ℝ))

/-- Left inverse identity for `loaWeightsEquivFin`. -/
theorem loaWeightsEquivFin_left_inv (θ : LoaWeights) :
    loaWeightsEquivFin.symm (loaWeightsEquivFin θ) = θ :=
  loaWeightsEquivFin.left_inv θ

/-- Right inverse identity for `loaWeightsEquivFin`. -/
theorem loaWeightsEquivFin_right_inv (v : Fin 216 → ℝ) :
    loaWeightsEquivFin (loaWeightsEquivFin.symm v) = v :=
  loaWeightsEquivFin.right_inv v

/-! ### `NeuralNetwork.ANN` Representations and Direct Evaluations -/

/-- First coordinate-wise MLP block (`3 -> 6 -> 12 -> 3`) as a bias-free `NeuralNetwork.ANN`. -/
def loaBlock1ANN (θ : LoaWeights) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 3 3
    (NeuralNetwork.ANNChain.cons ⟨θ.w1, 0⟩
      (NeuralNetwork.ANNChain.cons ⟨θ.w2, 0⟩
        (NeuralNetwork.ANNChain.single ⟨θ.w3, 0⟩)))

/-- Layer dimension tuple of `loaBlock1ANN θ`. -/
@[simp, grind =]
theorem loaBlock1ANN_dims (θ : LoaWeights) : (loaBlock1ANN θ).dims = [3, 6, 12, 3] := rfl

/-- Second coordinate-wise MLP block (`6 -> 12 -> 1`) as a bias-free `NeuralNetwork.ANN`. -/
def loaBlock2ANN (θ : LoaWeights) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 6 1
    (NeuralNetwork.ANNChain.cons ⟨θ.w4, 0⟩
      (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ j ↦ θ.w5 j, 0⟩))

/-- Layer dimension tuple of `loaBlock2ANN θ`. -/
@[simp, grind =]
theorem loaBlock2ANN_dims (θ : LoaWeights) : (loaBlock2ANN θ).dims = [6, 12, 1] := rfl

/-- Linear skip-connection layer (`6 -> 1`) as a bias-free `NeuralNetwork.ANN`. -/
def loaSkipANN (θ : LoaWeights) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.single
    (⟨Matrix.of (fun (_ : Fin 1) j ↦ θ.wLin j), 0⟩ : NeuralNetwork.AffineLayer 6 1)

/-- Layer dimension tuple of `loaSkipANN θ`. -/
@[simp, grind =]
theorem loaSkipANN_dims (θ : LoaWeights) : (loaSkipANN θ).dims = [6, 1] := rfl

/-- Direct evaluation of the first coordinate-wise 3-layer ReLU MLP block (`3 -> 6 -> 12 -> 3`)
with linear output layer. -/
def loaBlock1 (θ : LoaWeights) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  θ.w3 *ᵥ (fun i ↦ NeuralNetwork.relu ((θ.w2 *ᵥ (fun j ↦ NeuralNetwork.relu ((θ.w1 *ᵥ x) j))) i))

lemma loaBlock1_def (θ : LoaWeights) (x : Fin 3 → ℝ) :
    loaBlock1 θ x =
      θ.w3 *ᵥ (fun i ↦
        NeuralNetwork.relu ((θ.w2 *ᵥ (fun j ↦ NeuralNetwork.relu ((θ.w1 *ᵥ x) j))) i)) :=
  rfl

/-- `loaBlock1 θ` coincides with the ReLU realization of `loaBlock1ANN θ`. -/
theorem loaBlock1_eq_ann_realize (θ : LoaWeights) (x : Fin 3 → ℝ) :
    loaBlock1 θ x = (loaBlock1ANN θ).realize NeuralNetwork.relu x := by
  simp only [loaBlock1, loaBlock1ANN, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_def, add_zero]
  rfl

/-- Continuity of `loaBlock1 θ`. -/
theorem continuous_loaBlock1 (θ : LoaWeights) : Continuous (loaBlock1 θ) := by
  have h : loaBlock1 θ = (loaBlock1ANN θ).realize NeuralNetwork.relu :=
    funext (loaBlock1_eq_ann_realize θ)
  rw [h]
  exact (loaBlock1ANN θ).continuous_realize NeuralNetwork.continuous_relu

/-- Cross-coordinate averaged feature vector `(1 / n) * ∑ i, loaBlock1 θ (I i)`. -/
noncomputable def loaAvgFeat (θ : LoaWeights) {n : ℕ} (I : Matrix (Fin n) (Fin 3) ℝ) :
    Fin 3 → ℝ :=
  ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, loaBlock1 θ (I i)

lemma loaAvgFeat_def (θ : LoaWeights) {n : ℕ} (I : Matrix (Fin n) (Fin 3) ℝ) :
    loaAvgFeat θ I = ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, loaBlock1 θ (I i) := rfl

/-- Continuity of `loaAvgFeat θ`. -/
theorem continuous_loaAvgFeat (θ : LoaWeights) (n : ℕ) :
    Continuous (loaAvgFeat θ (n := n)) := by
  unfold loaAvgFeat
  have hsum : Continuous fun I : Matrix (Fin n) (Fin 3) ℝ ↦ ∑ i : Fin n, loaBlock1 θ (I i) := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hrow : Continuous fun I : Matrix (Fin n) (Fin 3) ℝ ↦ I i :=
      continuous_pi fun j ↦ continuous_apply_apply i j
    exact (continuous_loaBlock1 θ).comp hrow
  exact hsum.const_smul (1 / (n : ℝ))

/-- Concatenation of the 3-dimensional averaged feature vector `avg` (indices `0, 1, 2`) and the
3-dimensional coordinate input row `row` (indices `3, 4, 5`). -/
def loaConcat (avg row : Fin 3 → ℝ) : Fin 6 → ℝ :=
  Fin.append avg row

lemma loaConcat_def (avg row : Fin 3 → ℝ) : loaConcat avg row = Fin.append avg row := rfl

lemma loaConcat_left (avg row : Fin 3 → ℝ) (i : Fin 3) :
    loaConcat avg row (Fin.castAdd 3 i) = avg i :=
  Fin.append_left avg row i

lemma loaConcat_right (avg row : Fin 3 → ℝ) (i : Fin 3) :
    loaConcat avg row (Fin.natAdd 3 i) = row i :=
  Fin.append_right avg row i

@[simp, grind =]
lemma loaConcat_zero (avg row : Fin 3 → ℝ) : loaConcat avg row 0 = avg 0 := rfl

@[simp, grind =]
lemma loaConcat_one (avg row : Fin 3 → ℝ) : loaConcat avg row 1 = avg 1 := rfl

@[simp, grind =]
lemma loaConcat_two (avg row : Fin 3 → ℝ) : loaConcat avg row 2 = avg 2 := rfl

@[simp, grind =]
lemma loaConcat_three (avg row : Fin 3 → ℝ) : loaConcat avg row 3 = row 0 := rfl

@[simp, grind =]
lemma loaConcat_four (avg row : Fin 3 → ℝ) : loaConcat avg row 4 = row 1 := rfl

@[simp, grind =]
lemma loaConcat_five (avg row : Fin 3 → ℝ) : loaConcat avg row 5 = row 2 := rfl

/-- Joint continuity of `loaConcat`. -/
theorem continuous_loaConcat :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ loaConcat p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 0
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 1
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 2
    exact (continuous_apply 2).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 0
    exact (continuous_apply 0).comp continuous_snd
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 1
    exact (continuous_apply 1).comp continuous_snd
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 2
    exact (continuous_apply 2).comp continuous_snd

/-- Direct evaluation of the second coordinate-wise 2-layer ReLU MLP block (`6 -> 12 -> 1`)
with linear output layer. -/
def loaBlock2 (θ : LoaWeights) (z : Fin 6 → ℝ) : ℝ :=
  θ.w5 ⬝ᵥ (fun i ↦ NeuralNetwork.relu ((θ.w4 *ᵥ z) i))

lemma loaBlock2_def (θ : LoaWeights) (z : Fin 6 → ℝ) :
    loaBlock2 θ z = θ.w5 ⬝ᵥ (fun i ↦ NeuralNetwork.relu ((θ.w4 *ᵥ z) i)) := rfl

/-- `loaBlock2 θ` coincides with the single output coordinate of `(loaBlock2ANN θ).realize`. -/
theorem loaBlock2_eq_ann_realize (θ : LoaWeights) (z : Fin 6 → ℝ) :
    loaBlock2 θ z = (loaBlock2ANN θ).realize NeuralNetwork.relu z (0 : Fin 1) := by
  simp only [loaBlock2, loaBlock2ANN, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
    Matrix.of_apply]
  rfl

/-- Continuity of `loaBlock2 θ`. -/
theorem continuous_loaBlock2 (θ : LoaWeights) : Continuous (loaBlock2 θ) := by
  have h : loaBlock2 θ = fun z ↦ (loaBlock2ANN θ).realize NeuralNetwork.relu z (0 : Fin 1) :=
    funext (loaBlock2_eq_ann_realize θ)
  rw [h]
  exact (continuous_apply (0 : Fin 1)).comp
    ((loaBlock2ANN θ).continuous_realize NeuralNetwork.continuous_relu)

/-- Direct evaluation of the linear skip-connection layer (`6 -> 1`). -/
def loaSkipLin (θ : LoaWeights) (z : Fin 6 → ℝ) : ℝ :=
  θ.wLin ⬝ᵥ z

lemma loaSkipLin_def (θ : LoaWeights) (z : Fin 6 → ℝ) :
    loaSkipLin θ z = θ.wLin ⬝ᵥ z := rfl

/-- `loaSkipLin θ` coincides with the single output coordinate of `(loaSkipANN θ).realize`. -/
theorem loaSkipLin_eq_ann_realize (θ : LoaWeights) (z : Fin 6 → ℝ) :
    loaSkipLin θ z = (loaSkipANN θ).realize NeuralNetwork.relu z (0 : Fin 1) := by
  simp only [loaSkipLin, loaSkipANN, NeuralNetwork.ANN.realize_single,
    NeuralNetwork.AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
    Matrix.of_apply]

/-- Continuity of `loaSkipLin θ`. -/
theorem continuous_loaSkipLin (θ : LoaWeights) : Continuous (loaSkipLin θ) := by
  have h : loaSkipLin θ = fun z ↦ (loaSkipANN θ).realize NeuralNetwork.relu z (0 : Fin 1) :=
    funext (loaSkipLin_eq_ann_realize θ)
  rw [h]
  exact (continuous_apply (0 : Fin 1)).comp
    ((loaSkipANN θ).continuous_realize NeuralNetwork.continuous_relu)

/-- Full learned optimization algorithm model `M_theta : ℝ^{n × 3} → ℝ^n`. -/
noncomputable def loaModel (θ : LoaWeights) {n : ℕ} (I : Matrix (Fin n) (Fin 3) ℝ) :
    Fin n → ℝ :=
  fun i ↦
    let avg := loaAvgFeat θ I
    let z := loaConcat avg (I i)
    loaBlock2 θ z + loaSkipLin θ z

lemma loaModel_def (θ : LoaWeights) {n : ℕ} (I : Matrix (Fin n) (Fin 3) ℝ) :
    loaModel θ I = fun i ↦
      let avg := loaAvgFeat θ I
      let z := loaConcat avg (I i)
      loaBlock2 θ z + loaSkipLin θ z := rfl

@[simp, grind =]
lemma loaModel_apply (θ : LoaWeights) {n : ℕ} (I : Matrix (Fin n) (Fin 3) ℝ) (i : Fin n) :
    loaModel θ I i =
      loaBlock2 θ (loaConcat (loaAvgFeat θ I) (I i)) +
        loaSkipLin θ (loaConcat (loaAvgFeat θ I) (I i)) := rfl

/-- For every weight configuration `θ` and dimension `n`, `loaModel θ` is continuous on
`Matrix (Fin n) (Fin 3) ℝ`. -/
theorem continuous_loaModel (θ : LoaWeights) (n : ℕ) :
    Continuous (loaModel θ (n := n)) := by
  refine continuous_pi fun i ↦ ?_
  have hrow : Continuous fun I : Matrix (Fin n) (Fin 3) ℝ ↦ I i :=
    continuous_pi fun j ↦ continuous_apply_apply i j
  have hz : Continuous fun I : Matrix (Fin n) (Fin 3) ℝ ↦ loaConcat (loaAvgFeat θ I) (I i) :=
    continuous_loaConcat.comp ((continuous_loaAvgFeat θ n).prodMk hrow)
  exact ((continuous_loaBlock2 θ).comp hz).add ((continuous_loaSkipLin θ).comp hz)

/-! ### Equivariances and Non-Equivariance Counterexample -/

private lemma permMatrix_mul_row {n m : ℕ} (σ : Equiv.Perm (Fin n)) (I : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) : (σ.permMatrix ℝ * I) i = I (σ i) := by
  ext j
  simp [Matrix.mul_apply]

/-- The cross-coordinate average feature `loaAvgFeat` is invariant under row permutations. -/
theorem loaAvgFeat_perm (θ : LoaWeights) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Matrix (Fin n) (Fin 3) ℝ) :
    loaAvgFeat θ (σ.permMatrix ℝ * I) = loaAvgFeat θ I := by
  unfold loaAvgFeat
  congr 1
  calc
    ∑ i : Fin n, loaBlock1 θ ((σ.permMatrix ℝ * I) i)
        = ∑ i : Fin n, loaBlock1 θ (I (σ i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [permMatrix_mul_row]
    _ = ∑ i : Fin n, loaBlock1 θ (I i) :=
          Equiv.sum_comp σ (fun i ↦ loaBlock1 θ (I i))

/-- Permutation equivariance of `loaModel` in matrix form. -/
theorem loaModel_perm (θ : LoaWeights) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Matrix (Fin n) (Fin 3) ℝ) :
    loaModel θ (σ.permMatrix ℝ * I) = (σ.permMatrix ℝ) *ᵥ loaModel θ I := by
  ext i
  rw [Matrix.permMatrix_mulVec]
  simp only [loaModel_apply, loaAvgFeat_perm, permMatrix_mul_row, Function.comp_apply]

/-- Permutation equivariance of `loaModel` in coordinate form. -/
theorem loaModel_perm_apply (θ : LoaWeights) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Matrix (Fin n) (Fin 3) ℝ) (i : Fin n) :
    loaModel θ (Matrix.of fun r j ↦ I (σ r) j) i = loaModel θ I (σ i) := by
  have hmat : (Matrix.of fun r j ↦ I (σ r) j) = σ.permMatrix ℝ * I := by
    ext r j
    exact (congrFun (permMatrix_mul_row σ I r) j).symm
  rw [hmat, loaModel_perm, Matrix.permMatrix_mulVec, Function.comp_apply]

/-- Positive scaling equivariance of `loaBlock1`. -/
theorem loaBlock1_pos_smul (θ : LoaWeights) {c : ℝ} (hc : 0 ≤ c) (x : Fin 3 → ℝ) :
    loaBlock1 θ (c • x) = c • loaBlock1 θ x := by
  unfold loaBlock1
  have h1 : (fun j ↦ NeuralNetwork.relu ((θ.w1 *ᵥ (c • x)) j)) =
      c • (fun j ↦ NeuralNetwork.relu ((θ.w1 *ᵥ x) j)) := by
    ext j
    simp [Matrix.mulVec_smul, NeuralNetwork.relu_mul_of_nonneg hc]
  rw [h1, Matrix.mulVec_smul]
  have h2 : (fun i ↦ NeuralNetwork.relu ((c • (θ.w2 *ᵥ
      (fun j ↦ NeuralNetwork.relu ((θ.w1 *ᵥ x) j)))) i)) =
      c • (fun i ↦ NeuralNetwork.relu ((θ.w2 *ᵥ
      (fun j ↦ NeuralNetwork.relu ((θ.w1 *ᵥ x) j))) i)) := by
    ext i
    simp [NeuralNetwork.relu_mul_of_nonneg hc]
  rw [h2, Matrix.mulVec_smul]

/-- Positive scaling equivariance of `loaAvgFeat`. -/
theorem loaAvgFeat_pos_smul (θ : LoaWeights) {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (I : Matrix (Fin n) (Fin 3) ℝ) :
    loaAvgFeat θ (c • I) = c • loaAvgFeat θ I := by
  unfold loaAvgFeat
  have hrow : ∀ i : Fin n, (c • I) i = c • I i := fun _ ↦ rfl
  simp_rw [hrow, loaBlock1_pos_smul θ hc, ← Finset.smul_sum]
  rw [smul_comm]

/-- Scalar homogeneity of `loaConcat`. -/
theorem loaConcat_smul (c : ℝ) (avg row : Fin 3 → ℝ) :
    loaConcat (c • avg) (c • row) = c • loaConcat avg row := by
  ext i
  fin_cases i <;> rfl

/-- Positive scaling equivariance of `loaBlock2`. -/
theorem loaBlock2_pos_smul (θ : LoaWeights) {c : ℝ} (hc : 0 ≤ c) (z : Fin 6 → ℝ) :
    loaBlock2 θ (c • z) = c * loaBlock2 θ z := by
  unfold loaBlock2
  have h : (fun i ↦ NeuralNetwork.relu ((θ.w4 *ᵥ (c • z)) i)) =
      c • (fun i ↦ NeuralNetwork.relu ((θ.w4 *ᵥ z) i)) := by
    ext i
    simp [Matrix.mulVec_smul, NeuralNetwork.relu_mul_of_nonneg hc]
  rw [h, dotProduct_smul, smul_eq_mul]

/-- Linearity (homogeneity) of `loaSkipLin`. -/
theorem loaSkipLin_smul (θ : LoaWeights) (c : ℝ) (z : Fin 6 → ℝ) :
    loaSkipLin θ (c • z) = c * loaSkipLin θ z := by
  unfold loaSkipLin
  rw [dotProduct_smul, smul_eq_mul]

/-- Positive scaling equivariance of `loaModel`: for `0 ≤ c`,
`loaModel θ (c • I) = c • loaModel θ I`. -/
theorem loaModel_pos_smul (θ : LoaWeights) {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (I : Matrix (Fin n) (Fin 3) ℝ) :
    loaModel θ (c • I) = c • loaModel θ I := by
  ext i
  have hrow : (c • I) i = c • I i := rfl
  simp only [loaModel_apply, loaAvgFeat_pos_smul θ hc, hrow, loaConcat_smul,
    loaBlock2_pos_smul θ hc, loaSkipLin_smul, Pi.smul_apply, smul_eq_mul, mul_add]

/-- Failure of general orthogonal equivariance for `loaModel`: there exist weights `θ`, a `2 × 2`
orthogonal rotation matrix `P`, and an input `I : ℝ^{2 × 3}` such that
`loaModel θ (P * I) ≠ P *ᵥ loaModel θ I`. -/
theorem not_orthEquiv_loaModel :
    ∃ (θ : LoaWeights) (P : Matrix (Fin 2) (Fin 2) ℝ) (I : Matrix (Fin 2) (Fin 3) ℝ),
      P ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ loaModel θ (P * I) ≠ P *ᵥ loaModel θ I := by
  let θ : LoaWeights :=
    { w1 := 0
      w2 := 0
      w3 := 0
      w4 := Matrix.of fun i j ↦ if i = 0 ∧ j = 3 then (1 : ℝ) else 0
      w5 := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      wLin := 0 }
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (0 : ℝ) else if i = 0 then (-1 : ℝ) else 1
  let I : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1
  refine ⟨θ, P, I, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hEq
    have h0 := congrFun hEq 0
    have hB1 : ∀ x : Fin 3 → ℝ, loaBlock1 θ x = 0 := fun x ↦ by
      simp [loaBlock1, θ]
    have hAvg : ∀ M : Matrix (Fin 2) (Fin 3) ℝ, loaAvgFeat θ M = 0 := fun M ↦ by
      simp [loaAvgFeat, hB1]
    have hModel : ∀ M : Matrix (Fin 2) (Fin 3) ℝ, ∀ i : Fin 2,
        loaModel θ M i = NeuralNetwork.relu (M i 0) := fun M i ↦ by
      simp only [loaModel_apply, hAvg, loaSkipLin, zero_dotProduct, add_zero, loaBlock2, θ]
      have hmul : θ.w4 *ᵥ loaConcat 0 (M i) =
          fun k : Fin 12 ↦ if k = 0 then M i 0 else 0 := by
        ext k
        fin_cases k <;> simp [θ, Matrix.mulVec, dotProduct]
      rw [hmul]
      simp [dotProduct, Fin.sum_univ_succ, NeuralNetwork.relu_zero]
    have hPI0 : (P * I) 0 0 = (-1 : ℝ) := by
      simp [P, I, Matrix.mul_apply, Fin.sum_univ_two]
    have hLhs : loaModel θ (P * I) 0 = (0 : ℝ) := by
      rw [hModel, hPI0]
      exact NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)
    have hRhs : (P *ᵥ loaModel θ I) 0 = (-1 : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hModel, P, I]
      simp [NeuralNetwork.relu_eq_self_of_nonneg]
    rw [hLhs, hRhs] at h0
    norm_num at h0

/-! ### BFGS-Coinciding Initialization -/

/-- Predicate characterizing weights for which `loaModel θ` coincides with the second column (`d_k`)
of its input, matching the BFGS baseline before training: `w5 = 0` and `wLin = (0, 0, 0, 0, 1, 0)`.
-/
def IsBfgsInitWeights (θ : LoaWeights) : Prop :=
  θ.w5 = 0 ∧ θ.wLin = ![0, 0, 0, 0, 1, 0]

lemma isBfgsInitWeights_def (θ : LoaWeights) :
    IsBfgsInitWeights θ ↔ θ.w5 = 0 ∧ θ.wLin = ![0, 0, 0, 0, 1, 0] :=
  Iff.rfl

/-- Characterization of `IsBfgsInitWeights θ`. -/
theorem isBfgsInitWeights_iff (θ : LoaWeights) :
    IsBfgsInitWeights θ ↔ θ.w5 = 0 ∧ θ.wLin = ![0, 0, 0, 0, 1, 0] :=
  Iff.rfl

/-- Concrete zero-initialized BFGS-coinciding weight configuration. -/
def loaWeightsInit : LoaWeights where
  w1 := 0
  w2 := 0
  w3 := 0
  w4 := 0
  w5 := 0
  wLin := ![0, 0, 0, 0, 1, 0]

/-- `loaWeightsInit` satisfies `IsBfgsInitWeights`. -/
theorem isBfgsInitWeights_loaWeightsInit : IsBfgsInitWeights loaWeightsInit :=
  ⟨rfl, rfl⟩

/-- At any BFGS-coinciding weight configuration `θ`, `loaModel θ I` selects column `1` (`d_k`) of
the input feature matrix `I`. -/
theorem loaModel_eq_col_one_of_isBfgsInit {θ : LoaWeights} (hθ : IsBfgsInitWeights θ)
    {n : ℕ} (I : Matrix (Fin n) (Fin 3) ℝ) (i : Fin n) :
    loaModel θ I i = I i 1 := by
  rcases hθ with ⟨hw5, hwLin⟩
  simp [loaModel_apply, loaBlock2, loaSkipLin, hw5, hwLin, dotProduct, Fin.sum_univ_succ]

end

end Papers.arxiv_2405_18222
