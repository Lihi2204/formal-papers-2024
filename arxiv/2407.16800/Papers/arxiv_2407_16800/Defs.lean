module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pallage, Antoine Lesage-Landry,
   "Wasserstein Distributionally Robust Shallow Convex Neural Networks", arXiv:2407.16800 (v3),
   https://arxiv.org/abs/2407.16800. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Shallow Convex Neural Networks and Modified Sample Expansions

Core mathematical objects and bilinear identities for `arXiv:2407.16800v3` (Sections 1.1, 2.2,
and 3):

1. **Column-major matrix vectorization and block index equivalences**: `colVec` stacking matrix
   columns via `Matrix.vec` and `finProdFinEquiv`, and `modFeatureIdxEquiv` for the doubled `2(Pd)`
   feature coordinates.
2. **Two-layer ReLU shallow neural networks (`SNNT`) and hyperplane activation cones (`SCNNT`)**:
   zero-bias ReLU network evaluation on `ShallowNetwork.Params`, hyperplane sign indicators
   `actBit`, diagonal activation matrices `actDiag`, the finite arrangement `activationPatternSet`
   (`ncard ≤ 2 ^ N`), polyhedral cones `activationCone`, and convex predictions `scnnPredict`.
3. **Modified feature and sample space expansions**: `featureActMatrix`, `expandedFeature`,
   `modifiedFeature`, `modifiedSample`, `modifiedSampleLp`, `scnnFeatureWeight`, `scnnRegWeight`,
   and bias-augmented extensions, together with their fundamental residual dot-product identities.

## Main declarations

- `Papers.arxiv_2407_16800.colVec`, `Papers.arxiv_2407_16800.modFeatureIdxEquiv`,
  `Papers.arxiv_2407_16800.pairBlockVec`
- `Papers.arxiv_2407_16800.HasZeroBiases`, `Papers.arxiv_2407_16800.snnPredict`,
  `Papers.arxiv_2407_16800.snnDatasetPredict`, `Papers.arxiv_2407_16800.snnOptVal`
- `Papers.arxiv_2407_16800.actBit`, `Papers.arxiv_2407_16800.actVec`,
  `Papers.arxiv_2407_16800.actDiag`, `Papers.arxiv_2407_16800.activationPatternSet`,
  `Papers.arxiv_2407_16800.activationCone`, `Papers.arxiv_2407_16800.scnnConeFeasible`,
  `Papers.arxiv_2407_16800.scnnPredict`, `Papers.arxiv_2407_16800.scnnDatasetPredict`,
  `Papers.arxiv_2407_16800.scnnOptVal`
- `Papers.arxiv_2407_16800.featureActMatrix`, `Papers.arxiv_2407_16800.expandedFeature`,
  `Papers.arxiv_2407_16800.modifiedFeature`, `Papers.arxiv_2407_16800.modifiedSample`,
  `Papers.arxiv_2407_16800.modifiedSampleLp`, `Papers.arxiv_2407_16800.scnnFeatureWeight`,
  `Papers.arxiv_2407_16800.scnnRegWeight`,
  `Papers.arxiv_2407_16800.dotProduct_scnnFeatureWeight_modifiedFeature`,
  `Papers.arxiv_2407_16800.dotProduct_scnnRegWeight_modifiedSample`

## Source correspondence

- `main.tex` (`arXiv:2407.16800v3`):
  - Section 1.1 (Notation): `colVec`.
  - Section 2.2 (`SNNT`, Eq. (1), `SCNNT`): `snnPredict`, `snnOptVal`, `actBit`, `actDiag`,
    `activationPatternSet`, `activationCone`, `scnnConeFeasible`, `scnnPredict`, `scnnOptVal`.
  - Section 3: `featureActMatrix`, `expandedFeature`, `modifiedFeature`, `modifiedSample`,
    `modifiedSampleLp`, `scnnFeatureWeight`, `scnnRegWeight`, `augmentedModifiedSample`,
    `augmentedRegWeight`.
  - See `README.md#formalization-notes` for the matrix-transpose note on column-major `colVec`
    applied to `P × d` weight matrices versus `d × P` outer-product matrices (Section 1.1 and
    Lemma 1).
-/

public section

namespace Papers.arxiv_2407_16800

open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### 1. Column-major vectorization and modified-feature index equivalences -/

section Vectorization

/-- Column-major vectorization `vec : ℝ^{r × c} → ℝ^{c r}` stacking columns `0, …, c - 1` of `A`
(Section 1.1, Notation), built on Mathlib's `Matrix.vec` via `finProdFinEquiv.symm`. -/
def colVec {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) : Fin (c * r) → ℝ :=
  Matrix.vec A ∘ finProdFinEquiv.symm

lemma colVec_def {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    colVec A = Matrix.vec A ∘ finProdFinEquiv.symm := by rfl

@[simp]
theorem colVec_finProdFinEquiv {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (i : Fin c) (k : Fin r) :
    colVec A (finProdFinEquiv (i, k)) = A k i := by
  simp [colVec, Matrix.vec]

@[simp]
theorem colVec_zero {r c : ℕ} : colVec (0 : Matrix (Fin r) (Fin c) ℝ) = 0 := by
  ext idx; simp [colVec, Matrix.vec_zero]

@[simp]
theorem colVec_neg {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) : colVec (-A) = -colVec A := by
  ext idx; simp [colVec, Matrix.vec_neg]

@[simp]
theorem colVec_add {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℝ) :
    colVec (A + B) = colVec A + colVec B := by
  ext idx; simp [colVec, Matrix.vec_add]

@[simp]
theorem colVec_sub {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℝ) :
    colVec (A - B) = colVec A - colVec B := by
  ext idx; simp [colVec, Matrix.vec_sub]

@[simp]
theorem colVec_smul {r c : ℕ} (s : ℝ) (A : Matrix (Fin r) (Fin c) ℝ) :
    colVec (s • A) = s • colVec A := by
  ext idx; simp [colVec, Matrix.vec_smul]

/-- Dot product of two column-major vectorized `r × c` matrices equals the double sum over
columns and rows (matching `(Aᵀ * B).trace` via `Matrix.vec_dotProduct_vec`). -/
theorem dotProduct_colVec {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℝ) :
    dotProduct (colVec A) (colVec B) = ∑ i : Fin c, ∑ k : Fin r, A k i * B k i := by
  rw [dotProduct, ← finProdFinEquiv.sum_comp]
  simp [colVec, Matrix.vec, Fintype.sum_prod_type]

/-- Canonical index equivalence between `(Fin P × Fin d) ⊕ (Fin P × Fin d)` and `Fin (2 * (P * d))`
splitting the doubled modified feature coordinates into positive and negative blocks. -/
def modFeatureIdxEquiv (P d : ℕ) : (Fin P × Fin d) ⊕ (Fin P × Fin d) ≃ Fin (2 * (P * d)) :=
  ((finProdFinEquiv (m := P) (n := d)).sumCongr (finProdFinEquiv (m := P) (n := d))).trans
    (finSumFinEquiv.trans (finCongr (two_mul (P * d)).symm))

/-- Concatenation of two `Fin (P * d)` vectors into a `Fin (2 * (P * d))` vector matching
`modFeatureIdxEquiv`. -/
def pairBlockVec {P d : ℕ} (u v : Fin (P * d) → ℝ) : Fin (2 * (P * d)) → ℝ :=
  fun idx ↦
    match (modFeatureIdxEquiv P d).symm idx with
    | Sum.inl ik => u (finProdFinEquiv ik)
    | Sum.inr ik => v (finProdFinEquiv ik)

lemma pairBlockVec_def {P d : ℕ} (u v : Fin (P * d) → ℝ) :
    pairBlockVec u v = fun idx ↦
      match (modFeatureIdxEquiv P d).symm idx with
      | Sum.inl ik => u (finProdFinEquiv ik)
      | Sum.inr ik => v (finProdFinEquiv ik) := by rfl

@[simp]
theorem pairBlockVec_inl {P d : ℕ} (u v : Fin (P * d) → ℝ) (i : Fin P) (k : Fin d) :
    pairBlockVec u v (modFeatureIdxEquiv P d (Sum.inl (i, k))) = u (finProdFinEquiv (i, k)) := by
  simp [pairBlockVec]

@[simp]
theorem pairBlockVec_inr {P d : ℕ} (u v : Fin (P * d) → ℝ) (i : Fin P) (k : Fin d) :
    pairBlockVec u v (modFeatureIdxEquiv P d (Sum.inr (i, k))) = v (finProdFinEquiv (i, k)) := by
  simp [pairBlockVec]

/-- Summing a function over `Fin (2 * (P * d))` splits across the two `Fin P × Fin d` blocks. -/
theorem sum_modFeatureIdx {P d : ℕ} (f : Fin (2 * (P * d)) → ℝ) :
    ∑ idx : Fin (2 * (P * d)), f idx =
      (∑ i : Fin P, ∑ k : Fin d, f (modFeatureIdxEquiv P d (Sum.inl (i, k)))) +
        ∑ i : Fin P, ∑ k : Fin d, f (modFeatureIdxEquiv P d (Sum.inr (i, k))) := by
  rw [← (modFeatureIdxEquiv P d).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Dot product of two `pairBlockVec` concatenations splits across the two blocks. -/
theorem dotProduct_pairBlockVec {P d : ℕ} (u₁ v₁ u₂ v₂ : Fin (P * d) → ℝ) :
    dotProduct (pairBlockVec u₁ v₁) (pairBlockVec u₂ v₂) =
      dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
  rw [dotProduct, sum_modFeatureIdx]
  simp only [pairBlockVec_inl, pairBlockVec_inr]
  congr 1 <;>
  · rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

end Vectorization

/-! ### 2. Shallow ReLU neural networks (`SNNT`) and hyperplane activation cones (`SCNNT`) -/

section SCNN

/-- Predicate asserting that a `ShallowNetwork.Params d m` network has zero hidden biases,
matching the homogeneous first layer `(X W_{1i})_+ w_{2i}` in Section 2.2 (`SNNT`). -/
def HasZeroBiases {d m : ℕ} (net : ShallowNetwork.Params d m) : Prop :=
  net.biases = 0

@[simp]
theorem hasZeroBiases_iff {d m : ℕ} (net : ShallowNetwork.Params d m) :
    HasZeroBiases net ↔ net.biases = 0 := by rfl

/-- The all-zero shallow network `ShallowNetwork.Params.zero d m` has zero biases. -/
theorem hasZeroBiases_zero (d m : ℕ) : HasZeroBiases (ShallowNetwork.Params.zero d m) := by
  rw [hasZeroBiases_iff, ShallowNetwork.Params.zero_biases]

/-- Single-output ReLU shallow neural network evaluation `∑ i, (⟪dirs i, x⟫ + biases i)_+ weights i`
built on `ShallowNetwork.eval` and `NeuralNetwork.relu` (Section 2.2, `SNNT`). -/
def snnPredict {d m : ℕ} (net : ShallowNetwork.Params d m) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ShallowNetwork.eval NeuralNetwork.relu net x

lemma snnPredict_def {d m : ℕ} (net : ShallowNetwork.Params d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    snnPredict net x = ShallowNetwork.eval NeuralNetwork.relu net x := by rfl

/-- Explicit expansion of `snnPredict` for homogeneous (zero-bias) shallow ReLU networks. -/
theorem snnPredict_of_hasZeroBiases {d m : ℕ} {net : ShallowNetwork.Params d m}
    (hb : HasZeroBiases net) (x : EuclideanSpace ℝ (Fin d)) :
    snnPredict net x = ∑ i : Fin m, net.weights i * NeuralNetwork.relu ⟪net.dirs i, x⟫_ℝ := by
  rw [snnPredict, ShallowNetwork.eval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : net.biases i = 0 := by rw [hb]; rfl
  rw [ShallowNetwork.ridgeAtom_def, hbi, add_zero]

/-- Dataset prediction vector `(snnPredict net (X j))_{j : Fin N}` of a shallow ReLU network on
`N` feature samples `X : Fin N → EuclideanSpace ℝ (Fin d)` (Section 2.2, `SNNT`). -/
def snnDatasetPredict {N d m : ℕ} (net : ShallowNetwork.Params d m)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → ℝ :=
  fun j ↦ snnPredict net (X j)

@[simp]
theorem snnDatasetPredict_apply {N d m : ℕ} (net : ShallowNetwork.Params d m)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    snnDatasetPredict net X j = snnPredict net (X j) := by rfl

/-- Optimal value `p^\star` of the non-convex homogeneous ReLU shallow neural network training
problem (Section 2.2, `SNNT`) of width `m` under loss `L : (Fin N → ℝ) → ℝ`. -/
def snnOptVal {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (L : (Fin N → ℝ) → ℝ) : ℝ :=
  sInf ((fun net : ShallowNetwork.Params d m ↦ L (snnDatasetPredict net X)) ''
    {net | HasZeroBiases net})

lemma snnOptVal_def {N d : ℕ} (m : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (L : (Fin N → ℝ) → ℝ) :
    snnOptVal m X L =
      sInf ((fun net : ShallowNetwork.Params d m ↦ L (snnDatasetPredict net X)) ''
        {net | HasZeroBiases net}) := by rfl

/-- Half-space activation indicator `𝟙(⟪x, s⟫ ≥ 0) ∈ {0, 1}` (Sections 2.2 and 3). -/
def actBit {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ ⟪x, s⟫_ℝ then 1 else 0

lemma actBit_def {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) :
    actBit x s = if 0 ≤ ⟪x, s⟫_ℝ then 1 else 0 := by rfl

@[simp]
theorem actBit_of_nonneg {d : ℕ} {x s : EuclideanSpace ℝ (Fin d)} (h : 0 ≤ ⟪x, s⟫_ℝ) :
    actBit x s = 1 := by
  simp [actBit, h]

@[simp]
theorem actBit_of_neg {d : ℕ} {x s : EuclideanSpace ℝ (Fin d)} (h : ⟪x, s⟫_ℝ < 0) :
    actBit x s = 0 := by
  simp [actBit, not_le.mpr h]

/-- `actBit x s` takes values in `{0, 1}`. -/
theorem actBit_eq_zero_or_one {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) :
    actBit x s = 0 ∨ actBit x s = 1 := by
  by_cases h : 0 ≤ ⟪x, s⟫_ℝ
  · exact Or.inr (actBit_of_nonneg h)
  · exact Or.inl (actBit_of_neg (lt_of_not_ge h))

/-- `actBit x s` is non-negative. -/
theorem actBit_nonneg {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) : 0 ≤ actBit x s := by
  rcases actBit_eq_zero_or_one x s with h | h <;> linarith

/-- `actBit x s` is bounded above by `1`. -/
theorem actBit_le_one {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) : actBit x s ≤ 1 := by
  rcases actBit_eq_zero_or_one x s with h | h <;> linarith

@[simp]
theorem actBit_sq {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) : (actBit x s) ^ 2 = actBit x s := by
  rcases actBit_eq_zero_or_one x s with h | h <;> simp [h]

@[simp]
theorem abs_actBit {d : ℕ} (x s : EuclideanSpace ℝ (Fin d)) : |actBit x s| = actBit x s :=
  abs_of_nonneg (actBit_nonneg x s)

/-- Activation-state vector `d_j ∈ {0, 1}^P` of a feature vector `x` across `P` sampling vectors
`S : Fin P → EuclideanSpace ℝ (Fin d)` (Section 3). -/
def actVec {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin P → ℝ :=
  fun i ↦ actBit x (S i)

@[simp]
theorem actVec_apply {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin P) :
    actVec S x i = actBit x (S i) := by rfl

/-- Diagonal activation matrix `D = diag(𝟙(X s ⪰ 0)) ∈ ℝ^{N × N}` induced on dataset `X` by
sampling vector `s` (Section 2.2, Eq. (1)). -/
def actDiag {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun j ↦ actBit (X j) s)

lemma actDiag_def {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) :
    actDiag X s = Matrix.diagonal (fun j ↦ actBit (X j) s) := by rfl

@[simp]
theorem actDiag_apply_same {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    actDiag X s j j = actBit (X j) s := by
  simp [actDiag]

/-- Set `𝒟_X = { diag(𝟙(X s ⪰ 0)) : s ∈ ℝ^d }` of all ReLU hyperplane activation patterns on
dataset `X` (Section 2.2, Eq. (1)). -/
def activationPatternSet {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  Set.range (actDiag X)

@[simp]
theorem mem_activationPatternSet_iff {N d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {D : Matrix (Fin N) (Fin N) ℝ} :
    D ∈ activationPatternSet X ↔ ∃ s : EuclideanSpace ℝ (Fin d), actDiag X s = D := by rfl

/-- Every induced diagonal activation matrix belongs to `activationPatternSet X`. -/
theorem actDiag_mem_activationPatternSet {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) :
    actDiag X s ∈ activationPatternSet X := ⟨s, rfl⟩

/-- `activationPatternSet X` is always finite and contains at most `2 ^ N` matrices. -/
theorem finite_activationPatternSet {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (activationPatternSet X).Finite ∧ (activationPatternSet X).ncard ≤ 2 ^ N := by
  classical
  let emb : (Fin N → Bool) → Matrix (Fin N) (Fin N) ℝ :=
    fun b ↦ Matrix.diagonal (fun j ↦ if b j then 1 else 0)
  have hsub : activationPatternSet X ⊆ emb '' (Set.univ : Set (Fin N → Bool)) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨fun j ↦ decide (0 ≤ ⟪X j, s⟫_ℝ), Set.mem_univ _, ?_⟩
    ext j₁ j₂
    by_cases h : j₁ = j₂
    · subst h; simp [emb, actDiag, actBit]
    · simp [emb, actDiag, Matrix.diagonal_apply_ne _ h]
  have hfin : (emb '' (Set.univ : Set (Fin N → Bool))).Finite := Set.finite_univ.image emb
  refine ⟨hfin.subset hsub, ?_⟩
  calc (activationPatternSet X).ncard
      ≤ (emb '' (Set.univ : Set (Fin N → Bool))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (Set.univ : Set (Fin N → Bool)).ncard := Set.ncard_image_le Set.finite_univ
    _ = 2 ^ N := by simp

/-- Polyhedral activation cone `𝒦_D = { u ∈ ℝ^d : (2 D - I) X u ⪰ 0 }` associated with a diagonal
activation matrix `D` on dataset `X` (Section 2.2, `SCNNT`). -/
def activationCone {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin N) (Fin N) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ j : Fin N, 0 ≤ (2 * D j j - 1) * ⟪X j, u⟫_ℝ}

@[simp]
theorem mem_activationCone_iff {N d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {D : Matrix (Fin N) (Fin N) ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ activationCone X D ↔ ∀ j : Fin N, 0 ≤ (2 * D j j - 1) * ⟪X j, u⟫_ℝ := by rfl

/-- The zero vector belongs to every `activationCone X D`. -/
theorem zero_mem_activationCone {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin N) (Fin N) ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ activationCone X D := by
  simp [activationCone]

/-- Closure of `activationCone X D` under vector addition. -/
theorem add_mem_activationCone {N d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {D : Matrix (Fin N) (Fin N) ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ activationCone X D) (hv : v ∈ activationCone X D) :
    u + v ∈ activationCone X D := by
  intro j
  rw [inner_add_right, mul_add]
  exact add_nonneg (hu j) (hv j)

/-- Closure of `activationCone X D` under non-negative scalar multiplication. -/
theorem smul_mem_activationCone {N d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {D : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 0 ≤ c) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ activationCone X D) :
    c • u ∈ activationCone X D := by
  intro j
  rw [inner_smul_right, mul_left_comm]
  exact mul_nonneg hc (hu j)

/-- Every `activationCone X D` is a convex subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_activationCone {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin N) (Fin N) ℝ) :
    Convex ℝ (activationCone X D) := by
  intro u hu v hv a b ha hb _
  exact add_mem_activationCone (smul_mem_activationCone ha hu) (smul_mem_activationCone hb hv)

/-- Every sampling vector `s` belongs to its own induced activation cone
`activationCone X (actDiag X s)`. -/
theorem self_mem_activationCone_actDiag {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) :
    s ∈ activationCone X (actDiag X s) := by
  intro j
  rw [actDiag_apply_same]
  by_cases h : 0 ≤ ⟪X j, s⟫_ℝ
  · rw [actBit_of_nonneg h]; linarith
  · have hlt : ⟪X j, s⟫_ℝ < 0 := lt_of_not_ge h
    rw [actBit_of_neg hlt]; linarith

/-- Cone-feasibility predicate `∀ i, ν i ∈ 𝒦_i ∧ ω i ∈ 𝒦_i` for SCNN weights `(ν, ω)` with respect
to dataset `X` and sampling vectors `S` (Section 2.2, `SCNNT`). -/
def scnnConeFeasible {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin P, ν i ∈ activationCone X (actDiag X (S i)) ∧
    ω i ∈ activationCone X (actDiag X (S i))

@[simp]
theorem scnnConeFeasible_iff {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {ν ω : Fin P → EuclideanSpace ℝ (Fin d)} :
    scnnConeFeasible X S ν ω ↔
      ∀ i : Fin P, ν i ∈ activationCone X (actDiag X (S i)) ∧
        ω i ∈ activationCone X (actDiag X (S i)) := by rfl

/-- Zero cone weights `(0, 0)` are cone-feasible for every dataset `X` and sampling family `S`. -/
theorem scnnConeFeasible_zero {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    scnnConeFeasible X S 0 0 := fun _ ↦ ⟨zero_mem_activationCone _ _, zero_mem_activationCone _ _⟩

/-- Convex SCNN prediction `∑ i, 𝟙(⟪x, S i⟫ ≥ 0) * ⟪x, ν i - ω i⟫` at a single input `x`
(Sections 2.2 and 5). -/
def scnnPredict {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin P, actBit x (S i) * ⟪x, ν i - ω i⟫_ℝ

lemma scnnPredict_def {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    scnnPredict S ν ω x = ∑ i : Fin P, actBit x (S i) * ⟪x, ν i - ω i⟫_ℝ := by rfl

@[simp]
theorem scnnPredict_zero {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    scnnPredict S 0 0 x = 0 := by
  simp [scnnPredict]

/-- Dataset prediction vector `∑ i, D_i X (ν_i - ω_i)` of an SCNN across `X` (Section 2.2,
`SCNNT`). -/
def scnnDatasetPredict {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) : Fin N → ℝ :=
  fun j ↦ scnnPredict S ν ω (X j)

@[simp]
theorem scnnDatasetPredict_apply {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    scnnDatasetPredict X S ν ω j = scnnPredict S ν ω (X j) := by rfl

/-- Optimal value `p^\star` of the convex SCNN training problem (Section 2.2, `SCNNT`)
with respect to sampling vectors `S` and loss `L : (Fin N → ℝ) → ℝ`. -/
def scnnOptVal {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (L : (Fin N → ℝ) → ℝ) : ℝ :=
  sInf ((fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
      L (scnnDatasetPredict X S p.1 p.2)) ''
    {p | scnnConeFeasible X S p.1 p.2})

lemma scnnOptVal_def {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (L : (Fin N → ℝ) → ℝ) :
    scnnOptVal X S L =
      sInf ((fun p : (Fin P → EuclideanSpace ℝ (Fin d)) × (Fin P → EuclideanSpace ℝ (Fin d)) ↦
          L (scnnDatasetPredict X S p.1 p.2)) ''
        {p | scnnConeFeasible X S p.1 p.2}) := by rfl

end SCNN

/-! ### 3. Modified features, modified samples, and linear-regression weight vectors -/

section ModifiedSpace

/-- Outer-product matrix `x d^\top ∈ ℝ^{d × P}` pairing a feature vector `x` with its activation
vector `actVec S x` (Section 3). -/
def featureActMatrix {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin P) ℝ :=
  Matrix.of fun k i ↦ x k * actBit x (S i)

@[simp]
theorem featureActMatrix_apply {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (i : Fin P) :
    featureActMatrix S x k i = x k * actBit x (S i) := by rfl

/-- Single-block vectorized feature expansion `vec(x d^\top) ∈ ℝ^{Pd}` (Section 3). -/
def expandedFeature {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin (P * d) → ℝ :=
  colVec (featureActMatrix S x)

lemma expandedFeature_def {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    expandedFeature S x = colVec (featureActMatrix S x) := by rfl

@[simp]
theorem expandedFeature_finProdFinEquiv {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin P) (k : Fin d) :
    expandedFeature S x (finProdFinEquiv (i, k)) = x k * actBit x (S i) := by
  simp [expandedFeature]

/-- Doubled modified feature vector `x̂ = (vec(x d^\top), vec(x d^\top)) ∈ ℝ^{2Pd}`
(Sections 3 and 4). -/
def modifiedFeature {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin (2 * (P * d)) → ℝ :=
  pairBlockVec (expandedFeature S x) (expandedFeature S x)

lemma modifiedFeature_def {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    modifiedFeature S x = pairBlockVec (expandedFeature S x) (expandedFeature S x) := by rfl

@[simp]
theorem modifiedFeature_inl {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin P) (k : Fin d) :
    modifiedFeature S x (modFeatureIdxEquiv P d (Sum.inl (i, k))) = x k * actBit x (S i) := by
  simp [modifiedFeature]

@[simp]
theorem modifiedFeature_inr {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin P) (k : Fin d) :
    modifiedFeature S x (modFeatureIdxEquiv P d (Sum.inr (i, k))) = x k * actBit x (S i) := by
  simp [modifiedFeature]

/-- Modified sample `ẑ = (x̂, y) = (vec(x d^\top), vec(x d^\top), y) ∈ ℝ^{2Pd + 1}`
(Section 3). -/
def modifiedSample {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : Fin (2 * (P * d) + 1) → ℝ :=
  Fin.snoc (modifiedFeature S x) y

lemma modifiedSample_def {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    modifiedSample S x y = Fin.snoc (modifiedFeature S x) y := by rfl

@[simp]
theorem modifiedSample_castSucc {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (idx : Fin (2 * (P * d))) :
    modifiedSample S x y idx.castSucc = modifiedFeature S x idx :=
  Fin.snoc_castSucc _ _ _

@[simp]
theorem modifiedSample_last {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    modifiedSample S x y (Fin.last (2 * (P * d))) = y :=
  Fin.snoc_last _ _

/-- Modified sample embedded in `PiLp p (fun _ : Fin (2 * (P * d) + 1) ↦ ℝ)` (`p = 1` for
`WDR1-SCNNT`, `p = 2` for `WDR2-SCNNT`). -/
def modifiedSampleLp (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : PiLp p (fun _ : Fin (2 * (P * d) + 1) ↦ ℝ) :=
  WithLp.toLp p (modifiedSample S x y)

lemma modifiedSampleLp_def (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    modifiedSampleLp p S x y = WithLp.toLp p (modifiedSample S x y) := by rfl

@[simp]
theorem ofLp_modifiedSampleLp (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    WithLp.ofLp (modifiedSampleLp p S x y) = modifiedSample S x y := by rfl

/-- `P × d` matrix collecting neuron weight vectors `u : Fin P → EuclideanSpace ℝ (Fin d)` as rows
(Sections 2.2 and 3). -/
def rowWeightMatrix {P d : ℕ} (u : Fin P → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin P) (Fin d) ℝ :=
  Matrix.of fun i k ↦ u i k

@[simp]
theorem rowWeightMatrix_apply {P d : ℕ} (u : Fin P → EuclideanSpace ℝ (Fin d))
    (i : Fin P) (k : Fin d) :
    rowWeightMatrix u i k = u i k := by rfl

/-- Vectorization `vec(u^\top) ∈ ℝ^{Pd}` stacking neuron vectors `(u_1, …, u_P)` in neuron-major
order compatible with `expandedFeature` (Section 3, Lemma 1 and Example 1). -/
def flattenNeuronWeights {P d : ℕ} (u : Fin P → EuclideanSpace ℝ (Fin d)) : Fin (P * d) → ℝ :=
  colVec (rowWeightMatrix u).transpose

lemma flattenNeuronWeights_def {P d : ℕ} (u : Fin P → EuclideanSpace ℝ (Fin d)) :
    flattenNeuronWeights u = colVec (rowWeightMatrix u).transpose := by rfl

@[simp]
theorem flattenNeuronWeights_finProdFinEquiv {P d : ℕ}
    (u : Fin P → EuclideanSpace ℝ (Fin d)) (i : Fin P) (k : Fin d) :
    flattenNeuronWeights u (finProdFinEquiv (i, k)) = u i k := by
  simp [flattenNeuronWeights]

/-- Doubled SCNN feature-weight vector `(vec(ν^\top), vec(-ω^\top)) ∈ ℝ^{2Pd}` (Sections 3 and
5). -/
def scnnFeatureWeight {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    Fin (2 * (P * d)) → ℝ :=
  pairBlockVec (flattenNeuronWeights ν) (flattenNeuronWeights (-ω))

lemma scnnFeatureWeight_def {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    scnnFeatureWeight ν ω = pairBlockVec (flattenNeuronWeights ν) (flattenNeuronWeights (-ω)) :=
  by rfl

@[simp]
theorem scnnFeatureWeight_inl {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    (i : Fin P) (k : Fin d) :
    scnnFeatureWeight ν ω (modFeatureIdxEquiv P d (Sum.inl (i, k))) = ν i k := by
  simp [scnnFeatureWeight]

@[simp]
theorem scnnFeatureWeight_inr {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    (i : Fin P) (k : Fin d) :
    scnnFeatureWeight ν ω (modFeatureIdxEquiv P d (Sum.inr (i, k))) = -ω i k := by
  simp [scnnFeatureWeight]

/-- Linear-regression weight vector `β = (vec(ν^\top), vec(-ω^\top), -1) ∈ ℝ^{2Pd + 1}`
(Section 3, Lemma 1 and Proposition 1). -/
def scnnRegWeight {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    Fin (2 * (P * d) + 1) → ℝ :=
  Fin.snoc (scnnFeatureWeight ν ω) (-1)

lemma scnnRegWeight_def {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    scnnRegWeight ν ω = Fin.snoc (scnnFeatureWeight ν ω) (-1) := by rfl

@[simp]
theorem scnnRegWeight_castSucc {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    (idx : Fin (2 * (P * d))) :
    scnnRegWeight ν ω idx.castSucc = scnnFeatureWeight ν ω idx :=
  Fin.snoc_castSucc _ _ _

@[simp]
theorem scnnRegWeight_last {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    scnnRegWeight ν ω (Fin.last (2 * (P * d))) = -1 :=
  Fin.snoc_last _ _

/-- Fundamental bilinear identity (Sections 3 and 5): the dot product of `scnnFeatureWeight ν ω`
with `modifiedFeature S x` equals `scnnPredict S ν ω x`. -/
theorem dotProduct_scnnFeatureWeight_modifiedFeature {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    dotProduct (scnnFeatureWeight ν ω) (modifiedFeature S x) = scnnPredict S ν ω x := by
  rw [scnnFeatureWeight_def, modifiedFeature_def, dotProduct_pairBlockVec]
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flattenNeuronWeights_finProdFinEquiv, expandedFeature_finProdFinEquiv, Pi.neg_apply,
    WithLp.ofLp_neg]
  rw [scnnPredict, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Fundamental residual identity (Section 3, Lemma 1): `β^\top ẑ = scnnPredict S ν ω x - y`. -/
theorem dotProduct_scnnRegWeight_modifiedSample {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    dotProduct (scnnRegWeight ν ω) (modifiedSample S x y) = scnnPredict S ν ω x - y := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [scnnRegWeight_castSucc, modifiedSample_castSucc, scnnRegWeight_last,
    modifiedSample_last]
  have hfeat : (∑ idx : Fin (2 * (P * d)), scnnFeatureWeight ν ω idx * modifiedFeature S x idx) =
      dotProduct (scnnFeatureWeight ν ω) (modifiedFeature S x) := rfl
  rw [hfeat, dotProduct_scnnFeatureWeight_modifiedFeature]
  ring

/-- Output-bias-augmented modified sample `(vec(x d^\top), vec(x d^\top), 1, y) ∈ ℝ^{2Pd + 2}`
(Section 3, Remark on bias weights). Hidden biases are incorporated simultaneously by extending
`x ∈ ℝ^{d+1}` with a constant `1` coordinate. -/
def augmentedModifiedSample {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : Fin (2 * (P * d) + 2) → ℝ :=
  Fin.snoc (Fin.snoc (modifiedFeature S x) 1) y

lemma augmentedModifiedSample_def {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    augmentedModifiedSample S x y = Fin.snoc (Fin.snoc (modifiedFeature S x) 1) y := by rfl

/-- Output-bias-augmented regression weight `(vec(ν^\top), vec(-ω^\top), b, -1) ∈ ℝ^{2Pd + 2}`
(Section 3, Remark on bias weights). -/
def augmentedRegWeight {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Fin (2 * (P * d) + 2) → ℝ :=
  Fin.snoc (Fin.snoc (scnnFeatureWeight ν ω) b) (-1)

lemma augmentedRegWeight_def {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    augmentedRegWeight ν ω b = Fin.snoc (Fin.snoc (scnnFeatureWeight ν ω) b) (-1) := by rfl

@[simp]
theorem augmentedModifiedSample_castSucc_castSucc {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (idx : Fin (2 * (P * d))) :
    augmentedModifiedSample S x y idx.castSucc.castSucc = modifiedFeature S x idx := by
  simp [augmentedModifiedSample]

@[simp]
theorem augmentedModifiedSample_castSucc_last {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    augmentedModifiedSample S x y (Fin.last (2 * (P * d))).castSucc = 1 := by
  simp [augmentedModifiedSample]

@[simp]
theorem augmentedModifiedSample_last {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    augmentedModifiedSample S x y (Fin.last (2 * (P * d) + 1)) = y :=
  Fin.snoc_last _ _

@[simp]
theorem augmentedRegWeight_castSucc_castSucc {P d : ℕ}
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ) (idx : Fin (2 * (P * d))) :
    augmentedRegWeight ν ω b idx.castSucc.castSucc = scnnFeatureWeight ν ω idx := by
  simp [augmentedRegWeight]

@[simp]
theorem augmentedRegWeight_castSucc_last {P d : ℕ}
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    augmentedRegWeight ν ω b (Fin.last (2 * (P * d))).castSucc = b := by
  simp [augmentedRegWeight]

@[simp]
theorem augmentedRegWeight_last {P d : ℕ} (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    augmentedRegWeight ν ω b (Fin.last (2 * (P * d) + 1)) = -1 :=
  Fin.snoc_last _ _

/-- Residual identity for bias-augmented SCNN weights (Section 3, Remark on bias weights). -/
theorem dotProduct_augmentedRegWeight_sample {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    dotProduct (augmentedRegWeight ν ω b) (augmentedModifiedSample S x y) =
      scnnPredict S ν ω x + b - y := by
  rw [augmentedRegWeight, augmentedModifiedSample, dotProduct, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hfeat : (∑ idx : Fin (2 * (P * d)), scnnFeatureWeight ν ω idx * modifiedFeature S x idx) =
      dotProduct (scnnFeatureWeight ν ω) (modifiedFeature S x) := rfl
  rw [hfeat, dotProduct_scnnFeatureWeight_modifiedFeature]
  ring

end ModifiedSpace

end

end Papers.arxiv_2407_16800
