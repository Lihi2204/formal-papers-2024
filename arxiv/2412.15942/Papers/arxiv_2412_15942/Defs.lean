module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
"The multilayer garbage disposal game", arXiv:2412.15942 (v1),
https://arxiv.org/abs/2412.15942. Original paper copyright (c) 2024 Hsin-Lun Li,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The Multilayer Garbage Disposal Game: Dynamics and Matrix Operators

This module formalizes the discrete-time single-layer and multilayer garbage disposal dynamics and
their Laplacian, block-matrix, and layer-averaged matrix representations from Hsin-Lun Li,
*The multilayer garbage disposal game* (`arXiv:2412.15942v1`,
`main.tex`), under standard Lean axioms:

1. **Single-layer column-stochastic evolution**: `IsColumnStochastic` on finite real square
   matrices, closure under identity, multiplication, and powers, preservation of vector sums and
   nonnegativity, and the time-inhomogeneous orbit `singleLayerOrbit` with total garbage
   conservation (`sum_singleLayerOrbit`) and nonnegativity preservation
   (`singleLayerOrbit_nonneg`).
2. **Multilayer garbage disposal dynamics**: the cross-layer average `layerAverage`, undirected
   incoming-edge neighborhood symmetry (`filter_adj_left_eq_neighborFinset`), the single-step
   evolution operator `multilayerStep`, the constructive trajectory `multilayerOrbit`, the
   pointwise trajectory predicate `IsMultilayerTrajectory` and its equivalence with
   `multilayerOrbit`, and the `m = 1` reduction (`layerAverage_fin_one`, `multilayerStep_fin_one`,
   `multilayerOrbit_fin_one_eq_singleLayerOrbit`).
3. **Layer transition matrices, block evolution, and averaged operator**: the per-layer operator
   `layerTransitionMatrix` ($B_j = I - \frac{1}{|E_j|} \mathscr{L}_j$), symmetry/Hermiticity and
   all-ones fixed points, connected edge/degree bounds (`Connected.sub_one_le_card_edgeFinset`,
   `Connected.degree_le_card_edgeFinset`) and column-stochasticity
   (`Connected.isColumnStochastic_layerTransitionMatrix`), connected nonnegativity preservation
   (`multilayerStep_nonneg`, `multilayerOrbit_nonneg`) and total garbage conservation
   (`sum_multilayerOrbit`), the $mn \times mn$ block operator `multilayerBlockMatrix` ($B$) with
   its trajectory power law (`uncurry_multilayerOrbit_eq_pow`) and block-power identity
   (`multilayerBlockMatrix_pow_succ`), and the layer-averaged operator `averagedLayerMatrix` ($C$)
   with its Laplacian decomposition (`averagedLayerMatrix_eq_one_sub_avg_lapMatrix`) and orbit
   reduction (`multilayerOrbit_succ_eq_layerTransitionMatrix_mul_averagedLayerMatrix_pow`).

## Main declarations

- **Column-stochastic single-layer dynamics**: `IsColumnStochastic`, `isColumnStochastic_def`,
  `isColumnStochastic_iff`, `IsColumnStochastic.nonneg`, `IsColumnStochastic.sum_col`,
  `IsColumnStochastic.one_vecMul`, `isColumnStochastic_iff_one_vecMul`, `IsColumnStochastic.one`,
  `IsColumnStochastic.mul`, `IsColumnStochastic.pow`, `IsColumnStochastic.sum_mulVec`,
  `IsColumnStochastic.mulVec_nonneg`, `singleLayerOrbit`, `singleLayerOrbit_zero`,
  `singleLayerOrbit_succ`, `sum_singleLayerOrbit`, `singleLayerOrbit_nonneg`.
- **Multilayer garbage disposal game**: `layerAverage`, `layerAverage_def`, `layerAverage_zero`,
  `layerAverage_const`, `layerAverage_nonneg`, `sum_layerAverage`,
  `filter_adj_left_eq_neighborFinset`, `multilayerStep`, `multilayerStep_def`,
  `multilayerStep_apply`, `multilayerOrbit`, `multilayerOrbit_zero`, `multilayerOrbit_succ`,
  `IsMultilayerTrajectory`, `isMultilayerTrajectory_def`, `isMultilayerTrajectory_iff`,
  `isMultilayerTrajectory_iff_apply`, `isMultilayerTrajectory_multilayerOrbit`,
  `IsMultilayerTrajectory.eq_multilayerOrbit`, `layerAverage_fin_one`, `layerAverage_fin_one_eq`,
  `multilayerStep_fin_one`.
- **Layer transition, block, and averaged matrices**: `layerTransitionMatrix`,
  `layerTransitionMatrix_def`, `isSymm_layerTransitionMatrix`, `isHermitian_layerTransitionMatrix`,
  `layerTransitionMatrix_mulVec_one`, `one_vecMul_layerTransitionMatrix`,
  `sum_layerTransitionMatrix_mulVec`, `layerTransitionMatrix_mulVec_apply`,
  `multilayerStep_eq_layerTransitionMatrix_mulVec`, `multilayerOrbit_fin_one_eq_singleLayerOrbit`,
  `Connected.sub_one_le_card_edgeFinset`, `Connected.degree_le_card_edgeFinset`,
  `Connected.isColumnStochastic_layerTransitionMatrix`, `multilayerStep_nonneg`,
  `multilayerOrbit_nonneg`, `sum_multilayerStep`, `sum_multilayerOrbit`, `multilayerBlockMatrix`,
  `multilayerBlockMatrix_def`, `multilayerBlockMatrix_apply`,
  `uncurry_multilayerStep_eq_smul_multilayerBlockMatrix_mulVec`, `uncurry_multilayerOrbit_eq_pow`,
  `multilayerBlockMatrix_pow_succ`, `averagedLayerMatrix`, `averagedLayerMatrix_def`,
  `averagedLayerMatrix_eq_one_sub_avg_lapMatrix`, `isSymm_averagedLayerMatrix`,
  `isHermitian_averagedLayerMatrix`, `averagedLayerMatrix_mulVec_one`,
  `Connected.isColumnStochastic_averagedLayerMatrix`, `layerAverage_multilayerStep`,
  `layerAverage_multilayerOrbit`,
  `multilayerOrbit_succ_eq_layerTransitionMatrix_mul_averagedLayerMatrix_pow`,
  `smul_multilayerBlockMatrix_pow_succ_apply`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.15942v1`):
- Section 1, lines 73–79 ($x(t+1) = A(t)x(t)$ with column-stochastic
  $A(t) \in M_n(\mathbb{R}_{\ge 0})$):
  `IsColumnStochastic`, `singleLayerOrbit`, `sum_singleLayerOrbit`, `singleLayerOrbit_nonneg`.
- Section 1, lines 83–88 (`\label{Model:multilayer}`, layer average $\bar{x}_i(t)$, neighborhood
  $N_{ji} = \{k : (k, i) \in E_j\}$, and multilayer update equation): `layerAverage`,
  `filter_adj_left_eq_neighborFinset`, `multilayerStep`, `multilayerOrbit`,
  `IsMultilayerTrajectory`, `isMultilayerTrajectory_multilayerOrbit`,
  `IsMultilayerTrajectory.eq_multilayerOrbit`.
- Section 2 prose, line 108 (equivalence of averaging and non-averaging when $m = 1$):
  `layerAverage_fin_one`, `layerAverage_fin_one_eq`, `multilayerStep_fin_one`,
  `multilayerOrbit_fin_one_eq_singleLayerOrbit`.
- Section 3, lines 183–204 ($B_j = I - \frac{1}{|E_j|} \mathscr{L}_j$, block matrix
  $B \in M_{mn}(\mathbb{R})$, $x_{t+1} = \frac{1}{m} B x_t$, $x_t = \frac{B^t}{m^t} x_0$, and
  block-power formula for $B^t$): `layerTransitionMatrix`,
  `multilayerStep_eq_layerTransitionMatrix_mulVec`, `Connected.sub_one_le_card_edgeFinset`,
  `Connected.degree_le_card_edgeFinset`, `Connected.isColumnStochastic_layerTransitionMatrix`,
  `multilayerOrbit_nonneg`, `sum_multilayerOrbit`, `multilayerBlockMatrix`,
  `uncurry_multilayerStep_eq_smul_multilayerBlockMatrix_mulVec`, `uncurry_multilayerOrbit_eq_pow`,
  `multilayerBlockMatrix_pow_succ`.
- Section 3, lines 206–208, 235–237, and 248–252 ($C = \frac{1}{m}\sum_{i \in [m]} B_i =
  I - \frac{1}{m} \sum_{i \in [m]} \frac{\mathscr{L}_i}{|E_i|}$, $C \mathbf{1} = \mathbf{1}$, and
  $\frac{1}{m^t} B_j (\sum_{r \in [m]} B_r)^{t-1} = \frac{1}{m} B_j C^{t-1}$):
  `averagedLayerMatrix`, `averagedLayerMatrix_eq_one_sub_avg_lapMatrix`,
  `isSymm_averagedLayerMatrix`, `isHermitian_averagedLayerMatrix`, `averagedLayerMatrix_mulVec_one`,
  `layerAverage_multilayerStep`, `layerAverage_multilayerOrbit`,
  `multilayerOrbit_succ_eq_layerTransitionMatrix_mul_averagedLayerMatrix_pow`,
  `smul_multilayerBlockMatrix_pow_succ_apply`.

-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2412_15942

/-! ### 1. Single-Layer Column-Stochastic Evolution -/

section SingleLayer

/-- A real square matrix `A` on a finite index type `ι` is *column-stochastic* if every entry of
`A` is nonnegative and every column sums to `1`. -/
def IsColumnStochastic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1

theorem isColumnStochastic_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsColumnStochastic A = ((∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1) :=
  rfl

@[simp, grind =]
theorem isColumnStochastic_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} :
    IsColumnStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1 :=
  Iff.rfl

/-- Every entry of a column-stochastic matrix is nonnegative. -/
theorem IsColumnStochastic.nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsColumnStochastic A) (i j : ι) : 0 ≤ A i j :=
  hA.1 i j

/-- Every column of a column-stochastic matrix sums to `1`. -/
theorem IsColumnStochastic.sum_col {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsColumnStochastic A) (j : ι) : ∑ i, A i j = 1 :=
  hA.2 j

/-- Left-multiplying a column-stochastic matrix by the all-ones vector yields the all-ones
vector. -/
theorem IsColumnStochastic.one_vecMul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsColumnStochastic A) : (1 : ι → ℝ) ᵥ* A = 1 := by
  ext j
  simpa [Matrix.vecMul, dotProduct] using hA.sum_col j

/-- Characterization of `IsColumnStochastic` via `(1 : ι → ℝ) ᵥ* A = 1`. -/
theorem isColumnStochastic_iff_one_vecMul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} :
    IsColumnStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ (1 : ι → ℝ) ᵥ* A = 1 := by
  simp [funext_iff, Matrix.vecMul, dotProduct]

/-- The identity matrix on a finite index type is column-stochastic. -/
theorem IsColumnStochastic.one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsColumnStochastic (1 : Matrix ι ι ℝ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply]

/-- The product of two column-stochastic matrices is column-stochastic. -/
theorem IsColumnStochastic.mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : IsColumnStochastic A) (hB : IsColumnStochastic B) :
    IsColumnStochastic (A * B) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.nonneg i k) (hB.nonneg k j)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hA.sum_col, one_mul]
    exact hB.sum_col j

/-- Any natural power of a column-stochastic matrix is column-stochastic. -/
theorem IsColumnStochastic.pow {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsColumnStochastic A) (t : ℕ) :
    IsColumnStochastic (A ^ t) := by
  induction t with
  | zero => simpa using IsColumnStochastic.one
  | succ t ih => rw [pow_succ]; exact ih.mul hA

/-- Applying a column-stochastic matrix to a vector preserves the sum of its entries. -/
theorem IsColumnStochastic.sum_mulVec {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsColumnStochastic A) (x : ι → ℝ) :
    ∑ i, (A *ᵥ x) i = ∑ i, x i := by
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hA.sum_col, one_mul]

/-- Applying a column-stochastic matrix preserves entrywise nonnegativity of vectors. -/
theorem IsColumnStochastic.mulVec_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsColumnStochastic A) {x : ι → ℝ} (hx : 0 ≤ x) :
    0 ≤ A *ᵥ x := fun i ↦
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i j) (hx j)

/-- Trajectory of the single-layer garbage disposal dynamics $x(t + 1) = A(t) x(t)$ starting from
initial garbage profile `x₀`. -/
noncomputable def singleLayerOrbit {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A t *ᵥ singleLayerOrbit A x₀ t

@[simp, grind =]
theorem singleLayerOrbit_zero {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    singleLayerOrbit A x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem singleLayerOrbit_succ {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (t : ℕ) :
    singleLayerOrbit A x₀ (t + 1) = A t *ᵥ singleLayerOrbit A x₀ t :=
  rfl

/-- Total garbage across all agents is conserved at every time step under column-stochastic
single-layer evolution. -/
theorem sum_singleLayerOrbit {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ t, IsColumnStochastic (A t)) (x₀ : Fin n → ℝ) (t : ℕ) :
    ∑ i : Fin n, singleLayerOrbit A x₀ t i = ∑ i : Fin n, x₀ i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [singleLayerOrbit_succ, (hA t).sum_mulVec, ih]

/-- Nonnegativity of agent garbage amounts is preserved at every time step under column-stochastic
single-layer evolution. -/
theorem singleLayerOrbit_nonneg {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ t, IsColumnStochastic (A t)) {x₀ : Fin n → ℝ} (hx₀ : 0 ≤ x₀) (t : ℕ) :
    0 ≤ singleLayerOrbit A x₀ t := by
  induction t with
  | zero => exact hx₀
  | succ t ih => rw [singleLayerOrbit_succ]; exact (hA t).mulVec_nonneg ih

end SingleLayer

/-! ### 2. Multilayer Garbage Disposal Dynamics -/

section Multilayer

/-- Average garbage amount $\bar{x}_i = \frac{1}{m} \sum_{k=1}^m s_{k,i}$ of agent `i` across all
`m` layers. -/
noncomputable def layerAverage {m n : ℕ} (s : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / (m : ℝ)) * ∑ k : Fin m, s k i

theorem layerAverage_def {m n : ℕ} (s : Fin m → Fin n → ℝ) (i : Fin n) :
    layerAverage s i = (1 / (m : ℝ)) * ∑ k : Fin m, s k i :=
  rfl

@[simp, grind =]
theorem layerAverage_zero {m n : ℕ} (i : Fin n) :
    layerAverage (0 : Fin m → Fin n → ℝ) i = 0 := by
  simp [layerAverage_def]

/-- When every layer holds the same agent profile `v` across `m > 0` layers, the cross-layer
average at agent `i` equals `v i`. -/
theorem layerAverage_const {m n : ℕ} (hm : 0 < m) (v : Fin n → ℝ) (i : Fin n) :
    layerAverage (fun _ : Fin m ↦ v) i = v i := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [layerAverage_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Entrywise nonnegative multilayer profiles have nonnegative cross-layer averages. -/
theorem layerAverage_nonneg {m n : ℕ} {s : Fin m → Fin n → ℝ}
    (hs : ∀ k j, 0 ≤ s k j) (i : Fin n) :
    0 ≤ layerAverage s i := by
  rw [layerAverage_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hs k i)

/-- For `0 < m`, multiplying the sum of cross-layer averages by `m` recovers the total garbage
across all layers and agents. -/
theorem sum_layerAverage {m n : ℕ} (hm : 0 < m) (s : Fin m → Fin n → ℝ) :
    (m : ℝ) * ∑ i : Fin n, layerAverage s i = ∑ k : Fin m, ∑ i : Fin n, s k i := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp_rw [layerAverage_def, ← Finset.mul_sum, ← mul_assoc]
  rw [mul_one_div_cancel hm', one_mul, Finset.sum_comm]

/-- Because each social graph `G j` is undirected, the incoming-edge neighborhood
$\{k \in [n] : (k, i) \in E_j\}$ coincides with `(G j).neighborFinset i`. -/
theorem filter_adj_left_eq_neighborFinset {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (j : Fin m) [DecidableRel (G j).Adj] (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ (G j).Adj k i) = (G j).neighborFinset i := by
  ext k
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]

/-- Single-step update operator of the multilayer garbage disposal game: each agent averages their
garbage across all `m` layers and offloads a $1 / |E_j|$ fraction along each incident edge in
layer `j`. -/
noncomputable def multilayerStep {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (s : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) : ℝ :=
  let _ := Classical.decRel (G j).Adj
  layerAverage s i *
      (1 - (((G j).neighborFinset i).card : ℝ) / ((G j).edgeFinset.card : ℝ)) +
    (1 / ((G j).edgeFinset.card : ℝ)) *
      ∑ ℓ ∈ (G j).neighborFinset i, layerAverage s ℓ

theorem multilayerStep_def {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (s : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    multilayerStep G s j i =
      let _ := Classical.decRel (G j).Adj
      layerAverage s i *
          (1 - (((G j).neighborFinset i).card : ℝ) / ((G j).edgeFinset.card : ℝ)) +
        (1 / ((G j).edgeFinset.card : ℝ)) *
          ∑ ℓ ∈ (G j).neighborFinset i, layerAverage s ℓ :=
  rfl

@[simp]
theorem multilayerStep_apply {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (s : Fin m → Fin n → ℝ) (j : Fin m) [DecidableRel (G j).Adj] (i : Fin n) :
    multilayerStep G s j i =
      layerAverage s i *
          (1 - (((G j).neighborFinset i).card : ℝ) / ((G j).edgeFinset.card : ℝ)) +
        (1 / ((G j).edgeFinset.card : ℝ)) *
          ∑ ℓ ∈ (G j).neighborFinset i, layerAverage s ℓ := by
  rw [multilayerStep_def]
  congr!

/-- Constructive trajectory of the multilayer garbage disposal game starting from initial profile
`x₀`. -/
noncomputable def multilayerOrbit {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x₀ : Fin m → Fin n → ℝ) : ℕ → Fin m → Fin n → ℝ
  | 0 => x₀
  | t + 1 => multilayerStep G (multilayerOrbit G x₀ t)

@[simp, grind =]
theorem multilayerOrbit_zero {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x₀ : Fin m → Fin n → ℝ) :
    multilayerOrbit G x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem multilayerOrbit_succ {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x₀ : Fin m → Fin n → ℝ) (t : ℕ) :
    multilayerOrbit G x₀ (t + 1) = multilayerStep G (multilayerOrbit G x₀ t) :=
  rfl

/-- Predicate characterizing a time-indexed family `x : ℕ → Fin m → Fin n → ℝ` that satisfies the
multilayer garbage disposal update rule at every time step, layer, and agent. -/
def IsMultilayerTrajectory {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x : ℕ → Fin m → Fin n → ℝ) : Prop :=
  ∀ (t : ℕ) (j : Fin m) (i : Fin n),
    let _ := Classical.decRel (G j).Adj
    x (t + 1) j i =
      ((1 / (m : ℝ)) * ∑ k : Fin m, x t k i) *
          (1 - (((G j).neighborFinset i).card : ℝ) / ((G j).edgeFinset.card : ℝ)) +
        (1 / ((G j).edgeFinset.card : ℝ)) *
          ∑ ℓ ∈ (G j).neighborFinset i, ((1 / (m : ℝ)) * ∑ k : Fin m, x t k ℓ)

theorem isMultilayerTrajectory_def {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x : ℕ → Fin m → Fin n → ℝ) :
    IsMultilayerTrajectory G x =
      ∀ (t : ℕ) (j : Fin m) (i : Fin n),
        let _ := Classical.decRel (G j).Adj
        x (t + 1) j i =
          ((1 / (m : ℝ)) * ∑ k : Fin m, x t k i) *
              (1 - (((G j).neighborFinset i).card : ℝ) / ((G j).edgeFinset.card : ℝ)) +
            (1 / ((G j).edgeFinset.card : ℝ)) *
              ∑ ℓ ∈ (G j).neighborFinset i, ((1 / (m : ℝ)) * ∑ k : Fin m, x t k ℓ) :=
  rfl

@[simp, grind =]
theorem isMultilayerTrajectory_iff {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    {x : ℕ → Fin m → Fin n → ℝ} :
    IsMultilayerTrajectory G x ↔ ∀ t, x (t + 1) = multilayerStep G (x t) := by
  simp [isMultilayerTrajectory_def, funext_iff, multilayerStep_def, layerAverage_def]

/-- Pointwise characterization of `IsMultilayerTrajectory` via `multilayerStep`. -/
theorem isMultilayerTrajectory_iff_apply {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    {x : ℕ → Fin m → Fin n → ℝ} :
    IsMultilayerTrajectory G x ↔ ∀ t j i, x (t + 1) j i = multilayerStep G (x t) j i :=
  Iff.rfl

/-- The constructive orbit `multilayerOrbit G x₀` satisfies `IsMultilayerTrajectory G`. -/
theorem isMultilayerTrajectory_multilayerOrbit {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x₀ : Fin m → Fin n → ℝ) :
    IsMultilayerTrajectory G (multilayerOrbit G x₀) := by
  simp

/-- Every trajectory satisfying `IsMultilayerTrajectory G` coincides with
`multilayerOrbit G (x 0)` at all times `t`. -/
theorem IsMultilayerTrajectory.eq_multilayerOrbit {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    {x : ℕ → Fin m → Fin n → ℝ} (hx : IsMultilayerTrajectory G x) (t : ℕ) :
    x t = multilayerOrbit G (x 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [isMultilayerTrajectory_iff.mp hx t, ih, multilayerOrbit_succ]

@[simp, grind =]
theorem layerAverage_fin_one {n : ℕ} (s : Fin 1 → Fin n → ℝ) (i : Fin n) :
    layerAverage s i = s 0 i := by
  rw [layerAverage_def, Fin.sum_univ_one]
  simp

/-- For a single layer (`m = 1`), cross-layer averaging equals the layer-`0` profile `s 0`. -/
theorem layerAverage_fin_one_eq {n : ℕ} (s : Fin 1 → Fin n → ℝ) :
    layerAverage s = s 0 :=
  funext (layerAverage_fin_one s)

/-- For a single layer (`m = 1`), cross-layer averaging is the identity, so `multilayerStep`
reduces directly to the un-averaged single-layer garbage disposal update rule on `G 0`. -/
theorem multilayerStep_fin_one {n : ℕ} (G : Fin 1 → SimpleGraph (Fin n))
    (s : Fin 1 → Fin n → ℝ) [DecidableRel (G 0).Adj] (i : Fin n) :
    multilayerStep G s 0 i =
      s 0 i *
          (1 - (((G 0).neighborFinset i).card : ℝ) / ((G 0).edgeFinset.card : ℝ)) +
        (1 / ((G 0).edgeFinset.card : ℝ)) *
          ∑ ℓ ∈ (G 0).neighborFinset i, s 0 ℓ := by
  simp

end Multilayer

/-! ### 3. Layer Transition Matrices, Block Matrix $B$, and Averaged Operator $C$ -/

section MatrixOperators

/-- Layer transition matrix $B_H = I - \frac{1}{|E(H)|} \mathscr{L}_H$ associated with a social
graph `H` on `n` agents. -/
noncomputable def layerTransitionMatrix {n : ℕ} (H : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let _ := Classical.decRel H.Adj
  (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (H.edgeFinset.card : ℝ)) • H.lapMatrix ℝ

/-- Explicit formula $B_H = I - \frac{1}{|E(H)|} \mathscr{L}_H$ for `layerTransitionMatrix` under
any decidability instance on `H.Adj`. -/
theorem layerTransitionMatrix_def {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    layerTransitionMatrix H =
      (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (H.edgeFinset.card : ℝ)) • H.lapMatrix ℝ := by
  unfold layerTransitionMatrix
  congr!

/-- The layer transition matrix `layerTransitionMatrix H` is symmetric. -/
theorem isSymm_layerTransitionMatrix {n : ℕ} (H : SimpleGraph (Fin n)) :
    (layerTransitionMatrix H).IsSymm := by
  classical
  rw [layerTransitionMatrix_def]
  exact Matrix.isSymm_one.sub ((H.isSymm_lapMatrix ℝ).smul _)

/-- The layer transition matrix `layerTransitionMatrix H` is Hermitian. -/
theorem isHermitian_layerTransitionMatrix {n : ℕ} (H : SimpleGraph (Fin n)) :
    (layerTransitionMatrix H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_layerTransitionMatrix H

/-- Right-multiplying `layerTransitionMatrix H` by the all-ones vector yields the all-ones
vector. -/
theorem layerTransitionMatrix_mulVec_one {n : ℕ} (H : SimpleGraph (Fin n)) :
    layerTransitionMatrix H *ᵥ 1 = 1 := by
  classical
  rw [layerTransitionMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    H.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero]

/-- Left-multiplying `layerTransitionMatrix H` by the all-ones vector yields the all-ones
vector. -/
theorem one_vecMul_layerTransitionMatrix {n : ℕ} (H : SimpleGraph (Fin n)) :
    (1 : Fin n → ℝ) ᵥ* layerTransitionMatrix H = 1 := by
  rw [← Matrix.mulVec_transpose, (isSymm_layerTransitionMatrix H).eq,
    layerTransitionMatrix_mulVec_one]

/-- Multiplying any vector by `layerTransitionMatrix H` preserves the sum of its entries. -/
theorem sum_layerTransitionMatrix_mulVec {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n → ℝ) :
    ∑ i : Fin n, (layerTransitionMatrix H *ᵥ v) i = ∑ i : Fin n, v i := by
  have h1 := one_vecMul_layerTransitionMatrix H
  calc
    ∑ i : Fin n, (layerTransitionMatrix H *ᵥ v) i
        = (1 : Fin n → ℝ) ⬝ᵥ (layerTransitionMatrix H *ᵥ v) := by simp [dotProduct]
    _ = ((1 : Fin n → ℝ) ᵥ* layerTransitionMatrix H) ⬝ᵥ v :=
        Matrix.dotProduct_mulVec 1 (layerTransitionMatrix H) v
    _ = (1 : Fin n → ℝ) ⬝ᵥ v := by rw [h1]
    _ = ∑ i : Fin n, v i := by simp [dotProduct]

/-- Pointwise action of `layerTransitionMatrix H` on a vector `v : Fin n → ℝ`. -/
theorem layerTransitionMatrix_mulVec_apply {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (v : Fin n → ℝ) (i : Fin n) :
    (layerTransitionMatrix H *ᵥ v) i =
      v i * (1 - ((H.neighborFinset i).card : ℝ) / (H.edgeFinset.card : ℝ)) +
        (1 / (H.edgeFinset.card : ℝ)) * ∑ ℓ ∈ H.neighborFinset i, v ℓ := by
  rw [layerTransitionMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, H.lapMatrix_mulVec_apply, smul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- Matrix-vector bridge: in each layer `j`, `multilayerStep G s j` equals
`layerTransitionMatrix (G j)` applied to `layerAverage s`. -/
theorem multilayerStep_eq_layerTransitionMatrix_mulVec {m n : ℕ}
    (G : Fin m → SimpleGraph (Fin n)) (s : Fin m → Fin n → ℝ) (j : Fin m) :
    multilayerStep G s j = layerTransitionMatrix (G j) *ᵥ layerAverage s := by
  classical
  ext i
  rw [multilayerStep_apply, layerTransitionMatrix_mulVec_apply]

/-- For a single layer (`m = 1`), the layer-`0` trajectory of `multilayerOrbit` coincides with
the time-homogeneous `singleLayerOrbit` driven by `layerTransitionMatrix (G 0)`. -/
theorem multilayerOrbit_fin_one_eq_singleLayerOrbit {n : ℕ} (G : Fin 1 → SimpleGraph (Fin n))
    (x₀ : Fin 1 → Fin n → ℝ) (t : ℕ) :
    multilayerOrbit G x₀ t 0 =
      singleLayerOrbit (fun _ ↦ layerTransitionMatrix (G 0)) (x₀ 0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [multilayerOrbit_succ, multilayerStep_eq_layerTransitionMatrix_mulVec,
      layerAverage_fin_one_eq, ih, singleLayerOrbit_succ]

/-- Every connected simple graph on `Fin n` has at least `n - 1` edges. -/
theorem Connected.sub_one_le_card_edgeFinset {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.Connected) [DecidableRel H.Adj] :
    n - 1 ≤ H.edgeFinset.card := by
  have hcard := hH.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, Nat.card_eq_fintype_card, ← H.edgeFinset_card] at hcard
  omega

/-- Every vertex in a connected simple graph on `Fin n` has degree at most the total number of
edges. -/
theorem Connected.degree_le_card_edgeFinset {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.Connected) [DecidableRel H.Adj] (i : Fin n) :
    H.degree i ≤ H.edgeFinset.card := by
  have hdeg : H.degree i < n := by simpa using H.degree_lt_card_verts i
  have hedge := Connected.sub_one_le_card_edgeFinset hH
  omega

/-- For any connected simple graph `H` on `Fin n`, the layer transition matrix
`layerTransitionMatrix H` is column-stochastic. -/
theorem Connected.isColumnStochastic_layerTransitionMatrix {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.Connected) :
    IsColumnStochastic (layerTransitionMatrix H) := by
  classical
  rw [isColumnStochastic_iff_one_vecMul]
  refine ⟨fun i j ↦ ?_, one_vecMul_layerTransitionMatrix H⟩
  rw [layerTransitionMatrix_def]
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
      SimpleGraph.irrefl, ↓reduceIte, sub_zero, smul_eq_mul]
    rcases Nat.eq_zero_or_pos H.edgeFinset.card with h0 | hpos
    · simp [h0]
    · have hle : (H.degree i : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
        exact_mod_cast Connected.degree_le_card_edgeFinset hH i
      have hpos' : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hpos
      have hdiv : (1 / (H.edgeFinset.card : ℝ)) * (H.degree i : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div]
        exact (div_le_one hpos').mpr hle
      linarith
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply, zero_sub,
      smul_eq_mul, mul_neg, sub_neg_eq_add, zero_add]
    by_cases hadj : H.Adj i j
    · simp only [hadj, ↓reduceIte, mul_one]
      positivity
    · simp [hadj]

/-- For connected social layers, `multilayerStep` preserves nonnegativity of garbage amounts. -/
theorem multilayerStep_nonneg {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hG : ∀ k, (G k).Connected) {s : Fin m → Fin n → ℝ} (hs : ∀ j i, 0 ≤ s j i)
    (j : Fin m) (i : Fin n) :
    0 ≤ multilayerStep G s j i := by
  rw [multilayerStep_eq_layerTransitionMatrix_mulVec]
  exact (Connected.isColumnStochastic_layerTransitionMatrix (hG j)).mulVec_nonneg
    (fun ℓ ↦ layerAverage_nonneg hs ℓ) i

/-- For connected social layers, nonnegativity of initial garbage amounts is preserved across all
time steps, layers, and agents. -/
theorem multilayerOrbit_nonneg {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hG : ∀ k, (G k).Connected) {x₀ : Fin m → Fin n → ℝ} (hx₀ : ∀ j i, 0 ≤ x₀ j i)
    (t : ℕ) (j : Fin m) (i : Fin n) :
    0 ≤ multilayerOrbit G x₀ t j i := by
  induction t generalizing j i with
  | zero => exact hx₀ j i
  | succ t ih => exact multilayerStep_nonneg hG (fun k ℓ ↦ ih k ℓ) j i

/-- For `0 < m`, a single step `multilayerStep` conserves total garbage across all layers and
agents. -/
theorem sum_multilayerStep {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m)
    (s : Fin m → Fin n → ℝ) :
    ∑ j : Fin m, ∑ i : Fin n, multilayerStep G s j i =
      ∑ j : Fin m, ∑ i : Fin n, s j i := by
  simp_rw [multilayerStep_eq_layerTransitionMatrix_mulVec, sum_layerTransitionMatrix_mulVec]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sum_layerAverage hm s

/-- For `0 < m`, total garbage across all layers and agents is conserved at every time step along
`multilayerOrbit`. -/
theorem sum_multilayerOrbit {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m)
    (x₀ : Fin m → Fin n → ℝ) (t : ℕ) :
    ∑ j : Fin m, ∑ i : Fin n, multilayerOrbit G x₀ t j i =
      ∑ j : Fin m, ∑ i : Fin n, x₀ j i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [multilayerOrbit_succ, sum_multilayerStep hm, ih]

/-- Block matrix $B \in M_{mn}(\mathbb{R})$ whose $(p_1, q_1)$-block equals
`layerTransitionMatrix (G p.1)` for every column block $q_1 \in \mathrm{Fin}\, m$. -/
noncomputable def multilayerBlockMatrix {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun p q ↦ layerTransitionMatrix (G p.1) p.2 q.2

theorem multilayerBlockMatrix_def {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    multilayerBlockMatrix G = Matrix.of fun p q ↦ layerTransitionMatrix (G p.1) p.2 q.2 :=
  rfl

@[simp, grind =]
theorem multilayerBlockMatrix_apply {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (p q : Fin m × Fin n) :
    multilayerBlockMatrix G p q = layerTransitionMatrix (G p.1) p.2 q.2 :=
  rfl

/-- Block-matrix evolution identity $x(t + 1) = \frac{1}{m} B x(t)$ for `multilayerStep` in
uncurried coordinates on `Fin m × Fin n`. -/
theorem uncurry_multilayerStep_eq_smul_multilayerBlockMatrix_mulVec {m n : ℕ}
    (G : Fin m → SimpleGraph (Fin n)) (s : Fin m → Fin n → ℝ) :
    Function.uncurry (multilayerStep G s) =
      (1 / (m : ℝ)) • (multilayerBlockMatrix G *ᵥ Function.uncurry s) := by
  ext ⟨j, i⟩
  rw [Function.uncurry_apply_pair, multilayerStep_eq_layerTransitionMatrix_mulVec, Pi.smul_apply,
    smul_eq_mul]
  change (∑ ℓ : Fin n, layerTransitionMatrix (G j) i ℓ * layerAverage s ℓ) =
    (1 / (m : ℝ)) * ∑ q : Fin m × Fin n, multilayerBlockMatrix G (j, i) q * Function.uncurry s q
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [layerAverage_def, multilayerBlockMatrix_apply, Function.uncurry_apply_pair,
    ← Finset.mul_sum]
  ring

/-- Block-matrix power formula $x(t) = \frac{1}{m^t} B^t x(0)$ for `multilayerOrbit` in uncurried
coordinates on `Fin m × Fin n`. -/
theorem uncurry_multilayerOrbit_eq_pow {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x₀ : Fin m → Fin n → ℝ) (t : ℕ) :
    Function.uncurry (multilayerOrbit G x₀ t) =
      ((1 / (m : ℝ)) ^ t) • ((multilayerBlockMatrix G ^ t) *ᵥ Function.uncurry x₀) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [multilayerOrbit_succ, uncurry_multilayerStep_eq_smul_multilayerBlockMatrix_mulVec, ih,
      Matrix.mulVec_smul, smul_smul, ← pow_succ', Matrix.mulVec_mulVec, ← pow_succ']

/-- Block-entry formula for positive powers $B^{s+1}$ of `multilayerBlockMatrix`: every column
block in block row `p.1` equals $B_{p.1} \left(\sum_{r=1}^m B_r\right)^s$. -/
theorem multilayerBlockMatrix_pow_succ {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (s : ℕ) (p q : Fin m × Fin n) :
    (multilayerBlockMatrix G ^ (s + 1)) p q =
      (layerTransitionMatrix (G p.1) * (∑ r : Fin m, layerTransitionMatrix (G r)) ^ s) p.2 q.2 := by
  induction s generalizing p q with
  | zero => simp
  | succ s ih =>
    rw [pow_succ (multilayerBlockMatrix G) (s + 1), Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [ih, multilayerBlockMatrix_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Matrix.sum_apply, ← Matrix.mul_apply, mul_assoc,
      ← pow_succ (∑ r : Fin m, layerTransitionMatrix (G r)) s]

/-- Layer-averaged transition matrix $C = \frac{1}{m} \sum_{r=1}^m B_r$ on `Fin n`. -/
noncomputable def averagedLayerMatrix {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / (m : ℝ)) • ∑ r : Fin m, layerTransitionMatrix (G r)

theorem averagedLayerMatrix_def {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    averagedLayerMatrix G = (1 / (m : ℝ)) • ∑ r : Fin m, layerTransitionMatrix (G r) :=
  rfl

/-- Laplacian decomposition $C = I - \frac{1}{m} \sum_{r=1}^m \frac{1}{|E_r|} \mathscr{L}_r$ of
`averagedLayerMatrix` when `0 < m`. -/
theorem averagedLayerMatrix_eq_one_sub_avg_lapMatrix {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (hm : 0 < m) [∀ r, DecidableRel (G r).Adj] :
    averagedLayerMatrix G =
      1 - (1 / (m : ℝ)) • ∑ r : Fin m, (1 / ((G r).edgeFinset.card : ℝ)) • (G r).lapMatrix ℝ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [averagedLayerMatrix_def]
  simp_rw [layerTransitionMatrix_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ m (1 : Matrix (Fin n) (Fin n) ℝ), smul_smul,
    one_div_mul_cancel hm', one_smul]

/-- The layer-averaged matrix `averagedLayerMatrix G` is symmetric. -/
theorem isSymm_averagedLayerMatrix {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    (averagedLayerMatrix G).IsSymm := by
  simp only [Matrix.IsSymm, averagedLayerMatrix_def, Matrix.transpose_smul, Matrix.transpose_sum,
    (isSymm_layerTransitionMatrix _).eq]

/-- The layer-averaged matrix `averagedLayerMatrix G` is Hermitian. -/
theorem isHermitian_averagedLayerMatrix {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    (averagedLayerMatrix G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_averagedLayerMatrix G

/-- For `0 < m`, the all-ones vector is an eigenvector of `averagedLayerMatrix G` with eigenvalue
`1`. -/
theorem averagedLayerMatrix_mulVec_one {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) (hm : 0 < m) :
    averagedLayerMatrix G *ᵥ 1 = 1 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext i
  simp only [averagedLayerMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, Matrix.sum_mulVec,
    layerTransitionMatrix_mulVec_one, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact one_div_mul_cancel hm'

/-- When `0 < m` and all layers are connected, `averagedLayerMatrix G` is column-stochastic. -/
theorem Connected.isColumnStochastic_averagedLayerMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ r, (G r).Connected) :
    IsColumnStochastic (averagedLayerMatrix G) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [averagedLayerMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦
      (Connected.isColumnStochastic_layerTransitionMatrix (hG r)).nonneg i j)
  · simp_rw [averagedLayerMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [(Connected.isColumnStochastic_layerTransitionMatrix (hG _)).sum_col j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hm'

/-- Cross-layer averaging after one step of `multilayerStep` equals `averagedLayerMatrix G`
applied to the prior cross-layer average. -/
theorem layerAverage_multilayerStep {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (s : Fin m → Fin n → ℝ) :
    layerAverage (multilayerStep G s) = averagedLayerMatrix G *ᵥ layerAverage s := by
  ext i
  simp only [layerAverage_def, multilayerStep_eq_layerTransitionMatrix_mulVec,
    averagedLayerMatrix_def, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]

/-- After `t` steps, the cross-layer average along `multilayerOrbit` equals
`averagedLayerMatrix G ^ t` applied to the initial cross-layer average `layerAverage x₀`. -/
theorem layerAverage_multilayerOrbit {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (x₀ : Fin m → Fin n → ℝ) (t : ℕ) :
    layerAverage (multilayerOrbit G x₀ t) = (averagedLayerMatrix G ^ t) *ᵥ layerAverage x₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [multilayerOrbit_succ, layerAverage_multilayerStep, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Fundamental orbit-power reduction: at time `s + 1`, the garbage vector in layer `j` equals
`(layerTransitionMatrix (G j) * averagedLayerMatrix G ^ s) *ᵥ layerAverage x₀`. -/
theorem multilayerOrbit_succ_eq_layerTransitionMatrix_mul_averagedLayerMatrix_pow {m n : ℕ}
    (G : Fin m → SimpleGraph (Fin n)) (x₀ : Fin m → Fin n → ℝ) (s : ℕ) (j : Fin m) :
    multilayerOrbit G x₀ (s + 1) j =
      (layerTransitionMatrix (G j) * averagedLayerMatrix G ^ s) *ᵥ layerAverage x₀ := by
  rw [multilayerOrbit_succ, multilayerStep_eq_layerTransitionMatrix_mulVec,
    layerAverage_multilayerOrbit, Matrix.mulVec_mulVec]

/-- Rescaled block-power identity $\frac{1}{m^{s+1}} B^{s+1}_{(j,i),(k,\ell)} =
\frac{1}{m} (B_j C^s)_{i,\ell}$ relating powers of `multilayerBlockMatrix` to powers of
`averagedLayerMatrix`. -/
theorem smul_multilayerBlockMatrix_pow_succ_apply {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (s : ℕ) (p q : Fin m × Fin n) :
    (((1 / (m : ℝ)) ^ (s + 1)) • multilayerBlockMatrix G ^ (s + 1)) p q =
      ((1 / (m : ℝ)) • (layerTransitionMatrix (G p.1) * averagedLayerMatrix G ^ s)) p.2 q.2 := by
  rw [Matrix.smul_apply, multilayerBlockMatrix_pow_succ, averagedLayerMatrix_def, smul_pow,
    Algebra.mul_smul_comm, pow_succ', smul_smul, Matrix.smul_apply]

end MatrixOperators

end Papers.arxiv_2412_15942
