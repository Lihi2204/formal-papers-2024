module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Impulsive.Basic
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Preliminaries: Temporal Hypergraphs, Tensor Polynomial Dynamics, Controllability & Observability

This module formalizes Section II of *Controllability and Observability of Temporal Hypergraphs*
by Anqi Dong, Xin Mao, and Can Chen (`arXiv:2408.12085v1`) in Lean with standard axioms.

It bridges the hypergraph spectral tensor carrier `Hypergraph.adjTensor` from
`PaperLib.Combinatorics.Hypergraph.SpectralTensor` with the cubic tensor calculus carrier
`CubicTensor` from `PaperLib.LinearAlgebra.StructuredTensor.Basic`, introduces rectangular
mode-`p` tensor-matrix multiplication, defines static and time-varying hypergraph polynomial drift
vector fields and their exact Fréchet Jacobians, and formulates nonlinear local weak and global
weak controllability and observability on real trajectories.

## Main declarations

- **Hypergraphs, adjacency tensors, and weighted/temporal families**:
  `uniformAdjTensor`, `uniformAdjTensor_apply_ite`, `IsUniform.uniformAdjTensor_apply`,
  `isSymmetric_uniformAdjTensor`, `isNonneg_uniformAdjTensor`,
  `vecContract_eq_hypermatrix_contract`, `homogForm_eq_hypermatrix_eval`,
  `vecContract_uniformAdjTensor_apply`, `vecContract_uniformAdjTensor_one`,
  `degreeSum_uniformAdjTensor`, `degreeSum_uniformAdjTensor_cons`,
  `degreeSum_uniformAdjTensor_sub_one`, `edgeWeightedTensor`, `isSymmetric_edgeWeightedTensor`,
  `edgeWeightedTensor_smul`, `edgeWeightedTensor_eq_uniformAdjTensor`,
  `IsSymmetricTensorFamily`, `IsSymmetricTemporalFamily`, `witnessUniformHypergraph`,
  `witnessUniformHypergraph_isUniform`, `witnessUniformHypergraph_degree_zero`,
  `witnessUniformHypergraph_adjTensor_isSymmetric`, `witnessUniformHypergraph_degreeSum_zero`.
- **Mode-`p` tensor-matrix multiplication and hypergraph polynomial dynamics**:
  `rectModeMatrixProd`, `rectModeMatrixProd_eq_modeMatrixProd`,
  `rectModeMatrixProd_eq_modeMatrixProd_update`, `rectModeMatrixProd_col`,
  `firstModesVecContract`, `IsSymmetric.firstModesVecContract_eq_vecContract`,
  `matContract_three_apply`, `matContract_three_add`, `matContract_three_smul`,
  `matContract_three_mulVec_comm`, `staticHypergraphDrift`, `temporalHypergraphDrift`,
  `temporalDriftJacobian`, `contDiff_temporalHypergraphDrift`,
  `IsSymmetricTemporalFamily.hasFDerivAt_temporalHypergraphDrift`,
  `IsSymmetricTemporalFamily.fderiv_temporalHypergraphDrift_apply`,
  `IsStaticHypergraphTrajectory`, `IsTemporalHypergraphTrajectory`.
- **Nonlinear controllability and observability**:
  `temporalControlRHS`, `IsPiecewiseContinuousOn`, `IsControlTrajectoryOn`,
  `IsSmoothControlTrajectoryOn`, `IsLocallyWeaklyControllableAt`, `IsWeaklyControllable`,
  `temporalOutput`, `IsOutputTrajectoryOn`, `AreOutputsIndistinguishableOn`,
  `IsLocallyWeaklyObservableAt`, `IsWeaklyObservable`,
  `isWeaklyObservable_of_injective_mulVec`, `isWeaklyControllable_of_lt_two_id`.

## Source correspondence

- **Section II.A (Hypergraphs)**:
  - Definition 1 (`manuscript.tex`, lines 117–130, eq. (1) and degree sum on line 128):
    `uniformAdjTensor`, `uniformAdjTensor_apply_ite`, `IsUniform.uniformAdjTensor_apply`,
    `isSymmetric_uniformAdjTensor`, `vecContract_uniformAdjTensor_one`,
    `degreeSum_uniformAdjTensor`, `degreeSum_uniformAdjTensor_cons`,
    `degreeSum_uniformAdjTensor_sub_one`.
  - Temporal hypergraphs (`manuscript.tex`, lines 133–134) and weighted hyperedge tensors (Section
    V, lines 446–486): `edgeWeightedTensor`, `isSymmetric_edgeWeightedTensor`,
    `edgeWeightedTensor_smul`, `edgeWeightedTensor_eq_uniformAdjTensor`,
    `IsSymmetricTensorFamily`, `IsSymmetricTemporalFamily`.
- **Section II.B (Tensor-based Polynomial Systems)**:
  - Rectangular mode-`p` tensor-matrix multiplication (`manuscript.tex`, lines 137–141):
    `rectModeMatrixProd`, `rectModeMatrixProd_eq_modeMatrixProd`, `rectModeMatrixProd_col`.
  - Definition 2 (`manuscript.tex`, lines 144–150, eq. (2) `\label{eq:hdyn}`) and temporal
    polynomial system (`manuscript.tex`, lines 153–157, eq. (3) `\label{eq:temp_system}`):
    `firstModesVecContract`, `IsSymmetric.firstModesVecContract_eq_vecContract`,
    `staticHypergraphDrift`, `temporalHypergraphDrift`, `temporalDriftJacobian`,
    `IsSymmetricTemporalFamily.hasFDerivAt_temporalHypergraphDrift`,
    `IsSymmetricTemporalFamily.fderiv_temporalHypergraphDrift_apply`,
    `IsStaticHypergraphTrajectory`, `IsTemporalHypergraphTrajectory`.
- **Section II.C (Nonlinear Controllability & Observability)**:
  - Controlled polynomial system (`manuscript.tex`, eq. (4) `\label{eq:hgdl}`, lines 176–179) and
    Definition 3 (`manuscript.tex`, lines 163–165, 172): `temporalControlRHS`,
    `IsPiecewiseContinuousOn`, `IsControlTrajectoryOn`, `IsSmoothControlTrajectoryOn`,
    `IsLocallyWeaklyControllableAt`, `IsWeaklyControllable`.
  - Output polynomial system (`manuscript.tex`, eq. (8) `\label{eq:hgdo}`, lines 349–355) and
    Definition 4 (`manuscript.tex`, lines 167–169, 172): `temporalOutput`, `IsOutputTrajectoryOn`,
    `AreOutputsIndistinguishableOn`, `IsLocallyWeaklyObservableAt`, `IsWeaklyObservable`.

## Formalization notes

None in Section II.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2408_12085

/-! ### Private combinatorial helpers -/

private def permIdxEquiv {k n : ℕ} (π : Equiv.Perm (Fin k)) :
    (Fin k → Fin n) ≃ (Fin k → Fin n) :=
  ⟨(· ∘ π), (· ∘ π.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩

private lemma image_univ_comp_perm {k n : ℕ} (π : Equiv.Perm (Fin k)) (idx : Fin k → Fin n) :
    Finset.univ.image (idx ∘ π) = Finset.univ.image idx := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨π a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨π.symm a, by simpa using ha⟩⟩

private lemma swap_mem_erase {k : ℕ} {s : Finset (Fin k)} {a b l : Fin k}
    (hb : b ∈ s) (hl : l ∈ s.erase b) : Equiv.swap a b l ∈ s.erase a := by
  rcases Finset.mem_erase.mp hl with ⟨hlb, hls⟩
  refine Finset.mem_erase.mpr ⟨fun e ↦ hlb ((Equiv.swap a b).injective
    (e.trans (Equiv.swap_apply_right a b).symm)), ?_⟩
  by_cases hla : l = a
  · subst hla; simpa using hb
  · rw [Equiv.swap_apply_of_ne_of_ne hla hlb]; exact hls

private lemma prod_erase_swap {k : ℕ} {R : Type*} [CommMonoid R]
    (s : Finset (Fin k)) (a b : Fin k) (ha : a ∈ s) (hb : b ∈ s) (f : Fin k → R) :
    ∏ l ∈ s.erase b, f (Equiv.swap a b l) = ∏ l ∈ s.erase a, f l :=
  Finset.prod_bij (fun l _ ↦ Equiv.swap a b l) (fun _ hl ↦ swap_mem_erase hb hl)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
    (fun l hl ↦ ⟨Equiv.swap a b l, by
      simpa [Equiv.swap_comm] using swap_mem_erase (a := b) (b := a) ha hl,
      Equiv.swap_apply_self a b l⟩) (fun _ _ ↦ rfl)

private lemma fin3_eq_vec {α : Type*} (idx : Fin 3 → α) {i j k : α}
    (h0 : idx 0 = i) (h1 : idx 1 = j) (h2 : idx 2 = k) : idx = ![i, j, k] := by
  funext l; fin_cases l <;> assumption

/-! ### Section 1: Hypergraphs, Adjacency Tensors, and Temporal Tensor Families -/

/-- The order-`k`, dimension-`n` Cooper–Dutle adjacency tensor `𝒜` of a hypergraph `G` on `Fin n`,
viewed as a `CubicTensor k n ℝ`. Its entry at `idx : Fin k → Fin n` is `1 / (k - 1)!` when
`Set.range idx ∈ G.edgeSet` and `0` otherwise. -/
noncomputable def uniformAdjTensor {n : ℕ} (k : ℕ) (G : Hypergraph (Fin n)) :
    CubicTensor k n ℝ := G.adjTensor k
lemma uniformAdjTensor_def {n : ℕ} (k : ℕ) (G : Hypergraph (Fin n)) :
    uniformAdjTensor k G = G.adjTensor k := rfl
@[simp, grind =] theorem uniformAdjTensor_apply {n : ℕ} (k : ℕ) (G : Hypergraph (Fin n))
    (idx : Fin k → Fin n) :
    uniformAdjTensor k G idx =
      by classical exact if Set.range idx ∈ G.edgeSet then 1 / ((k - 1).factorial : ℝ) else 0 :=
  rfl

/-- Explicit `Finset.univ.image` entry formula for `uniformAdjTensor k G`:
`(uniformAdjTensor k G)_{i_1 ⋯ i_k} = 1 / (k - 1)!` if `{i_1, …, i_k} ∈ E(G)` and `0` otherwise. -/
theorem uniformAdjTensor_apply_ite {n : ℕ} (k : ℕ) (G : Hypergraph (Fin n))
    (idx : Fin k → Fin n) :
    uniformAdjTensor k G idx = by classical exact
      if (Finset.univ.image idx : Set (Fin n)) ∈ G.edgeSet then
        1 / ((k - 1).factorial : ℝ) else 0 := by
  classical
  have hrange : (Finset.univ.image idx : Set (Fin n)) = Set.range idx := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  simp only [uniformAdjTensor_apply, hrange]

/-- Entry characterization of `uniformAdjTensor k G` for a `k`-uniform hypergraph `G`:
`(uniformAdjTensor k G)_{i_1 ⋯ i_k} = 1 / (k - 1)!` iff `idx` is injective (all `k` nodes distinct)
and `{i_1, …, i_k} ∈ E(G)`, and `0` otherwise. -/
theorem IsUniform.uniformAdjTensor_apply {n k : ℕ} {G : Hypergraph (Fin n)} (hU : G.IsUniform k)
    (idx : Fin k → Fin n) :
    uniformAdjTensor k G idx = by classical exact
      if (Function.Injective idx ∧ (Finset.univ.image idx : Set (Fin n)) ∈ G.edgeSet) then
        1 / ((k - 1).factorial : ℝ) else 0 := by
  classical
  rw [uniformAdjTensor_apply_ite]
  have hiff : (Function.Injective idx ∧ (Finset.univ.image idx : Set (Fin n)) ∈ G.edgeSet) ↔
      (Finset.univ.image idx : Set (Fin n)) ∈ G.edgeSet := by
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    have hcard : #(Finset.univ.image idx) = k :=
      hU.card_eq_of_mem_edgeFinset (Hypergraph.mem_edgeFinset.mpr h)
    have hinj := (Finset.card_image_iff (s := Finset.univ) (f := idx)).mp (by simpa using hcard)
    exact fun a b hab ↦ hinj (Finset.mem_univ a) (Finset.mem_univ b) hab
  simp only [hiff]

/-- The adjacency tensor `uniformAdjTensor k G` is symmetric under all mode permutations. -/
theorem isSymmetric_uniformAdjTensor {n : ℕ} (k : ℕ) (G : Hypergraph (Fin n)) :
    (uniformAdjTensor k G).IsSymmetric := G.isSymmetric_adjTensor k

/-- Every entry of `uniformAdjTensor k G` is nonnegative. -/
theorem isNonneg_uniformAdjTensor {n : ℕ} (k : ℕ) (G : Hypergraph (Fin n))
    (idx : Fin k → Fin n) : 0 ≤ uniformAdjTensor k G idx := G.isNonneg_adjTensor k idx

/-- The vector contraction `CubicTensor.vecContract` on `CubicTensor k n ℝ` agrees identically
with `Hypermatrix.contract` on `Hypermatrix k (Fin n) ℝ`. -/
theorem vecContract_eq_hypermatrix_contract {k n : ℕ} (A : CubicTensor k n ℝ)
    (x : Fin n → ℝ) : A.vecContract x = Hypermatrix.contract A x := by
  funext i; by_cases hk : 0 < k
  · rw [CubicTensor.vecContract_apply_of_pos hk, Hypermatrix.contract_apply_of_pos hk]
  · obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk; simp [CubicTensor.vecContract_apply]

/-- The homogeneous polynomial form `CubicTensor.homogForm` on `CubicTensor k n ℝ` agrees
identically with `Hypermatrix.eval` on `Hypermatrix k (Fin n) ℝ`. -/
theorem homogForm_eq_hypermatrix_eval {k n : ℕ} (A : CubicTensor k n ℝ) (x : Fin n → ℝ) :
    A.homogForm x = Hypermatrix.eval A x := rfl

/-- Combinatorial formula for `(uniformAdjTensor k G).vecContract x` on a `k`-uniform hypergraph
(`1 ≤ k`): the `i`-th component sums `∏_{v ∈ e \ {i}} x_v` over all hyperedges `e` incident to
`i`. -/
theorem vecContract_uniformAdjTensor_apply {n k : ℕ} (hk : 1 ≤ k) {G : Hypergraph (Fin n)}
    (hU : G.IsUniform k) (x : Fin n → ℝ) (i : Fin n) :
    (uniformAdjTensor k G).vecContract x i =
      ∑ e ∈ G.incEdgeFinset i, ∏ v ∈ e.erase i, x v := by
  rw [vecContract_eq_hypermatrix_contract, uniformAdjTensor_def,
    G.contract_adjTensor_apply hk hU x i]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext v; simp

/-- Contracting `uniformAdjTensor k G` with the all-ones vector `1` on a `k`-uniform hypergraph
(`1 ≤ k`) recovers the node degree `G.degree i`. -/
theorem vecContract_uniformAdjTensor_one {n k : ℕ} (hk : 1 ≤ k) {G : Hypergraph (Fin n)}
    (hU : G.IsUniform k) (i : Fin n) :
    (uniformAdjTensor k G).vecContract 1 i = (G.degree i : ℝ) := by
  rw [vecContract_eq_hypermatrix_contract, uniformAdjTensor_def, G.contract_adjTensor_one hk hU i]

/-- Node degree recovery formula by summing adjacency tensor entries over all multi-indices with
first coordinate fixed to `i`: `d_i = ∑_{i_2, …, i_k} 𝒜_{i i_2 ⋯ i_k}` for a `k`-uniform
hypergraph (`0 < k`). -/
theorem degreeSum_uniformAdjTensor {n k : ℕ} (hk : 0 < k) {G : Hypergraph (Fin n)}
    (hU : G.IsUniform k) (i : Fin n) :
    (∑ idx : Fin k → Fin n, if idx ⟨0, hk⟩ = i then uniformAdjTensor k G idx else 0) =
      (G.degree i : ℝ) := by
  have h1 := vecContract_uniformAdjTensor_one hk hU i
  rw [CubicTensor.vecContract_apply_of_pos hk] at h1; simpa using h1

/-- Node degree recovery formula via `Fin.cons` over all `m`-tuples of tail indices for an
`(m + 1)`-uniform hypergraph: `d_i = ∑_{i_2, …, i_{m+1}} 𝒜_{i i_2 ⋯ i_{m+1}}`. -/
theorem degreeSum_uniformAdjTensor_cons {n m : ℕ} {G : Hypergraph (Fin n)}
    (hU : G.IsUniform (m + 1)) (i : Fin n) :
    (∑ tail : Fin m → Fin n, uniformAdjTensor (m + 1) G (Fin.cons i tail)) =
      (G.degree i : ℝ) := by
  have h1 := G.contract_adjTensor_one (Nat.le_add_left 1 m) hU i
  rw [Hypermatrix.contract_apply_succ] at h1; simpa [uniformAdjTensor_def] using h1

/-- Node degree recovery formula via `Fin.cons` parameterized by `k ≥ 1`:
`(∑ tail : Fin (k - 1) → Fin n, uniformAdjTensor (k - 1 + 1) G (Fin.cons i tail)) = G.degree i`. -/
theorem degreeSum_uniformAdjTensor_sub_one {n k : ℕ} (hk : 1 ≤ k) {G : Hypergraph (Fin n)}
    (hU : G.IsUniform k) (i : Fin n) :
    (∑ tail : Fin (k - 1) → Fin n, uniformAdjTensor (k - 1 + 1) G (Fin.cons i tail)) =
      (G.degree i : ℝ) :=
  degreeSum_uniformAdjTensor_cons (by rwa [Nat.sub_add_cancel hk]) i

/-- Order-`k`, dimension-`n` symmetric hyperedge-weighted tensor assigning weight `w` to every
multi-index `idx : Fin k → Fin n` whose vertex image `Finset.univ.image idx` has cardinality `k`
(i.e. all `k` indices are distinct) and belongs to the hyperedge finset `E`, and `0` otherwise. -/
def edgeWeightedTensor {k n : ℕ} (E : Finset (Finset (Fin n))) (w : ℝ) : CubicTensor k n ℝ :=
  fun idx ↦ if #(Finset.univ.image idx) = k ∧ Finset.univ.image idx ∈ E then w else 0
lemma edgeWeightedTensor_def {k n : ℕ} (E : Finset (Finset (Fin n))) (w : ℝ) :
    edgeWeightedTensor (k := k) E w =
      fun idx ↦ if #(Finset.univ.image idx) = k ∧ Finset.univ.image idx ∈ E then w else 0 := rfl
@[simp, grind =] theorem edgeWeightedTensor_apply {k n : ℕ} (E : Finset (Finset (Fin n))) (w : ℝ)
    (idx : Fin k → Fin n) :
    edgeWeightedTensor E w idx =
      if #(Finset.univ.image idx) = k ∧ Finset.univ.image idx ∈ E then w else 0 := rfl

/-- `edgeWeightedTensor E w` is symmetric under all mode permutations. -/
theorem isSymmetric_edgeWeightedTensor {k n : ℕ} (E : Finset (Finset (Fin n))) (w : ℝ) :
    (edgeWeightedTensor (k := k) E w).IsSymmetric := by
  intro π idx; simp only [edgeWeightedTensor_apply, image_univ_comp_perm]
@[simp, grind =] theorem edgeWeightedTensor_zero {k n : ℕ} (E : Finset (Finset (Fin n))) :
    edgeWeightedTensor (k := k) E 0 = 0 := by funext idx; simp [edgeWeightedTensor_apply]
@[simp, grind =] theorem edgeWeightedTensor_empty {k n : ℕ} (w : ℝ) :
    edgeWeightedTensor (k := k) (∅ : Finset (Finset (Fin n))) w = 0 := by
  funext idx; simp [edgeWeightedTensor_apply]

/-- `edgeWeightedTensor` is additive in the weight `w`. -/
theorem edgeWeightedTensor_add {k n : ℕ} (E : Finset (Finset (Fin n))) (w₁ w₂ : ℝ) :
    edgeWeightedTensor (k := k) E (w₁ + w₂) =
      edgeWeightedTensor E w₁ + edgeWeightedTensor E w₂ := by
  funext idx; simp only [Pi.add_apply, edgeWeightedTensor_apply]; split_ifs <;> ring

/-- `edgeWeightedTensor` commutes with scalar multiplication in the weight `w`. -/
theorem edgeWeightedTensor_smul {k n : ℕ} (E : Finset (Finset (Fin n))) (c w : ℝ) :
    edgeWeightedTensor (k := k) E (c * w) = c • edgeWeightedTensor E w := by
  funext idx; simp only [Pi.smul_apply, smul_eq_mul, edgeWeightedTensor_apply]; split_ifs <;> ring

/-- For a `k`-uniform hypergraph `G`, `edgeWeightedTensor G.edgeFinset (1 / (k - 1)!)` coincides
with `uniformAdjTensor k G`. -/
theorem edgeWeightedTensor_eq_uniformAdjTensor {k n : ℕ} {G : Hypergraph (Fin n)}
    (hU : G.IsUniform k) :
    edgeWeightedTensor (k := k) G.edgeFinset (1 / ((k - 1).factorial : ℝ)) =
      uniformAdjTensor k G := by
  classical
  funext idx; rw [edgeWeightedTensor_apply, uniformAdjTensor_apply_ite]
  have hiff : (#(Finset.univ.image idx) = k ∧ Finset.univ.image idx ∈ G.edgeFinset) ↔
      (Finset.univ.image idx : Set (Fin n)) ∈ G.edgeSet := by
    rw [Hypergraph.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hU.card_eq_of_mem_edgeFinset (Hypergraph.mem_edgeFinset.mpr h), h⟩⟩
  simp only [hiff]

/-- A static multi-order tensor family `A` is symmetric up to order `k` if `A j` is symmetric for
every `j ∈ [2, k]`. -/
def IsSymmetricTensorFamily {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 2 k, (A j).IsSymmetric
lemma isSymmetricTensorFamily_def {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ) :
    IsSymmetricTensorFamily A k = (∀ j ∈ Finset.Icc 2 k, (A j).IsSymmetric) := rfl
@[simp, grind =] theorem isSymmetricTensorFamily_iff {n : ℕ}
    (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ) :
    IsSymmetricTensorFamily A k ↔ ∀ j ∈ Finset.Icc 2 k, (A j).IsSymmetric := Iff.rfl

/-- A time-varying multi-order tensor family `A` is symmetric up to order `k` if `A j t` is
symmetric for every `j ∈ [2, k]` and `t : ℝ`. -/
def IsSymmetricTemporalFamily {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 2 k, ∀ t : ℝ, (A j t).IsSymmetric
lemma isSymmetricTemporalFamily_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) :
    IsSymmetricTemporalFamily A k = (∀ j ∈ Finset.Icc 2 k, ∀ t : ℝ, (A j t).IsSymmetric) := rfl
@[simp, grind =] theorem isSymmetricTemporalFamily_iff {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) :
    IsSymmetricTemporalFamily A k ↔ ∀ j ∈ Finset.Icc 2 k, ∀ t : ℝ, (A j t).IsSymmetric := Iff.rfl

/-- Evaluating a symmetric temporal tensor family at time `t` yields a symmetric static family. -/
theorem IsSymmetricTemporalFamily.atTime {n : ℕ} {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ}
    (hA : IsSymmetricTemporalFamily A k) (t : ℝ) :
    IsSymmetricTensorFamily (fun j ↦ A j t) k := fun j hj ↦ hA j hj t
theorem IsSymmetricTensorFamily.toTemporal {n : ℕ} {A : (j : ℕ) → CubicTensor j n ℝ} {k : ℕ}
    (hA : IsSymmetricTensorFamily A k) :
    IsSymmetricTemporalFamily (fun j _ ↦ A j) k := fun j hj _ ↦ hA j hj

/-- Non-degenerate `3`-uniform hypergraph on `Fin 4` with vertex set `Set.univ` and two distinct
`3`-edges `{0, 1, 2}` and `{0, 1, 3}` sharing `{0, 1}`. -/
def witnessUniformHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {({0, 1, 2} : Set (Fin 4)), ({0, 1, 3} : Set (Fin 4))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `witnessUniformHypergraph` is `3`-uniform. -/
theorem witnessUniformHypergraph_isUniform : witnessUniformHypergraph.IsUniform 3 := by
  rintro e (rfl | rfl) <;>
    exact ⟨Set.toFinite _, by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]⟩

/-- Vertex `0` has degree `2` in `witnessUniformHypergraph`. -/
theorem witnessUniformHypergraph_degree_zero : witnessUniformHypergraph.degree 0 = 2 := by
  have hinc : witnessUniformHypergraph.incEdges 0 =
      {({0, 1, 2} : Set (Fin 4)), ({0, 1, 3} : Set (Fin 4))} := by
    ext e
    simp only [witnessUniformHypergraph, Hypergraph.mem_incEdges_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩
  have hne : ({0, 1, 2} : Set (Fin 4)) ≠ {0, 1, 3} := by
    intro h
    have h2 : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) :=
      h ▸ (by simp : (2 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)))
    simp at h2
  rw [Hypergraph.degree_def, hinc, Set.ncard_pair hne]

/-- The order-`3` adjacency tensor of `witnessUniformHypergraph` is symmetric. -/
theorem witnessUniformHypergraph_adjTensor_isSymmetric :
    (uniformAdjTensor 3 witnessUniformHypergraph).IsSymmetric :=
  isSymmetric_uniformAdjTensor 3 witnessUniformHypergraph

/-- Non-vacuity witness for Section 1: `witnessUniformHypergraph` has exact `degreeSum` recovery
`2` at vertex `0` via `degreeSum_uniformAdjTensor`. -/
theorem witnessUniformHypergraph_degreeSum_zero :
    (∑ idx : Fin 3 → Fin 4,
      if idx ⟨0, by decide⟩ = 0 then uniformAdjTensor 3 witnessUniformHypergraph idx else 0) =
        (2 : ℝ) := by
  simpa [witnessUniformHypergraph_degree_zero] using
    degreeSum_uniformAdjTensor (by decide : 0 < 3) witnessUniformHypergraph_isUniform 0

/-! ### Section 2: Mode-`p` Tensor-Matrix Multiplication and Hypergraph Polynomial Dynamics -/

/-- Rectangular mode-`p` tensor-matrix multiplication `𝒜 ×_p M` of `A : CubicTensor k n ℝ` with
`M : Matrix (Fin n) (Fin m) ℝ` along mode `p : Fin k`:
`(𝒜 ×_p M)_{i_1 ⋯ i_{p-1} j i_{p+1} ⋯ i_k} = ∑_{i_p = 1}^n 𝒜_{i_1 ⋯ i_k} M_{i_p j}`. -/
def rectModeMatrixProd {k n m : ℕ} (A : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) : ℝ :=
  ∑ i_p : Fin n, A (Function.update idx p i_p) * M i_p col
lemma rectModeMatrixProd_def {k n m : ℕ} (A : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd A p M idx col =
      ∑ i_p : Fin n, A (Function.update idx p i_p) * M i_p col := rfl
@[simp, grind =] theorem rectModeMatrixProd_apply {k n m : ℕ} (A : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd A p M idx col =
      ∑ i_p : Fin n, A (Function.update idx p i_p) * M i_p col := rfl
theorem rectModeMatrixProd_zero_left {k n m : ℕ} (p : Fin k)
    (M : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd (0 : CubicTensor k n ℝ) p M idx col = 0 := by simp [rectModeMatrixProd]
theorem rectModeMatrixProd_zero_right {k n m : ℕ} (A : CubicTensor k n ℝ)
    (p : Fin k) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd A p (0 : Matrix (Fin n) (Fin m) ℝ) idx col = 0 := by
  simp [rectModeMatrixProd]
theorem rectModeMatrixProd_add_left {k n m : ℕ} (A₁ A₂ : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd (A₁ + A₂) p M idx col =
      rectModeMatrixProd A₁ p M idx col + rectModeMatrixProd A₂ p M idx col := by
  simp only [rectModeMatrixProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem rectModeMatrixProd_add_right {k n m : ℕ} (A : CubicTensor k n ℝ) (p : Fin k)
    (M₁ M₂ : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd A p (M₁ + M₂) idx col =
      rectModeMatrixProd A p M₁ idx col + rectModeMatrixProd A p M₂ idx col := by
  simp only [rectModeMatrixProd, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem rectModeMatrixProd_smul_left {k n m : ℕ} (c : ℝ) (A : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd (c • A) p M idx col = c * rectModeMatrixProd A p M idx col := by
  simp only [rectModeMatrixProd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem rectModeMatrixProd_smul_right {k n m : ℕ} (c : ℝ) (A : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin m) ℝ) (idx : Fin k → Fin n) (col : Fin m) :
    rectModeMatrixProd A p (c • M) idx col = c * rectModeMatrixProd A p M idx col := by
  simp only [rectModeMatrixProd, Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- When `m = n`, rectangular mode-`p` multiplication agrees with `CubicTensor.modeMatrixProd`
with the transposed matrix `Mᵀ` at `Function.update idx p col`. -/
theorem rectModeMatrixProd_eq_modeMatrixProd_update {k n : ℕ} (A : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin n) ℝ) (idx : Fin k → Fin n) (col : Fin n) :
    rectModeMatrixProd A p M idx col = (A.modeMatrixProd p Mᵀ) (Function.update idx p col) := by
  simp [rectModeMatrixProd, CubicTensor.modeMatrixProd_apply, Matrix.transpose_apply]

/-- Specializing `rectModeMatrixProd_eq_modeMatrixProd_update` to `col = idx p`:
`rectModeMatrixProd A p M idx (idx p) = (A.modeMatrixProd p Mᵀ) idx`. -/
theorem rectModeMatrixProd_eq_modeMatrixProd {k n : ℕ} (A : CubicTensor k n ℝ) (p : Fin k)
    (M : Matrix (Fin n) (Fin n) ℝ) (idx : Fin k → Fin n) :
    rectModeMatrixProd A p M idx (idx p) = (A.modeMatrixProd p Mᵀ) idx := by
  rw [rectModeMatrixProd_eq_modeMatrixProd_update, Function.update_eq_self]

/-- When `m = 1`, rectangular mode-`p` multiplication with the single-column matrix of `x`
reduces to the mode-`p` tensor-vector contraction `∑ i_p, A (update idx p i_p) * x i_p`. -/
theorem rectModeMatrixProd_col {k n : ℕ} (A : CubicTensor k n ℝ) (p : Fin k)
    (x : Fin n → ℝ) (idx : Fin k → Fin n) (c : Fin 1) :
    rectModeMatrixProd A p (Matrix.of fun i (_ : Fin 1) ↦ x i) idx c =
      ∑ i_p : Fin n, A (Function.update idx p i_p) * x i_p := rfl

/-- Contraction of `A : CubicTensor j n ℝ` with `x` along the first `j - 1` modes `0, …, j - 2`,
leaving the last mode `j - 1` free: `(𝒜 ×_1 x ×_2 ⋯ ×_{j-1} x)_i` (`0` when `j = 0`). -/
def firstModesVecContract {j n : ℕ} (A : CubicTensor j n ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : 0 < j then ∑ idx : Fin j → Fin n,
    if idx ⟨j - 1, Nat.sub_lt h Nat.one_pos⟩ = i then
      A idx * ∏ l ∈ Finset.univ.erase ⟨j - 1, Nat.sub_lt h Nat.one_pos⟩, x (idx l)
    else 0 else 0
lemma firstModesVecContract_def {j n : ℕ} (A : CubicTensor j n ℝ) (x : Fin n → ℝ) :
    firstModesVecContract A x = fun i ↦ if h : 0 < j then ∑ idx : Fin j → Fin n,
      if idx ⟨j - 1, Nat.sub_lt h Nat.one_pos⟩ = i then
        A idx * ∏ l ∈ Finset.univ.erase ⟨j - 1, Nat.sub_lt h Nat.one_pos⟩, x (idx l)
      else 0 else 0 := rfl
@[simp, grind =] theorem firstModesVecContract_apply {j n : ℕ} (A : CubicTensor j n ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    firstModesVecContract A x i = if h : 0 < j then ∑ idx : Fin j → Fin n,
      if idx ⟨j - 1, Nat.sub_lt h Nat.one_pos⟩ = i then
        A idx * ∏ l ∈ Finset.univ.erase ⟨j - 1, Nat.sub_lt h Nat.one_pos⟩, x (idx l)
      else 0 else 0 := rfl

/-- Explicit entry formula for `firstModesVecContract` when `0 < j`. -/
theorem firstModesVecContract_apply_of_pos {j n : ℕ} (hj : 0 < j) (A : CubicTensor j n ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    firstModesVecContract A x i = ∑ idx : Fin j → Fin n,
      if idx ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ = i then
        A idx * ∏ l ∈ Finset.univ.erase ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩, x (idx l)
      else 0 := by simp only [firstModesVecContract_apply, hj, ↓reduceDIte]

/-- For a symmetric tensor `A : CubicTensor j n ℝ`, contracting the first `j - 1` modes
(`firstModesVecContract A x`, leaving mode `j - 1` free) agrees identically with `A.vecContract x`
(which leaves mode `0` free). -/
theorem IsSymmetric.firstModesVecContract_eq_vecContract {j n : ℕ} {A : CubicTensor j n ℝ}
    (hA : A.IsSymmetric) (x : Fin n → ℝ) : firstModesVecContract A x = A.vecContract x := by
  funext i; by_cases hj : 0 < j
  · rw [firstModesVecContract_apply_of_pos hj, CubicTensor.vecContract_apply_of_pos hj]
    let a : Fin j := ⟨0, hj⟩
    let b : Fin j := ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩
    let π : Equiv.Perm (Fin j) := Equiv.swap a b
    rw [← Equiv.sum_comp (permIdxEquiv π)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hπb : permIdxEquiv π idx b = idx a := by simp [permIdxEquiv, π]
    rw [hπb]; split_ifs with h0
    · rw [show A (permIdxEquiv π idx) = A idx from hA π idx]; congr 1
      exact prod_erase_swap Finset.univ a b (Finset.mem_univ _) (Finset.mem_univ _) (x ∘ idx)
    · rfl
  · simp [firstModesVecContract_apply, CubicTensor.vecContract_apply, hj]

/-- Explicit entry formula for the matrix contraction `A.matContract x` of an order-`3` tensor
`A : CubicTensor 3 n ℝ`: `(A.matContract x)_{i j} = ∑_{k=1}^n A_{i j k} x_k`. -/
theorem matContract_three_apply {n : ℕ} (A : CubicTensor 3 n ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    A.matContract x i j = ∑ k : Fin n, A ![i, j, k] * x k := by
  rw [CubicTensor.matContract_apply_of_two_le (by decide : 2 ≤ 3)]
  have herase : ((Finset.univ.erase (0 : Fin 3)).erase 1 : Finset (Fin 3)) = {2} := by decide
  change (∑ idx : Fin 3 → Fin n, if idx 0 = i ∧ idx 1 = j then
      A idx * ∏ l ∈ (Finset.univ.erase (0 : Fin 3)).erase 1, x (idx l) else 0) = _
  simp_rw [herase, Finset.prod_singleton]
  have hterm (idx : Fin 3 → Fin n) :
      (if idx 0 = i ∧ idx 1 = j then A idx * x (idx 2) else 0) =
        ∑ k : Fin n, if idx = ![i, j, k] then A ![i, j, k] * x k else 0 := by
    by_cases h01 : idx 0 = i ∧ idx 1 = j
    · rw [ite_eq_left h01, Finset.sum_eq_single (idx 2)]
      · rw [ite_eq_left (fin3_eq_vec idx h01.1 h01.2 rfl), ← fin3_eq_vec idx h01.1 h01.2 rfl]
      · exact fun k _ hk ↦ ite_eq_right fun heq ↦ hk (by simpa using (congrFun heq 2).symm)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right h01]
      refine (Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ h01 ?_).symm
      exact ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1⟩
  simp_rw [hterm]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- For an order-`3` tensor `A : CubicTensor 3 n ℝ`, `A.matContract x` is additive in `x`. -/
theorem matContract_three_add {n : ℕ} (A : CubicTensor 3 n ℝ) (x y : Fin n → ℝ) :
    A.matContract (x + y) = A.matContract x + A.matContract y := by
  ext i j
  simp only [Matrix.add_apply, matContract_three_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- For an order-`3` tensor `A : CubicTensor 3 n ℝ`, `A.matContract x` is homogeneous in `x`. -/
theorem matContract_three_smul {n : ℕ} (A : CubicTensor 3 n ℝ) (c : ℝ) (x : Fin n → ℝ) :
    A.matContract (c • x) = c • A.matContract x := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, matContract_three_apply, Pi.smul_apply,
    mul_left_comm, Finset.mul_sum]

/-- For a symmetric order-`3` tensor `A : CubicTensor 3 n ℝ`, the bilinear vector product
`(A.matContract u) *ᵥ v` is symmetric in `u` and `v`. -/
theorem matContract_three_mulVec_comm {n : ℕ} {A : CubicTensor 3 n ℝ} (hA : A.IsSymmetric)
    (u v : Fin n → ℝ) : (A.matContract u) *ᵥ v = (A.matContract v) *ᵥ u := by
  funext i; simp only [Matrix.mulVec, dotProduct, matContract_three_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap : A ![i, k, j] = A ![i, j, k] := by
    have hπ := hA (Equiv.swap (1 : Fin 3) 2) ![i, j, k]
    have heq : (![i, j, k] ∘ Equiv.swap (1 : Fin 3) 2) = ![i, k, j] := by
      funext l; fin_cases l <;> rfl
    simpa [heq] using hπ
  rw [hswap]; ring

/-- Static hypergraph polynomial drift vector field `∑_{j=2}^k 𝒜_j x^{j-1}` on `ℝ^n`. -/
def staticHypergraphDrift {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) : Fin n → ℝ := ∑ j ∈ Finset.Icc 2 k, (A j).vecContract x
lemma staticHypergraphDrift_def {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) : staticHypergraphDrift A k x = ∑ j ∈ Finset.Icc 2 k, (A j).vecContract x := rfl
@[simp, grind =] theorem staticHypergraphDrift_apply {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ)
    (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    staticHypergraphDrift A k x i = ∑ j ∈ Finset.Icc 2 k, (A j).vecContract x i := by
  simp [staticHypergraphDrift]

/-- The static hypergraph polynomial drift vanishes at the origin `x = 0`. -/
@[simp, grind =] theorem staticHypergraphDrift_zero {n : ℕ}
    (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ) : staticHypergraphDrift A k 0 = 0 := by
  rw [staticHypergraphDrift_def]
  exact Finset.sum_eq_zero fun j hj ↦ CubicTensor.vecContract_zero (Finset.mem_Icc.mp hj).1 (A j)

/-- When `k < 2`, the index range `[2, k]` is empty and `staticHypergraphDrift A k x = 0`. -/
theorem staticHypergraphDrift_of_lt {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ) {k : ℕ}
    (hk : k < 2) (x : Fin n → ℝ) : staticHypergraphDrift A k x = 0 := by
  rw [staticHypergraphDrift_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- For `k = 2`, `staticHypergraphDrift A 2 x` reduces to `(A 2).toMatrix *ᵥ x`. -/
theorem staticHypergraphDrift_two {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ)
    (x : Fin n → ℝ) : staticHypergraphDrift A 2 x = (A 2).toMatrix *ᵥ x := by
  rw [staticHypergraphDrift_def, Finset.Icc_self, Finset.sum_singleton,
    CubicTensor.vecContract_two_eq_mulVec]

/-- For a `k`-uniform (homogeneous) hypergraph where `A j = 0` for `j ≠ k` (`2 ≤ k`),
`staticHypergraphDrift A k x` reduces to `(A k).vecContract x`. -/
theorem staticHypergraphDrift_eq_single_of_homogeneous {n : ℕ}
    (A : (j : ℕ) → CubicTensor j n ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → A j = 0) (x : Fin n → ℝ) :
    staticHypergraphDrift A k x = (A k).vecContract x := by
  rw [staticHypergraphDrift_def, Finset.sum_eq_single k]
  · intro j hj hne; rw [hA j hj hne, CubicTensor.vecContract_zero_left]
  · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hnot

/-- For a symmetric static tensor family, `staticHypergraphDrift` coincides with the sum of
first-mode contractions `∑_{j=2}^k 𝒜_j ×_1 x ×_2 ⋯ ×_{j-1} x`. -/
theorem IsSymmetricTensorFamily.staticHypergraphDrift_eq_firstModes {n : ℕ}
    {A : (j : ℕ) → CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTensorFamily A k)
    (x : Fin n → ℝ) :
    staticHypergraphDrift A k x = ∑ j ∈ Finset.Icc 2 k, firstModesVecContract (A j) x := by
  rw [staticHypergraphDrift_def]
  exact Finset.sum_congr rfl fun j hj ↦
    (IsSymmetric.firstModesVecContract_eq_vecContract (hA j hj) x).symm

/-- Temporal hypergraph polynomial drift vector field `∑_{j=2}^k 𝒜_j(t) x^{j-1}` on `ℝ^n`. -/
def temporalHypergraphDrift {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := ∑ j ∈ Finset.Icc 2 k, (A j t).vecContract x
lemma temporalHypergraphDrift_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) :
    temporalHypergraphDrift A k x t = ∑ j ∈ Finset.Icc 2 k, (A j t).vecContract x := rfl
@[simp, grind =] theorem temporalHypergraphDrift_apply {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    temporalHypergraphDrift A k x t i = ∑ j ∈ Finset.Icc 2 k, (A j t).vecContract x i := by
  simp [temporalHypergraphDrift]

/-- At each fixed time `t`, `temporalHypergraphDrift A k x t` equals the static drift of
`fun j ↦ A j t`. -/
theorem temporalHypergraphDrift_eq_staticHypergraphDrift {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    temporalHypergraphDrift A k x t = staticHypergraphDrift (fun j ↦ A j t) k x := rfl

/-- The temporal hypergraph polynomial drift vanishes at the origin `x = 0` for all `t : ℝ`. -/
@[simp, grind =] theorem temporalHypergraphDrift_zero {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (t : ℝ) :
    temporalHypergraphDrift A k 0 t = 0 := staticHypergraphDrift_zero (fun j ↦ A j t) k

/-- When `k < 2`, `temporalHypergraphDrift A k x t = 0`. -/
theorem temporalHypergraphDrift_of_lt {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) {k : ℕ}
    (hk : k < 2) (x : Fin n → ℝ) (t : ℝ) : temporalHypergraphDrift A k x t = 0 :=
  staticHypergraphDrift_of_lt (fun j ↦ A j t) hk x

/-- For `k = 2`, `temporalHypergraphDrift A 2 x t` reduces to `(A 2 t).toMatrix *ᵥ x`. -/
theorem temporalHypergraphDrift_two {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (x : Fin n → ℝ) (t : ℝ) : temporalHypergraphDrift A 2 x t = (A 2 t).toMatrix *ᵥ x :=
  staticHypergraphDrift_two (fun j ↦ A j t) x

/-- For a `k`-uniform (homogeneous) temporal hypergraph where `A j t = 0` for `j ≠ k` (`2 ≤ k`),
`temporalHypergraphDrift A k x t` reduces to `(A k t).vecContract x`. -/
theorem temporalHypergraphDrift_eq_single_of_homogeneous {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) {k : ℕ} (hk : 2 ≤ k) (t : ℝ)
    (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → A j t = 0) (x : Fin n → ℝ) :
    temporalHypergraphDrift A k x t = (A k t).vecContract x :=
  staticHypergraphDrift_eq_single_of_homogeneous (fun j ↦ A j t) hk hA x

/-- State-space Jacobian matrix `∑_{j=2}^k (j - 1) 𝒜_j(t) x^{j-2}` of `temporalHypergraphDrift`
at `(x, t)` for a symmetric temporal tensor family. -/
def temporalDriftJacobian {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j ∈ Finset.Icc 2 k, ((j : ℝ) - 1) • (A j t).matContract x
lemma temporalDriftJacobian_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) :
    temporalDriftJacobian A k x t =
      ∑ j ∈ Finset.Icc 2 k, ((j : ℝ) - 1) • (A j t).matContract x := rfl
@[simp, grind =] theorem temporalDriftJacobian_apply {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) (i l : Fin n) :
    temporalDriftJacobian A k x t i l =
      ∑ j ∈ Finset.Icc 2 k, ((j : ℝ) - 1) * (A j t).matContract x i l := by
  simp [temporalDriftJacobian, Matrix.sum_apply]

/-- When `k = 2`, the Jacobian matrix `temporalDriftJacobian A 2 x t` is `(A 2 t).toMatrix`. -/
theorem temporalDriftJacobian_two {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (x : Fin n → ℝ) (t : ℝ) : temporalDriftJacobian A 2 x t = (A 2 t).toMatrix := by
  rw [temporalDriftJacobian_def, Finset.Icc_self, Finset.sum_singleton,
    CubicTensor.matContract_two_eq_toMatrix]; norm_num

/-- In the homogeneous case where `A j t = 0` for `j ≠ k` (`2 ≤ k`),
`temporalDriftJacobian A k x t` reduces to `((k : ℝ) - 1) • (A k t).matContract x`. -/
theorem temporalDriftJacobian_eq_single_of_homogeneous {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) {k : ℕ} (hk : 2 ≤ k) (t : ℝ)
    (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → A j t = 0) (x : Fin n → ℝ) :
    temporalDriftJacobian A k x t = ((k : ℝ) - 1) • (A k t).matContract x := by
  rw [temporalDriftJacobian_def, Finset.sum_eq_single k]
  · intro j hj hne; rw [hA j hj hne, CubicTensor.matContract_zero_left, smul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hnot

/-- At any fixed time `t`, `x ↦ temporalHypergraphDrift A k x t` is `ContDiff ℝ ⊤`. -/
theorem contDiff_temporalHypergraphDrift {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (t : ℝ) : ContDiff ℝ ⊤ (fun x ↦ temporalHypergraphDrift A k x t) :=
  ContDiff.sum fun j _ ↦ CubicTensor.contDiff_vecContract (A j t)

/-- At any fixed time `t`, `x ↦ temporalHypergraphDrift A k x t` is Fréchet differentiable. -/
theorem differentiable_temporalHypergraphDrift {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (t : ℝ) : Differentiable ℝ (fun x ↦ temporalHypergraphDrift A k x t) :=
  (contDiff_temporalHypergraphDrift A k t).differentiable (by simp)

/-- Exact Fréchet derivative of `y ↦ temporalHypergraphDrift A k y t` at `x` for a symmetric
temporal tensor family `A`. -/
theorem IsSymmetricTemporalFamily.hasFDerivAt_temporalHypergraphDrift {n : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k)
    (x : Fin n → ℝ) (t : ℝ) :
    HasFDerivAt (fun y ↦ temporalHypergraphDrift A k y t)
      (∑ j ∈ Finset.Icc 2 k, (A j t).vecContractFDeriv x) x :=
  HasFDerivAt.fun_sum fun j hj ↦
    CubicTensor.IsSymmetric.hasFDerivAt_vecContract (Finset.mem_Icc.mp hj).1 (hA j hj t) x

/-- For a symmetric temporal tensor family `A`, the Fréchet derivative of
`y ↦ temporalHypergraphDrift A k y t` at `x` applied to `v` equals
`(temporalDriftJacobian A k x t) *ᵥ v = ∑_{j=2}^k (j - 1) (𝒜_j(t) x^{j-2}) *ᵥ v`. -/
theorem IsSymmetricTemporalFamily.fderiv_temporalHypergraphDrift_apply {n : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k)
    (x v : Fin n → ℝ) (t : ℝ) :
    fderiv ℝ (fun y ↦ temporalHypergraphDrift A k y t) x v =
      (temporalDriftJacobian A k x t) *ᵥ v := by
  rw [(hA.hasFDerivAt_temporalHypergraphDrift x t).fderiv]
  funext i; rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
  change (∑ j ∈ Finset.Icc 2 k, ((A j t).vecContractFDeriv x v) i) =
    ∑ l : Fin n, temporalDriftJacobian A k x t i l * v l
  simp only [CubicTensor.vecContractFDeriv_apply, Pi.smul_apply, smul_eq_mul,
    temporalDriftJacobian_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- A curve `x : ℝ → (Fin n → ℝ)` is a trajectory of the static hypergraph polynomial system on a
time domain `I ⊆ ℝ` if `x'(t) = staticHypergraphDrift A k (x t)` for every `t ∈ I`. -/
def IsStaticHypergraphTrajectory {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ)
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (staticHypergraphDrift A k (x t)) t
lemma isStaticHypergraphTrajectory_def {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ)
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) :
    IsStaticHypergraphTrajectory A k x I =
      (∀ t ∈ I, HasDerivAt x (staticHypergraphDrift A k (x t)) t) := rfl
@[simp, grind =] theorem isStaticHypergraphTrajectory_iff {n : ℕ}
    (A : (j : ℕ) → CubicTensor j n ℝ) (k : ℕ) (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) :
    IsStaticHypergraphTrajectory A k x I ↔
      ∀ t ∈ I, HasDerivAt x (staticHypergraphDrift A k (x t)) t := Iff.rfl

/-- The zero curve `t ↦ 0` is an equilibrium trajectory of `staticHypergraphDrift` on `I`. -/
theorem isStaticHypergraphTrajectory_zero {n : ℕ} (A : (j : ℕ) → CubicTensor j n ℝ)
    (k : ℕ) (I : Set ℝ) : IsStaticHypergraphTrajectory A k (fun _ ↦ 0) I := by
  intro t _; rw [staticHypergraphDrift_zero]; exact hasDerivAt_const t (0 : Fin n → ℝ)

/-- A curve `x : ℝ → (Fin n → ℝ)` is a trajectory of the temporal hypergraph polynomial system on
a time domain `I ⊆ ℝ` if `x'(t) = temporalHypergraphDrift A k (x t) t` for every `t ∈ I`. -/
def IsTemporalHypergraphTrajectory {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (temporalHypergraphDrift A k (x t) t) t
lemma isTemporalHypergraphTrajectory_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) :
    IsTemporalHypergraphTrajectory A k x I =
      (∀ t ∈ I, HasDerivAt x (temporalHypergraphDrift A k (x t) t) t) := rfl
@[simp, grind =] theorem isTemporalHypergraphTrajectory_iff {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : ℝ → (Fin n → ℝ)) (I : Set ℝ) :
    IsTemporalHypergraphTrajectory A k x I ↔
      ∀ t ∈ I, HasDerivAt x (temporalHypergraphDrift A k (x t) t) t := Iff.rfl

/-- The zero curve `t ↦ 0` is an equilibrium trajectory of `temporalHypergraphDrift` on `I`. -/
theorem isTemporalHypergraphTrajectory_zero {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (I : Set ℝ) : IsTemporalHypergraphTrajectory A k (fun _ ↦ 0) I := by
  intro t _; rw [temporalHypergraphDrift_zero]; exact hasDerivAt_const t (0 : Fin n → ℝ)

/-! ### Section 3: Nonlinear Controllability and Observability -/

/-- Right-hand side `∑_{j=2}^k 𝒜_j(t) x^{j-1} + B(t) u` of the controlled time-varying polynomial
system of degree at most `k - 1` with linear control input. -/
def temporalControlRHS {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (u : Fin m → ℝ) (t : ℝ) :
    Fin n → ℝ := temporalHypergraphDrift A k x t + B t *ᵥ u
lemma temporalControlRHS_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x : Fin n → ℝ) (u : Fin m → ℝ) (t : ℝ) :
    temporalControlRHS A B k x u t = temporalHypergraphDrift A k x t + B t *ᵥ u := rfl
@[simp, grind =] theorem temporalControlRHS_apply {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (t : ℝ) (i : Fin n) :
    temporalControlRHS A B k x u t i = temporalHypergraphDrift A k x t i + (B t *ᵥ u) i := rfl
@[simp, grind =] theorem temporalControlRHS_zero_control {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) :
    temporalControlRHS A B k x 0 t = temporalHypergraphDrift A k x t := by simp [temporalControlRHS]
@[simp, grind =] theorem temporalControlRHS_zero_state {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (u : Fin m → ℝ) (t : ℝ) :
    temporalControlRHS A B k 0 u t = B t *ᵥ u := by simp [temporalControlRHS]

/-- A control function `u : ℝ → (Fin m → ℝ)` is piecewise continuous on `[t₀, t₁]` if it satisfies
`TauCeti.Semigroups.IsPiecewiseContinuousOn t₀ t₁ S u` for some finite jump set `S : Finset ℝ`. -/
def IsPiecewiseContinuousOn {m : ℕ} (u : ℝ → (Fin m → ℝ)) (t₀ t₁ : ℝ) : Prop :=
  ∃ S : Finset ℝ, TauCeti.Semigroups.IsPiecewiseContinuousOn t₀ t₁ S u
lemma isPiecewiseContinuousOn_def {m : ℕ} (u : ℝ → (Fin m → ℝ)) (t₀ t₁ : ℝ) :
    IsPiecewiseContinuousOn u t₀ t₁ =
      (∃ S : Finset ℝ, TauCeti.Semigroups.IsPiecewiseContinuousOn t₀ t₁ S u) := rfl
@[simp, grind =] theorem isPiecewiseContinuousOn_iff {m : ℕ} (u : ℝ → (Fin m → ℝ)) (t₀ t₁ : ℝ) :
    IsPiecewiseContinuousOn u t₀ t₁ ↔
      ∃ S : Finset ℝ, TauCeti.Semigroups.IsPiecewiseContinuousOn t₀ t₁ S u := Iff.rfl

/-- Every function continuous on `[t₀, t₁]` is piecewise continuous on `[t₀, t₁]`. -/
theorem ContinuousOn.isPiecewiseContinuousOn {m : ℕ} {u : ℝ → (Fin m → ℝ)} {t₀ t₁ : ℝ}
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) : IsPiecewiseContinuousOn u t₀ t₁ :=
  ⟨∅, _root_.ContinuousOn.isPiecewiseContinuousOn ∅ hu⟩

/-- Every globally continuous control function is piecewise continuous on `[t₀, t₁]`. -/
theorem Continuous.isPiecewiseContinuousOn {m : ℕ} {u : ℝ → (Fin m → ℝ)}
    (hu : Continuous u) (t₀ t₁ : ℝ) : IsPiecewiseContinuousOn u t₀ t₁ :=
  ⟨∅, _root_.Continuous.isPiecewiseContinuousOn t₀ t₁ ∅ hu⟩

/-- Any constant control function is piecewise continuous on `[t₀, t₁]`. -/
theorem isPiecewiseContinuousOn_const {m : ℕ} (c : Fin m → ℝ) (t₀ t₁ : ℝ) :
    IsPiecewiseContinuousOn (fun _ ↦ c) t₀ t₁ :=
  ⟨∅, TauCeti.Semigroups.isPiecewiseContinuousOn_const t₀ t₁ ∅ c⟩

/-- A state curve `x : ℝ → (Fin n → ℝ)` is a controlled trajectory driven by `u` on `[t₀, t₁]` if
`t₀ ≤ t₁`, `x` is continuous on `[t₀, t₁]`, and `x'(t) = temporalControlRHS A B k (x t) (u t) t`
holds on `(t₀, t₁) \ S` for some finite switching set `S : Finset ℝ`. -/
def IsControlTrajectoryOn {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (u : ℝ → (Fin m → ℝ))
    (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) : Prop :=
  t₀ ≤ t₁ ∧ ContinuousOn x (Set.Icc t₀ t₁) ∧
    ∃ S : Finset ℝ, ∀ t ∈ Set.Ioo t₀ t₁ \ (S : Set ℝ),
      HasDerivAt x (temporalControlRHS A B k (x t) (u t) t) t
lemma isControlTrajectoryOn_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (u : ℝ → (Fin m → ℝ))
    (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) :
    IsControlTrajectoryOn A B k u x t₀ t₁ = (t₀ ≤ t₁ ∧ ContinuousOn x (Set.Icc t₀ t₁) ∧
      ∃ S : Finset ℝ, ∀ t ∈ Set.Ioo t₀ t₁ \ (S : Set ℝ),
        HasDerivAt x (temporalControlRHS A B k (x t) (u t) t) t) := rfl
@[simp, grind =] theorem isControlTrajectoryOn_iff {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (u : ℝ → (Fin m → ℝ)) (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) :
    IsControlTrajectoryOn A B k u x t₀ t₁ ↔ t₀ ≤ t₁ ∧ ContinuousOn x (Set.Icc t₀ t₁) ∧
      ∃ S : Finset ℝ, ∀ t ∈ Set.Ioo t₀ t₁ \ (S : Set ℝ),
        HasDerivAt x (temporalControlRHS A B k (x t) (u t) t) t := Iff.rfl

/-- An everywhere-differentiable control trajectory on `[t₀, t₁]` satisfies the controlled ODE at
every `t ∈ [t₀, t₁]`. -/
def IsSmoothControlTrajectoryOn {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (u : ℝ → (Fin m → ℝ))
    (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) : Prop :=
  t₀ ≤ t₁ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (temporalControlRHS A B k (x t) (u t) t) t
lemma isSmoothControlTrajectoryOn_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (u : ℝ → (Fin m → ℝ))
    (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) :
    IsSmoothControlTrajectoryOn A B k u x t₀ t₁ =
      (t₀ ≤ t₁ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (temporalControlRHS A B k (x t) (u t) t) t) :=
  rfl
@[simp, grind =] theorem isSmoothControlTrajectoryOn_iff {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ)
    (u : ℝ → (Fin m → ℝ)) (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) :
    IsSmoothControlTrajectoryOn A B k u x t₀ t₁ ↔
      t₀ ≤ t₁ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (temporalControlRHS A B k (x t) (u t) t) t :=
  Iff.rfl

/-- Every everywhere-differentiable control trajectory on `[t₀, t₁]` is a control trajectory. -/
theorem IsSmoothControlTrajectoryOn.isControlTrajectoryOn {n m : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {k : ℕ}
    {u : ℝ → (Fin m → ℝ)} {x : ℝ → (Fin n → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsSmoothControlTrajectoryOn A B k u x t₀ t₁) : IsControlTrajectoryOn A B k u x t₀ t₁ :=
  ⟨hx.1, fun t ht ↦ (hx.2 t ht).continuousAt.continuousWithinAt, ∅,
    fun t ht ↦ hx.2 t (Set.Ioo_subset_Icc_self (by simpa using ht))⟩

/-- Local weak controllability of `(A, B, k)` at state `x₀` and initial time `t₀`: there exists a
neighborhood `U ∈ nhds x₀` such that every target state `x₁ ∈ U` is reachable from `x₀` at some
finite time `t₁ > t₀` via a piecewise continuous control `u` and control trajectory `x`. -/
def IsLocallyWeaklyControllableAt {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t₀ : ℝ) : Prop :=
  ∃ U ∈ nhds x₀, ∀ x₁ ∈ U, ∃ t₁ > t₀, ∃ u : ℝ → (Fin m → ℝ), ∃ x : ℝ → (Fin n → ℝ),
    IsPiecewiseContinuousOn u t₀ t₁ ∧ IsControlTrajectoryOn A B k u x t₀ t₁ ∧ x t₀ = x₀ ∧ x t₁ = x₁
lemma isLocallyWeaklyControllableAt_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    IsLocallyWeaklyControllableAt A B k x₀ t₀ =
      (∃ U ∈ nhds x₀, ∀ x₁ ∈ U, ∃ t₁ > t₀, ∃ u : ℝ → (Fin m → ℝ), ∃ x : ℝ → (Fin n → ℝ),
        IsPiecewiseContinuousOn u t₀ t₁ ∧ IsControlTrajectoryOn A B k u x t₀ t₁ ∧
          x t₀ = x₀ ∧ x t₁ = x₁) := rfl
theorem isLocallyWeaklyControllableAt_iff {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    IsLocallyWeaklyControllableAt A B k x₀ t₀ ↔
      ∃ U ∈ nhds x₀, ∀ x₁ ∈ U, ∃ t₁ > t₀, ∃ u : ℝ → (Fin m → ℝ), ∃ x : ℝ → (Fin n → ℝ),
        IsPiecewiseContinuousOn u t₀ t₁ ∧ IsControlTrajectoryOn A B k u x t₀ t₁ ∧
          x t₀ = x₀ ∧ x t₁ = x₁ := Iff.rfl

/-- Weak controllability of `(A, B, k)`: local weak controllability at every `x₀` and `t₀ > 0`. -/
def IsWeaklyControllable {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Prop :=
  ∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, IsLocallyWeaklyControllableAt A B k x₀ t₀
lemma isWeaklyControllable_def {n m : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    IsWeaklyControllable A B k =
      (∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, IsLocallyWeaklyControllableAt A B k x₀ t₀) := rfl
@[simp, grind =] theorem isWeaklyControllable_iff {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    IsWeaklyControllable A B k ↔
      ∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, IsLocallyWeaklyControllableAt A B k x₀ t₀ := Iff.rfl
theorem IsWeaklyControllable.isLocallyWeaklyControllableAt {n m : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {k : ℕ}
    (h : IsWeaklyControllable A B k) (x₀ : Fin n → ℝ) {t₀ : ℝ} (ht₀ : t₀ > 0) :
    IsLocallyWeaklyControllableAt A B k x₀ t₀ := h x₀ t₀ ht₀

/-- Linear time-varying output map `y(t) = L(t) x(t)` with output matrix `L(t)`. -/
def temporalOutput {q n : ℕ} (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) : Fin q → ℝ := L t *ᵥ x
lemma temporalOutput_def {q n : ℕ} (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) : temporalOutput L x t = L t *ᵥ x := rfl
@[simp, grind =] theorem temporalOutput_apply {q n : ℕ} (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) (i : Fin q) : temporalOutput L x t i = (L t *ᵥ x) i := rfl
@[simp, grind =] theorem temporalOutput_zero {q n : ℕ} (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (t : ℝ) : temporalOutput L 0 t = 0 := by simp [temporalOutput]
theorem temporalOutput_add {q n : ℕ} (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x y : Fin n → ℝ) (t : ℝ) :
    temporalOutput L (x + y) t = temporalOutput L x t + temporalOutput L y t := by
  simp [temporalOutput, Matrix.mulVec_add]
theorem temporalOutput_sub {q n : ℕ} (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x y : Fin n → ℝ) (t : ℝ) :
    temporalOutput L (x - y) t = temporalOutput L x t - temporalOutput L y t := by
  simp [temporalOutput, Matrix.mulVec_sub]
theorem temporalOutput_smul {q n : ℕ} (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (c : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    temporalOutput L (c • x) t = c • temporalOutput L x t := by
  simp [temporalOutput, Matrix.mulVec_smul]

/-- A state curve `x : ℝ → (Fin n → ℝ)` is an output-system trajectory on a non-degenerate finite
interval `[t₀, t₁]` (`t₀ < t₁`) if `x'(t) = temporalHypergraphDrift A k (x t) t` on `[t₀, t₁]`. -/
def IsOutputTrajectoryOn {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) : Prop :=
  t₀ < t₁ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (temporalHypergraphDrift A k (x t) t) t
lemma isOutputTrajectoryOn_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) :
    IsOutputTrajectoryOn A k x t₀ t₁ =
      (t₀ < t₁ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (temporalHypergraphDrift A k (x t) t) t) := rfl
@[simp, grind =] theorem isOutputTrajectoryOn_iff {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ) (x : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) :
    IsOutputTrajectoryOn A k x t₀ t₁ ↔
      t₀ < t₁ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (temporalHypergraphDrift A k (x t) t) t :=
  Iff.rfl
theorem IsOutputTrajectoryOn.isTemporalHypergraphTrajectory {n : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} {x : ℝ → (Fin n → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsOutputTrajectoryOn A k x t₀ t₁) :
    IsTemporalHypergraphTrajectory A k x (Set.Icc t₀ t₁) := hx.2
theorem isOutputTrajectoryOn_zero {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) : IsOutputTrajectoryOn A k (fun _ ↦ 0) t₀ t₁ :=
  ⟨ht, isTemporalHypergraphTrajectory_zero A k (Set.Icc t₀ t₁)⟩

/-- Two initial states `x₀, x₁ ∈ ℝ^n` produce indistinguishable outputs over `[t₀, t₁]` if there
exist output trajectories `xa, xb` on `[t₀, t₁]` starting at `x₀` and `x₁` with identical outputs
`L(t) xa(t) = L(t) xb(t)` for all `t ∈ [t₀, t₁]`. -/
def AreOutputsIndistinguishableOn {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x₀ x₁ : Fin n → ℝ) (t₀ t₁ : ℝ) : Prop :=
  ∃ xa xb : ℝ → (Fin n → ℝ),
    IsOutputTrajectoryOn A k xa t₀ t₁ ∧ IsOutputTrajectoryOn A k xb t₀ t₁ ∧
      xa t₀ = x₀ ∧ xb t₀ = x₁ ∧
      ∀ t ∈ Set.Icc t₀ t₁, temporalOutput L (xa t) t = temporalOutput L (xb t) t
lemma areOutputsIndistinguishableOn_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x₀ x₁ : Fin n → ℝ) (t₀ t₁ : ℝ) :
    AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁ = (∃ xa xb : ℝ → (Fin n → ℝ),
      IsOutputTrajectoryOn A k xa t₀ t₁ ∧ IsOutputTrajectoryOn A k xb t₀ t₁ ∧
        xa t₀ = x₀ ∧ xb t₀ = x₁ ∧
        ∀ t ∈ Set.Icc t₀ t₁, temporalOutput L (xa t) t = temporalOutput L (xb t) t) := rfl
theorem areOutputsIndistinguishableOn_iff {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x₀ x₁ : Fin n → ℝ) (t₀ t₁ : ℝ) :
    AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁ ↔ ∃ xa xb : ℝ → (Fin n → ℝ),
      IsOutputTrajectoryOn A k xa t₀ t₁ ∧ IsOutputTrajectoryOn A k xb t₀ t₁ ∧
        xa t₀ = x₀ ∧ xb t₀ = x₁ ∧
        ∀ t ∈ Set.Icc t₀ t₁, temporalOutput L (xa t) t = temporalOutput L (xb t) t := Iff.rfl

/-- Output indistinguishability on `[t₀, t₁]` is symmetric in `(x₀, x₁)`. -/
theorem AreOutputsIndistinguishableOn.symm {n q : ℕ} {A : (j : ℕ) → ℝ → CubicTensor j n ℝ}
    {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ} {x₀ x₁ : Fin n → ℝ} {t₀ t₁ : ℝ}
    (h : AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁) :
    AreOutputsIndistinguishableOn A L k x₁ x₀ t₀ t₁ := by
  rcases h with ⟨xa, xb, hxa, hxb, h0, h1, hout⟩
  exact ⟨xb, xa, hxb, hxa, h1, h0, fun t ht ↦ (hout t ht).symm⟩

/-- If `x₀` and `x₁` produce indistinguishable outputs on `[t₀, t₁]`, then `L(t₀) x₀ = L(t₀) x₁`. -/
theorem AreOutputsIndistinguishableOn.temporalOutput_eq_at_start {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    {x₀ x₁ : Fin n → ℝ} {t₀ t₁ : ℝ}
    (h : AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁) :
    temporalOutput L x₀ t₀ = temporalOutput L x₁ t₀ := by
  rcases h with ⟨xa, xb, hxa, _, h0, h1, hout⟩
  simpa [h0, h1] using hout t₀ ⟨le_rfl, hxa.1.le⟩

/-- Local weak observability of `(A, L, k)` at state `x₀` and initial time `t₀`: there exists a
neighborhood `U ∈ nhds x₀` such that any `x₁ ∈ U` producing outputs indistinguishable from `x₀`
over some finite interval `[t₀, t₁]` (`t₁ > t₀`) satisfies `x₀ = x₁`. -/
def IsLocallyWeaklyObservableAt {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t₀ : ℝ) : Prop :=
  ∃ U ∈ nhds x₀, ∀ x₁ ∈ U, ∀ t₁ > t₀, AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁ → x₀ = x₁
lemma isLocallyWeaklyObservableAt_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    IsLocallyWeaklyObservableAt A L k x₀ t₀ = (∃ U ∈ nhds x₀, ∀ x₁ ∈ U, ∀ t₁ > t₀,
      AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁ → x₀ = x₁) := rfl
theorem isLocallyWeaklyObservableAt_iff {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    IsLocallyWeaklyObservableAt A L k x₀ t₀ ↔ ∃ U ∈ nhds x₀, ∀ x₁ ∈ U, ∀ t₁ > t₀,
      AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁ → x₀ = x₁ := Iff.rfl

/-- Weak observability of `(A, L, k)`: local weak observability at every `x₀` and `t₀ > 0`. -/
def IsWeaklyObservable {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, IsLocallyWeaklyObservableAt A L k x₀ t₀
lemma isWeaklyObservable_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) :
    IsWeaklyObservable A L k =
      (∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, IsLocallyWeaklyObservableAt A L k x₀ t₀) := rfl
@[simp, grind =] theorem isWeaklyObservable_iff {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) :
    IsWeaklyObservable A L k ↔
      ∀ (x₀ : Fin n → ℝ), ∀ t₀ > 0, IsLocallyWeaklyObservableAt A L k x₀ t₀ := Iff.rfl
theorem IsWeaklyObservable.isLocallyWeaklyObservableAt {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    (h : IsWeaklyObservable A L k) (x₀ : Fin n → ℝ) {t₀ : ℝ} (ht₀ : t₀ > 0) :
    IsLocallyWeaklyObservableAt A L k x₀ t₀ := h x₀ t₀ ht₀

/-- If `x ↦ L(t₀) *ᵥ x` is injective, `(A, L, k)` is locally weakly observable at `(x₀, t₀)`. -/
theorem isLocallyWeaklyObservableAt_of_injective_mulVec {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ)
    (x₀ : Fin n → ℝ) (t₀ : ℝ) (hinj : Function.Injective (L t₀).mulVec) :
    IsLocallyWeaklyObservableAt A L k x₀ t₀ :=
  ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ hind ↦ hinj hind.temporalOutput_eq_at_start⟩

/-- If `x ↦ L(t₀) *ᵥ x` is injective for all `t₀ > 0`, `(A, L, k)` is weakly observable. -/
theorem isWeaklyObservable_of_injective_mulVec {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ)
    (hinj : ∀ t₀ > 0, Function.Injective (L t₀).mulVec) : IsWeaklyObservable A L k :=
  fun x₀ t₀ ht₀ ↦ isLocallyWeaklyObservableAt_of_injective_mulVec A L k x₀ t₀ (hinj t₀ ht₀)

/-- Trajectory-level non-vacuity of `IsWeaklyControllable`: with full direct actuation
`B t = 1 : Matrix (Fin n) (Fin n) ℝ` and zero drift (`k < 2`), the controlled system steers any
`x₀` to any `x₁` over `[t₀, t₀ + 1]` along `t ↦ x₀ + (t - t₀) • (x₁ - x₀)`. -/
theorem isWeaklyControllable_of_lt_two_id {n : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) {k : ℕ} (hk : k < 2) :
    IsWeaklyControllable A (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) k := by
  intro x₀ t₀ _
  refine ⟨Set.univ, Filter.univ_mem, fun x₁ _ ↦ ⟨t₀ + 1, by linarith, fun _ ↦ x₁ - x₀,
    fun t ↦ x₀ + (t - t₀) • (x₁ - x₀), isPiecewiseContinuousOn_const (x₁ - x₀) t₀ (t₀ + 1),
    IsSmoothControlTrajectoryOn.isControlTrajectoryOn ⟨by linarith, fun t _ ↦ ?_⟩,
    funext fun i ↦ by simp, funext fun i ↦ by simp⟩⟩
  rw [temporalControlRHS_def, temporalHypergraphDrift_of_lt A hk, zero_add, Matrix.one_mulVec]
  have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + (s - t₀) • (x₁ - x₀))
      (0 + ((1 : ℝ) - 0) • (x₁ - x₀)) t :=
    (hasDerivAt_const t x₀).add
      (((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).smul_const (x₁ - x₀))
  simpa using hlin

end Papers.arxiv_2408_12085
